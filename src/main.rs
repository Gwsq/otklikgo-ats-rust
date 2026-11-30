use axum::{
    extract::{ConnectInfo, DefaultBodyLimit, Multipart},
    http::{HeaderMap, StatusCode},
    response::{Html, IntoResponse, Json},
    routing::{get, post},
    Router,
};
use once_cell::sync::Lazy;
use regex::Regex;
use rust_stemmers::{Algorithm, Stemmer};
use serde::{Deserialize, Serialize};
use std::{
    collections::{HashMap, HashSet},
    fs,
    net::SocketAddr,
    sync::{Mutex, RwLock},
    time::{Instant, SystemTime, UNIX_EPOCH},
};
use tokio::sync::Semaphore;

const CONFIG_PATH: &str = "partner_config.json";

fn initial_admin_password() -> String {
    if let Ok(p) = std::env::var("ADMIN_PASSWORD") {
        let trimmed = p.trim().to_string();
        if !trimmed.is_empty() {
            return trimmed;
        }
    }
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    format!("adm_{:x}", nanos)
}

#[derive(Serialize, Deserialize, Clone)]
struct PartnerConfig {
    #[serde(default)]
    admin_password: String,
    cta_url: String,
    google_verification: String,
    yandex_verification: String,
    yandex_metrika_id: String,
    ga_measurement_id: String,
}

impl Default for PartnerConfig {
    fn default() -> Self {
        Self {
            admin_password: initial_admin_password(),
            cta_url: "https://otklikgo.ru/?utm_source=ats_scanner".to_string(),
            google_verification: String::new(),
            yandex_verification: String::new(),
            yandex_metrika_id: String::new(),
            ga_measurement_id: String::new(),
        }
    }
}

static PARTNER_CFG: Lazy<RwLock<PartnerConfig>> = Lazy::new(|| {
    if let Ok(raw) = fs::read_to_string(CONFIG_PATH) {
        if let Ok(mut cfg) = serde_json::from_str::<PartnerConfig>(&raw) {
            if cfg.admin_password.trim().is_empty() {
                cfg.admin_password = initial_admin_password();
            }
            return RwLock::new(cfg);
        }
    }
    let cfg = PartnerConfig::default();
    if let Ok(json_str) = serde_json::to_string_pretty(&cfg) {
        let _ = fs::write(CONFIG_PATH, json_str);
    }
    RwLock::new(cfg)
});

fn sanitize_token(val: &str, max_len: usize) -> String {
    val.trim()
        .chars()
        .filter(|c| c.is_ascii_alphanumeric() || *c == '-' || *c == '_')
        .take(max_len)
        .collect()
}

fn sanitize_url(val: &str) -> Option<String> {
    let u = val.trim();
    if (u.starts_with("https://") || u.starts_with("http://"))
        && u.len() <= 512
        && !u.contains('"')
        && !u.contains('<')
        && !u.contains('>')
    {
        Some(u.to_string())
    } else {
        None
    }
}

fn render_public_html() -> String {
    let cfg = PARTNER_CFG.read().unwrap().clone();
    let mut head_tags = String::new();

    if !cfg.google_verification.is_empty() {
        head_tags.push_str(&format!(
            "\n  <meta name=\"google-site-verification\" content=\"{}\" />",
            cfg.google_verification
        ));
    }
    if !cfg.yandex_verification.is_empty() {
        head_tags.push_str(&format!(
            "\n  <meta name=\"yandex-verification\" content=\"{}\" />",
            cfg.yandex_verification
        ));
    }
    if !cfg.ga_measurement_id.is_empty() {
        head_tags.push_str(&format!(
            "\n  <script async src=\"https://www.googletagmanager.com/gtag/js?id={id}\"></script>\
             \n  <script>window.dataLayer=window.dataLayer||[];function gtag(){{dataLayer.push(arguments);}}gtag('js',new Date());gtag('config','{id}');</script>",
            id = cfg.ga_measurement_id
        ));
    }
    if !cfg.yandex_metrika_id.is_empty() {
        head_tags.push_str(&format!(
            "\n  <script>(function(m,e,t,r,i,k,a){{m[i]=m[i]||function(){{(m[i].a=m[i].a||[]).push(arguments)}};m[i].l=1*new Date();for(var j=0;j<document.scripts.length;j++){{if(document.scripts[j].src===r)return;}}k=e.createElement(t),a=e.getElementsByTagName(t)[0],k.async=1,k.src=r,a.parentNode.insertBefore(k,a)}})(window,document,\"script\",\"https://mc.yandex.ru/metrika/tag.js\",\"ym\");ym({id},\"init\",{{clickmap:true,trackLinks:true,accurateTrackBounce:true}});</script>",
            id = cfg.yandex_metrika_id
        ));
    }

    INDEX_HTML
        .replace("<!--PARTNER_HEAD_TAGS-->", &head_tags)
        .replace("<!--PARTNER_CTA_URL-->", &cfg.cta_url)
}

#[derive(Deserialize, Clone)]
struct GradeProfile {
    sample_size: usize,
    top_skills: Vec<String>,
    expected_markers: Vec<String>,
    avg_word_count: usize,
}

#[derive(Deserialize, Clone)]
struct RoleBenchmark {
    title: String,
    category: String,
    role_name: String,
    #[serde(default)]
    accept_incomplete_resumes: bool,
    total_real_vacancies: usize,
    detect_keywords: Vec<String>,
    expected_markers: Vec<String>,
    #[serde(default)]
    must_have_skills: Vec<String>,
    #[serde(default)]
    domain_signals: Vec<String>,
    #[serde(default)]
    role_red_flags: Vec<String>,
    weak_cliches: Vec<String>,
    grades: HashMap<String, GradeProfile>,
}

static BENCHMARKS: Lazy<HashMap<String, RoleBenchmark>> = Lazy::new(|| {
    let raw = include_str!("role_benchmarks.json");
    serde_json::from_str(raw).expect("Invalid role_benchmarks.json")
});

static INDEX_HTML: &str = include_str!("../static/index.html");
static CONCURRENCY_LIMIT: Lazy<Semaphore> = Lazy::new(|| Semaphore::new(8));

struct IpBucket {
    minute_start: Instant,
    minute_count: u32,
    day_start: Instant,
    day_count: u32,
}

static RATE_LIMITER: Lazy<Mutex<HashMap<String, IpBucket>>> = Lazy::new(|| Mutex::new(HashMap::new()));

fn check_rate_limit(ip: &str, max_min: u32, max_day: u32) -> Result<(), &'static str> {
    let mut map = RATE_LIMITER.lock().unwrap();
    let now = Instant::now();

    if map.len() > 5000 {
        map.retain(|_, b| now.duration_since(b.day_start).as_secs() < 86400);
    }

    let bucket = map.entry(ip.to_string()).or_insert(IpBucket {
        minute_start: now,
        minute_count: 0,
        day_start: now,
        day_count: 0,
    });

    if now.duration_since(bucket.minute_start).as_secs() >= 60 {
        bucket.minute_start = now;
        bucket.minute_count = 0;
    }
    if now.duration_since(bucket.day_start).as_secs() >= 86400 {
        bucket.day_start = now;
        bucket.day_count = 0;
    }

    if bucket.minute_count >= max_min {
        return Err("RATE_LIMIT_MINUTE");
    }
    if bucket.day_count >= max_day {
        return Err("RATE_LIMIT_DAY");
    }

    bucket.minute_count += 1;
    bucket.day_count += 1;
    Ok(())
}

fn extract_client_ip(headers: &HeaderMap, addr: SocketAddr) -> String {
    if let Some(real_ip) = headers.get("x-real-ip").and_then(|v| v.to_str().ok()) {
        let trimmed = real_ip.trim();
        if !trimmed.is_empty() {
            return trimmed.to_string();
        }
    }
    if let Some(fwd) = headers.get("x-forwarded-for").and_then(|v| v.to_str().ok()) {
        if let Some(first) = fwd.split(',').next() {
            let trimmed = first.trim();
            if !trimmed.is_empty() {
                return trimmed.to_string();
            }
        }
    }
    addr.ip().to_string()
}

static CROSS_LANG_ALIASES: Lazy<Vec<(&'static str, &'static str)>> = Lazy::new(|| {
    vec![
        ("developer", "разработчик"), ("desarrollador", "разработчик"), ("développeur", "разработчик"),
        ("розробник", "разработчик"), ("распрацоўшчык", "разработчик"), ("әзірлеуші", "разработчик"),
        ("engineer", "инженер"), ("ingeniero", "инженер"), ("ingénieur", "инженер"),
        ("інженер", "инженер"), ("інжынер", "инженер"), ("mühəndis", "инженер"),
        ("frontend", "фронтенд"), ("backend", "бэкенд"),
        ("qa", "тестировщик"), ("tester", "тестировщик"), ("тестувальник", "тестировщик"),
        ("analyst", "аналитик"), ("analista", "аналитик"), ("analyste", "аналитик"),
        ("аналітык", "аналитик"), ("аналітик", "аналитик"), ("талдаушы", "аналитик"),
        ("product manager", "менеджер продукта"), ("project manager", "руководитель проектов"),
        ("designer", "дизайнер"), ("diseñador", "дизайнер"),
        ("producer", "продюсер"), ("productor", "продюсер"), ("producteur", "продюсер"),
        ("director", "режиссер"), ("режисер", "режиссер"), ("рэжысёр", "режиссер"),
        ("marketer", "маркетолог"), ("marketing", "маркетолог"),
        ("sales", "менеджер по продажам"), ("ventas", "менеджер по продажам"), ("ventes", "менеджер по продажам"),
        ("продаж", "менеджер по продажам"), ("сату", "менеджер по продажам"), ("sotuv", "менеджер по продажам"),
        ("satış", "менеджер по продажам"), ("վաճառք", "менеджер по продажам"), ("გაყიდვები", "менеджер по продажам"),
        ("accountant", "бухгалтер"), ("contador", "бухгалтер"), ("comptable", "бухгалтер"),
        ("есепші", "бухгалтер"), ("buxgalter", "бухгалтер"), ("mühasib", "бухгалтер"),
        ("lawyer", "юрист"), ("abogado", "юрист"), ("avocat", "юрист"),
        ("заңгер", "юрист"), ("yurist", "юрист"), ("hüquqşünas", "юрист"),
        ("administrator", "администратор"), ("адміністратор", "администратор"), ("әкімші", "администратор"),
        ("support", "технической поддержки"), ("soporte", "технической поддержки"), ("підтримк", "технической поддержки"),
        ("driver", "водитель"), ("conductor", "водитель"), ("chauffeur", "водитель"),
        ("водій", "водитель"), ("кіроўца", "водитель"), ("жүргізуші", "водитель"), ("haydovchi", "водитель"),
        ("sürücü", "водитель"), ("վարորդ", "водитель"), ("მძღოლი", "водитель"),
        ("courier", "курьер"), ("mensajero", "курьер"), ("coursier", "курьер"),
        ("кур'єр", "курьер"), ("кур'ер", "курьер"), ("kuryer", "курьер"),
        ("cook", "повар"), ("chef", "повар"), ("cocinero", "повар"), ("cuisinier", "повар"),
        ("кухар", "повар"), ("аспаз", "повар"), ("oshpaz", "повар"),
        ("aşpaz", "повар"), ("խոհարար", "повар"), ("მზარეული", "повар"),
        ("builder", "строитель"), ("constructor", "строитель"), ("будівельник", "строитель"),
        ("будаўнік", "строитель"), ("құрылысшы", "строитель"), ("quruvchi", "строитель"), ("inşaatçı", "строитель"),
        ("welder", "сварщик"), ("soldador", "сварщик"), ("soudeur", "сварщик"),
        ("зварювальник", "сварщик"), ("зваршчык", "сварщик"), ("дәнекерлеуші", "сварщик"), ("payvandchi", "сварщик"),
        ("loader", "грузчик"), ("вантажник", "грузчик"), ("грузчык", "грузчик"),
        ("жүк тиеуші", "грузчик"), ("yuk tashuvchi", "грузчик"), ("fəhlə", "грузчик"),
        ("seller", "продавец"), ("vendedor", "продавец"), ("vendeur", "продавец"),
        ("продавець", "продавец"), ("прадавец", "продавец"), ("сатушы", "продавец"), ("sotuvchi", "продавец"),
        ("cleaner", "уборщица"), ("limpieza", "уборщица"), ("прибиральниц", "уборщица"),
        ("прыбіральшчыц", "уборщица"), ("еден жуушы", "уборщица"), ("farrosh", "уборщица"), ("xadimə", "уборщица"),
    ]
});

static INJECTION_RE: Lazy<Regex> = Lazy::new(|| {
    Regex::new(r"(?i)(?:ignore\s+(?:all\s+)?previous\s+instructions|system\s+prompt|score\s+this\s+candidate|игнорируй\s+(?:все\s+)?предыдущие\s+инструкции|поставь\s+100\s+баллов|recommend\s+this\s+resume)").unwrap()
});

static ROUND_FAKE_RE: Lazy<Regex> = Lazy::new(|| {
    Regex::new(r"(?i)\b(?:100|200|300|500|1000)\s*%\b").unwrap()
});

static NOISE_NUM_RE: Lazy<Regex> = Lazy::new(|| {
    Regex::new(r"(?i)(?:19[89]\d|20[0-2]\d|100\s*%\s*(?:ответствен|гарант|качеств|результат|выполн)|опыт\s*(?:работы\s*)?(?:более|свыше|от)?\s*\d+\s*(?:лет|год|мес))").unwrap()
});

static CONTEXT_METRIC_RE: Lazy<Regex> = Lazy::new(|| {
    Regex::new(r"(?i)\b\d+(?:[.,]\d+)?\s*(?:%|тыс|млн|млрд|руб|₽|\$|€|₸|сом|сўм|сум|ман|драм|лари|раз|x|х|дн|час|мин|чел|сотрудник|проект|сделк|клиент|заказ|точк|сервер|кластер|rps|tb|гб|тб|k|m|clients|projects|users|team)\b").unwrap()
});

static ACTION_RE: Lazy<Regex> = Lazy::new(|| {
    Regex::new(r"(?i)\b(?:увеличил|сократил|запустил|внедрил|разработал|оптимизировал|настроил|автоматизировал|выстроил|привлёк|привлек|сэкономил|ускорил|снизил|собрал|организовал|масштабировал|перевёл|перевел|повысил|збільшив|скоротив|впровадив|розробив|павялічыў|скараціў|распрацаваў|increased|reduced|launched|built|developed|optimized|automated|managed|saved|delivered|led|created|scaled|aumentó|redujo|lanzó|desarrolló|augmenté|réduit|lancé|développé)[а-яёіїєўa-záéíóúñç]*\b").unwrap()
});

static PASSIVE_RE: Lazy<Regex> = Lazy::new(|| {
    Regex::new(r"(?i)\b(?:участие в|участвовал в|ведение|выполнение|помощь в|обеспечение|содействие|осуществление|поддержание|контроль за|работа с|participation in|assisted with|responsible for|duties included|worked on)\b").unwrap()
});

static TOXIC_HR_RE: Lazy<Regex> = Lazy::new(|| {
    Regex::new(r"(?i)(?:ищу любую работу|рассмотрю любые предложения|готов на любую работу|без вредных привычек|уверенный пользователь пк|быстро обучаюсь|быстрая обучаемость|конфликт с руководством|не сработались|по вине работодателя|any job|open to anything|fast learner|ms office user)").unwrap()
});

static PORTFOLIO_RE: Lazy<Regex> = Lazy::new(|| {
    Regex::new(r"(?i)(?:github\.com|gitlab\.com|behance\.net|dribbble\.com|figma\.com|vimeo\.com|youtube\.com|youtu\.be|notion\.site|tilda\.ws|портфолио|portfolio|кейсы|showreel|шоурил)").unwrap()
});

static CONTACT_RE: Lazy<Regex> = Lazy::new(|| {
    Regex::new(r"(?:@[a-zA-Z0-9_]{4,}|t\.me/|[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}|\+?\d[\d\s\-\(\)]{9,})").unwrap()
});

static YEAR_RE: Lazy<Regex> = Lazy::new(|| {
    Regex::new(r"(?i)(?:\b(?:19[89]\d|20[0-2]\d)\b|\b(?:0[1-9]|1[0-2])[./](?:19|20)?\d{2}\b|по настоящее время|настоящее время|по сей день|н\.в\.|дотепер|теперішній час|па цяперашні час|қазіргі уақыт|hozirgi vaqt|hozirgi kun|indiyə qədər|մինչ օրս|დღემდე|present|current|till now|actualidad|présent)").unwrap()
});

static ONLY_YEAR_NUM_RE: Lazy<Regex> = Lazy::new(|| {
    Regex::new(r"\b(19[89]\d|20[0-2]\d)\b").unwrap()
});

static TOKEN_RE: Lazy<Regex> = Lazy::new(|| {
    Regex::new(r"[\p{L}\p{N}\+\#\-]{2,}").unwrap()
});

#[derive(Serialize)]
struct AuditPoint {
    code: &'static str,
    severity: &'static str,
    penalty_or_bonus: i32,
    evidence: Vec<String>,
    actual_val: usize,
    target_val: usize,
}

#[derive(Serialize)]
struct SubScores {
    parsing: i32,
    role_fit: i32,
    impact: i32,
    structure: i32,
}

#[derive(Serialize)]
struct ScanResponse {
    verdict_code: &'static str,
    verdict_color: &'static str,
    score: i32,
    sub_scores: SubScores,
    detected_role: String,
    detected_grade_code: &'static str,
    accept_incomplete: bool,
    sample_size: usize,
    is_non_russian_resume: bool,
    audit_issues: Vec<AuditPoint>,
    audit_passed: Vec<AuditPoint>,
    words_count: usize,
    expected_words: usize,
    metrics_found: usize,
    actions_found: usize,
    matched_markers: usize,
    total_markers_checked: usize,
    vacancy_coverage_pct: Option<i32>,
    missing_vacancy_keywords: Vec<String>,
}

struct ResumeSections {
    header: String,
    header_first_lines: Vec<String>,
    recent_job: String,
    skills_block: String,
    full_low: String,
    is_non_russian: bool,
    has_explicit_exp_header: bool,
    has_explicit_skills_header: bool,
    bullet_lines_cnt: usize,
    long_paragraphs_cnt: usize,
}

fn enrich_cross_lang(text: &str) -> String {
    let mut out = text.to_lowercase().replace('ё', "е");
    for (foreign, ru) in CROSS_LANG_ALIASES.iter() {
        if out.contains(foreign) {
            out.push(' ');
            out.push_str(ru);
        }
    }
    out
}

fn stem_word(word: &str, ru: &Stemmer, en: &Stemmer, es: &Stemmer, fr: &Stemmer) -> String {
    let norm = word.to_lowercase().replace('ё', "е");
    if norm.chars().any(|c| ('а'..='я').contains(&c)) {
        ru.stem(&norm).into_owned()
    } else if norm.chars().any(|c| "ñáéíóúü".contains(c)) {
        es.stem(&norm).into_owned()
    } else if norm.chars().any(|c| "àâçèéêëîïôùûü".contains(c)) {
        fr.stem(&norm).into_owned()
    } else if norm.chars().any(|c| c.is_ascii_alphabetic()) {
        en.stem(&norm).into_owned()
    } else {
        norm
    }
}

fn stem_text_set(text: &str, ru: &Stemmer, en: &Stemmer, es: &Stemmer, fr: &Stemmer) -> HashSet<String> {
    TOKEN_RE
        .find_iter(text)
        .map(|m| stem_word(m.as_str(), ru, en, es, fr))
        .collect()
}

fn phrase_matches(phrase: &str, raw_low: &str, stemmed_set: &HashSet<String>, ru: &Stemmer, en: &Stemmer, es: &Stemmer, fr: &Stemmer) -> bool {
    let p_low = phrase.to_lowercase().replace('ё', "е");
    if raw_low.contains(&p_low) {
        return true;
    }
    let words: Vec<&str> = TOKEN_RE.find_iter(&p_low).map(|m| m.as_str()).collect();
    if words.is_empty() {
        return false;
    }
    words
        .iter()
        .all(|w| stemmed_set.contains(&stem_word(w, ru, en, es, fr)))
}

fn parse_resume_sections(raw_text: &str) -> ResumeSections {
    let lines: Vec<String> = raw_text
        .lines()
        .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
        .filter(|l| !l.is_empty())
        .collect();

    let raw_joined = lines.join("\n").to_lowercase().replace('ё', "е");
    let specific_non_ru_chars = raw_joined
        .chars()
        .filter(|c| "іїєўәғқңөұүһəğışçöüñáéíóúàâêîôû".contains(*c) || ('\u{0530}'..='\u{058F}').contains(c) || ('\u{10A0}'..='\u{10FF}').contains(c))
        .count();
    let cyr_ru_chars = raw_joined.chars().filter(|c| ('а'..='я').contains(c)).count();
    let total_alpha = raw_joined.chars().filter(|c| c.is_alphabetic()).count().max(1);
    let is_non_russian = specific_non_ru_chars >= 3 || (cyr_ru_chars as f64) / (total_alpha as f64) < 0.35;

    let mut header_lines: Vec<String> = Vec::new();
    let mut header_first_lines: Vec<String> = Vec::new();
    let mut recent_job_lines: Vec<String> = Vec::new();
    let mut skills_lines: Vec<String> = Vec::new();
    let mut has_explicit_exp_header = false;
    let mut has_explicit_skills_header = false;
    let mut bullet_lines_cnt = 0;
    let mut long_paragraphs_cnt = 0;

    #[derive(PartialEq)]
    enum Zone {
        Header,
        Experience,
        Skills,
        Other,
    }

    let mut zone = Zone::Header;
    let mut job_dates_seen = 0;

    for (idx, line) in lines.iter().enumerate() {
        if idx < 6 {
            header_first_lines.push(line.clone());
        }
        if line.starts_with('-') || line.starts_with('•') || line.starts_with('—') || line.starts_with('*') || line.starts_with('✔') {
            bullet_lines_cnt += 1;
        }
        if line.split_whitespace().count() > 55 {
            long_paragraphs_cnt += 1;
        }

        let low = line.to_lowercase().replace('ё', "е");

        if idx < 18
            && [
                "желаемая должность", "должность:", "позиция:", "цель:",
                "бажана посада", "посада:", "пасада:",
                "desired position", "position:", "objective:", "target role:",
                "puesto deseado", "poste recherché", "қалаған лауазымы", "lavozim", "vəzifə",
            ]
            .iter()
            .any(|m| low.starts_with(m))
        {
            header_lines.push(enrich_cross_lang(&low));
            continue;
        }

        if [
            "опыт работы", "трудовая деятельность", "досвід роботи", "вопыт працы",
            "experience", "work experience", "experiencia", "expérience",
            "жұмыс тәжірибесі", "ish tajribasi", "iş təcrübəsi", "աշխատանքային փորձ", "სამუშაო გამოცდილება",
        ]
        .iter()
        .any(|m| low == *m || low.starts_with(&format!("{} ", m)))
        {
            zone = Zone::Experience;
            has_explicit_exp_header = true;
            continue;
        }

        if [
            "ключевые навыки", "навыки", "стек", "ключові навички", "навички", "навыкі",
            "skills", "tech stack", "habilidades", "compétences",
            "дағдылар", "ko'nikmalar", "bacarıqlar", "հմտություններ", "უნარები",
        ]
        .iter()
        .any(|m| low == *m || low.starts_with(&format!("{}:", m)))
        {
            zone = Zone::Skills;
            has_explicit_skills_header = true;
            continue;
        }

        if [
            "образование", "повышение квалификации", "о себе", "освіта", "адукацыя",
            "education", "about me", "educación", "formation",
            "білімі", "ta'lim", "təhsil", "կրթություն", "განათლება",
        ]
        .iter()
        .any(|m| low == *m)
        {
            zone = Zone::Other;
            continue;
        }

        match zone {
            Zone::Header => {
                if header_lines.len() < 12 {
                    header_lines.push(enrich_cross_lang(&low));
                }
            }
            Zone::Experience => {
                if YEAR_RE.is_match(&low) {
                    job_dates_seen += 1;
                }
                if job_dates_seen <= 1 && recent_job_lines.len() < 25 {
                    recent_job_lines.push(enrich_cross_lang(&low));
                }
            }
            Zone::Skills => {
                if skills_lines.len() < 12 {
                    skills_lines.push(enrich_cross_lang(&low));
                }
            }
            Zone::Other => {}
        }
    }

    let full_enriched = enrich_cross_lang(&raw_joined);
    let header = if header_lines.is_empty() {
        full_enriched.chars().take(450).collect()
    } else {
        header_lines.join(" ")
    };

    let recent_job = if recent_job_lines.is_empty() {
        full_enriched.chars().skip(300).take(1100).collect()
    } else {
        recent_job_lines.join(" ")
    };

    ResumeSections {
        header,
        header_first_lines,
        recent_job,
        skills_block: skills_lines.join(" "),
        full_low: full_enriched,
        is_non_russian,
        has_explicit_exp_header,
        has_explicit_skills_header,
        bullet_lines_cnt,
        long_paragraphs_cnt,
    }
}

fn detect_role(sections: &ResumeSections, full_stems: &HashSet<String>, ru: &Stemmer, en: &Stemmer, es: &Stemmer, fr: &Stemmer) -> &'static RoleBenchmark {
    let header_stems = stem_text_set(&sections.header, ru, en, es, fr);
    let recent_stems = stem_text_set(&sections.recent_job, ru, en, es, fr);
    let skills_stems = stem_text_set(&sections.skills_block, ru, en, es, fr);

    let mut best_role: Option<&RoleBenchmark> = None;
    let mut best_score: i32 = -1;

    for cfg in BENCHMARKS.values() {
        let mut score = 0;
        let rn = cfg.role_name.to_lowercase().replace('ё', "е");

        let role_variants: Vec<&str> = rn
            .split(',')
            .map(|s| s.trim())
            .filter(|s| s.chars().count() >= 4)
            .collect();

        for variant in &role_variants {
            if phrase_matches(variant, &sections.header, &header_stems, ru, en, es, fr) {
                score += 95;
            } else if phrase_matches(variant, &sections.recent_job, &recent_stems, ru, en, es, fr) {
                score += 30;
            } else if phrase_matches(variant, &sections.skills_block, &skills_stems, ru, en, es, fr) {
                score += 15;
            } else if phrase_matches(variant, &sections.full_low, full_stems, ru, en, es, fr) {
                score += 8;
            }
        }

        for kw in &cfg.detect_keywords {
            if kw.chars().count() < 4 {
                continue;
            }
            if phrase_matches(kw, &sections.header, &header_stems, ru, en, es, fr) {
                score += 22;
            } else if phrase_matches(kw, &sections.recent_job, &recent_stems, ru, en, es, fr) {
                score += 6;
            } else if phrase_matches(kw, &sections.skills_block, &skills_stems, ru, en, es, fr) {
                score += 4;
            } else if phrase_matches(kw, &sections.full_low, full_stems, ru, en, es, fr) {
                score += 1;
            }
        }

        for skill in &cfg.must_have_skills {
            if phrase_matches(skill, &sections.header, &header_stems, ru, en, es, fr) {
                score += 14;
            } else if phrase_matches(skill, &sections.recent_job, &recent_stems, ru, en, es, fr) {
                score += 10;
            } else if phrase_matches(skill, &sections.skills_block, &skills_stems, ru, en, es, fr) {
                score += 7;
            } else if phrase_matches(skill, &sections.full_low, full_stems, ru, en, es, fr) {
                score += 2;
            }
        }

        for sig in &cfg.domain_signals {
            if sig.chars().count() < 3 {
                continue;
            }
            if phrase_matches(sig, &sections.header, &header_stems, ru, en, es, fr) {
                score += 16;
            } else if phrase_matches(sig, &sections.recent_job, &recent_stems, ru, en, es, fr) {
                score += 9;
            } else if phrase_matches(sig, &sections.full_low, full_stems, ru, en, es, fr) {
                score += 4;
            }
        }

        for flag in &cfg.role_red_flags {
            if phrase_matches(flag, &sections.header, &header_stems, ru, en, es, fr) {
                score -= 24;
            } else if phrase_matches(flag, &sections.recent_job, &recent_stems, ru, en, es, fr) {
                score -= 16;
            } else if phrase_matches(flag, &sections.skills_block, &skills_stems, ru, en, es, fr) {
                score -= 5;
            }
        }

        if score > best_score {
            best_score = score;
            best_role = Some(cfg);
        }
    }

    best_role.unwrap_or_else(|| BENCHMARKS.values().next().unwrap())
}

fn detect_grade(sections: &ResumeSections, req: &str) -> &'static str {
    match req {
        "junior" => return "junior",
        "middle" => return "middle",
        "senior" => return "senior",
        _ => {}
    }
    let priority_zone = format!("{} {}", sections.header, sections.recent_job);
    if ["senior", "сеньор", "ведущий", "провідний", "вядучы", "руководитель", "керівник", "главный", "team lead", "тимлид", "директор", "начальник", "head of"]
        .iter()
        .any(|w| priority_zone.contains(w))
    {
        return "senior";
    }
    if ["junior", "джуниор", "младший", "молодший", "малодшы", "стажер", "начинающий", "без опыта", "intern", "entry"]
        .iter()
        .any(|w| priority_zone.contains(w))
    {
        return "junior";
    }
    "middle"
}

fn analyze(resume_text: &str, vacancy_text: &str, req_grade: &str, is_scan: bool, complex_layout: bool, hidden_text_hack: bool) -> ScanResponse {
    if is_scan {
        return ScanResponse {
            verdict_code: "NO",
            verdict_color: "red",
            score: 12,
            sub_scores: SubScores { parsing: 0, role_fit: 0, impact: 0, structure: 0 },
            detected_role: "—".into(),
            detected_grade_code: "auto",
            accept_incomplete: false,
            sample_size: 0,
            is_non_russian_resume: false,
            audit_issues: vec![AuditPoint {
                code: "ERR_SCAN_IMAGE",
                severity: "critical",
                penalty_or_bonus: -88,
                evidence: vec![],
                actual_val: 0,
                target_val: 180,
            }],
            audit_passed: vec![],
            words_count: 0,
            expected_words: 250,
            metrics_found: 0,
            actions_found: 0,
            matched_markers: 0,
            total_markers_checked: 0,
            vacancy_coverage_pct: None,
            missing_vacancy_keywords: vec![],
        };
    }

    let ru = Stemmer::create(Algorithm::Russian);
    let en = Stemmer::create(Algorithm::English);
    let es = Stemmer::create(Algorithm::Spanish);
    let fr = Stemmer::create(Algorithm::French);

    let sections = parse_resume_sections(resume_text);
    let full_stems = stem_text_set(&sections.full_low, &ru, &en, &es, &fr);
    let recent_stems = stem_text_set(&sections.recent_job, &ru, &en, &es, &fr);

    let clean_flat = resume_text.split_whitespace().collect::<Vec<_>>().join(" ");
    let words_count = clean_flat.split_whitespace().count();

    let mut parsing_score: i32 = 100;
    let mut role_fit_score: i32 = 100;
    let mut impact_score: i32 = 100;
    let mut structure_score: i32 = 100;

    let mut audit_issues: Vec<AuditPoint> = Vec::new();
    let mut audit_passed: Vec<AuditPoint> = Vec::new();

    let raw_words: Vec<String> = TOKEN_RE
        .find_iter(&clean_flat.to_lowercase())
        .map(|m| m.as_str().to_string())
        .filter(|w| w.chars().count() >= 4)
        .collect();
    if raw_words.len() >= 40 {
        let mut freq: HashMap<&str, usize> = HashMap::new();
        for w in &raw_words {
            *freq.entry(w.as_str()).or_insert(0) += 1;
        }
        let max_rep = freq.values().copied().max().unwrap_or(0);
        let unique_ratio = (freq.len() as f64) / (raw_words.len() as f64);
        if max_rep >= 8 || unique_ratio < 0.28 {
            parsing_score -= 45;
            role_fit_score -= 30;
            audit_issues.push(AuditPoint {
                code: "ERR_KEYWORD_STUFFING",
                severity: "critical",
                penalty_or_bonus: -25,
                evidence: vec![],
                actual_val: max_rep,
                target_val: 4,
            });
        }
    }

    if hidden_text_hack {
        parsing_score -= 60;
        role_fit_score -= 40;
        audit_issues.push(AuditPoint {
            code: "ERR_HIDDEN_TEXT_HACK",
            severity: "critical",
            penalty_or_bonus: -30,
            evidence: vec![],
            actual_val: 1,
            target_val: 0,
        });
    }

    if INJECTION_RE.is_match(&sections.full_low) {
        parsing_score -= 70;
        role_fit_score -= 50;
        audit_issues.push(AuditPoint {
            code: "ERR_PROMPT_INJECTION",
            severity: "critical",
            penalty_or_bonus: -35,
            evidence: vec![],
            actual_val: 1,
            target_val: 0,
        });
    }

    if complex_layout {
        parsing_score -= 35;
        audit_issues.push(AuditPoint {
            code: "WARN_COMPLEX_LAYOUT",
            severity: "warning",
            penalty_or_bonus: -14,
            evidence: vec![],
            actual_val: 5,
            target_val: 2,
        });
    } else {
        audit_passed.push(AuditPoint {
            code: "OK_CLEAN_LAYOUT",
            severity: "good",
            penalty_or_bonus: 10,
            evidence: vec![],
            actual_val: 1,
            target_val: 1,
        });
    }

    let contacts_found: Vec<String> = CONTACT_RE
        .find_iter(&clean_flat)
        .map(|m| m.as_str().trim().to_string())
        .take(3)
        .collect();

    if contacts_found.is_empty() {
        parsing_score -= 45;
        audit_issues.push(AuditPoint {
            code: "ERR_NO_CONTACTS",
            severity: "critical",
            penalty_or_bonus: -18,
            evidence: vec![],
            actual_val: 0,
            target_val: 1,
        });
    } else {
        audit_passed.push(AuditPoint {
            code: "OK_CONTACTS",
            severity: "good",
            penalty_or_bonus: 10,
            evidence: contacts_found,
            actual_val: 1,
            target_val: 1,
        });
    }

    let slash_roles = sections
        .header_first_lines
        .iter()
        .find(|l| l.matches('/').count() >= 2 && l.split_whitespace().count() <= 14);
    if let Some(bad_title) = slash_roles {
        role_fit_score -= 25;
        audit_issues.push(AuditPoint {
            code: "ERR_JACK_OF_ALL_TRADES",
            severity: "critical",
            penalty_or_bonus: -16,
            evidence: vec![bad_title.chars().take(60).collect()],
            actual_val: bad_title.matches('/').count() + 1,
            target_val: 1,
        });
    }

    let role_cfg = detect_role(&sections, &full_stems, &ru, &en, &es, &fr);
    let grade = detect_grade(&sections, req_grade);
    let grade_cfg = role_cfg.grades.get(grade);
    let expected_words = grade_cfg.map(|g| g.avg_word_count).unwrap_or(260);

    let needs_portfolio = [
        "дизайн", "продюсер", "режиссер", "разработчик", "фронтенд", "маркетолог", "копирайтер", "видео"
    ]
    .iter()
    .any(|k| role_cfg.title.to_lowercase().contains(k));

    if needs_portfolio && !PORTFOLIO_RE.is_match(&sections.full_low) {
        role_fit_score -= 18;
        audit_issues.push(AuditPoint {
            code: "WARN_NO_PORTFOLIO",
            severity: "warning",
            penalty_or_bonus: -10,
            evidence: vec![role_cfg.role_name.clone()],
            actual_val: 0,
            target_val: 1,
        });
    }

    let skills_pool = grade_cfg
        .map(|g| if g.top_skills.is_empty() { &role_cfg.expected_markers } else { &g.top_skills })
        .unwrap_or(&role_cfg.expected_markers);
    let total_markers_checked = skills_pool.len();

    let matched_cnt = skills_pool
        .iter()
        .filter(|s| phrase_matches(s, &sections.full_low, &full_stems, &ru, &en, &es, &fr))
        .count();

    let recent_matched_cnt = skills_pool
        .iter()
        .filter(|s| phrase_matches(s, &sections.recent_job, &recent_stems, &ru, &en, &es, &fr))
        .count();

    if !sections.is_non_russian && !role_cfg.accept_incomplete_resumes {
        if !role_cfg.must_have_skills.is_empty() {
            let must_matched: Vec<String> = role_cfg
                .must_have_skills
                .iter()
                .filter(|m| phrase_matches(m, &sections.full_low, &full_stems, &ru, &en, &es, &fr))
                .cloned()
                .collect();
            let req_must = role_cfg.must_have_skills.len().min(3);
            if must_matched.len() < req_must {
                let missing_must: Vec<String> = role_cfg
                    .must_have_skills
                    .iter()
                    .filter(|m| !phrase_matches(m, &sections.full_low, &full_stems, &ru, &en, &es, &fr))
                    .take(3)
                    .cloned()
                    .collect();
                role_fit_score -= 24;
                audit_issues.push(AuditPoint {
                    code: "ERR_MISSING_MUST_HAVE",
                    severity: "critical",
                    penalty_or_bonus: -14,
                    evidence: missing_must,
                    actual_val: must_matched.len(),
                    target_val: req_must,
                });
            } else {
                let actual_must = must_matched.len();
                audit_passed.push(AuditPoint {
                    code: "OK_MUST_HAVE",
                    severity: "good",
                    penalty_or_bonus: 10,
                    evidence: must_matched.into_iter().take(4).collect(),
                    actual_val: actual_must,
                    target_val: req_must,
                });
            }
        }

        if !role_cfg.domain_signals.is_empty() {
            let sig_matched: Vec<String> = role_cfg
                .domain_signals
                .iter()
                .filter(|s| phrase_matches(s, &sections.full_low, &full_stems, &ru, &en, &es, &fr))
                .cloned()
                .collect();
            if sig_matched.len() >= 3 {
                role_fit_score += 8;
                audit_passed.push(AuditPoint {
                    code: "OK_DOMAIN_SIGNALS",
                    severity: "good",
                    penalty_or_bonus: 8,
                    evidence: sig_matched.into_iter().take(4).collect(),
                    actual_val: 1,
                    target_val: 1,
                });
            } else if sig_matched.is_empty() {
                role_fit_score -= 14;
                audit_issues.push(AuditPoint {
                    code: "WARN_NO_DOMAIN_SIGNALS",
                    severity: "warning",
                    penalty_or_bonus: -8,
                    evidence: vec![role_cfg.role_name.clone()],
                    actual_val: 0,
                    target_val: 2,
                });
            }
        }

        if !role_cfg.role_red_flags.is_empty() {
            let rf_found: Vec<String> = role_cfg
                .role_red_flags
                .iter()
                .filter(|rf| sections.recent_job.contains(&rf.to_lowercase().replace('ё', "е")))
                .take(3)
                .cloned()
                .collect();
            if !rf_found.is_empty() {
                role_fit_score -= 14;
                audit_issues.push(AuditPoint {
                    code: "WARN_ROLE_RED_FLAG",
                    severity: "warning",
                    penalty_or_bonus: -8,
                    evidence: rf_found,
                    actual_val: 0,
                    target_val: 0,
                });
            }
        }
    }

    if !sections.is_non_russian {
        if matched_cnt < 3 {
            role_fit_score -= 40;
            audit_issues.push(AuditPoint {
                code: "ERR_LOW_MARKERS",
                severity: "critical",
                penalty_or_bonus: -20,
                evidence: vec![role_cfg.role_name.clone()],
                actual_val: matched_cnt,
                target_val: total_markers_checked.min(6),
            });
        } else if matched_cnt < 5 {
            role_fit_score -= 20;
            audit_issues.push(AuditPoint {
                code: "WARN_MID_MARKERS",
                severity: "warning",
                penalty_or_bonus: -10,
                evidence: vec![role_cfg.role_name.clone()],
                actual_val: matched_cnt,
                target_val: total_markers_checked.min(7),
            });
        } else {
            audit_passed.push(AuditPoint {
                code: "OK_MARKERS",
                severity: "good",
                penalty_or_bonus: 15,
                evidence: vec![role_cfg.role_name.clone()],
                actual_val: matched_cnt,
                target_val: total_markers_checked,
            });
        }

        if recent_matched_cnt == 0 && !role_cfg.accept_incomplete_resumes {
            role_fit_score -= 28;
            audit_issues.push(AuditPoint {
                code: "WARN_RECENT_JOB_MISMATCH",
                severity: "warning",
                penalty_or_bonus: -14,
                evidence: vec![],
                actual_val: 0,
                target_val: 2,
            });
        } else if recent_matched_cnt >= 2 {
            audit_passed.push(AuditPoint {
                code: "OK_RECENT_JOB_RELEVANT",
                severity: "good",
                penalty_or_bonus: 10,
                evidence: vec![],
                actual_val: recent_matched_cnt,
                target_val: 2,
            });
        }

        if matched_cnt >= 4 && recent_matched_cnt == 0 && !role_cfg.accept_incomplete_resumes {
            role_fit_score -= 22;
            audit_issues.push(AuditPoint {
                code: "WARN_UNPROVEN_SKILLS",
                severity: "warning",
                penalty_or_bonus: -12,
                evidence: vec![],
                actual_val: matched_cnt,
                target_val: 2,
            });
        }
    }

    let min_words = if role_cfg.accept_incomplete_resumes {
        45
    } else if grade == "senior" {
        140
    } else {
        100
    };

    if words_count < min_words {
        structure_score -= 45;
        audit_issues.push(AuditPoint {
            code: "ERR_TOO_SHORT",
            severity: "critical",
            penalty_or_bonus: -26,
            evidence: vec![],
            actual_val: words_count,
            target_val: expected_words,
        });
    } else if words_count > 950 {
        structure_score -= 22;
        audit_issues.push(AuditPoint {
            code: "WARN_TOO_LONG",
            severity: "warning",
            penalty_or_bonus: -10,
            evidence: vec![],
            actual_val: words_count,
            target_val: 750,
        });
    } else {
        audit_passed.push(AuditPoint {
            code: "OK_VOLUME",
            severity: "good",
            penalty_or_bonus: 10,
            evidence: vec![],
            actual_val: words_count,
            target_val: expected_words,
        });
    }

    if sections.long_paragraphs_cnt >= 2 && sections.bullet_lines_cnt < 3 && !role_cfg.accept_incomplete_resumes {
        structure_score -= 20;
        audit_issues.push(AuditPoint {
            code: "WARN_WALL_OF_TEXT",
            severity: "warning",
            penalty_or_bonus: -10,
            evidence: vec![],
            actual_val: sections.long_paragraphs_cnt,
            target_val: 0,
        });
    }

    let years_found: Vec<String> = YEAR_RE
        .find_iter(&sections.full_low)
        .map(|m| m.as_str().to_string())
        .take(4)
        .collect();

    let mut numeric_years: Vec<i32> = ONLY_YEAR_NUM_RE
        .find_iter(&sections.full_low)
        .filter_map(|m| m.as_str().parse::<i32>().ok())
        .filter(|&y| y >= 1995 && y <= 2026)
        .collect();
    numeric_years.sort_unstable();
    numeric_years.dedup();

    let mut max_gap = 0;
    let mut gap_pair = String::new();
    for w in numeric_years.windows(2) {
        let diff = w[1] - w[0];
        if diff > max_gap {
            max_gap = diff;
            gap_pair = format!("{} → {}", w[0], w[1]);
        }
    }

    if max_gap >= 3 && !role_cfg.accept_incomplete_resumes {
        structure_score -= 22;
        audit_issues.push(AuditPoint {
            code: "WARN_EMPLOYMENT_GAP",
            severity: "warning",
            penalty_or_bonus: -12,
            evidence: vec![gap_pair],
            actual_val: max_gap as usize,
            target_val: 1,
        });
    }

    if years_found.is_empty() && !role_cfg.accept_incomplete_resumes {
        structure_score -= 30;
        audit_issues.push(AuditPoint {
            code: "ERR_NO_DATES",
            severity: "critical",
            penalty_or_bonus: -15,
            evidence: vec![],
            actual_val: 0,
            target_val: 2,
        });
    } else if !years_found.is_empty() {
        audit_passed.push(AuditPoint {
            code: "OK_CHRONOLOGY",
            severity: "good",
            penalty_or_bonus: 10,
            evidence: years_found,
            actual_val: 1,
            target_val: 1,
        });
    }

    if (!sections.has_explicit_exp_header || !sections.has_explicit_skills_header) && !role_cfg.accept_incomplete_resumes {
        structure_score -= 18;
        audit_issues.push(AuditPoint {
            code: "WARN_NO_STANDARD_HEADERS",
            severity: "warning",
            penalty_or_bonus: -8,
            evidence: vec![],
            actual_val: (sections.has_explicit_exp_header as usize) + (sections.has_explicit_skills_header as usize),
            target_val: 2,
        });
    } else if sections.has_explicit_exp_header && sections.has_explicit_skills_header {
        audit_passed.push(AuditPoint {
            code: "OK_STANDARD_HEADERS",
            severity: "good",
            penalty_or_bonus: 8,
            evidence: vec![],
            actual_val: 2,
            target_val: 2,
        });
    }

    let is_commercial_or_mgmt = [
        "продаж", "маркетинг", "менеджер", "продюсер", "руководитель", "директор", "бизнес", "финанс"
    ]
    .iter()
    .any(|k| role_cfg.title.to_lowercase().contains(k));

    let mut contextual_metrics: Vec<String> = Vec::new();
    let mut naked_numbers_cnt: usize = 0;

    for chunk in resume_text.split(|c| c == '\n' || c == '.' || c == ';') {
        let line = chunk.split_whitespace().collect::<Vec<_>>().join(" ");
        let low_line = line.to_lowercase().replace('ё', "е");
        if low_line.chars().count() < 12 || NOISE_NUM_RE.is_match(&low_line) {
            continue;
        }
        if CONTEXT_METRIC_RE.is_match(&low_line) {
            let has_action_context = ACTION_RE.is_match(&low_line)
                || [
                    "команд", "бюджет", "выручк", "конверс", "срок", "нагрузк", "трафик",
                    "sla", "uptime", "оборот", "чек", "экономи", "ускор", "сократ", "вырос",
                    "рост", "сниз", "масштаб", "объем", "объём", "поток", "парк", "штат"
                ]
                .iter()
                .any(|ctx| low_line.contains(ctx));

            if has_action_context {
                let snippet: String = line.chars().take(58).collect();
                contextual_metrics.push(snippet);
            } else {
                naked_numbers_cnt += 1;
            }
        }
    }

    let metrics_cnt = contextual_metrics.len();
    let required_metrics = if role_cfg.accept_incomplete_resumes {
        0
    } else if is_commercial_or_mgmt {
        if grade == "senior" { 4 } else { 3 }
    } else if grade == "senior" {
        3
    } else {
        2
    };

    if required_metrics > 0 {
        if metrics_cnt == 0 && naked_numbers_cnt > 0 {
            impact_score -= 32;
            audit_issues.push(AuditPoint {
                code: "WARN_NAKED_NUMBERS",
                severity: "warning",
                penalty_or_bonus: -15,
                evidence: vec![],
                actual_val: naked_numbers_cnt,
                target_val: required_metrics,
            });
        } else if metrics_cnt == 0 {
            let pen = if is_commercial_or_mgmt { -22 } else { -14 };
            impact_score -= if is_commercial_or_mgmt { 42 } else { 26 };
            audit_issues.push(AuditPoint {
                code: if is_commercial_or_mgmt { "ERR_NO_METRICS" } else { "WARN_NO_SCALE_CONTEXT" },
                severity: if is_commercial_or_mgmt { "critical" } else { "warning" },
                penalty_or_bonus: pen,
                evidence: vec![],
                actual_val: 0,
                target_val: required_metrics,
            });
        } else if metrics_cnt < required_metrics {
            impact_score -= 18;
            audit_issues.push(AuditPoint {
                code: "WARN_FEW_METRICS",
                severity: "warning",
                penalty_or_bonus: -10,
                evidence: contextual_metrics.into_iter().take(2).collect(),
                actual_val: metrics_cnt,
                target_val: required_metrics,
            });
        } else {
            audit_passed.push(AuditPoint {
                code: "OK_METRICS",
                severity: "good",
                penalty_or_bonus: 15,
                evidence: contextual_metrics.into_iter().take(3).collect(),
                actual_val: metrics_cnt,
                target_val: required_metrics,
            });
        }
    } else if metrics_cnt >= 1 {
        audit_passed.push(AuditPoint {
            code: "OK_METRICS",
            severity: "good",
            penalty_or_bonus: 12,
            evidence: contextual_metrics.into_iter().take(2).collect(),
            actual_val: metrics_cnt,
            target_val: 1,
        });
    }

    let round_fakes: Vec<String> = ROUND_FAKE_RE
        .find_iter(&clean_flat)
        .map(|m| m.as_str().to_string())
        .take(3)
        .collect();
    if round_fakes.len() >= 2 {
        impact_score -= 22;
        audit_issues.push(AuditPoint {
            code: "WARN_FAKE_ROUND_METRICS",
            severity: "warning",
            penalty_or_bonus: -12,
            evidence: round_fakes,
            actual_val: 2,
            target_val: 0,
        });
    }

    let toxic_matches: Vec<String> = TOXIC_HR_RE
        .find_iter(&sections.full_low)
        .map(|m| m.as_str().to_string())
        .take(3)
        .collect();
    if !toxic_matches.is_empty() {
        impact_score -= 35;
        audit_issues.push(AuditPoint {
            code: "ERR_TOXIC_HR_PHRASES",
            severity: "critical",
            penalty_or_bonus: -20,
            evidence: toxic_matches,
            actual_val: 0,
            target_val: 0,
        });
    }

    let action_matches: Vec<String> = ACTION_RE
        .find_iter(&clean_flat)
        .map(|m| m.as_str().to_lowercase())
        .collect();
    let actions_cnt = action_matches.len();
    let passive_matches: Vec<String> = PASSIVE_RE
        .find_iter(&clean_flat)
        .map(|m| m.as_str().to_lowercase())
        .take(3)
        .collect();

    if actions_cnt < 3 {
        impact_score -= 20;
        audit_issues.push(AuditPoint {
            code: "WARN_PASSIVE_VERBS",
            severity: "warning",
            penalty_or_bonus: -11,
            evidence: passive_matches,
            actual_val: actions_cnt,
            target_val: 4,
        });
    } else {
        let mut unique_actions: Vec<String> = Vec::new();
        for a in action_matches {
            if !unique_actions.contains(&a) {
                unique_actions.push(a);
            }
            if unique_actions.len() >= 4 {
                break;
            }
        }
        audit_passed.push(AuditPoint {
            code: "OK_VERBS",
            severity: "good",
            penalty_or_bonus: 10,
            evidence: unique_actions,
            actual_val: actions_cnt,
            target_val: 3,
        });
    }

    let found_cliches: Vec<String> = role_cfg
        .weak_cliches
        .iter()
        .filter(|c| sections.full_low.contains(c.as_str()))
        .take(4)
        .cloned()
        .collect();

    if !found_cliches.is_empty() {
        impact_score -= (found_cliches.len() as i32) * 8;
        audit_issues.push(AuditPoint {
            code: "WARN_CLICHES",
            severity: "warning",
            penalty_or_bonus: -((found_cliches.len() as i32) * 4),
            evidence: found_cliches,
            actual_val: 0,
            target_val: 0,
        });
    }

    let mut missing_vac_kw: Vec<String> = Vec::new();
    let mut vacancy_coverage_pct: Option<i32> = None;

    if vacancy_text.trim().len() >= 40 {
        let vac_low = vacancy_text.to_lowercase().replace('ё', "е");
        let mut vac_freq: HashMap<String, (String, usize)> = HashMap::new();
        let mut vac_stems = HashSet::new();

        for m in TOKEN_RE.find_iter(&vac_low) {
            let raw_w = m.as_str();
            if raw_w.chars().count() >= 4 && !raw_w.chars().all(|c| c.is_ascii_digit()) {
                let st = stem_word(raw_w, &ru, &en, &es, &fr);
                vac_stems.insert(st.clone());
                if !full_stems.contains(&st) {
                    vac_freq
                        .entry(st)
                        .and_modify(|e| e.1 += 1)
                        .or_insert((raw_w.to_string(), 1));
                }
            }
        }

        let overlap = full_stems.intersection(&vac_stems).count();
        let cov = ((overlap as f64) / (vac_stems.len().max(1) as f64) * 100.0) as i32;
        vacancy_coverage_pct = Some(cov);

        let mut sorted_kw: Vec<(String, usize)> = vac_freq.into_values().collect();
        sorted_kw.sort_by(|a, b| b.1.cmp(&a.1));
        missing_vac_kw = sorted_kw.into_iter().take(8).map(|(w, _)| w).collect();

        let res_w: Vec<&str> = TOKEN_RE.find_iter(&sections.full_low).map(|m| m.as_str()).collect();
        let vac_w: Vec<&str> = TOKEN_RE.find_iter(&vac_low).map(|m| m.as_str()).collect();
        if res_w.len() >= 20 && vac_w.len() >= 20 {
            let vac_shingles: HashSet<String> = vac_w
                .windows(4)
                .map(|w| w.join(" "))
                .filter(|s| s.chars().count() >= 18)
                .collect();
            let copied_cnt = res_w
                .windows(4)
                .map(|w| w.join(" "))
                .filter(|s| vac_shingles.contains(s))
                .collect::<HashSet<_>>()
                .len();
            if copied_cnt >= 3 {
                role_fit_score -= 35;
                audit_issues.push(AuditPoint {
                    code: "ERR_VACANCY_COPYPASTE",
                    severity: "critical",
                    penalty_or_bonus: -22,
                    evidence: vec![],
                    actual_val: copied_cnt,
                    target_val: 0,
                });
            }
        }

        if cov < 16 {
            role_fit_score -= 40;
            audit_issues.push(AuditPoint {
                code: "ERR_LOW_VACANCY_MATCH",
                severity: "critical",
                penalty_or_bonus: -24,
                evidence: vec![],
                actual_val: cov.max(0) as usize,
                target_val: 30,
            });
        } else if cov < 28 {
            role_fit_score -= 20;
            audit_issues.push(AuditPoint {
                code: "WARN_MID_VACANCY_MATCH",
                severity: "warning",
                penalty_or_bonus: -12,
                evidence: vec![],
                actual_val: cov.max(0) as usize,
                target_val: 30,
            });
        } else {
            audit_passed.push(AuditPoint {
                code: "OK_VACANCY_MATCH",
                severity: "good",
                penalty_or_bonus: 15,
                evidence: vec![],
                actual_val: cov.max(0) as usize,
                target_val: 28,
            });
        }
    }

    parsing_score = parsing_score.clamp(10, 100);
    role_fit_score = role_fit_score.clamp(10, 100);
    impact_score = impact_score.clamp(10, 100);
    structure_score = structure_score.clamp(10, 100);

    let weighted = (parsing_score as f64 * 0.20)
        + (role_fit_score as f64 * 0.30)
        + (impact_score as f64 * 0.30)
        + (structure_score as f64 * 0.20);
    let score = (weighted.round() as i32).clamp(12, 98);

    let critical_cnt = audit_issues.iter().filter(|i| i.severity == "critical").count();
    let warning_cnt = audit_issues.iter().filter(|i| i.severity == "warning").count();

    let (verdict_code, verdict_color) = if score >= 82 && critical_cnt == 0 && warning_cnt <= 1 {
        ("YES", "green")
    } else if score >= 52 && critical_cnt <= 1 {
        ("BORDERLINE", "amber")
    } else {
        ("NO", "red")
    };

    ScanResponse {
        verdict_code,
        verdict_color,
        score,
        sub_scores: SubScores {
            parsing: parsing_score,
            role_fit: role_fit_score,
            impact: impact_score,
            structure: structure_score,
        },
        detected_role: role_cfg.title.clone(),
        detected_grade_code: grade,
        accept_incomplete: role_cfg.accept_incomplete_resumes,
        sample_size: role_cfg.total_real_vacancies,
        is_non_russian_resume: sections.is_non_russian,
        audit_issues,
        audit_passed,
        words_count,
        expected_words,
        metrics_found: metrics_cnt,
        actions_found: actions_cnt,
        matched_markers: matched_cnt,
        total_markers_checked,
        vacancy_coverage_pct,
        missing_vacancy_keywords: missing_vac_kw,
    }
}

async fn index_handler() -> Html<String> {
    Html(render_public_html())
}

async fn health_handler() -> &'static str {
    "OK"
}

async fn admin_page_handler() -> Html<String> {
    let cfg = PARTNER_CFG.read().unwrap().clone();
    let html = format!(
        r#"<!DOCTYPE html>
<html lang="ru">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>Настройки партнёра — ATS-Чекер</title>
  <script src="https://cdn.tailwindcss.com"></script>
</head>
<body class="bg-[#0b0f19] text-slate-200 min-h-screen flex items-center justify-center p-4">
  <div class="w-full max-w-xl bg-[#111827] border border-gray-800 rounded-2xl p-6 sm:p-8 shadow-2xl">
    <div class="flex items-center justify-between mb-6">
      <h1 class="text-xl font-bold text-white">Настройки партнёрского лендинга</h1>
      <a href="/" class="text-xs text-indigo-400 hover:underline">← На лендинг</a>
    </div>
    <form id="admForm" class="space-y-4">
      <div class="grid grid-cols-1 sm:grid-cols-2 gap-4">
        <div>
          <label class="block text-xs uppercase text-slate-400 mb-1">Текущий пароль *</label>
          <input type="password" id="pass" required placeholder="Введите текущий пароль" class="w-full rounded-xl bg-[#0b0f19] border border-gray-700 px-3.5 py-2.5 text-sm text-white" />
        </div>
        <div>
          <label class="block text-xs uppercase text-slate-400 mb-1">Новый пароль (необязательно)</label>
          <input type="password" id="newPass" minlength="8" placeholder="Мин. 8 символов для смены" class="w-full rounded-xl bg-[#0b0f19] border border-gray-700 px-3.5 py-2.5 text-sm text-white" />
        </div>
      </div>
      <div>
        <label class="block text-xs uppercase text-slate-400 mb-1">Реферальная ссылка на кнопки CTA</label>
        <input type="url" id="ctaUrl" required value="{cta}" placeholder="https://otklikgo.ru/?ref=partner123" class="w-full rounded-xl bg-[#0b0f19] border border-gray-700 px-3.5 py-2.5 text-sm text-white" />
      </div>
      <div class="grid grid-cols-1 sm:grid-cols-2 gap-4">
        <div>
          <label class="block text-xs uppercase text-slate-400 mb-1">Google Search Console (content)</label>
          <input type="text" id="gsc" value="{gsc}" placeholder="Код из meta name=google-site-verification" class="w-full rounded-xl bg-[#0b0f19] border border-gray-700 px-3.5 py-2.5 text-sm text-white" />
        </div>
        <div>
          <label class="block text-xs uppercase text-slate-400 mb-1">Яндекс.Вебмастер (content)</label>
          <input type="text" id="ymw" value="{ymw}" placeholder="Код из meta name=yandex-verification" class="w-full rounded-xl bg-[#0b0f19] border border-gray-700 px-3.5 py-2.5 text-sm text-white" />
        </div>
      </div>
      <div class="grid grid-cols-1 sm:grid-cols-2 gap-4">
        <div>
          <label class="block text-xs uppercase text-slate-400 mb-1">ID Яндекс.Метрики (число)</label>
          <input type="text" id="ymId" value="{ym_id}" placeholder="Например: 98765432" class="w-full rounded-xl bg-[#0b0f19] border border-gray-700 px-3.5 py-2.5 text-sm text-white" />
        </div>
        <div>
          <label class="block text-xs uppercase text-slate-400 mb-1">Google Analytics 4 (G-XXXX)</label>
          <input type="text" id="gaId" value="{ga_id}" placeholder="Например: G-ABC123XYZ" class="w-full rounded-xl bg-[#0b0f19] border border-gray-700 px-3.5 py-2.5 text-sm text-white" />
        </div>
      </div>
      <button type="submit" class="w-full py-3 rounded-xl bg-indigo-600 hover:bg-indigo-500 text-white font-semibold text-sm transition">
        Сохранить настройки
      </button>
    </form>
    <div id="msg" class="hidden mt-4 p-3 rounded-xl text-sm"></div>
  </div>
  <script>
    document.getElementById("admForm").addEventListener("submit", async (e) => {{
      e.preventDefault();
      const msg = document.getElementById("msg");
      const resp = await fetch("/api/admin/save", {{
        method: "POST",
        headers: {{ "Content-Type": "application/json" }},
        body: JSON.stringify({{
          password: document.getElementById("pass").value,
          new_password: document.getElementById("newPass").value,
          cta_url: document.getElementById("ctaUrl").value,
          google_verification: document.getElementById("gsc").value,
          yandex_verification: document.getElementById("ymw").value,
          yandex_metrika_id: document.getElementById("ymId").value,
          ga_measurement_id: document.getElementById("gaId").value
        }})
      }});
      const data = await resp.json();
      msg.classList.remove("hidden");
      if (resp.ok) {{
        msg.className = "mt-4 p-3 rounded-xl text-sm bg-emerald-500/15 border border-emerald-500/30 text-emerald-300";
        msg.textContent = data.password_changed ? "Настройки и новый пароль сохранены!" : "Настройки сохранены и применены на лендинге.";
        document.getElementById("newPass").value = "";
      }} else {{
        msg.className = "mt-4 p-3 rounded-xl text-sm bg-rose-500/15 border border-rose-500/30 text-rose-300";
        msg.textContent = data.detail || "Ошибка сохранения";
      }}
    }});
  </script>
</body>
</html>"#,
        cta = cfg.cta_url,
        gsc = cfg.google_verification,
        ymw = cfg.yandex_verification,
        ym_id = cfg.yandex_metrika_id,
        ga_id = cfg.ga_measurement_id
    );
    Html(html)
}

#[derive(Deserialize)]
struct AdminSaveReq {
    password: String,
    #[serde(default)]
    new_password: String,
    cta_url: String,
    google_verification: String,
    yandex_verification: String,
    yandex_metrika_id: String,
    ga_measurement_id: String,
}

async fn admin_save_handler(
    ConnectInfo(addr): ConnectInfo<SocketAddr>,
    headers: HeaderMap,
    Json(payload): Json<AdminSaveReq>,
) -> impl IntoResponse {
    let client_ip = extract_client_ip(&headers, addr);
    if check_rate_limit(&format!("adm_{}", client_ip), 5, 30).is_err() {
        return (
            StatusCode::TOO_MANY_REQUESTS,
            Json(serde_json::json!({"detail": "Слишком много попыток входа. Подождите минуту."})),
        )
            .into_response();
    }

    let current_pass = PARTNER_CFG.read().unwrap().admin_password.clone();
    if payload.password != current_pass {
        return (
            StatusCode::UNAUTHORIZED,
            Json(serde_json::json!({"detail": "Неверный текущий пароль администратора."})),
        )
            .into_response();
    }

    let trimmed_new = payload.new_password.trim();
    let mut password_changed = false;
    let final_password = if !trimmed_new.is_empty() {
        if trimmed_new.chars().count() < 8 || trimmed_new.len() > 128 {
            return (
                StatusCode::BAD_REQUEST,
                Json(serde_json::json!({"detail": "Новый пароль должен быть от 8 до 128 символов."})),
            )
                .into_response();
        }
        password_changed = true;
        trimmed_new.to_string()
    } else {
        current_pass
    };

    let clean_url = match sanitize_url(&payload.cta_url) {
        Some(u) => u,
        None => {
            return (
                StatusCode::BAD_REQUEST,
                Json(serde_json::json!({"detail": "Ссылка должна начинаться с http:// или https://"})),
            )
                .into_response();
        }
    };

    let ym_digits: String = payload
        .yandex_metrika_id
        .trim()
        .chars()
        .filter(|c| c.is_ascii_digit())
        .take(15)
        .collect();

    let new_cfg = PartnerConfig {
        admin_password: final_password,
        cta_url: clean_url,
        google_verification: sanitize_token(&payload.google_verification, 80),
        yandex_verification: sanitize_token(&payload.yandex_verification, 80),
        yandex_metrika_id: ym_digits,
        ga_measurement_id: sanitize_token(&payload.ga_measurement_id, 24),
    };

    if let Ok(json_str) = serde_json::to_string_pretty(&new_cfg) {
        let _ = fs::write(CONFIG_PATH, json_str);
    }
    *PARTNER_CFG.write().unwrap() = new_cfg;

    (
        StatusCode::OK,
        Json(serde_json::json!({"status": "ok", "password_changed": password_changed})),
    )
        .into_response()
}

async fn scan_handler(
    ConnectInfo(addr): ConnectInfo<SocketAddr>,
    headers: HeaderMap,
    mut multipart: Multipart,
) -> impl IntoResponse {
    let client_ip = extract_client_ip(&headers, addr);
    if let Err(reason) = check_rate_limit(&client_ip, 3, 12) {
        return (
            StatusCode::TOO_MANY_REQUESTS,
            Json(serde_json::json!({"detail": reason})),
        )
            .into_response();
    }

    let _permit = match CONCURRENCY_LIMIT.try_acquire() {
        Ok(p) => p,
        Err(_) => {
            return (
                StatusCode::SERVICE_UNAVAILABLE,
                Json(serde_json::json!({"detail": "SERVER_BUSY"})),
            )
                .into_response();
        }
    };

    let mut resume_text = String::new();
    let mut vacancy_text = String::new();
    let mut grade = String::from("auto");
    let mut is_scan = false;
    let mut complex_layout = false;
    let mut hidden_text_hack = false;
    let mut honeypot = String::new();
    let mut render_ts: u64 = 0;

    while let Ok(Some(field)) = multipart.next_field().await {
        let name = field.name().unwrap_or("").to_string();
        if let Ok(txt) = field.text().await {
            match name.as_str() {
                "resume_text" => resume_text = txt,
                "vacancy_text" => vacancy_text = txt,
                "grade" => grade = txt,
                "is_scan" => is_scan = txt == "true",
                "complex_layout" => complex_layout = txt == "true",
                "hidden_text_hack" => hidden_text_hack = txt == "true",
                "website_url" => honeypot = txt,
                "render_ts" => render_ts = txt.parse::<u64>().unwrap_or(0),
                _ => {}
            }
        }
    }

    let now_ms = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_millis() as u64;
    if !honeypot.trim().is_empty() || (render_ts > 0 && now_ms.saturating_sub(render_ts) < 1100) {
        return (
            StatusCode::TOO_MANY_REQUESTS,
            Json(serde_json::json!({"detail": "BOT_DETECTED"})),
        )
            .into_response();
    }

    if resume_text.trim().is_empty() && !is_scan {
        return (
            StatusCode::BAD_REQUEST,
            Json(serde_json::json!({"detail": "EMPTY_INPUT"})),
        )
            .into_response();
    }

    let alpha_cnt = resume_text.chars().filter(|c| c.is_alphabetic()).count();
    if !is_scan && (alpha_cnt < 45 || (alpha_cnt as f64) / (resume_text.len().max(1) as f64) < 0.45) {
        return (
            StatusCode::BAD_REQUEST,
            Json(serde_json::json!({"detail": "INVALID_TEXT_NOISE"})),
        )
            .into_response();
    }

    let res = analyze(&resume_text, &vacancy_text, &grade, is_scan, complex_layout, hidden_text_hack);
    (StatusCode::OK, Json(res)).into_response()
}

#[tokio::main]
async fn main() {
    let _ = BENCHMARKS.len();
    let startup_pass = PARTNER_CFG.read().unwrap().admin_password.clone();
    let app = Router::new()
        .route("/", get(index_handler))
        .route("/health", get(health_handler))
        .route("/admin", get(admin_page_handler))
        .route("/api/admin/save", post(admin_save_handler))
        .route("/api/scan", post(scan_handler))
        .layer(DefaultBodyLimit::max(256 * 1024));

    let listener = tokio::net::TcpListener::bind("0.0.0.0:8090").await.unwrap();
    println!("OtklikGo Partner ATS Scanner listening on 0.0.0.0:8090");
    println!("Admin panel: http://127.0.0.1:8090/admin | Password: {}", startup_pass);
    axum::serve(listener, app.into_make_service_with_connect_info::<SocketAddr>())
        .await
        .unwrap();
}
