#!/usr/bin/env python3
"""Genera docs/index.html leggendo direttamente i 30 moduli Lean di Analisi1/."""

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROOFS_TEX = ROOT / "proofs" / "dimostrazioni.tex"
OUT = ROOT / "docs" / "index.html"
OUT_TEX = ROOT / "docs" / "dimostrazioni.tex"
OUT.parent.mkdir(parents=True, exist_ok=True)


def md_lists_to_latex(s: str) -> str:
    """Converte **grassetto**, liste '- ' / '1. ', $$...$$ e virgolette in LaTeX pulito."""
    # Converte blocchi display math $$...$$ in \[...\]
    s = re.sub(r'\$\$([\s\S]*?)\$\$', lambda m: r"\[" + m.group(1) + r"\]", s)
    # Converte **grassetto** in \textbf{...}
    s = re.sub(r'\*\*([^*]+)\*\*', r'\\textbf{\1}', s)
    # Converte virgolette dritte attorno a parole in virgolette LaTeX
    s = re.sub(r'"([^"\n]+)"', r"``\1''", s)
    lines = s.splitlines()
    out = []
    list_env = None
    for line in lines:
        m_ul = re.match(r'^\s*-\s+(.*)$', line)
        m_ol = re.match(r'^\s*\d+\.\s+(.*)$', line)
        if m_ul:
            if list_env != "itemize":
                if list_env:
                    out.append(f"\\end{{{list_env}}}")
                out.append(r"\begin{itemize}")
                list_env = "itemize"
            out.append(r"  \item " + m_ul.group(1))
        elif m_ol:
            if list_env != "enumerate":
                if list_env:
                    out.append(f"\\end{{{list_env}}}")
                out.append(r"\begin{enumerate}")
                list_env = "enumerate"
            out.append(r"  \item " + m_ol.group(1))
        else:
            if list_env:
                out.append(f"\\end{{{list_env}}}")
                list_env = None
            out.append(line)
    if list_env:
        out.append(f"\\end{{{list_env}}}")
    return "\n".join(out)


def read_versions() -> tuple[str, str]:
    """Legge le versioni di Lean e Mathlib da lean-toolchain e lakefile.toml."""
    tc = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    lean_ver = tc.split(":", 1)[1].strip() if ":" in tc else tc
    lf = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    m = re.search(r'name\s*=\s*"mathlib"[\s\S]*?rev\s*=\s*"([^"]+)"', lf)
    mathlib_ver = m.group(1) if m else lean_ver
    return lean_ver, mathlib_ver


def parse_proofs_tex(path: Path) -> dict[str, dict[str, str]]:
    """Legge i blocchi %% NODE Nxx da proofs/dimostrazioni.tex."""
    text = path.read_text(encoding="utf-8")
    parts = re.split(r'^%% NODE (N\d+)\s*$', text, flags=re.MULTILINE)
    result: dict[str, dict[str, str]] = {}
    for i in range(1, len(parts), 2):
        nid = parts[i].strip()
        body = parts[i + 1]
        m_title = re.search(r'^%% TITLE\s+(.*)$', body, flags=re.MULTILINE)
        m_stmt = re.search(r'^%% STATEMENT\s*\n(.*?)^%% PROOF\s*\n(.*)$', body, flags=re.MULTILINE | re.DOTALL)
        if not (m_title and m_stmt):
            raise ValueError(f"Blocco malformato per {nid} in {path}")
        title_tex = m_title.group(1).strip()
        stmt_tex = m_stmt.group(1).strip()
        proof_tex = m_stmt.group(2).strip()
        title_clean = md_lists_to_latex(title_tex)
        stmt_clean = md_lists_to_latex(stmt_tex)
        proof_clean = md_lists_to_latex(proof_tex)
        raw_tex = (
            f"\\begin{{theorem}}[{title_clean}]\n{stmt_clean}\n\\end{{theorem}}\n\n"
            f"\\begin{{proof}}\n{proof_clean}\n\\end{{proof}}"
        )
        result[nid] = {
            "titleTex": title_tex,
            "titleLatex": title_clean,
            "statementTex": stmt_tex,
            "proofTex": proof_tex,
            "rawTex": raw_tex,
        }
    return result

# Coordinate SVG fedeli alla disposizione dell'immagine originale
# Palette per gruppo semantico (come nel diagramma)
# blue: fondamenti ℝ | green: successioni | orange: topologia/continuità
# red: calcolo differenziale | teal: integrali | purple: EDO
NODES = [
    # Sezione 1 · dalla completezza di ℝ
    {"id": "N01", "file": "Analisi1/Sez1/N01_Completezza.lean", "sez": 1, "cat": "blue",
     "x": 20, "y": 46, "w": 210, "h": 62,
     "lines": ["Completezza", "(esiste il sup)"],
     "title": "Completezza di ℝ (esistenza del sup)",
     "statement": "Ogni insieme S ⊆ ℝ non vuoto e superiormente limitato ammette estremo superiore (sup S). Per simmetria (su -S), ogni insieme non vuoto e inferiormente limitato ammette estremo inferiore (inf S).",
     "note": "Radice dell'intero ramo fondazionale. Usa isLUB_csSup su ℝ di Mathlib come assioma di completezza incapsulato."},
    {"id": "N02", "file": "Analisi1/Sez1/N02_Archimede.lean", "sez": 1, "cat": "blue",
     "x": 266, "y": 46, "w": 210, "h": 62,
     "lines": ["Archimede"],
     "title": "Proprietà di Archimede",
     "statement": "Per ogni x ∈ ℝ esiste n ∈ ℕ con x < n. Equivalentemente: per ogni ε > 0 esiste n > 0 con 1/n < ε, e se x > 0 per ogni y esiste n con y < n·x.",
     "note": "Dimostrata per assurdo applicando completezza_sup all'insieme dei numeri naturali ℕ ⊆ ℝ."},
    {"id": "N03", "file": "Analisi1/Sez1/N03_DensitaQ.lean", "sez": 1, "cat": "blue",
     "x": 512, "y": 46, "w": 210, "h": 62,
     "lines": ["Densità di ℚ"],
     "title": "Densità di ℚ in ℝ",
     "statement": "Per ogni coppia di reali x < y esiste un numero razionale q ∈ ℚ tale che x < q < y.",
     "note": "Sceglie n > 0 con 1/n < y - x via proprietà di Archimede (N02), poi un intero k tale che n·x < k ≤ n·x + 1."},
    {"id": "N04", "file": "Analisi1/Sez1/N04_BernoulliLimiti.lean", "sez": 1, "cat": "blue",
     "x": 758, "y": 46, "w": 210, "h": 62,
     "lines": ["Bernoulli ⇒", "aⁿ, ⁿ√a, aⁿ/n!"],
     "title": "Disuguaglianza di Bernoulli e limiti notevoli",
     "statement": "Per x ≥ -1 e n ∈ ℕ: 1 + n·x ≤ (1 + x)ⁿ. Da questa seguono: aⁿ → +∞ (a > 1), aⁿ → 0 (|a| < 1), a^(1/n) → 1 (a > 0) e aⁿ/n! → 0 (∀ a ∈ ℝ).",
     "note": "La disuguaglianza di Bernoulli è puramente induttiva; i limiti aⁿ → +∞, aⁿ → 0 e aⁿ/n! → 0 usano proprieta_archimedea (N02)."},
    {"id": "N05", "file": "Analisi1/Sez1/N05_MonotonaRegolare.lean", "sez": 1, "cat": "green",
     "x": 266, "y": 144, "w": 210, "h": 62,
     "lines": ["Monotona ⇒", "regolare"],
     "title": "Regolarità delle successioni monotone",
     "statement": "Ogni successione monotona converge al proprio sup/inf (se limitata) oppure diverge a ±∞. Include anche i limiti destro/sinistro delle funzioni monotone (solo discontinuità di salto).",
     "note": "Deduce tutti i risultati direttamente da completezza_sup e completezza_inf (N01)."},
    {"id": "N06", "file": "Analisi1/Sez1/N06_BolzanoWeierstrass.lean", "sez": 1, "cat": "green",
     "x": 20, "y": 144, "w": 210, "h": 62,
     "lines": ["Bolzano–", "Weierstrass"],
     "title": "Teorema di Bolzano–Weierstrass",
     "statement": "Ogni successione reale limitata ammette una sottosuccessione convergente.",
     "note": "Dimostrazione classica tramite i punti di picco: estrae sempre una sottosuccessione monotona e applica N05."},
    {"id": "N07", "file": "Analisi1/Sez1/N07_NumeroE.lean", "sez": 1, "cat": "green",
     "x": 512, "y": 144, "w": 210, "h": 62,
     "lines": ["(1 + 1/n)ⁿ → e"],
     "title": "Esistenza e limite del numero di Nepero e",
     "statement": "La successione aₙ = (1 + 1/(n+1))^(n+1) è crescente, bₙ = (1 + 1/(n+1))^(n+2) è decrescente, e aₙ converge a un limite finito e ∈ [2, 4] coincidente con exp(1).",
     "note": "Sia la monotonia di aₙ sia quella di bₙ sono dimostrate via disuguaglianza di Bernoulli (N04); la convergenza via N05."},
    {"id": "N31", "file": "Analisi1/Sez1/N31_CriterioCauchy.lean", "sez": 1, "cat": "green",
     "x": 758, "y": 144, "w": 210, "h": 62,
     "lines": ["Criterio di", "Cauchy (ℝ)"],
     "title": "Criterio di Cauchy per le successioni reali",
     "statement": "Una successione reale (aₙ) converge a un limite finito L ∈ ℝ se e solo se è di Cauchy (∀ ε > 0, ∃ N, ∀ m, n ≥ N, |aₘ - aₙ| < ε).",
     "note": "Dimostra prima che ogni successione di Cauchy è limitata, poi estrae una sottosuccessione convergente con bolzano_weierstrass (N06) e trasferisce il limite all'intera successione."},

    # Sezione 2 · da Weierstrass alle derivate
    {"id": "N08", "file": "Analisi1/Sez2/N08_Weierstrass.lean", "sez": 2, "cat": "orange",
     "x": 20, "y": 274, "w": 210, "h": 62,
     "lines": ["Weierstrass", "(max e min)"],
     "title": "Teorema di Weierstrass (max e min)",
     "statement": "Ogni funzione continua f : ℝ → ℝ su un intervallo chiuso e limitato [a, b] (a ≤ b) è limitata e assume minimo e massimo assoluto su [a, b].",
     "note": "Prima dimostra la limitatezza per assurdo via Bolzano–Weierstrass (N06), poi usa completezza_sup (N01) ed estrae una successione massimizzante convergente."},
    {"id": "N09", "file": "Analisi1/Sez2/N09_RolleFermat.lean", "sez": 2, "cat": "red",
     "x": 266, "y": 274, "w": 210, "h": 62,
     "lines": ["Rolle", "(+ Fermat)"],
     "title": "Teorema di Fermat e Teorema di Rolle",
     "statement": "Fermat: in un estremo locale interno derivabile, f'(x₀) = 0. Rolle: se f è continua su [a, b], derivabile su (a, b) e f(a) = f(b), esiste c ∈ (a, b) con f'(c) = 0.",
     "note": "Rolle applica Weierstrass (N08) su [a, b]: se max o min cade all'interno, applica Fermat; altrimenti f è costante."},
    {"id": "N10", "file": "Analisi1/Sez2/N10_Lagrange.lean", "sez": 2, "cat": "red",
     "x": 512, "y": 274, "w": 210, "h": 62,
     "lines": ["Lagrange"],
     "title": "Teorema di Lagrange (valor medio)",
     "statement": "Se f è continua su [a, b] (a < b) e derivabile su (a, b), esiste c ∈ (a, b) tale che f'(c) = (f(b) - f(a)) / (b - a).",
     "note": "Applica Rolle (N09) alla funzione ausiliaria g(x) = f(x) - f(a) - m·(x - a)."},
    {"id": "N11", "file": "Analisi1/Sez2/N11_MonotoniaDerivata.lean", "sez": 2, "cat": "red",
     "x": 758, "y": 274, "w": 210, "h": 62,
     "lines": ["f' ≥ 0 ⇒ crescente,", "f' = 0 ⇒ costante"],
     "title": "Monotonia e costanza dal segno di f'",
     "statement": "Su [a, b] (continua, derivabile in (a, b)): f' ≥ 0 ⇒ crescente; f' > 0 ⇒ strettamente crescente; f' ≤ 0 ⇒ decrescente; f' = 0 ⇒ costante.",
     "note": "Dedotto direttamente da Lagrange (N10). Serve anche nel nodo Torricelli–Barrow (N22)."},
    {"id": "N13", "file": "Analisi1/Sez2/N13_DeLHopital.lean", "sez": 2, "cat": "red",
     "x": 20, "y": 362, "w": 210, "h": 62,
     "lines": ["de l'Hôpital"],
     "title": "Teorema di de l'Hôpital (forme 0/0 e ∞/∞)",
     "statement": "Se f'(x)/g'(x) → L con g' ≠ 0, allora f(x)/g(x) → L sia per la forma 0/0 (destra, sinistra, bilatero e a +∞) sia per la forma ∞/∞ (destra e a +∞).",
     "note": "Dimostrato direttamente applicando il rapporto di Cauchy (N12) su [a, x], [x, c] e [c, x], oltre al cambio t = 1/x per il caso 0/0 a +∞."},
    {"id": "N12", "file": "Analisi1/Sez2/N12_Cauchy.lean", "sez": 2, "cat": "red",
     "x": 266, "y": 362, "w": 210, "h": 62,
     "lines": ["Cauchy"],
     "title": "Teorema di Cauchy (valor medio generalizzato)",
     "statement": "Se f, g sono continue su [a, b] e derivabili su (a, b), esiste c ∈ (a, b) tale che (f(b) - f(a))·g'(c) = (g(b) - g(a))·f'(c). Se g' ≠ 0, allora g(b) ≠ g(a) e il rapporto coincide.",
     "note": "Applica Rolle (N09) a h(x) = (f(b) - f(a))·g(x) - (g(b) - g(a))·f(x)."},
    {"id": "N14", "file": "Analisi1/Sez2/N14_TappaBuchiTaylorLagrange.lean", "sez": 2, "cat": "red",
     "x": 512, "y": 362, "w": 210, "h": 62,
     "lines": ["Tappa-buchi,", "Taylor–Lagrange"],
     "title": "Teorema tappa-buchi e Taylor con resto di Lagrange",
     "statement": "Tappa-buchi: se f continua in x₀, derivabile in un intorno forato e f'(x) → L, allora f'(x₀) = L. Taylor–Lagrange (bilatero, a ≠ b): f(b) = Tₙ(f, a)(b) + f^(n+1)(c)·(b - a)^(n+1)/(n+1)! per qualche c tra a e b.",
     "note": "Tappa-buchi usa Lagrange (N10); Taylor–Lagrange importa e chiama direttamente teorema_rolle (N09) su Φ(t) = f(b) - Tₙ(f, t)(b) - K·(b - t)^(n+1)."},
    {"id": "N32", "file": "Analisi1/Sez2/N32_InversaContinuaDerivata.lean", "sez": 2, "cat": "red",
     "x": 758, "y": 362, "w": 210, "h": 62,
     "lines": ["Inversa: continuità", "e derivata"],
     "title": "Continuità e derivata della funzione inversa",
     "statement": "Per f strettamente crescente su [a, b]: continua ⇔ f([a, b]) = [f(a), f(b)]; la sua inversa g su [f(a), f(b)] esiste ed è continua; se f'(x₀) ≠ 0 allora g'(f(x₀)) = 1 / f'(x₀).",
     "note": "Usa teorema_valori_intermedi (N19) per la suriettività e la costruzione dell'inversa, poi il limite del rapporto incrementale per g'."},

    # Sezione 3 · dal segno del rapporto incrementale
    {"id": "N15", "file": "Analisi1/Sez3/N15_PermanenzaSegno.lean", "sez": 3, "cat": "orange",
     "x": 20, "y": 492, "w": 210, "h": 62,
     "lines": ["Permanenza", "del segno"],
     "title": "Teorema della permanenza del segno",
     "statement": "Se f → L > 0 allora definitivamente f(x) > 0 (e analogo per L < 0). Include la forma esplicita ε-δ per limiti forati e la versione inversa (f ≥ 0 ⇒ L ≥ 0).",
     "note": "Radice della sezione dedicata allo studio locale tramite il segno del rapporto incrementale."},
    {"id": "N16", "file": "Analisi1/Sez3/N16_CrescenteInX0.lean", "sez": 3, "cat": "red",
     "x": 266, "y": 492, "w": 210, "h": 62,
     "lines": ["f'(x₀) > 0 ⇒", "crescente in x₀"],
     "title": "Crescenza locale in x₀ da f'(x₀) > 0",
     "statement": "Se f'(x₀) > 0 esiste δ > 0 tale che f(x) < f(x₀) a sinistra e f(x₀) < f(x) a destra. Include l'inverso debole (monotona ⇒ f'(x₀) ≥ 0) e il lemma ponte le_of_deriv_pos_on_Ioo.",
     "note": "crescente_in_x0 applica la permanenza del segno (N15) al rapporto incrementale; il lemma ponte le_of_deriv_pos_on_Ioo usa completezza_sup (N01)."},
    {"id": "N17", "file": "Analisi1/Sez3/N17_TaylorPeano.lean", "sez": 3, "cat": "red",
     "x": 512, "y": 492, "w": 210, "h": 62,
     "lines": ["Taylor–Peano ⇒", "test pari/dispari"],
     "title": "Formula di Taylor–Peano e test pari/dispari",
     "statement": "(f(x) - Tₙ(f, x₀)(x)) / (x - x₀)ⁿ → 0 per x → x₀. Se f'(x₀) = … = f^(n-1)(x₀) = 0 e f^(n)(x₀) ≠ 0: n pari ⇒ estremo locale stretto; n dispari ⇒ crescenza/decrescenza locale (flesso se n ≥ 3).",
     "note": "Induzione su n usando le_of_deriv_pos_on_Ioo (N16); i test pari/dispari importano e chiamano direttamente permanenza_segno_pos_delta (N15)."},
    {"id": "N18", "file": "Analisi1/Sez3/N18_ConvessaInX0.lean", "sez": 3, "cat": "red",
     "x": 758, "y": 492, "w": 210, "h": 62,
     "lines": ["f''(x₀) > 0 ⇒", "convessa in x₀"],
     "title": "Convessità locale in x₀ da f''(x₀) > 0",
     "statement": "Se f''(x₀) > 0, in un intorno forato di x₀ il grafico di f sta strettamente sopra la retta tangente: f(x₀) + f'(x₀)·(x - x₀) < f(x). Analogo sotto per f''(x₀) < 0.",
     "note": "Applica test_pari_minimo (N17, n = 2) allo scarto g(x) = f(x) - f(x₀) - f'(x₀)·(x - x₀)."},

    # Sezione 4 · dalla continuità agli integrali e alle EDO
    {"id": "N19", "file": "Analisi1/Sez4/N19_BolzanoValoriIntermedi.lean", "sez": 4, "cat": "orange",
     "x": 20, "y": 622, "w": 210, "h": 62,
     "lines": ["Bolzano ⇒", "valori intermedi"],
     "title": "Teorema di Bolzano e dei valori intermedi",
     "statement": "Se f è continua su [a, b] con f(a) ≤ 0 ≤ f(b), esiste c ∈ [a, b] con f(c) = 0. Di conseguenza f assume ogni valore tra f(a) e f(b) e l'immagine f(I) di ogni intervallo è un intervallo.",
     "note": "Bolzano è dimostrato tramite completezza_sup (N01) applicato a {x ∈ [a, b] | f(x) ≤ 0}."},
    {"id": "N20", "file": "Analisi1/Sez4/N20_MediaIntegrale.lean", "sez": 4, "cat": "teal",
     "x": 266, "y": 622, "w": 210, "h": 62,
     "lines": ["Media", "integrale"],
     "title": "Teorema della media integrale",
     "statement": "Se f è continua su [a, b] (a < b), esiste c ∈ [a, b] tale che ∫ₐᵇ f(x) dx = f(c)·(b - a). Inoltre f([a, b]) = [min f, max f].",
     "note": "Usa Weierstrass (N08) per ottenere il minimo e il massimo di f su [a, b], poi il teorema dei valori intermedi (N19)."},
    {"id": "N21", "file": "Analisi1/Sez4/N21_TFC.lean", "sez": 4, "cat": "teal",
     "x": 512, "y": 622, "w": 210, "h": 62,
     "lines": ["TFC: F' = f"],
     "title": "Teorema Fondamentale del Calcolo (F' = f)",
     "statement": "Se f è continua su [a, b], la funzione integrale F(x) = ∫ₐˣ f(t) dt è continua su [a, b] e derivabile in ogni punto interno x₀ ∈ (a, b) con F'(x₀) = f(x₀).",
     "note": "Scrive (F(x) - F(x₀))/(x - x₀) = f(cₓ) via media integrale (N20) e manda x → x₀ per continuità."},
    {"id": "N22", "file": "Analisi1/Sez4/N22_TorricelliBarrow.lean", "sez": 4, "cat": "teal",
     "x": 758, "y": 622, "w": 210, "h": 62,
     "lines": ["Torricelli–", "Barrow"],
     "title": "Formula di Torricelli–Barrow",
     "statement": "Se f è continua su [a, b] e G è una primitiva di f (continua su [a, b], con G' = f su (a, b)), allora ∫ₐᵇ f(t) dt = G(b) - G(a).",
     "note": "Applica costante_di_deriv_zero (N11) alla differenza G - F, dove F' = f per TFC (N21)."},
    {"id": "N23", "file": "Analisi1/Sez4/N23_HeineCantor.lean", "sez": 4, "cat": "orange",
     "x": 20, "y": 710, "w": 210, "h": 62,
     "lines": ["Heine–Cantor"],
     "title": "Teorema di Heine–Cantor",
     "statement": "Ogni funzione continua su un intervallo chiuso e limitato [a, b] è uniformemente continua su [a, b] (fornisce anche la forma esplicita ε–δ).",
     "note": "Dimostrazione per assurdo che chiama direttamente bolzano_weierstrass (N06) per estrarre una sottosuccessione convergente."},
    {"id": "N24", "file": "Analisi1/Sez4/N24_ContinuaIntegrabile.lean", "sez": 4, "cat": "teal",
     "x": 266, "y": 710, "w": 210, "h": 62,
     "lines": ["Continua ⇒", "integrabile"],
     "title": "Funzione continua ⇒ integrabile (Darboux)",
     "statement": "Per ogni f continua su [a, b] e ogni ε > 0 esiste una partizione uniforme in n parti con S(f, n) - s(f, n) < ε (integrabilità di Darboux). Include anche il ponte a IntervalIntegrable di Mathlib.",
     "note": "Usa proprieta_archimedea (N02) per scegliere il passo, teorema_weierstrass (N08) per max e min sui sottointervalli e heine_cantor_eps_delta (N23) per limitarne l'oscillazione."},
    {"id": "N25", "file": "Analisi1/Sez4/N25_VariabiliSeparabili.lean", "sez": 4, "cat": "purple",
     "x": 512, "y": 710, "w": 210, "h": 62,
     "lines": ["Variabili", "separabili"],
     "title": "EDO a variabili separabili",
     "statement": "Per y'(t) = a(t)·b(y(t)) con b(y(t)) ≠ 0, se H' = 1/b e A' = a allora H(y(t)) - H(y(t₀)) = A(t) - A(t₀). Include anche l'implicazione inversa (verifica derivando la forma implicita).",
     "note": "Ottenuta applicando Torricelli–Barrow (N22) a H ∘ y e ad A."},
    {"id": "N26", "file": "Analisi1/Sez4/N26_PerPartiSostituzione.lean", "sez": 4, "cat": "teal",
     "x": 758, "y": 710, "w": 210, "h": 62,
     "lines": ["Per parti,", "sostituzione"],
     "title": "Integrazione per parti e per sostituzione",
     "statement": "Per parti: ∫ₐᵇ f·g' = f(b)g(b) - f(a)g(a) - ∫ₐᵇ f'·g. Sostituzione: ∫ₐᵇ f(g(x))·g'(x) dx = ∫_{g(a)}^{g(b)} f(u) du.",
     "note": "Per parti usa Torricelli–Barrow (N22) su f·g; per sostituzione combina il TFC (N21) e Torricelli–Barrow (N22) su F ∘ g."},
    {"id": "N33", "file": "Analisi1/Sez4/N33_MonotonaIntegrabile.lean", "sez": 4, "cat": "teal",
     "x": 20, "y": 798, "w": 210, "h": 62,
     "lines": ["Monotona ⇒", "integrabile"],
     "title": "Funzione monotona ⇒ integrabile (Darboux)",
     "statement": "Ogni funzione monotona (crescente o decrescente) su [a, b] è integrabile secondo Darboux (con somma telescopica S(f, n) - s(f, n) = (f(b) - f(a))·(b - a)/n < ε) e IntervalIntegrable.",
     "note": "Riutilizza direttamente sommaSuperiore/sommaInferiore definite in N24 e sceglie n tramite proprieta_archimedea (N02)."},
    {"id": "N34", "file": "Analisi1/Sez4/N34_IntegraliImpropri.lean", "sez": 4, "cat": "teal",
     "x": 266, "y": 798, "w": 210, "h": 62,
     "lines": ["Integrali impropri:", "Cauchy, confronto"],
     "title": "Integrali impropri: Cauchy, confronto, assoluta ⇒ semplice e campioni",
     "statement": "Criterio di Cauchy, criterio del confronto, convergenza assoluta ⇒ semplice, confronto asintotico e integrali campione ∫₁^∞ x^(-α) dx (α > 1) e ∫ₐᵇ (b - x)^(-α) dx (α < 1).",
     "note": "Combina monotona_limitata_converge_sup (N05), criterio_cauchy_converge (N31) e teorema_torricelli_barrow (N22)."},
    {"id": "N35", "file": "Analisi1/Sez4/N35_EDOLineare1.lean", "sez": 4, "cat": "purple",
     "x": 512, "y": 798, "w": 210, "h": 62,
     "lines": ["EDO lineare 1°:", "y' + a(x)y = b(x)"],
     "title": "EDO lineare del 1° ordine y' + a(x)y = b(x)",
     "statement": "Esistenza e unicità della soluzione del problema di Cauchy y' + a(x)y = b(x), y(x₀) = y₀ tramite la formula del fattore integrante y(x) = e^(-A(x))·(y₀ + ∫ b(t)e^(A(t)) dt).",
     "note": "Usa costante_di_deriv_zero (N11) per l'omogenea, il TFC (N21) per l'esistenza e Torricelli–Barrow (N22) per l'unicità."},
    {"id": "N27", "file": "Analisi1/Sez4/N27_TaylorRestoIntegrale.lean", "sez": 4, "cat": "teal",
     "x": 758, "y": 798, "w": 210, "h": 62,
     "lines": ["Taylor con", "resto integrale"],
     "title": "Formula di Taylor con resto integrale",
     "statement": "f(b) = Tₙ(f, a)(b) + (1/n!) · ∫ₐᵇ f^(n+1)(t)·(b - t)ⁿ dt.",
     "note": "Induzione su n: caso base n = 0 da Torricelli–Barrow (N22); passo induttivo via integrazione per parti (N26)."},
    {"id": "N28", "file": "Analisi1/Sez4/N28_Wronskiano.lean", "sez": 4, "cat": "purple",
     "x": 20, "y": 906, "w": 210, "h": 62,
     "lines": ["Wronskiano ⇒", "2 soluzioni base"],
     "title": "Wronskiano ⇒ base di 2 soluzioni",
     "statement": "Per y'' + p y' + q y = 0 su [a, b]: identità di Abel–Liouville W' = -p·W; W(x₀) ≠ 0 ⇒ W ≠ 0 ovunque, indipendenza lineare, e ogni soluzione si scrive in modo unico come c₁y₁ + c₂y₂.",
     "note": "L'identità di Abel e la stima sull'energia E = z² + (z')² usano esplicitamente costante_di_deriv_zero, decrescente_di_deriv_nonpos e crescente_di_deriv_nonneg (N11)."},
    {"id": "N29", "file": "Analisi1/Sez4/N29_Forzate.lean", "sez": 4, "cat": "purple",
     "x": 266, "y": 906, "w": 210, "h": 62,
     "lines": ["Forzate:", "y_p = x^μ q e^(γx)"],
     "title": "Soluzioni particolari forzate y_p = x^μ q(x) e^(γx)",
     "statement": "Per a y'' + b y' + c y = P(x) e^(γx) (a ≠ 0), con μ = molteplicitaCaratt(a,b,c,γ) ∈ {0, 1, 2}, esiste q ∈ ℝ[X] con deg(q) ≤ deg(P) tale che y_p(x) = x^μ q(x) e^(γx) è soluzione particolare. La soluzione generale è y_p + c₁y₁ + c₂y₂.",
     "note": "Il principio di sovrapposizione usa wronskiano_base_soluzioni (N28); l'esistenza di y_p = x^μ q e^(γx) è algebrica (operatore L_γ su ℝ[X])."},
    {"id": "N30", "file": "Analisi1/Sez4/N30_Picard.lean", "sez": 4, "cat": "purple",
     "x": 512, "y": 906, "w": 210, "h": 62,
     "lines": ["Picard–Lindelöf:", "esistenza e unicità"],
     "title": "Teorema di Picard–Lindelöf (esistenza locale e unicità)",
     "statement": "Include |∂_y f| ≤ H ⇒ Lipschitz (Lagrange), lemma di Grönwall, unicità bilatera e l'esistenza locale tramite iterazioni di Picard fino al teorema completo di esistenza e unicità nel rettangolo di sicurezza.",
     "note": "Combina limite_potenza_lt_one (N04), teorema_lagrange_deriv (N10), decrescente_di_deriv_nonpos (N11), TFC (N21), Torricelli–Barrow (N22) e criterio_cauchy_converge (N31)."},
    {"id": "N36", "file": "Analisi1/Sez4/N36_BaseEDO2Costanti.lean", "sez": 4, "cat": "purple",
     "x": 758, "y": 906, "w": 210, "h": 62,
     "lines": ["EDO 2° costanti:", "i 3 casi di Δ"],
     "title": "Integrale generale EDO del 2° ordine a coeff. costanti (3 casi di Δ)",
     "statement": "Costruisce la base esplicita (y₁, y₂) di a y'' + b y' + c y = 0 nei casi Δ > 0 (e^(r₁x), e^(r₂x)), Δ = 0 (e^(rx), x e^(rx)) e Δ < 0 (e^(αx)cos(βx), e^(αx)sin(βx) via Eulero), verificando W ≠ 0.",
     "note": "Applica wronskiano_base_soluzioni (N28) nei tre casi del discriminante e dimostra l'identità di Eulero Re/Im(e^((α+iβ)x)) che fa sparire i."},
]

# Archi calcolati AUTOMATICAMENTE dagli `import Analisi1...` reali nei file .lean
SECTIONS = [
    {"id": 1, "y": 24, "x": 200, "label": "1 · dalla completezza di ℝ"},
    {"id": 2, "y": 252, "x": 200, "label": "2 · da Weierstrass alle derivate"},
    {"id": 3, "y": 470, "x": 200, "label": "3 · dal segno del rapporto incrementale"},
    {"id": 4, "y": 600, "x": 140, "label": "4 · dalla continuità agli integrali e alle EDO"},
]

decl_re = re.compile(r'^(?:private\s+)?(?:noncomputable\s+)?(theorem|lemma|def)\s+([A-Za-z0-9_]+)', re.MULTILINE)
import_re = re.compile(r'^import\s+(Analisi1\.[A-Za-z0-9_.]+)', re.MULTILINE)

nodes_by_module = {n["file"].replace("/", ".").removesuffix(".lean"): n for n in NODES}
raw_code = {}
decls_by_id = {}

for n in NODES:
    p = ROOT / n["file"]
    code = p.read_text(encoding="utf-8")
    raw_code[n["id"]] = code
    decls_by_id[n["id"]] = [
        {"kind": m.group(1), "name": m.group(2)} for m in decl_re.finditer(code)
    ]

# Archi principali della spina dorsale (sempre solidi); gli altri archi cross-sezione/extra sono tratteggiati
CORE_EDGES = {
    ("N01", "N02"), ("N02", "N03"), ("N01", "N05"), ("N05", "N06"), ("N05", "N07"), ("N04", "N07"),
    ("N06", "N31"),
    ("N06", "N08"), ("N08", "N09"), ("N09", "N10"), ("N10", "N11"), ("N09", "N12"), ("N12", "N13"), ("N10", "N14"),
    ("N15", "N16"), ("N16", "N17"), ("N17", "N18"),
    ("N19", "N20"), ("N20", "N21"), ("N21", "N22"), ("N11", "N22"),
    ("N23", "N24"), ("N24", "N33"), ("N22", "N25"), ("N22", "N26"), ("N26", "N27"),
    ("N28", "N29"), ("N28", "N36"),
}

proofs_by_id = parse_proofs_tex(PROOFS_TEX)
missing_proofs = [n["id"] for n in NODES if n["id"] not in proofs_by_id]
assert not missing_proofs, f"Dimostrazioni LaTeX mancanti per: {missing_proofs}"

EDGES = []
data_nodes = []
total_theorems = 0
total_lines = 0
sorry_count = 0

for n in NODES:
    code = raw_code[n["id"]]
    lines_cnt = len(code.splitlines())
    total_lines += lines_cnt
    if re.search(r'\b(sorry|admit|axiom)\b', code):
        sorry_count += 1
    decls = decls_by_id[n["id"]]
    total_theorems += sum(1 for d in decls if d["kind"] in ("theorem", "lemma"))
    imports = import_re.findall(code)
    module_name = n["file"].replace("/", ".").removesuffix(".lean")
    used_map = {}
    for imp in imports:
        src_node = nodes_by_module.get(imp)
        if not src_node:
            continue
        src_id = src_node["id"]
        hits = [
            d["name"] for d in decls_by_id[src_id]
            if re.search(r'\b' + re.escape(d["name"]) + r'\b', code)
        ]
        used_map[src_id] = hits
        if (src_id, n["id"]) == ("N11", "N22"):
            kind = "curve"
        elif (src_id, n["id"]) in CORE_EDGES:
            kind = "main"
        else:
            kind = "extra"
        EDGES.append((src_id, n["id"], kind, hits))
    pf = proofs_by_id[n["id"]]
    item = dict(n)
    item["module"] = module_name
    item["code"] = code
    item["lineCount"] = lines_cnt
    item["decls"] = decls
    item["imports"] = imports
    item["usedFrom"] = used_map
    item["titleTex"] = pf["titleTex"]
    item["statementTex"] = pf["statementTex"]
    item["proofTex"] = pf["proofTex"]
    item["rawTex"] = pf["rawTex"]
    data_nodes.append(item)

# Genera anche il sorgente LaTeX completo esportabile docs/dimostrazioni.tex
sec_titles = {
    1: r"Sezione 1 $\cdot$ Dalla completezza di $\mathbb{R}$",
    2: r"Sezione 2 $\cdot$ Da Weierstrass alle derivate",
    3: r"Sezione 3 $\cdot$ Dal segno del rapporto incrementale",
    4: r"Sezione 4 $\cdot$ Dalla continuità agli integrali e alle EDO",
}
tex_doc = [
    r"\documentclass[11pt,a4paper]{article}",
    r"\usepackage[utf8]{inputenc}",
    r"\usepackage[T1]{fontenc}",
    r"\usepackage[italian]{babel}",
    r"\usepackage{amsmath,amssymb,amsthm}",
    r"\usepackage[margin=2.2cm]{geometry}",
    r"\usepackage{hyperref}",
    r"\newtheorem{theorem}{Teorema}",
    r"\title{Analisi 1 in Lean 4 -- Dimostrazioni}",
    r"\author{Repository \href{https://github.com/rikirolly/analisi1-lean}{\texttt{rikirolly/analisi1-lean}}}",
    r"\date{}",
    r"\begin{document}",
    r"\maketitle",
    r"\tableofcontents",
    r"\bigskip",
]
cur_sec = 0
for n in data_nodes:
    if n["sez"] != cur_sec:
        cur_sec = n["sez"]
        tex_doc.append(f"\n\\section*{{{sec_titles[cur_sec]}}}")
        tex_doc.append(f"\\addcontentsline{{toc}}{{section}}{{{sec_titles[cur_sec]}}}")
    tex_doc.append(f"\n% {n['id']} ({n['file']})")
    tex_doc.append(f"\\begin{{theorem}}[{n['id']} -- {proofs_by_id[n['id']]['titleLatex']}]")
    tex_doc.append(md_lists_to_latex(n["statementTex"]))
    tex_doc.append(r"\end{theorem}")
    tex_doc.append(r"\begin{proof}")
    tex_doc.append(md_lists_to_latex(n["proofTex"]))
    tex_doc.append(r"\end{proof}")
tex_doc.append("\n\\end{document}\n")
OUT_TEX.write_text("\n".join(tex_doc), encoding="utf-8")

payload = {
    "nodes": data_nodes,
    "edges": [{"from": a, "to": b, "kind": k, "uses": u} for a, b, k, u in EDGES],
    "sections": SECTIONS,
    "stats": {
        "nodeCount": len(data_nodes),
        "edgeCount": len(EDGES),
        "theoremCount": total_theorems,
        "lineCount": total_lines,
        "sorryCount": sorry_count,
        "leanVersion": read_versions()[0],
        "mathlibVersion": read_versions()[1],
    },
}

HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="it">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0, viewport-fit=cover">
<title>Analisi 1 in Lean 4 — Mappa interattiva delle dimostrazioni</title>
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css" crossorigin="anonymous">
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js" crossorigin="anonymous"></script>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js" crossorigin="anonymous"></script>
<style>
:root {
  --bg: #f6f7fb;
  --panel: #ffffff;
  --panel-alt: #f1f3f9;
  --text: #1c2230;
  --muted: #5a6478;
  --border: #d9deea;
  --accent: #3b5bdb;
  --accent-soft: #e7ecff;
  --code-bg: #161b26;
  --code-fg: #dde4f2;
  --edge: #6f7787;
  --edge-hi: #2b44c9;
  --edge-down: #0b7285;
  --shadow: 0 10px 30px rgba(20, 28, 52, 0.08);
  /* Colori nodi fedeli al diagramma */
  --blue-bg: #e7e8f8; --blue-bd: #6b72c9; --blue-tx: #1f2354;
  --green-bg: #e0f3e2; --green-bd: #2e8b47; --green-tx: #143d1f;
  --orange-bg: #f9ebe1; --orange-bd: #c2642a; --orange-tx: #4d2208;
  --red-bg: #f9e6ea; --red-bd: #c23552; --red-tx: #4e101f;
  --teal-bg: #dff2ef; --teal-bd: #22877a; --teal-tx: #0d3a34;
  --purple-bg: #efe5f6; --purple-bd: #8844ad; --purple-tx: #341347;
}
[data-theme="dark"] {
  --bg: #0f131c;
  --panel: #171c28;
  --panel-alt: #1f2636;
  --text: #e6ebf5;
  --muted: #98a2b8;
  --border: #2c3549;
  --accent: #748ffc;
  --accent-soft: #232f57;
  --code-bg: #0b0e15;
  --code-fg: #dce4f5;
  --edge: #667085;
  --edge-hi: #748ffc;
  --edge-down: #3bc9db;
  --shadow: 0 12px 32px rgba(0, 0, 0, 0.4);
  --blue-bg: #222647; --blue-bd: #7c85e8; --blue-tx: #e4e6ff;
  --green-bg: #173322; --green-bd: #51b86f; --green-tx: #dcfce5;
  --orange-bg: #3b2416; --orange-bd: #e08247; --orange-tx: #ffe8d6;
  --red-bg: #3d1b26; --red-bd: #e35d7b; --red-tx: #ffe0e8;
  --teal-bg: #13312d; --teal-bd: #38b2a3; --teal-tx: #d6faf4;
  --purple-bg: #2f1b3d; --purple-bd: #b675db; --purple-tx: #f3e2ff;
}
* { box-sizing: border-box; }
html, body {
  margin: 0; padding: 0; width: 100%; max-width: 100%; height: 100%; overflow-x: hidden;
  font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, "Inter", system-ui, sans-serif;
  background: var(--bg); color: var(--text);
  -webkit-text-size-adjust: 100%;
}
.app {
  display: grid;
  grid-template-columns: minmax(0, 1fr);
  grid-template-rows: auto minmax(0, 1fr);
  width: 100%;
  max-width: 100%;
  height: 100vh;
  height: 100dvh;
  overflow: hidden;
}
header {
  display: flex; flex-wrap: wrap; align-items: center; gap: 10px 14px;
  width: 100%; max-width: 100%; min-width: 0;
  padding: 10px 16px;
  padding-top: max(10px, env(safe-area-inset-top));
  padding-left: max(16px, env(safe-area-inset-left));
  padding-right: max(16px, env(safe-area-inset-right));
  background: var(--panel);
  border-bottom: 1px solid var(--border);
  z-index: 20;
}
.header-top {
  display: flex; align-items: center; gap: 10px;
  flex: 1 1 auto; min-width: 0;
}
.brand {
  display: flex; flex-direction: column; gap: 1px;
  margin-right: auto; min-width: 0;
}
.brand h1 {
  margin: 0; font-size: 16px; font-weight: 700; letter-spacing: -0.01em;
  white-space: nowrap; overflow: hidden; text-overflow: ellipsis;
}
.brand .sub {
  font-size: 12px; color: var(--muted);
  white-space: nowrap; overflow: hidden; text-overflow: ellipsis;
}
.stats-pill {
  display: inline-flex; align-items: center; gap: 6px;
  padding: 4px 10px; border-radius: 999px;
  background: #e6f6ec; color: #166534; border: 1px solid #86efac;
  font-size: 12px; font-weight: 600; white-space: nowrap;
}
[data-theme="dark"] .stats-pill {
  background: #123120; color: #86efac; border-color: #22663c;
}
.controls {
  display: flex; flex-wrap: wrap; align-items: center; gap: 8px;
}
.mobile-filter-btn { display: none; }
.mobile-tabbar { display: none; }
.list-pane { display: none; }
.mobile-back-btn { display: none; }
input[type="search"] {
  padding: 6px 11px; border-radius: 8px;
  border: 1px solid var(--border);
  background: var(--panel-alt); color: var(--text);
  font-size: 13px; width: 205px; outline: none;
}
input[type="search"]:focus {
  border-color: var(--accent);
}
select, button.ctrl {
  padding: 6px 10px; border-radius: 8px;
  border: 1px solid var(--border);
  background: var(--panel); color: var(--text);
  font-size: 12.5px; cursor: pointer;
}
button.ctrl:hover, select:hover {
  border-color: var(--accent);
}
button.ctrl.active {
  background: var(--accent); color: #fff; border-color: var(--accent);
}
button.ctrl.panel-btn {
  display: inline-flex; align-items: center; gap: 5px;
}
button.ctrl.panel-btn svg {
  width: 15px; height: 15px; fill: none; stroke: currentColor; stroke-width: 1.8;
}
main {
  display: grid;
  grid-template-columns: minmax(420px, 1.05fr) minmax(380px, 0.95fr);
  min-height: 0;
  min-width: 0;
}
.app.panel-closed main {
  grid-template-columns: 1fr;
}
.app.panel-closed .detail-pane {
  display: none;
}
.app.panel-closed .graph-pane {
  border-right: none;
}
.graph-pane {
  position: relative;
  overflow: auto;
  padding: 14px;
  background: var(--bg);
  border-right: 1px solid var(--border);
  min-width: 0;
  -webkit-overflow-scrolling: touch;
}
.graph-card {
  background: var(--panel);
  border: 1px solid var(--border);
  border-radius: 14px;
  box-shadow: var(--shadow);
  padding: 12px;
  width: 100%;
  max-width: 1080px;
  margin: 0 auto;
}
.app.panel-closed .graph-card {
  max-width: 1320px;
}
.graph-toolbar {
  display: flex; flex-wrap: wrap; align-items: center; gap: 8px 14px;
  margin: 0 4px 8px 4px;
}
.legend {
  display: flex; flex-wrap: wrap; align-items: center; gap: 8px 12px;
  font-size: 11.5px; color: var(--muted);
  flex: 1 1 auto;
}
.legend-item { display: inline-flex; align-items: center; gap: 5px; }
.dot { width: 10px; height: 10px; border-radius: 3px; border: 1.5px solid; }
.zoom-controls {
  display: inline-flex; align-items: center; gap: 4px;
  margin-left: auto;
}
.zoom-controls button {
  padding: 4px 9px; border-radius: 7px;
  border: 1px solid var(--border);
  background: var(--panel-alt); color: var(--text);
  font-size: 12px; font-weight: 600; cursor: pointer;
  min-width: 30px;
}
.zoom-controls button:hover { border-color: var(--accent); }
.zoom-label {
  font-size: 11.5px; color: var(--muted); min-width: 40px; text-align: center;
  font-variant-numeric: tabular-nums;
}
.graph-scroll {
  width: 100%;
  max-width: 100%;
  min-width: 0;
  overflow: auto;
  -webkit-overflow-scrolling: touch;
  border-radius: 8px;
}
svg#graph {
  display: block; width: 100%; height: auto; user-select: none;
  max-width: 100%;
}
.section-label {
  font-size: 14px; font-weight: 700; fill: var(--muted);
  letter-spacing: -0.01em;
}
.edge-path {
  fill: none; stroke: var(--edge); stroke-width: 1.65;
  transition: stroke 0.18s, stroke-width 0.18s, opacity 0.18s;
}
.edge-path.extra {
  stroke-dasharray: 5 4; opacity: 0.55;
}
.edge-path.dim { opacity: 0.14; }
.edge-path.hi-up { stroke: var(--edge-hi); stroke-width: 2.6; opacity: 1; }
.edge-path.hi-down { stroke: var(--edge-down); stroke-width: 2.6; opacity: 1; }
.node-g { cursor: pointer; transition: opacity 0.18s, transform 0.15s; }
.node-g rect.box {
  rx: 10; ry: 10; stroke-width: 1.7;
  transition: stroke-width 0.15s, filter 0.15s;
}
.node-g:hover rect.box { stroke-width: 2.6; filter: drop-shadow(0 3px 8px rgba(0,0,0,0.12)); }
.node-g.selected rect.box { stroke-width: 3.1; filter: drop-shadow(0 4px 12px rgba(59,91,219,0.28)); }
.node-g.anc rect.box { stroke-width: 2.4; }
.node-g.desc rect.box { stroke-width: 2.4; }
.node-g.dim { opacity: 0.22; }
.node-g text {
  font-size: 13.5px; font-weight: 600; text-anchor: middle; dominant-baseline: central;
  pointer-events: none;
}
.node-g .badge-id {
  font-size: 9.5px; font-weight: 700; opacity: 0.62; text-anchor: start;
}
.node-g .badge-ok {
  font-size: 10px; font-weight: 700; fill: #1b8a42; text-anchor: end;
}
[data-theme="dark"] .node-g .badge-ok { fill: #69db7c; }
.cat-blue rect.box { fill: var(--blue-bg); stroke: var(--blue-bd); }
.cat-blue text { fill: var(--blue-tx); }
.cat-green rect.box { fill: var(--green-bg); stroke: var(--green-bd); }
.cat-green text { fill: var(--green-tx); }
.cat-orange rect.box { fill: var(--orange-bg); stroke: var(--orange-bd); }
.cat-orange text { fill: var(--orange-tx); }
.cat-red rect.box { fill: var(--red-bg); stroke: var(--red-bd); }
.cat-red text { fill: var(--red-tx); }
.cat-teal rect.box { fill: var(--teal-bg); stroke: var(--teal-bd); }
.cat-teal text { fill: var(--teal-tx); }
.cat-purple rect.box { fill: var(--purple-bg); stroke: var(--purple-bd); }
.cat-purple text { fill: var(--purple-tx); }

.detail-pane {
  overflow: auto;
  padding: 18px 20px 28px;
  background: var(--panel);
  min-width: 0;
  -webkit-overflow-scrolling: touch;
}
.detail-header {
  display: flex; align-items: flex-start; gap: 10px;
  margin-bottom: 10px;
}
.detail-header h2 {
  margin: 0; font-size: 20px; line-height: 1.25; flex: 1 1 auto; min-width: 0;
}
.close-panel-btn {
  flex-shrink: 0;
  width: 32px; height: 32px;
  display: inline-flex; align-items: center; justify-content: center;
  border-radius: 8px;
  border: 1px solid var(--border);
  background: var(--panel-alt); color: var(--muted);
  font-size: 16px; line-height: 1; cursor: pointer;
}
.close-panel-btn:hover {
  border-color: var(--accent); color: var(--text);
}
.meta-row {
  display: flex; flex-wrap: wrap; gap: 8px; align-items: center;
  margin-bottom: 14px; font-size: 12px; color: var(--muted);
}
.chip {
  display: inline-flex; align-items: center; gap: 5px;
  padding: 3px 9px; border-radius: 999px;
  background: var(--panel-alt); border: 1px solid var(--border);
  font-size: 11.5px; color: var(--text);
}
.chip.ok { background: #e6f6ec; border-color: #86efac; color: #166534; font-weight: 600; }
[data-theme="dark"] .chip.ok { background: #123120; border-color: #22663c; color: #86efac; }
.block {
  margin-bottom: 15px;
  padding: 12px 14px;
  background: var(--panel-alt);
  border: 1px solid var(--border);
  border-radius: 10px;
}
.block h3 {
  margin: 0 0 6px 0; font-size: 11.5px; text-transform: uppercase;
  letter-spacing: 0.05em; color: var(--muted);
}
.block p { margin: 0; font-size: 13.5px; line-height: 1.5; }
.block p + p { margin-top: 6px; font-size: 12.5px; color: var(--muted); }
.dep-grid {
  display: grid; grid-template-columns: 1fr 1fr; gap: 10px;
  margin-bottom: 15px;
}
.dep-list { display: flex; flex-wrap: wrap; gap: 6px; margin-top: 4px; }
button.dep-btn {
  padding: 4px 9px; border-radius: 7px;
  border: 1px solid var(--border); background: var(--panel); color: var(--text);
  font-size: 12px; cursor: pointer; text-align: left;
}
button.dep-btn:hover { border-color: var(--accent); background: var(--accent-soft); }
button.dep-btn.up { border-left: 3px solid var(--edge-hi); }
button.dep-btn.down { border-left: 3px solid var(--edge-down); }
.action-bar {
  display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 14px;
}
.decl-list {
  display: flex; flex-wrap: wrap; gap: 6px; margin-top: 6px;
}
.decl {
  font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  font-size: 11.5px; padding: 2px 7px; border-radius: 6px;
  background: var(--panel); border: 1px solid var(--border);
}
.decl .k { color: var(--accent); font-weight: 700; margin-right: 4px; }
.code-wrap {
  border-radius: 10px; overflow: hidden;
  border: 1px solid var(--border);
  background: var(--code-bg);
}
.code-head {
  display: flex; align-items: center; justify-content: space-between;
  padding: 7px 12px;
  background: rgba(255,255,255,0.05);
  border-bottom: 1px solid rgba(255,255,255,0.08);
  font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  font-size: 11.5px; color: #a9b5cc;
}
.code-head button {
  padding: 3px 9px; border-radius: 6px;
  background: rgba(255,255,255,0.1); border: 1px solid rgba(255,255,255,0.18);
  color: #e6ecf8; font-size: 11.5px; cursor: pointer;
}
.code-head button:hover { background: rgba(255,255,255,0.2); }
pre.lean {
  margin: 0; padding: 12px 14px;
  overflow: auto; max-height: 58vh;
  font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, "Liberation Mono", monospace;
  font-size: 12.2px; line-height: 1.5;
  color: var(--code-fg);
  tab-size: 2;
}
.tok-kw { color: #91a7ff; font-weight: 600; }
.tok-tac { color: #74c0fc; }
.tok-ty { color: #ffd43b; }
.tok-cm { color: #7c879d; font-style: italic; }
.tok-num { color: #ffa94d; }
.tok-str { color: #8ce99a; }
.proof-wrap {
  margin-bottom: 15px;
  border: 1px solid var(--border);
  border-radius: 10px;
  overflow: hidden;
  background: var(--panel);
}
.proof-head {
  display: flex; flex-wrap: wrap; align-items: center; gap: 8px;
  padding: 8px 12px;
  background: var(--panel-alt);
  border-bottom: 1px solid var(--border);
}
.proof-head h3 {
  margin: 0 auto 0 0; font-size: 11.5px; text-transform: uppercase;
  letter-spacing: 0.05em; color: var(--muted);
}
.proof-head button {
  padding: 3px 9px; border-radius: 6px;
  border: 1px solid var(--border);
  background: var(--panel); color: var(--text);
  font-size: 11.5px; cursor: pointer;
}
.proof-head button:hover { border-color: var(--accent); }
.proof-head button.active {
  background: var(--accent); color: #fff; border-color: var(--accent);
}
.proof-body {
  padding: 13px 16px;
  font-size: 13.7px; line-height: 1.62;
  color: var(--text);
}
.proof-body p { margin: 0 0 9px 0; }
.proof-body p:last-child { margin-bottom: 0; }
.proof-body ul, .proof-body ol { margin: 4px 0 9px 20px; padding: 0; }
.proof-body li { margin-bottom: 4px; }
.proof-body code {
  font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  font-size: 12px; padding: 1px 5px; border-radius: 4px;
  background: var(--panel-alt); border: 1px solid var(--border);
}
.proof-body .katex-display {
  margin: 8px 0; overflow-x: auto; overflow-y: hidden; padding: 2px 0;
}
pre.tex-src {
  margin: 0; padding: 12px 14px;
  overflow: auto; max-height: 46vh;
  background: var(--code-bg); color: var(--code-fg);
  font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  font-size: 12px; line-height: 1.5;
  white-space: pre-wrap; word-break: break-word;
}
a.ctrl-link {
  display: inline-flex; align-items: center; gap: 6px;
  padding: 6px 10px; border-radius: 8px;
  border: 1px solid var(--border);
  background: var(--panel); color: var(--text);
  font-size: 12.5px; text-decoration: none;
}
a.ctrl-link:hover { border-color: var(--accent); }
a.ctrl-link svg { width: 15px; height: 15px; fill: currentColor; flex-shrink: 0; }
.nav-foot {
  display: flex; justify-content: space-between; margin-top: 14px; gap: 10px;
}
.ln {
  display: inline-block; width: 32px; color: #546078; text-align: right;
  margin-right: 12px; user-select: none;
}
@media (max-width: 980px) {
  .app {
    display: flex;
    flex-direction: column;
    width: 100%;
    max-width: 100vw;
    height: 100vh;
    height: 100dvh;
    overflow: hidden;
  }
  header {
    flex: 0 0 auto;
    width: 100%;
    max-width: 100%;
    min-width: 0;
    padding: 8px 12px;
    padding-top: max(8px, env(safe-area-inset-top));
    padding-left: max(12px, env(safe-area-inset-left));
    padding-right: max(12px, env(safe-area-inset-right));
    gap: 8px;
  }
  .header-top {
    width: 100%;
    min-width: 0;
    gap: 8px;
  }
  .brand { min-width: 0; flex: 1 1 0; }
  .brand h1 { font-size: 15px; }
  .brand .sub {
    font-size: 11px;
    white-space: normal;
    line-height: 1.25;
  }
  .stats-pill { display: none; }
  .mobile-filter-btn {
    display: inline-flex; align-items: center; gap: 4px;
    padding: 6px 10px; border-radius: 8px;
    border: 1px solid var(--border);
    background: var(--panel-alt); color: var(--text);
    font-size: 12.5px; font-weight: 600; cursor: pointer;
    flex: 0 0 auto;
  }
  .mobile-filter-btn.active {
    background: var(--accent); color: #fff; border-color: var(--accent);
  }
  .controls {
    display: none;
    width: 100%;
    min-width: 0;
    padding-top: 6px;
    border-top: 1px solid var(--border);
  }
  .app.filters-open .controls {
    display: flex;
  }
  input[type="search"] {
    width: 100%;
    min-width: 0;
    font-size: 16px; /* evita auto-zoom su iOS Safari */
    padding: 8px 12px;
  }
  select {
    flex: 1 1 100%;
    min-width: 0;
    max-width: 100%;
    font-size: 15px;
    padding: 8px 10px;
  }
  .controls button.ctrl, .controls a.ctrl-link {
    font-size: 13px;
    padding: 7px 11px;
  }
  button.ctrl.panel-btn { display: none; }
  .close-panel-btn { display: none; }
  .mobile-back-btn {
    display: inline-flex; align-items: center; gap: 5px;
    margin-bottom: 10px;
    padding: 7px 12px; border-radius: 9px;
    border: 1px solid var(--border);
    background: var(--panel-alt); color: var(--text);
    font-size: 13.5px; font-weight: 600; cursor: pointer;
  }
  main {
    display: block;
    flex: 1 1 auto;
    position: relative;
    width: 100%;
    max-width: 100%;
    min-width: 0;
    min-height: 0;
    overflow: hidden;
  }
  .app.panel-closed main { display: block; }
  .graph-pane, .detail-pane, .list-pane {
    display: none;
    height: 100%;
    width: 100%;
    max-width: 100%;
    min-width: 0;
    border-right: none;
    border-bottom: none;
    overflow-y: auto;
    overflow-x: hidden;
    -webkit-overflow-scrolling: touch;
  }
  .app[data-view="map"] .graph-pane { display: block; padding: 8px; }
  .app[data-view="list"] .list-pane { display: block; padding: 10px 12px 18px; background: var(--bg); }
  .app[data-view="detail"] .detail-pane { display: block; padding: 12px 14px 22px; }
  .graph-card {
    width: 100%;
    max-width: 100%;
    min-width: 0;
    padding: 8px;
    border-radius: 12px;
  }
  .graph-toolbar {
    width: 100%;
    min-width: 0;
    margin: 0 0 6px 0;
    gap: 6px;
  }
  .legend {
    width: 100%;
    min-width: 0;
    flex: 1 1 100%;
    gap: 5px 10px;
    font-size: 10.5px;
  }
  .zoom-controls { margin-left: 0; }
  .zoom-controls button { padding: 5px 10px; font-size: 13px; min-width: 34px; }
  .detail-header h2 { font-size: 17.5px; }
  .dep-grid { grid-template-columns: 1fr; }
  .proof-body { padding: 11px 12px; font-size: 14px; overflow-wrap: anywhere; }
  pre.lean { font-size: 11.5px; max-height: 55vh; }
  .nav-foot { flex-direction: column; }
  .nav-foot button.dep-btn { width: 100%; padding: 9px 11px; }
  .list-section {
    margin: 12px 0 6px;
    font-size: 12px; font-weight: 700; text-transform: uppercase;
    letter-spacing: 0.04em; color: var(--muted);
  }
  .list-section:first-child { margin-top: 2px; }
  .list-item {
    display: flex; align-items: center; gap: 10px;
    width: 100%; padding: 11px 12px; margin-bottom: 6px;
    border-radius: 10px; border: 1px solid var(--border);
    background: var(--panel); color: var(--text);
    text-align: left; cursor: pointer;
    font-size: 14px;
  }
  .list-item.selected {
    border-color: var(--accent); background: var(--accent-soft);
  }
  .list-item .li-id {
    font-size: 11px; font-weight: 700; padding: 3px 7px; border-radius: 6px;
    flex-shrink: 0; border: 1.5px solid;
  }
  .list-item .li-body { flex: 1 1 auto; min-width: 0; }
  .list-item .li-title { font-weight: 600; line-height: 1.25; }
  .list-item .li-sub { font-size: 11.5px; color: var(--muted); margin-top: 2px; }
  .li-cat-blue { background: var(--blue-bg); border-color: var(--blue-bd); color: var(--blue-tx); }
  .li-cat-green { background: var(--green-bg); border-color: var(--green-bd); color: var(--green-tx); }
  .li-cat-orange { background: var(--orange-bg); border-color: var(--orange-bd); color: var(--orange-tx); }
  .li-cat-red { background: var(--red-bg); border-color: var(--red-bd); color: var(--red-tx); }
  .li-cat-teal { background: var(--teal-bg); border-color: var(--teal-bd); color: var(--teal-tx); }
  .li-cat-purple { background: var(--purple-bg); border-color: var(--purple-bd); color: var(--purple-tx); }
  .mobile-tabbar {
    display: grid;
    flex: 0 0 auto;
    grid-template-columns: repeat(3, minmax(0, 1fr));
    width: 100%;
    max-width: 100%;
    background: var(--panel);
    border-top: 1px solid var(--border);
    padding: 5px 8px;
    padding-bottom: max(6px, env(safe-area-inset-bottom));
    padding-left: max(8px, env(safe-area-inset-left));
    padding-right: max(8px, env(safe-area-inset-right));
    gap: 6px;
    z-index: 20;
  }
  .mobile-tabbar button {
    display: flex; flex-direction: column; align-items: center; justify-content: center;
    min-width: 0;
    gap: 2px; padding: 6px 4px;
    border-radius: 9px; border: 1px solid transparent;
    background: transparent; color: var(--muted);
    font-size: 11px; font-weight: 600; cursor: pointer;
    overflow: hidden;
  }
  .mobile-tabbar button span {
    max-width: 100%; overflow: hidden; text-overflow: ellipsis; white-space: nowrap;
  }
  .mobile-tabbar button svg {
    width: 19px; height: 19px; fill: none; stroke: currentColor; stroke-width: 1.8;
    flex-shrink: 0;
  }
  .mobile-tabbar button.active {
    background: var(--accent-soft);
    color: var(--accent);
    border-color: var(--border);
  }
}
</style>
</head>
<body>
<div class="app" id="app" data-view="map">
  <header>
    <div class="header-top">
      <div class="brand">
        <h1>Analisi 1 in Lean 4</h1>
        <span class="sub" id="subtitle">Caricamento...</span>
      </div>
      <span class="stats-pill" id="verify-pill">✓ Verifica Lean 4</span>
      <button class="mobile-filter-btn" id="mobileFilterBtn" aria-expanded="false">Filtri ▾</button>
      <button class="ctrl panel-btn" id="togglePanelBtn" title="Nascondi o mostra il pannello laterale (scorciatoia: P)">
        <svg viewBox="0 0 24 24" aria-hidden="true"><rect x="3" y="4" width="18" height="16" rx="2"/><line x1="15" y1="4" x2="15" y2="20"/></svg>
        <span id="togglePanelLabel">Nascondi pannello</span>
      </button>
    </div>
    <div class="controls" id="controlsBar">
      <input type="search" id="search" placeholder="Cerca teorema, lemma o file…">
      <select id="sezFilter">
        <option value="all">Tutte le sezioni (36)</option>
        <option value="1">Sez. 1 · Completezza di ℝ (8)</option>
        <option value="2">Sez. 2 · Derivate (8)</option>
        <option value="3">Sez. 3 · Rapporto incrementale (4)</option>
        <option value="4">Sez. 4 · Integrali ed EDO (16)</option>
      </select>
      <button class="ctrl" id="toggleExtra" title="Mostra/nascondi archi di dipendenza aggiuntivi estratti dagli import Lean">Tutti gli archi</button>
      <a class="ctrl-link" href="dimostrazioni.tex" download title="Scarica tutte le 36 dimostrazioni in un unico file LaTeX">PDF/LaTeX (.tex)</a>
      <a class="ctrl-link" href="https://github.com/rikirolly/analisi1-lean" target="_blank" rel="noopener noreferrer" title="Apri il repository su GitHub">
        <svg viewBox="0 0 16 16" aria-hidden="true"><path d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53.63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27.68 0 1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.013 8.013 0 0 0 16 8c0-4.42-3.58-8-8-8z"/></svg>
        <span>GitHub</span>
      </a>
      <button class="ctrl" id="themeBtn">Tema scuro</button>
    </div>
  </header>

  <main>
    <section class="graph-pane" id="graphPane">
      <div class="graph-card">
        <div class="graph-toolbar">
          <div class="legend">
            <span class="legend-item"><span class="dot" style="background:var(--blue-bg);border-color:var(--blue-bd)"></span>Fondamenti ℝ</span>
            <span class="legend-item"><span class="dot" style="background:var(--green-bg);border-color:var(--green-bd)"></span>Successioni</span>
            <span class="legend-item"><span class="dot" style="background:var(--orange-bg);border-color:var(--orange-bd)"></span>Continuità</span>
            <span class="legend-item"><span class="dot" style="background:var(--red-bg);border-color:var(--red-bd)"></span>Derivate</span>
            <span class="legend-item"><span class="dot" style="background:var(--teal-bg);border-color:var(--teal-bd)"></span>Integrali</span>
            <span class="legend-item"><span class="dot" style="background:var(--purple-bg);border-color:var(--purple-bd)"></span>EDO</span>
          </div>
          <div class="zoom-controls" aria-label="Zoom mappa">
            <button id="zoomOutBtn" title="Riduci zoom">−</button>
            <span class="zoom-label" id="zoomLabel">100%</span>
            <button id="zoomInBtn" title="Aumenta zoom">+</button>
            <button id="zoomFitBtn" title="Adatta la mappa allo schermo">Adatta</button>
          </div>
        </div>
        <div class="graph-scroll" id="graphScroll">
          <svg id="graph" viewBox="-20 0 1086 1012" xmlns="http://www.w3.org/2000/svg">
            <defs>
              <marker id="arr" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
                <path d="M0,1.2 L8.5,5 L0,8.8 L1.9,5 Z" fill="var(--edge)"/>
              </marker>
              <marker id="arr-up" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
                <path d="M0,1.2 L8.5,5 L0,8.8 L1.9,5 Z" fill="var(--edge-hi)"/>
              </marker>
              <marker id="arr-down" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
                <path d="M0,1.2 L8.5,5 L0,8.8 L1.9,5 Z" fill="var(--edge-down)"/>
              </marker>
            </defs>
            <g id="layer-sections"></g>
            <g id="layer-edges"></g>
            <g id="layer-nodes"></g>
          </svg>
        </div>
      </div>
    </section>

    <section class="list-pane" id="listPane" aria-label="Elenco teoremi"></section>

    <aside class="detail-pane" id="detail"></aside>
  </main>

  <nav class="mobile-tabbar" aria-label="Navigazione">
    <button id="tabMap" class="active" data-view="map">
      <svg viewBox="0 0 24 24" aria-hidden="true"><rect x="3" y="4" width="7" height="5" rx="1"/><rect x="14" y="4" width="7" height="5" rx="1"/><rect x="8.5" y="15" width="7" height="5" rx="1"/><path d="M6.5 9v3h11V9M12 12v3"/></svg>
      <span>Mappa</span>
    </button>
    <button id="tabList" data-view="list">
      <svg viewBox="0 0 24 24" aria-hidden="true"><line x1="8" y1="6" x2="20" y2="6"/><line x1="8" y1="12" x2="20" y2="12"/><line x1="8" y1="18" x2="20" y2="18"/><circle cx="4" cy="6" r="1"/><circle cx="4" cy="12" r="1"/><circle cx="4" cy="18" r="1"/></svg>
      <span>Elenco (36)</span>
    </button>
    <button id="tabDetail" data-view="detail">
      <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M6 3h9l4 4v14H6z"/><polyline points="15 3 15 7 19 7"/><line x1="9" y1="13" x2="16" y2="13"/><line x1="9" y1="17" x2="14" y2="17"/></svg>
      <span>Dimostrazione</span>
    </button>
  </nav>
</div>

<script>
const DATA = __PAYLOAD__;
const byId = Object.fromEntries(DATA.nodes.map(n => [n.id, n]));
const parents = {}, children = {};
DATA.nodes.forEach(n => { parents[n.id] = []; children[n.id] = []; });
DATA.edges.forEach(e => {
  parents[e.to].push({ id: e.from, kind: e.kind, uses: e.uses || [] });
  children[e.from].push({ id: e.to, kind: e.kind, uses: e.uses || [] });
});

let selectedId = "N01";
let highlightMode = "direct"; // direct | ancestors | descendants
let showExtra = false;
let proofMode = "rendered"; // rendered | source
let searchTerm = "";
let sezFilter = "all";
let panelOpen = true;
let mobileView = "map"; // map | list | detail
let zoomScale = 1.0;

const appEl = document.getElementById("app");
const isMobile = () => window.matchMedia("(max-width: 980px)").matches;

function setPanelOpen(open) {
  panelOpen = open;
  appEl.classList.toggle("panel-closed", !open);
  const lbl = document.getElementById("togglePanelLabel");
  if (lbl) lbl.textContent = open ? "Nascondi pannello" : "Mostra pannello";
}

function setMobileView(view) {
  mobileView = view;
  appEl.setAttribute("data-view", view);
  document.querySelectorAll(".mobile-tabbar button").forEach(btn => {
    btn.classList.toggle("active", btn.dataset.view === view);
  });
  if (view === "detail") {
    document.getElementById("detail").scrollTop = 0;
  } else if (view === "list") {
    renderList();
  }
}

function applyZoom(scale) {
  zoomScale = Math.max(0.75, Math.min(2.6, Math.round(scale * 100) / 100));
  const svg = document.getElementById("graph");
  if (zoomScale === 1) {
    svg.style.width = "100%";
    svg.style.maxWidth = "100%";
  } else {
    svg.style.maxWidth = "none";
    svg.style.width = `${Math.round(zoomScale * 100)}%`;
  }
  document.getElementById("zoomLabel").textContent = `${Math.round(zoomScale * 100)}%`;
}

// Tema iniziale (localStorage o preferenza sistema)
(function initTheme() {
  let saved = null;
  try { saved = localStorage.getItem("analisi1-theme"); } catch (_) {}
  const prefersDark = window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches;
  const dark = saved ? saved === "dark" : prefersDark;
  if (dark) {
    document.documentElement.setAttribute("data-theme", "dark");
    document.getElementById("themeBtn").textContent = "Tema chiaro";
  }
})();

function selectNode(id, openDetail = true) {
  selectedId = id;
  highlightMode = "direct";
  if (openDetail) {
    if (isMobile()) {
      setMobileView("detail");
    } else if (!panelOpen) {
      setPanelOpen(true);
    }
  }
  renderGraph();
  renderList();
  renderDetail();
}

function matchesFilters(n) {
  const sezOk = sezFilter === "all" || String(n.sez) === sezFilter;
  const q = searchTerm.trim().toLowerCase();
  if (!q) return sezOk;
  const hay = (n.id + " " + n.title + " " + n.statement + " " + n.file + " " +
    n.decls.map(d => d.name).join(" ")).toLowerCase();
  return sezOk && hay.includes(q);
}

function renderList() {
  const lp = document.getElementById("listPane");
  if (!lp) return;
  const items = DATA.nodes.filter(matchesFilters);
  if (!items.length) {
    lp.innerHTML = `<div class="block"><p>Nessun teorema trovato per «${escapeHtml(searchTerm)}».</p></div>`;
    return;
  }
  let html = "";
  let curSec = 0;
  for (const n of items) {
    if (n.sez !== curSec) {
      curSec = n.sez;
      const secObj = DATA.sections.find(s => s.id === curSec);
      html += `<div class="list-section">${escapeHtml(secObj ? secObj.label : "Sezione " + curSec)}</div>`;
    }
    const sel = n.id === selectedId ? " selected" : "";
    const upCnt = parents[n.id].length;
    const downCnt = children[n.id].length;
    html += `
      <button class="list-item${sel}" data-id="${n.id}">
        <span class="li-id li-cat-${n.cat}">${n.id}</span>
        <span class="li-body">
          <div class="li-title">${escapeHtml(n.title)}</div>
          <div class="li-sub">← ${upCnt} dip. · ${downCnt} cons. → · ${n.lineCount} righe</div>
        </span>
      </button>`;
  }
  lp.innerHTML = html;
  lp.querySelectorAll(".list-item").forEach(btn => {
    btn.addEventListener("click", () => selectNode(btn.dataset.id, true));
  });
}

document.getElementById("subtitle").textContent =
  `${DATA.stats.nodeCount} moduli · ${DATA.stats.edgeCount} archi Lean reali · ${DATA.stats.theoremCount} teoremi/lemmi · ${DATA.stats.lineCount} righe · Mathlib ${DATA.stats.mathlibVersion}`;
document.getElementById("verify-pill").textContent =
  DATA.stats.sorryCount === 0
    ? `✓ Build ok · 0 sorry · assiomi standard`
    : `⚠ ${DATA.stats.sorryCount} file con sorry`;

const SVG_NS = "http://www.w3.org/2000/svg";
function el(tag, attrs = {}, parent = null) {
  const e = document.createElementNS(SVG_NS, tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
  if (parent) parent.appendChild(e);
  return e;
}

function edgePath(e) {
  const a = byId[e.from], b = byId[e.to];
  if (e.kind === "curve") {
    // Arco lungo a destra: da f' >= 0 (N11) a Torricelli-Barrow (N22)
    const x1 = a.x + a.w, y1 = a.y + a.h * 0.65;
    const x2 = b.x + b.w, y2 = b.y + b.h * 0.5;
    return `M ${x1} ${y1} C 1052 ${y1 + 55}, 1052 ${y2 - 55}, ${x2} ${y2}`;
  }
  if (e.from === "N06" && e.to === "N31") {
    return `M ${a.x + a.w * 0.72} ${a.y + a.h} C 240 238, 720 238, ${b.x + b.w * 0.35} ${b.y + b.h}`;
  }
  if (e.from === "N28" && e.to === "N36") {
    return `M ${a.x + a.w * 0.65} ${a.y + a.h} C 240 1002, 720 1002, ${b.x + b.w * 0.35} ${b.y + b.h}`;
  }
  if (e.kind === "extra") {
    const key = `${e.from}->${e.to}`;
    const custom = {
      "N02->N04": `M ${a.x + a.w * 0.72} ${a.y} Q 617 8, ${b.x + b.w * 0.28} ${b.y}`,
      "N09->N14": `M ${a.x + a.w * 0.85} ${a.y + a.h} Q 495 352, ${b.x + b.w * 0.15} ${b.y}`,
      "N15->N17": `M ${a.x + a.w * 0.72} ${a.y} Q 371 452, ${b.x + b.w * 0.28} ${b.y}`,
      "N01->N08": `M ${a.x + 6} ${a.y + a.h} C -10 165, -10 245, ${b.x} ${b.y + b.h * 0.35}`,
      "N01->N16": `M ${a.x} ${a.y + a.h * 0.5} C -6 220, -6 472, ${b.x} ${b.y + b.h * 0.18}`,
      "N01->N19": `M ${a.x + 8} ${a.y + a.h} C -8 280, -8 460, ${b.x} ${b.y + b.h * 0.5}`,
      "N08->N20": `M ${a.x + a.w * 0.12} ${a.y + a.h} C 14 440, 220 555, ${b.x + b.w * 0.16} ${b.y}`,
      "N06->N23": `M ${a.x + 14} ${a.y + a.h} C -4 390, -4 585, ${b.x} ${b.y + b.h * 0.5}`,
      "N02->N24": `M ${a.x + a.w} ${a.y + 8} C 1030 22, 1020 580, ${b.x + b.w * 0.5} ${b.y}`,
      "N08->N24": `M ${a.x + a.w * 0.55} ${a.y + a.h} C 185 450, 250 580, ${b.x + b.w * 0.22} ${b.y}`,
      "N11->N28": `M ${a.x + a.w * 0.92} ${a.y + a.h} C 1038 560, 1038 880, ${b.x + b.w * 0.5} ${b.y + b.h}`,
      "N04->N30": `M ${a.x + a.w} ${a.y + a.h * 0.5} C 1054 220, 1054 890, ${b.x + b.w * 0.92} ${b.y}`,
      "N31->N30": `M ${a.x + a.w} ${a.y + a.h * 0.5} C 1044 340, 1044 880, ${b.x + b.w * 0.78} ${b.y}`,
      "N10->N30": `M ${a.x + a.w * 0.55} ${a.y + a.h} C 630 460, 620 790, ${b.x + b.w * 0.58} ${b.y}`,
      "N11->N30": `M ${a.x + a.w * 0.96} ${a.y + a.h} C 1046 580, 1046 937, ${b.x + b.w} ${b.y + b.h * 0.5}`,
      "N21->N26": `M ${a.x + a.w * 0.85} ${a.y + a.h} Q 735 696, ${b.x + b.w * 0.15} ${b.y}`,
      "N22->N27": `M ${a.x + a.w} ${a.y + a.h * 0.82} C 1012 706, 1012 786, ${b.x + b.w} ${b.y + b.h * 0.5}`,
      "N21->N30": `M ${a.x + a.w * 0.42} ${a.y + a.h} C 495 790, 495 860, ${b.x + b.w * 0.42} ${b.y}`,
      "N22->N30": `M ${a.x + a.w * 0.25} ${a.y + a.h} C 745 815, 725 885, ${b.x + b.w * 0.85} ${b.y}`,
      "N19->N32": `M ${a.x + a.w * 0.85} ${a.y} C 260 565, 860 565, ${b.x + b.w * 0.5} ${b.y + b.h}`,
      "N02->N33": `M ${a.x} ${a.y + a.h * 0.8} C -14 260, -14 680, ${b.x} ${b.y + b.h * 0.5}`,
      "N05->N34": `M ${a.x + a.w * 0.5} ${a.y + a.h} C 380 420, 380 650, ${b.x + b.w * 0.5} ${b.y}`,
      "N31->N34": `M ${a.x + a.w * 0.15} ${a.y + a.h} C 690 420, 480 680, ${b.x + b.w * 0.72} ${b.y}`,
      "N22->N34": `M ${a.x + a.w * 0.08} ${a.y + a.h} C 640 760, 490 780, ${b.x + b.w * 0.88} ${b.y}`,
      "N11->N35": `M ${a.x + a.w * 0.82} ${a.y + a.h} C 998 510, 998 765, ${b.x + b.w} ${b.y + b.h * 0.25}`,
      "N21->N35": `M ${a.x + a.w * 0.18} ${a.y + a.h} C 492 715, 492 765, ${b.x + b.w * 0.18} ${b.y}`,
      "N22->N35": `M ${a.x + a.w * 0.22} ${a.y + a.h} C 742 740, 720 778, ${b.x + b.w * 0.82} ${b.y}`,
    };
    if (custom[key]) return custom[key];
    return `M ${a.x + a.w / 2} ${a.y + a.h} C ${a.x + a.w / 2} ${(a.y + b.y) / 2}, ${b.x + b.w / 2} ${(a.y + b.y) / 2}, ${b.x + b.w / 2} ${b.y}`;
  }
  const acx = a.x + a.w / 2, acy = a.y + a.h / 2;
  const bcx = b.x + b.w / 2, bcy = b.y + b.h / 2;
  const sameRow = Math.abs(acy - bcy) < 10;
  if (sameRow) {
    if (bcx > acx) return `M ${a.x + a.w} ${acy} L ${b.x} ${bcy}`;
    return `M ${a.x} ${acy} L ${b.x + b.w} ${bcy}`;
  }
  if (e.from === "N01" && e.to === "N05") {
    return `M ${a.x + a.w * 0.85} ${a.y + a.h} L ${b.x + b.w * 0.15} ${b.y}`;
  }
  if (e.from === "N04" && e.to === "N07") {
    return `M ${a.x + a.w * 0.18} ${a.y + a.h} L ${b.x + b.w * 0.82} ${b.y}`;
  }
  if (e.from === "N22" && e.to === "N25") {
    return `M ${a.x + a.w * 0.12} ${a.y + a.h} L ${b.x + b.w * 0.88} ${b.y}`;
  }
  if (e.from === "N24" && e.to === "N33") {
    return `M ${a.x + a.w * 0.18} ${a.y + a.h} L ${b.x + b.w * 0.82} ${b.y}`;
  }
  // Verticale
  if (bcy > acy) return `M ${acx} ${a.y + a.h} L ${bcx} ${b.y}`;
  return `M ${acx} ${a.y} L ${bcx} ${b.y + b.h}`;
}

function collectAncestors(id) {
  const seen = new Set();
  const stack = [id];
  while (stack.length) {
    const cur = stack.pop();
    for (const p of parents[cur]) {
      if (!seen.has(p.id)) { seen.add(p.id); stack.push(p.id); }
    }
  }
  return seen;
}

function collectDescendants(id) {
  const seen = new Set();
  const stack = [id];
  while (stack.length) {
    const cur = stack.pop();
    for (const c of children[cur]) {
      if (!seen.has(c.id)) { seen.add(c.id); stack.push(c.id); }
    }
  }
  return seen;
}

function renderGraph() {
  const ls = document.getElementById("layer-sections");
  const le = document.getElementById("layer-edges");
  const ln = document.getElementById("layer-nodes");
  ls.innerHTML = ""; le.innerHTML = ""; ln.innerHTML = "";

  for (const s of DATA.sections) {
    const t = el("text", { x: s.x, y: s.y, class: "section-label" }, ls);
    t.textContent = s.label;
  }

  let anc = new Set(), desc = new Set();
  if (highlightMode === "ancestors") {
    anc = collectAncestors(selectedId);
  } else if (highlightMode === "descendants") {
    desc = collectDescendants(selectedId);
  } else {
    for (const p of parents[selectedId]) anc.add(p.id);
    for (const c of children[selectedId]) desc.add(c.id);
  }

  const q = searchTerm.trim().toLowerCase();
  const matchSet = new Set();
  for (const n of DATA.nodes) {
    const sezOk = sezFilter === "all" || String(n.sez) === sezFilter;
    const hay = (n.id + " " + n.title + " " + n.statement + " " + n.file + " " +
      n.decls.map(d => d.name).join(" ")).toLowerCase();
    const qOk = !q || hay.includes(q);
    if (sezOk && qOk) matchSet.add(n.id);
  }

  for (const e of DATA.edges) {
    const isUp = (highlightMode === "ancestors")
      ? ((anc.has(e.to) || e.to === selectedId) && anc.has(e.from))
      : (e.to === selectedId && anc.has(e.from));
    const isDown = (highlightMode === "descendants")
      ? ((desc.has(e.from) || e.from === selectedId) && desc.has(e.to))
      : (e.from === selectedId && desc.has(e.to));
    // Nasconde gli archi extra solo se showExtra è false E non incidono sul nodo selezionato
    if (e.kind === "extra" && !showExtra && !isUp && !isDown) continue;
    let cls = "edge-path";
    let mk = "url(#arr)";
    if (e.kind === "extra") cls += " extra";
    if (isUp) { cls += " hi-up"; mk = "url(#arr-up)"; }
    else if (isDown) { cls += " hi-down"; mk = "url(#arr-down)"; }
    else if (q || sezFilter !== "all" || highlightMode !== "direct") { cls += " dim"; }
    const p = el("path", { d: edgePath(e), class: cls, "marker-end": mk }, le);
    const tt = el("title", {}, p);
    tt.textContent = `${e.from} → ${e.to}` + (e.uses && e.uses.length ? `: usa ${e.uses.join(", ")}` : "");
  }

  for (const n of DATA.nodes) {
    let cls = `node-g cat-${n.cat}`;
    if (n.id === selectedId) cls += " selected";
    else if (anc.has(n.id)) cls += " anc";
    else if (desc.has(n.id)) cls += " desc";
    else if (q || sezFilter !== "all") {
      if (!matchSet.has(n.id)) cls += " dim";
    } else if (highlightMode !== "direct") {
      cls += " dim";
    }
    const g = el("g", { class: cls, "data-id": n.id }, ln);
    el("rect", { x: n.x, y: n.y, width: n.w, height: n.h, class: "box" }, g);
    const idT = el("text", { x: n.x + 8, y: n.y + 11, class: "badge-id" }, g);
    idT.textContent = n.id;
    const okT = el("text", { x: n.x + n.w - 8, y: n.y + 11, class: "badge-ok" }, g);
    okT.textContent = "✓";

    const cy = n.y + n.h / 2 + 2;
    if (n.lines.length === 1) {
      const t = el("text", { x: n.x + n.w / 2, y: cy }, g);
      t.textContent = n.lines[0];
    } else {
      n.lines.forEach((line, i) => {
        const dy = (i - (n.lines.length - 1) / 2) * 18;
        const t = el("text", { x: n.x + n.w / 2, y: cy + dy }, g);
        t.textContent = line;
      });
    }
    g.addEventListener("click", () => {
      selectNode(n.id, true);
    });
  }
}

function escapeHtml(s) {
  return s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
}

function highlightLean(src) {
  const kw = new Set(["import","namespace","end","theorem","lemma","def","private","noncomputable","open","by","let","have","set","show","from","where","fun","if","then","else","match","with","in","do","return","calc","for","Prop","Type","Sort","ℝ","ℕ","ℤ","ℚ"]);
  const tac = new Set(["intro","intros","exact","apply","refine","rw","simp","simp_all","simpa","linarith","nlinarith","ring","ring_nf","field_simp","positivity","omega","rcases","obtain","cases","induction","constructor","ext","congr","change","dsimp","unfold","push","push_neg","push_cast","by_contra","by_cases","filter_upwards","calc","rwa","subst","left","right","linear_combination","split_ifs","interval_cases","conv_rhs","trivial","rfl","choose","exact_mod_cast","norm_num","exfalso"]);
  const lines = src.split("\n");
  let commentDepth = 0;
  return lines.map((raw, idx) => {
    const ln = `<span class="ln">${idx + 1}</span>`;
    let out = "";
    let i = 0;
    while (i < raw.length) {
      // Continua commento blocco multilinea (supporta anche /- annidati)
      if (commentDepth > 0) {
        let j = i;
        while (j < raw.length && commentDepth > 0) {
          if (raw.startsWith("/-", j)) { commentDepth++; j += 2; }
          else if (raw.startsWith("-/", j)) { commentDepth--; j += 2; }
          else { j++; }
        }
        out += `<span class="tok-cm">${escapeHtml(raw.slice(i, j))}</span>`;
        i = j;
        continue;
      }
      // Line comment
      if (raw.startsWith("--", i)) {
        out += `<span class="tok-cm">${escapeHtml(raw.slice(i))}</span>`;
        break;
      }
      // Block comment start (single-line o multi-line)
      if (raw.startsWith("/-", i)) {
        commentDepth = 1;
        let j = i + 2;
        while (j < raw.length && commentDepth > 0) {
          if (raw.startsWith("/-", j)) { commentDepth++; j += 2; }
          else if (raw.startsWith("-/", j)) { commentDepth--; j += 2; }
          else { j++; }
        }
        out += `<span class="tok-cm">${escapeHtml(raw.slice(i, j))}</span>`;
        i = j;
        continue;
      }
      const ch = raw[i];
      if (ch === '"') {
        let j = i + 1;
        while (j < raw.length && raw[j] !== '"') { if (raw[j] === '\\') j++; j++; }
        out += `<span class="tok-str">${escapeHtml(raw.slice(i, j + 1))}</span>`;
        i = j + 1;
        continue;
      }
      if (/[A-Za-z_ℝℕℤℚ]/.test(ch)) {
        let j = i + 1;
        while (j < raw.length && /[A-Za-z0-9_'ℝℕℤℚ₀₁₂]/.test(raw[j])) j++;
        const w = raw.slice(i, j);
        if (kw.has(w)) out += `<span class="tok-kw">${escapeHtml(w)}</span>`;
        else if (tac.has(w)) out += `<span class="tok-tac">${escapeHtml(w)}</span>`;
        else if (/^[A-Z]/.test(w)) out += `<span class="tok-ty">${escapeHtml(w)}</span>`;
        else out += escapeHtml(w);
        i = j;
        continue;
      }
      if (/[0-9]/.test(ch)) {
        let j = i + 1;
        while (j < raw.length && /[0-9]/.test(raw[j])) j++;
        out += `<span class="tok-num">${escapeHtml(raw.slice(i, j))}</span>`;
        i = j;
        continue;
      }
      out += escapeHtml(ch);
      i++;
    }
    return ln + out;
  }).join("\n");
}

function renderRichTex(raw) {
  // Protegge i blocchi matematici $$...$$ e $...$ prima dell'escape HTML
  const mathTokens = [];
  const stash = (m) => {
    const idx = mathTokens.length;
    mathTokens.push(m);
    return `@@MATH_${idx}@@`;
  };
  let s = raw.replace(/\$\$[\s\S]*?\$\$/g, stash);
  s = s.replace(/\$(?!\s)([^$\n]+?)\$/g, stash);
  s = escapeHtml(s);
  s = s.replace(/\\texttt\{([^}]+)\}/g, (_, t) => `<code>${t.replace(/\\_/g, "_")}</code>`);
  s = s.replace(/\\textbf\{([^}]+)\}/g, (_, t) => `<strong>${t}</strong>`);
  s = s.replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>");
  s = s.replace(/Nodo~(\d+)/g, "Nodo $1");
  s = s.replace(/---/g, "—").replace(/--/g, "–");

  // Converte blocchi di testo separati da riga vuota in <p>, <ul>, <ol>
  const blocks = s.split(/\n{2,}/);
  const htmlBlocks = blocks.map(blk => {
    const lines = blk.split("\n");
    const out = [];
    let listType = null;
    const closeList = () => { if (listType) { out.push(`</${listType}>`); listType = null; } };
    for (const line of lines) {
      const mUl = line.match(/^\s*-\s+(.*)$/);
      const mOl = line.match(/^\s*(\d+)\.\s+(.*)$/);
      if (mUl) {
        if (listType !== "ul") { closeList(); out.push("<ul>"); listType = "ul"; }
        out.push(`<li>${mUl[1]}</li>`);
      } else if (mOl) {
        if (listType !== "ol") { closeList(); out.push("<ol>"); listType = "ol"; }
        out.push(`<li>${mOl[2]}</li>`);
      } else {
        closeList();
        out.push(line);
      }
    }
    closeList();
    // Se il blocco contiene liste, evita di avvolgerle dentro <p>
    const joined = out.join("\n");
    if (/^\s*<(ul|ol)>/.test(joined)) return joined;
    return `<p>${joined.replace(/\n/g, "<br>")}</p>`;
  });

  let html = htmlBlocks.join("\n");
  html = html.replace(/@@MATH_(\d+)@@/g, (_, idx) => escapeHtml(mathTokens[Number(idx)]));
  return html;
}

function applyKatex(rootEl) {
  if (!rootEl) return;
  if (typeof window.renderMathInElement === "function") {
    try {
      window.renderMathInElement(rootEl, {
        delimiters: [
          { left: "$$", right: "$$", display: true },
          { left: "$", right: "$", display: false }
        ],
        throwOnError: false,
        strict: "ignore"
      });
    } catch (_) { /* fallback al sorgente */ }
  }
}

function renderDetail() {
  const n = byId[selectedId];
  const pane = document.getElementById("detail");
  const idx = DATA.nodes.findIndex(x => x.id === n.id);
  const prev = idx > 0 ? DATA.nodes[idx - 1] : null;
  const next = idx < DATA.nodes.length - 1 ? DATA.nodes[idx + 1] : null;
  const up = parents[n.id];
  const down = children[n.id];
  const ancCount = collectAncestors(n.id).size;
  const descCount = collectDescendants(n.id).size;

  const upHtml = up.length
    ? up.map(e => {
        const useTitle = e.uses && e.uses.length ? ` title="Usa: ${escapeHtml(e.uses.join(", "))}"` : "";
        return `<button class="dep-btn up" data-jump="${e.id}"${useTitle}>${e.id} · ${byId[e.id].lines.join(" ")}${e.kind === "extra" ? " *" : ""}</button>`;
      }).join("")
    : `<span style="font-size:12px;color:var(--muted)">Nessuna (nodo radice)</span>`;
  const downHtml = down.length
    ? down.map(e => {
        const useTitle = e.uses && e.uses.length ? ` title="Usato via: ${escapeHtml(e.uses.join(", "))}"` : "";
        return `<button class="dep-btn down" data-jump="${e.id}"${useTitle}>${e.id} · ${byId[e.id].lines.join(" ")}${e.kind === "extra" ? " *" : ""}</button>`;
      }).join("")
    : `<span style="font-size:12px;color:var(--muted)">Nessuna (foglia)</span>`;

  const declHtml = n.decls.map(d =>
    `<span class="decl"><span class="k">${d.kind}</span>${escapeHtml(d.name)}</span>`
  ).join("");

  pane.innerHTML = `
    <button class="mobile-back-btn" id="mobileBackBtn">← Torna alla mappa</button>
    <div class="detail-header">
      <h2>${n.id} · ${escapeHtml(n.title)}</h2>
      <button class="close-panel-btn" id="closePanelBtn" title="Chiudi pannello e guarda la mappa a tutto schermo (Esc)" aria-label="Chiudi pannello">✕</button>
    </div>
    <div class="meta-row">
      <span class="chip ok">✓ Compilato · 0 sorry</span>
      <span class="chip">Sezione ${n.sez}</span>
      <span class="chip">${n.lineCount} righe Lean</span>
      <span class="chip" style="font-family:monospace">${escapeHtml(n.module)}</span>
    </div>

    <div class="action-bar">
      <button class="ctrl ${highlightMode === "ancestors" ? "active" : ""}" id="btnAnc">Catena di dipendenze (${ancCount})</button>
      <button class="ctrl ${highlightMode === "descendants" ? "active" : ""}" id="btnDesc">Conseguenze (${descCount})</button>
      <button class="ctrl ${highlightMode === "direct" ? "active" : ""}" id="btnDir">Solo dirette</button>
    </div>

    <div class="block" id="stmtBlock">
      <h3>Enunciato matematico</h3>
      <div class="proof-body" style="padding:0">${renderRichTex(n.statementTex)}</div>
      <p style="margin-top:8px;font-size:12.5px;color:var(--muted)">${escapeHtml(n.note)}</p>
    </div>

    <div class="dep-grid">
      <div class="block" style="margin:0">
        <h3>Dipende da</h3>
        <div class="dep-list">${upHtml}</div>
      </div>
      <div class="block" style="margin:0">
        <h3>Usato da</h3>
        <div class="dep-list">${downHtml}</div>
      </div>
    </div>

    <div class="block">
      <h3>Dichiarazioni Lean 4 nel modulo (${n.decls.length})</h3>
      <div class="decl-list">${declHtml}</div>
    </div>

    <div class="proof-wrap">
      <div class="proof-head">
        <h3>Dimostrazione (LaTeX)</h3>
        <button id="btnProofRender" class="${proofMode === "rendered" ? "active" : ""}">Vista</button>
        <button id="btnProofSrc" class="${proofMode === "source" ? "active" : ""}">Sorgente .tex</button>
        <button id="copyTexBtn">Copia .tex</button>
      </div>
      ${proofMode === "rendered"
        ? `<div class="proof-body" id="proofRendered">${renderRichTex(n.proofTex)}</div>`
        : `<pre class="tex-src">${escapeHtml(n.rawTex)}</pre>`}
    </div>

    <div class="code-wrap">
      <div class="code-head">
        <span>${escapeHtml(n.file)}</span>
        <button id="copyBtn">Copia codice</button>
      </div>
      <pre class="lean">${highlightLean(n.code)}</pre>
    </div>

    <div class="nav-foot">
      ${prev ? `<button class="dep-btn" data-jump="${prev.id}">← ${prev.id} · ${escapeHtml(prev.lines.join(" "))}</button>` : `<span></span>`}
      ${next ? `<button class="dep-btn" data-jump="${next.id}">${next.id} · ${escapeHtml(next.lines.join(" "))} →</button>` : `<span></span>`}
    </div>
  `;

  pane.querySelectorAll("[data-jump]").forEach(btn => {
    btn.addEventListener("click", () => {
      selectNode(btn.dataset.jump, true);
      if (!isMobile()) {
        const target = document.querySelector(`.node-g[data-id="${selectedId}"]`);
        if (target) target.scrollIntoView({ behavior: "smooth", block: "center", inline: "center" });
      }
    });
  });

  const backBtn = document.getElementById("mobileBackBtn");
  if (backBtn) backBtn.onclick = () => setMobileView("map");
  const closeBtn = document.getElementById("closePanelBtn");
  if (closeBtn) closeBtn.onclick = () => setPanelOpen(false);

  document.getElementById("btnAnc").onclick = () => { highlightMode = "ancestors"; renderGraph(); renderDetail(); };
  document.getElementById("btnDesc").onclick = () => { highlightMode = "descendants"; renderGraph(); renderDetail(); };
  document.getElementById("btnDir").onclick = () => { highlightMode = "direct"; renderGraph(); renderDetail(); };
  document.getElementById("btnProofRender").onclick = () => { proofMode = "rendered"; renderDetail(); };
  document.getElementById("btnProofSrc").onclick = () => { proofMode = "source"; renderDetail(); };
  document.getElementById("copyTexBtn").onclick = async (ev) => {
    try {
      await navigator.clipboard.writeText(n.rawTex);
      ev.target.textContent = "Copiato!";
      setTimeout(() => { ev.target.textContent = "Copia .tex"; }, 1400);
    } catch {
      ev.target.textContent = "Errore copia";
    }
  };
  document.getElementById("copyBtn").onclick = async (ev) => {
    try {
      await navigator.clipboard.writeText(n.code);
      ev.target.textContent = "Copiato!";
      setTimeout(() => { ev.target.textContent = "Copia codice"; }, 1400);
    } catch {
      ev.target.textContent = "Errore copia";
    }
  };
  applyKatex(document.getElementById("stmtBlock"));
  if (proofMode === "rendered") applyKatex(document.getElementById("proofRendered"));
}

document.getElementById("search").addEventListener("input", e => {
  searchTerm = e.target.value;
  renderGraph();
  renderList();
});
document.getElementById("sezFilter").addEventListener("change", e => {
  sezFilter = e.target.value;
  renderGraph();
  renderList();
});
document.getElementById("toggleExtra").addEventListener("click", e => {
  showExtra = !showExtra;
  e.target.classList.toggle("active", showExtra);
  renderGraph();
  renderDetail();
});
document.getElementById("themeBtn").addEventListener("click", e => {
  const dark = document.documentElement.getAttribute("data-theme") === "dark";
  document.documentElement.setAttribute("data-theme", dark ? "light" : "dark");
  e.target.textContent = dark ? "Tema scuro" : "Tema chiaro";
  try { localStorage.setItem("analisi1-theme", dark ? "light" : "dark"); } catch (_) {}
});
document.getElementById("togglePanelBtn").addEventListener("click", () => {
  setPanelOpen(!panelOpen);
});
document.getElementById("mobileFilterBtn").addEventListener("click", e => {
  const open = appEl.classList.toggle("filters-open");
  e.currentTarget.classList.toggle("active", open);
  e.currentTarget.setAttribute("aria-expanded", String(open));
  e.currentTarget.textContent = open ? "Filtri ▴" : "Filtri ▾";
});
document.querySelectorAll(".mobile-tabbar button").forEach(btn => {
  btn.addEventListener("click", () => setMobileView(btn.dataset.view));
});
document.getElementById("zoomInBtn").addEventListener("click", () => applyZoom(zoomScale + 0.25));
document.getElementById("zoomOutBtn").addEventListener("click", () => applyZoom(zoomScale - 0.25));
document.getElementById("zoomFitBtn").addEventListener("click", () => {
  applyZoom(1);
  const sc = document.getElementById("graphScroll");
  if (sc) { sc.scrollLeft = 0; sc.scrollTop = 0; }
});
document.addEventListener("keydown", e => {
  if (e.target && (e.target.tagName === "INPUT" || e.target.tagName === "SELECT" || e.target.tagName === "TEXTAREA")) return;
  if (e.key === "Escape") {
    if (isMobile()) {
      if (mobileView === "detail") setMobileView("map");
    } else if (panelOpen) {
      setPanelOpen(false);
    }
  } else if ((e.key === "p" || e.key === "P") && !isMobile()) {
    setPanelOpen(!panelOpen);
  }
});

renderGraph();
renderList();
renderDetail();
window.addEventListener("load", () => {
  applyKatex(document.getElementById("stmtBlock"));
  if (proofMode === "rendered") applyKatex(document.getElementById("proofRendered"));
});
</script>
</body>
</html>
"""

safe_json = json.dumps(payload, ensure_ascii=False).replace("</", "<\\/")
html = HTML_TEMPLATE.replace("__PAYLOAD__", safe_json)
OUT.write_text(html, encoding="utf-8")
print(f"Generated {OUT} ({OUT.stat().st_size:,} bytes)")
print(f"Generated {OUT_TEX} ({OUT_TEX.stat().st_size:,} bytes)")
print(f"Stats: {payload['stats']}")
