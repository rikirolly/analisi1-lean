# Analisi 1 in Lean 4

Formalizzazione completa e collegata in **Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`)** dei **30 moduli** di Analisi Matematica 1, con **zero `sorry`**, **zero import inutilizzati**, **zero assiomi custom** (solo `[propext, Classical.choice, Quot.sound]`) e una **mappa HTML interattiva** generata direttamente dai sorgenti `.lean`.

- **Mappa interattiva online:** https://rikirolly.github.io/analisi1-lean/

## Struttura

- `Analisi1/Sez1/` — Dalla completezza di ℝ (`N01_Completezza` … `N07_NumeroE`)
- `Analisi1/Sez2/` — Da Weierstrass alle derivate (`N08_Weierstrass` … `N14_TappaBuchiTaylorLagrange`)
- `Analisi1/Sez3/` — Dal segno del rapporto incrementale (`N15_PermanenzaSegno` … `N18_ConvessaInX0`)
- `Analisi1/Sez4/` — Dalla continuità agli integrali e alle EDO (`N19_BolzanoValoriIntermedi` … `N30_Picard`)
- `Analisi1.lean` — Modulo radice che importa tutti i 30 nodi
- `proofs/dimostrazioni.tex` — Enunciati e dimostrazioni in LaTeX allineate 1-a-1 ai 30 file `.lean`
- `scripts/build_html.py` — Generatore della mappa HTML interattiva (deriva gli archi **automaticamente** dagli `import` reali e integra le dimostrazioni LaTeX con KaTeX)
- `docs/index.html` — Pagina HTML con grafo SVG cliccabile, catena delle dipendenze, dimostrazione LaTeX (vista KaTeX / sorgente `.tex`) e codice Lean 4 evidenziato
- `docs/dimostrazioni.tex` — Documento LaTeX completo esportabile e compilabile con `pdflatex` / Overleaf

## Dipendenze formali reali (41 archi, DAG puro)

Ogni `import` nei file `.lean` corrisponde esattamente a una chiamata diretta di un teorema del modulo importato (0 import inutilizzati e 0 chiamate dirette nascoste da import transitivi):
- `N04_BernoulliLimiti` importa `N02_Archimede` (`proprieta_archimedea` per i limiti).
- `N08_Weierstrass` importa `N01_Completezza` (`completezza_sup`) e `N06_BolzanoWeierstrass` (`bolzano_weierstrass`).
- `N14_TappaBuchiTaylorLagrange` importa sia `N09_RolleFermat` (`teorema_rolle` per Taylor–Lagrange) sia `N10_Lagrange` (per il tappa-buchi).
- `N16_CrescenteInX0` importa `N01_Completezza` (`completezza_sup`) e `N15_PermanenzaSegno`.
- `N17_TaylorPeano` importa esplicitamente sia `N15_PermanenzaSegno` sia `N16_CrescenteInX0`.
- `N19_BolzanoValoriIntermedi` importa `N01_Completezza` (`completezza_sup`).
- `N20_MediaIntegrale` importa `N08_Weierstrass` e `N19_BolzanoValoriIntermedi`.
- `N23_HeineCantor` importa `N06_BolzanoWeierstrass` (`bolzano_weierstrass`).
- `N24_ContinuaIntegrabile` importa `N02_Archimede`, `N08_Weierstrass` e `N23_HeineCantor`.
- `N26_PerPartiSostituzione` importa `N21_TFC` e `N22_TorricelliBarrow`.
- `N27_TaylorRestoIntegrale` importa `N22_TorricelliBarrow` e `N26_PerPartiSostituzione`.
- `N28_Wronskiano` importa `N11_MonotoniaDerivata` (`costante_di_deriv_zero`, `decrescente_di_deriv_nonpos`, `crescente_di_deriv_nonneg`).
- `N29_Forzate` importa `N28_Wronskiano` (principio di sovrapposizione).
- `N30_Picard` **non** dipende più da `N29_Forzate`: importa invece `N11_MonotoniaDerivata`, `N21_TFC` e `N22_TorricelliBarrow` (lemma di Grönwall e unicità bilatera di Picard–Lindelöf).

## Comandi utili

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build Analisi1           # compila tutti i 30 moduli
python3 scripts/build_html.py # rigenera docs/index.html dai file .lean
```
