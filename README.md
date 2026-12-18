# Analisi 1 in Lean 4

Formalizzazione completa e collegata in **Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`)** dei **36 moduli** di Analisi Matematica 1 (**137 teoremi/lemmi pubblici**), con **zero `sorry`**, **zero import inutilizzati**, **zero assiomi custom** (solo `[propext, Classical.choice, Quot.sound]`) e una **mappa HTML interattiva** generata direttamente dai sorgenti `.lean`.

- **Mappa interattiva online:** https://rikirolly.github.io/analisi1-lean/

## Struttura

- `Analisi1/Sez1/` — Dalla completezza di ℝ (`N01_Completezza` … `N07_NumeroE`, `N31_CriterioCauchy`)
- `Analisi1/Sez2/` — Da Weierstrass alle derivate (`N08_Weierstrass` … `N14_TappaBuchiTaylorLagrange`, `N32_InversaContinuaDerivata`)
- `Analisi1/Sez3/` — Dal segno del rapporto incrementale (`N15_PermanenzaSegno` … `N18_ConvessaInX0`)
- `Analisi1/Sez4/` — Dalla continuità agli integrali e alle EDO (`N19_BolzanoValoriIntermedi` … `N30_Picard`, `N33_MonotonaIntegrabile` … `N36_BaseEDO2Costanti`)
- `Analisi1.lean` — Modulo radice che importa tutti i 36 nodi
- `proofs/dimostrazioni.tex` — Enunciati e dimostrazioni in LaTeX allineate 1-a-1 ai 36 file `.lean`
- `scripts/build_html.py` — Generatore della mappa HTML interattiva (deriva gli archi **automaticamente** dagli `import` reali e integra le dimostrazioni LaTeX con KaTeX)
- `docs/index.html` — Pagina HTML con grafo SVG cliccabile, catena delle dipendenze, dimostrazione LaTeX (vista KaTeX / sorgente `.tex`) e codice Lean 4 evidenziato
- `docs/dimostrazioni.tex` — Documento LaTeX completo esportabile e compilabile con `pdflatex` / Overleaf

## Dipendenze formali reali (55 archi, DAG puro)

Ogni `import` nei file `.lean` corrisponde esattamente a una chiamata diretta di un teorema del modulo importato (0 import inutilizzati e 0 chiamate dirette nascoste da import transitivi):
- `N04_BernoulliLimiti` importa `N02_Archimede` (`proprieta_archimedea`).
- `N08_Weierstrass` importa `N01_Completezza` (`completezza_sup`) e `N06_BolzanoWeierstrass`.
- `N14_TappaBuchiTaylorLagrange` importa `N09_RolleFermat` e `N10_Lagrange`.
- `N16_CrescenteInX0` importa `N01_Completezza` e `N15_PermanenzaSegno`.
- `N17_TaylorPeano` importa `N15_PermanenzaSegno` e `N16_CrescenteInX0`.
- `N19_BolzanoValoriIntermedi` importa `N01_Completezza`.
- `N20_MediaIntegrale` importa `N08_Weierstrass` e `N19_BolzanoValoriIntermedi`.
- `N23_HeineCantor` importa `N06_BolzanoWeierstrass`.
- `N24_ContinuaIntegrabile` importa `N02_Archimede`, `N08_Weierstrass` e `N23_HeineCantor`.
- `N26_PerPartiSostituzione` importa `N21_TFC` e `N22_TorricelliBarrow`.
- `N27_TaylorRestoIntegrale` importa `N22_TorricelliBarrow` e `N26_PerPartiSostituzione`.
- `N28_Wronskiano` importa `N11_MonotoniaDerivata`.
- `N29_Forzate` importa `N28_Wronskiano`.
- `N30_Picard` importa `N04_BernoulliLimiti`, `N31_CriterioCauchy`, `N10_Lagrange`, `N11_MonotoniaDerivata`, `N21_TFC` e `N22_TorricelliBarrow` (Lipschitz da derivata limitata, Grönwall, unicità bilatera ed esistenza locale di Picard–Lindelöf).
- `N31_CriterioCauchy` importa `N06_BolzanoWeierstrass`.
- `N32_InversaContinuaDerivata` importa `N19_BolzanoValoriIntermedi`.
- `N33_MonotonaIntegrabile` importa `N02_Archimede` e `N24_ContinuaIntegrabile`.
- `N34_IntegraliImpropri` importa `N05_MonotonaRegolare`, `N31_CriterioCauchy` e `N22_TorricelliBarrow`.
- `N35_EDOLineare1` importa `N11_MonotoniaDerivata`, `N21_TFC` e `N22_TorricelliBarrow`.
- `N36_BaseEDO2Costanti` importa `N28_Wronskiano`.

## Comandi utili

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build Analisi1           # compila tutti i 36 moduli
python3 scripts/build_html.py # rigenera docs/index.html e docs/dimostrazioni.tex dai file .lean
```
