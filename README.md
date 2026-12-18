# Analisi 1 in Lean 4

Formalizzazione completa e collegata in **Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`)** dei **30 nodi** della mappa di Analisi Matematica 1, con **zero `sorry`**, **zero assiomi custom** (solo `[propext, Classical.choice, Quot.sound]`) e una **pagina HTML interattiva** generata direttamente dai sorgenti `.lean`.

## Struttura

- `Analisi1/Sez1/` — Dalla completezza di ℝ (`N01_Completezza` … `N07_NumeroE`)
- `Analisi1/Sez2/` — Da Weierstrass alle derivate (`N08_Weierstrass` … `N14_TappaBuchiTaylorLagrange`)
- `Analisi1/Sez3/` — Dal segno del rapporto incrementale (`N15_PermanenzaSegno` … `N18_ConvessaInX0`)
- `Analisi1/Sez4/` — Dalla continuità agli integrali e alle EDO (`N19_BolzanoValoriIntermedi` … `N30_Picard`)
- `Analisi1.lean` — Modulo radice che importa tutti i 30 nodi
- `scripts/build_html.py` — Generatore della mappa HTML interattiva
- `docs/index.html` — Pagina HTML autonoma con grafo SVG cliccabile, catena delle dipendenze e codice Lean 4 evidenziato

## Comandi utili

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build Analisi1          # compila tutti i 30 moduli
python3 scripts/build_html.py # rigenera docs/index.html dai file .lean
```

## Nota sulle dipendenze

Ogni nodo usa esplicitamente i teoremi dei nodi predecessori tramite gli `import` Lean:
- `N20_MediaIntegrale` importa sia `N19_BolzanoValoriIntermedi` sia `N08_Weierstrass` (per il minimo e massimo su `[a, b]`, indicato con arco tratteggiato nella mappa HTML).
- `N24_ContinuaIntegrabile` dimostra l'integrabilità secondo Darboux direttamente da `heine_cantor_eps_delta` (`N23`), più un ponte verso `IntervalIntegrable` di Mathlib.
- `N28_Wronskiano` dimostra in modo autocontenuto l'unicità di Cauchy omogenea tramite l'energia `E(x) = z(x)² + z'(x)²`.
- `N30_Picard` è collegato dopo `N29_Forzate` per rispecchiare la disposizione dello schema, ma dimostra autonomamente il lemma integrale di Grönwall e l'unicità bilatera di Picard–Lindelöf.
