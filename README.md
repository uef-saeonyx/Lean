# UEF — Unified Existence Framework

Formalization and machine verification of *The Unified Existence Framework: The Law of Reciprocity and the Reciprocal Existence Theorem*.

**Author:** Jake McDonough  
**ORCID:** 0009-0004-2033-2958  
**Contact:** jake@saeonyx.com

---

## Status (2026-12-02)

### Machine verification (Supplementary Software S5)

| Metric | Result |
|--------|--------|
| Relations checked | **1407** |
| YES | **1407** |
| NO | **0** |

Exact arithmetic (SymPy) + Z3. No floating point. Deterministic.  
The reciprocity skeleton (forward traversal, reverse traversal, fixed point, uniqueness, rigidity) is included and returns YES under the Tarski consequence-operator axioms.

### Lean 4 formalization

| Metric | Count |
|--------|--------|
| Declarations with **no axioms** | **854** |
| Declarations still depending on classical axioms | **690** |
| Unused-variable warnings (Greek binders) | 10 |

Build: `lake build` succeeds.

Largest axiom-free namespaces: `UEF.Num` (501), `UEF.Gravity` (66), `UEF.Record` (44), `UEF.Exact` (36), `UEF.StandardModel` (23).

---

## Goal of the formalization

Rewrite the remaining classical / Mathlib-dependent material so that:

1. No `import Mathlib` is required for the core results.
2. No reliance on `Classical.choice`, `propext`, or `Quot.sound` where avoidable.
3. Proofs stay inside pure field arithmetic (`+ − × ÷`) and the custom algebraic decision procedure already used in the Standard Model / geodesic sections.
4. Leftover Greek-index binders (`μ ν ρ …`) are removed.

The partial Standard Model section already demonstrates the target style (pure `Q` operations, `Alg.proveQ`, no Mathlib).

---

## Repository layout

```
.
├── UEF.lean              # main formalization (current intermediate)
├── Axioms.lean           # #print axioms dump used for the dependency report
├── lakefile.lean
├── calc/                 # S5 verification engine (modular)
│   ├── runner.py
│   ├── calc.py
│   └── …                 # section modules
├── data/                 # required by S5
│   ├── source_checks.json
│   ├── manuscript_display_lines.json
│   └── text_units.json
└── record.json           # last successful S5 run (1407 YES)
```

---

## Running the verifications

### Lean

```bash
lake build
```

### S5 (exact arithmetic + Z3)

```bash
cd calc
pip install sympy z3-solver
python3 runner.py
```

Produces `record.json`. Expected result: `TOTAL 1407 {'YES': 1407}`.

---

## What is already machine-checked

- All algebraic and numerical relations appearing in the manuscript that can be decided by exact arithmetic or first-order Z3.
- The abstract reciprocity claims under the standard properties of a consequence operator (`X ⊆ Cn(X)`, `Cn(Cn(X)) = Cn(X)`).
- Source citations against the named MIT curriculum and standard references (see `data/source_checks.json`).

## What remains for Lean

- Convert the 690 still-classical declarations to the pure style.
- Eliminate the Mathlib import from the core path.
- Replace analysis / measure-theoretic scaffolding with elementary constructions where the manuscript only needs the algebraic content.

---

## Related materials

- Main manuscript (419 pp)
- S3 — Definitions, Notation, Glossary, Bibliography
- S5 — Verification of the Mathematics (report)
- SAEONYX (S4) — executable realization

---

## License

Copyright 2026 Jake McDonough.  
Permission is granted to read, build, and run the software to check the claims of the manuscript. No other right is granted.
