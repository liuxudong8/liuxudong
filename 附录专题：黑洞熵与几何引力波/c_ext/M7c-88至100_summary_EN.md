# Summary (M7c-88 to M7c-100): From the Vacuum Catastrophe to the First Dimension

> The thirteen stages can be stated in one sentence: **turning "why is the cosmological constant so small" from a complaint into a chain with an auditable ledger, a verifiable bridge, and a defensible boundary.**
>
> We went wrong twice along the way (uniqueness as criterion; 18° as an angle). Both were overturned on the spot and recorded as meta-disciplines. **The main purpose of this summary is to hold position: to state clearly what is hard, what is soft, and what we explicitly do not touch.**

---

## §0　In one sentence

**The framework can now write \(\Omega_m=1/(1+\sqrt5)\) exactly, seat it on the "sum + difference" of the \(A_5\) character table, split \(10^{122}\) into "geometric ratio 121.86 + pure number 1.08", and requires only one dimension \(\ell\) — while \(\ell\) is pinned simultaneously by two independent observations, gravity and dark energy, to within 0.15%.**

**What must not be added: this does not explain why the universe is the way it is. It says only that, if the structure is this one, then these numbers follow necessarily.**

---

## §1　Three hard results

### 1.1 The shares (longest and most precise link)

\[
\Omega_m=\frac{1}{1+\sqrt5}=\frac{\sqrt5-1}{4}=\sin18^\circ=\cos72^\circ=\frac{1}{2\varphi}=\cos36^\circ-\frac12=-\cos108^\circ=0.309016994375
\]

**Nine equivalent forms, sympy agreement better than \(10^{-25}\).**

\[
\Omega_\Lambda=\frac{\sqrt5}{1+\sqrt5}=\frac{5-\sqrt5}{4}=1-\sin18^\circ=0.690983
\]

**Degrees of freedom 2→1**: the numerator \(1\) differs from \(\sqrt5\) by exactly \(1\), so the two shares sum to exactly 1. **Flatness is not an imposed constraint; it is an algebraic consequence.**

**Against observation**: Planck 2018 gives \(\Omega_\Lambda=0.6889\pm0.0056\) — route B at \(0.37\sigma\), route A (\(2\pi/9=0.698132\)) at \(1.65\sigma\). DESI 2024 gives \(0.693\pm0.005\), route B at \(0.40\sigma\).

### 1.2 Provenance of the denominator (the only route with a bridge)

In the \(A_5\) character table (all 25 inner products verified exactly), **\(\varphi\) occupies only 4 of 25 entries**, entirely in the \(2\times2\) corner of "two 3-dimensional representations × two 5-classes"; the other 21 entries are rational:

\[
\text{sum}=\chi_3(5)+\chi_{3'}(5)=\varphi-\varphi^{-1}=1,\qquad
\text{diff}=\chi_3(5)-\chi_{3'}(5)=\varphi+\varphi^{-1}=\sqrt5
\]

\[
\Omega_m=\frac{\text{sum}}{\text{sum}+\text{diff}},\qquad \Omega_\Lambda=\frac{\text{diff}}{\text{sum}+\text{diff}}
\]

**No free factor.** Falsifiability check: 8 distinct table values, 64 pairwise ratios, **0** fall within \(\pm0.5\%\) of either \(\Omega\) — so the shares are not copied from the table; they must pass through sum/diff/normalisation.

### 1.3 Exact split of \(10^{122}\)

\[
\frac{M_P^4}{\rho_\Lambda}=\left(\frac{R_H}{\ell_P}\right)^{2}\cdot\frac{8\pi}{3\Omega_\Lambda}
\]

| Term | Value | \(\log_{10}\) | Whose problem |
|---|---|---|---|
| \((R_H/\ell_P)^2\) | \(7.2111\times10^{121}\) | **121.86** | Geometric ratio, no explanation needed |
| \(8\pi/(3\Omega_\Lambda)\) | \(12.124\) (B) / **\(12.000000\)** (A) | **1.08** | **The entire problem** |
| \(M_P^4/\rho_\Lambda\) | \(8.7696\times10^{122}\) | **122.94** | — |

**The celebrated "122 orders of magnitude" is low by about one order; the exact figure is 122.94.** Bookkeeping: 121.86 comes from the definitions of \(H_0\) and \(M_P\); 1.08 comes from a pure number.

**Route A's second factor is exactly \(12.000000\)** — the "12" *is* that precise 1.08.

### 1.4 The first dimension (newest result)

Since \(c\) and \(\hbar\) are unit conversions (definitional),

\[
[T]=\frac{[L]}{c},\qquad [M]=\frac{\hbar}{[L]c},\qquad [G]=\frac{[L]^2c^3}{\hbar}
\]

**Time, mass and \(G\) are not independent dimensions; entropy \(A/4\) is dimensionless. The framework has exactly one free axis, \(\ell\).**

\[
\rho_\Lambda=\frac{3\Omega_\Lambda}{8\pi}\cdot\frac{c^2H_0^2}{G}=\frac{k\,\hbar H_0^2}{\ell^2c},\qquad k=\frac{3\Omega_\Lambda}{8\pi}
\]

| Pinned by | \(\ell\) | Deviation |
|---|---|---|
| Newton's constant \(G\) | \(\ell_P=1.616229\times10^{-35}\) m | definition |
| Dark-energy density \(\rho_\Lambda\) | \(1.618670\times10^{-35}\) m (B) | linear **0.151%**, area 0.302% |
| \(A/4=s\) | \(1.11\,\ell_P\) | linear 11%, area 23% (**later ruled not a pinning; see §3**) |

**SI check**: \(\rho_\Lambda=5.299113\times10^{-10}\ \mathrm{J/m^3}\) against the observed \(5.283310\times10^{-10}\); **ratio \(1.002991\), agreeing with \((\ell/\ell_P)^2=1.003024\) to \(3\times10^{-5}\)** — dimensional closure, and the residual is exactly the scale's residual.

**\(G\) comes from gravity (solar system, laboratory); \(\rho_\Lambda\) from cosmology (Hubble scale). Two completely unrelated observations pin the same scale simultaneously. A free parameter cannot do that.**

---

## §2　Two methodological results (weightier than any number)

### 2.1 Meta-discipline 271: proxy criteria may only refute

**Uniqueness, \(\sigma\)-ranking, falsifiability-by-combination, and back-solving from experimental precision are all necessary-but-insufficient.**

**Safe for demotion and exclusion; unsafe for promotion and establishment.**

**The symptom of misuse: the conclusion happens to be right, the reason is not.**

**This was not one lapse but four of the same origin**: M7c-87b (back-solving \(J\) from experiment), M7c-91 (\(\sigma\)-ranking as verdict), M7c-94 (uniqueness as "strong"), M7c-98 (unique provenance ⇒ layer ④ holds). **Of the four conclusions only the last depended on the faulty reason; its wording is withdrawn, the fact retained.**

### 2.2 Discipline 272: a scale is free only if not double-pinned

**Pinned by one observation means "chosen"; pinned simultaneously by two independent observations means "structural".**

**This is the same thing as the bridge, seen from the other side: a bridge connects two structures; 272 has two observations pinning one scale.**

### 2.3 The criterion that survives

**Not "unique", but "bridged".**

- **Route A (\(1/12\)) is defective not because 12 is not unique, but because it has no bridge**: 12 is a size number (edge/face/vertex count) and bears no structural relation to a *fraction* — "a cube has 12 edges", however unique, cannot imply "dark energy is 12 parts in something".
- **Route B (\(\sqrt5\)) is strong not because \(\sqrt5\) is unique, but because it is bridged**: "sum/difference → part/whole" is the native construction for a share, independent of any object pool.

**Uniqueness depends on the pool (12 appears in 4 of 5 Platonic solids; change the pool and the verdict changes) and is therefore not a structural property.**

---

## §3　Position: what we claim and what we do not

### Claims (verifiable)

| # | Claim | How to check |
|---|---|---|
| S1 | \(\Omega_m=1/(1+\sqrt5)\), nine equivalent forms | sympy, \(<10^{-25}\) |
| S2 | This number sits at "sum + difference" of the \(A_5\) characters, \(2\chi_3(5)\) | all 25 inner products verified |
| S3 | The shares summing to 1 is algebraic, not imposed | identity \(1+\sqrt5=2\varphi\) |
| S4 | \(10^{122}=121.86+1.08\); the first is definition, the second is a pure number | exact split, identity |
| S5 | The framework needs only one dimension \(\ell\) | \(c,\hbar\) are definitional |
| S6 | \(\ell\) is double-pinned by \(G\) and \(\rho_\Lambda\) to 0.151% | SI check, ratio 1.002991 |

### Non-claims

| # | Non-claim | Reason |
|---|---|---|
| N1 | **We do not claim to have solved the vacuum catastrophe** | the split is an identity and carries no information |
| N2 | **We do not claim the split explains anything** | same |
| N3 | **We do not claim "12" has provenance** | 12 is unbridged, merely a size number |
| N4 | **We do not claim \(G_{\rm geo}\) is a dimensional issue** | it is G+n; dimension is irrelevant |
| N5 | **We do not claim "derived" means "new prediction"** | three-layer ledger (268); keep them separate |
| N6 | **We do not claim 3D uniqueness is a chosen stage** | a one-component knot locks 3D; it is a dimensional lock of the object |
| N7 | **We do not claim uniqueness constitutes provenance** | 271; proxy criteria do not affirm |
| N8 | **We do not claim 0.151% has structural meaning** | it depends only on \(\Omega_\Lambda\) and observational precision, not on theory |

### Open (undecided, not pretended otherwise)

- **\(A/4\) is withdrawn as a pinning** — it back-solves a scale from an equation the framework still has to prove (the very thing this annex is named after). **If the equation holds, the procedure is circular; if it fails, the value is a wrong back-solution.** With it removed, only two valid pins remain, \(G\) and \(\rho_\Lambda\), agreeing to 0.151% — **so the "two lengths" problem does not exist; the ledger is cleaner, not messier.** ~~What remains of the 23% is a decidable question: \(s=\ln48\) and the area \(4\pi\) cannot both hold (either repair the support of \(s\), or admit a discrete area \(4\ln48=15.4848\)).~~ **Settled by M7c-102 — and the answer is neither option.** M7c-52 had already killed \(48^n\) (at \(n=3\) the actual count misses by a factor 13.33); M7c-101's continued use of \(\ln48\) was a hard error and is void. M7c-102 supplies a **type theorem**: \(\ln(\text{integer})/n=\pi\) has no integer solution, while integer lattice points can drive the residual down to \(\sim10^{-19}\) — so **neither "it matches" nor "it is off by 23%" carries any evidential weight**. **The 23% is the unavoidable residual of approximating \(\pi\) by the log of an integer: it can be made large or small, never zero. \(A/4=s\) is therefore "undecidable" in the labelling scheme** (per discipline 268's three ledgers: the ontological layer need not be withdrawn, the **decidable layer is empty**). The only way out: \(S\) must carry per-configuration weights (a measure).
- **Which \(A_5\) representation carries which share** (\(\chi_3\) or \(\chi_{3'}\) for matter): bridge open, direction undetermined. Does not affect "sum to 1, ratio \(\sqrt5:1\)".
- **Character table of \(2A_5\)**: the only promising route to closing the loop; not done.
- **Coarse-graining operator**: no proposal for the map from discrete configurations to continuum fields.

---

## §4　Where this sits relative to the mainstream

### 4.1 Not a quantum-gravity candidate

**Positioning since M7c-65: this is an "exhaustive consistency check on discrete structures", not a theory of quantum gravity.**

**It does not ask "how is spacetime quantised"; it asks "given a set of assembly rules, which 3D shapes can be assembled, and which admit complete hyperbolic structures".**

### 4.2 What the mainstream does, and what we do not do

| Mainstream route | Approach | Relation to this framework |
|---|---|---|
| String theory | extra dimensions, compactification, landscape | no conflict; different question |
| Loop quantum gravity | spin networks, area quantisation | **shares the discrete + area-quantum intuition**; but LQG's Immirzi parameter \(\gamma\) is free, whereas the corresponding slot here, \(\ell\), is double-pinned |
| Causal sets | discrete events, partial order | both start discrete; causal sets have no "assembly" step |
| Asymptotic safety | UV fixed point of gravity | dimensional-analysis route, not discrete |
| Holography / AdS-CFT | boundary encodes bulk | **the \(\ell\leftrightarrow\) boundary duality is shared language**, but AdS is not assumed here |

### 4.3 What the mainstream does not have

**No mainstream route says "the dark-energy share is a representation-theoretic constant of a finite group".**

**This is not a claim that the mainstream is wrong; it is that the slot is empty.**

**Nor does the mainstream proceed by "first list the admissible shapes, then discuss dynamics"** — it takes a continuum manifold as given and then quantises. **This framework reverses the order: ask what discrete assembly can build, and let the continuum emerge.**

### 4.4 Three admissions

1. **No dynamics.** The list is static and predicts no evolution. The user's "list of admissible 3D shapes + 1D = a world" is a direction, not a result.
2. **3D only.** The 1D landing point is undecided (I favour "1D = knot" over "1D = time"; the user has not confirmed).
3. **No independent prediction.** Apart from the *form* of \(\rho_\Lambda\), everything so far is agreement with known values, not prediction of new ones.

---

## §5　Three sentences to remember

**First: the chain is complete, and it carries its weight at exactly one point.**

**From "\(\Omega_m\) is some number" to "that number is the sum and difference of \(A_5\) characters" to "the shares necessarily sum to 1" to "the 1.08 in \(10^{122}\) is that number" — every step is checkable. But the whole chain bears on one point: \(\Omega_\Lambda\) must genuinely come from the assembly side.**

**Second: both wrong turns left method behind.**

**Uniqueness as criterion (271); 18° as an angle (256) — the wrong parts are withdrawn, the methodological parts remain, and they have outlived the verdicts that spawned them.**

**Third: a dimension is not derived, it is pinned.**

**"Units are definitional" is right, but once defined, two independent observations come to test them. Here \(G\) and \(\rho_\Lambda\) differ by 0.15% and pass; the 11% of \(A/4\) is not a "failure" — it never was a pinning at all (back-solving a scale from an unproven internal equation is circular when the equation holds and a wrong value when it does not).**

**\(\Longrightarrow\) Removing one entry that never belonged on the table leaves two that agree. This is not hiding a conflict; it is taking the row off the table.**

**\(\Longrightarrow\) The scale that passed is \(\ell=1.0015\,\ell_P\). That is the first dimension this framework has obtained.**

---

## §6　Open items

| # | Item | Nature |
|---|---|---|
| 1 | Character table of \(2A_5\) | the only promising loop-closing route |
| 2 | Which of \(\chi_3/\chi_{3'}\) carries matter | bridge open, direction undetermined |
| 3 | Dynamics of \(\Omega_m\) in the early universe | the only possible test of "2→1"; needs new structure |
| 4 | ~~Decide between "\(s=\ln48\)" and "area \(4\pi\)"~~ **Closed by M7c-102: not a choice between two options but a type mismatch — ruled "undecidable"** | item closed; spawns a new opening — **how to write the measure** (volume weighting / symmetry weighting / algebraic weights from the gluing equations; none computed) |
| 5 | The 1D landing point (knot vs time) | needs the user's decision |
| 6 | Coarse-graining operator | the one place in the whole chain needing new structure |
| 7 | \(\rho_\Lambda\) precision below 1% | then A/B becomes decidable |

---

## §7　Index of stages

| Stage | Content | Commit |
|---|---|---|
| 88 | Vacuum catastrophe, side by side | `dd86679` |
| 89 | Dissolving the vacuum catastrophe | `5b634d3` |
| 90 | The status of "derived" (three-layer ledger) | `91091c4` |
| 91 | Survey of \(\Omega_\Lambda\) candidates | `2013281` |
| 92 | 18° is not in the table (later overturned) | `c372b22` |
| 93 | Algebraic identity of \(\Omega_m\) | `2b01986` |
| 94 | Uniqueness of \(Q(\sqrt5)\) | `1bab8b7` |
| 95 | \(Q(\sqrt5)\) layer by layer | `1bab8b7` |
| 96 | What 12 is; route A demoted | `bda2790` |
| 97 | One number generating two shares | `ea7a3b2` |
| 98 | \(\varphi\) inside the \(A_5\) character table | `e67e9d9` |
| 99 | Uniqueness is not a criterion (meta-discipline 271) | `a3bc035` |
| **100** | **The first dimension (discipline 272)** | **`91c7086`** |
