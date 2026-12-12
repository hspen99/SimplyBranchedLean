# SimplyBranched

A Lean 4 formalisation of *Simply Branched Covers of Curves and Wild Conductor Exponents* by Harry Spencer ([arXiv:2607.24454](https://arxiv.org/abs/2607.24454)).

## Main Results

Standalone statements of the main theorems live in [`Challenge.lean`](Challenge.lean) (under `namespace SimplyBranchedChallenge`, without importing `SimplyBranched`) and are proved in [`Solution.lean`](Solution.lean) from [`SimplyBranched/MainResults.lean`](SimplyBranched/MainResults.lean).

| Declaration | Paper Result | External Assumptions |
|---|---|---|
| `SimplyBranchedChallenge.theorem_1_1` | **Theorem 1.1**: Every finite flat cover $\pi : C \to D$ of smooth proper curves over a finite extension $K/\mathbb{Q}_p$ (with $D$ projective) deforms in a family over a locally finite-type $K$-scheme $T$ whose simply branched fibres are $p$-adically dense near the base point. | None |
| `SimplyBranchedChallenge.proposition_1_2` | **Proposition 1.2**: For a non-degenerate curve embedding $C \hookrightarrow \mathbb{P}^r_K$ over a finite extension $K/\mathbb{Q}_p$, the locus of simply branched pencils in $\mathrm{Gr}(2, W)_K$ is Zariski open, non-empty, and $p$-adically dense in $\mathrm{Gr}(2, W)(K)$. | None |
| `SimplyBranchedChallenge.corollary_1_3` | **Corollary 1.3**: For a degree-$d < p$ finite flat cover $\pi : C \to \mathbb{P}^1_K$ étale at $\infty$ over a finite extension $K/\mathbb{Q}_p$ ($p \neq \ell$), $\operatorname{sw}_K(H^1_{\mathrm{\acute{e}t}}(C_{\bar{K}}, \mathbb{Q}_\ell)) = w_K(\pi)$. | `SimplyBranchedDegreeTwoReduction` (see below) |
| `SimplyBranchedChallenge.theorem_2_7` | **Theorem 2.7**: Over any complete characteristic-$0$ nontrivially normed field $K$, every finite flat cover $\pi : C \to D$ of smooth proper curves (with $D$ projective) deforms over a smooth, geometrically integral $K$-scheme $T$ with simply branched fibres analytically dense near $t_0 \in T(K)$. | None |
| `SimplyBranchedChallenge.proposition_2_8` | **Proposition 2.8**: Formal algebraisation of any compatible formal system of deformations of a finite flat cover $\pi : C \to D$ over $k[\![t]\!]$. | None |
| `SimplyBranchedChallenge.isOpen_simplyBranched` | **Lemma 2.11**: Zariski openness of the simply branched locus in a relative family of curve covers over a locally Noetherian base in characteristic $0$. | None |
| `SimplyBranchedChallenge.lemma_3_1` | **Lemma 3.1**: Zariski openness and non-emptiness (with a $\bar{k}$-point) of the simply branched pencil locus $\Omega_C \subseteq \mathrm{Gr}(r-2, \mathbb{P}^r_k)$ in characteristic $0$. | None |
| `SimplyBranchedChallenge.proposition_3_2` | **Proposition 3.2**: Analytic density of the dual simply branched pencil locus $\Omega' \subseteq \mathrm{Gr}(2, W)(K)$ over any characteristic-$0$ nontrivially normed field $K$. | None |
| `SimplyBranchedChallenge.ddmm_theorem_11_3` | **DDMM Theorem 11.3**: For a degree-$2$ cover $\pi_H : H \to \mathbb{P}^1_K$ étale at $\infty$ over a finite extension $K/\mathbb{Q}_p$ ($p > 2$, $p \neq \ell$), $\operatorname{sw}_K(H^1_{\mathrm{\acute{e}t}}(H_{\bar{K}}, \mathbb{Q}_\ell)) = w_K(\pi_H)$. | None |
| `SimplyBranchedChallenge.kisin_local_constancy` | **Kisin's local constancy**: For a relative smooth proper curve over a locally finite-type $K$-scheme $T$ ($K/\mathbb{Q}_p$, $p \neq \ell$), $\operatorname{sw}_K(H^1_{\mathrm{\acute{e}t}}(\mathcal{C}_{t, \bar{K}}, \mathbb{Q}_\ell))$ is locally constant in the $p$-adic topology on $T(K)$. | None |

### External Assumption for Corollary 1.3

All deformation-theoretic results (`theorem_1_1`, `theorem_2_7`, `proposition_2_8`, `isOpen_simplyBranched`), fixed-source pencil density (`proposition_1_2`, `lemma_3_1`, `proposition_3_2`), DDMM Theorem 11.3 (`ddmm_theorem_11_3`), and Kisin's local constancy (`kisin_local_constancy`) are completely unconditional. Only `corollary_1_3` takes an explicit hypothesis structure (`SimplyBranchedDegreeTwoReduction` in [`ChallengeDefs.lean`](ChallengeDefs.lean) / [`SimplyBranched/Conductors/MainApplication.lean`](SimplyBranched/Conductors/MainApplication.lean)) encapsulating the cited reduction in Spencer §1.2 from simply branched covers of degree $< p$ to degree-$2$ covers with the same branch locus and wild conductor exponent.

## Repository Layout

- `ChallengeDefs.lean` — Shared standalone definitions for the main theorem statements (without importing `SimplyBranched`), imported by both `Challenge.lean` and `Solution.lean`.
- `Challenge.lean` — Standalone statements of the main theorems (uses `sorry` by design as the Comparator challenge file).
- `Solution.lean` — Proof of every theorem in `Challenge.lean`, bridged from `SimplyBranched.MainResults`.
- `comparator.json` — Configuration for independent verification with Lean Comparator.
- `SimplyBranched.lean` — Root library module importing all submodules.
- `SimplyBranched/` — Full Lean 4 formalisation:
  - `Basic.lean` — Smooth proper curves, finite flat covers, geometric fibres, ramification multiplicities, and simply branched covers.
  - `PadicTopology.lean` — Analytic / $p$-adic topology on $K$-points of locally finite-type $K$-schemes and density of non-empty Zariski opens.
  - `FixedSource.lean` & `FixedSource/` — Section 3: curve embeddings, Grassmannian duality, incidence variety, Lefschetz pencils, Lemma 3.1, Proposition 3.2, and Proposition 1.2.
  - `Deformation/` — Section 2: infinitesimal deformation theory (Propositions 2.2–2.3, Lemmas 2.4–2.6, 2.9–2.11), formal algebraisation (Proposition 2.8), Popescu/Artin approximation and descent, Theorem 2.7, and Theorem 1.1.
  - `Conductors/` — Section 1.2 wild conductor application:
    - `WildConductor.lean` & `WildConductor/` — Local integers, $\ell$-adic pro-étale cohomology, ramification filtrations, Swan conductors, tame different, and branch-orbit weights $w_K(\pi)$.
    - `BranchPolynomial.lean`, `BranchPolyEquality.lean`, `ElladicInvariance.lean`, `MainApplicationHelpers.lean`, `MainApplication.lean` — Local constancy of $w_K(\pi)$ in families and assembly of Corollary 1.3.
    - `DDMM/` — Semistable cluster-tree models, étale/pro-étale comparison, Weil pairing, and proof of Dokchitser–Doris–Muselli–Morgan Theorem 11.3.
    - `Kisin/` — Mod-$\ell$ reduction of wild conductors, finite étale representability of $R^1 q_* (\mathbb{Z}/\ell\mathbb{Z})$, proper base change, and Kisin's $p$-adic local constancy.
  - `MainResults.lean` — Aggregates all main theorems.

## Building and Verifying

Requires Lean `v4.35.0` (managed automatically by [`elan`](https://github.com/leanprover/elan) via [`lean-toolchain`](lean-toolchain)). Dependencies (`Stacks` and `mathlib`) are pinned in [`lake-manifest.json`](lake-manifest.json).

```bash
# Download prebuilt Mathlib artifacts
lake exe cache get

# Build the SimplyBranched library and verified Solution module
lake build
```

To check that all main theorems depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake env lean --stdin <<'EOF'
import Solution
#print axioms SimplyBranchedChallenge.theorem_1_1
#print axioms SimplyBranchedChallenge.proposition_1_2
#print axioms SimplyBranchedChallenge.corollary_1_3
#print axioms SimplyBranchedChallenge.theorem_2_7
#print axioms SimplyBranchedChallenge.proposition_2_8
#print axioms SimplyBranchedChallenge.isOpen_simplyBranched
#print axioms SimplyBranchedChallenge.lemma_3_1
#print axioms SimplyBranchedChallenge.proposition_3_2
#print axioms SimplyBranchedChallenge.ddmm_theorem_11_3
#print axioms SimplyBranchedChallenge.kisin_local_constancy
EOF
```

`comparator.json` is included so `Solution.lean` can also be verified directly against `Challenge.lean` using Lean Comparator:

```bash
lake comparator
```

## License

Released under the Apache License 2.0. See [`LICENSE`](LICENSE) for details.
