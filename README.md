# Generic Complex CP Rank of 3-Tensors in Lean 4

## Overview & Original Problem
This repository provides a unified Lean 4 / Mathlib formalization of five foundational theorems on the **generic complex CP rank** $\operatorname{grank}(m_1, m_2, m_3)$ of 3-tensors from S. Friedland's paper *On the generic and typical ranks of 3-tensors* (arXiv:0805.3777, *Linear Algebra Appl.* 436, 2012):

1. **Above the critical range** ($m_3 > (m_1 - 1)(m_2 - 1)$): $\operatorname{grank}(m_1, m_2, m_3) = \min(m_3, m_1 m_2)$ ([Fri12, (5.1)]; [CGG02]).
2. **At the critical boundary** ($m_3 = (m_1 - 1)(m_2 - 1)$, $3 \le m_1 \le m_2$): $\operatorname{grank}(m_1, m_2, m_3) = (m_1 - 1)(m_2 - 1) + 1$ ([Fri12, Corollary 6.4(2) & (5.11)]).
3. **Even $3 \times 2p \times 2p$ format** ($p \ge 2$): $\operatorname{grank}(3, 2p, 2p) = \lceil 12p^2 / (4p + 1) \rceil = 3p$ ([Fri12, (5.3)]; [Str83]; [Lic85]).
4. **Defective odd $3 \times (2p+1) \times (2p+1)$ format** ($p \ge 1$): $\operatorname{grank}(3, 2p+1, 2p+1) = \lceil 3(2p+1)^2 / (4p + 3) \rceil + 1 = 3p + 2$ ([Fri12, (5.4)]; [Str83]).
5. **Four-slice $4 \times m \times m$ format** ($m \ge 3$): $\operatorname{grank}(4, m, m) = \lceil 4m^2 / (2m + 2) \rceil = 2m - 1$ ([Fri12, (5.7)]; [AOP09]).

## Formalized Statement(s)
All five target declarations and the shared definition `IsGenericRank` are adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b/FormalConjectures/Arxiv/0805.3777/TensorRank.lean) (commit `da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b`), with the namespace canonicalized from `Arxiv.«0805.3777»` to `Arxiv.Arxiv0805_3777` so every declaration name consists of canonical Lean identifier components accepted by `leanexport` / Palomar Comparator:
- `Arxiv.Arxiv0805_3777.isGenericRank_of_gt_critical`
- `Arxiv.Arxiv0805_3777.isGenericRank_of_eq_critical`
- `Arxiv.Arxiv0805_3777.isGenericRank_three_even`
- `Arxiv.Arxiv0805_3777.isGenericRank_three_odd`
- `Arxiv.Arxiv0805_3777.isGenericRank_four`
- Shared definition: `Arxiv.Arxiv0805_3777.IsGenericRank`

- **Scope**: Complete proofs of all five theorems (**0 `sorry` in `Solution.lean`**; `Challenge.lean` intentionally retains the `sorry` placeholders for comparator statement verification).
- **Conditionality**: Unconditional, using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Sources & Existing Formalizations
- **Primary & Reference Literature**:
  - S. Friedland, *On the generic and typical ranks of 3-tensors*, Linear Algebra and its Applications **436** (2012), 478–497, https://doi.org/10.1016/j.laa.2011.05.008 (arXiv:0805.3777).
  - M. V. Catalisano, A. V. Geramita, A. Gimigliano, *Ranks of tensors, secant varieties of Segre varieties and fat points*, Linear Algebra and its Applications **355** (2002), 263–285, https://doi.org/10.1016/S0024-3795(02)00352-X.
  - V. Strassen, *Rank and optimal computation of generic tensors*, Linear Algebra and its Applications **52–53** (1983), 645–685, https://doi.org/10.1016/0024-3795(83)80041-X.
  - T. Lickteig, *Typical tensorial rank*, Linear Algebra and its Applications **69** (1985), 95–120, https://doi.org/10.1016/0024-3795(85)90070-9.
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/Arxiv/0805.3777/TensorRank.lean` (commit `da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b`).
- **Existing Lean Formalizations**: No prior Palomar-registered or third-party Lean 4 formalizations of these four target theorems were found at commit `da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b`. This repository consolidates four individual `dumbjack` formalizations of these theorems (`tensor-rank-above-critical-lean`, `tensor-rank-critical-boundary-lean`, `tensor-rank-three-even-lean`, `tensor-rank-three-odd-lean`) onto a single shared algebraic-geometric engine for unified verification and Palomar registration.

## Proof Strategy
`Solution.lean` factors the common machinery and proves all five theorems by intersecting a dense open lower-bound set $U_1$ with a dense open upper-bound set $U_2$:

1. **Shared Algebraic-Geometric Engine**:
   - **Non-dominance lower bound**: box-degree linear dimension counting (`exists_nonzero_poly_vanishing_on_range_of_card_lt`) combined with normalized affine charts (`dense_open_cprank_gt_of_dim_lt`) for `isGenericRank_of_eq_critical` and `isGenericRank_three_even`.
   - **Dominant polynomial map upper bound**: inverse function theorem submersion (`exists_nonempty_open_subset_range_of_surjective_fderiv`) + Chevalley's constructibility theorem & Hilbert's Nullstellensatz (`exists_nonzero_poly_subset_range`) reducing upper bounds to surjective Fréchet derivatives (`dense_open_cprank_le_of_surjective_deriv`).
2. **Mode-3 Flattening Lower Bound (`Mode3Lower`)**: proves $\operatorname{cprank}(T) \ge \min(m_3, m_1 m_2)$ on the dense open nonvanishing locus of a principal minor of the mode-3 unfolding.
3. **Vandermonde / Bivariate Vanishing Upper Bound (`CriticalUpper`)**: proves Jacobian surjectivity at an explicit Vandermonde base point for all $r \ge m_3$ with $r > (m_1 - 1)(m_2 - 1)$, covering both `isGenericRank_of_gt_critical` ($r = m_3$) and `isGenericRank_of_eq_critical` ($r = m_3 + 1$).
4. **Strassen Commutator Lower Bound (`StrassenLower`)**: proves $\operatorname{rank}(A_1 A_0^{-1} A_2 - A_2 A_0^{-1} A_1) + 2n \le 2r$ via idempotent splitting and verifies nonvanishing of the Strassen commutator polynomial at $(I_n, \operatorname{diag}(0, \dots, n-1), C)$, giving $\operatorname{cprank}(T) \ge 3p + 2$ on a dense open set for $3 \times (2p+1) \times (2p+1)$.
5. **Block-Decomposed Terracini Base Points**: explicit $2 \times 2$ block decompositions (`threeEvenBase` at rank $3p$, and shifted $2 \times 2$ blocks plus two corner rank-1 terms `threeOddBase` at rank $3p + 2$) with blockwise vanishing of orthogonal tensors (`diag_block_zero`, `offdiag_block_zero`).

## Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## Attribution & AI Disclosure
Hong Haomiao (@dumbjack) directed the project, established the research selection criteria and maintains the repository. Gemini Neon generated and refined the Lean formalization. The proof was mechanically checked using Lean 4 and Mathlib. No independent human review of the mathematical proof is claimed.

## License
Apache-2.0 (see `LICENSE`).
