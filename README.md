# The Eastin–Knill theorem, in Lean

**Theorem** (B. Eastin and E. Knill, "Restrictions on Transversal Encoded Quantum Gate Sets", *Phys. Rev. Lett.* 102 (2009) 110502, arXiv:0811.4262). A quantum code of dimension at least two that can detect an arbitrary error on any single subsystem has no universal set of transversal logical gates.

In fault-tolerant quantum computing, transversal gates act on each physical subsystem separately, so a fault on one subsystem stays there and the code can still catch it. The theorem says those safe gates can never be enough on their own; some gate must always be done another way, which is why schemes such as magic-state distillation exist.

This repository proves it in Lean 4 with Mathlib, for codes on finitely many sites of any finite dimensions.

## The statements

The system has sites `i : ι`, site `i` with a finite basis `X i`, so its basis states are the functions `x : (i : ι) → X i`. A **code** is an orthogonal projector `P`. It **detects every error on a single site** when `P E P` is a multiple of `P` for every operator `E` acting on one site alone. A **transversal** gate is a tensor product `U₁ ⊗ ⋯ ⊗ Uₙ` of one unitary per site (`transversal g`), and it is **logical** when it commutes with `P`.

```lean
theorem EastinKnill.finitely_many_logical_gates (P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ)
    (hP : IsCodeProjector P) (hdet : DetectsSingleSiteErrors P) :
    ∃ S : Set ((i : ι) → Matrix.unitaryGroup (X i) ℂ), S.Finite ∧ (∀ g ∈ S, IsLogical P g) ∧
      ∀ g, IsLogical P g → ∃ g' ∈ S, ∃ z : ℂ, transversal g * P = z • (transversal g' * P)

theorem EastinKnill.eastin_knill (P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ)
    (hP : IsCodeProjector P) (hdet : DetectsSingleSiteErrors P) (hdim : 2 ≤ P.rank) :
    ∃ V ∈ Matrix.unitaryGroup ((i : ι) → X i) ℂ, V * P = P * V ∧
      ∃ ε > 0, ∀ g, IsLogical P g → ∀ z : ℂ, ∃ x y,
        ε ≤ ‖(z • (transversal g * P) - V * P) x y‖
```

- `finitely_many_logical_gates`: up to a scalar on the code, there are only finitely many logical transversal gates.
- `eastin_knill` (the paper's Theorem 1): if the code has dimension at least two, the logical transversal gates are not universal. Some logical unitary `V` differs on the code, in some matrix entry, by at least `ε` from every logical transversal gate times every scalar. Logical transversal gates are closed under products, so circuits built from them are covered too.
- `eastin_knill_transversal` (the paper's Corollary 1): the same for transversal gates across several code blocks, each block code detecting single-site errors. Part `i` holds site `i` of every block, and a transversal gate is one unitary per part.
- `isLogical_iff`: for a transversal gate, commuting with `P` is the same as Eastin and Knill's definition of a logical gate, `P U P = U P`.

**Up to a scalar.** Eastin and Knill say the identity component of the logical group acts on the code with constant exactly one. That isn't quite right: the same phase `e^{it}` on every site is transversal and acts on the code as the phase `e^{iNt}`, where `N` is the number of sites: a continuous family. So the finiteness holds up to a scalar, and that is how it is stated here. The conclusion, non-universality, is unaffected.

## The proof

1. **Near the identity, a logical transversal gate acts on the code as a scalar** (`EastinKnill/NearIdentity.lean`). A unitary `U` with `‖U - 1‖ < 2` is `exp(iH)` for the selfadjoint `H = argSelfAdjoint U` (Mathlib's logarithm through the continuous functional calculus). For a transversal gate near the identity, the single-site `Hᵢ` commute, so the gate is `exp(i Σ Hᵢ)` with `‖Σ Hᵢ‖ < π`, and `Σ Hᵢ` is then a continuous function of the gate. So it commutes with `P` when the gate does. Error detection makes `P Hᵢ P` a multiple of `P`, so `Σ Hᵢ` acts on the code as a scalar `c`, and the gate as `e^{ic}`. This is Eastin and Knill's error-detection step.
2. **Finitely many, by compactness** (`EastinKnill/Topology.lean`, `EastinKnill/Finite.lean`). The logical transversal gates form a closed, hence compact, subgroup `G` of `Π i, U(Xᵢ)`. Those acting on the code as a scalar form a subgroup `N`, which contains a neighbourhood of the identity by step 1, so it is open. An open subgroup of a compact group has finite index (`Subgroup.quotient_finite_of_isOpen`). Coset representatives give the finite set. Eastin and Knill use Cartan's closed-subgroup theorem and the components of a compact Lie group here; this route needs neither.
3. **Not universal** (`EastinKnill/NotUniversal.lean`). A code of dimension at least two has orthogonal code vectors `a` and `w`. The rotations `1 + (t - 1)|a⟩⟨a|/⟨a|a⟩`, for `t` a root of unity, are logical unitaries, and no two of them act on the code as multiples of each other. Only finitely many lines `{z • T P}` are available, so some rotation lies on none of them, at a positive distance from each.
4. **Several blocks** (`EastinKnill/Blocks.lean`). An operator on a part is a sum of products of single-site operators, one per block. Each product is sandwiched by the block codes separately, so the whole code detects errors on each part.

## Checks

- `audit/Axioms.lean` uses `#guard_msgs` to require that the four theorems and the error-detection step use only `propext`, `Classical.choice` and `Quot.sound`.
- `audit/Control.lean` constructs the three-qutrit code spanned by the lines `|c_a⟩ = Σ_j |j, j + a, j + 2a⟩`. It proves that the code detects every error on a single qutrit (`⟨c_a| E |c_b⟩ = δ_ab tr E`) and has dimension at least two, then applies `eastin_knill` to it. So the hypotheses can be met and the theorem isn't vacuous. A canary at the end confirms that the axiom audit catches `sorry`.
- CI rebuilds the library and `Solution` with warnings as errors, runs both audits, and runs `lake comparator`.
- `scripts/verify-comparator.sh` runs `lake comparator` in CI, sandboxed on Linux. It checks `Challenge.lean` against the proof and replays the proof through Lean's kernel, nanoda and con-ron. I have run it locally on Windows, unsandboxed (`--inadvisably-no-sandbox`, with full paths to the nanoda and con-ron binaries in a copy of `comparator.json`), on 25 November 2026: it ended "Your solution is okay!", with con-ron (51,382 declarations), nanoda and Lean's kernel all accepting the proof. An unsandboxed run is not the trusted check; the sandboxed Linux run in CI is.

## Related work

- **An earlier Lean proof.** [xh-xihe/sslp-classification](https://github.com/xh-xihe/sslp-classification/blob/6b5249a620b8cb451e4fec4a675be72182356e3d/MainTheory/EastinKnill.lean) proves the theorem as `MainTheory.EastinKnill.eastin_knill` (file first committed 6 September 2026, Lean 4.27.0), inside a project on transversal diagonal gates. A code there is an isometric encoding `V` of dimension at least two, on sites of any finite dimensions, that detects every operator on one site; the conclusion is that the transversal logical gates are not dense, up to phase, in the logical unitary group. Its route is different: every transversal logical gate has a power, of uniformly bounded order, that acts on the code as a scalar (each site is diagonalised and embedded into qubits, where a finite-lift theorem applies), so up to phase there are finitely many. I learned of it from a review after this proof was written; this repository is independent of it and takes nothing from it (it states no licence). What this repository adds: Corollary 1 for several code blocks; non-universality as an explicit distance on the code, up to every scalar; the equivalence `isLogical_iff` with the paper's definition of a logical gate; the correction to the paper's phase constant; a route through compactness instead of finite order; and a Comparator challenge.
- Partial formalizations, none stating the theorem:
  - [paulklemstine/Lean](https://github.com/paulklemstine/Lean/blob/59eaf267ab7a3ffeecb27916f59965b6d8c8182e/Catalog/Computation/EastinKnillLie.lean) proves the infinitesimal step in abstract form: if `A P = P A P` and `P A P = c P`, then `exp(tA) P = e^{tc} P`. It has no tensor-product structure, no finiteness and no non-universality. Here the corresponding fact, that `Σ Hᵢ` commutes with `P`, is derived from the gate being logical rather than assumed.
  - [tomdif/unifiedtheory](https://github.com/tomdif/unifiedtheory/blob/532e9c28ca9b1e8d29ed82bc5b6c0918778bf3a4/UnifiedTheory/LayerC/EastinKnill.lean) is headed with the theorem's name but proves that a finite set of 2x2 matrices misses some phase gate; finiteness of the transversal group appears only as an unproved `Prop`.
  - Files that compute small facts named after the theorem: [FawadHa1der/theorem-atlas](https://github.com/FawadHa1der/theorem-atlas/blob/28bb3f0955086675388e57bc3209f3f7f6eeff4d/CommonGround/Verification/TheoremAtlasQuantumStabilizerLaflammeFiveQubitSingletonNoCloningAndMacWilliamsBridge.lean) (bit-level checks on the Steane, [[4,2,2]] and [[5,1,3]] codes), [dbccpage/19L57G1](https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/p209b_clifford_symplectic/lean/CliffordSymplectic.lean) (a six-element matrix group over F₂) and [ceccec/millennium-solutions](https://github.com/ceccec/millennium-solutions/blob/b4524b9c794f6775b636d66efb1d6b2c12459cb4/src/iso/iec-4879-quantum/quantum_textbooks.lean) (the group generated by H and S has 24 elements up to phase).
  - [ShivaneDadi05/CMPSC_292C_Final](https://github.com/ShivaneDadi05/CMPSC_292C_Final), a course project from November 2026, mentions the theorem in its README. Its only Lean file proves facts about Pauli matrices.
- Eastin and Knill extended earlier results for stabilizer codes: B. Zeng, A. Cross and I. L. Chuang (qubits, *IEEE Trans. Inf. Theory* 57 (2011) 6272-6284, arXiv:0706.1382) and X. Chen, H. Chung, A. W. Cross, B. Zeng and I. L. Chuang (qudits, *Phys. Rev. A* 78 (2008) 012353, arXiv:0801.2360).
- My own [knill-laflamme-lean](https://github.com/zblore/knill-laflamme-lean) proves the Knill–Laflamme theorem. The detection hypothesis here is that every operator on one site compresses to a scalar on the code, `P E P = c P` (equivalently, the code corrects the erasure of any one known site); it is stated directly, and nothing is shared.
- Searches, 25 November 2026: GitHub code search for `eastin_knill`, `EastinKnill`, `eastinKnill`, `Eastin-Knill` and `Eastin Knill`; a web search for Lean, Coq and Isabelle formalizations; Mathlib, Physlib, QICLean, Lean-QIT, Formal Conjectures, OpenAI's math repository and the Palomar registry. That isn't proof that nothing else exists.

## Files

- `Challenge.lean` states the four theorems, ending in `sorry`. It imports only Mathlib.
- `EastinKnill/Defs.lean`: the definitions (`piKron`, `onSite`, `transversal`, `IsCodeProjector`, `DetectsSingleSiteErrors`, `IsLogical`, `blockCode`), as in `Challenge.lean`.
- `EastinKnill/PiKron.lean`: tensor products of site operators.
- `EastinKnill/NearIdentity.lean`, `Topology.lean`, `Finite.lean`, `NotUniversal.lean`, `Blocks.lean`, `Logical.lean`: the proof.
- `EastinKnill/Main.lean`: the four theorems as stated in `Challenge.lean`; `Solution.lean` re-exports them.

## Building

Lean `v4.35.0-rc3` and Mathlib `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`.

```
lake exe cache get
lake build
lake env lean audit/Axioms.lean
lake env lean audit/Control.lean
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

## How it was made

I drafted the Lean with Claude Code.

## Licence

Apache 2.0.
