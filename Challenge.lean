/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic

/-!
# The Eastin–Knill theorem

B. Eastin and E. Knill, "Restrictions on Transversal Encoded Quantum Gate Sets",
*Phys. Rev. Lett.* 102, 110502 (2009), arXiv:0811.4262.

The system has sites `i : ι`, site `i` with the finite basis `X i`, so its basis states are the
functions `x : (i : ι) → X i`. A **code** is an orthogonal projector `P` on the whole system. It
**detects every error on a single site** when `P E P` is a multiple of `P` for every operator `E`
acting on one site alone. A **transversal** gate is a tensor product `U₁ ⊗ ⋯ ⊗ Uₙ` of one unitary
per site; it is **logical** when it preserves the code, `U P = P U` (equivalently `P U P = U P`,
`isLogical_iff`).

* `finitely_many_logical_gates`: up to a scalar on the code, there are only finitely many logical
  transversal gates.
* `eastin_knill`: if the code has dimension at least two, the logical transversal gates are not
  universal: some logical unitary stays a fixed distance away from all of them, times any scalar.
* `eastin_knill_transversal`: the same for transversal gates across several code blocks, each
  detecting single-site errors (Eastin and Knill's Corollary 1).

The finiteness holds only up to a scalar: multiplying every site by the same phase is
transversal and acts on the code as a phase, a continuous family.
-/

@[expose] public section

open Matrix

namespace EastinKnill

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- The tensor product `A₁ ⊗ ⋯ ⊗ Aₙ` of one operator `A i` on each site `i`, as a matrix on the
whole system, whose basis states are the functions `x` assigning to each site `i` a basis state
`x i` of that site. -/
def piKron (A : (i : ι) → Matrix (X i) (X i) ℂ) : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

/-- The operator `E` acting on site `i` alone: `E` on site `i` and the identity elsewhere. -/
def onSite (i : ι) (E : Matrix (X i) (X i) ℂ) : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ :=
  piKron (Function.update (fun j => (1 : Matrix (X j) (X j) ℂ)) i E)

/-- The **transversal** unitary `U₁ ⊗ ⋯ ⊗ Uₙ` given by one unitary `g i` on each site. -/
def transversal (g : (i : ι) → Matrix.unitaryGroup (X i) ℂ) :
    Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ :=
  piKron fun i => (g i : Matrix (X i) (X i) ℂ)

/-- A **code**: an orthogonal projector `P` (Hermitian and idempotent) onto the code space. -/
structure IsCodeProjector {n : Type*} [Fintype n] (P : Matrix n n ℂ) : Prop where
  conjTranspose_eq : Pᴴ = P
  mul_self : P * P = P

/-- The code **detects every error on a single site**: for each site `i` and every operator `E`
on that site, `P E P` is a multiple of `P`. -/
def DetectsSingleSiteErrors (P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ) : Prop :=
  ∀ (i : ι) (E : Matrix (X i) (X i) ℂ), ∃ c : ℂ, P * onSite i E * P = c • P

/-- The transversal unitary given by `g` is a **logical** gate: it preserves the code space,
`U P = P U`. -/
def IsLogical (P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ)
    (g : (i : ι) → Matrix.unitaryGroup (X i) ℂ) : Prop :=
  transversal g * P = P * transversal g

section Blocks

variable {β : Type*} [Fintype β] {Y : β → ι → Type*} [∀ b i, Fintype (Y b i)]

/-- Several code blocks `b`, each with its own code `P b` on the sites `i` of block `b`, seen
together on the system grouped into **parts**: part `i` holds site `i` of every block, and a basis
state `x` of the whole system has coordinate `x i b` for site `i` of block `b`. The code of the
whole system is the tensor product of the block codes. -/
def blockCode (P : (b : β) → Matrix ((i : ι) → Y b i) ((i : ι) → Y b i) ℂ) :
    Matrix ((i : ι) → (b : β) → Y b i) ((i : ι) → (b : β) → Y b i) ℂ :=
  Matrix.of fun x y => ∏ b, P b (fun i => x i b) (fun i => y i b)

end Blocks

end EastinKnill

namespace EastinKnill

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- A transversal gate commutes with the code projector exactly when it maps the code into
itself, `P U P = U P`, which is Eastin and Knill's definition of a logical gate. -/
theorem isLogical_iff {P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ} (hP : IsCodeProjector P)
    (g : (i : ι) → Matrix.unitaryGroup (X i) ℂ) :
    IsLogical P g ↔ P * transversal g * P = transversal g * P := by
  sorry

/-- **Finitely many logical transversal gates, up to phase.** For a code that detects every
error on a single site, there is a finite set `S` of logical transversal gates such that every
logical transversal gate acts on the code as some gate of `S` times a scalar. -/
theorem finitely_many_logical_gates (P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ)
    (hP : IsCodeProjector P) (hdet : DetectsSingleSiteErrors P) :
    ∃ S : Set ((i : ι) → Matrix.unitaryGroup (X i) ℂ), S.Finite ∧ (∀ g ∈ S, IsLogical P g) ∧
      ∀ g, IsLogical P g → ∃ g' ∈ S, ∃ z : ℂ, transversal g * P = z • (transversal g' * P) := by
  sorry

/-- **The Eastin–Knill theorem.** For a code of dimension at least two that detects every error
on a single site, the logical transversal gates are not universal: some logical unitary `V`
stays a positive distance `ε`, in some matrix entry, from every logical transversal gate times
every scalar, on the code. -/
theorem eastin_knill (P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ) (hP : IsCodeProjector P)
    (hdet : DetectsSingleSiteErrors P) (hdim : 2 ≤ P.rank) :
    ∃ V ∈ Matrix.unitaryGroup ((i : ι) → X i) ℂ, V * P = P * V ∧
      ∃ ε > 0, ∀ g, IsLogical P g → ∀ z : ℂ, ∃ x y,
        ε ≤ ‖(z • (transversal g * P) - V * P) x y‖ := by
  sorry

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [Fintype β] [DecidableEq β]
  {Y : β → ι → Type*} [∀ b i, Fintype (Y b i)] [∀ b i, DecidableEq (Y b i)]

/-- **Several code blocks (Eastin and Knill's Corollary 1).** Code block `b` has the code `P b`
on its sites; part `i` holds site `i` of every block, and a transversal gate is one unitary per
part. If every block code detects every error on a single site then, for the whole code
`blockCode P`:
* up to a scalar on the code, there are finitely many logical transversal gates;
* if the whole code has dimension at least two, they are not universal. -/
theorem eastin_knill_transversal (P : (b : β) → Matrix ((i : ι) → Y b i) ((i : ι) → Y b i) ℂ)
    (hP : ∀ b, IsCodeProjector (P b)) (hdet : ∀ b, DetectsSingleSiteErrors (P b)) :
    (∃ S : Set ((i : ι) → Matrix.unitaryGroup ((b : β) → Y b i) ℂ), S.Finite ∧
        (∀ g ∈ S, IsLogical (blockCode P) g) ∧
        ∀ g, IsLogical (blockCode P) g →
          ∃ g' ∈ S, ∃ z : ℂ, transversal g * blockCode P = z • (transversal g' * blockCode P)) ∧
      (2 ≤ (blockCode P).rank →
        ∃ V ∈ Matrix.unitaryGroup ((i : ι) → (b : β) → Y b i) ℂ,
          V * blockCode P = blockCode P * V ∧
            ∃ ε > 0, ∀ g, IsLogical (blockCode P) g → ∀ z : ℂ, ∃ x y,
              ε ≤ ‖(z • (transversal g * blockCode P) - V * blockCode P) x y‖) := by
  sorry

end

end EastinKnill
