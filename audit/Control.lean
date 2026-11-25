/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import EastinKnill

/-!
# Controls

* **The hypotheses can be met by a code of dimension at least two**, so `eastin_knill` is not
  vacuous. The three-qutrit code spanned by the "lines" `|c_a⟩ = Σ_j |j, j + a, j + 2a⟩`
  (`a ∈ ℤ/3`) detects every error on a single qutrit: two points of the lines that agree on two
  coordinates are equal, so `⟨c_a| E |c_b⟩ = δ_ab tr E` for `E` on one qutrit. It has dimension
  three (only `2 ≤ P.rank` is proved, which is all the theorem needs), and
  `qutrit_code_not_universal` applies `eastin_knill` to it.
* The controls are named theorems whose axioms are checked with `#guard_msgs`.
* The axiom audit would catch a `sorry`: the canary comes last.
-/

@[expose] public section

open Matrix EastinKnill

namespace EastinKnill.Control

/-- Point `j` of line `a`: `(j, j + a, j + 2a)`. -/
def pt (a j : Fin 3) : Fin 3 → Fin 3 := ![j, j + a, j + a + a]

/-- Two points of the lines that agree off one coordinate are the same point of the same line. -/
theorem pt_agree : ∀ i a b j k : Fin 3,
    (∀ l ∈ ({i}ᶜ : Finset (Fin 3)), pt a j l = pt b k l) ↔ (a = b ∧ j = k) := by
  decide

theorem pt_coord_injective : ∀ a i j k : Fin 3, pt a j i = pt a k i → j = k := by
  decide

/-- The code vector `|c_a⟩`: the indicator of line `a`. -/
noncomputable def c (a : Fin 3) : (Fin 3 → Fin 3) → ℂ :=
  fun x => ∑ j, if pt a j = x then 1 else 0

lemma star_c (a : Fin 3) : star (c a) = c a := by
  funext x
  simp [c]

lemma sum_c_mul (a : Fin 3) (f : (Fin 3 → Fin 3) → ℂ) : ∑ x, c a x * f x = ∑ j, f (pt a j) := by
  simp only [c, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

lemma c_dotProduct (a b : Fin 3) (M : Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) ℂ) :
    (c a ᵥ* M) ⬝ᵥ c b = ∑ j, ∑ k, M (pt a j) (pt b k) := by
  simp only [dotProduct, vecMul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_c_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_comm (M (pt a j) _) (c b _)]
  exact sum_c_mul b _

theorem pt_eq_iff : ∀ a b j k : Fin 3, pt a j = pt b k ↔ (a = b ∧ j = k) := by
  decide

lemma c_pt (a b j : Fin 3) : c a (pt b j) = if a = b then 1 else 0 := by
  simp only [c, pt_eq_iff]
  by_cases h : a = b
  · subst h
    simp
  · simp [h]

lemma dotProduct_c (a b : Fin 3) : c b ⬝ᵥ c a = if a = b then 3 else 0 := by
  rw [dotProduct, sum_c_mul]
  simp only [c_pt]
  by_cases h : a = b
  · subst h
    simp
  · simp [h]

/-- The code projector `P = (1/3) Σ_a |c_a⟩⟨c_a|`. -/
noncomputable def P : Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) ℂ :=
  (1 / 3 : ℂ) • ∑ a, vecMulVec (c a) (c a)

lemma sandwich (M : Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) ℂ) :
    (∑ a, vecMulVec (c a) (c a)) * M * (∑ b, vecMulVec (c b) (c b)) =
      ∑ a, ∑ b, ((c a ᵥ* M) ⬝ᵥ c b) • vecMulVec (c a) (c b) := by
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul]

lemma onSite_entry_sum (i : Fin 3) (E : Matrix (Fin 3) (Fin 3) ℂ) (a b : Fin 3) :
    ∑ j, ∑ k, onSite (X := fun _ : Fin 3 => Fin 3) i E (pt a j) (pt b k) =
      if a = b then E.trace else 0 := by
  simp only [onSite_apply, one_apply, Finset.prod_boole, pt_agree i a b]
  by_cases hab : a = b
  · subst hab
    simp only [true_and, ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ]
    have hbij : Function.Bijective fun j => pt a j i :=
      Finite.injective_iff_bijective.mp fun j k h => pt_coord_injective a i j k h
    exact Fintype.sum_bijective _ hbij _ _ fun _ => rfl
  · simp [hab]

/-- The qutrit code sandwiches an operator on one qutrit to a multiple of itself. -/
theorem P_sandwich (i : Fin 3) (E : Matrix (Fin 3) (Fin 3) ℂ) :
    P * onSite (X := fun _ : Fin 3 => Fin 3) i E * P = (E.trace / 3) • P := by
  have h : P * onSite (X := fun _ : Fin 3 => Fin 3) i E * P = ((1 / 3) * (1 / 3) : ℂ) •
      ((∑ a, vecMulVec (c a) (c a)) * onSite i E * ∑ b, vecMulVec (c b) (c b)) := by
    simp only [P, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [h, sandwich]
  simp_rw [c_dotProduct, onSite_entry_sum, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [← Finset.smul_sum, P, smul_smul, smul_smul]
  congr 1
  ring

theorem P_detects : DetectsSingleSiteErrors (X := fun _ : Fin 3 => Fin 3) P :=
  fun i E => ⟨E.trace / 3, P_sandwich i E⟩

theorem P_isCodeProjector : IsCodeProjector P where
  conjTranspose_eq := by
    simp only [P, conjTranspose_smul, conjTranspose_sum, conjTranspose_vecMulVec, star_c]
    norm_num
  mul_self := by
    have := P_sandwich 0 1
    rwa [onSite_one, mul_one, trace_one, Fintype.card_fin, Nat.cast_ofNat,
      div_self (by norm_num : (3 : ℂ) ≠ 0), one_smul] at this

lemma P_mulVec_c (a : Fin 3) : P *ᵥ c a = c a := by
  simp only [P, smul_mulVec, sum_mulVec, vecMulVec_mulVec, dotProduct_c, op_smul_eq_smul,
    ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul]
  norm_num

/-- The qutrit code has dimension at least two. (It is three, but only this is proved.) -/
theorem P_rank : 2 ≤ P.rank := by
  have hli : LinearIndependent ℂ ![c 0, c 1] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    have h0 := congrFun hst (pt 0 0)
    have h1 := congrFun hst (pt 1 0)
    simp [c_pt] at h0 h1
    exact ⟨h0, h1⟩
  have hspan : Submodule.span ℂ (Set.range ![c 0, c 1]) ≤ LinearMap.range P.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨![c 0, c 1] k, by fin_cases k <;> simp [P_mulVec_c]⟩
  have := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli, Fintype.card_fin] at this
  exact this

/-- `eastin_knill` applies to the qutrit code: its hypotheses can be met. -/
theorem qutrit_code_not_universal :
    ∃ V ∈ Matrix.unitaryGroup (Fin 3 → Fin 3) ℂ, V * P = P * V ∧
      ∃ ε > 0, ∀ g, IsLogical (X := fun _ : Fin 3 => Fin 3) P g → ∀ z : ℂ, ∃ x y,
        ε ≤ ‖(z • (transversal g * P) - V * P) x y‖ :=
  eastin_knill P P_isCodeProjector P_detects P_rank

end EastinKnill.Control

/-! ### No control rests on `sorry` -/

/--
info: 'EastinKnill.Control.P_detects' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EastinKnill.Control.P_detects

/--
info: 'EastinKnill.Control.P_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EastinKnill.Control.P_rank

/--
info: 'EastinKnill.Control.qutrit_code_not_universal' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EastinKnill.Control.qutrit_code_not_universal

/-! ### The canary, last -/

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem canary : False := sorry

/-- info: 'canary' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms canary
