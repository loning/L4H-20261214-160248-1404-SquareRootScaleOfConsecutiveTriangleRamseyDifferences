import Ramsey544.TraceLabels

open scoped BigOperators

namespace Ramsey544

abbrev Triple (K : Type*) := K × K × K

def tripleDot {K : Type*} [Field K] (a b : Triple K) : K :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [Algebra (ZMod 2) K]

noncomputable def traceCharacter (a x : Triple K) : ℝ :=
  traceSign (tripleDot a x)

omit [CharP K 2] [Fintype K] in
theorem traceCharacter_comm (a b : Triple K) : traceCharacter a b = traceCharacter b a := by
  unfold traceCharacter
  congr 1
  unfold tripleDot
  ring

omit [CharP K 2] [Fintype K] in
theorem traceCharacter_zero (a : Triple K) : traceCharacter a 0 = 1 := by
  simp [traceCharacter, tripleDot, traceSign_zero]

omit [CharP K 2] [Fintype K] in
theorem traceCharacter_add (a x y : Triple K) :
    traceCharacter a (x+y) = traceCharacter a x * traceCharacter a y := by
  unfold traceCharacter
  rw [← traceSign_add]
  congr 1
  simp only [tripleDot, Prod.fst_add, Prod.snd_add]
  ring

omit [CharP K 2] [Fintype K] in
theorem traceCharacter_curve (a : Triple K) (x : K) :
    traceCharacter a (momentCurve x) = traceSign (cubicBinaryEval a.1 a.2.1 a.2.2 0 x) := by
  simp [traceCharacter, tripleDot, momentCurve, cubicBinaryEval]

theorem traceLabels_character_bound (hodd : Odd (Module.finrank (ZMod 2) K))
    (a : Triple K) (hnz : a ≠ 0) (side : Bool) :
    |∑ x ∈ labelFinset side, traceCharacter a (momentCurve x)| ≤
      9 * Real.sqrt (Fintype.card K) := by
  let f (x : K) := traceCharacter a (momentCurve x)
  let A : ℝ := ∑ x ∈ labelFinset (K := K) false, f x
  let B : ℝ := ∑ x ∈ labelFinset (K := K) true, f x
  let q : ℝ := Fintype.card K
  let s := 8 * Real.sqrt q + 1
  have f0 : f 0 = 1 := by
    have h0 : momentCurve (0 : K) = 0 := by simp [momentCurve]
    rw [show f 0 = traceCharacter a (momentCurve 0) from rfl, h0, traceCharacter_zero]
  have h := sum_traceLabels (f := f)
  have hz : a.1 ≠ 0 ∨ a.2.1 ≠ 0 ∨ a.2.2 ≠ 0 ∨ (0 : K) ≠ 0 := by
    by_contra! he
    exact hnz (Prod.ext he.1 (Prod.ext he.2.1 he.2.2.1))
  have hW₀ : |∑ x : K, f x| ≤ 8 * Real.sqrt q := by
    simpa only [f, traceCharacter_curve] using quadratic_character_bound
      traceSign traceSign_zero (traceSign_one_of_odd hodd) traceSign_add traceSign_sq _ _ _ 0 hz
  have hW₁ : |∑ x : K, f x * traceSign (x^9)| ≤ 8 * Real.sqrt q := by
    simp_rw [f, traceCharacter_curve, ← traceSign_add]
    simp only [cubicBinaryEval, zero_mul, add_zero]
    have htemp := quadratic_character_bound traceSign traceSign_zero
      (traceSign_one_of_odd hodd) traceSign_add traceSign_sq a.1 a.2.1 a.2.2 1
      (Or.inr (Or.inr (Or.inr one_ne_zero)))
    simpa only [cubicBinaryEval, one_mul] using htemp
  have hp : |A+B| ≤ s := by
    change |(∑ x ∈ labelFinset false, f x) + (∑ x ∈ labelFinset true, f x)| ≤ _
    rw [h.1, f0]
    exact (abs_sub _ _).trans (by simpa only [abs_one, s] using add_le_add_left hW₀ 1)
  have hm : |A-B| ≤ s := by
    change |(∑ x ∈ labelFinset false, f x) - (∑ x ∈ labelFinset true, f x)| ≤ _
    rw [h.2, f0]
    exact (abs_sub _ _).trans (by simpa only [abs_one, s] using add_le_add_left hW₁ 1)
  have q1 : 1 ≤ q := by
    dsimp only [q]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have sq1 : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt q1
  have hs : s ≤ 9 * Real.sqrt q := by dsimp only [s]; linarith
  cases side
  · change |A| ≤ _
    apply (le_trans _ hs)
    apply abs_le.mpr
    have hp' := abs_le.mp hp
    have hm' := abs_le.mp hm
    constructor <;> linarith
  · change |B| ≤ _
    apply (le_trans _ hs)
    apply abs_le.mpr
    have hp' := abs_le.mp hp
    have hm' := abs_le.mp hm
    constructor <;> linarith

end Ramsey544
