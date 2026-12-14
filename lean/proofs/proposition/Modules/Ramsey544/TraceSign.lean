import Ramsey544.QuadraticCharacterBound

open scoped BigOperators

namespace Ramsey544

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [Algebra (ZMod 2) K]

def zmodSign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

theorem zmodSign_add (a b : ZMod 2) :
    zmodSign (a+b) = zmodSign a * zmodSign b := by
  fin_cases a <;> fin_cases b
  · change zmodSign ((0 : ZMod 2) + 0) = zmodSign 0 * zmodSign 0
    simp [zmodSign]
  · change zmodSign ((0 : ZMod 2) + 1) = zmodSign 0 * zmodSign 1
    simp [zmodSign]
  · change zmodSign ((1 : ZMod 2) + 0) = zmodSign 1 * zmodSign 0
    simp [zmodSign]
  · change zmodSign ((1 : ZMod 2) + 1) = zmodSign 1 * zmodSign 1
    simp [zmodSign, CharTwo.add_self_eq_zero]

noncomputable def traceSign (x : K) : ℝ := zmodSign (Algebra.trace (ZMod 2) K x)

omit [CharP K 2] [Fintype K] in
theorem traceSign_zero : traceSign (0 : K) = 1 := by simp [traceSign, zmodSign]

omit [CharP K 2] [Fintype K] in
theorem traceSign_add (a b : K) : traceSign (a+b) = traceSign a * traceSign b := by
  simp only [traceSign, map_add, zmodSign_add]

theorem traceSign_sq (x : K) : traceSign (x^2) = traceSign x := by
  apply congrArg zmodSign
  apply (algebraMap (ZMod 2) K).injective
  let t := ∑ i ∈ Finset.range (Module.finrank (ZMod 2) K), x ^ (Nat.card (ZMod 2) ^ i)
  have hSumSq : algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K (x^2)) = t^2 := by
    rw [FiniteField.algebraMap_trace_eq_sum_pow]
    change _ = (frobenius K 2) t
    rw [show t = ∑ i ∈ Finset.range (Module.finrank (ZMod 2) K),
      x ^ (Nat.card (ZMod 2) ^ i) from rfl, map_sum]
    simp only [frobenius_def, ← pow_mul, mul_comm]
  have htrace : algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K x) = t :=
    FiniteField.algebraMap_trace_eq_sum_pow _ _ _
  rw [hSumSq, ← htrace, ← map_pow]
  congr 1
  generalize Algebra.trace (ZMod 2) K x = b
  fin_cases b
  · change (0 : ZMod 2)^2 = 0
    simp
  · change (1 : ZMod 2)^2 = 1
    simp

omit [CharP K 2] in theorem traceSign_one_of_odd (h : Odd (Module.finrank (ZMod 2) K)) :
    traceSign (1 : K) = -1 := by
  have hd : (↑(Module.finrank (ZMod 2) K) : ZMod 2) = 1 := by
    obtain ⟨j,hj⟩ := h
    rw [hj]
    simp [Nat.cast_add, Nat.cast_mul, CharTwo.two_eq_zero]
  have tone : (Algebra.trace (ZMod 2) K) 1 = (Module.finrank (ZMod 2) K : ZMod 2) := by
    apply (algebraMap (ZMod 2) K).injective
    simp [FiniteField.algebraMap_trace_eq_sum_pow]
  simp [traceSign, zmodSign, tone, hd]

end Ramsey544
