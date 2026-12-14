import Ramsey544.AlonParity

open SimpleGraph
open scoped BigOperators

namespace Ramsey544

variable {K : Type*} [Field K] [CharP K 2]

def momentCurve (a : K) : K × K × K := (a, a ^ 3, a ^ 5)

def alonGenerator (tag : K → Bool) (s : K × K × K) : Prop :=
  ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ tag a = false ∧ tag b = true ∧
    s = momentCurve a + momentCurve b

private theorem triple_add_self (a : K × K × K) : a + a = 0 := by
  rcases a with ⟨x, y, z⟩
  apply Prod.ext
  · exact CharTwo.add_self_eq_zero x
  · apply Prod.ext
    · exact CharTwo.add_self_eq_zero y
    · exact CharTwo.add_self_eq_zero z

theorem alonGenerator_nonzero {tag : K → Bool} {s : K × K × K}
    (h : alonGenerator tag s) : s ≠ 0 := by
  obtain ⟨a, b, ha, hb, ht0, ht1, rfl⟩ := h
  intro eq
  have e : a + b = 0 := congrArg Prod.fst eq
  have hsame : a = b := by
    calc
      a = (a + b) + b := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = b := by rw [e, zero_add]
  rw [hsame, ht1] at ht0
  contradiction

theorem alonGenerator_no_triple {tag : K → Bool} {u v w : K × K × K}
    (hu : alonGenerator tag u) (hv : alonGenerator tag v) (hw : alonGenerator tag w) :
    u + v + w ≠ 0 := by
  obtain ⟨a, b, ha, hb, hta, htb, rfl⟩ := hu
  obtain ⟨c, d, hc, hd, htc, htd, rfl⟩ := hv
  obtain ⟨e, f, he, hf, hte, htf, rfl⟩ := hw
  intro equal
  let x : Fin 6 → K := ![a,b,c,d,e,f]
  let score (t : K) : K := if tag t then 1 else 0
  have nonzero (i : Fin 6) : x i ≠ 0 := by
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he | exact hf
  have p1 : (∑ i, x i) = 0 := by
    simpa [x, Fin.sum_univ_succ, momentCurve, add_assoc] using congrArg Prod.fst equal
  have p3 : (∑ i, x i ^ 3) = 0 := by
    simpa [x, Fin.sum_univ_succ, momentCurve, add_assoc] using congrArg (fun u => u.2.1) equal
  have p5 : (∑ i, x i ^ 5) = 0 := by
    simpa [x, Fin.sum_univ_succ, momentCurve, add_assoc] using congrArg (fun u => u.2.2) equal
  have none := six_powerSums_force_even_support (m := 6) le_rfl x nonzero p1 p3 p5
  have hsum := sum_oddSupport x score
  simp only [none, Finset.sum_empty] at hsum
  have hthree : (∑ i, score (x i)) = 1 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [x, score, hta, htb, htc, htd, hte, htf, CharTwo.add_self_eq_zero]
  exact zero_ne_one (hsum.trans hthree)

def alonGraph (tag : K → Bool) : SimpleGraph (K × K × K) where
  Adj a b := alonGenerator tag (a + b)
  symm := ⟨by
    intro x y h
    simpa only [add_comm y x] using h⟩
  loopless := ⟨fun a h => alonGenerator_nonzero h (triple_add_self a)⟩

theorem alonGraph_triangle_free (tag : K → Bool) : (alonGraph tag).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  have hz : (a+b) + (a+c) + (b+c) = 0 := by
    calc
      _ = (a + a) + (b + b) + (c + c) := by abel
      _ = _ := by simp only [triple_add_self, zero_add]
  exact alonGenerator_no_triple hab hac hbc hz

end Ramsey544
