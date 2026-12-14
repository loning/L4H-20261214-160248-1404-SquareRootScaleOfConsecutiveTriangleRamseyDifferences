import Ramsey544.AlonTriangleFree

open SimpleGraph

namespace Ramsey544

variable {K : Type*} [Field K] [CharP K 2]

private theorem cube_two (a b : K) :
    a ^ 3 + b ^ 3 = (a+b)^3 + a*b*(a+b) := by
  linear_combination -(a ^ 2 * b + a * b ^ 2) * (CharTwo.add_self_eq_zero (1 : K)) * 2

theorem alon_pair_unique (tag : K → Bool) {a b c d : K}
    (hta : tag a = false) (htb : tag b = true)
    (_htc : tag c = false) (htd : tag d = true)
    (eq : momentCurve a + momentCurve b = momentCurve c + momentCurve d) :
    a = c ∧ b = d := by
  have hs : a + b = c + d := congrArg Prod.fst eq
  have hc : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 := congrArg (fun u => u.2.1) eq
  have hab : a + b ≠ 0 := by
    intro h
    have eqab : a = b := by
      calc
        a = (a+b)+b := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = b := by rw [h, zero_add]
    rw [eqab, htb] at hta
    contradiction
  rw [cube_two, cube_two, ← hs] at hc
  have hp : a * b = c * d := mul_right_cancel₀ hab (add_left_cancel hc)
  have hz : (a-c)*(a-d) = 0 := by
    linear_combination a * hs - hp
  have hac : a = c := by
    rcases mul_eq_zero.mp hz with h | h
    · exact sub_eq_zero.mp h
    · rw [sub_eq_zero.mp h, htd] at hta
      contradiction
  exact ⟨hac, add_left_cancel (hac ▸ hs)⟩

def alonLabels (tag : K → Bool) (side : Bool) :=
  {a : K // a ≠ 0 ∧ tag a = side}

noncomputable def alonGeneratorsEquiv (tag : K → Bool) :
    alonLabels tag false × alonLabels tag true ≃ {s : K × K × K // alonGenerator tag s} := by
  let f (p : alonLabels tag false × alonLabels tag true) :
      {s : K × K × K // alonGenerator tag s} :=
    ⟨momentCurve p.1.val + momentCurve p.2.val,
      ⟨p.1.val, p.2.val, p.1.property.1, p.2.property.1, p.1.property.2, p.2.property.2, rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨ha,hb⟩ := alon_pair_unique tag a.property.2 b.property.2
      c.property.2 d.property.2 (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  · rintro ⟨s, hs⟩
    obtain ⟨a,b,ha,hb,h₁,h₂,rfl⟩ := hs
    exact ⟨⟨⟨a,ha,h₁⟩,⟨b,hb,h₂⟩⟩, rfl⟩

private theorem triple_add_cancel (a b : K × K × K) : a + (a+b) = b := by
  have h : a+a = 0 := Prod.ext (CharTwo.add_self_eq_zero a.1)
    (Prod.ext (CharTwo.add_self_eq_zero a.2.1) (CharTwo.add_self_eq_zero a.2.2))
  rw [← add_assoc, h, zero_add]

def alonNeighborsEquiv (tag : K → Bool) (a : K × K × K) :
    {b // (alonGraph tag).Adj a b} ≃ {s : K × K × K // alonGenerator tag s} :=
  { toFun := fun b => ⟨a+b.val,b.property⟩
    invFun := fun s => ⟨a+s.val,by
      show alonGenerator tag (a+(a+s.val))
      rw [triple_add_cancel]
      exact s.property⟩
    left_inv := fun b => Subtype.ext (triple_add_cancel a b.val)
    right_inv := fun s => Subtype.ext (triple_add_cancel a s.val) }

theorem alon_degree (tag : K → Bool) (a : K × K × K) :
    Nat.card {b // (alonGraph tag).Adj a b} =
      Nat.card (alonLabels tag false) * Nat.card (alonLabels tag true) := by
  rw [Nat.card_congr ((alonNeighborsEquiv tag a).trans (alonGeneratorsEquiv tag).symm),
    Nat.card_prod]

end Ramsey544
