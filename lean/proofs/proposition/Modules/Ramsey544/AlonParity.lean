import Ramsey544.AlonPowerSums

open scoped BigOperators

namespace Ramsey544

noncomputable def oddSupport {K : Type*} {m : ℕ} (x : Fin m → K) : Finset K := by
  classical
  exact (Finset.univ.image x).filter fun a => ((Finset.univ.filter fun i => x i = a).card % 2) = 1

theorem sum_oddSupport {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    (x : Fin m → K) (f : K → K) :
    (∑ a ∈ oddSupport x, f a) = ∑ i, f (x i) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image x)
    (g := x) (fun i hi => Finset.mem_image_of_mem x hi) (fun i => f (x i))]
  unfold oddSupport
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  let l := (Finset.univ.filter fun i => x i = a).card
  have e : (∑ i ∈ Finset.univ with x i = a, f (x i)) = (l : K) * f a := by
    calc
      _ = ∑ _i ∈ Finset.univ with x _i = a, f a := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [e, CharP.cast_eq_mod K 2 l]
  change (if l % 2 = 1 then f a else 0) = (↑(l % 2) : K) * f a
  have em : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases em with hm | hm <;> simp [hm]

theorem oddSupport_card_le {K : Type*} {m : ℕ} (x : Fin m → K) :
    (oddSupport x).card ≤ m := by
  classical
  have h := (Finset.card_filter_le (Finset.univ.image x)
    (fun a => ((Finset.univ.filter fun i => x i = a).card % 2) = 1)).trans Finset.card_image_le
  simpa [oddSupport] using h

theorem six_powerSums_force_even_support {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    (hm : m ≤ 6) (x : Fin m → K) (hnz : ∀ i, x i ≠ 0)
    (h1 : (∑ i, x i) = 0) (h3 : (∑ i, x i ^ 3) = 0) (h5 : (∑ i, x i ^ 5) = 0) :
    oddSupport x = ∅ := by
  classical
  let S := oddSupport x
  let e := S.equivFin.symm
  let z : Fin S.card → K := fun i => (e i).val
  have hinj : Function.Injective z := Subtype.val_injective.comp e.injective
  have z_nonzero : ∀ i, z i ≠ 0 := by
    intro i
    have mem : z i ∈ S := (e i).property
    have mem' : z i ∈ Finset.univ.image x := (Finset.mem_filter.mp mem).1
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp mem'
    exact h ▸ hnz j
  have all (f : K → K) : (∑ j, f (z j)) = ∑ i, f (x i) := by
    calc
      _ = ∑ a : S, f a := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ a ∈ S, f a := Finset.sum_attach S f
      _ = _ := sum_oddSupport x f
  have z1 : (∑ j, z j) = 0 := (all id).trans h1
  have z3 : (∑ j, z j ^ 3) = 0 := (all (fun a => a ^ 3)).trans h3
  have z5 : (∑ j, z j ^ 5) = 0 := (all (fun a => a ^ 5)).trans h5
  have no := nonzero_distinct_six_powerSums ((oddSupport_card_le x).trans hm)
    z hinj z_nonzero z1 z3 z5
  exact Finset.card_eq_zero.mp no

end Ramsey544
