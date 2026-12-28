import GrossCrossings.Directional.DiagonalSlice

/-!
# Gram differences with a wide mixed entry

The mixed Gram entry can change from −2V² to 2V². We bound an arbitrary
box in the first two coordinates. The plane determines the last one.
-/

namespace GrossCrossings.Directional.FullEnergy

open Finset GrossCrossings.Directional.Diagonal

theorem gram_count_scaled {a b u : ℤ} {L : ℕ} (S : Finset (ℤ × ℤ × ℤ))
    (hL : 0 < L) (ha : 0 < a)
    (hprim : ∃ i j k : ℤ, i*a+j*b+k*u=1)
    (h : ∀ t ∈ S, |t.1| ≤ (L:ℤ) ∧ |t.2.1| ≤ (L:ℤ) ∧
      b*t.1 - 2*u*t.2.1 + a*t.2.2 = 0) :
    S.card * a.toNat ≤ (4*L)^2 + 3*(4*L)*a.toNat := by
  have hd : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hd' : 0 < a.toNat := by omega
  let p (t : ℤ × ℤ × ℤ) : Vec := (t.1, 2*t.2.1)
  have hinj : Set.InjOn p (S : Set (ℤ × ℤ × ℤ)) := by
    intro t ht s hs he
    have hx : t.1 = s.1 := congrArg (fun z : Vec => z.1) he
    have hy : t.2.1 = s.2.1 := by
      have h2 : 2*t.2.1 = 2*s.2.1 := congrArg (fun z : Vec => z.2) he
      omega
    refine Prod.ext hx (Prod.ext hy (mul_left_cancel₀ ha.ne' ?_))
    have h₁ := (h t ht).2.2
    rw [hx,hy] at h₁
    linarith only [h₁,(h s hs).2.2]
  have hbox : InBox (S.image p) (-2*(L:ℤ),-2*(L:ℤ)) (4*L) := by
    intro v hv'
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv'
    have h₁ := abs_le.mp (h t ht).1
    have h₂ := abs_le.mp (h t ht).2.1
    simp only [p, Nat.cast_mul, Nat.cast_ofNat]
    omega
  have hsub : S.image p ⊆ kernel (S.image p) (linear b (-u)) a.toNat := by
    intro v hmem
    refine mem_filter.mpr ⟨hmem,?_⟩
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hmem
    refine ⟨-t.2.2,?_⟩
    rw [hd]
    change b*t.1 + -u*(2*t.2.1) = _
    linarith only [(h t ht).2.2]
  obtain ⟨i,j,k,hijk⟩ := hprim
  have hcop : IsCoprime (a.toNat : ℤ) (linear b (-u) (j,-k)) := by
    refine ⟨i,1,?_⟩
    rw [hd,one_mul]
    change i*a + (b*j + -u*(-k)) = 1
    linarith only [hijk]
  have hr : a.toNat ∈ a.toNat.divisors :=
    Nat.mem_divisors.mpr ⟨dvd_refl _,hd'.ne'⟩
  have hk := kernel_scaled hbox (by positivity) hcop hr
  have hs := card_le_card hsub
  rw [card_image_of_injOn hinj] at hs
  exact (Nat.mul_le_mul_right _ hs).trans hk

theorem gram_count_mixed {a b u : ℤ} {V : ℕ} (S : Finset (ℤ × ℤ × ℤ))
    (hv : 0 < V) (ha : (V:ℤ)^2 ≤ a)
    (hprim : ∃ i j k : ℤ, i*a+j*b+k*u=1)
    (h : ∀ t ∈ S, |t.1| ≤ 4*(V:ℤ)^2 ∧ |t.2.1| ≤ 4*(V:ℤ)^2 ∧
      b*t.1 - 2*u*t.2.1 + a*t.2.2 = 0) :
    S.card ≤ 304 * V^2 := by
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hd : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha'.le
  have hV : V^2 ≤ a.toNat := by exact_mod_cast (show (V:ℤ)^2 ≤ (a.toNat:ℤ) by rwa [hd])
  have hs := gram_count_scaled (L := 4 * V^2) S (by positivity) ha' hprim
    (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h)
  apply le_of_mul_le_mul_right _ (show 0 < a.toNat by omega)
  exact hs.trans (by linarith only [Nat.mul_le_mul_left (V^2) hV])

theorem gram_count_wide {a b u : ℤ} {V : ℕ} (S : Finset (ℤ × ℤ × ℤ))
    (hv : 0 < V) (ha : (V:ℤ)^2 ≤ a)
    (hprim : ∃ i j k : ℤ, i*a+j*b+k*u=1)
    (h : ∀ t ∈ S, |t.1| ≤ 4*(V:ℤ)^2 ∧ |t.2.1| ≤ 4*(V:ℤ)^2 ∧
      |t.2.2| ≤ 4*(V:ℤ)^2 ∧ b*t.1 - 2*u*t.2.1 + a*t.2.2 = 0) :
    S.card ≤ 544 * V^2 := by
  exact (gram_count_mixed S hv ha hprim
    (fun t ht => ⟨(h t ht).1, (h t ht).2.1, (h t ht).2.2.2⟩)).trans
    (Nat.mul_le_mul_right _ (by decide))

end GrossCrossings.Directional.FullEnergy
