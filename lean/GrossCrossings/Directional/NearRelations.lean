import GrossCrossings.Directional.DiagonalSlice

/-!
# Two short relations on the same denominator grid

In the notation of (6)–(8) in near-v21.md write D = r E and
(x, y) = r s (p, q) with p positive, making a sign change if needed.
The residues m,n here have already been divided by r. Counting
integer slots for m, the cross difference and the lifts of J gives
a bound with no additive one for the zero cross difference.
-/

namespace GrossCrossings.Directional.Near
open Finset

private theorem prod_abs (x y : ℤ) : |x*y| = |x| * |y| := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg (mul_nonneg hx hy),abs_of_nonneg hx,abs_of_nonneg hy]
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx hy),abs_of_nonneg hx,abs_of_nonpos hy,
      mul_neg]
  · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx hy),abs_of_nonpos hx,abs_of_nonneg hy,
      neg_mul]
  · rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hx hy),abs_of_nonpos hx,abs_of_nonpos hy,
      neg_mul_neg]

private theorem slot_unique {a b t : ℤ} (hd : t ∣ b - a)
    (he : a/t = b/t) : a = b := by
  have hm := Int.modEq_iff_dvd.mpr hd
  change a%t = b%t at hm
  have ha := Int.emod_add_mul_ediv a t
  rw [hm,he] at ha
  exact ha.symm.trans (Int.emod_add_mul_ediv b t)

private theorem cross {x y s E J m n : ℤ}
    (hm : E ∣ s*x*J - m) (hn : E ∣ s*y*J - n) :
    E ∣ x*n - y*m := by
  rw [show x*n - y*m = y * (s*x*J-m) - x * (s*y*J-n) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right hm _) (dvd_mul_of_dvd_right hn _)

private theorem residue {p q a b c d : ℤ} (hpq : IsCoprime p q)
    (he : p*b-q*a = p*d-q*c) : p ∣ c-a := by
  apply hpq.dvd_of_dvd_mul_left
  exact ⟨d-b, by linarith⟩

private theorem lift {p q s E i j a b : ℤ} (hpq : IsCoprime p q)
    (hes : IsCoprime E s)
    (hi : E ∣ s*p*i-a) (hi' : E ∣ s*q*i-b)
    (hj : E ∣ s*p*j-a) (hj' : E ∣ s*q*j-b) : E ∣ j-i := by
  have h₁ : E ∣ p*(j-i) := by
    apply hes.dvd_of_dvd_mul_left
    rw [show s * (p*(j-i)) = (s*p*j-a) - (s*p*i-a) by ring]
    exact dvd_sub hj hi
  have h₂ : E ∣ q*(j-i) := by
    apply hes.dvd_of_dvd_mul_left
    rw [show s * (q*(j-i)) = (s*q*j-b) - (s*q*i-b) by ring]
    exact dvd_sub hj' hi'
  obtain ⟨u,v,h⟩ := hpq
  rw [show j-i = u*(p*(j-i)) + v*(q*(j-i)) by
    calc
      _ = (u*p+v*q)*(j-i) := by rw [h,one_mul]
      _ = _ := by ring]
  exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)

/-- A finite form of the simultaneous incidence estimate, with all
rounding explicit. Choose Z by rounding down (p+|q|) M / E. -/
theorem two_relations {r M Z p : ℕ} {q s E : ℤ}
    (S : Finset ℤ) (m n : ℤ → ℤ)
    (hp : 0 < p) (hE : 0 < E) (hpq : IsCoprime (p:ℤ) q)
    (hes : IsCoprime E s)
    (hZ : ((p:ℤ)+|q|)*M < E*(Z+1))
    (hJ : ∀ j ∈ S, 0 ≤ j ∧ j < (r:ℤ)*E)
    (hm : ∀ j ∈ S, E ∣ s*p*j-m j)
    (hn : ∀ j ∈ S, E ∣ s*q*j-n j)
    (hm' : ∀ j ∈ S, m j ≠ 0 ∧ |m j| ≤ (M:ℤ))
    (hn' : ∀ j ∈ S, |n j| ≤ (M:ℤ)) :
    S.card * p ≤ r*(2*M + 2*Z*(2*M+p)) := by
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp
  let z (i : ℤ) := ((p:ℤ)*n i-q*m i)/E
  have hz (i : ℤ) (hi : i ∈ S) : E*z i = (p:ℤ)*n i-q*m i :=
    Int.mul_ediv_cancel' (cross (hm i hi) (hn i hi))
  let a (i : ℤ) := m i + (M:ℤ)
  let tag (i : ℤ) := ((z i,a i / (p:ℤ)), i/E)
  have hinj : Set.InjOn tag (S : Set ℤ) := by
    intro i hi j hj h
    have h₁ : z i = z j := congrArg Prod.fst (congrArg Prod.fst h)
    have h₂ : a i / (p:ℤ) = a j / (p:ℤ) := congrArg Prod.snd (congrArg Prod.fst h)
    have h₃ : i/E = j/E := congrArg Prod.snd h
    have hz' := (hz i hi).symm.trans ((congrArg (E * ·) h₁).trans (hz j hj))
    have hdiv : (p:ℤ) ∣ a j-a i := by
      rw [show a j-a i = m j-m i by simp [a]]
      exact residue hpq hz'
    have he : m i = m j := add_right_cancel (slot_unique hdiv h₂)
    have he' : n i = n j := by
      rw [he] at hz'
      exact mul_left_cancel₀ hp'.ne' (sub_left_inj.mp hz')
    exact slot_unique (lift hpq hes (hm i hi) (hn i hi)
      (he.symm ▸ hm j hj) (he'.symm ▸ hn j hj)) h₃
  let box := Icc (-(Z:ℤ)) (Z:ℤ) ×ˢ Icc (0:ℤ) ((2*M/p:ℕ):ℤ)
  let bad := ((0:ℤ),(M:ℤ)/p)
  have hbad : bad ∈ box := by
    simp only [bad,box,mem_product,mem_Icc,Int.natCast_ediv]
    push_cast
    exact ⟨by omega,Int.ediv_nonneg (by omega) hp'.le,Int.ediv_le_ediv hp' (by omega)⟩
  have hsub : S.image tag ⊆ box.erase bad ×ˢ Ico (0:ℤ) (r:ℤ) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have ha : 0 ≤ a i ∧ a i ≤ 2*(M:ℤ) := by
      have h := abs_le.mp (hm' i hi).2
      unfold a
      omega
    refine mem_product.mpr ⟨mem_erase.mpr ⟨?_, mem_product.mpr ⟨?_,?_⟩⟩,?_⟩
    · intro he
      have h₁ : z i = 0 := congrArg Prod.fst he
      have h₂ : a i / (p:ℤ) = (M:ℤ)/p := congrArg Prod.snd he
      have hv := hz i hi
      rw [h₁,mul_zero] at hv
      have hdiv : (p:ℤ) ∣ m i := hpq.dvd_of_dvd_mul_left ⟨n i, by linarith⟩
      have hdiv' : (p:ℤ) ∣ (M:ℤ)-a i := by
        rw [show (M:ℤ)-a i = -m i by simp [a]]
        exact dvd_neg.mpr hdiv
      have h := slot_unique hdiv' h₂
      unfold a at h
      exact (hm' i hi).1 (by omega)
    · change z i ∈ Icc (-(Z:ℤ)) (Z:ℤ)
      rw [mem_Icc,← abs_le]
      have hlt : E * |z i| < E * ((Z:ℤ)+1) := by
        rw [show E * |z i| = |E * z i| by rw [prod_abs,abs_of_pos hE],hz i hi]
        apply lt_of_le_of_lt (abs_sub _ _) (lt_of_le_of_lt _ hZ)
        rw [prod_abs,prod_abs,abs_of_pos hp',add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hn' i hi) hp'.le)
          (mul_le_mul_of_nonneg_left (hm' i hi).2 (abs_nonneg _))
      have h := lt_of_mul_lt_mul_left hlt hE.le
      omega
    · change a i / (p:ℤ) ∈ Icc (0:ℤ) ((2*M/p:ℕ):ℤ)
      rw [mem_Icc,Int.natCast_ediv]
      push_cast
      exact ⟨Int.ediv_nonneg ha.1 hp'.le,Int.ediv_le_ediv hp' ha.2⟩
    · exact mem_Ico.mpr ⟨Int.ediv_nonneg (hJ i hi).1 hE.le,Int.ediv_lt_of_lt_mul hE (hJ i hi).2⟩
  have h := card_le_card hsub
  rw [card_image_of_injOn hinj,card_product,card_erase_of_mem hbad,Int.card_Ico] at h
  unfold box at h
  rw [card_product,Int.card_Icc,Int.card_Icc] at h
  have hbound : S.card ≤ ((2*Z+1)*(2*M/p+1)-1)*r := by
    rw [show (2*Z+1) = ((Z:ℤ)+1-(-(Z:ℤ))).toNat by omega,
      (show ∀ z : ℕ, z+1 = ((z:ℤ)+1-0).toNat by intro z; omega) (2*M/p),
      show r = ((r:ℤ)-0).toNat by omega]
    exact h
  rw [show (2*Z+1)*(2*M/p+1)-1 = (2*Z+1)*(2*M/p)+2*Z by
    rw [mul_add,mul_one]; omega] at hbound
  apply (Nat.mul_le_mul_right p hbound).trans
  calc
    _ = r*((2*Z+1)*(2*M/p*p)+2*Z*p) := by ring
    _ ≤ r*((2*Z+1)*(2*M)+2*Z*p) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) _)
    _ = _ := by ring

end GrossCrossings.Directional.Near
