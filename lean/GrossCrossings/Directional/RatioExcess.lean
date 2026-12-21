import GrossCrossings.Directional.RatioCoset
import GrossCrossings.Directional.LawShortShell

/-!
# From coset minima to the first directed primitive excess

Two short independent axes in the common plane suffice. Rounding in the
plane rules out all heights of absolute value at least two. If an equal
norm occurred at height one on the opposite side, the two short pairings
would agree up to signs. The mixed term forces these signs to agree.
-/

namespace GrossCrossings.Directional.RatioExcess

open RatioCoset LongAxis

/-- The common plane in the order (z,y), together with a marking q.
The formula covers every height x, including x = 0. -/
structure Completion (p : ℕ) (a b c : ℤ) (q : Vec) (M : Mat) : Prop where
  adm : Admissible p M
  eval : ∀ x y z, 144 * norm M x y z =
    24*(p:ℤ)*x^2 + H a b c (offset (x • q) y z)

variable {p : ℕ} {a b c x y z i j n : ℤ} {q r u v : Vec} {M N : Mat}

private theorem round (ha : 0 < a) (hc : 0 < c) (b : ℤ) (q : Vec) :
    ∃ y z, H a b c (offset q y z) ≤ 36*(a+c) := by
  obtain ⟨z,hl,hr⟩ := axis_center (by decide : (0:ℤ) < 12) q.1
  let U := q.1-12*(-z)
  have hU : U^2 ≤ 36 := by
    have hl' : -6 ≤ U := by unfold U; omega
    have hr' : U ≤ 6 := by unfold U; omega
    nlinarith only [hl',hr']
  obtain ⟨y,h₁,h₂⟩ := axis_center (show 0 < 12*c by omega) (b*U+c*q.2)
  let V := q.2-12*(-y)
  have hV : (b*U+c*V)^2 ≤ 36*c^2 := by
    have h₁' : 0 ≤ 6*c+(b*U+c*V) := by unfold V; linarith only [h₁]
    have h₂' : 0 ≤ 6*c-(b*U+c*V) := by unfold V; linarith only [h₂]
    linarith only [mul_nonneg h₁' h₂']
  refine ⟨-y,-z,?_⟩
  change binaryNorm a b c U V ≤ _
  apply le_of_mul_le_mul_left _ hc
  unfold binaryNorm
  linarith only [hV,mul_le_mul_of_nonneg_left hU (mul_pos ha hc).le,sq_nonneg (b*U)]

private theorem Completion.vertical (h : Completion p a b c q M)
    (ha : 0 < a) (hd : b^2 < a*c) (x y z : ℤ) :
    (p:ℤ)*x^2 ≤ 6*norm M x y z := by
  have hn : 0 ≤ H a b c (offset (x • q) y z) := by
    by_cases he : offset (x • q) y z = 0
    · rw [he]
      simp [H,binaryNorm]
    · exact (H_pos ha hd he).le
  linarith only [hn,h.eval x y z]

private theorem Completion.small (h : Completion p a b c q M)
    (ha : 0 < a) (hc : 0 < c) (hsize : a+c < 2*(p:ℤ))
    (hm : MinAtOne M y z) : 6*norm M 1 y z < 4*(p:ℤ) := by
  obtain ⟨i,j,hij⟩ := round ha hc b q
  have e := h.eval 1 i j
  rw [one_smul] at e
  linarith only [hm i j,hij,hsize,e]

private theorem Completion.orient (h : Completion p a b c q M)
    (ha : 0 < a) (hd : b^2 < a*c) (hx : x ≠ 0)
    (hn : 6*norm M x y z < 4*(p:ℤ)) : ∃ i j, norm M 1 i j = norm M x y z := by
  have hu : x = 1 ∨ x = -1 := by
    by_contra h₀
    have hsq : 4 ≤ x^2 := by
      rcases (show x ≤ -2 ∨ 2 ≤ x by omega) with h'|h' <;> nlinarith only [h']
    linarith only [hn,h.vertical ha hd x y z,
      mul_le_mul_of_nonneg_left hsq (Int.natCast_nonneg p)]
  rcases hu with rfl|rfl
  · exact ⟨y,z,rfl⟩
  · refine ⟨-y,-z,?_⟩
    unfold LongAxis.norm Glue.value
    ring

private def X (a b : ℤ) (u : Vec) := a*u.1 + b*u.2
private def Y (b c : ℤ) (u : Vec) := b*u.1 + c*u.2

/-- Equality of the two absolute pairings fixes the offset up to a
single sign. The mixed term obstructs an independent sign change. -/
private theorem aligned (hd : b^2 < a*c) (hb : b ≠ 0)
    (he : H a b c u = H a b c v)
    (hx : X a b u = X a b v ∨ X a b u = -X a b v)
    (hy : Y b c u = Y b c v ∨ Y b c u = -Y b c v) :
    u = v ∨ u = -v := by
  have hx₂ : (X a b u)^2 = (X a b v)^2 := by
    rcases hx with e|e
    · rw [e]
    · rw [e,neg_sq]
  have hy₂ : (Y b c u)^2 = (Y b c v)^2 := by
    rcases hy with e|e
    · rw [e]
    · rw [e,neg_sq]
  have prod : X a b u * Y b c u = X a b v * Y b c v := by
    apply mul_left_cancel₀ (show 2*b ≠ 0 from mul_ne_zero (by decide) hb)
    unfold X Y H binaryNorm at *
    linarith only [congrArg (fun t => (a*c-b^2)*t) he,congrArg (fun t => c*t) hx₂,
      congrArg (fun t => a*t) hy₂]
  have inj (s t : Vec) (h₁ : X a b s = X a b t) (h₂ : Y b c s = Y b c t) : s = t := by
    unfold X at h₁
    unfold Y at h₂
    apply Prod.ext <;> apply mul_left_cancel₀ (sub_pos.mpr hd).ne'
    · linarith only [congrArg (fun r => c*r) h₁,congrArg (fun r => b*r) h₂]
    · linarith only [congrArg (fun r => a*r) h₂,congrArg (fun r => b*r) h₁]
  have neg (h₁ : X a b u = -X a b v) (h₂ : Y b c u = -Y b c v) : u = -v := by
    apply inj
    · rw [h₁]
      simp only [X,Prod.fst_neg,Prod.snd_neg]
      ring
    · rw [h₂]
      simp only [Y,Prod.fst_neg,Prod.snd_neg]
      ring
  by_cases h₀ : X a b v = 0
  · rcases hy with e|e
    · exact Or.inl (inj u v (by omega) e)
    · exact Or.inr (neg (by omega) e)
  rcases hx with e|e
  · rw [e] at prod
    exact Or.inl (inj u v e (mul_left_cancel₀ h₀ prod))
  · rw [e] at prod
    exact Or.inr (neg e (mul_left_cancel₀ h₀ (by linarith only [prod])))

private theorem Completion.plane (h : Completion p a b c q M) (i j : ℤ) :
    norm M 0 i j = binaryNorm a b c j i := by
  have e := h.eval 0 i j
  rw [zero_smul] at e
  simp only [H,offset,Prod.fst_zero,Prod.snd_zero,binaryNorm] at e
  unfold binaryNorm
  linarith only [e]

private def delta (M : Mat) (y z s t : ℤ) :=
  norm M 1 (s+y) (t+z) - norm M 0 s t - norm M 1 y z

private theorem Completion.delta_eq (h : Completion p a b c q M) (y z s t : ℤ) :
    -6 * delta M y z s t =
      t * X a b (offset q y z) + s * Y b c (offset q y z) := by
  have h₁ := h.eval 1 (s+y) (t+z)
  have h₂ := h.eval 1 y z
  rw [one_smul] at h₁ h₂
  rw [delta,h.plane]
  simp only [H,X,Y,offset,binaryNorm] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

private theorem delta_sign (hp : p.Prime) (hM : Completion p a b c q M)
    (hN : Completion p a b c r N) (he : norm M 1 y z = norm N 1 i j)
    (hs : norm M 1 y z < (p:ℤ)) (s t : ℤ) (ht : binaryNorm a b c t s < (p:ℤ)) :
    delta M y z s t = delta N i j s t ∨ delta M y z s t = -delta N i j s t := by
  have hm := WitnessBridge.right_of_admissible hp.pos hM.adm
  have hn := WitnessBridge.right_of_admissible hp.pos hN.adm
  obtain ⟨m,hem,hdm⟩ := hm.area (0,s,t) (1,y,z)
  obtain ⟨n,hen,hdn⟩ := hn.area (0,s,t) (1,i,j)
  have h₁ : WitnessBridge.norm M (0,s,t) = binaryNorm a b c t s := hM.plane s t
  have h₂ : WitnessBridge.norm N (0,s,t) = binaryNorm a b c t s := hN.plane s t
  have h₃ : WitnessBridge.norm M (1,y,z) = WitnessBridge.norm N (1,i,j) := he
  rw [h₁,h₃] at hdm
  rw [h₂] at hdn
  have hdiv : 4*(p:ℤ) ∣ m^2 - n^2 := by
    rw [show m^2 - n^2 = (binaryNorm a b c t s * WitnessBridge.norm N (1,i,j) - n^2) -
        (binaryNorm a b c t s * WitnessBridge.norm N (1,i,j) - m^2) by ring]
    exact dvd_sub hdn hdm
  have hsign := WitnessBridge.short_sign (Nat.prime_iff_prime_int.mp hp)
    (by exact_mod_cast hp.pos) (hm.small_pair hem (h₁.trans_lt ht) hs)
    (hn.small_pair hen (h₂.trans_lt ht) (he ▸ hs : norm N 1 i j < (p:ℤ))) hdiv
  have em := hem.pm.1
  have en := hen.pm.1
  change norm M (0+1) (s+y) (t+z) = norm M 0 s t + norm M 1 y z + 2*m at em
  change norm N (0+1) (s+i) (t+j) = norm N 0 s t + norm N 1 i j + 2*n at en
  rw [zero_add] at em en
  unfold delta
  omega

private theorem collision (hp : p.Prime) (ha : a < (p:ℤ)) (hc : c < (p:ℤ))
    (hd : b^2 < a*c) (hb : b ≠ 0)
    (hM : Completion p a b c q M) (hN : Completion p a b c r N)
    (he : norm M 1 y z = norm N 1 i j) (hs : norm M 1 y z < (p:ℤ)) :
    Same q r ∨ Same q (-r) := by
  have h₁ := hM.eval 1 y z
  have h₂ := hN.eval 1 i j
  rw [one_smul] at h₁ h₂
  have eq : H a b c (offset q y z) = H a b c (offset r i j) := by omega
  have hx := delta_sign hp hM hN he hs 0 1 (by simpa [binaryNorm] using ha)
  have hy := delta_sign hp hM hN he hs 1 0 (by simpa [binaryNorm] using hc)
  have x₁ := hM.delta_eq y z 0 1
  have x₂ := hN.delta_eq i j 0 1
  have y₁ := hM.delta_eq y z 1 0
  have y₂ := hN.delta_eq i j 1 0
  have hq : Same (offset q y z) q := same_iff_offset.mpr ⟨y,z,rfl⟩
  have hr : Same (offset r i j) r := same_iff_offset.mpr ⟨i,j,rfl⟩
  rcases aligned hd hb eq (by omega) (by omega) with h|h
  · rw [h] at hq
    exact Or.inl (hq.symm.trans hr)
  · rw [h] at hq
    have hr' := hr.smul (-1)
    rw [neg_one_smul,neg_one_smul] at hr'
    exact Or.inr (hq.symm.trans hr')

/-- The first directed excess, with exact signed primitive counts. -/
def First (M N : Mat) (n : ℤ) : Prop :=
  IsLeast {m : ℤ | 0 < m ∧ count N m < count M m} n ∧
    count M n = 2 ∧ count N n = 0

private theorem first_aux (hp : p.Prime) (ha : 0 < a) (ha' : a < (p:ℤ))
    (hc : 0 < c) (hc' : c < (p:ℤ)) (hd : b^2 < a*c) (hb : b ≠ 0)
    (hM : Completion p a b c q M) (hN : Completion p a b c r N)
    (hne : ¬ (Same q r ∨ Same q (-r))) (hm : MinAtOne M y z) :
    First M N (norm M 1 y z) := by
  have hpos : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hsmall := hM.small ha hc (by omega) hm
  have hlo := hM.vertical ha hd 1 y z
  rw [one_pow,mul_one] at hlo
  have ht : 0 < norm M 1 y z := by omega
  have hs : norm M 1 y z < (p:ℤ) := by omega
  have hsM : count M (norm M 1 y z) = 2 :=
    two_signs hp hM.adm ht hs ⟨(1,y,z),by simp [sixPrimitive],rfl⟩
  have hsN : count N (norm M 1 y z) = 0 := by
    have empty : WitnessBridge.shell N (norm M 1 y z) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,s,t⟩ ⟨_,he⟩
      change norm N x s t = norm M 1 y z at he
      by_cases hx : x = 0
      · rw [hx,hN.plane,← hM.plane] at he
        have hu := WitnessBridge.short_unique (v := (0,s,t)) (w := (1,y,z))
          (Nat.prime_iff_prime_int.mp hp) hpos
          (WitnessBridge.right_of_admissible hp.pos hM.adm) he hs
        rcases hu with hu|hu <;> simp at hu
      · obtain ⟨i,j,hij⟩ := hN.orient ha hd hx (by rw [he]; exact hsmall)
        exact hne (collision hp ha' hc' hd hb hM hN (hij.trans he).symm hs)
    change (WitnessBridge.shell N (norm M 1 y z)).ncard = 0
    rw [empty,Set.ncard_empty]
  refine ⟨⟨⟨ht,by omega⟩,?_⟩,hsM,hsN⟩
  rintro m ⟨_,hex⟩
  by_contra! hlt
  apply not_le.mpr hex
  apply Set.ncard_le_ncard _ (WitnessBridge.shell_finite hp.pos hN.adm m)
  rintro ⟨x,s,t⟩ ⟨hprim,he⟩
  change norm M x s t = m at he
  have hx : x = 0 := by
    by_contra hne'
    obtain ⟨i,j,hij⟩ := hM.orient ha hd hne' (y := s) (z := t) (by omega)
    exact (not_le.mpr hlt) ((hm i j).trans_eq (hij.trans he))
  refine ⟨hprim,?_⟩
  change norm N x s t = m
  rw [hx,hM.plane] at he
  rw [hx,hN.plane,he]

variable {d B W U V C : ℤ}

private theorem base_completion (hd₀ : 0 < d) (hd : d = 24*B-W^2)
    (hp : d*C = (p:ℤ)+6*U^2-W*U*V+B*V^2) :
    Completion p d (W*V-12*U) (24*C-V^2) (V,W) (base B W U V C) := by
  constructor
  · refine ⟨(completions hd hp).1,⟨C,6,W,B,V,U,rfl⟩,
      Or.inl ⟨by change (0:ℤ) < 12; decide,?_⟩⟩
    simp only [base,Matrix.adjugate_fin_three,Matrix.cons_val,Matrix.of_apply]
    linarith only [hd,hd₀]
  · intro x y z
    rw [show (p:ℤ) = d*C-6*U^2+W*U*V-B*V^2 by linarith only [hp],hd]
    change _ = _ + H _ _ _ (offset (x*V,x*W) y z)
    simp only [LongAxis.norm,Glue.value,base,Matrix.adjugate_fin_three,Matrix.cons_val,
      Matrix.of_apply,H,offset,binaryNorm]
    ring

private theorem mate_completion (hd₀ : 0 < d) (hd : d = 24*B-W^2)
    (hp : d*C = (p:ℤ)+6*U^2-W*U*V+B*V^2) :
    Completion p d (W*V-12*U) (24*C-V^2) ((5:ℤ) • (V,W)) (mate B W U V C) := by
  have hd' : d = 24*(B+W^2)-(5*W)^2 := by linarith only [hd]
  have hp' : d*(C+V^2) = (p:ℤ)+6*(U+2*W*V)^2-(5*W)*(U+2*W*V)*(5*V)+(B+W^2)*(5*V)^2 := by
    rw [hd] at hp ⊢
    linarith only [hp]
  have h := base_completion hd₀ hd' hp'
  rw [show 5*W*(5*V)-12*(U+2*W*V) = W*V-12*U by ring,
    show 24*(C+V^2)-(5*V)^2 = 24*C-V^2 by ring] at h
  exact h

/-- The two column minima give the actual two first directed excesses,
over all primitive vectors at all heights. Only the two basis norms of
the plane must be below p. No bound on the angle is needed. -/
theorem first_excess (hp : p.Prime) (hd₀ : 0 < d) (ha : d < (p:ℤ))
    (hc : 24*C-V^2 < (p:ℤ)) (hd : d = 24*B-W^2)
    (he : d*C = (p:ℤ)+6*U^2-W*U*V+B*V^2)
    (h₁ : MinAtOne (base B W U V C) y z) (h₅ : MinAtOne (mate B W U V C) i j) :
    First (base B W U V C) (mate B W U V C) (norm (base B W U V C) 1 y z) ∧
    First (mate B W U V C) (base B W U V C) (norm (mate B W U V C) 1 i j) := by
  have hpos : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hprime := Nat.prime_iff_prime_int.mp hp
  have hdet := (completions hd he).2.2
  have hD : (W*V-12*U)^2 < d*(24*C-V^2) := by linarith only [hdet,hpos]
  have hc₀ : 0 < 24*C-V^2 :=
    pos_of_mul_pos_right ((sq_nonneg _).trans_lt hD) hd₀.le
  have hbig : 3 < (p:ℤ) := by
    apply lt_of_mul_lt_mul_right _ hpos.le
    linarith only [mul_lt_mul_of_pos_left hc hd₀,mul_lt_mul_of_pos_right ha hpos,
      hdet,sq_nonneg (W*V-12*U),hpos]
  have hb : W*V-12*U ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0),sub_zero] at hdet
    have hdiv : (p:ℤ) ∣ (24*C-V^2)*d := ⟨24,by linarith only [hdet]⟩
    rcases hprime.dvd_or_dvd hdiv with h'|h'
    · exact (not_le.mpr hc) (Int.le_of_dvd hc₀ h')
    · exact (not_le.mpr ha) (Int.le_of_dvd hd₀ h')
  have hm := base_completion hd₀ hd he
  have hn := mate_completion hd₀ hd he
  have hne : ¬ (Same (V,W) ((5:ℤ) • (V,W)) ∨ Same (V,W) (-((5:ℤ) • (V,W)))) := by
    have hcol := column_obstruction hprime hbig hd he
    change ¬ ((V ≡ 5*V [ZMOD 12] ∧ W ≡ 5*W [ZMOD 12]) ∨
      (V ≡ -(5*V) [ZMOD 12] ∧ W ≡ -(5*W) [ZMOD 12]))
    simp only [Int.modEq_iff_dvd]
    omega
  refine ⟨first_aux hp hd₀ ha hc₀ hc hD hb hm hn hne h₁,
    first_aux hp hd₀ ha hc₀ hc hD hb hn hm ?_ h₅⟩
  rintro (h|h)
  · exact hne (Or.inl h.symm)
  · have h' := h.symm.smul (-1)
    rw [neg_one_smul,neg_neg,neg_one_smul] at h'
    exact hne (Or.inr h')

/-- The first excesses exist with the stated factor 25, for the
excess above p/6. The two minima need not be supplied as input. -/
theorem exists_first (hp : p.Prime) (hd₀ : 0 < d) (ha : d < (p:ℤ))
    (hc : 24*C-V^2 < (p:ℤ)) (hd : d = 24*B-W^2)
    (he : d*C = (p:ℤ)+6*U^2-W*U*V+B*V^2) :
    ∃ h₁ h₅ : ℤ, First (base B W U V C) (mate B W U V C) h₁ ∧
      First (mate B W U V C) (base B W U V C) h₅ ∧
      6*h₅-(p:ℤ) ≤ 25*(6*h₁-(p:ℤ)) ∧ 6*h₁-(p:ℤ) ≤ 25*(6*h₅-(p:ℤ)) := by
  obtain ⟨⟨y,z,h₁⟩,⟨i,j,h₅⟩⟩ := height_minima hd₀ (by omega) hd he
  obtain ⟨hM,hN⟩ := first_excess hp hd₀ ha hc hd he h₁ h₅
  obtain ⟨hl,hr,_⟩ := height_bounds hd he h₁ h₅
  exact ⟨_,_,hM,hN,hl,hr⟩

end GrossCrossings.Directional.RatioExcess
