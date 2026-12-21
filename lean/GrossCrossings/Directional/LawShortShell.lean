import GrossCrossings.Directional.LawLayerDef

/-!
# Primitive excess and the signed layer test

A shell below p in either admissible form is empty or consists of a
single sign pair. At a common short axis, two representations of the
same norm below p/2 also have the same projected value and the same
absolute lift. This is valid even when the two forms differ.
-/

namespace GrossCrossings.Directional.LongAxis
open WitnessBridge

variable {p : ℕ} {M N : Mat} {d n m j T U : ℤ} {A B : ShortLabel}

/-- Short nonempty shells have both signs, with no other vectors. -/
theorem two_signs (hp : p.Prime) (hm : Admissible p M)
    (hn : 0 < n) (hs : n < (p:ℤ)) (ho : occurs M n) : count M n = 2 := by
  obtain ⟨v,hv,h⟩ := ho
  have hpair : v ≠ -v := by
    intro he
    obtain ⟨x,y,z⟩ := v
    simp only [Prod.mk.injEq,Prod.neg_mk] at he
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    have hz : z = 0 := by omega
    simp [WitnessBridge.norm,Glue.value,hx,hy,hz] at h
    omega
  have he : shell M n = {v,-v} := by
    ext w
    rw [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨_,hw⟩
      exact short_unique (Nat.prime_iff_prime_int.mp hp) (by exact_mod_cast hp.pos)
        (right_of_admissible hp.pos hm) (hw.trans h.symm) (h.trans_lt hs)
    · rintro (rfl|rfl)
      · exact ⟨hv,h⟩
      refine ⟨by simpa [sixPrimitive] using hv,?_⟩
      rw [← h]
      simp only [WitnessBridge.norm,Prod.fst_neg,Prod.snd_neg,Glue.value]
      ring
  change (shell M n).ncard = 2
  rw [he]
  exact Set.ncard_pair hpair

private theorem empty_shell (h : ¬ occurs M n) : count M n = 0 := by
  have he : shell M n = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  change (shell M n).ncard = 0
  rw [he,Set.ncard_empty]

theorem short_excess (hp : p.Prime) (hm : Admissible p M) (hr : Admissible p N)
    (hn : 0 < n) (hs : n < (p:ℤ)) :
    count N n < count M n ↔ occurs M n ∧ ¬ occurs N n := by
  by_cases h : occurs M n
  · rw [two_signs hp hm hn hs h]
    by_cases h' : occurs N n
    · rw [two_signs hp hr hn hs h']
      simp [h']
    · rw [empty_shell h']
      simp [h,h']
  · rw [empty_shell h]
    simp [h]

theorem lifted.neg (h : lifted A d m T) : lifted A d m (-T) := by
  obtain ⟨x,y,z,hm,hT,hp⟩ := h
  obtain ⟨k,W,b,v,u⟩ := A
  refine ⟨-x,-y,-z,?_,?_,by simpa [sixPrimitive] using hp⟩
  · rw [← hm]
    simp only [proj]
    ring
  · rw [hT]
    simp only [rowShift]
    ring

/-- Completion of the square at a fixed label. -/
theorem label_completion (h : A ∈ labels ((p:ℤ)%d) d) (x y z : ℤ) :
    d * WitnessBridge.norm (complete p d A) (x,y,z) =
      4*(p:ℤ)*proj A x y + (d*z+rowShift A x y)^2 := by
  obtain ⟨k,W,b,v,u⟩ := A
  obtain ⟨he,_,_,_,_,_,_,_,c,hc⟩ := h.2
  have hdiv : d ∣ (p:ℤ)+k*u^2-W*u*v+b*v^2 :=
    ⟨c+(p:ℤ)/d,by linarith only [hc,Int.emod_add_mul_ediv (p:ℤ) d]⟩
  simp only [WitnessBridge.norm,complete,proj,rowShift]
  rw [polar_axis_completion he (Int.mul_ediv_cancel' hdiv)]
  ring

theorem occurs_iff_lifted (hd : 0 < d) (h : A ∈ labels ((p:ℤ)%d) d) :
    occurs (complete p d A) n ↔ ∃ m T : ℤ, lifted A d m T ∧ d*n = 4*(p:ℤ)*m+T^2 := by
  constructor
  · rintro ⟨⟨x,y,z⟩,hprim,he⟩
    refine ⟨_,_,⟨x,y,z,rfl,rfl,hprim⟩,?_⟩
    rw [← he]
    exact label_completion h x y z
  · rintro ⟨m,T,⟨x,y,z,hm,hT,hprim⟩,he⟩
    refine ⟨(x,y,z),hprim,mul_left_cancel₀ hd.ne' ?_⟩
    rw [label_completion h,he,hm,← hT]

private theorem off_axis_pos {r x y : ℤ} (h : A ∈ labels r d)
    (hne : x ≠ 0 ∨ y ≠ 0) : 0 < proj A x y := by
  obtain ⟨k,W,b,v,u⟩ := A
  obtain ⟨_,hk,hb,hw,hw',_⟩ := h.2
  exact hk.trans_le (projected_off_axis hk hb (pow_le_pow_left₀ hw hw' 2) hne)

theorem lifted.nonneg {r : ℤ} (a : lifted A d m T) (h : A ∈ labels r d) : 0 ≤ m := by
  obtain ⟨x,y,_,rfl,_⟩ := a
  by_cases hxy : x ≠ 0 ∨ y ≠ 0
  · exact (off_axis_pos h hxy).le
  push Not at hxy
  obtain ⟨k,W,b,v,u⟩ := A
  simp [proj,hxy.1,hxy.2]

theorem difference_pos {r : ℤ} (h : A ∈ labels r d)
    (a : lifted A d m T) (b : ¬ lifted B d m T) : 0 < m := by
  obtain ⟨x,y,z,rfl,hT,hp⟩ := a
  by_cases hxy : x ≠ 0 ∨ y ≠ 0
  · exact off_axis_pos h hxy
  push Not at hxy
  obtain ⟨k,W,u,v,w⟩ := A
  obtain ⟨k',W',u',v',w'⟩ := B
  exact (b ⟨x,y,z,by simp [proj,hxy.1,hxy.2],
    by simpa [rowShift,hxy.1,hxy.2] using hT,hp⟩).elim

private theorem small_lift (hp : 0 < (p:ℤ)) (hd : 0 < d)
    (hdp : d ≤ (p:ℤ)) (hs : 2*n < (p:ℤ)) (hm : 0 ≤ m)
    (he : d*n = 4*(p:ℤ)*m+T^2) :
    8*m < d ∧ -(p:ℤ) < T ∧ T < (p:ℤ) := by
  have hu := mul_lt_mul_of_pos_left hs hd
  have ht : T^2 < (p:ℤ)^2 := by
    linarith only [hu,he,mul_nonneg hp.le hm,mul_le_mul_of_nonneg_right hdp hp.le,
      sq_pos_of_pos hp]
  refine ⟨lt_of_mul_lt_mul_left ?_ hp.le,?_,?_⟩
  · linarith only [hu,he,sq_nonneg T]
  · by_contra! h
    nlinarith only [ht,h,hp]
  · by_contra! h
    nlinarith only [ht,h,hp]

/-- The two layer numbers and the absolute lifts match across forms. -/
theorem match_lifts (hp : p.Prime) (hd : 0 < d) (hdp : d ≤ (p:ℤ))
    (hs : 2*n < (p:ℤ)) (hm : 0 ≤ m) (hj : 0 ≤ j)
    (he : d*n = 4*(p:ℤ)*m+T^2) (he' : d*n = 4*(p:ℤ)*j+U^2) :
    m = j ∧ (T = U ∨ T = -U) := by
  have hpos : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hdiv : 4*(p:ℤ) ∣ T^2-U^2 := ⟨j-m, by linarith only [he,he']⟩
  have h := short_sign (Nat.prime_iff_prime_int.mp hp) hpos
    (small_lift hpos hd hdp hs hm he).2 (small_lift hpos hd hdp hs hj he').2 hdiv
  refine ⟨mul_left_cancel₀ (by omega : 4*(p:ℤ) ≠ 0) ?_,h⟩
  rcases h with rfl | rfl <;> linarith only [he,he']

/-- At a short norm, the directional primitive excess is exactly one
missing signed lift. It is not necessary to distinguish its sign. -/
theorem short_excess_iff (hp : p.Prime) (hbig : 300 ≤ p)
    (hd : 3 ≤ d) (hd' : d < 300)
    (hA : A ∈ labels ((p:ℤ)%d) d) (hB : B ∈ labels ((p:ℤ)%d) d)
    (hn : 0 < n) (hs : 2*n < (p:ℤ)) :
    count (complete p d B) n < count (complete p d A) n ↔
      ∃ m T : ℤ, 0 < m ∧ 8*m < d ∧ d*n = 4*(p:ℤ)*m+T^2 ∧
        lifted A d m T ∧ ¬ lifted B d m T := by
  have hM : ShortModel p d (complete p d A) := (models_iff_labels hd hd').mpr ⟨A,hA,rfl⟩
  have hN : ShortModel p d (complete p d B) := (models_iff_labels hd hd').mpr ⟨B,hB,rfl⟩
  have hd₀ : 0 < d := by omega
  rw [short_excess hp (hM.admissible hd₀) (hN.admissible hd₀) hn (by omega),
    occurs_iff_lifted hd₀ hA, occurs_iff_lifted hd₀ hB]
  constructor
  · rintro ⟨⟨m,T,ha,he⟩,hb⟩
    have hm := ha.nonneg hA
    exact ⟨m,T,difference_pos hA ha (fun h => hb ⟨m,T,h,he⟩),
      (small_lift (by omega) hd₀ (by omega) hs hm he).1,he,ha,
      fun h => hb ⟨m,T,h,he⟩⟩
  · rintro ⟨m,T,hm,_,he,ha,hb⟩
    refine ⟨⟨m,T,ha,he⟩,?_⟩
    rintro ⟨j,U,hj,he'⟩
    obtain ⟨rfl,h⟩ := match_lifts hp hd₀ (by omega) hs hm.le (hj.nonneg hB) he he'
    exact hb (h.elim (fun ht => ht.symm ▸ hj) (fun ht => ht.symm ▸ hj.neg))

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.two_signs
#print axioms GrossCrossings.Directional.LongAxis.match_lifts
#print axioms GrossCrossings.Directional.LongAxis.short_excess_iff
