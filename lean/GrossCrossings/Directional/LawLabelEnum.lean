import GrossCrossings.Directional.LawShortLabels

/-!
# Determinant-first enumeration of all short labels

For each axis d the list is independent of the prime. The determinant
fixes b. Reject incompatible blocks before looping over v, then use both
bounds on Wv-2ku to generate only the relevant u.
-/

namespace GrossCrossings.Directional.LongAxis

private def band (a b : ℤ) : List ℤ :=
  (List.range (b+1-a).toNat).map fun (i : ℕ) => a+(i:ℤ)

private theorem mem_band {a b i : ℤ} : i ∈ band a b ↔ a ≤ i ∧ i ≤ b := by
  simp only [band,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨n,hn,rfl⟩
    omega
  · intro h
    exact ⟨(i-a).toNat,by omega,by omega⟩

def labelResidue (A : ShortLabel) (d : ℤ) : ℤ :=
  let (k,W,b,v,u) := A
  (-k*u^2+W*u*v-b*v^2)%d

def enumerate (d : ℤ) : List ShortLabel :=
  (band 1 9).flatMap fun k =>
  (band 0 k).flatMap fun W =>
  let b := (d+W^2)/(4*k)
  if d = 4*k*b-W^2 ∧ k ≤ b then
    (band (-(k+W/2)) k).flatMap fun v =>
    let us := band (-((d/2-W*v)/(2*k))) ((W*v)/(2*k))
    (us.filter fun u => decide (4*(W*u-2*b*v)^2 ≤ d^2)).map fun u =>
      (k,W,b,v,u)
  else []

variable {r d k W b v u : ℤ}

private theorem residue_iff :
    labelResidue (k,W,b,v,u) d = r%d ↔ d ∣ r%d+k*u^2-W*u*v+b*v^2 := by
  rw [labelResidue, ← Int.emod_emod r d]
  change (-k*u^2+W*u*v-b*v^2) ≡ r%d [ZMOD d] ↔ _
  rw [Int.modEq_iff_dvd,Int.emod_emod]
  rw [show r%d - (-k*u^2+W*u*v-b*v^2) = r%d+k*u^2-W*u*v+b*v^2 by ring]
private theorem mem_u_band (hk : 0 < k) :
    u ∈ band (-((d/2-W*v)/(2*k))) ((W*v)/(2*k)) ↔
    0 ≤ W*v-2*k*u ∧ 2*(W*v-2*k*u) ≤ d := by
  have hpos : 0 < 2*k := by omega
  rw [mem_band,show -((d/2-W*v)/(2*k)) ≤ u ↔ -u ≤ (d/2-W*v)/(2*k) by omega,
    Int.le_ediv_iff_mul_le hpos,Int.le_ediv_iff_mul_le hpos,neg_mul,mul_comm u (2*k)]
  omega

/-- Invert the first row of the centered linear forms. -/
private theorem mem_v_band (hd : 3 ≤ d) (he : d = 4*k*b-W^2)
    (hk : 0 < k) (hw : 0 ≤ W)
    (ht : 0 ≤ W*v-2*k*u) (hu : 2*(W*v-2*k*u) ≤ d)
    (hr : 4*(W*u-2*b*v)^2 ≤ d^2) : v ∈ band (-(k+W/2)) k := by
  have hr₁ : -d ≤ 2*(W*u-2*b*v) := by
    by_contra! h
    nlinarith only [hr,hd,h]
  have hr₂ : 2*(W*u-2*b*v) ≤ d := by
    by_contra! h
    nlinarith only [hr,hd,h]
  have hv := congrArg (fun y : ℤ => v*y) he
  have hpos : 0 < d := by omega
  have hlow : -(2*k+W) ≤ 2*v := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hv,mul_le_mul_of_nonneg_left hr₂ hk.le,mul_le_mul_of_nonneg_left hu hw]
  have hhigh : v ≤ k := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hv,mul_le_mul_of_nonneg_left hr₁ hk.le,mul_nonneg hw ht]
  rw [mem_band]
  omega

theorem mem_enumerate {A : ShortLabel} (hd : 3 ≤ d) (hd' : d < 300) :
    A ∈ labels (r%d) d ↔ A ∈ enumerate d ∧ labelResidue A d = r%d := by
  constructor
  · obtain ⟨k,W,b,v,u⟩ := A
    rintro ⟨hbox,he,hk,hb,hw,hw',ht,hu,hr,hdiv⟩
    have hb' : (d+W^2)/(4*k) = b := by
      have h : d+W^2 = 4*k*b := by linarith only [he]
      apply mul_left_cancel₀ (show 4*k ≠ 0 by omega)
      exact (Int.mul_ediv_cancel' (show 4*k ∣ d+W^2 from ⟨b,h⟩)).trans h
    refine ⟨?_,residue_iff.mpr hdiv⟩
    unfold enumerate
    refine List.mem_flatMap.mpr ⟨k,mem_band.mpr hbox.1,?_⟩
    refine List.mem_flatMap.mpr ⟨W,mem_band.mpr ⟨hw,hw'⟩,?_⟩
    dsimp only
    rw [hb',if_pos ⟨he,hb⟩]
    refine List.mem_flatMap.mpr ⟨v,mem_v_band hd he hk hw ht hu hr,?_⟩
    exact List.mem_map.mpr ⟨u,List.mem_filter.mpr
      ⟨(mem_u_band hk).mpr ⟨ht,hu⟩,decide_eq_true hr⟩,rfl⟩
  · rintro ⟨h,hr⟩
    unfold enumerate at h
    obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp h
    obtain ⟨W,hW,h⟩ := List.mem_flatMap.mp h
    have hk' : 0 < k := (mem_band.mp hk).1
    dsimp only at h
    split_ifs at h with hb
    · obtain ⟨v,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      obtain ⟨hi,hq⟩ := List.mem_filter.mp hu
      obtain ⟨ht,ht'⟩ := (mem_u_band hk').mp hi
      have hf : fits (r%d) d (k,W,(d+W^2)/(4*k),v,u) :=
        ⟨hb.1,hk',hb.2,(mem_band.mp hW).1,(mem_band.mp hW).2,
          ht,ht',of_decide_eq_true hq,residue_iff.mp hr⟩
      exact ⟨hf.in_box hd hd',hf⟩
    · simp at h

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.mem_enumerate
