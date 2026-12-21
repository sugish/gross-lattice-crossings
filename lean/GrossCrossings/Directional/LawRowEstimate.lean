import GrossCrossings.Directional.LawRow
import GrossCrossings.Directional.LawPrimitiveProjection

/-!
# Comparing the first primitive row with the first positive shell excess

The first row m controls the actual first excess H with a bounded error
0 ≤ dH − 4pm ≤ 1800². Both bounds refer to the same ordered pair.
-/

namespace GrossCrossings.Directional.LongAxis
open WitnessBridge

variable {A B : ShortLabel} {p H : ℕ} {d m n : ℤ}

theorem row_of_excess (hp : p.Prime) (hbig : 300 ≤ p)
    (hd : 3 ≤ d) (hd' : d < 300)
    (hA : A ∈ labels ((p:ℤ)%d) d) (hB : B ∈ labels ((p:ℤ)%d) d)
    (hn : 0 < n) (hs : 2*n < (p:ℤ))
    (he : count (complete p d B) n < count (complete p d A) n) :
    ∃ j : ℤ, RowDiff A B d j ∧ 4*(p:ℤ)*j ≤ d*n := by
  obtain ⟨m,T,h₀,h₁,hn',ha,hb⟩ := (short_excess_iff hp hbig hd hd' hA hB hn hs).mp he
  obtain ⟨j,t,hj,hjm,hja,hjb⟩ := lifted_difference h₀ ha hb
  refine ⟨j,⟨hj,by omega,t,hja,hjb⟩,?_⟩
  linarith only [hn',sq_nonneg T,mul_le_mul_of_nonneg_left hjm
    (show 0 ≤ 4*(p:ℤ) by omega)]

theorem RowDiff.realize (h : RowDiff A B d m)
    (hp : p.Prime) (hlarge : 10000000 ≤ p) (hd : 3 ≤ d) (hd' : d < 300)
    (hA : A ∈ labels ((p:ℤ)%d) d) (hB : B ∈ labels ((p:ℤ)%d) d) :
    ∃ n : ℤ, 0 < n ∧ 2*n < (p:ℤ) ∧
      count (complete p d B) n < count (complete p d A) n ∧
      d*n ≤ 4*(p:ℤ)*m + 3240000 := by
  obtain ⟨hm,hm',t,ha,hb⟩ := h
  obtain ⟨T,hT,hT',ha',hb'⟩ := primitive_difference hp hlarge hd hd' hB hm hm' ha hb
  obtain ⟨x,y,z,hxy,hz,_⟩ := id ha'
  let n := WitnessBridge.norm (complete p d A) (x,y,z)
  have he : d*n = 4*(p:ℤ)*m+T^2 := by
    dsimp only [n]
    rw [label_completion hA,hxy,←hz]
  have hn : 0 < n := by
    apply pos_of_mul_pos_right _ (show 0 ≤ d by omega)
    rw [he]
    have : 0 < p := hp.pos
    positivity
  have hs : 2*n < (p:ℤ) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ d by omega)
    linarith only [he,small_height hlarge hd' hm' hT hT']
  refine ⟨n,hn,hs,(short_excess_iff hp (by omega) hd hd' hA hB hn hs).mpr
    ⟨m,T,hm,hm',he,ha',hb'⟩,?_⟩
  rw [he]
  nlinarith only [hT,show T ≤ 1800 by omega]

theorem FirstRow.estimate (h : FirstRow A B d m)
    (hp : p.Prime) (hlarge : 10000000 ≤ p) (hd : 3 ≤ d) (hd' : d < 300)
    (hA : A ∈ labels ((p:ℤ)%d) d) (hB : B ∈ labels ((p:ℤ)%d) d)
    (hH : 0 < H) (hs : 2*H < p)
    (hb : Before (complete p d A) (complete p d B) H)
    (he : count (complete p d B) H < count (complete p d A) H) :
    4*(p:ℤ)*m ≤ d*H ∧ d*(H:ℤ) ≤ 4*(p:ℤ)*m+3240000 := by
  constructor
  · obtain ⟨j,hj,hle⟩ := row_of_excess hp (by omega) hd hd' hA hB
      (n := H) (by omega) (by omega) he
    exact le_trans (mul_le_mul_of_nonneg_left (h.2 _ hj) (by omega)) hle
  · obtain ⟨n,hn,_,hen,hle⟩ := h.1.realize hp hlarge hd hd' hA hB
    have hle' : (H:ℤ) ≤ n := le_of_not_gt fun hn' => hen.not_ge (hb n hn hn')
    exact le_trans (mul_le_mul_of_nonneg_left hle' (by omega)) hle

theorem FirstRow.exists_first (h : FirstRow A B d m)
    (hp : p.Prime) (hlarge : 10000000 ≤ p) (hd : 3 ≤ d) (hd' : d < 300)
    (hA : A ∈ labels ((p:ℤ)%d) d) (hB : B ∈ labels ((p:ℤ)%d) d) :
    ∃ H : ℕ, 0 < H ∧ 2*H < p ∧ Before (complete p d A) (complete p d B) H ∧
      count (complete p d B) H < count (complete p d A) H := by
  classical
  obtain ⟨n,hn,hs,hen,_⟩ := h.1.realize hp hlarge hd hd' hA hB
  let E (H : ℕ) := 0 < H ∧ count (complete p d B) H < count (complete p d A) H
  have hE : E n.toNat := ⟨by omega,by rw [Int.toNat_of_nonneg hn.le]; exact hen⟩
  have ex : ∃ H, E H := ⟨n.toNat,hE⟩
  have hmin := Nat.find_min' ex hE
  have hh := Nat.find_spec ex
  refine ⟨Nat.find ex,hh.1,by omega,?_,hh.2⟩
  intro k hk hk'
  by_contra! he
  exact Nat.find_min ex (m := k.toNat) (by omega)
    ⟨by omega,by rw [Int.toNat_of_nonneg hk.le]; exact he⟩

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.FirstRow.estimate
#print axioms GrossCrossings.Directional.LongAxis.FirstRow.exists_first
