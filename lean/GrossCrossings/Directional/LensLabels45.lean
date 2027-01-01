import GrossCrossings.Directional.LensBridge45
import GrossCrossings.Directional.LensPure45

/-! # Formal labels on the pair of joins

The error class is the difference between the given class and the two
pure classes. Agreement on the primary skeleton places this error in
the restriction kernel, together with the p-multiples of both inputs.
-/

namespace GrossCrossings.Directional.LensLabels45

open LensSphere31 LensJoinDim41 LensProductDomain43 LensBased44 LensAddition44
open LensFormal40 LensRestrictClass44 LensLiftSteps44 LensPowerSteps43 LensBridge45

variable {p N m n : ℕ} [NeZero p] [Fintype (C p)]

private theorem assemble (hk : 2*n < m) (hd : m+1 < 4*n)
    (u v z : Rep p N m n (2*n-2)) (hu : Low u) (hv : Low v) (hz : Low z)
    (hl : letI := addition p N m n (2*n-2) hd
          ∀ i, i ≤ m-2*n → ∀ a : ℤ, ∃ w, cls w = a • ((p^i : ℕ) • cls u) ∧
            ∀ x, dim x.val.1.val < 2*n+i → w.val x = (0,-1))
    (hr : ∀ x, dim x.val.2.val < 2*n → v.val x = (0,-1))
    (hp : letI := addition p N m n (2*n-2) hd
          letI := addition p N (2*n) n (2*n-2) (by omega)
          p • cls u ∈ (res hk.le hd).ker ∧ p • cls v ∈ (res hk.le hd).ker)
    (he : letI := addition p N (2*n) n (2*n-2) (by omega)
          cls (restrict hk.le z) = cls (restrict hk.le u) + cls (restrict hk.le v)) :
    ∃ L : Labels p N m n hd, L.send Z = cls z := by
  let _ := addition p N m n (2*n-2) hd
  let _ := addition p N (2*n) n (2*n-2) (by omega)
  let e := cls z - (cls u + cls v)
  have he' : e ∈ (res hk.le hd).ker := by
    change res hk.le hd (cls z - (cls u + cls v)) = 0
    rw [map_sub, map_add]
    exact sub_eq_zero.mpr he
  refine ⟨⟨send (cls u) (cls v) e, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro w
    let G := LensPiece44.subgroup (s := 2*n-2) hd
      {x : B p N m | LensJoinModel41.ht (raw x) < 2*n}
    have hx : cls u ∈ G := ⟨u, rfl, hu⟩
    have hy : cls v ∈ G := ⟨v, rfl, hv⟩
    have hZ : cls z ∈ G := ⟨z, rfl, hz⟩
    have hE : e ∈ G := G.sub_mem hZ (G.add_mem hx hy)
    exact G.add_mem (G.add_mem (G.zsmul_mem hx w.1) (G.zsmul_mem hy w.2.1))
      (G.zsmul_mem hE w.2.2)
  · intro i hi a
    rw [map_zsmul, map_nsmul, send_X]
    exact hl i hi a
  · exact ⟨v, (send_Y _ _ _).symm, hr⟩
  · intro w hx hy
    apply (LensKernel44.mem_ker_iff_exists hk.le hd (by omega) _).mp
    exact send_mem _ hp.1 hp.2 he' w ((primary_eq_zero_iff p w).mpr ⟨hx,hy⟩)
  · change send (cls u) (cls v) e Z = cls z
    rw [send_Z, add_comm]
    exact sub_add_cancel _ _

/-- The two pure pullbacks prescribe the first two labels. Sending the
third generator to the residual class recovers the given map at Z. -/
theorem labels (hn : 0 < n) (hk : 2*n < m) (hN : m < N) (hd : m+1 < 4*n)
    {f g : LensFactorLift42.X p N m → LensSphere31.E n × ℝ}
    (hf : Good (2*n) f) (hg : Good (2*n) g)
    (z : Rep p N m n (2*n-2)) (hz : Low z)
    (he : letI := addition p N (2*n) n (2*n-2) (by omega)
          cls (restrict hk.le z) =
            cls (restrict hk.le (pull true f (weaken (show 2*n-2 < 2*n by omega) hf))) +
            cls (restrict hk.le (pull false g (weaken (show 2*n-2 < 2*n by omega) hg)))) :
    ∃ L : Labels p N m n hd, L.send Z = cls z := by
  have hs : 2*n-2 < 2*n := by omega
  refine assemble hk hd (pull true f (weaken hs hf)) (pull false g (weaken hs hg))
    z ?_ ?_ hz ?_ ?_ ?_ he
  · exact fun x hx => pull_low true hs hf x ((dim_pr_le true x).trans_lt hx)
  · exact fun x hx => pull_low false hs hg x ((dim_pr_le false x).trans_lt hx)
  · exact LensPure45.powers hn hk hN hd hf true
  · exact pull_low false hs hg
  · exact ⟨LensPure45.ker hn hk hN hd hf true, LensPure45.ker hn hk hN hd hg false⟩

#print axioms labels

end GrossCrossings.Directional.LensLabels45
