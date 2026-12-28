import GrossCrossings.Directional.PrimeOrbitGram
import GrossCrossings.Directional.PrimeOrbitAction

/-! # Distinct Gram entries and 24 distinct matrices for every success -/

namespace GrossCrossings.Directional.PrimeOrbit

open CubicBox

noncomputable section

variable {p : ℕ} {h : ℝ} {M G : ZMat}

/-- The determinant identity forces strict positivity in each of the
three Cauchy inequalities. -/
private theorem strict_minor (hs : G.IsSymm) (hd : 0 < G.det)
    (hg : ∀ i, 0 < G i i)
    (hm : ∀ i j, i ≠ j → G i j ^ 2 ≤ G i i * G j j) :
    ∀ i j, i ≠ j → 0 < G i i * G j j - G i j ^ 2 := by
  rw [Matrix.det_fin_three,hs.apply 0 1,hs.apply 0 2,hs.apply 1 2] at hd
  have h01 : 0 < G 0 0 * G 1 1 - G 0 1 ^ 2 := by
    apply pos_of_mul_pos_left _ (sub_nonneg.mpr (hm 0 2 (by decide)))
    linarith only [mul_pos (hg 0) hd,sq_nonneg (G 0 0*G 1 2-G 0 1*G 0 2)]
  have h02 : 0 < G 0 0 * G 2 2 - G 0 2 ^ 2 := by
    apply pos_of_mul_pos_left _ (sub_nonneg.mpr (hm 0 1 (by decide)))
    linarith only [mul_pos (hg 0) hd,sq_nonneg (G 0 0*G 1 2-G 0 1*G 0 2)]
  have h12 : 0 < G 1 1 * G 2 2 - G 1 2 ^ 2 := by
    apply pos_of_mul_pos_left _ (sub_nonneg.mpr (hm 0 1 (by decide)))
    linarith only [mul_pos (hg 1) hd,sq_nonneg (G 1 1*G 0 2-G 0 1*G 1 2)]
  have flip (i j) (hh : 0 < G i i * G j j - G i j ^ 2) :
      0 < G j j * G i i - G j i ^ 2 := by rw [hs.apply i j, mul_comm]; exact hh
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
  · exact h01
  · exact h02
  · exact flip 0 1 h01
  · exact h12
  · exact flip 0 2 h02
  · exact flip 1 2 h12

theorem Window.area (w : Window h p M) (hp : 0 < p) (i j : Fin 3) (hij : i ≠ j) :
    0 < M.adjugate i i * M.adjugate j j - M.adjugate i j ^ 2 ∧
    4*(p:ℤ) ∣ M.adjugate i i * M.adjugate j j - M.adjugate i j ^ 2 := by
  have hd : 0 < M.adjugate.det := by
    rw [Matrix.det_adjugate,w.det]
    positivity
  refine ⟨strict_minor w.sym.adjugate hd w.pos w.minor i j hij, ?_⟩
  have he := Plane.four_mul_dvd_gram M p w.sym w.even w.det
    ((1 : ZMat).col i) ((1 : ZMat).col j)
  unfold Plane.grossForm at he
  simpa only [← triple_entry, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using he

theorem Window.entries (w : Window h p M) (hp : p.Prime) (hp' : 64 ≤ p)
    (h0 : 0 ≤ h) (h1 : 4*h ≤ 1) :
    Function.Injective (fun i => M.adjugate i i) ∧
      ∀ i j, i ≠ j → M.adjugate i j ≠ 0 := by
  refine ReturnDiagonal.entries hp M.adjugate (fun i => ⟨w.pos i,?_⟩) (w.area hp.pos)
  exact_mod_cast (w.upper i).trans_lt (radiusSq_lt hp' h0 h1)

theorem Window.signed (w : Window h p M) (L : Label) : Window h p (signedGram M L) := by
  refine ⟨sym_signed w.sym L, ?_, (det_signed M L).trans w.det, ?_, ?_, ?_⟩
  · intro i
    rw [signedGram_diag]
    exact w.even _
  · intro i
    rw [adj_signed,signedGram_diag]
    exact w.pos _
  · intro i j hij
    rw [adj_signed,signedGram_diag,signedGram_diag,signedGram_apply,mul_pow,mul_pow,
      show sign (L.2 i)^2 = 1 by cases L.2 i <;> norm_num [sign],
      show sign (L.2 j)^2 = 1 by cases L.2 j <;> norm_num [sign],one_mul,mul_one]
    exact w.minor _ _ (L.1.injective.ne hij)
  · intro i
    rw [adj_signed,signedGram_diag]
    exact w.upper _

def copies (M : ZMat) : Finset ZMat :=
  Finset.univ.image (fun K : ReducedLabel => signedGram M (liftLabel K))

theorem copies_eq (M : ZMat) : (copies M : Set ZMat) = signedOrbit M := by
  rw [signedOrbit_reduced,copies,Finset.coe_image,Finset.coe_univ]

theorem copies_mem (w : Window h p M) {A : ZMat} (ha : A ∈ copies M) : Window h p A := by
  obtain ⟨K,_,rfl⟩ := Finset.mem_image.mp ha
  exact w.signed _

theorem Window.copies_card (w : Window h p M) (hp : p.Prime) (hp' : 64 ≤ p)
    (h0 : 0 ≤ h) (h1 : 4*h ≤ 1) : (copies M).card = 24 := by
  obtain ⟨hd,ho⟩ := w.entries hp hp' h0 h1
  rw [copies, Finset.card_image_of_injective _ (reduced_injective hd ho)]
  simp [Fintype.card_perm, Nat.factorial]

theorem orbit_of_shortGross (hp : p.Prime) (hp' : 64 ≤ p)
    (h0 : 0 ≤ h) (h1 : 4*h ≤ 1) (hg : ShortGross h p) :
    ∃ M, Window h p M ∧ (signedOrbit M.adjugate).ncard = 24 ∧
      (copies M).card = 24 ∧ ∀ A ∈ copies M, Window h p A := by
  obtain ⟨M,w⟩ := of_shortGross hp.pos h0 h1 hg
  obtain ⟨hd,ho⟩ := w.entries hp hp' h0 h1
  exact ⟨M,w,signedOrbit_ncard _ hd ho,w.copies_card hp hp' h0 h1,fun _ => copies_mem w⟩

end
end GrossCrossings.Directional.PrimeOrbit
