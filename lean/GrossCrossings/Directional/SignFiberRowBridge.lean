import GrossCrossings.Directional.SignFiberAverageRows
import GrossCrossings.Directional.SignFiberKernelTail
import GrossCrossings.Directional.SignFiberGeneralAssembly

/-!
# From conditional row integrals to both moment estimates

The row experiment runs on the finite type of selected indices. Transport
its inequalities back to subsets of the ambient index set before applying
the product bounds. Both the cutoff and the total use the same threshold.
-/

namespace GrossCrossings.Directional.SignFiberRowBridge

open Filter Finset Real MeasureTheory SignFiberAssembly SignFiberAssemblyRate
  SignFiberShape SignFiberFormula SignFiberClipped SignFiberAverageRows
  SignFiberGeneral SignFiberKernelTail

noncomputable section
variable {ι : Type*} [DecidableEq ι]

def pull (I : Finset ι) (f : Finset ι → ℝ) (J : Finset ↥I) : ℝ :=
  f (J.image Subtype.val)

/-- Restricting to the selected finite type does not discard any subset. -/
theorem lift {I : Finset ι} {X : Data ι} {G : ℝ} {r d : ℕ}
    (h : Conditional (univ : Finset ↥I) r d G
      ⟨pull I X.single, X.ordinary, X.residual, X.central, X.few, X.many⟩) :
    Conditional I r d G X := by
  have hsub (J : Finset ι) (hJ : J ∈ I.powerset) :
      ∃ L : Finset ↥I, L.image Subtype.val = J ∧ L.card = J.card := by
    let L := J.subtype (· ∈ I)
    have he : L.image Subtype.val = J := by
      ext i
      rw [mem_image]
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact mem_subtype.mp hx
      · intro hi
        exact ⟨⟨i, mem_powerset.mp hJ hi⟩, mem_subtype.mpr hi, rfl⟩
    exact ⟨L, he, (card_image_of_injective L Subtype.val_injective).symm.trans (congrArg _ he)⟩
  have hi : (univ : Finset ↥I).card = I.card := by simp
  refine ⟨h.central_nonneg, h.few_nonneg, h.many_nonneg, ?_, ?_, ?_⟩
  · intro J hJ hj hk
    obtain ⟨L,he,hc⟩ := hsub J hJ
    simpa only [pull, he, M, hi, hc] using h.middle L (mem_powerset.mpr (subset_univ _))
      (by rwa [hc]) (by rwa [hi,hc])
  · intro J hJ hj
    obtain ⟨L,he,hc⟩ := hsub J hJ
    simpa only [pull, he, M, hi, hc] using h.left L (mem_powerset.mpr (subset_univ _))
      (by rwa [hc])
  · intro J hJ hk
    obtain ⟨L,he,hc⟩ := hsub J hJ
    simpa only [pull, he, hi, hc] using h.right L (mem_powerset.mpr (subset_univ _))
      (by rwa [hi,hc])

variable {γ δ : ℝ}

/-- Parameters can be chosen smaller than those supplied by the product estimates. -/
structure Setup (L : Rates γ) (δ : ℝ) where
  b : ℝ
  pos : 0 < b
  small : b ≤ 1/2
  within : b ≤ δ
  gain : L.c₂ = b/128
  height : 0 < L.ε
  slack : 10 + 4*A ≤ L.C

/-- The ordinary region and the residual term are separate inputs. -/
structure Outside (L : Rates γ) (m base : ℝ) (o z : ℝ) : Prop where
  ordinary : |o - base| ≤ L.C * exp (-L.ordinary * m)
  residual : |z| ≤ L.C * exp (-L.residual * m)

def piece (L : Rates γ) (m : ℕ) (f : Finset ι → ℝ) (o z l : ℝ) : Data ι :=
  ⟨f,o,z,(10+l)*exp ((3*L.ε-L.c₂)*m),2*exp (3*L.ε*m),exp (2*L.ε*m)⟩

omit [DecidableEq ι] in
theorem costs {L : Rates γ} (S : Setup L δ) {m : ℕ} {f : Finset ι → ℝ}
    {B o z l : ℝ} (hl : l ≤ 4*A) (h : Outside L m B o z) :
    Costs L m B (piece L m f o z l) := by
  have hC := S.slack
  have ha := A_pos
  refine ⟨h.ordinary,h.residual,?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith : 10+l ≤ L.C) (exp_pos _).le
  · exact mul_le_mul_of_nonneg_right (by linarith : 2 ≤ L.C) (exp_pos _).le
  · exact le_mul_of_one_le_left (exp_pos _).le (by linarith : 1 ≤ L.C)

/-- The error fields play no role in the moment identities. -/
structure Part (ι : Type*) where
  f : Finset ι → ℝ
  o : ℝ
  z : ℝ

def Part.read (P : Part ι) (I : Finset ι) (α : ι → ℝ) : ℝ :=
  value I α ⟨P.f,P.o,P.z,0,0,0⟩

def Part.term (P : Part ι) (L : Rates γ) (m : ℕ) (l : ℝ) :=
  piece L m P.f P.o P.z l

/-- Exact row identities and the two complementary estimates. In particular,
no middle, left, right or infinite-kernel error is assumed. -/
structure Inputs {L : Rates γ} (S : Setup L δ) (I : Finset ι) (r d : ℕ)
    (a : ℝ) (P Q : Part ι) : Prop where
  hr : 0 < r
  hrm : r ≤ I.card
  lower : (d : ℝ) < S.b*I.card
  upper : S.b*I.card ≤ (d : ℝ)+1
  restricted : Outside L I.card 0 P.o P.z
  total : Outside L I.card 1 Q.o Q.z
  model : ∃ (N : ↥I → ℕ) (u : ℝ), (∀ i, 3 ≤ N i) ∧
    Pairwise (fun i j => (N i).Coprime (N j)) ∧ 0 < u ∧ u^2 = 1/(π*M I) ∧
    a ≤ exp (L.ε * I.card) ∧ u^2 * exp (L.ε * I.card) ≤ 1/2 ∧
    Realizes N u a r (pull I P.f) ∧
    Realizes N u (exp (L.ε * I.card)) r (pull I Q.f)

theorem rows {L : Rates γ} (S : Setup L δ) {I : ℕ → Finset ℕ} {r : ℕ → ℕ}
    (hm : Tendsto (fun i => (I i).card) atTop atTop) (hr : Tendsto r atTop atTop)
    {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ i in atTop, ∀ (d : ℕ) (P Q : Part ℕ), Inputs S (I i) (r i) d a P Q →
    Rows L (I i) (r i) d δ a (P.term L (I i).card 0) (Q.term L (I i).card (4*A)) := by
  filter_upwards [hm.eventually (assemble.{0} S.pos S.small L.ε_nonneg),
    eventually_geometry S.height hm hr (L.c₂-3*L.ε)] with i h ht
  intro d P Q H
  obtain ⟨N,u,hN,hcop,hu,hu2,ha',hh,hp,hq⟩ := H.model
  have hc : (univ : Finset ↥(I i)).card = (I i).card := by simp
  have hu' : u^2 = (1:ℝ)/(π*M (univ : Finset ↥(I i))) := by simpa only [M,hc] using hu2
  have he := h _ N hc hN hcop _ _ H.hr H.hrm H.lower H.upper
  have hcut := he 1 u a (by norm_num) (by norm_num) hu hu' ha ha'
    ((mul_le_mul_of_nonneg_left ha' (sq_nonneg u)).trans hh) _ P.o P.z hp
  have hfull := he 1 u _ (by norm_num) (by norm_num) hu hu' (exp_pos _).le
    le_rfl hh _ Q.o Q.z hq
  refine ⟨H.lower.trans_le (mul_le_mul_of_nonneg_right S.within (by positivity)),?_,?_,
    costs S (by have := A_pos; positivity) H.restricted, costs S le_rfl H.total⟩
  · apply lift
    simpa only [Part.term, piece, data, S.gain, add_zero, A, one_pow, mul_one] using hcut
  · have hq' : Conditional (I i) (r i) d (A*K (r i) (exp (L.ε*(I i).card)))
        (Q.term L (I i).card 0) := by
      apply lift
      simpa only [Part.term, piece, data, S.gain, add_zero, A, one_pow, mul_one] using hfull
    have hx : -(L.c₂-3*L.ε) = 3*L.ε-L.c₂ := by ring
    simpa only [Part.term,piece,hx,add_zero,add_mul] using restore ht hq'

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
  {ν : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → ℕ} {Z : ∀ i, Ω i → ℝ}
  {p k r : ℕ → ℕ} {v : ℝ}

/-- What remains to be supplied for a selected list at each fixed cutoff. -/
def Observation (ν : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℕ) (Z : ∀ i, Ω i → ℝ)
    (p k r : ℕ → ℕ) (δ γ : ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∃ (L : Rates γ) (S : Setup L δ) (D : ℕ → ℕ) (P Q : ℕ → Part ℕ),
    ∀ᶠ i in atTop,
      Inputs S (range (k i)) (r i) (D i) a (P i) (Q i) ∧
      SignFiberGridMoment.truncated (ν i) (X i) (Z i) (r i) a =
        (P i).read (range (k i)) (selected p i) ∧
      SignFiberGridMoment.total (ν i) (X i) (r i) =
        (Q i).read (range (k i)) (selected p i)

theorem selected_rows (hk : Tendsto k atTop atTop) (hr : Tendsto r atTop atTop)
    (h : Observation ν X Z p k r δ γ) : SelectedRows ν X Z p k r δ γ := by
  intro a ha
  obtain ⟨L,S,D,P,Q,he⟩ := h a ha
  refine ⟨L,D,fun i => (P i).term L (range (k i)).card 0,
    fun i => (Q i).term L (range (k i)).card (4*A), ?_⟩
  have ht : Tendsto (fun i => (range (k i)).card) atTop atTop := by simpa only [card_range] using hk
  filter_upwards [rows (I := fun i => range (k i)) S ht hr ha,he] with i hi hi'
  exact ⟨hi _ _ _ hi'.1,hi'.2⟩

/-- No single-fiber error assumption remains. The inputs explicitly retain
the empirical identities and the non-single-fiber error bounds. -/
theorem moments (hk : Tendsto k atTop atTop) (hr : Tendsto r atTop atTop)
    (hw : Weights (fun i => range (k i)) (selected p) r δ γ v)
    (h : Observation ν X Z p k r δ γ) :
    SignFiberGridMoment.MomentEstimates ν X Z r
      (fun i => SignFiberCrossing.T p (2^(r i-1)) (k i)) :=
  moments_of_selected hk hr hw (selected_rows hk hr h)

end
end GrossCrossings.Directional.SignFiberRowBridge
