import GrossCrossings.Directional.AxisCounts
import GrossCrossings.Directional.ExactAxis
import GrossCrossings.Directional.GlueExistence
import GrossCrossings.Directional.LocalSieve

/-!
# Reduction of the limit problem to arithmetic and geometric inputs

The public theorem explicitly assumes the supply of reduced planes, the
interpretation of polar matrices in the race and the geometric description of
one extremal direction. It does not assume either asymptotic conclusion or a
bound for B in any progression. All representation counts use primitive
integer vectors and count both signs.
-/
open Matrix Filter
namespace GrossCrossings.Directional

/-- Even polar matrices, with one of two Sylvester tests for positivity. -/
def Admissible (p : ℕ) (M : Mat) : Prop :=
  M.det = 2*(p : ℤ) ∧ (∃ k a b c x y, M = polar k a b c x y) ∧
    ((0 < M 0 0 ∧ 0 < M.adjugate 2 2) ∨ (0 < M 2 2 ∧ 0 < M.adjugate 0 0))

noncomputable def count (M : Mat) (m : ℤ) : ℕ :=
  {v : ℤ × ℤ × ℤ | sixPrimitive v ∧
    Glue.value M.adjugate v.1 v.2.1 v.2.2 = m}.ncard

/-- Classification input. Two admissible matrices either describe the
same lattice with the same counts or the first has an excess by B. -/
def Covers (p B : ℕ) : Prop :=
  ∀ M N : Mat, Admissible p M → Admissible p N →
    ((∃ Q : Mat, N.adjugate = Qᵀ * M.adjugate * Q) ∧ count M = count N) ∨
    ∃ m : ℤ, 0 < m ∧ m ≤ (B : ℤ) ∧ count N m < count M m

/-- The binary class input for a single prime. -/
def PlaneSupply (p : ℕ) : Prop :=
  ∃ a b c : ℤ, 2*|b| ≤ a ∧ a ≤ c ∧ 192 ≤ a ∧ a*c-b^2 = 24*(p:ℤ) ∧
    ∃ x y : ℤ, binaryNorm a b c x y % 24 = 23

/-- Geometry of a maximizing direction. The symbol condition for small d
can be supplied by local_obstruction. Only a long axis needs the lift data. -/
def ExtremalData (p B : ℕ) [Fact p.Prime] : Prop :=
  ∃ d : ℕ, 0 < d ∧ (d < p → legendreSym p (-(d:ℤ)) ≠ 1) ∧
    (300 ≤ d → ∃ k b W g l t u : ℤ, AxisData p d k b W g l t u ∧
      (d:ℤ) ≤ g ∧ AxisWitness B d k g l t)

theorem via_plane {p B : ℕ} (hp : p.Prime) (supply : PlaneSupply p)
    (covers : Covers p B) : p ≤ 6*B := by
  obtain ⟨a,b,c,hr,hac,ha,hd,rep⟩ := supply
  obtain ⟨N,S,r,hdet,hred⟩ := Glue.rebase hr hac ha hd rep
  have h' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hn := (Glue.reduced_inputs h' hdet hred).2.1
  obtain ⟨h₁,h₅,hniso,he⟩ := Glue.reduced_pair h' hdet hred
  obtain ⟨_,_,e₁,e₅⟩ := Glue.completions hdet
  have a₁ : Admissible p (Glue.one N S r) :=
    ⟨h₁, ⟨6,S,0,N,r,1,rfl⟩,Or.inr ⟨by change (0:ℤ) < 12; decide,
      by rw [show (Glue.one N S r).adjugate 0 0 = Glue.n N from
          congrArg (fun v => v.2.1) e₁]; exact hn⟩⟩
  have a₅ : Admissible p (Glue.five N S r) :=
    ⟨h₅, ⟨6,S+r^2,2*r,N+1,5*r,5,rfl⟩,Or.inr ⟨by change (0:ℤ) < 12; decide,
      by rw [show (Glue.five N S r).adjugate 0 0 = Glue.n N from
          congrArg (fun v => v.2.1) e₅]; exact hn⟩⟩
  rcases covers _ _ a₁ a₅ with h | ⟨m,_,hm,hc⟩
  · exact (hniso h.1).elim
  · by_contra! bad
    have eq : count (Glue.one N S r) m = count (Glue.five N S r) m := by
      unfold count
      congr 1
      ext v
      exact and_congr_right (fun _ => he m (by omega) _ _ _)
    exact (ne_of_lt hc) eq.symm

private def axis (b w c : ℤ) := polar c 6 w b 0 1

private theorem axis_valid {p D b w c : ℤ} (hd : 0 < D)
    (h : D = 24*b-w^2) (hp : p = D*c-6) (hn : 0 ≤ p) :
    Admissible p.toNat (axis b w c) := by
  refine ⟨?_,⟨c,6,w,b,0,1,rfl⟩, Or.inl ⟨by change (0:ℤ) < 12; decide, ?_⟩⟩
  · rw [Int.toNat_of_nonneg hn]
    simp only [axis, polar, Matrix.det_fin_three, Matrix.cons_val,
      Matrix.of_apply, hp, h]
    ring
  · simp only [axis, polar, Matrix.adjugate_fin_three, Matrix.cons_val, Matrix.of_apply]
    linarith

private theorem axis_counts {D b w : ℤ} (c : ℤ) (h : D = 24*b-w^2) :
    count (axis b w c) = sixCount D b w c := by
  have val (x y z : ℤ) : Glue.value (axis b w c).adjugate x y z =
      sixNorm D b w c 1 x y z := by
    simp only [Glue.value, axis, polar, Matrix.adjugate_fin_three, Matrix.cons_val,
      Matrix.of_apply, sixNorm, h]
    ring
  funext m
  simp only [count, sixCount, sixShell, val]

theorem via_six {p B D : ℕ} (hp : p.Prime) (hD : AxisPrime D) (hc : SieveClass D p)
    (hsize : 10*D^3 ≤ p) (covers : Covers p B) :
    (D+25)*p+150 ≤ 6*D*B := by
  obtain ⟨_,hbig,hr⟩ := hD
  obtain ⟨c, hc'⟩ := Nat.dvd_of_mod_eq_zero hc.2.1
  let b : ℤ := ((D:ℤ)+1)/24
  have hd : (D:ℤ) = 24*b-1 := by unfold b; omega
  have hp' : (p:ℤ) = D*(c:ℤ)-6 := by
    have he : (p:ℤ)+6 = (D:ℤ)*(c:ℤ) := by exact_mod_cast hc'
    linarith
  have hl : (D:ℤ)^2 < 16*(p:ℤ) := by
    have hd' : (1:ℤ) ≤ D := by omega
    have he : 10*(D:ℤ)^3 ≤ p := by exact_mod_cast hsize
    nlinarith [mul_le_mul_of_nonneg_left hd' (sq_nonneg (D:ℤ))]
  have h₁ : (D:ℤ) = 24*b - 1^2 := by linarith
  have h₅ : (D:ℤ) = 24*(b+1)-5^2 := by linarith
  have a₁ := axis_valid (by omega) h₁ hp' (by omega)
  have a₅ := axis_valid (by omega) h₅ hp' (by omega)
  rw [Int.toNat_natCast] at a₁ a₅
  have least := (six_first_positive hp (by omega) hd hp' hl).1
  have hle : 4*(b+1)*(c:ℤ)-1 ≤ B := by
    rcases covers _ _ a₅ a₁ with h | ⟨m,hm,hB,he⟩
    · have eq := h.2
      rw [axis_counts c h₅,axis_counts c h₁] at eq
      exact ((ne_of_lt least.1.2) (congrFun eq.symm _)).elim
    · rw [axis_counts c h₅, axis_counts c h₁] at he
      exact (least.2 (show 0 < m ∧ _ from ⟨hm,he⟩)).trans hB
  have hle' := mul_le_mul_of_nonneg_left hle (show 0 ≤ 6*(D:ℤ) by omega)
  have hi : ((D:ℤ)+25)*p+150 ≤ 6*(D:ℤ)*B := by
    rw [hp']
    rw [hd] at hle' ⊢
    linarith only [hle']
  exact_mod_cast hi

theorem via_extremal {p B D : ℕ} [Fact p.Prime] (hD : AxisPrime D)
    (hc : SieveClass D p) (hsize : 10*D^3 ≤ p) (ext : ExtremalData p B) :
    6*D*B ≤ (D+25)*p+150 := by
  have hD' : 300 < D := hD.2.1
  have hsize' : 10*(D:ℤ)^3 ≤ p := by exact_mod_cast hsize
  have hlt : 2*D < p := by
    have hd' : (1:ℤ) ≤ D := by omega
    have hle : (D:ℤ) ≤ (D:ℤ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hd' (sq_nonneg (D:ℤ))]
  obtain ⟨d,hd,hlocal,hlong⟩ := ext
  have hm : d = D ∨ 2*D ≤ d := by
    rcases lt_or_ge d (2*D) with h | h
    · exact Or.inl (isolate_axis hc.1 hc.2.2 hd h (hlocal (by omega)))
    exact Or.inr h
  obtain ⟨k,b,W,g,l,t,u,a,hg,hw⟩ := hlong (by omega)
  have hmod : (D:ℤ) ∣ (p:ℤ)+6 := by exact_mod_cast Nat.dvd_of_mod_eq_zero hc.2.1
  have he := exact_axis_bound hD hmod a (by omega)
    (a.dilution hg (by omega) hsize') hw
  exact_mod_cast he

/-- Exact first-excess maximum in each specified progression, given the
realization and extremal data. -/
theorem progression_value {p B D : ℕ} [Fact p.Prime] (hD : AxisPrime D)
    (hc : SieveClass D p) (hsize : 10*D^3 ≤ p)
    (covers : Covers p B) (ext : ExtremalData p B) :
    6*D*B = (D+25)*p+150 :=
  le_antisymm (via_extremal hD hc hsize ext)
    (via_six (Fact.out : p.Prime) hD hc hsize covers)

/-- The two geometric inputs and the class-number input appear explicitly.
No assertion that Lean constructs the maximal-order types is made here. -/
theorem limits_of_geometry {B : ℕ → ℕ}
    (classes : ∃ P, ∀ p ≥ P, Nat.Prime p → PlaneSupply p)
    (geometry : ∃ P, ∀ p ≥ P, ∀ [Fact (Nat.Prime p)], Covers p (B p) ∧ ExtremalData p (B p)) :
    liminf (primeRatio B) throughPrimes = 1/6 ∧
    Set.Infinite {x | (1/6 : ℝ) < x ∧ MapClusterPt x throughPrimes (primeRatio B)} := by
  obtain ⟨P,hP⟩ := classes
  obtain ⟨N,hN⟩ := geometry
  apply limits_of_bands
  · refine ⟨max N P,?_⟩
    intro p hp hp'
    let : Fact p.Prime := ⟨hp'⟩
    exact via_plane hp' (hP p (by omega) hp') (hN p (by omega)).1
  · intro D hd
    refine ⟨150,max N (10*D^3),?_⟩
    intro p hp hp' hc
    let : Fact p.Prime := ⟨hp'⟩
    obtain ⟨cov,ex⟩ := hN p (by omega)
    have he := progression_value hd hc (by omega) cov ex
    omega

end GrossCrossings.Directional
