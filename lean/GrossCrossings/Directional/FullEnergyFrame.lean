import GrossCrossings.Directional.FullEnergyLattice

/-!
# Geometry of a selected frame

On a fixed nonzero Gram level s and skew z, the plus matrix determines
the entire frame. One of the two columns of s + zJ, or their sum, is a
nonzero lattice vector. Its content divides a fixed nonzero coordinate or
twice the off-diagonal entry and forces z into a single residue class.
-/

namespace GrossCrossings.Directional.FullEnergy
open Finset EnergySelect EnergyPlane

def order (q : Quad) := (volume (plus q)).natAbs

theorem prod_bound {x y T : ℤ} (hx : |x| ≤ T) (hy : |y| ≤ T) :
    |x*y| ≤ T^2 := by
  rw [abs_mul,sq]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem sum_bound {u v x y : ℤ} (hu : |u| ≤ x) (hv : |v| ≤ y) :
    |u+v| ≤ x+y := (abs_add_le _ _).trans (add_le_add hu hv)

private theorem four_bound {x y z t X : ℤ} (hx : |x| ≤ X) (hy : |y| ≤ X)
    (hz : |z| ≤ X) (ht : |t| ≤ X) :
    |x+y-(z+t)| ≤ 4*X := by
  exact (abs_sub _ _).trans ((add_le_add (sum_bound hx hy) (sum_bound hz ht)).trans_eq
    (by ring))

theorem gram_bounds {q : Quad} {V : ℕ} (hq : q ∈ quads V) :
    |(gram q).1| ≤ 4*(V:ℤ)^2 ∧ |(gram q).2.1| ≤ 4*(V:ℤ)^2 ∧
    |(gram q).2.2| ≤ 4*(V:ℤ)^2 := by
  obtain ⟨⟨a,b⟩,c,d⟩ := mem_quads.mp hq
  have hs {x : ℤ} (hx : |x| ≤ (V:ℤ)) : |x^2| ≤ (V:ℤ)^2 := by
    rw [sq]
    exact prod_bound hx hx
  exact ⟨four_bound (hs a.1) (hs b.1) (hs c.1) (hs d.1),
    four_bound (prod_bound a.1 a.2) (prod_bound b.1 b.2) (prod_bound c.1 c.2)
      (prod_bound d.1 d.2),four_bound (hs a.2) (hs b.2) (hs c.2) (hs d.2)⟩

theorem plus_height {q : Quad} {V : ℕ} (hq : q ∈ quads V) :
    height (plus q).1 ≤ ((2*V:ℕ):ℤ) ∧ height (plus q).2 ≤ ((2*V:ℕ):ℤ) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := mem_quads.mp hq
  push_cast
  rw [two_mul]
  exact ⟨max_le (sum_bound a.1 c.1) (sum_bound a.2 c.2),
    max_le (sum_bound b.1 d.1) (sum_bound b.2 d.2)⟩

private theorem volume_bound {W : ℤ} {p : Pair}
    (hp : height p.1 ≤ W ∧ height p.2 ≤ W) :
    |volume p| ≤ 2*W^2 := by
  obtain ⟨a,b⟩ := max_le_iff.mp hp.1
  obtain ⟨c,d⟩ := max_le_iff.mp hp.2
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (prod_bound a d) (prod_bound b c))

theorem det_bounds {q : Quad} {V : ℕ} (hq : q ∈ quads V) :
    order q ≤ 8*V^2 ∧ (discr (gram q) (skewOf q)).natAbs ≤ 64*V^4 := by
  have h₁ := volume_bound (plus_height hq)
  have hh : height (minus q).1 ≤ (V:ℤ)+V ∧ height (minus q).2 ≤ (V:ℤ)+V := by
    obtain ⟨⟨a,b⟩,c,d⟩ := mem_quads.mp hq
    have hd {x y : ℤ} (hx : |x| ≤ (V:ℤ)) (hy : |y| ≤ (V:ℤ)) :
        |x-y| ≤ (V:ℤ)+V := (abs_sub _ _).trans (add_le_add hx hy)
    exact ⟨max_le (hd a.1 c.1) (hd a.2 c.2),max_le (hd b.1 d.1) (hd b.2 d.2)⟩
  have h₂ := volume_bound hh
  push_cast at h₁
  have h₃ : (volume (plus q)).natAbs ≤ 8*V^2 := by
    zify
    linarith only [h₁]
  have h₄ : (volume (minus q)).natAbs ≤ 8*V^2 := by
    zify
    linarith only [h₂]
  rw [← factors,Int.natAbs_mul]
  exact ⟨h₃,(Nat.mul_le_mul h₃ h₄).trans_eq (by ring)⟩

private theorem columns (q : Quad) :
    (plus q).1.1*(minus q).1.1 + (plus q).2.1*(minus q).2.1 = (gram q).1 ∧
    (plus q).1.1*(minus q).1.2 + (plus q).2.1*(minus q).2.2 =
      (gram q).2.1 + skewOf q ∧
    (plus q).1.2*(minus q).1.1 + (plus q).2.2*(minus q).2.1 =
      (gram q).2.1 - skewOf q ∧
    (plus q).1.2*(minus q).1.2 + (plus q).2.2*(minus q).2.2 = (gram q).2.2 :=
  factor q.1.1 q.1.2 q.2.1 q.2.2

private theorem solve {p : Pair} (hp : volume p ≠ 0) {x y z t : ℤ}
    (h₁ : p.1.1*x + p.2.1*y = p.1.1*z + p.2.1*t)
    (h₂ : p.1.2*x + p.2.2*y = p.1.2*z + p.2.2*t) : x=z ∧ y=t := by
  unfold volume area at hp
  constructor
  · apply mul_left_cancel₀ hp
    linear_combination p.2.2*h₁ - p.2.1*h₂
  · apply mul_left_cancel₀ hp
    linear_combination p.1.1*h₂ - p.1.2*h₁

theorem plus_injective {q r : Quad} (hn : 0 < order q) (hg : gram q = gram r)
    (hz : skewOf q = skewOf r) (h : plus q = plus r) : q = r := by
  have hd : volume (plus q) ≠ 0 := Int.natAbs_pos.mp hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := columns q
  have hr := columns r
  rw [← hg,← hz,← h] at hr
  obtain ⟨r₁,r₂,r₃,r₄⟩ := hr
  obtain ⟨x₁,x₂⟩ := solve hd (h₁.trans r₁.symm) (h₃.trans r₃.symm)
  obtain ⟨y₁,y₂⟩ := solve hd (h₂.trans r₂.symm) (h₄.trans r₄.symm)
  have hm : minus q = minus r := Prod.ext (Prod.ext x₁ y₁) (Prod.ext x₂ y₂)
  simp only [plus, minus, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub] at h hm
  ext <;> omega

private theorem prescribed (q : Quad) :
    ((gram q).1, (gram q).2.1-skewOf q) ∈ columnLattice (plus q).1 (plus q).2 ∧
    ((gram q).2.1+skewOf q,(gram q).2.2) ∈ columnLattice (plus q).1 (plus q).2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := columns q
  constructor
  · refine mem_columnLattice.mpr ⟨(minus q).1.1,(minus q).2.1,?_⟩
    rw [← h₁,← h₃]
    ac_rfl
  · refine mem_columnLattice.mpr ⟨(minus q).1.2,(minus q).2.2,?_⟩
    rw [← h₂,← h₄]
    ac_rfl

/-- The vector can be selected globally on a Gram level, as an affine
function of the skew z. No nonvanishing assumption on u is needed. -/
theorem choose_vector {s : Sym} {W : ℤ} (hne : s ≠ 0)
    (hs : |s.1| ≤ W ∧ |s.2.1| ≤ W ∧ |s.2.2| ≤ W) :
    ∃ (c w : ℤ) (v : ℤ → Pt), c ≠ 0 ∧ |c| ≤ 2*W ∧
      (∀ z, (v z).1 ≠ 0 ∨ (v z).2 ≠ 0) ∧
      (∀ q, gram q = s → v (skewOf q) ∈ columnLattice (plus q).1 (plus q).2) ∧
      (∀ z d : ℤ, d ∣ (v z).1 → d ∣ (v z).2 → d ∣ c ∧ d ∣ z-w) := by
  by_cases h₁ : s.1 ≠ 0
  · refine ⟨s.1,s.2.1,fun z => (s.1,s.2.1-z),h₁,?_,fun _ => Or.inl h₁,?_,?_⟩
    · linarith only [hs.1,abs_nonneg s.1]
    · intro q hq
      rw [← hq]
      exact (prescribed q).1
    · intro z d ha hb
      exact ⟨ha,by simpa using dvd_neg.mpr hb⟩
  by_cases h₂ : s.2.2 ≠ 0
  · refine ⟨s.2.2,-s.2.1,fun z => (s.2.1+z,s.2.2),h₂,?_,fun _ => Or.inr h₂,?_,?_⟩
    · linarith only [hs.2.2,abs_nonneg s.2.2]
    · intro q hq
      rw [← hq]
      exact (prescribed q).2
    · intro z d ha hb
      exact ⟨hb,by simpa [add_comm] using ha⟩
  simp only [ne_eq, not_not] at h₁ h₂
  have hn : s.2.1 ≠ 0 := fun h => hne (Prod.ext h₁ (Prod.ext h h₂))
  refine ⟨2*s.2.1,s.2.1,fun z => (s.2.1+z,s.2.1-z),by omega,?_,?_,?_,?_⟩
  · rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hs.2.1 (show (0:ℤ) ≤ 2 by decide)
  · intro z
    dsimp
    omega
  · intro q hq
    have hh := prescribed q
    rw [hq,h₁,h₂] at hh
    simpa using (columnLattice (plus q).1 (plus q).2).add_mem hh.1 hh.2
  · intro z d ha hb
    exact ⟨by simpa [two_mul] using dvd_add ha hb,by simpa using dvd_neg.mpr hb⟩

end GrossCrossings.Directional.FullEnergy
