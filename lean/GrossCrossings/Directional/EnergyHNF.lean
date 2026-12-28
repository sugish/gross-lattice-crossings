import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting index-n lattices containing a prescribed axial vector

After the Smith coordinate change in dual-energy-v21, the prescribed
vector is (c,0). All lattices here are actual additive subgroups of ℤ².
-/

namespace GrossCrossings.Directional.EnergyHNF

open Finset

abbrev Plane := ℤ × ℤ
abbrev Lattice := AddSubgroup Plane

/-- The lattice with columns (d,0) and (b,q). -/
def triangle (d q b : ℕ) : Lattice where
  carrier := {v | ∃ s t : ℤ, v = (s*d+t*b,t*q)}
  zero_mem' := ⟨0,0,by ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨s,t,rfl⟩ ⟨s',t',rfl⟩
    refine ⟨s+s',t+t',?_⟩
    ext <;> simp <;> ring
  neg_mem' := by
    rintro _ ⟨s,t,rfl⟩
    refine ⟨-s,-t,?_⟩
    ext <;> simp
    ring

theorem mem_triangle {v : Plane} {d q b : ℕ} :
    v ∈ triangle d q b ↔ ∃ s t : ℤ, v = (s*d+t*b,t*q) := Iff.rfl

private theorem subtract (L : Lattice) {x y z w : ℤ} (hx : (x,y) ∈ L)
    (hz : (z,w) ∈ L) (t : ℤ) : (x-t*z,y-t*w) ∈ L := by
  simpa using L.sub_mem hx (L.zsmul_mem hz t)

private theorem least_step (P : ℤ → Prop) (hp : ∃ n : ℕ, 0 < n ∧ P n)
    (hs : ∀ x y, P x → P y → ∀ t : ℤ, P (x-t*y)) :
    ∃ d : ℕ, 0 < d ∧ P d ∧ ∀ x, P x → (d:ℤ) ∣ x := by
  classical
  let d := Nat.find hp
  obtain ⟨hd,hpd⟩ := Nat.find_spec hp
  change 0 < d at hd
  change P (d:ℤ) at hpd
  refine ⟨d,hd,hpd,?_⟩
  intro x hx
  have h₀ := Int.emod_nonneg x (show (d:ℤ) ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos x (show (0:ℤ) < d by omega)
  have hr : P (x % d) := by
    rw [show x%(d:ℤ) = x - (x/d)*d by linarith only [Int.ediv_mul_add_emod x (d:ℤ)]]
    exact hs _ _ hx hpd _
  have he : x % (d:ℤ) = 0 := by
    by_contra hn
    have hm : d ≤ (x%(d:ℤ)).toNat := Nat.find_min' hp ⟨by omega,by
      rw [Int.toNat_of_nonneg h₀]
      exact hr⟩
    omega
  exact ⟨x/d,by linarith only [he,Int.emod_add_mul_ediv x (d:ℤ)]⟩

/-- Construct the triangular basis from a finite-index subgroup by two
least positive steps. -/
theorem exists_triangle {L : Lattice} (hi : 0 < L.index) :
    ∃ d q b : ℕ, 0 < d ∧ 0 < q ∧ b < d ∧ L = triangle d q b := by
  have h₁ : ((L.index:ℤ),0) ∈ L := by
    simpa using L.nsmul_index_mem ((1,0) : Plane)
  have h₂ : ((0:ℤ),(L.index:ℤ)) ∈ L := by
    simpa using L.nsmul_index_mem ((0,1) : Plane)
  obtain ⟨d,hd,hdL,hdv⟩ := least_step (fun x => (x,0) ∈ L)
    ⟨_,hi,h₁⟩ (by
      intro x y hx hy t
      simpa using subtract L hx hy t)
  obtain ⟨q,hq,⟨w,hw⟩,hqv⟩ := least_step (fun y => ∃ x : ℤ, (x,y) ∈ L)
    ⟨_,hi,_,h₂⟩ (by
      rintro _ _ ⟨x,hx⟩ ⟨y,hy⟩ t
      exact ⟨_,subtract L hx hy t⟩)
  let b := (w%(d:ℤ)).toNat
  have hb₀ := Int.emod_nonneg w (show (d:ℤ) ≠ 0 by omega)
  have hb₁ := Int.emod_lt_of_pos w (show (0:ℤ) < d by omega)
  have hbL : ((b:ℤ),(q:ℤ)) ∈ L := by
    have h := subtract L hw hdL (w/d)
    have he : (b:ℤ) = w - w/d*d := by
      unfold b
      rw [Int.toNat_of_nonneg hb₀]
      linarith only [Int.ediv_mul_add_emod w (d:ℤ)]
    simpa [he] using h
  refine ⟨d,q,b,hd,hq,by unfold b; omega,?_⟩
  ext v
  rw [mem_triangle]
  constructor
  · rcases v with ⟨x,y⟩
    intro hxy
    obtain ⟨t,ht⟩ := hqv y ⟨x,hxy⟩
    have h : (x-t*b,0) ∈ L := by simpa [ht,mul_comm] using subtract L hxy hbL t
    obtain ⟨s,hs⟩ := hdv _ h
    refine ⟨s,t,Prod.ext ?_ ?_⟩
    · change x = s*d+t*b
      linarith only [hs]
    · exact ht.trans (mul_comm ..)
  · rintro ⟨s,t,rfl⟩
    simpa using L.add_mem (L.zsmul_mem hdL s) (L.zsmul_mem hbL t)

/-- Membership on the horizontal axis gives exactly divisibility by d. -/
theorem axial_iff {d q b c : ℕ} (hq : 0 < q) :
    ((c:ℤ),0) ∈ triangle d q b ↔ d ∣ c := by
  rw [mem_triangle]
  constructor
  · rintro ⟨s,t,he⟩
    simp only [Prod.mk.injEq] at he
    have ht := (mul_eq_zero.mp he.2.symm).resolve_right (by omega)
    exact Int.natCast_dvd_natCast.mp ⟨s,by simpa [ht,mul_comm] using he.1⟩
  · intro h
    obtain ⟨s,hs⟩ := Int.natCast_dvd_natCast.mpr h
    exact ⟨s,0,by simp [hs,mul_comm]⟩

/-- The d by q half-open rectangle gives one representative of every coset. -/
theorem index_triangle {d q : ℕ} (hd : 0 < d) (hq : 0 < q) (b : ℕ) :
    (triangle d q b).index = d*q := by
  let L := triangle d q b
  let f (p : Fin d × Fin q) :=
    QuotientAddGroup.mk' L ((p.1.val:ℤ),(p.2.val:ℤ))
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ he
    simp only [f,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq,L,mem_triangle] at he
    obtain ⟨s,t,hs⟩ := he
    have h₁ : -(x.val:ℤ)+x'.val=s*d+t*b := congrArg Prod.fst hs
    have h₂ : -(y.val:ℤ)+y'.val=t*q := congrArg Prod.snd hs
    have ht : t = 0 := by
      have hm : ((y'.val:ℤ) % (q:ℤ)) = (y.val:ℤ) % (q:ℤ) := by
        change (y'.val:ℤ) ≡ (y.val:ℤ) [ZMOD (q:ℤ)]
        exact Int.modEq_iff_dvd.mpr ⟨-t,by linarith only [h₂]⟩
      rw [Int.emod_eq_of_lt (by omega) (by omega),
          Int.emod_eq_of_lt (by omega) (by omega)] at hm
      apply (mul_eq_zero.mp (show t*(q:ℤ) = 0 by omega)).resolve_right
      omega
    have hm : ((x'.val:ℤ) % (d:ℤ)) = (x.val:ℤ) % (d:ℤ) := by
      change (x'.val:ℤ) ≡ (x.val:ℤ) [ZMOD (d:ℤ)]
      rw [ht,zero_mul,add_zero] at h₁
      exact Int.modEq_iff_dvd.mpr ⟨-s,by linarith only [h₁]⟩
    rw [Int.emod_eq_of_lt (by omega) (by omega),
        Int.emod_eq_of_lt (by omega) (by omega)] at hm
    rw [ht,zero_mul] at h₂
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have hs : Function.Surjective f := by
    intro p
    obtain ⟨⟨x,y⟩,rfl⟩ := QuotientAddGroup.mk'_surjective L p
    let t := y / (q:ℤ)
    let r := x - t*b
    have hq₀ := Int.emod_nonneg y (show (q:ℤ) ≠ 0 by omega)
    have hq₁ := Int.emod_lt_of_pos y (show (0:ℤ) < q by omega)
    have hd₀ := Int.emod_nonneg r (show (d:ℤ) ≠ 0 by omega)
    have hd₁ := Int.emod_lt_of_pos r (show (0:ℤ) < d by omega)
    refine ⟨(⟨(r%d).toNat,by omega⟩,⟨(y%q).toNat,by omega⟩),?_⟩
    simp only [f,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq,L,mem_triangle,
      Int.toNat_of_nonneg hd₀,Int.toNat_of_nonneg hq₀]
    refine ⟨r/d,t,Prod.ext ?_ ?_⟩
    · change -(r%(d:ℤ))+x = r/d*d+t*b
      linarith only [Int.ediv_mul_add_emod r (d:ℤ),show r=x-t*b from rfl]
    · change -(y%(q:ℤ))+y = y/q*q
      linarith only [Int.ediv_mul_add_emod y (q:ℤ)]
  rw [AddSubgroup.index_eq_card,← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),
    Nat.card_prod,Nat.card_fin,Nat.card_fin]

/-- A finite enumeration. The outer parameter is a positive divisor
of gcd(n,c) and the inner parameter runs over a complete residue system. -/
noncomputable def candidates (n c : ℕ) : Finset Lattice := by
  classical
  exact (n.gcd c).divisors.biUnion fun d =>
    (range d).image (triangle d (n/d))

theorem mem_candidates {L : Lattice} {n c : ℕ} (hn : 0 < n) :
    L ∈ candidates n c ↔ L.index = n ∧ ((c:ℤ),0) ∈ L := by
  classical
  have hg : 0 < n.gcd c := Nat.gcd_pos_of_pos_left c hn
  unfold candidates
  constructor
  · intro h
    obtain ⟨d,hd,hb⟩ := mem_biUnion.mp h
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    obtain ⟨hdn,hdc⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd).1
    have hq : 0 < n/d := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hdn) hn
    exact ⟨(index_triangle (Nat.pos_of_mem_divisors hd) hq b).trans
      (Nat.mul_div_cancel' hdn), (axial_iff hq).mpr hdc⟩
  · rintro ⟨hi,hc⟩
    obtain ⟨d,q,b,hd,hq,hb,rfl⟩ := exists_triangle (hi.symm ▸ hn)
    have he : n = d*q := hi.symm.trans (index_triangle hd hq b)
    have hdn : d ∣ n := ⟨q,he⟩
    have hdc := (axial_iff hq).mp hc
    refine mem_biUnion.mpr ⟨d,Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hdn hdc,hg.ne'⟩,
      mem_image.mpr ⟨b,mem_range.mpr hb,?_⟩⟩
    rw [he,Nat.mul_div_cancel_left _ hd]

theorem card_candidates_sum (n c : ℕ) :
    (candidates n c).card ≤ ∑ d ∈ (n.gcd c).divisors, d := by
  classical
  unfold candidates
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro d _
  exact card_image_le.trans (card_range d).le

/-- The divisor sum is bounded by gcd(n,c) times the divisor count of n. -/
theorem card_candidates (n c : ℕ) (hn : 0 < n) :
    (candidates n c).card ≤ n.gcd c * n.divisors.card := by
  have hg : 0 < n.gcd c := Nat.gcd_pos_of_pos_left c hn
  have hs : (n.gcd c).divisors ⊆ n.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_left n c),hn.ne'⟩
  apply (card_candidates_sum n c).trans
  calc
    _ ≤ ∑ _d ∈ (n.gcd c).divisors, n.gcd c := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd hg (Nat.mem_divisors.mp hd).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
      exact Nat.mul_le_mul_left _ (card_le_card hs)

/-- Any set of post-Smith lattices satisfying the two necessary conditions
is finite, with no assumption that the original columns span the plane. -/
theorem relative_index_count (S : Set Lattice) {n c : ℕ} (hn : 0 < n)
    (hS : ∀ L ∈ S, L.index = n ∧ ((c:ℤ),0) ∈ L) :
    S.Finite ∧ S.ncard ≤ n.gcd c * n.divisors.card := by
  have hs : S ⊆ (candidates n c : Set Lattice) := fun L hL =>
    (mem_candidates hn).mpr (hS L hL)
  refine ⟨(candidates n c).finite_toSet.subset hs, ?_⟩
  have h := Set.ncard_le_ncard hs
  rw [Set.ncard_coe_finset] at h
  exact h.trans (card_candidates n c hn)

end GrossCrossings.Directional.EnergyHNF
