import GrossCrossings.Ambient
import GrossCrossings.OrderShells
import GrossCrossings.PrimitiveContent

/-! Reduced-norm representation counts and primitive points of embedded Gross lattices. -/

namespace GrossCrossings.GrossShells

open Ambient

/-- The Gross lattice of an embedded order, defined by quaternion conjugation. -/
def lattice {p : ℤ} (O : Subring (AlgebraAt p)) : Set (AlgebraAt p) :=
  (fun a => a - star a) '' (O : Set (AlgebraAt p))

/-- Primitivity in the Gross lattice itself. -/
def primitive {p : ℤ} (O : Subring (AlgebraAt p)) (q : AlgebraAt p) : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ v ∈ lattice O, q ≠ (m : ℚ) • v

/-- The signed vectors of norm n, with an optional primitive restriction. -/
noncomputable def count {p : ℤ} (O : Subring (AlgebraAt p)) (flag : Bool) (n : ℤ) : ℕ :=
  {q | q ∈ lattice O ∧ (q * star q).re = (n : ℚ) ∧ (flag = true → primitive O q)}.ncard

private theorem embed_project (p u v : ℤ) (a : Orders.Elem) :
    embed p u v (Orders.project u v a) = embed p u v a - star (embed p u v a) := by
  have h : Orders.project u v a = Orders.add a (Orders.scale (-1) (Orders.conj u v a)) := by
    apply Orders.Elem.ext <;>
      simp [Orders.project, Orders.add, Orders.scale, Orders.scalar, Orders.trace, Orders.conj] <;> ring
  rw [h, embed_add, embed_scale, embed_conj]
  simp [sub_eq_add_neg]

private def point (p : ℤ) (f : Family) (k : ℤ) (t : OrderShells.Triple) : AlgebraAt p :=
  embed p f.u f.v (OrderShells.point f k t)

private theorem point_inj (p : ℤ) (f : Family) (k : ℤ) : Function.Injective (point p f k) :=
  (embed_injective p f.u f.v).comp (OrderShells.point_injective f k)

private theorem mem_iff {p : ℤ} (f : Family) (k : ℤ) (hf : f.p k = p) (q : AlgebraAt p) :
    q ∈ lattice (familyOrder f k hf) ↔ ∃ t, point p f k t = q := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨e,rfl⟩ := (mem_familyOrder_iff f k hf a).mp ha
    refine ⟨(e.i,e.j,e.k), ?_⟩
    dsimp only
    rw [← embed_project, Orders.project_eq]
    rfl
  · rintro ⟨⟨x,y,z⟩,rfl⟩
    let e : Orders.Elem := ⟨0,x,y,z⟩
    refine ⟨embed p f.u f.v e, (mem_familyOrder_iff ..).mpr ⟨e,rfl⟩, ?_⟩
    dsimp only
    rw [← embed_project, Orders.project_eq]
    rfl

private theorem point_norm {p : ℤ} (f : Family) (k : ℤ) (hf : f.p k = p) (t : OrderShells.Triple) :
    (point p f k t * star (point p f k t)).re = (f.norm k t.1 t.2.1 t.2.2 : ℚ) := by
  rw [point, embed_norm ((Orders.family_redDisc f k).trans hf), OrderShells.point_norm]

private theorem point_scale (p : ℤ) (f : Family) (k m x y z : ℤ) :
    point p f k (m*x,m*y,m*z) = (m : ℚ) • point p f k (x,y,z) := by
  unfold point
  rw [← embed_scale]
  congr 1
  apply Orders.Elem.ext <;> simp [OrderShells.point, Orders.grossPoint, Orders.scale] <;> ring

private theorem primitive_iff {p : ℤ} (f : Family) (k : ℤ) (hf : f.p k = p)
    (x y z : ℤ) :
    primitive (familyOrder f k hf) (point p f k (x,y,z)) ↔ Family.accepted true x y z := by
  rw [PrimitiveContent.accepted_iff]
  constructor
  · intro h m hm
    rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
    exact h m hm (point p f k (a,b,c)) ((mem_iff ..).mpr ⟨_,rfl⟩)
      (by simpa using point_scale p f k (m : ℤ) a b c)
  · intro h m hm v hv he
    obtain ⟨⟨a,b,c⟩,rfl⟩ := (mem_iff ..).mp hv
    have hs := point_scale p f k (m : ℤ) a b c
    push_cast at hs
    have hc := point_inj p f k (he.trans hs.symm)
    simp only [Prod.mk.injEq] at hc
    obtain ⟨hx,hy,hz⟩ := hc
    exact h m hm ⟨⟨a,hx⟩,⟨b,hy⟩,⟨c,hz⟩⟩

/-- For both flags the coordinate count is the intrinsic count on the embedded order. -/
theorem count_familyOrder {p : ℤ} (f : Family) (k : ℤ) (hf : f.p k = p)
    (flag : Bool) (n : ℤ) :
    count (familyOrder f k hf) flag n = f.repCount k flag n := by
  let O := familyOrder f k hf
  let S : Set OrderShells.Triple := {t | f.norm k t.1 t.2.1 t.2.2 = n ∧
    Family.accepted flag t.1 t.2.1 t.2.2}
  have hp (x y z : ℤ) : (flag = true → primitive O (point p f k (x,y,z))) ↔
      Family.accepted flag x y z := by
    cases flag <;> simp [Family.accepted, O, primitive_iff f k hf]
  have he : {q | q ∈ lattice O ∧ (q * star q).re = (n : ℚ) ∧
      (flag = true → primitive O q)} = point p f k '' S := by
    ext q
    constructor
    · rintro ⟨hq,hn,hprim⟩
      obtain ⟨⟨x,y,z⟩,rfl⟩ := (mem_iff f k hf q).mp hq
      rw [point_norm f k hf] at hn
      exact ⟨(x,y,z), ⟨by exact_mod_cast hn, (hp x y z).mp hprim⟩, rfl⟩
    · rintro ⟨⟨x,y,z⟩, ⟨hn,hprim⟩,rfl⟩
      exact ⟨(mem_iff ..).mpr ⟨_,rfl⟩,
        (point_norm f k hf _).trans (by exact_mod_cast hn), (hp x y z).mpr hprim⟩
  change {q | q ∈ lattice O ∧ (q * star q).re = (n : ℚ) ∧
      (flag = true → primitive O q)}.ncard = _
  rw [he, Set.ncard_image_of_injective S (point_inj p f k)]
  rfl

/-- The minimum of each embedded Gross lattice is attained and equals 15. -/
theorem minimum_familyOrder {p : ℤ} (f : Family) (k : ℤ) (hf : f.p k = p) (hp : 59 ≤ p) :
    (∃ q ∈ lattice (familyOrder f k hf), (q * star q).re = 15) ∧
    (∀ q ∈ lattice (familyOrder f k hf), q ≠ 0 → 15 ≤ (q * star q).re) := by
  obtain ⟨hatt,hmin⟩ := f.minimum_fifteen k (hf ▸ hp)
  constructor
  · refine ⟨point p f k (0,0,1), (mem_iff ..).mpr ⟨_,rfl⟩, ?_⟩
    rw [point_norm f k hf]
    exact_mod_cast hatt
  · intro q hq hne
    obtain ⟨⟨x,y,z⟩,rfl⟩ := (mem_iff f k hf q).mp hq
    have hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
      by_contra! hz
      obtain ⟨rfl,rfl,rfl⟩ := hz
      apply hne
      simpa using (point_scale p f k 0 0 0 0)
    rw [point_norm f k hf]
    exact_mod_cast (hmin x y z hxyz)

end GrossCrossings.GrossShells
