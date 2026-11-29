import GrossCrossings.Family
import GrossCrossings.Orders

/-! Reduced-norm shells of the integral Gross lattice, as sets of order elements. -/

namespace GrossCrossings.OrderShells

abbrev Model (f : Family) (k : ℤ) := Orders.RingModel (f.c k) f.u f.v
abbrev Triple := ℤ × ℤ × ℤ

/-- Integral points in the image of `a ↦ 2a − tr(a)`. -/
def lattice (f : Family) (k : ℤ) : Set (Model f k) := Set.range (Orders.project f.u f.v)

def point (f : Family) (k : ℤ) (v : Triple) : Model f k :=
  Orders.grossPoint f.u f.v v.1 v.2.1 v.2.2

theorem point_injective (f : Family) (k : ℤ) : Function.Injective (point f k) := by
  rintro ⟨x,y,z⟩ ⟨X,Y,Z⟩ h
  obtain ⟨rfl,rfl,rfl⟩ := (Orders.grossPoint_inj f.u f.v x y z X Y Z).1 h
  rfl

theorem mem_lattice_iff (f : Family) (k : ℤ) (a : Model f k) :
    a ∈ lattice f k ↔ ∃ v : Triple, point f k v = a := by
  change (∃ b, Orders.project f.u f.v b = a) ↔ _
  rw [Orders.mem_project_range]
  constructor
  · rintro ⟨x,y,z,e⟩
    exact ⟨(x,y,z),e⟩
  · rintro ⟨⟨x,y,z⟩,e⟩
    exact ⟨x,y,z,e⟩

theorem point_norm (f : Family) (k : ℤ) (v : Triple) :
    Orders.norm (f.c k) f.u f.v (point f k v) = f.norm k v.1 v.2.1 v.2.2 :=
  Orders.norm_grossPoint ..

/-- The unrestricted shell, defined directly by membership and reduced norm. -/
def shell (f : Family) (k n : ℤ) : Set (Model f k) :=
  {a | a ∈ lattice f k ∧ Orders.norm (f.c k) f.u f.v a = n}

theorem shell_ncard (f : Family) (k n : ℤ) :
    (shell f k n).ncard = f.repCount k false n := by
  let S : Set Triple := {v | f.norm k v.1 v.2.1 v.2.2 = n ∧
    Family.accepted false v.1 v.2.1 v.2.2}
  have himage : shell f k n = point f k '' S := by
    ext a
    constructor
    · rintro ⟨ha,hn⟩
      obtain ⟨v,rfl⟩ := (mem_lattice_iff _ _ _).mp ha
      exact ⟨v, ⟨(point_norm ..).symm.trans hn, by simp [Family.accepted]⟩, rfl⟩
    · rintro ⟨v,⟨hn,_⟩,rfl⟩
      exact ⟨(mem_lattice_iff ..).2 ⟨v,rfl⟩, (point_norm ..).trans hn⟩
  rw [himage, Set.ncard_image_of_injective S (point_injective f k)]
  rfl

/-- A bijection of lattices preserving a norm preserves each ordinary shell count. -/
theorem shell_card_congr {V W K : Type*} (S : Set V) (T : Set W)
    (Q : V → K) (Q' : W → K) (e : S ≃ T)
    (he : ∀ x : S, Q x = Q' (e x)) (n : K) :
    {x | x ∈ S ∧ Q x = n}.ncard = {y | y ∈ T ∧ Q' y = n}.ncard := by
  apply Set.ncard_congr (fun x hx => ((e ⟨x,hx.1⟩ : T) : W))
  · intro x hx
    exact ⟨(e ⟨x,hx.1⟩).property, (he ⟨x,hx.1⟩).symm.trans hx.2⟩
  · intro x y hx hy h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · rintro y ⟨hy,hn⟩
    let x := e.symm ⟨y,hy⟩
    have hxy : e x = ⟨y,hy⟩ := e.apply_symm_apply _
    have hn' : Q x = n := (he x).trans (by rw [hxy]; exact hn)
    exact ⟨x, ⟨x.property,hn'⟩, congrArg Subtype.val hxy⟩

end GrossCrossings.OrderShells
