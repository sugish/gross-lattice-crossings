import GrossCrossings.Directional.FiveIncidence

/-!
# Integral orbits of the five configurations

A certificate is a positively oriented integral matrix, specified by its
three columns. The test compares the entire image of a model with the
given lines up to sign, in both directions. In particular the four-line
distinction is realized by integral changes of basis.
-/

namespace GrossCrossings.Directional.Five

open Shape

def opp (x : Vec) : Vec := (-x.1,-x.2.1,-x.2.2)

def normalize (x : Vec) : Vec := if Positive x then x else opp x

def signed (s : List Vec) : List Vec := s ++ s.map opp

def act (a b c x : Vec) : Vec :=
  (a.1*x.1 + b.1*x.2.1 + c.1*x.2.2,
   a.2.1*x.1 + b.2.1*x.2.1 + c.2.1*x.2.2,
   a.2.2*x.1 + b.2.2*x.2.1 + c.2.2*x.2.2)

def image (k : Shape) (a b c : Vec) : List Vec :=
  (model k).map fun x => normalize (act a b c x)

def covers (s : List Vec) (k : Shape) (a b c : Vec) : Bool :=
  det a b c == 1 &&
    let t := image k a b c
    t.all (fun x => s.contains x) && s.all (fun x => t.contains x)

def certified (s : List Vec) : Bool :=
  let q := signed s
  q.any fun a => q.any fun b => q.any fun c => covers s (shape s) a b c

def Represents (s : List Vec) (k : Shape) : Prop :=
  ∃ a b c : Vec, det a b c = 1 ∧ ∀ v, v ∈ s ↔ v ∈ image k a b c

theorem covers_iff {s : List Vec} {k : Shape} {a b c : Vec} :
    covers s k a b c = true ↔
      det a b c = 1 ∧ ∀ v, v ∈ s ↔ v ∈ image k a b c := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨h,h₁,h₂⟩
    exact ⟨h,fun x => ⟨h₂ x, h₁ x⟩⟩
  · rintro ⟨h,he⟩
    exact ⟨h, fun x => (he x).mpr, fun x => (he x).mp⟩

theorem represents_of_certified {s : List Vec} (hs : certified s = true) :
    Represents s (shape s) := by
  simp only [certified, List.any_eq_true] at hs
  obtain ⟨a,_,b,_,c,_,hc⟩ := hs
  exact ⟨a,b,c,covers_iff.mp hc⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem classified :
    configs.Nodup ∧
    (∀ s ∈ configs, s.Nodup ∧ full s = true ∧ certified s = true) ∧
    models.map (fun k => (configs.filter fun s => decide (shape s = k)).length) =
      [1,6,4,24,16] := by
  decide +kernel

theorem orbit {s : List Vec} (hs : s ∈ configs) : Represents s (shape s) :=
  represents_of_certified (classified.2.1 s hs).2.2

theorem in_signed {x : Vec} {s : List Vec} (h : normalize x ∈ s) : x ∈ signed s := by
  unfold normalize at h
  rw [signed, List.mem_append]
  split at h
  · exact Or.inl h
  · exact Or.inr (List.mem_map.mpr ⟨_, h, by simp [opp]⟩)

/-- Stabilizer size counted using the images of the three coordinate axes. -/
def matrices (s : List Vec) (k : Shape) : List (Vec × Vec × Vec) :=
  let q := signed s
  q.flatMap fun a => q.flatMap fun b =>
    ((q.filter (covers s k a b)).map fun c => (a,b,c))

theorem axis_mem (k : Shape) : e₁ ∈ model k ∧ e₂ ∈ model k ∧ e₃ ∈ model k := by
  cases k <;> decide +kernel

theorem matrix_iff {s : List Vec} {k : Shape} {a b c : Vec} :
    (a,b,c) ∈ matrices s k ↔
    det a b c = 1 ∧ ∀ v, v ∈ s ↔ v ∈ image k a b c := by
  simp only [matrices, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨x,_,y,_,z,⟨_,hc⟩,rfl,rfl,rfl⟩
    exact covers_iff.mp hc
  · intro h
    have ax : ∀ x ∈ model k, act a b c x ∈ signed s := by
      intro x hx
      exact in_signed ((h.2 _).mpr (List.mem_map.mpr ⟨x,hx,rfl⟩))
    have ha := ax _ (axis_mem k).1
    have hb := ax _ (axis_mem k).2.1
    have hc := ax _ (axis_mem k).2.2
    simp [act, e₁, e₂, e₃] at ha hb hc
    exact ⟨a, ha, b, hb, c, ⟨hc, covers_iff.mpr h⟩, rfl, rfl, rfl⟩

def stabilizer (k : Shape) : ℕ := (matrices (model k) k).length

theorem distinct_matrices (k : Shape) : (matrices (model k) k).Nodup := by
  cases k <;> decide +kernel

theorem orders : models.map stabilizer = [24,12,24,8,24] := by decide +kernel

theorem subcertificates : ∀ s ∈ configs, ∀ t ∈ fullSets s, certified t = true := by
  decide +kernel

theorem subset_orbit {s t : List Vec} (hs : s ∈ configs) (ht : t ∈ fullSets s) :
    Represents t (shape t) :=
  represents_of_certified (subcertificates s hs t ht)

end GrossCrossings.Directional.Five
