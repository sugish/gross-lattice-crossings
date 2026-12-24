import GrossCrossings.Directional.HaarStabilizer

/-!
# Integral coordinates of the first-column stabilizer

Expanding along the first column preserves the determinant in the lower
right block. Every integral row occurs independently of that block.
The equivalence below is an equivalence of sets.
-/

namespace GrossCrossings.Directional.HaarParabolic

open HaarUnfold HaarStabilizer

noncomputable section

variable {n : ℕ}

private theorem det_corner (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (ha : A 0 0 = 1) (hb : ∀ i : Fin n, A i.succ 0 = 0) :
    A.det = (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [ha, hb]

@[simp] theorem entry_zero_zero (h : H n) : h.val.val 0 0 = 1 := by
  have he := congrFun ((mem_H_iff h.val).mp h.property) 0
  simpa [axis] using he

@[simp] theorem entry_succ_zero (h : H n) (i : Fin n) : h.val.val i.succ 0 = 0 := by
  have he := congrFun ((mem_H_iff h.val).mp h.property) i.succ
  simpa [axis] using he

def z (h : H n) (j : Fin n) : ℤ :=
  Classical.choose ((integral_iff h.val.val).mp h.val.property j.succ 0)

@[simp] theorem entry_zero_succ (h : H n) (j : Fin n) :
    h.val.val 0 j.succ = (z h j : ℝ) :=
  (Classical.choose_spec ((integral_iff h.val.val).mp h.val.property j.succ 0)).symm

def gamma (h : H n) : Γ n := by
  have hd : (h.val.val.val.submatrix Fin.succ Fin.succ).det = 1 :=
    (det_corner h.val.val.val (entry_zero_zero h) (entry_succ_zero h)).symm.trans
      h.val.val.det_coe
  refine ⟨⟨h.val.val.val.submatrix Fin.succ Fin.succ, hd⟩, (integral_iff _).mpr ?_⟩
  exact fun j i => (integral_iff h.val.val).mp h.val.property j.succ i.succ

@[simp] theorem entry_succ_succ (h : H n) (i j : Fin n) :
    h.val.val i.succ j.succ = (gamma h).val i j := rfl

def block (v : Fin n → ℤ) (g : Γ n) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n+1) → ℝ)
    (Fin.cons (α := fun _ => ℝ) 1 (fun j => (v j : ℝ)))
    (fun i => Fin.cons (α := fun _ => ℝ) 0 (fun j => g.val i j)))

theorem block_zero_zero (v : Fin n → ℤ) (g : Γ n) : block v g 0 0 = 1 := by
  simp [block]

theorem block_succ_zero (v : Fin n → ℤ) (g : Γ n) (i : Fin n) : block v g i.succ 0 = 0 := by
  simp [block]

theorem block_zero_succ (v : Fin n → ℤ) (g : Γ n) (j : Fin n) :
    block v g 0 j.succ = (v j : ℝ) := by
  simp [block]

theorem block_succ_succ (v : Fin n → ℤ) (g : Γ n) (i j : Fin n) :
    block v g i.succ j.succ = g.val i j := by
  simp [block]

theorem block_det (v : Fin n → ℤ) (g : Γ n) : (block v g).det = 1 := by
  have hb : (block v g).submatrix Fin.succ Fin.succ = g.val.val :=
    Matrix.ext (block_succ_succ v g)
  rw [det_corner _ (block_zero_zero v g) (block_succ_zero v g), hb, g.val.det_coe]

def assemble (v : Fin n → ℤ) (g : Γ n) : H n := by
  let b : G (n+1) := ⟨block v g, block_det v g⟩
  have hi : b ∈ Γ (n+1) := by
    apply (integral_iff _).mpr
    intro j i
    change block v g i j ∈ _
    refine Fin.cases ?_ (fun j' => ?_) j
    · refine Fin.cases ?_ (fun i' => ?_) i
      · exact ⟨1, by simp [block_zero_zero]⟩
      · exact ⟨0, by simp [block_succ_zero]⟩
    · refine Fin.cases ?_ (fun i' => ?_) i
      · exact ⟨v j', by simp [block_zero_succ]⟩
      · rw [block_succ_succ]
        exact (integral_iff g.val).mp g.property j' i'
  refine ⟨⟨b, hi⟩, (mem_H_iff _).mpr ?_⟩
  funext i
  change block v g i 0 = axis n i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [block_zero_zero, axis]
  · simp [block_succ_zero, axis]

theorem assemble_matrix (v : Fin n → ℤ) (g : Γ n) :
    (assemble v g).val.val.val = block v g := rfl

@[simp] theorem z_assemble (v : Fin n → ℤ) (g : Γ n) : z (assemble v g) = v := by
  funext j
  apply Int.cast_injective (α := ℝ)
  rw [← entry_zero_succ]
  exact block_zero_succ v g j

@[simp] theorem gamma_assemble (v : Fin n → ℤ) (g : Γ n) : gamma (assemble v g) = g := by
  refine Subtype.ext (Subtype.ext (Matrix.ext ?_))
  exact block_succ_succ v g

@[simp] theorem assemble_coords (h : H n) : assemble (z h) (gamma h) = h := by
  refine Subtype.ext (Subtype.ext (Subtype.ext (Matrix.ext ?_)))
  intro i j
  change block (z h) (gamma h) i j = h.val.val i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · rw [block_zero_zero, entry_zero_zero]
    · rw [block_zero_succ, entry_zero_succ]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · rw [block_succ_zero, entry_succ_zero]
    · rw [block_succ_succ, entry_succ_succ]

def equiv (n : ℕ) : H n ≃ (Fin n → ℤ) × Γ n where
  toFun h := (z h, gamma h)
  invFun p := assemble p.1 p.2
  left_inv := assemble_coords
  right_inv p := Prod.ext (z_assemble p.1 p.2) (gamma_assemble p.1 p.2)

end

end GrossCrossings.Directional.HaarParabolic
