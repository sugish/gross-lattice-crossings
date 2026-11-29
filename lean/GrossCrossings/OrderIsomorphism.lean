import GrossCrossings.Orders

/-! Invariance of reduced trace, reduced norm, and Gross projection under
arbitrary isomorphisms of the integral Clifford orders. -/

namespace GrossCrossings.Orders

private def scalarHom (c u v : ℤ) : ℤ →+* RingModel c u v where
  toFun := scalar
  map_one' := rfl
  map_zero' := rfl
  map_add' t s := by change scalar (t+s) = add (scalar t) (scalar s); ext <;> simp [add, scalar]
  map_mul' t s := by
    change scalar (t*s) = mul c u v (scalar t) (scalar s)
    rw [scalar_mul]
    ext <;> simp [scalar, scale]

private theorem scalar_eq_intCast (c u v t : ℤ) :
    (scalar t : RingModel c u v) = (t : RingModel c u v) :=
  map_intCast (scalarHom c u v) t

variable {c u v C U V : ℤ}

private theorem iso_scalar (e : RingModel c u v ≃+* RingModel C U V) (t : ℤ) :
    e (scalar t) = scalar t := by
  calc
    e (scalar t) = e (t : RingModel c u v) := congrArg e (scalar_eq_intCast c u v t)
    _ = (t : RingModel C U V) := map_intCast e t
    _ = scalar t := (scalar_eq_intCast C U V t).symm

private theorem iso_add (e : RingModel c u v ≃+* RingModel C U V) (a b : Elem) :
    e (add a b) = add (e a) (e b) := e.map_add a b

private theorem iso_mul (e : RingModel c u v ≃+* RingModel C U V) (a b : Elem) :
    e (mul c u v a b) = mul C U V (e a) (e b) := e.map_mul a b

private theorem iso_scale (e : RingModel c u v ≃+* RingModel C U V) (t : ℤ) (a : Elem) :
    e (scale t a) = scale t (e a) := by
  rw [← scalar_mul c u v, iso_mul, iso_scalar, scalar_mul]

private theorem quadratic (c u v : ℤ) (a : Elem) :
    add (mul c u v a a) (scalar (norm c u v a)) = scale (trace u v a) a := by
  ext <;> dsimp [add, mul, scalar, norm, trace, scale] <;> ring

/-- The monic quadratic equation of a nonscalar element determines its two
coefficients uniquely. -/
private theorem quadratic_unique (b q : Elem) (hb : b ≠ scalar b.s) {r R t T : ℤ}
    (h : add q (scalar r) = scale t b) (H : add q (scalar R) = scale T b) :
    t = T ∧ r = R := by
  have coord (g : Elem → ℤ) (hg : ∀ n : ℤ, g (add q (scalar n)) = g q)
      (hs : ∀ n : ℤ, g (scale n b) = n * g b) : (t-T) * g b = 0 := by
    have h1 := congrArg g h
    have h2 := congrArg g H
    rw [hg, hs] at h1 h2
    rw [sub_mul, ← h1, ← h2, sub_self]
  have ht : t = T := by
    by_contra hne
    have hn : t-T ≠ 0 := sub_ne_zero.mpr hne
    apply hb
    have hi := (mul_eq_zero.mp (coord Elem.i (by simp [add, scalar]) (by simp [scale]))).resolve_left hn
    have hj := (mul_eq_zero.mp (coord Elem.j (by simp [add, scalar]) (by simp [scale]))).resolve_left hn
    have hk := (mul_eq_zero.mp (coord Elem.k (by simp [add, scalar]) (by simp [scale]))).resolve_left hn
    ext <;> simp [scalar, hi, hj, hk]
  refine ⟨ht, ?_⟩
  rw [ht] at h
  have h0 := congrArg Elem.s (h.trans H.symm)
  change q.s + r = q.s + R at h0
  omega

theorem iso_trace_norm (e : RingModel c u v ≃+* RingModel C U V) (a : Elem) :
    trace u v a = trace U V (e a) ∧ norm c u v a = norm C U V (e a) := by
  let b : Elem := e a
  change trace u v a = trace U V b ∧ norm c u v a = norm C U V b
  by_cases hb : b = scalar b.s
  · have ha : a = scalar b.s := e.injective (hb.trans (iso_scalar e _).symm)
    obtain ⟨s, hs⟩ : ∃ s, a = scalar s ∧ b = scalar s := ⟨b.s, ha, hb⟩
    rw [hs.1, hs.2]
    simp [trace, norm, scalar]
  · have h := congrArg e (quadratic c u v a)
    rw [iso_add, iso_mul, iso_scalar, iso_scale] at h
    exact quadratic_unique b (mul C U V b b) hb h (quadratic C U V b)

theorem iso_project (e : RingModel c u v ≃+* RingModel C U V) (a : Elem) :
    e (project u v a) = project U V (e a) := by
  unfold project
  rw [iso_add, iso_scale, iso_scalar, (iso_trace_norm e a).1]

end GrossCrossings.Orders
