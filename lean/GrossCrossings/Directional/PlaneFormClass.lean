import GrossCrossings.Directional.PlaneBridge
import GrossCrossings.Directional.PlanePigeonhole

/-!
# A reduced form representing 23 modulo 24 at every prime above 3

Choose a split prime in a specified progression by Dirichlet's theorem.
There is no size condition on this prime. Binary reduction preserves
the represented value and the determinant, but may decrease the first
coefficient below the threshold used in PlaneSupply.
-/

namespace GrossCrossings.Directional

/-- Center the middle coefficient. If the last coefficient is smaller,
rotate and continue by descent on the positive first coefficient. -/
theorem reduced23_of_representation {p : ℕ} (hp : 0 < p) {a b c x y : ℤ}
    (ha : 0 < a) (hd : a*c-b^2=24*(p:ℤ))
    (hx : binaryNorm a b c x y % 24 = 23) :
    ∃ t : ℤ × ℤ × ℤ, Reduced23 p t := by
  obtain ⟨z,hl,hr⟩ := axis_center ha b
  let e := a*z^2+2*b*z+c
  let j := a*z+b
  have h : a*e-j^2=24*(p:ℤ) := by unfold e j; linear_combination hd
  have h0 : 0 < e := by
    by_contra! he
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le he, sq_nonneg j]
  have hval : binaryNorm a j e (x-z*y) y = binaryNorm a b c x y := by
    unfold binaryNorm e j
    ring
  by_cases hle : a ≤ e
  · refine ⟨(a,j,e),ha,?_,hle,h,x-z*y,y,?_⟩
    · change 2*|a*z+b| ≤ a
      rw [abs_eq_max_neg]
      omega
    · change binaryNorm a j e (x-z*y) y % 24 = 23
      rwa [hval]
  have hrot : binaryNorm e (-j) a y (-(x-z*y)) = binaryNorm a j e (x-z*y) y := by
    unfold binaryNorm
    ring
  exact reduced23_of_representation hp h0
    (show e*a-(-j)^2=24*(p:ℤ) by linarith)
    (x:=y) (y:=-(x-z*y)) (by rwa [hrot,hval])
termination_by a.toNat
decreasing_by omega

/-- An arbitrarily large auxiliary split prime in the prescribed residue class. -/
theorem split_prime23 {p : ℕ} (hp : p.Prime) (hg : 3 < p) (N : ℕ) :
    ∃ q > N, ∃ hq : q.Prime, q % 24 = 23 ∧
      @legendreSym q ⟨hq⟩ (-6*(p:ℤ)) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (216*p) := ⟨by omega⟩
  obtain ⟨H,a,_,ha⟩ := plane_coset hg
  obtain ⟨q,hqN,hq,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (by omega : 216*p ≠ 0) (ZMod.val_coe_unit_coprime a)
  have : Fact q.Prime := ⟨hq⟩
  have he : (q : ZMod (216*p)) = a := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod,ZMod.natCast_zmod_val]
  have hcop : q.Coprime (216*p) := (ZMod.isUnit_iff_coprime _ _).mp (he.symm ▸ a.isUnit)
  have hu : ZMod.unitOfCoprime q hcop = a :=
    Units.ext ((ZMod.coe_unitOfCoprime q hcop).trans he)
  obtain ⟨hr,hs⟩ := ha q hcop (by rw [hu,inv_mul_cancel]; exact H.one_mem)
  exact ⟨q,hqN,hq,by omega,plane_reciprocity hg (by omega) hs⟩

/-- This uses neither a class-number bound nor an upper bound for
the auxiliary prime. The minimum of the resulting form is unrestricted. -/
theorem reduced23_exists {p : ℕ} (hp : p.Prime) (hg : 3 < p) :
    ∃ t : ℤ × ℤ × ℤ, Reduced23 p t := by
  obtain ⟨q,hpos,hq,hm,hleg⟩ := split_prime23 hp hg 0
  have : Fact q.Prime := ⟨hq⟩
  have hn : ((-6*(p:ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro hz
    have h := (legendreSym.eq_zero_iff q _).mpr hz
    omega
  obtain ⟨t,ht⟩ := (legendreSym.eq_one_iff q hn).mp hleg
  have hdiv : (q : ℤ) ∣ (2*(t.val:ℤ))^2+24*(p:ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    push_cast at ht
    calc
      _ = -4 * (-6*(p : ZMod q) - t*t) := by ring
      _ = 0 := by rw [ht,sub_self,mul_zero]
  obtain ⟨c,hc⟩ := hdiv
  apply reduced23_of_representation hp.pos (a:=q) (b:=2*(t.val:ℤ)) (c:=c)
    (x:=1) (y:=0) (by omega) (by linarith only [hc])
  simp only [binaryNorm,one_pow,zero_pow (by decide : 2 ≠ 0),mul_one,mul_zero,add_zero]
  omega

end GrossCrossings.Directional
