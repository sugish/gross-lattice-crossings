import GrossCrossings.Directional.FullEnergySelect

/-!
# A divisor count on a nonzero Gram-difference level

Write the absolute determinant as g*n and use the skew variable z.
For fixed g and H ≤ n < 2H the possible z form a short progression.
The two roots of the exceptional discriminant are counted separately.
-/

namespace GrossCrossings.Directional.FullEnergy
open Finset

variable {α : Type*} [DecidableEq α]

private theorem progression {H g : ℕ} {w : ℤ} (hg : 0 < g) (hH : 0 < H)
    (T : Finset ℤ)
    (ht : ∀ z ∈ T, (g:ℤ) ∣ z-w ∧ |z| ≤ 4*(g:ℤ)*H) :
    T.card ≤ 17*H := by
  by_cases hne : T.Nonempty
  · obtain ⟨a,ha⟩ := hne
    have hd (z : ℤ) (hz : z ∈ T) : (g:ℤ) ∣ z-a := by
      simpa using dvd_sub (ht z hz).1 (ht a ha).1
    let f (z : ℤ) := (z-a)/(g:ℤ)
    have he (z : ℤ) (hz : z ∈ T) : (g:ℤ)*f z = z-a := Int.mul_ediv_cancel' (hd z hz)
    have hu : T.card ≤ (segment (8*H)).card := by
      refine card_le_card_of_injOn f ?_ ?_
      · intro z hz
        apply mem_segment.mpr
        apply le_of_mul_le_mul_left _ (show 0 < (g:ℤ) by omega)
        rw [← abs_of_pos (show 0 < (g:ℤ) by omega),← abs_mul,he z hz]
        rw [abs_of_pos (show 0 < (g:ℤ) by omega)]
        push_cast
        exact (abs_sub _ _).trans (by linarith only [(ht z hz).2,(ht a ha).2])
      · intro x hx y hy h
        have he' := he x hx
        rw [h,he y hy] at he'
        omega
    rw [card_segment] at hu
    omega
  · simp [not_nonempty_iff_eq_empty.mp hne]

private theorem single_shell {H g N C : ℕ} {w : ℤ} {s : Sym}
    (hg : 0 < g) (hH : 0 < H) (n : α → ℕ) (z : α → ℤ)
    (S : Finset α)
    (hs : ∀ x ∈ S, H ≤ n x ∧ n x < 2*H ∧ (g:ℤ) ∣ z x - w ∧
      |z x| ≤ 2*((g:ℤ)*n x) ∧ n x ∣ (discr s (z x)).natAbs ∧ (discr s (z x)).natAbs ≤ N)
    (hc : ∀ t : ℤ, ∀ m : ℕ, ∀ L : Finset α,
      (∀ x ∈ L, x ∈ S ∧ z x = t ∧ n x = m) → L.card*m ≤ C) :
    S.card ≤ (4+17*peak N)*C := by
  have hb (t : ℤ) (m : ℕ) (L : Finset α)
      (hl : ∀ x ∈ L, x ∈ S ∧ z x = t ∧ n x = m) : L.card ≤ C/H := by
    by_cases hne : L.Nonempty
    · obtain ⟨x,hx⟩ := hne
      apply (Nat.le_div_iff_mul_le hH).mpr
      exact (Nat.mul_le_mul_left _ ((hs _ (hl _ hx).1).1.trans_eq (hl _ hx).2.2)).trans
        (hc t m L hl)
    · simp [not_nonempty_iff_eq_empty.mp hne]
  rw [add_mul]
  refine split_count S (fun x => discr s (z x) = 0) ?_ ?_
  · intro L hL
    by_cases hn : L.Nonempty
    · obtain ⟨a,ha⟩ := hn
      have hb' : L.card ≤ (signs (z a)).card * ((range (2*H)).card*(C/H)) := by
        refine count_by _ _ z ?_ ?_
        · intro x hx
          apply sign_sq
          have h₁ := (hL _ ha).2
          have h₂ := (hL _ hx).2
          unfold discr at h₁ h₂
          linarith only [h₁,h₂]
        · intro t _ J hJ
          refine count_by _ _ n (fun x hx => mem_range.mpr (hs _ (hL _ (hJ _ hx).1).1).2.1) ?_
          intro m _ R hR
          exact hb t m R (fun x hx =>
            ⟨(hL _ (hJ _ (hR _ hx).1).1).1,(hJ _ (hR _ hx).1).2,(hR _ hx).2⟩)
      rw [card_range] at hb'
      refine hb'.trans ((Nat.mul_le_mul_right _ (card_signs _)).trans ?_)
      rw [show 2*(2*H*(C/H)) = 4*(C/H*H) by ring]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    · simp [not_nonempty_iff_eq_empty.mp hn]
  · intro L hL
    have ht : (L.image z).card ≤ 17*H := by
      refine progression (w := w) hg hH _ ?_
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨_,hn,hw,hz,_⟩ := hs _ (hL _ hx).1
      have hn' : (n x:ℤ) ≤ 2*(H:ℤ) := by omega
      exact ⟨hw,hz.trans (by linarith only [mul_le_mul_of_nonneg_left hn' (Int.natCast_nonneg g)])⟩
    have hb' : L.card ≤ (L.image z).card * (peak N * (C/H)) := by
      refine count_by _ _ z (fun _ hx => mem_image_of_mem _ hx) ?_
      intro t ht J hJ
      have ht' : 0 < (discr s t).natAbs ∧ (discr s t).natAbs ≤ N := by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
        obtain ⟨hx,he⟩ := hL _ hx
        exact ⟨Int.natAbs_pos.mpr he,(hs _ hx).2.2.2.2.2⟩
      refine le_trans ?_ (Nat.mul_le_mul_right _ (peak_bound ht'.1 ht'.2))
      refine count_by _ _ n ?_ ?_
      · intro x hx
        obtain ⟨hx,hz⟩ := hJ _ hx
        exact Nat.mem_divisors.mpr ⟨hz ▸ (hs _ (hL _ hx).1).2.2.2.2.1,ht'.1.ne'⟩
      · intro m _ R hR
        exact hb t m R (fun x hx =>
          ⟨(hL _ (hJ _ (hR _ hx).1).1).1,(hJ _ (hR _ hx).1).2,(hR _ hx).2⟩)
    refine hb'.trans ((Nat.mul_le_mul_right _ ht).trans ?_)
    rw [show 17*H*(peak N*(C/H)) = 17*peak N*(C/H*H) by ring]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

private theorem all_shells {g N C : ℕ} {w : ℤ} {s : Sym} (hg : 0 < g)
    (n : α → ℕ) (z : α → ℤ) (l : ℕ) (S : Finset α)
    (hs : ∀ x ∈ S, 0 < n x ∧ n x < 2^l ∧ (g:ℤ) ∣ z x - w ∧
      |z x| ≤ 2*((g:ℤ)*n x) ∧ n x ∣ (discr s (z x)).natAbs ∧ (discr s (z x)).natAbs ≤ N)
    (hc : ∀ t : ℤ, ∀ m : ℕ, ∀ L : Finset α,
      (∀ x ∈ L, x ∈ S ∧ z x = t ∧ n x = m) → L.card*m ≤ C) :
    S.card ≤ l*((4+17*peak N)*C) := by
  induction l generalizing S with
  | zero =>
    have he : S = ∅ := by
      ext x
      simp only [notMem_empty, iff_false]
      intro hx
      obtain ⟨hn,hb,_⟩ := hs x hx
      omega
    simp [he]
  | succ l ih =>
    rw [Nat.succ_mul]
    refine split_count S (fun x => n x < 2^l) ?_ ?_
    · intro L hL
      refine ih L (fun x hx => ⟨(hs x (hL _ hx).1).1,(hL x hx).2,(hs x (hL _ hx).1).2.2⟩) ?_
      intro t m R hR
      exact hc t m R fun x hx => ⟨(hL x (hR _ hx).1).1,(hR _ hx).2⟩
    · intro L hL
      refine single_shell (s := s) (w := w) hg (show 0 < 2^l by positivity) n z L ?_ ?_
      · intro x hx
        obtain ⟨hx,hh⟩ := hL _ hx
        exact ⟨le_of_not_gt hh,by simpa [pow_succ'] using (hs x hx).2.1,(hs x hx).2.2⟩
      · intro t m R hR
        exact hc t m R fun x hx => ⟨(hL x (hR _ hx).1).1,(hR _ hx).2⟩

/-- Dilation by a common factor g is paid for by restricting z to one
residue class modulo g. The discriminant may vanish. -/
theorem dyadic {N C G : ℕ} {w : ℤ} {s : Sym} (hG : 0 < G) (hN : G ≤ N)
    (g n : α → ℕ) (z : α → ℤ) (l : ℕ) (S : Finset α)
    (hs : ∀ x ∈ S, g x ∣ G ∧ 0 < n x ∧ n x < 2^l ∧ (g x:ℤ) ∣ z x - w ∧
      |z x| ≤ 2*((g x:ℤ)*n x) ∧ n x ∣ (discr s (z x)).natAbs ∧ (discr s (z x)).natAbs ≤ N)
    (hc : ∀ d : ℕ, ∀ t : ℤ, ∀ m : ℕ, ∀ L : Finset α,
      (∀ x ∈ L, x ∈ S ∧ g x = d ∧ z x = t ∧ n x = m) → L.card*m ≤ C) :
    S.card ≤ peak N * (l*((4+17*peak N)*C)) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (peak_bound hG hN))
  refine count_by _ _ g (fun x hx => Nat.mem_divisors.mpr ⟨(hs x hx).1,hG.ne'⟩) ?_
  intro d hd J hJ
  refine all_shells (s := s) (w := w) (Nat.pos_of_mem_divisors hd) n z l J ?_ ?_
  · intro x hx
    obtain ⟨hx,rfl⟩ := hJ _ hx
    exact (hs x hx).2
  · intro t m L hL
    exact hc d t m L fun x hx =>
      ⟨(hJ x (hL _ hx).1).1,(hJ x (hL _ hx).1).2,(hL _ hx).2⟩

end GrossCrossings.Directional.FullEnergy
