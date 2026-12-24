module

public import TFIMCKG.NewResults.Transfer.Lift
public import TFIMCKG.NewResults.Transfer.Target
public import TFIMCKG.NewResults.Winding.Continuity

/-!
# Finite signed doubling and the critical boundary

I.3.3, L4621–4636. Descend from any sufficiently large strictly
subcritical square and then use spatial continuity at fixed size.
All eventual qualifications are in M at a fixed spatial size.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter

variable {K k g C : ℝ} {L : ℕ}

/-- The unsigned defect must be controlled uniformly in the spatial
coupling up through K. The time threshold can depend on both k and L. -/
def SquarePressureBound (K g C : ℝ) : Prop :=
  ∀ k, 0 ≤ k → k ≤ K → ∀ L, 3 ≤ L → ∀ᶠ M in atTop, squareDefect k g M L ≤ C

theorem seamLoss_double (hK : 0 ≤ K) (hg : 0 < g) (M : ℕ) (hL : 1 ≤ L) :
    2 * seamLoss K g K M L L ≤ seamLoss K g K M (L+L) (L+L) + squareDefect K g M L := by
  have hs := cylinderLogZ_signed_lift hK hg M L hL
  have hr := cylinderLogZ_le_of_le hK g (-K) M (L+L) hL (by omega : L ≤ L+L)
  rw [Nat.cast_add] at hr
  have h' : cylinderLogZ K g K (-K) M (L+L) (L+L) ≤
      2 * cylinderLogZ K g K (-K) M L (L+L) := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (L:ℝ))).mp
    linarith only [hr]
  unfold seamLoss squareDefect
  linarith only [h',hs]

theorem SquarePressureBound.subcritical (hd : SquarePressureBound K g C) (hC : 0 ≤ C)
    (hk : 0 ≤ k) (hkK : k ≤ K) (hg : 0 < g)
    (ht : ∀ᶠ l in atTop, ∀ᶠ M in atTop, seamLoss k g k M l l ≤ 1) (hL : 3 ≤ L) :
    ∀ᶠ M in atTop, seamLoss k g k M L L ≤ C + 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  suffices ∀ n l : ℕ, N ≤ l + n → 3 ≤ l → ∀ᶠ M in atTop, seamLoss k g k M l l ≤ C + 1 from
    this N L (by omega) hL
  intro n
  induction n with
  | zero =>
    intro l hl _
    exact (hN l (by omega)).mono fun _ h => h.trans (le_add_of_nonneg_left hC)
  | succ n ih =>
    intro l hl hl'
    filter_upwards [ih (l+l) (by omega) (by omega), hd k hk hkK l hl'] with M hm hP
    linarith only [hm,hP,seamLoss_double hk hg M (by omega : 1 ≤ l)]

theorem SquarePressureBound.boundary (hd : SquarePressureBound K g C) (hC : 0 ≤ C)
    (hK : 0 < K) (hg : 0 < g)
    (ht : ∀ k, 0 ≤ k → k < K → ∀ᶠ l in atTop, ∀ᶠ M in atTop, seamLoss k g k M l l ≤ 1)
    (hL : 3 ≤ L) : ∀ᶠ M in atTop, seamLoss K g K M L L ≤ C + 2 := by
  let δ := min K (1 / (4 * (L:ℝ)^2))
  have hp : 0 < δ := by unfold δ; positivity
  have hk : 0 ≤ K-δ := sub_nonneg.mpr (min_le_left _ _)
  have hlt : K-δ < K := sub_lt_self _ hp
  have hδ : 4 * (L:ℝ)^2 * |K - (K - δ)| ≤ 1 := by
    rw [sub_sub_cancel,abs_of_pos hp,mul_comm,← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  filter_upwards [hd.subcritical hC hk hlt.le hg (ht _ hk hlt) hL] with M hm
  linarith only [hm,(seamLoss_sub_le K (K-δ) g M L).trans hδ]

theorem SquarePressureBound.estimates (hd : SquarePressureBound K g C) (hC : 0 ≤ C)
    (hK : 0 < K) (hg : 0 < g)
    (ht : ∀ k, 0 ≤ k → k < K → ∀ᶠ l in atTop, ∀ᶠ M in atTop, seamLoss k g k M l l ≤ 1)
    (L : ℕ) : ∀ᶠ M in atTop, SquareEstimates K g M L (C+2) := by
  have he : ∀ᶠ M in atTop, ∀ h ∈ Finset.Icc 3 L,
      squareDefect K g M h ≤ C + 2 ∧ seamLoss K g K M h h ≤ C + 2 := by
    refine (eventually_all_finset _).mpr fun h hh => ?_
    have h₁ := (Finset.mem_Icc.mp hh).1
    filter_upwards [hd K hK.le le_rfl h h₁, hd.boundary hC hK hg ht h₁] with M hm hb
    exact ⟨hm.trans (le_add_of_nonneg_right (by norm_num)),hb⟩
  exact he.mono fun _ hm h hh hhL => hm h (Finset.mem_Icc.mpr ⟨hh,hhL⟩)

end TFIMCKG
