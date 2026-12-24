module
public import TFIMCKG.DisorderedCenterDLR
public import TFIMCKG.DisorderedCollarBudget
/-! Whole-path response for the exact physical fine-mesh Gibbs law.
The remaining input is the stated DSS covariance estimate and the
zero-external-field correlation envelope on the matched finite graph. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V B S : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype B] [Fintype S]
variable {m n : ℕ} [NeZero m]
local notation "T" => Fin (m*(n+1))
local notation "Fine" => (T→Bool)
private local instance : NeZero (m*(n+1)) := ⟨Nat.mul_ne_zero (NeZero.ne _) (Nat.succ_ne_zero _)⟩

theorem disorderedPhysicalWholePathInfluence (x : V) (src dst : B→V) (j : B→ℝ)
    (hj : ∀ b,0≤j b) (δ : ℝ) (hδ : 0<δ)
    (h : T×V→ℝ) (K : ℝ) (hK : 0≤K)
    (Y : T×S→T×V) (h₁ h₂ : T×V→ℝ)
    (h₁lo : ∀ v,disorderedCrossingField Y (fun _=>K/((m:ℝ)*(n+1))) (-1) h v≤h₁ v)
    (h₂lo : ∀ v,disorderedCrossingField Y (fun _=>K/((m:ℝ)*(n+1))) (-1) h v≤h₂ v)
    (h₁hi : ∀ v,h₁ v≤disorderedCrossingField Y (fun _=>K/((m:ℝ)*(n+1))) 1 h v)
    (h₂hi : ∀ v,h₂ v≤disorderedCrossingField Y (fun _=>K/((m:ℝ)*(n+1))) 1 h v)
    (hfield₁ : ∀ e t,|disorderedCenterLocalField x e src dst j h₁ t|≤4*K/((m:ℝ)*(n+1)))
    (hfield₂ : ∀ e t,|disorderedCenterLocalField x e src dst j h₂ t|≤4*K/((m:ℝ)*(n+1)))
    (hDSS : DisorderedDSSInput (disorderedTrotterSource (N:=m*(n+1)) src)
      (disorderedTrotterTarget dst) (disorderedTrotterCoupling j δ))
    (L : ℕ) (hS : Fintype.card S≤16*(L+1)) (B₀ : ℝ) (hB₀ : 0≤B₀)
    (hBG : ∀ τ : Fin m, ∀ i,
      disorderedIsingZeroTwoPoint (disorderedTrotterSource (N:=m*(n+1)) src)
        (disorderedTrotterTarget dst) (disorderedTrotterCoupling j δ)
        (disorderedTimeIndex τ (0:Fin (n+1)),x) (Y i) ≤ B₀)
    (F : Fine→ℝ) (hF : ∀ v,|F v|≤1) :
    |disorderedLawMean (disorderedSpinNormalized (disorderedPhysicalTrotterWeight src dst j δ h₁))
        (F ∘ disorderedCenterProject x) -
      disorderedLawMean (disorderedSpinNormalized (disorderedPhysicalTrotterWeight src dst j δ h₂))
        (F ∘ disorderedCenterProject x)| ≤
        64*K*(m:ℝ)*(1+L)*B₀+2*disorderedColumnReconstructionConstant K ((m:ℝ)*(n+1)*δ)/m := by
  obtain ⟨p₁,hp₁,hP₁⟩ := disorderedCenterDLR x src dst j δ hδ h₁
  obtain ⟨p₂,hp₂,hP₂⟩ := disorderedCenterDLR x src dst j δ hδ h₂
  rw [←disorderedLawMean_marginal,←disorderedLawMean_marginal,hP₁,hP₂]
  apply disorderedWholePathInfluence_of_grid p₁ p₂ hp₁ hp₂ δ hδ _ _ K hK hfield₁ hfield₂ _ _ F hF
  intro Q hQ
  rw [disorderedLawMean_marginal,disorderedLawMean_marginal,←hP₁,←hP₂,
    disorderedLawMean_marginal,disorderedLawMean_marginal,
    disorderedPhysicalTrotterLaw_eq_Ising _ _ _ _ hδ,
    disorderedPhysicalTrotterLaw_eq_Ising _ _ _ _ hδ]
  let probe (τ : Fin m) : T×V := (disorderedTimeIndex τ (0:Fin (n+1)),x)
  let W := fun _ : T×S=>K/((m:ℝ)*(n+1))
  change |disorderedIsingMean _ _ _ _ (fun s=>Q (fun τ=>s (probe τ))) -
    disorderedIsingMean _ _ _ _ (fun s=>Q (fun τ=>s (probe τ)))|≤_
  apply (disorderedIsingGridInfluence_of_DSS_BG _ _ _ h Y W (fun _=>by positivity)
    (disorderedTrotterCoupling_nonneg j hj δ hδ) hDSS h₁ h₂ h₁lo h₂lo h₁hi h₂hi probe Q hQ
    (fun _ _=>B₀) hBG).trans
  have hFine : 0<m*(n+1) := Nat.pos_of_ne_zero (NeZero.ne _)
  have hBud := disorderedCollar_fine_budget (E:=S) (m*(n+1)) m L hFine hS K B₀ hK hB₀
    (fun _ _=>B₀) (fun _ _=>le_rfl)
  push_cast at hBud
  exact hBud
end TFIMCKG
