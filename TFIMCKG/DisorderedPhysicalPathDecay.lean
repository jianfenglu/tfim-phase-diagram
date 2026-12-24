module
public import TFIMCKG.DisorderedBGAllCollar
/-! The exact finite whole-path estimate with the manuscript's
quantitative adaptive grid and length ξ₁ = 3ξ₀. The exterior signed
field remains arbitrary within the exact four-bond and collar budgets. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V E S : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [Fintype S]
variable {L m : ℕ} {ξ : ℝ} [NeZero m]

private local instance (n : ℕ) : NeZero (m*(n+1)) :=
  ⟨Nat.mul_ne_zero (NeZero.ne _) (Nat.succ_ne_zero _)⟩

set_option maxHeartbeats 500000 in
theorem disorderedPhysicalWholePath_exponential (n : ℕ) (hMchoice : m=disorderedGridChoice L ξ) (x : V) (src dst : E→V) (j : E→ℝ)
    (hj : ∀ b,0≤j b) (K g C : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0≤C) (hξ : 0<ξ)
    (hS : Fintype.card S≤16*(L+1))
    (h : Fin (m*(n+1)) × V→ℝ)
    (Y : Fin (m*(n+1)) × S→Fin (m*(n+1)) × V)
    (h₁ h₂ : Fin (m*(n+1)) × V→ℝ) :
    let M := m
    let N := M*(n+1)
    let δ := g/((M:ℝ)*(n+1))
    let w : Fin N×S→ℝ := fun _=>K/((M:ℝ)*(n+1))
    let D := disorderedTrotterSource (N:=N) src
    let E' := disorderedTrotterTarget (N:=N) dst
    let J := disorderedTrotterCoupling (V:=V) (N:=N) j δ
    (∀ v,disorderedCrossingField Y w (-1) h v≤h₁ v) →
    (∀ v,disorderedCrossingField Y w (-1) h v≤h₂ v) →
    (∀ v,h₁ v≤disorderedCrossingField Y w 1 h v) →
    (∀ v,h₂ v≤disorderedCrossingField Y w 1 h v) →
    (∀ e t,|disorderedCenterLocalField x e src dst j h₁ t|≤K*4/((M:ℝ)*(n+1))) →
    (∀ e t,|disorderedCenterLocalField x e src dst j h₂ t|≤K*4/((M:ℝ)*(n+1))) →
    DisorderedDSSInput D E' J →
    (∀ τ : Fin M,∀ i,disorderedIsingZeroTwoPoint D E' J
      (disorderedTimeIndex τ (0:Fin (n+1)),x) (Y i) ≤ C*Real.exp (-(L:ℝ)/ξ)) →
    ∀ (F : (Fin N→Bool)→ℝ), (∀ v,|F v|≤1) →
      |disorderedLawMean (disorderedSpinNormalized (disorderedPhysicalTrotterWeight src dst j δ h₁))
        (F ∘ disorderedCenterProject x) -
       disorderedLawMean (disorderedSpinNormalized (disorderedPhysicalTrotterWeight src dst j δ h₂))
        (F ∘ disorderedCenterProject x)| ≤
      (2*(64*K*C)*(1+6*ξ)+2*disorderedColumnReconstructionConstant K g) *
        Real.exp (-(L:ℝ)/(3*ξ)) := by
  intro M N δ w D E' J h₁lo h₂lo h₁hi h₂hi hfield₁ hfield₂ hDSS hBG F hF
  have hM : 0<(M:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
  have hN : 0<(M:ℝ)*((n:ℝ)+1) := by positivity
  have hδ : 0<δ := div_pos hg hN
  have hδg : (M:ℝ)*(n+1)*δ=g := by dsimp only [δ]; field_simp
  have h₁f e t := hfield₁ e t
  have h₂f e t := hfield₂ e t
  simp_rw [mul_comm K (4:ℝ)] at h₁f h₂f
  have hFine := disorderedPhysicalWholePathInfluence x src dst j hj δ hδ h K hK Y h₁ h₂
    h₁lo h₂lo h₁hi h₂hi h₁f h₂f hDSS L hS (C*Real.exp (-(L:ℝ)/ξ)) (by positivity) hBG F hF
  rw [hδg] at hFine
  apply hFine.trans
  have hRec : 0≤disorderedColumnReconstructionConstant K g := by
    unfold disorderedColumnReconstructionConstant
    have hExp : 0≤Real.exp (8*K)-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
    have hTanh : 0≤Real.tanh g := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hg.le) (Real.cosh_pos _).le
    positivity
  have hh := disorderedGridChoice_balance (L:ℝ) ξ (64*K*C)
    (2*disorderedColumnReconstructionConstant K g) hξ (by positivity) (by positivity) (by positivity)
  rw [hMchoice]
  convert hh using 1 <;> ring
end TFIMCKG
