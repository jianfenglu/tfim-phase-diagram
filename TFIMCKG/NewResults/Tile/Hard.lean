module

public import TFIMCKG.NewResults.Tile.Failure
public import TFIMCKG.NewResults.Tile.Arm
public import TFIMCKG.NewResults.Tile.Critical

/-!
# A hard-direction crossing from small elbow winding

Appendix J.8.1, L5283–5294. The event concerns an a by b rectangle
in the free four-tile elbow graph. No outside edge of the rectangle
can be used in its longitudinal crossing. The critical constant is
chosen after fixing T and before the width b and time mesh.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open FourTiles Filter
open scoped Classical

variable (a b M : ℕ) [NeZero (a+b+a)]

def plusArmFailure (K g : ℝ) (i : Fin 4) :=
  fkFailure (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (plusBottom a b M) (plusLeft a b M) (plusTileCoupling a b M K g)
    (plusJoint b M K) (plusArmCrossing a b M) i

theorem plusArmFailure_le {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin 4) :
    plusArmFailure a b M K g i ^ 4 ≤ plusSeparated a b M K g / plusTotal a b M K g false :=
  fkFailure_pow_four_le (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (plusBottom a b M) (plusLeft a b M) (plusArmCrossing a b M)
    (plusTileCoupling_nonneg a b M hK hg) (plusJoint_nonneg b M hK)
    (plusArmCrossing_mono a b M)
    (fun _ hp => plusArmCrossing_of_portConnection a b M ha hb hp) i

/-- Both inequalities in (J.32), with the odd mass normalized by
the full elbow partition. Every copy has the same bound. -/
theorem critical_elbow_arm_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) {T : ℕ} (hT : 1 ≤ T) :
    let K := tfimThermalCriticalCoupling g
    ∃ η : ℝ, 0 < η ∧ ∀ b : ℕ, 1 ≤ b → ∀ᶠ M : ℕ in atTop, ∀ [NeZero (T*b+b+T*b)]
      (i : Fin 4),
      plusArmFailure (T*b) b M K g i ^ 4 ≤
        plusSeparated (T*b) b M K g / plusTotal (T*b) b M K g false ∧
      plusSeparated (T*b) b M K g / plusTotal (T*b) b M K g false ≤
        η⁻¹ * (plusOdd (T*b) b M K g false / plusTotal (T*b) b M K g false) := by
  intro K
  obtain ⟨η,hη,he⟩ := critical_plus_comparison_of_inputs hBG g hg T
  refine ⟨η,hη,fun b hb => ?_⟩
  filter_upwards [he b hb] with M hm inst i
  obtain ⟨hs,_,ho,hw,_⟩ := hm
  refine ⟨plusArmFailure_le _ _ _ (tfim_thermalCriticalCoupling_pos hg.le).le hg
    (Nat.mul_pos hT hb) hb i,?_⟩
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (plusTotal_pos _ _ _ _ _ _).le
  exact (le_inv_mul_iff₀ hη).mpr
    ((mul_le_mul_of_nonneg_left hs hη.le).trans (ho.trans hw))

end TFIMCKG
