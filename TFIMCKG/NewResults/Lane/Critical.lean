module

public import TFIMCKG.NewResults.Lane.Budget
public import TFIMCKG.NewResults.Annulus.Fixed

/-!
# A uniform annular donor at criticality

Appendix J.8.1–4, L5279–5349. If the odd probability had no eventual
lower bound at the chosen aspect, the arm tests could be made as
accurate as required on the same meshes as the square anchor. The
joint upper estimate would contradict the anchor.
-/

public noncomputable section
namespace TFIMCKG
open Filter Lane
open scoped Classical

theorem critical_annular_odd_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    AnnularOddBound (tfimThermalCriticalCoupling g) g := by
  let K := tfimThermalCriticalCoupling g
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨δ,A,hδ,hA,ha⟩ := critical_square_anchor_of_inputs hBG g hg
  obtain ⟨m,hm,hcoins⟩ := exists_twoTarget_trials hg hδ
  obtain ⟨n,hn,ε,hε,hcost⟩ := small_cost (120*A) m K g hδ
  let T := aspect A m n
  have hT : 2 ≤ T := aspect_large hA hm hn
  apply (annularOddBound_iff _ _).mpr
  refine ⟨T,hT,?_⟩
  by_contra hf
  let test (b M : ℕ) :=
    let L := 12*T*b
    let s := graphFKSrc (M := M) (cylinderSrc (w := L) (h := L))
    let t := graphFKDst (M := M) (cylinderDst (w := L) (h := L))
    let J := graphFKCoupling (V := CylinderVertex L L) M
      (cylinderCoupling (w := L) (h := L) K K K) g
    1 ≤ b ∧ δ ≤ augmentedParityMass s t J (fun P U =>
      PhysicalSpan (L/A-1) P ∧ FlatBoth s t (transverseSwap L L M) (horizontalSwap L L M) U)
  have ht : ∀ᶠ b : ℕ in atTop, ∀ᶠ M : ℕ in atTop, test b M := by
    filter_upwards [eventually_ge_atTop 1] with b hb
    exact (ha (12*T*b) (dimensions hA hm hn hb).2.1).mono fun _ h => ⟨hb,h⟩
  obtain ⟨b,hb⟩ := (critical_smallArmTests_of_inputs hBG g hg hT hf hε test ht).exists
  obtain ⟨M,⟨hb,ha'⟩,ht'⟩ := hb.exists
  have hu : 0 < T*b := Nat.mul_pos (by omega) hb
  have : NeZero (T*b+b+T*b) := ⟨by omega⟩
  have : NeZero (12*T*b) := ⟨by rw [mul_assoc]; omega⟩
  obtain ⟨hN,_,hs,hr,hd⟩ := dimensions hA hm hn hb
  have h := joint_upper hK hg hN (Nat.mul_assoc 12 T b) hs hb hn hr hd le_rfl ht'.2
  have hu' := ha'.trans h
  exact (not_lt_of_ge hu') ((add_lt_add hcoins hcost).trans (by linarith only [hδ]))

end TFIMCKG
