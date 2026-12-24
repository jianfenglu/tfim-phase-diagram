module

public import TFIMCKG.NewResults.Annulus.Layout
public import TFIMCKG.NewResults.Glue.Road
import TFIMCKG.OrderedFKIntrinsicEmbedding

/-!
# Spatial translations of the periodic donor

Appendix J.9.2–3, pp. 139–140, L5373–5396. On the finite mesh, translate
each spatial label and preserve its time. This preserves the parity and
reserve laws separately, as well as paths inside translated windows.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Wire

variable {w n M : ℕ} [NeZero w] [NeZero n] (z : CylinderVertex w n)

/-- Translate rods in both spatial directions without changing time. -/
def translateVertex : Equiv.Perm (GraphFKVertex (CylinderVertex w n) M) :=
  (Equiv.addRight z).prodCongr (Equiv.refl _)

@[simp] theorem translateVertex_apply (x : CylinderVertex w n) (t : Fin (M+1)) :
    translateVertex z (x,t) = (x+z,t) := rfl

/-- Move both families of forward bonds and all temporal edges. -/
def translateEdge : Equiv.Perm (CylinderMeshEdge w n M) :=
  let spatial := (Equiv.addRight z).sumCongr (Equiv.addRight z)
  (spatial.prodCongr (Equiv.refl _)).sumCongr (translateVertex z)

@[simp] theorem translateEdge_horizontal (x : CylinderVertex w n) (t : Fin (M+1)) :
    translateEdge z (.inl (.inl x,t)) = .inl (.inl (x+z),t) := rfl

@[simp] theorem translateEdge_vertical (x : CylinderVertex w n) (t : Fin (M+1)) :
    translateEdge z (.inl (.inr x,t)) = .inl (.inr (x+z),t) := rfl

@[simp] theorem translateEdge_temporal (x : CylinderVertex w n) (t : Fin (M+1)) :
    translateEdge z (.inr (x,t)) = .inr (x+z,t) := rfl

@[simp] theorem graphFKSrc_translateEdge (e : CylinderMeshEdge w n M) :
    graphFKSrc cylinderSrc (translateEdge z e) =
      translateVertex z (graphFKSrc cylinderSrc e) := by
  rcases e with ⟨x|x,t⟩ | v <;> rfl

@[simp] theorem graphFKDst_translateEdge (e : CylinderMeshEdge w n M) :
    graphFKDst cylinderDst (translateEdge z e) =
      translateVertex z (graphFKDst cylinderDst e) := by
  rcases e with ⟨⟨i,j⟩|⟨i,j⟩,t⟩ | ⟨x,t⟩
  · simp [graphFKDst,cylinderDst,finRotate_apply]
    exact Prod.ext (add_right_comm i z.1 1) rfl
  · simp [graphFKDst,cylinderDst,finRotate_apply]
    exact Prod.ext rfl (add_right_comm j z.2 1)
  · rfl

@[simp] theorem graphFKCoupling_translateEdge (K g : ℝ) (e : CylinderMeshEdge w n M) :
    graphFKCoupling M (cylinderCoupling K K K) g (translateEdge z e) =
      graphFKCoupling M (cylinderCoupling K K K) g e := by
  rcases e with ⟨x|x,t⟩ | ⟨x,t⟩ <;>
    simp [graphFKCoupling,cylinderCoupling,axialCoupling]

@[simp] theorem add_mem_centeredBox_add (x c : CylinderVertex w n) (r : ℕ) :
    x + z ∈ centeredBox (c + z) r ↔ x ∈ centeredBox c r := by
  simp only [centeredBox,Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub]

/-- Push forward a timed support by the spatial translation. -/
def translate : Equiv.Perm (CylinderMeshEdge w n M → Bool) :=
  (translateEdge z).arrowCongr (Equiv.refl _)

variable (U : CylinderMeshEdge w n M → Bool)

@[simp] theorem translate_translateEdge (e : CylinderMeshEdge w n M) :
    translate z U (translateEdge z e) = U e := by
  change U ((translateEdge z).symm (translateEdge z e)) = U e
  rw [Equiv.symm_apply_apply]

theorem translate_sup (W : CylinderMeshEdge w n M → Bool) :
    translate z (U ⊔ W) = translate z U ⊔ translate z W := rfl

/-- A path stays in the original window exactly when its translate stays
in the translated window. This includes the two endpoint tests. -/
theorem via_translate_iff {D D' : Set (CylinderVertex w n)}
    (hD : ∀ x, x ∈ D ↔ x + z ∈ D') (x y : GraphFKVertex (CylinderVertex w n) M) :
    Glue.Via (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (translate z U)
      (Prod.fst ⁻¹' D') (translateVertex z x) (translateVertex z y) ↔
    Glue.Via (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U (Prod.fst ⁻¹' D) x y := by
  have hc := orderedIntrinsicConnected_embedding
    (translateVertex z).toEmbedding (translateEdge z).toEmbedding
    (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (orderedAnnulusRegionMask (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (Prod.fst ⁻¹' D) U)
    (orderedAnnulusRegionMask (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (Prod.fst ⁻¹' D') (translate z U))
    (fun e => ⟨(graphFKSrc_translateEdge z e).symm,(graphFKDst_translateEdge z e).symm⟩)
    (fun e => by
      simp only [Equiv.toEmbedding_apply,orderedAnnulusRegionMask,translate_translateEdge]
      congr 1
      apply decide_eq_decide.mpr
      rw [graphFKSrc_translateEdge,graphFKDst_translateEdge]
      exact and_congr (hD _) (hD _))
    (fun e _ _ => (translateEdge z).surjective e) x y
  exact ⟨fun h => ⟨(hD _).mpr h.left,(hD _).mpr h.right,hc.mpr h.path⟩,
    fun h => ⟨(hD _).mp h.left,(hD _).mp h.right,hc.mp h.path⟩⟩

theorem via_translate_centeredBox_iff (c : CylinderVertex w n) (r : ℕ)
    (x y : GraphFKVertex (CylinderVertex w n) M) :
    Glue.Via (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (translate z U)
      (Prod.fst ⁻¹' centeredBox (c + z) r) (translateVertex z x) (translateVertex z y) ↔
    Glue.Via (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U
      (Prod.fst ⁻¹' centeredBox c r) x y :=
  via_translate_iff z U (fun a => (add_mem_centeredBox_add z a c r).symm) x y

/-- Each edge contributes at exactly the translates of its old endpoints,
including the two contributions of a loop. -/
@[simp] theorem binaryIncidence_translate (x : GraphFKVertex (CylinderVertex w n) M) :
    binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (binaryBit ∘ translate z U) (translateVertex z x) =
    binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ U) x := by
  simp only [binaryIncidence_apply,Finset.sum_filter,← Finset.sum_add_distrib]
  symm
  refine Fintype.sum_equiv (translateEdge z) _ _ fun e => ?_
  simp only [Function.comp_apply,translate_translateEdge,graphFKSrc_translateEdge,
    graphFKDst_translateEdge,Equiv.apply_eq_iff_eq]

@[simp] theorem binaryIncidence_translate_eq_zero_iff :
    binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (binaryBit ∘ translate z U) = 0 ↔
    binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ U) = 0 := by
  simp only [funext_iff,Pi.zero_apply]
  rw [← (translateVertex z).forall_congr_right]
  simp only [binaryIncidence_translate]

variable (K g : ℝ)

@[simp] theorem cycleMass_translate :
    cycleMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g) (translate z U) =
    cycleMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g) U := by
  simp only [cycleMass_eq,binaryIncidence_translate_eq_zero_iff]
  split
  · symm
    refine Fintype.prod_equiv (translateEdge z) _ _ fun e => ?_
    rw [translate_translateEdge,graphFKCoupling_translateEdge]
  · rfl

@[simp] theorem reserveWeight_translate :
    reserveWeight (graphFKCoupling M (cylinderCoupling K K K) g) (translate z U) =
    reserveWeight (graphFKCoupling M (cylinderCoupling K K K) g) U := by
  symm
  unfold reserveWeight
  refine Fintype.prod_equiv (translateEdge z) _ _ fun e => ?_
  rw [translate_translateEdge,graphFKCoupling_translateEdge]

private theorem donorMass_reindex {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)
    (p : Equiv.Perm (E → Bool))
    (hc : ∀ Q, cycleMass s d J (p Q) = cycleMass s d J Q)
    (hr : ∀ ω, reserveWeight J (p ω) = reserveWeight J ω)
    (hs : ∀ Q ω, p (Q ⊔ ω) = p Q ⊔ p ω) (A : (E → Bool) → Prop) :
    donorMass s d J (fun U => A (p U)) = donorMass s d J A := by
  classical
  unfold donorMass
  apply congrArg (· / _)
  refine Fintype.sum_equiv p _ _ fun Q => ?_
  rw [hc]
  apply congrArg (cycleMass s d J Q * ·)
  refine Fintype.sum_equiv p _ _ fun ω => ?_
  simp only [hr,hs]

/-- A test of the donor support has the same mass after any spatial
translation. The normalization does not depend on the test. -/
theorem donorMass_translate (A : (CylinderMeshEdge w n M → Bool) → Prop) :
    donorMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g) (fun U => A (translate z U)) =
    donorMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g) A :=
  donorMass_reindex _ _ _ (translate z) (fun Q => cycleMass_translate z Q K g)
    (fun ω => reserveWeight_translate z ω K g) (translate_sup z) A

end TFIMCKG.Wire
