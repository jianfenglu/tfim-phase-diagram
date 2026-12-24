module
public import TFIMCKG.OrderedSignedWorldlineLimit

/-! The sole measure registration for the mesh is the zero-spatial
periodic one-site bridge law. Every signed boundary reweighting is then
an algebraic identity with exactly the right normalizer. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators

variable {Ω V E H : Type*} [MeasurableSpace Ω]
variable [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [Fintype H]

def OrderedWorldlineUnweightedMeshRegistration
    (ν : Measure Ω) (path : Ω→V→ℝ→Bool) (s d : E→V) (g : ℝ) : Prop :=
  ∀ M (F : SpinConfig (GraphFKVertex V M)→ℝ),
    (∫ω,F (orderedWorldlineRead path M ω) ∂ν) =
      disorderedIsingMean (graphFKSrc s) (graphFKDst d)
        (graphFKCoupling M (fun _=>0) g) (fun _=>0) F

private def orderedWorldlineMeshSpatialDirection (M : ℕ) (K : ℝ) :
    GraphFKEdge V E M→ℝ := Sum.elim (fun _=>K/((M:ℝ)+1)) (fun _=>0)

private theorem orderedWorldline_mesh_field_energy (M : ℕ) (K : ℝ) (collar : H→V)
    (B : H→Fin (M+1)→Bool) (a : SpinConfig (GraphFKVertex V M)) :
    (∑ x,orderedSignedWorldlineMeshField M K collar B x*spin (a x)) =
      ∑ h,∑ j : Fin (M+1),K/((M:ℝ)+1)*spin (a (collar h,j))*spin (B h j) := by
  let q := K/((M:ℝ)+1)
  let T (x : V) (j : Fin (M+1)) (h : H) :=
    (if collar h=x then q*spin (B h j) else 0)*spin (a (x,j))
  have h₀ :
      (∑ x,orderedSignedWorldlineMeshField M K collar B x*spin (a x))=
        ∑ x : V,∑ j : Fin (M+1),∑ h : H,T x j h := by
    rw [Fintype.sum_prod_type]
    simp only [orderedSignedWorldlineMeshField,Finset.sum_mul,T,q]
  rw [h₀]
  calc
    _ = ∑ x : V,∑ h : H,∑ j : Fin (M+1),T x j h :=
      Finset.sum_congr rfl (fun x _=>Finset.sum_comm)
    _ = ∑ h : H,∑ x : V,∑ j : Fin (M+1),T x j h := Finset.sum_comm
    _ = ∑ h : H,∑ j : Fin (M+1),∑ x : V,T x j h :=
      Finset.sum_congr rfl (fun h _=>Finset.sum_comm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (collar h)]
      · simp [T,q]
        ring
      · intro x _ hx
        simp [T,Ne.symm hx]
      · simp

private theorem orderedWorldline_mesh_weight_ratio (M : ℕ) (s d : E→V) (collar : H→V)
    (K g : ℝ) (ext : H→ℝ→Bool) (a : SpinConfig (GraphFKVertex V M)) :
    disorderedIsingWeight (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _=>K) g)
      (orderedSignedWorldlineMeshField M K collar (fun h j=>ext h (orderedWorldlineStepTime M j))) a =
    disorderedIsingWeight (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _=>0) g)
      (fun _=>0) a * Real.exp (orderedWorldlineSignedMeshEnergy M s d collar K ext a) := by
  have hJ : graphFKCoupling (V:=V) (E:=E) M (fun _=>K) g =
      graphFKCoupling M (fun _=>0) g + orderedWorldlineMeshSpatialDirection M K := by
    funext e
    rcases e with ⟨i,j⟩|⟨x,j⟩ <;>
      simp [graphFKCoupling,orderedWorldlineMeshSpatialDirection]
  have hS : (∑ e : GraphFKEdge V E M,orderedWorldlineMeshSpatialDirection M K e*
      spin (a (graphFKSrc s e))*spin (a (graphFKDst d e))) =
      ∑ e,∑ j : Fin (M+1), K/((M:ℝ)+1)*spin (a (s e,j))*spin (a (d e,j)) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp [orderedWorldlineMeshSpatialDirection,graphFKSrc,graphFKDst]
  unfold disorderedIsingWeight orderedWorldlineSignedMeshEnergy
  rw [hJ,orderedSpinWeight_add,orderedWorldline_mesh_field_energy,Real.exp_add]
  simp only [orderedSpinFieldTilt,hS,zero_mul,Finset.sum_const_zero,Real.exp_zero,mul_one]
  ring

private theorem orderedWorldline_mesh_mean_ratio (M : ℕ) (s d : E→V) (collar : H→V)
    (K g : ℝ) (ext : H→ℝ→Bool) (F : SpinConfig (GraphFKVertex V M)→ℝ) :
    orderedSignedWorldlineMeshMean M s d collar K g
      (fun h j=>ext h (orderedWorldlineStepTime M j)) F =
      disorderedIsingMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _=>0) g)
        (fun _=>0) (fun a=>Real.exp (orderedWorldlineSignedMeshEnergy M s d collar K ext a)*F a) /
      disorderedIsingMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _=>0) g)
        (fun _=>0) (fun a=>Real.exp (orderedWorldlineSignedMeshEnergy M s d collar K ext a)) := by
  let w := disorderedIsingWeight (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _=>0) g) (fun _=>0)
  let L (a : SpinConfig (GraphFKVertex V M)) := Real.exp (orderedWorldlineSignedMeshEnergy M s d collar K ext a)
  have hpos : 0<∑ a,w a := Finset.sum_pos (fun a _ =>
    disorderedIsingWeight_pos _ _ _ _ a) Finset.univ_nonempty
  unfold orderedSignedWorldlineMeshMean disorderedIsingMean disorderedLawMean disorderedSpinNormalized
  simp_rw [orderedWorldline_mesh_weight_ratio]
  change (∑ a,w a*L a/(∑ b,w b*L b)*F a) =
    (∑ a,w a/(∑ b,w b)*(L a*F a))/(∑ a,w a/(∑ b,w b)*L a)
  simp_rw [div_mul_eq_mul_div,←Finset.sum_div,div_div_div_cancel_right₀ hpos.ne']
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem orderedWorldlineSignedMeshRegistration_of_unweighted
    (ν : Measure Ω) (path : Ω→V→ℝ→Bool) (s d : E→V) (collar : H→V)
    (K g : ℝ) (ext : H→ℝ→Bool)
    (h0 : OrderedWorldlineUnweightedMeshRegistration ν path s d g) :
    OrderedWorldlineSignedMeshRegistration ν path s d collar K g ext := by
  intro M F
  unfold orderedWorldlineTiltMean
  rw [h0 M (fun a=>Real.exp (orderedWorldlineSignedMeshEnergy M s d collar K ext a)*F a),
    h0 M (fun a=>Real.exp (orderedWorldlineSignedMeshEnergy M s d collar K ext a))]
  exact orderedWorldline_mesh_mean_ratio M s d collar K g ext F

end TFIMCKG
