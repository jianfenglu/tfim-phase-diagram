module
public import TFIMCKG.ExteriorTiltedSlabPhysicalStep
public import TFIMCKG.ExteriorTiltedPhysicalSlabSupport
public import TFIMCKG.ExteriorTiltedUniformSlabs
public import TFIMCKG.ExteriorTiltedProductVacuum
import all TFIMCKG.ExteriorCommonCollarCut

/-! Actual exterior tilt witnesses along the increasing planar mesh.
No attainment of a supremum is used. The fields at each junction are
literally the previous slab's Hermitian terminal field. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {L : ℕ}

def ExteriorTiltPhysicalField (b : Boundary) (i : Site L) (r : ℕ) :=
  {F : SpinCutMatrix (Site L) // F.IsHermitian ∧
    F∈spinCutAlgebra ((spinLightConeBall b i r:Set (Site L))ᶜ)}

private theorem exterior_tilt_same_gibbs_vector
    {A B : SpinCutMatrix (Site L)} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A=B) :
    gaussianVectorizeEquiv _ (gibbsSqrt A hA)=gaussianVectorizeEquiv _ (gibbsSqrt B hB) := by
  subst B
  rfl

set_option maxHeartbeats 800000 in
theorem exterior_tilted_physical_mesh
    (b : Boundary) (i : Site L) (R W : ℕ) (hW : 0<W) (hR : 4*W≤R)
    (K g : ℝ→ℝ) (U : ℝ→ExteriorLROp (Site L))
    (hK₀ : K 0=0) (hg₀ : g 0=0) (hU₀ : U 0=1)
    (τ a e : ℝ) (hτ : 0≤τ) (ha : 0≤a) (he : 0≤e) :
    let N := exteriorTiltSlabCount R W
    let dt := τ/(N:ℝ)
    let rad := exteriorTiltSlabRadius R W
    let time (k : ℕ) := (k:ℝ)*dt
    let D u := U u*exteriorTiltVacuumComplement i*star (U u)
    (∀ k<N,∀F : ExteriorTiltPhysicalField b i (rad (k+1)),
      let J := exteriorTiltLabelsMeeting b (spinLightConeBall b i (rad k))
      let Q := exteriorTiltTrimHamiltonian J (exteriorTiltPhysicalTerm K g) F.val (time (k+1))
      let hQ u := exterior_tilt_trim_hermitian J (exteriorTiltPhysicalTerm K g) F.val (time (k+1)) u F.property.1
        (fun j s=>cutTerm_isHermitian (K s) (g s) j)
      let z u := D u (gaussianVectorizeEquiv _ (gibbsSqrt (Q u) (hQ u)))
      ‖z (time (k+1))‖≤(‖z (time k)‖+dt*e)*Real.exp (dt*a)) →
    ∀F : ExteriorTiltPhysicalField b i R,
      ‖D τ (gaussianVectorizeEquiv _ (gibbsSqrt
        (hamiltonian L b (K τ) (g τ)+F.val)
        ((hamiltonian_isHermitian L b (K τ) (g τ)).add F.property.1)))‖≤τ*e*Real.exp (τ*a) := by
  intro N dt rad time D hStep F
  obtain ⟨hRad₀,hRadN,hRad⟩ := exterior_tilt_mesh_radius R W hW
  obtain ⟨_hN,hDt,hTimeN,_hTime⟩ := exterior_tilt_mesh_time R W hW hR τ hτ
  change rad N=R at hRadN
  change time N=τ at hTimeN
  have hRad₀' : 0<rad 0 := by
    change R≤2*rad 0 at hRad₀
    omega
  let P (k : ℕ) := ExteriorTiltPhysicalField b i (rad k)
  let obs (k : ℕ) (F : P k) :=
    ‖D (time k) (gaussianVectorizeEquiv _ (gibbsSqrt
      (hamiltonian L b (K (time k)) (g (time k))+F.val)
      ((hamiltonian_isHermitian L b (K (time k)) (g (time k))).add F.property.1)))‖
  have h0 (G : P 0) : obs 0 G≤0 := by
    have ht : time 0=0 := by simp [time]
    have hH : hamiltonian L b (K (time 0)) (g (time 0))+G.val=G.val := by
      simp [ht,hK₀,hg₀,hamiltonian]
    have hEq := exterior_tilt_same_gibbs_vector
      ((hamiltonian_isHermitian L b (K (time 0)) (g (time 0))).add G.property.1)
      G.property.1 hH
    have hc : i∉((spinLightConeBall b i (rad 0):Set (Site L))ᶜ) := by
      intro hi
      exact hi (Finset.mem_coe.mpr (mem_spinLightConeBall_center b i hRad₀'))
    have hv := exterior_tilt_product_vacuum_initial i G.property.1 G.property.2 hc
    unfold obs
    rw [hEq]
    simp [D,ht,hU₀,hv]
  have hstep : ∀ k<N,∀ G : P (k+1),∃ G' : P k,
      obs (k+1) G≤(obs k G'+dt*e)*Real.exp (dt*a) := by
    intro k hk G
    let J := exteriorTiltLabelsMeeting b (spinLightConeBall b i (rad k))
    let terms := exteriorTiltPhysicalTerm (L:=L) (b:=b) K g
    let Q := exteriorTiltTrimHamiltonian J terms G.val (time (k+1))
    let hQ u := exterior_tilt_trim_hermitian J terms G.val (time (k+1)) u G.property.1
      (fun j s=>cutTerm_isHermitian (K s) (g s) j)
    have hkR : rad (k+1)=rad k+W := (hRad k hk).1
    have hBall : (spinLightConeBall b i (rad k):Set (Site L))⊆spinLightConeBall b i (rad (k+1)) := by
      intro x hx
      apply (mem_spinLightConeBall_iff_dist b i x (rad (k+1))).mpr
      have h := (mem_spinLightConeBall_iff_dist b i x (rad k)).mp hx
      omega
    have hGext : G.val∈spinCutAlgebra ((spinLightConeBall b i (rad k):Set (Site L))ᶜ) :=
      exterior_spinCut_mono (compl_subset_compl.mpr hBall) G.property.2
    obtain ⟨hG₀,hIni⟩ := exterior_tilt_slab_unremoved_field K g i i (rad k) (rad k) G.val
      (time (k+1)) (time k) (by simp) hGext
    let G₀ := G.val+∑j,if j∈J then 0 else terms j (time (k+1))-terms j (time k)
    have hG₀H : G₀.IsHermitian := by
      unfold G₀
      apply G.property.1.add
      change IsSelfAdjoint _
      apply isSelfAdjoint_sum
      intro j _
      by_cases hj : j∈J
      · simp [hj,IsSelfAdjoint]
      · simp only [hj,ite_false]
        exact (cutTerm_isHermitian (K (time (k+1))) (g (time (k+1))) j).sub
          (cutTerm_isHermitian (K (time k)) (g (time k)) j)
    let G' : P k := ⟨G₀,hG₀H,hG₀⟩
    have hEnd : Q (time (k+1))=hamiltonian L b (K (time (k+1))) (g (time (k+1)))+G.val := by
      unfold Q
      rw [exterior_tilt_trim_endpoint]
      exact congrArg (fun A=> A+G.val) (exterior_all_term_labels L b (K (time (k+1))) (g (time (k+1))))
    have hiEq := exterior_tilt_same_gibbs_vector (hQ (time k))
      ((hamiltonian_isHermitian L b (K (time k)) (g (time k))).add G'.property.1) hIni
    have hfEq := exterior_tilt_same_gibbs_vector (hQ (time (k+1)))
      ((hamiltonian_isHermitian L b (K (time (k+1))) (g (time (k+1)))).add G.property.1) hEnd
    have hs := hStep k hk G
    dsimp only at hs
    change ‖D (time (k+1)) (gaussianVectorizeEquiv _ (gibbsSqrt (Q (time (k+1))) (hQ (time (k+1)))))‖ ≤
      (‖D (time k) (gaussianVectorizeEquiv _ (gibbsSqrt (Q (time k)) (hQ (time k))))‖ + dt*e)*Real.exp (dt*a) at hs
    rw [hiEq,hfEq] at hs
    exact ⟨G',hs⟩
  have hOut := exterior_tilt_planar_mesh_iterate obs R W hW hR τ a e hτ ha he h0 hstep
  have hGoal (G : ExteriorTiltPhysicalField b i R) :
      ‖D τ (gaussianVectorizeEquiv _ (gibbsSqrt (hamiltonian L b (K τ) (g τ)+G.val)
          ((hamiltonian_isHermitian L b (K τ) (g τ)).add G.property.1)))‖≤τ*e*Real.exp (τ*a) := by
    change ∀ G : P N,obs N G≤τ*e*Real.exp (τ*a) at hOut
    unfold P obs at hOut
    rw [hRadN,hTimeN] at hOut
    exact hOut G
  exact hGoal F

end TFIMCKG
