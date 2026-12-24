module
public import TFIMCKG.DisorderedConditionalTrotterChart
public import TFIMCKG.DisorderedPhysicalResampleIdentity
/-! On an explicit local geometric bond chart the resampling law is
the normalized Trotter center marginal with the test sites pinned and
collar signs retained. This gives the actual guarded split under the
corresponding finite-grid whole-path estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical Matrix

variable {L M : ℕ} {E Pn Cl : Type*} [Fintype E] [Fintype Pn] [Fintype Cl]
local notation "X" => (Fin (M+1)→Bool)

set_option maxHeartbeats 500000 in
theorem disorderedPhysicalGuardedSplit_at_chart
    (bnd : Boundary) (U : Finset (Site L)) (P : Finset U) (x : P)
    (T D : Finset U) (hT : ∀ y∈T,y∉P)
    (hSep : ∀ e∈disorderedTouchedBonds bnd (P.image Subtype.val),e⊆U)
    (src dst : E→P) (pin : Pn→P) (collar : Cl→P)
    (pinOut : Pn→SpinOutside P) (collarOut : Cl→SpinOutside P)
    (hPin : ∀ z,(pinOut z).1∈T) (hCollar : ∀ z,(collarOut z).1∈D)
    (ledger : (E ⊕ (Pn ⊕ Cl)) ≃ {e // e∈disorderedTouchedBonds bnd (P.image Subtype.val)})
    (hI : ∀ e,(ledger (.inl e)).1={ (src e).1.1, (dst e).1.1 })
    (hP : ∀ z,(ledger (.inr (.inl z))).1={ (pin z).1.1, (pinOut z).1.1 })
    (hC : ∀ z,(ledger (.inr (.inr z))).1={ (collar z).1.1, (collarOut z).1.1 })
    (K g p : ℝ) (hg : 0<g) (hp : 0<p) (hp1 : p<1)
    (V₁ V₂ : SpinCutMatrix (SpinOutside U)) (base : U→X) (f : (U→X)→ℝ)
    (hF : disorderedSupported (insert x.1 T) f) (hNorm : ∀ u,|f u|≤1) :
    let t := ((M:ℝ)+1)⁻¹
    let B (q : T→X) (d : D→X) :=
      disorderedPhysicalTrotterWeight src dst (fun _=>t*K) (t*g)
        (fun i=>disorderedSignedSpatialField pin (t*K) (fun j z=>q ⟨_,hPin z⟩ j) i+
          disorderedSignedSpatialField collar (t*K) (fun j z=>d ⟨_,hCollar z⟩ j) i)
    (∀ q d e (H : X→ℝ),(∀ u,|H u|≤1) →
      |disorderedLawMean (disorderedSpinNormalized (B q d)) (fun s=>H (fun j=>s (j,x)))-
        disorderedLawMean (disorderedSpinNormalized (B q e)) (fun s=>H (fun j=>s (j,x)))|≤p) →
    let Λ := disorderedPhysicalPathFunctional bnd U K g V₁ M-disorderedPhysicalPathFunctional bnd U K g V₂ M
    ∃ f₀ f₁ : (U→X)→ℝ,
      (∀ u,|f₀ u|≤1) ∧ (∀ u,|f₁ u|≤1) ∧
      disorderedSupported T f₀ ∧ disorderedSupported (T∪D) f₁ ∧
      Λ f=((1-p:ℝ):ℂ)*Λ f₀+(p:ℂ)*Λ f₁ := by
  intro t B hCmp Λ
  let center (s : SpinConfig (Fin (M+1)×P)) : X := fun j=>s (j,x)
  let Q (q : T→X) (d : D→X) := disorderedFiniteMarginal (disorderedSpinNormalized (B q d)) center
  have hQ (q : T→X) (d : D→X) : disorderedFiniteLaw (Q q d) := by
    apply disorderedFiniteMarginal_law (disorderedSpinNormalized_law _ _)
    intro s
    unfold B disorderedPhysicalTrotterWeight
    have ht : 0<t := by dsimp [t];positivity
    have htr (a b : Bool) : 0<transverseKernelFactor (t*g) a b := by
      unfold transverseKernelFactor
      split
      · exact Real.cosh_pos _
      · exact Real.sinh_pos_iff.mpr (mul_pos ht hg)
    exact mul_pos (mul_pos (Finset.prod_pos fun _ _=>Finset.prod_pos fun _ _=>Real.exp_pos _)
      (Finset.prod_pos fun _ _=>Finset.prod_pos fun _ _=>htr _ _)) (Real.exp_pos _)
  have hInfluence (q : T→X) (d e : D→X) (H : X→ℝ) (hh : ∀ u,|H u|≤1) :
      |disorderedLawMean (Q q d) H-disorderedLawMean (Q q e) H|≤p := by
    simp only [Q,disorderedLawMean_marginal]
    exact hCmp q d e H hh
  have hLink (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
      let u := disorderedTransposePath (disorderedPathJoin P a b)
      disorderedFiniteMarginal
        (fun z=>disorderedWorldlineProb (disorderedPhysicalCondWeight bnd U P K g t) z b)
        (fun z j=>z j x)=Q (disorderedRestrict T u) (disorderedRestrict D u) := by
    intro u
    have hPath (y : SpinOutside P) (j : Fin (M+1)) : u y.1 j=b j y :=
      congrArg (fun z : SpinConfig P × SpinConfig (SpinOutside P)=>z.2 y)
        ((spinRegisterSplit P).apply_symm_apply (a j,b j))
    have hPin' (j : Fin (M+1)) (z : Pn) :
        disorderedRestrict T u ⟨_,hPin z⟩ j=b j (pinOut z) := hPath (pinOut z) j
    have hCollar' (j : Fin (M+1)) (z : Cl) :
        disorderedRestrict D u ⟨_,hCollar z⟩ j=b j (collarOut z) := hPath (collarOut z) j
    funext y
    let H (z : X) := if z=y then (1:ℝ) else 0
    have hm (ν : X→ℝ) : disorderedLawMean ν H=ν y := by
      simp only [disorderedLawMean,H,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [←hm (Q _ _),←hm (disorderedFiniteMarginal _ _)]
    have h := disorderedConditionalCenterMean_eq_trotter bnd U P src dst pin collar pinOut collarOut
      ledger hI hP hC K g t b x H
    simp only [Q,disorderedLawMean_marginal]
    unfold B
    simp_rw [hPin',hCollar']
    simpa only [disorderedLawMean_marginal, Function.comp_def, center] using h
  let H (q : T→X) (v : X) := f (disorderedFillLocalTest T x.1 base q v)
  let test (u : U→X) := disorderedResampleReadout Q H (disorderedRestrict T u) (disorderedRestrict D u)
  have hID (V : SpinCutMatrix (SpinOutside U)) :
      disorderedPhysicalPathFunctional bnd U K g V M f=disorderedPhysicalPathFunctional bnd U K g V M test :=
    disorderedPhysicalPathFunctional_resample bnd U P x T D hT hSep K g hg.le V base f hF Q hLink
  obtain ⟨f₀,f₁,hs₀,hs₁,hn₀,hn₁,hTest⟩ := disorderedResample_supported T D Q hQ p hp hp1 hInfluence
    H (fun _ _=>hNorm _) (disorderedRestrict D base)
  refine ⟨f₀,f₁,hn₀,hn₁,hs₀,hs₁,?_⟩
  have hFun : test=(1-p) • f₀+p • f₁ := funext hTest
  have hΛ : Λ f=Λ test := by
    change disorderedPhysicalPathFunctional bnd U K g V₁ M f-
      disorderedPhysicalPathFunctional bnd U K g V₂ M f=_
    rw [hID V₁,hID V₂]
    rfl
  rw [hΛ,hFun,map_add,map_smul,map_smul]
  rfl

end TFIMCKG
