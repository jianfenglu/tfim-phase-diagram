module
public import TFIMCKG.ExteriorLRFlowCLM
public import TFIMCKG.ExteriorLRShellInteraction
public import TFIMCKG.ExteriorLRPairedBallApprox

/-! Concrete forward Heisenberg localization on the physical open or
periodic TFIM box from a finite layered supported decomposition of the
literal path generator. The Pauli twirl and recurrence are consumed, not
reproved. The arbitrary-tilt LPPL supply enters earlier in constructing
the transport sources, not in this LR step. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

theorem exterior_tfim_lr_flow_ball_of_shells
    (m : ℕ) (κ J₀ : ℝ) (hκ : 0<κ) (hJ₀ : 0≤J₀) :
    ∃ C₀ : ℝ,0≤C₀ ∧ ∀ (L : ℕ) (b : Boundary)
      {q : Type} [Fintype q] (i : q→Site L) (N : ℕ)
      (U T : ℝ→ExteriorLROp (Site L)) (Φ : Fin N×q→ℝ→ExteriorLROp (Site L)),
      (∀v,(Finset.univ.filter (fun x:q=>i x=v)).card≤m) →
      U 0=1 →
      (∀s∈Icc (0:ℝ) 1,HasDerivWithinAt U (T s*U s) (Icc (0:ℝ) 1) s) →
      (∀s∈Icc (0:ℝ) 1,star (U s)*U s=1 ∧ U s*star (U s)=1) →
      (∀s∈Icc (0:ℝ) 1,T s=∑a,Φ a s) →
      (∀a,ContinuousOn (Φ a) (Icc (0:ℝ) 1)) →
      (∀a,∀s∈Icc (0:ℝ) 1,star (Φ a s)=-Φ a s) →
      (∀a,∀s∈Icc (0:ℝ) 1,‖Φ a s‖≤J₀*Real.exp (-κ*Real.sqrt (Real.sqrt (a.1.val:ℝ)))) →
      (∀a,∀s∈Icc (0:ℝ) 1,
        exteriorDoubledLocalCLM (spinLightConeBall b (i a.2) a.1.val:Set _) (Φ a s)) →
      ∀ (X : Finset (Site L)) (l : ℕ),0<l→
        ∀ (A : ExteriorLROp (Site L)),
          exteriorDoubledLocalCLM (X:Set (Site L)) A →
          ∀ t∈Icc (0:ℝ) 1,
          let S := exteriorLRSpinNeighborhood b X l
          let D := star (U t)*A*U t
          let V := exteriorLRPairedTwirl S D
          exteriorDoubledLocalCLM (S:Set (Site L)) V ∧
          ‖D-V‖≤ C₀*(X.card:ℝ)*‖A‖*
            Real.exp (-(κ/4)*Real.sqrt (Real.sqrt (l:ℝ))) := by
  obtain ⟨P,hP,hMass⟩ := exterior_tfim_lr_polynomial_mass
  obtain ⟨D,hD,hBudget⟩ := exterior_lr_uniform_layer_budget κ hκ
  let I := (m:ℝ)*J₀*D
  let C := max 1 (32*P)
  let a := κ/4
  have hI : 0≤I := by unfold I;positivity
  have hC : 1≤C := le_max_left ..
  have ha : 0≤a := by unfold a;positivity
  let C₀ := 2*P*Real.exp (2*I*C)
  refine ⟨C₀,by unfold C₀;positivity,?_⟩
  intro L b q _ i N U T Φ hMult hU0 hU hUnit hSum hΦc hΦs hΦn hΦloc X l hl A hA t ht S M V
  let Z (a : Fin N×q) := spinLightConeBall b (i a.2) a.1.val
  let Jl (l : ℕ) := J₀*Real.exp (-κ*Real.sqrt (Real.sqrt (l:ℝ)))
  let J (a : Fin N×q) := Jl a.1.val
  let F (u v : Site L) := exteriorLRWeight a ((tfimCutGraph L b).dist u v:ℝ)
  have hJ (j : Fin N×q) : 0≤J j := mul_nonneg hJ₀ (Real.exp_pos _).le
  have hF (u v : Site L) : 0≤F u v := exterior_lr_weight_nonneg _ _ (Nat.cast_nonneg _)
  have hDom (u v : Site L) : (∑ j,if u∈Z j ∧ v∈Z j then J j else 0)≤I*F u v := by
    rw [Fintype.sum_prod_type]
    change (∑ l : Fin N,∑ x : q,if u∈spinLightConeBall b (i x) l.val ∧
      v∈spinLightConeBall b (i x) l.val then Jl l.val else 0)≤_
    rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => ∑ x : q, if u∈spinLightConeBall b (i x) l ∧
      v∈spinLightConeBall b (i x) l then Jl l else 0) N]
    exact exterior_lr_tfim_shell_kernel_bound b i m N hMult (fun _ l=>Jl l) J₀ κ D hJ₀ hκ.le
      (fun _ _=>le_rfl) (hBudget N) u v
  have hConv (u v : Site L) : (∑ w,F u w*F w v)≤C*F u v := by
    apply (exterior_lr_weight_convolution (fun u v : Site L=>((tfimCutGraph L b).dist u v:ℝ)) a P ha
      (fun _ _=>Nat.cast_nonneg _) (fun u v=>by exact_mod_cast (tfimCutGraph L b).dist_comm (u:=u) (v:=v))
      (fun u v w=>by exact_mod_cast (tfimCutGraph_reachable b u w).dist_triangle_left v)
      (hMass L b) u v).trans
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (hF u v)
  have hXS : X⊆S := by
    intro x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨x,hx,(mem_spinLightConeBall_iff_dist b x x l).mpr ?_⟩
    simpa using hl
  have hXS' : Disjoint X Sᶜ := by
    rw [Finset.disjoint_left]
    exact fun x hx hx'=>Finset.mem_compl.mp hx' (hXS hx)
  let c := 2*‖A‖*Real.exp (2*t*I*C)
  have hcomm (B : ExteriorLROp (Site L)) (hB : exteriorDoubledLocalCLM ((S:Set (Site L))ᶜ) B)
      (hn : ‖B‖≤1) : ‖M*B-B*M‖≤c*(∑u∈X,∑v∈Sᶜ,F u v) := by
    have hb : exteriorDoubledLocalCLM (↑(Sᶜ):Set (Site L)) B := by simpa only [Finset.coe_compl] using hB
    have he := exterior_lr_clm_flow_kernel U T Φ Z J hJ hU0 hU hUnit hSum hΦc hΦs hΦn hΦloc
      F I C hI hC hF hDom hConv X Sᶜ hXS' A B hA hb ht
    apply he.trans
    have hSumF : 0≤(∑u∈X,∑v∈Sᶜ,F u v) := Finset.sum_nonneg
      (fun u _=>Finset.sum_nonneg (fun v _=>hF u v))
    calc
      _ ≤ (2*‖A‖*1)*(Real.exp (2*t*I*C)*(∑u∈X,∑v∈Sᶜ,F u v)) := by gcongr
      _ = _ := by unfold c; ring
  obtain ⟨hlocal,herr⟩ := exterior_lr_spin_conjugation_ball_approx b X l a P c ha hP
    (by unfold c;positivity) M (hMass L b) hcomm
  refine ⟨hlocal,herr.trans ?_⟩
  have he : Real.exp (2*t*I*C)≤Real.exp (2*I*C) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤2*I*C from by positivity)]
  calc
    _ ≤ (2*‖A‖*Real.exp (2*I*C))*((X.card:ℝ)*P*
        Real.exp (-a*Real.sqrt (Real.sqrt (l:ℝ)))) := by unfold c; gcongr
    _ = _ := by unfold C₀ a; ring

end TFIMCKG
