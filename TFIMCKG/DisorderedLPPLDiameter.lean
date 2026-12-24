module
public import TFIMCKG.DisorderedLPPLUniform
public import Mathlib.Data.Finset.Powerset
/-! Remove the bounded-observation budget hypotheses. For fixed radius
D a coarse powerset bound on the touched bonds is enough; its only use
is in a prefactor independent of lattice volume. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {N : ℕ}

def disorderedBallChartSmallEmbedding {bnd : Boundary} {x : Site N} {s : ℕ}
    (c : DisorderedOpenBallChart bnd x s) : DisorderedBall bnd x s ↪ Site (2*s+1) := by
  let a := c.lift (disorderedBallCenter bnd x s)
  have hCoord (z : DisorderedBall bnd x s) :
      Nat.dist a.1.val (c.lift z).1.val+Nat.dist a.2.val (c.lift z).2.val≤s :=
    (c.distance_center z).trans_le z.2
  have h₁ (z : DisorderedBall bnd x s) : (c.lift z).1.val+s-a.1.val<2*s+1 := by
    have hz := hCoord z
    unfold Nat.dist at hz
    omega
  have h₂ (z : DisorderedBall bnd x s) : (c.lift z).2.val+s-a.2.val<2*s+1 := by
    have hz := hCoord z
    unfold Nat.dist at hz
    omega
  refine ⟨fun z=>(⟨_,h₁ z⟩,⟨_,h₂ z⟩),?_⟩
  intro z w he
  apply c.lift.injective
  have hz := hCoord z
  have hw := hCoord w
  unfold Nat.dist at hz hw
  have hLeft := congrArg (fun u : Site (2*s+1)=>u.1.val) he
  have hRight := congrArg (fun u : Site (2*s+1)=>u.2.val) he
  dsimp only at hLeft hRight
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem disorderedBallCard_of_chart {bnd : Boundary} {x : Site N} {s : ℕ}
    (c : DisorderedOpenBallChart bnd x s) (B : Finset (Site N))
    (hB : ∀ z∈B,disorderedLatticeDistance bnd x z≤s) : B.card≤(2*s+1)^2 := by
  let e : B ↪ DisorderedBall bnd x s :=
    ⟨fun z=>⟨z.1,hB z.1 z.2⟩,fun y z hy=>Subtype.ext (congrArg (fun q : DisorderedBall bnd x s=>q.1) hy)⟩
  let E := e.trans (disorderedBallChartSmallEmbedding c)
  have h := Fintype.card_le_of_injective E E.injective
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,pow_two] using h

theorem disorderedObservationCaps_of_chart (bnd : Boundary) (U : Finset (Site N))
    (P : Finset U) (a₀ : U) (D : ℕ)
    (hDiam : ∀ a∈disorderedObservationSites U P,disorderedLatticeDistance bnd a₀.1 a≤D)
    (c : DisorderedOpenBallChart bnd a₀.1 (D+1)) :
    let m := (2*(D+1)+1)^2
    (disorderedObservationTrueCollar bnd U P).card≤m ∧
    (disorderedTouchedBonds bnd (disorderedObservationSites U P)).card≤2^m ∧
    Fintype.card (SpinOutside P)≤m := by
  intro m
  let B := Finset.univ.filter (fun z : Site N=>disorderedLatticeDistance bnd a₀.1 z≤D+1)
  have hB : B.card≤m := disorderedBallCard_of_chart c B (fun z hz=>(Finset.mem_filter.mp hz).2)
  have hA : (disorderedObservationSites U P)⊆B := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hDiam z hz).trans (Nat.le_succ _)⟩
  refine ⟨?_,?_,?_⟩
  · let W := disorderedObservationTrueCollar bnd U P
    let f : P→Site N := fun x=>x.1.1
    have hf : Function.Injective f := fun _ _ h=>Subtype.ext (Subtype.ext h)
    have h : W.image f⊆B := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,disorderedObservationTrueCollar_radius
        bnd U P a₀.1 D hDiam z.1 (Finset.mem_image.mpr ⟨z,hz,rfl⟩)⟩
    have hW := (Finset.card_le_card h).trans hB
    rw [Finset.card_image_of_injective W hf] at hW
    exact hW
  · have h : (disorderedTouchedBonds bnd (disorderedObservationSites U P))⊆B.powerset := by
      intro e he
      apply Finset.mem_powerset.mpr
      intro z hz
      obtain ⟨a,ha,hae⟩ := disorderedTouched_has_point he
      have hStep := disorderedEdge_distance_step bnd a₀.1 e (Finset.mem_filter.mp he).1 a hae z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hStep.trans (Nat.add_le_add_right (hDiam a ha) 1)⟩
    apply (Finset.card_le_card h).trans
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by norm_num) hB
  · let f : SpinOutside P → disorderedObservationSites U P := fun x=>
      ⟨x.1.1,Finset.mem_image.mpr ⟨x.1,by simpa using x.2,rfl⟩⟩
    have hf : Function.Injective f := fun _ _ hh=>Subtype.ext (Subtype.ext (congrArg (fun q : disorderedObservationSites U P=>q.1) hh))
    have h := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe] at h
    exact h.trans ((Finset.card_le_card hA).trans hB)

set_option maxHeartbeats 1000000 in
theorem disorderedPhysicalLPPL_of_BG_DSS {K g C ξ : ℝ} (hK : 0≤K)
    (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS) (D : ℕ) :
    ∃ α M : ℝ,0<α ∧ 0≤M ∧
      ∀ (N : ℕ) (bnd : Boundary) (U : Finset (Site N)) (P : Finset U) (a₀ : U) (r : ℕ),
        a₀.1∈disorderedObservationSites U P →
        (∀ a∈disorderedObservationSites U P,disorderedLatticeDistance bnd a₀.1 a≤D) →
        (∀ a∈disorderedObservationSites U P,∀ c∉U,r≤disorderedLatticeDistance bnd a c) →
        ∀ (V₁ V₂ : SpinCutMatrix (SpinOutside U)) (hv₁ : V₁.IsHermitian) (hv₂ : V₂.IsHermitian),
          let ρ₁ := disorderedPhysicalPerturbedGibbs bnd U K g V₁ hv₁
          let ρ₂ := disorderedPhysicalPerturbedGibbs bnd U K g V₂ hv₂
          matrixTraceNorm (disorderedPhysicalObservationMarginal U P (ρ₁.matrix-ρ₂.matrix))
            ≤ M*Real.exp (-α*(r:ℝ)) := by
  let R := 2*(D+1)+3
  let m := (2*(D+1)+1)^2
  obtain ⟨α,M,hα,hM,hU⟩ :=
    disorderedPhysicalLPPL_uniform_floor hK hg hC hξ hBG hDSS D m (2^m) m
  let M' := max M (2*Real.exp (α*(R:ℝ)))
  have hM' : 0≤M' := hM.trans (le_max_left _ _)
  refine ⟨α,M',hα,hM',?_⟩
  intro N bnd U P a₀ r hAnchor hDiam hFar V₁ V₂ hv₁ hv₂ ρ₁ ρ₂
  have small (hr : r≤R) :
      matrixTraceNorm (disorderedPhysicalObservationMarginal U P (ρ₁.matrix-ρ₂.matrix))≤
        M'*Real.exp (-α*(r:ℝ)) := by
    have hR : (r:ℝ)≤(R:ℝ) := by exact_mod_cast hr
    have h := mul_le_mul_of_nonneg_left hR hα.le
    have ht : 1≤Real.exp (α*(R:ℝ)+ -α*(r:ℝ)) := Real.one_le_exp (by linarith)
    calc
      _ ≤ 2 := disorderedPhysicalObservationMarginal_two U P ρ₁ ρ₂
      _ ≤ (2*Real.exp (α*(R:ℝ)))*Real.exp (-α*(r:ℝ)) := by
        rw [mul_assoc,←Real.exp_add]
        exact (mul_one 2).symm.trans_le (mul_le_mul_of_nonneg_left ht (by norm_num))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have generic (c : DisorderedOpenBallChart bnd a₀.1 (D+1)) :
      matrixTraceNorm (disorderedPhysicalObservationMarginal U P (ρ₁.matrix-ρ₂.matrix))≤
        M'*Real.exp (-α*(r:ℝ)) := by
    obtain ⟨hk,hE,hA⟩ := disorderedObservationCaps_of_chart bnd U P a₀ D hDiam c
    exact (hU N bnd U P a₀ r hAnchor hDiam hFar hk hE hA V₁ V₂ hv₁ hv₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  cases bnd
  · exact generic (disorderedOpenFreeChart a₀.1 (D+1))
  · by_cases hN : R≤N
    · let : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt a₀.1.1.isLt)⟩
      exact generic (disorderedOpenPeriodicChart a₀.1 (D+1) hN)
    · by_cases he : ∃ c : Site N,c∉U
      · obtain ⟨c,hc⟩ := he
        have h := (hFar a₀.1 hAnchor c hc).trans (disorderedPeriodicDistance_le_side _ _)
        exact small (h.trans (Nat.lt_of_not_ge hN).le)
      · -- The no-exterior case is identically zero for every separation,
        -- even on a small torus whose periodic chart does not unwrap.
        exact disorderedPhysicalLPPL_noExterior U P .periodic K g he V₁ V₂ hv₁ hv₂ _ (by positivity)

end TFIMCKG
