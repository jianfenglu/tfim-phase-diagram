module
public import TFIMCKG.ExteriorRegionalUniformCutAbsorption
public import TFIMCKG.ExteriorRegionalAmbientComposition
public import TFIMCKG.ExteriorRegionalSelectedCutPhysical

/-! The original nested Gaussian CKG channels, with the complete-norm
bound and the same clocks used by the physical regional residual. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
universe uIdle

variable {L : ℕ} {a : Type uIdle} [Fintype a] [DecidableEq a] [Nonempty a]

def exteriorRegionalActualEnd (b : Boundary) (K g : ℝ) (B : Finset (Site L)) :
    Matrix (SpinConfig (Site L)×a) (SpinConfig (Site L)×a) ℂ→L[ℂ]
      Matrix (SpinConfig (Site L)×a) (SpinConfig (Site L)×a) ℂ :=
    exteriorRegionalIdleGenerator (a:=a) (hamiltonian_isHermitian L b K g) (exteriorTFIMRegionalProposal L B)

def exteriorRegionalActualCutEnd (b : Boundary) (K g : ℝ) (B D : Finset (Site L)) :
    Matrix (SpinConfig (Site L)×a) (SpinConfig (Site L)×a) ℂ→L[ℂ]
      Matrix (SpinConfig (Site L)×a) (SpinConfig (Site L)×a) ℂ :=
    exteriorRegionalIdleGenerator (a:=a) (isHermitian_spinInteriorHamiltonian (bonds L b) D K g)
      (exteriorTFIMRegionalProposal L B)

theorem exterior_regional_actual_cut_exp (b : Boundary) (K g : ℝ) (B D : Finset (Site L))
    (hBD : B⊆D) (t : ℝ) :
    letI : DecidableEq (SpinConfig (SpinOutside D)×a) := instDecidableEqProd
    letI : DecidableEq (SpinConfig D×(SpinConfig (SpinOutside D)×a)) := instDecidableEqProd
    let A := regionalMatrixReindex (exteriorRegionalAmbientCutRegroup (a:=a) D)
    let hQ := regionalCompressedHamiltonian_hermitian b K g D
    let p (i : B×Fin 3) := regionalCompressedPauli D i.1.1 (hBD i.1.2) i.2
    let F := NormedSpace.exp (t • exteriorRegionalIdleGenerator (a:=SpinConfig (SpinOutside D)×a) hQ p)
    let H := NormedSpace.exp (t • exteriorRegionalActualCutEnd (a:=a) b K g B D)
    ∀X,A (F X)=H (A X) := by
  intro A hQ p F H X
  have hp (i : B×Fin 3) : (p i).IsHermitian := regionalCompressedPauli_hermitian D _ _ _
  have hh := exterior_regional_ambient_cut_evolution (a:=a) D hQ p hp t X
  have hQe := regionalCompressedHamiltonian_embed b K g D
  have hpe : (fun i=>spinInteriorStarEmbedding D (p i))=exteriorTFIMRegionalProposal L B := by
    funext i
    exact regionalCompressedPauli_embed D i.1.1 (hBD i.1.2) i.2
  let M := physicalIdleEmbedding (n:=SpinConfig (Site L)) (m:=a)
  let E := spinInteriorStarEmbedding D
  let V := (gaussianHeisenbergLinearMap (physicalEmbedding_hermitian M (physicalEmbedding_hermitian E hQ))
      (fun i=>M (E (p i)))).toContinuousLinearMap
  let hV := physicalEmbedding_hermitian M (physicalEmbedding_hermitian E hQ)
  let hU := physicalEmbedding_hermitian M (isHermitian_spinInteriorHamiltonian (bonds L b) D K g)
  let pV := fun i=>M (E (p i))
  let pU := fun i=>M (exteriorTFIMRegionalProposal L B i)
  have hEqQ : M (E (regionalCompressedHamiltonian b K g D))=M (spinInteriorHamiltonian (bonds L b) D K g) :=
    congrArg M hQe
  have hEqP : pV=pU := congrArg (fun q=> M ∘ q) hpe
  have he : V=exteriorRegionalActualCutEnd (a:=a) b K g B D := by
    apply ContinuousLinearMap.ext
    intro Z
    change gaussianHeisenbergLinearMap hV pV Z=gaussianHeisenbergLinearMap hU pU Z
    have hpV (i : B×Fin 3) : (pV i).IsHermitian :=
      physicalEmbedding_hermitian M (physicalEmbedding_hermitian E (hp i))
    have hpU (i : B×Fin 3) : (pU i).IsHermitian :=
      physicalEmbedding_hermitian M (pauliProposals_isHermitian L (i.1.1,i.2))
    rw [gaussianHeisenbergLinearMap_apply hV pV hpV,gaussianHeisenbergLinearMap_apply hU pU hpU,hEqP]
    have eqQ (R S : Matrix (SpinConfig (Site L)×a) (SpinConfig (Site L)×a) ℂ)
        (hR : R.IsHermitian) (hS : S.IsHermitian) (hEq : R=S) :
        gaussianHeisenberg hR pU Z=gaussianHeisenberg hS pU Z := by subst S; rfl
    exact eqQ _ _ _ _ hEqQ
  change A (F X)=NormedSpace.exp (t • V) (A X) at hh
  rw [he] at hh
  exact hh

set_option maxHeartbeats 1600000 in
theorem exterior_regional_original_nested_absorption (M k clock : ℝ) (hM : 0≤M) (hk : 0≤k)
    (hclock : 200*k+20≤clock) :
    ∃ c C : ℝ,∃N : ℕ,0<c ∧ 0≤C ∧ 2≤N ∧ ∀(K g : ℝ),max |K| |g|≤M →
    exteriorVarFinalConstant K g≤k →
    ∀r₀ : ℕ,N≤r₀ → ∀ j l : ℕ,l<j →
    let R := regionalExpansionScale r₀
    ∀(L : ℕ) (b : Boundary) (x : Site L),
    ∀{a : Type uIdle} [Fintype a] [DecidableEq a] [Nonempty a],
    let F := NormedSpace.exp (Real.exp (clock*(1+(R l:ℝ))^4) •
      exteriorRegionalActualEnd (a:=a) b K g (spinLightConeBall b x (R l)))
    let G := NormedSpace.exp (Real.exp (clock*(1+(R j:ℝ))^4) •
      exteriorRegionalActualEnd (a:=a) b K g (spinLightConeBall b x (R j)))
    ‖G*F-G‖≤C*Real.exp (-c*(R j:ℝ)) := by
  obtain ⟨B,c₁,hB,hc₁,hCut⟩ := exterior_regional_uniform_ambient_cut.{uIdle} M hM
  have ht₀ : 0≤clock := by linarith only [hk,hclock]
  obtain ⟨n,hn,hfee⟩ := exterior_regional_quartic_collar_price c₁ clock hc₁ ht₀
  obtain ⟨N₀,w,hw,hs⟩ := exterior_regional_selected_physical_cut.{uIdle} M k hM hk n
  let v := (((3+2*N₀)^2:ℕ):ℝ)
  obtain ⟨c₀,A,N,hc₀,hA,hN,hAbs⟩ := exterior_regional_uniform_cut_absorption.{uIdle} M v (4*k)
    clock hM (by positivity) (by positivity) (by linarith only [hclock])
  let c := min c₀ 1
  let C := A+27*B
  refine ⟨c,C,N,lt_min hc₀ zero_lt_one,by unfold C;positivity,hN,?_⟩
  intro K g hKg hVar r₀ hr j l hj R L b x a _ _ _ F G
  let r := R j
  let B₁ := spinLightConeBall b x (R l)
  let B₂ := spinLightConeBall b x r
  let D := spinLightConeBall b x (r+w r)
  let t₁ := Real.exp (clock*(1+(R l:ℝ))^4)
  let t₂ := Real.exp (clock*(1+(r:ℝ))^4)
  let A₁ := NormedSpace.exp (t₁ • exteriorRegionalActualCutEnd (a:=a) b K g B₁ D)
  let A₂ := NormedSpace.exp (t₂ • exteriorRegionalActualCutEnd (a:=a) b K g B₂ D)
  have hmono := (regionalExpansionScale_strictMono r₀ (hN.trans hr)).monotone
  have hj' : R l≤r := hmono hj.le
  have hr₁ : 1≤r := (by omega : 1≤r₀).trans (hmono (Nat.zero_le j))
  obtain ⟨hW,hUD,hPad,hSize,h41⟩ :=
    hs K g hKg hVar L b x r (r/2) hr₁ (Nat.div_le_self r 2)
  have hBD : B₁⊆D := (regional_ball_mono b x hj').trans hUD
  have hAcut : ‖A₂*A₁-A₂‖≤A*Real.exp (-c₀*(r:ℝ)) := by
    let m := SpinConfig (SpinOutside D)×a
    letI : DecidableEq m := instDecidableEqProd
    letI : DecidableEq (SpinConfig D×m) := instDecidableEqProd
    let U := regionalMatrixReindex (exteriorRegionalAmbientCutRegroup (a:=a) D)
    let hQ := regionalCompressedHamiltonian_hermitian b K g D
    let p (i : B₁×Fin 3) := regionalCompressedPauli D i.1.1 (hBD i.1.2) i.2
    let q (i : B₂×Fin 3) := regionalCompressedPauli D i.1.1 (hUD i.1.2) i.2
    let E₁ := NormedSpace.exp (t₁ • exteriorRegionalIdleGenerator (a:=m) hQ p)
    let E₂ := NormedSpace.exp (t₂ • exteriorRegionalIdleGenerator (a:=m) hQ q)
    have hE : ‖E₂*E₁-E₂‖≤A*Real.exp (-c₀*(r:ℝ)) :=
      hAbs K g hKg r₀ hr j l hj L b x D hSize hBD hUD hPad (a:=m) h41
    have ha₁ (X) : U (E₁ X)=A₁ (U X) := exterior_regional_actual_cut_exp b K g B₁ D hBD t₁ X
    have ha₂ (X) : U (E₂ X)=A₂ (U X) := exterior_regional_actual_cut_exp b K g B₂ D hUD t₂ X
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro Y
    obtain ⟨X,rfl⟩ := U.surjective Y
    have heq : (A₂*A₁-A₂) (U X)=U ((E₂*E₁-E₂) X) := by
      change A₂ (A₁ (U X))-A₂ (U X)=U (E₂ (E₁ X)-E₂ X)
      rw [map_sub,ha₂,ha₂,ha₁]
    change ‖(A₂*A₁-A₂) (U X)‖≤A*Real.exp (-c₀*(r:ℝ))*‖U X‖
    rw [heq]
    simp only [U,norm_regionalMatrixReindex]
    exact ((E₂*E₁-E₂).le_opNorm X).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg X))
  let η := w r-1
  have hη : 0<η := by have h := (hw r).1; unfold η;omega
  have hηn : n*(1+r)^4≤η := by have h := (hw r).1; unfold η;omega
  have hcoll (y : Site L) (hy : y∈B₂) : spinLightConeBall b y (η+1)⊆D := by
    have hh : r+1≤r+w r := by have h := (hw r).1;omega
    have hEq : η+1=(r+w r)-r-1+1 := by unfold η;omega
    rw [hEq]
    exact exterior_tfim_ball_contained_collar b x y r (r+w r) hh hy
  let J := physicalIdleEmbedding (n:=SpinConfig (Site L)) (m:=a)
  have hFee (s : ℕ) (hSr : s≤r) :
      let H := spinLightConeBall b x s
      let T := Real.exp (clock*(1+(s:ℝ))^4)
      ‖NormedSpace.exp (T • exteriorRegionalActualEnd (a:=a) b K g H)-
        NormedSpace.exp (T • exteriorRegionalActualCutEnd (a:=a) b K g H D)‖≤
        (9*B)*Real.exp (-(r:ℝ)) := by
    intro H T
    have hh (y : Site L) (hy : y∈H) : spinLightConeBall b y (η+1)⊆D :=
      hcoll y (regional_ball_mono b x hSr hy)
    have h := (hCut K g hKg L b H D η hη hh J physicalIdleEmbedding_injective
      0 Matrix.isHermitian_zero (fun _ _ _ _=>Commute.zero_left _)).2 T (Real.exp_pos _).le
    have ht : T≤t₂ := by unfold T t₂; gcongr
    have hs' : (H.card:ℝ)≤(2*(r:ℝ)+1)^2 := by
      apply (show (H.card:ℝ)≤(2*(s:ℝ)+1)^2 by exact_mod_cast card_spinLightConeBall_le_square b x s).trans
      gcongr
    have hb : T*(H.card:ℝ)*B*Real.exp (-c₁*(η:ℝ))≤B*(t₂*(2*(r:ℝ)+1)^2*Real.exp (-c₁*(η:ℝ))) := by
      calc _ ≤ t₂*(2*(r:ℝ)+1)^2*B*Real.exp (-c₁*(η:ℝ)) := by gcongr
           _ = _ := by ring
    have hB' := (mul_le_mul_of_nonneg_left (hfee r η hηn) hB).trans_eq (show B*(9*Real.exp (-(r:ℝ)))=9*B*Real.exp (-(r:ℝ)) by ring)
    have h' : ‖NormedSpace.exp (T • exteriorRegionalActualEnd (a:=a) b K g H)-
      NormedSpace.exp (T • exteriorRegionalActualCutEnd (a:=a) b K g H D)‖≤
      T*(H.card:ℝ)*B*Real.exp (-c₁*(η:ℝ)) := by
      simpa only [exteriorRegionalActualEnd,exteriorRegionalActualCutEnd,exteriorRegionalIdleGenerator,
        exteriorTFIMRegionalProposal,add_zero] using h
    exact h'.trans (hb.trans hB')
  have hpB (i : B₁×Fin 3) : ((fun i : B₁×Fin 3=>J (exteriorTFIMRegionalProposal L B₁ i)) i).IsHermitian :=
    physicalEmbedding_hermitian J (pauliProposals_isHermitian L _)
  have hpU (i : B₂×Fin 3) : ((fun i : B₂×Fin 3=>J (exteriorTFIMRegionalProposal L B₂ i)) i).IsHermitian :=
    physicalEmbedding_hermitian J (pauliProposals_isHermitian L _)
  have hF : ‖F‖≤1 := gaussianRegionalSemigroup_norm_le
    (physicalEmbedding_hermitian J (hamiltonian_isHermitian L b K g)) _ hpB t₁ (Real.exp_pos _).le
  have hA₂ : ‖A₂‖≤1 := gaussianRegionalSemigroup_norm_le
    (physicalEmbedding_hermitian J (isHermitian_spinInteriorHamiltonian (bonds L b) D K g)) _ hpU t₂ (Real.exp_pos _).le
  have hout := exterior_regional_absorption_transfer F G A₁ A₂ _ _ _ hF hA₂
    (hFee (R l) hj') (hFee r le_rfl) hAcut
  apply hout.trans
  have hr₀ : 0≤(r:ℝ) := by positivity
  have hl : Real.exp (-c₀*(r:ℝ))≤Real.exp (-c*(r:ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (min_le_left c₀ 1) hr₀])
  have hl' : Real.exp (-(r:ℝ))≤Real.exp (-c*(r:ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (min_le_right c₀ 1) hr₀])
  calc _ ≤ A*Real.exp (-c*(r:ℝ))+(9*B)*Real.exp (-c*(r:ℝ))+2*((9*B)*Real.exp (-c*(r:ℝ))) := by gcongr
       _ = _ := by unfold C;ring

end TFIMCKG
