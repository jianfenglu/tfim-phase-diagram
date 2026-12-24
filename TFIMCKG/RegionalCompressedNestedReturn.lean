module
public import TFIMCKG.RegionalCompressedExterior
/-! Exponentially small return on the actual compressed cut/reference joint
register. Unlike an estimate on the full register, this one is compatible
with the local site-count cost of the entropy and clock inequalities. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {s m : Type*} [Fintype s] [DecidableEq s] [Fintype m] [DecidableEq m]

def compressedExterior (D B : Finset s) (V : Matrix (SpinConfig D×m) (SpinConfig D×m) ℂ) : Prop :=
  ∀X : SpinCutMatrix D,spinInteriorStarEmbedding D X∈spinCutAlgebra (B : Set s) →
    Commute V (physicalIdleEmbedding X)

theorem compressedExterior_lift (D B : Finset s) (hBD : B⊆D)
    (V : Matrix (SpinConfig D×m) (SpinConfig D×m) ℂ) (hV : compressedExterior D B V) :
    ∀ A∈spinCutAlgebra (B : Set s), Commute (regionalJointEmbedding D V) (physicalIdleEmbedding A) := by
  intro A hA
  have hs : spinCutAlgebra (B : Set s)≤spinCutAlgebra (D : Set s) := by
    apply Algebra.adjoin_mono; rintro P ⟨y,hy,hp⟩;exact ⟨y,hBD hy,hp⟩
  have hA' := hs hA
  rw [←spinEmbedInterior_range] at hA'
  obtain ⟨X,hX⟩ := hA'
  change spinInteriorStarEmbedding D X=A at hX
  rw [←hX,←regionalJointEmbedding_idle]
  exact (hV X (hX ▸ hA)).map (regionalJointEmbedding D)

theorem regional_ball_mono {L : ℕ} (b : Boundary) (x : Site L) {r R : ℕ} (h : r≤R) :
    spinLightConeBall b x r⊆spinLightConeBall b x R := by
  intro y hy;apply (mem_spinLightConeBall_iff_dist b x y _).mpr
  exact ((mem_spinLightConeBall_iff_dist b x y r).mp hy).trans_le h

private theorem jointReturn_congr {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]
    {Q Q' H H' : Matrix n n ℂ} (hQ : Q.IsHermitian) (hQ' : Q'.IsHermitian) (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    {p p' : ι→Matrix n n ℂ} (t : ℝ) (eQ : Q=Q') (eH : H=H') (ep : p=p') :
    matrixTraceNorm (gaussianStateEvolution hQ p t (gibbsState H hH)-gibbsState H hH)=
    matrixTraceNorm (gaussianStateEvolution hQ' p' t (gibbsState H' hH')-gibbsState H' hH') := by
  subst Q' H' p';rfl

/-- At the early clock, every Gibbs state with a joint exterior tilt on
the compressed cut returns to itself to exp[-c R_j] accuracy. Applies to
any cut containing the early proposal ball and a single-neighbour buffer
of the protected late half-ball; the reference dimension is unrestricted. -/
theorem tfimRegional_compressed_nested_tilt_return (K g clock : ℝ) :
    ∃ c C : ℝ,∃ N : ℕ,0<c ∧ 0≤C ∧ 2≤N ∧ ∀r₀ : ℕ,N≤r₀ → ∀ j k : ℕ,k<j →
    let R := regionalExpansionScale r₀
    ∀(L : ℕ) (b : Boundary) (x : Site L) (D : Finset (Site L))
      (hBD : spinLightConeBall b x (R k)⊆D),spinLightConeBall b x (R j/2+1)⊆D →
    ∀{m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
      (V : Matrix (SpinConfig D×m) (SpinConfig D×m) ℂ) (hV : V.IsHermitian),
    compressedExterior D (spinLightConeBall b x (R j/2)) V →
    let Q := physicalIdleEmbedding (m:=m) (regionalCompressedHamiltonian b K g D)
    let hQ := physicalEmbedding_hermitian (physicalIdleEmbedding (m:=m)) (regionalCompressedHamiltonian_hermitian b K g D)
    let B := spinLightConeBall b x (R k)
    let p (a : B×Fin 3) := physicalIdleEmbedding (m:=m) (regionalCompressedPauli D a.1.1 (hBD a.1.2) a.2)
    let γ := gibbsState (Q+V) (hQ.add hV)
    let t := Real.exp (clock*(1+(R k:ℝ))^4)
    matrixTraceNorm (gaussianStateEvolution hQ p t γ-γ)≤C*Real.exp (-c*(R j:ℝ)) := by
  obtain ⟨c,C,N,hc,hC,hN,hh⟩ := tfimRegional_nested_cut_tilt_return K g clock
  refine ⟨c,C,N,hc,hC,hN,?_⟩
  intro r₀ hr j k hj R L b x D hBD hpad m _ _ _ V hV hv Q hQ B p γ t
  let E := physicalIdleEmbedding (n:=SpinConfig (Site L)) (m:=m)
  let G := regionalJointEmbedding (m:=m) D
  let H := hamiltonian L b K g
  have hH := hamiltonian_isHermitian L b K g
  let W := G Q-E H
  have hW : W.IsHermitian := (physicalEmbedding_hermitian G hQ).sub (physicalEmbedding_hermitian E hH)
  have eg : G Q=E (spinInteriorHamiltonian (bonds L b) D K g) := by
    dsimp only [G,Q,E];rw [regionalJointEmbedding_idle,regionalCompressedHamiltonian_embed]
  have hw A (hA : A∈spinCutAlgebra (spinLightConeBall b x (R j/2) : Set _)) : Commute W (E A) := by
    dsimp only [W];rw [eg,←map_sub]
    exact (spinCut_difference_commutes_ball b K g x _ D hpad A hA).map E
  have hpad' := (regional_ball_mono b x (Nat.le_succ (R j/2))).trans hpad
  have hf := compressedExterior_lift D _ hpad' V hv
  have hF := physicalEmbedding_hermitian G hV
  have h := hh r₀ hr j k hj L b x E physicalIdleEmbedding_injective W (G V) hW hF hw hf
  have hp (i : B×Fin 3) : (p i).IsHermitian := physicalEmbedding_hermitian _ (regionalCompressedPauli_hermitian D _ _ _)
  have htr := physicalEmbedding_gibbs_return G (regionalJointEmbedding_injective D) hQ (hQ.add hV) p hp t
  have ep : (fun a : B×Fin 3=>G (p a))=(fun a : B×Fin 3=>E (pauliProposals L (a.1.1,a.2))) := by
    funext a;dsimp only [G,p,E];rw [regionalJointEmbedding_idle,regionalCompressedPauli_embed]
  have eQ : E H+W=G Q := by dsimp only [W];abel
  change matrixTraceNorm (_-_ )≤_ at h
  change matrixTraceNorm (gaussianStateEvolution hQ p t γ-γ)≤matrixTraceNorm (
    gaussianStateEvolution (physicalEmbedding_hermitian G hQ) (fun i=>G (p i)) t
      (gibbsState (G (Q+V)) _)-gibbsState (G (Q+V)) _) at htr
  apply htr.trans
  apply le_trans _ h
  apply le_of_eq
  apply jointReturn_congr
  · exact eQ.symm
  · change G (Q+V)=E H+W+G V
    rw [map_add,eQ]
  · exact ep

end TFIMCKG
