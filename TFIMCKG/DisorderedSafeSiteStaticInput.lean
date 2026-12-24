module
public import TFIMCKG.DisorderedSafeSiteBondBudgets
public import TFIMCKG.DisorderedPhysicalSafeResponses
/-! Instantiate the actual pinned site kernel using only the two
named static paper inputs: free-square imaginary-time clustering
and the uniform arbitrary-longitudinal-field DSS inequality. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical BigOperators Topology

def DisorderedFreeSquareBG (K g C ξ : ℝ) : Prop :=
  ∀ (R : ℕ) (x y : Site R) (u : ℝ),u∈Set.Icc (0:ℝ) 1 →
    tfimCriticalTraceCorrelation R .free K g x y u≤
      C*Real.exp (-(disorderedLatticeDistance .free x y:ℝ)/ξ)

def DisorderedFiniteDSS : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
    (source target : E→V) (J : E→ℝ),
    (∀ e,0≤J e) → DisorderedDSSInput source target J

variable {N : ℕ} {m : ℕ} [NeZero m]
private local instance (n : ℕ) : NeZero (m*(n+1)) :=
  ⟨Nat.mul_ne_zero (NeZero.ne _) (Nat.succ_ne_zero _)⟩

set_option maxHeartbeats 800000 in
theorem disorderedSafeSiteComparison_from_static {b : Boundary} (U : Finset (Site N))
    (r : ℕ) (T : Finset U) (x : U) (hx : x∉T)
    (hSafe : ∀ z,disorderedLatticeDistance b x.1 z≤r+1→z∈U)
    (c : DisorderedOpenBallChart b x.1 (r+1))
    (K g C ξ : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hM : m=disorderedGridChoice r ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS) :
    ∃ N₀ : ℕ,∀ n : ℕ,N₀≤m*(n+1) →
      DisorderedPhysicalSafeComparison b U (disorderedLatticeDistance b) r T x
        (disorderedLatticeDistance_self b x.1) hx (disorderedEdge_distance_step b x.1) hSafe K g
        ((2*(64*K*(2*C))*(1+6*ξ)+2*disorderedColumnReconstructionConstant K g)*
          Real.exp (-(r:ℝ)/(3*ξ))) (m*(n+1)) := by
  let P := disorderedLocalFreeSites U (disorderedLatticeDistance b) x r T
  let hSep := disorderedLocalFreeSites_separated b U (disorderedLatticeDistance b) x r T
    (disorderedEdge_distance_step b x.1) hSafe
  let EI := DisorderedTouchedInner b U P hSep
  let EP := DisorderedTouchedPins b U P hSep T
  let EC := DisorderedTouchedCollar b U P hSep T
  let src (e : EI) : P := ⟨_,e.2.1⟩
  let dst (e : EI) : P := ⟨_,e.2.2⟩
  let pin (e : EP) := disorderedTouchedIn b U P hSep e.1
  let collar (e : EC) := disorderedTouchedIn b U P hSep e.1
  let x₀ : P := ⟨x,(disorderedLocalFreeSites_mem U (disorderedLatticeDistance b) x x r T).2 ⟨by simp,hx⟩⟩
  let _ : Nonempty P := ⟨x₀⟩
  let a : P↪Site c.side :=
    ⟨fun z=>disorderedBallChartTotal c z.1.1,by
      intro y z he
      apply Subtype.ext
      apply Subtype.ext
      apply disorderedBallChartTotal_injective_on c _ _ he
      · exact ((disorderedLocalFreeSites_mem U (disorderedLatticeDistance b) x y.1 r T).1 y.2).1.trans
          (Nat.le_succ _)
      · exact ((disorderedLocalFreeSites_mem U (disorderedLatticeDistance b) x z.1 r T).1 z.2).1.trans
          (Nat.le_succ _)⟩
  let e : EI↪SpinSpatialBond c.side .free :=
    (Function.Embedding.subtype _).trans (disorderedLiftTouchedBond U x r T c)
  have he (z : EI) :
      (a (src z)=(fkSpatialEdgePair (e z)).1 ∧ a (dst z)=(fkSpatialEdgePair (e z)).2)∨
      (a (src z)=(fkSpatialEdgePair (e z)).2 ∧ a (dst z)=(fkSpatialEdgePair (e z)).1) := by
    have hp : (e z).1={a (src z),a (dst z)} := by
      change z.1.1.image (disorderedBallChartTotal c)=_
      rw [disorderedTouched_pair b U P hSep z.1,Finset.image_insert,Finset.image_singleton]
      rfl
    have hEq := hp.symm.trans (fkSpatialEdgePair_unordered (e z))
    have hX : a (src z)=(fkSpatialEdgePair (e z)).1 ∨ a (src z)=(fkSpatialEdgePair (e z)).2 := by
      have h : a (src z)∈({a (src z),a (dst z)}:Finset _) := by simp
      rw [hEq] at h
      simpa only [Finset.mem_insert,Finset.mem_singleton] using h
    have hY : a (dst z)=(fkSpatialEdgePair (e z)).1 ∨ a (dst z)=(fkSpatialEdgePair (e z)).2 := by
      have h : a (dst z)∈({a (src z),a (dst z)}:Finset _) := by simp
      rw [hEq] at h
      simpa only [Finset.mem_insert,Finset.mem_singleton] using h
    have hne : a (src z)≠a (dst z) := by
      intro h
      have hh := card_bond (e z).2
      simp [hp,h] at hh
    rcases hX with hX|hX <;> rcases hY with hY|hY
    · exact (hne (hX.trans hY.symm)).elim
    · exact Or.inl ⟨hX,hY⟩
    · exact Or.inr ⟨hX,hY⟩
    · exact (hne (hX.trans hY.symm)).elim
  obtain ⟨hS,hDeg⟩ := disorderedSafeSite_budgets U x r T hSafe hx c
  have hBox (z : EC) (u : ℝ) (hu : u∈Set.Icc (0:ℝ) 1) :
      tfimCriticalTraceCorrelation c.side .free K g (a x₀) (a (collar z)) u≤
        C*Real.exp (-(r:ℝ)/ξ) := by
    have hR := (disorderedLocalCross_on_shell b U (disorderedLatticeDistance b) x r T
      (disorderedEdge_distance_step b x.1) hSafe z).1
    have hD : disorderedLatticeDistance .free (a x₀) (a (collar z))=r := by
      change disorderedLatticeDistance .free (disorderedBallChartTotal c x.1)
        (disorderedBallChartTotal c (collar z).1.1)=r
      exact (disorderedBallChartTotal_center_distance c (hR.le.trans (Nat.le_succ _))).trans hR
    have h := hBG c.side (a x₀) (a (collar z)) u hu
    rw [hD] at h
    exact h
  apply disorderedPinnedComparison_eventually r c.side .free x₀ src dst pin collar a e he hS hDeg
    K g C ξ hK hg hC hξ hM hBox
  intro n
  apply hDSS
  have hm : 0<(m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have ht : 0<(m:ℝ)*(n+1) := mul_pos hm (by positivity)
  exact disorderedTrotterCoupling_nonneg _ (fun _=>div_nonneg hK ht.le) _ (div_pos hg ht)

theorem disorderedPhysicalSafeComparison_eventually_of_static {b : Boundary} (U : Finset (Site N))
    (r : ℕ) (allowed : U→Prop) (hSafe : ∀ x : U,allowed x→∀ z,
      disorderedLatticeDistance b x.1 z≤r+1→z∈U)
    (hChart : ∀ x : U,allowed x→DisorderedOpenBallChart b x.1 (r+1))
    (K g C ξ p : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hM : m=disorderedGridChoice r ξ)
    (hP : (2*(64*K*(2*C))*(1+6*ξ)+2*disorderedColumnReconstructionConstant K g)*
      Real.exp (-(r:ℝ)/(3*ξ))≤p)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Finset U) (x : U) (hx : x∉T) (ha : allowed x),
      DisorderedPhysicalSafeComparison b U (disorderedLatticeDistance b) r T x
        (disorderedLatticeDistance_self b x.1) hx (disorderedEdge_distance_step b x.1)
        (hSafe x ha) K g p (m*(n+1)) := by
  let A := {z : Finset U×U // z.2∉z.1 ∧ allowed z.2}
  let c := (2*(64*K*(2*C))*(1+6*ξ)+2*disorderedColumnReconstructionConstant K g)*
    Real.exp (-(r:ℝ)/(3*ξ))
  let P (a : A) (n : ℕ) : Prop :=
    DisorderedPhysicalSafeComparison b U (disorderedLatticeDistance b) r a.1.1 a.1.2
      (disorderedLatticeDistance_self b a.1.2.1) a.2.1 (disorderedEdge_distance_step b a.1.2.1)
      (hSafe _ a.2.2) K g c (m*(n+1))
  have hEach (a : A) : ∃ N₀ : ℕ,∀ n : ℕ,N₀≤m*(n+1)→P a n :=
    disorderedSafeSiteComparison_from_static U r a.1.1 a.1.2 a.2.1 (hSafe _ a.2.2)
      (hChart _ a.2.2) K g C ξ hK hg hC hξ hM hBG hDSS
  obtain ⟨N₀,hN₀⟩ := disorderedMesh_finite_uniform m P hEach
  filter_upwards [eventually_ge_atTop N₀] with n hn
  intro T x hx ha
  have hm : 0<m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hnm : n≤m*(n+1) := by
    have h := Nat.mul_le_mul_right (n+1) (show 1≤m from hm)
    rw [one_mul] at h
    omega
  have h := hN₀ n (hn.trans hnm) ⟨(T,x),hx,ha⟩
  unfold P DisorderedPhysicalSafeComparison DisorderedPinnedComparison at h
  unfold DisorderedPhysicalSafeComparison DisorderedPinnedComparison
  dsimp only at h ⊢
  intro nz pin o₁ o₂ F hF
  exact (h nz pin o₁ o₂ F hF).trans hP

end TFIMCKG
