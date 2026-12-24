module
public import TFIMCKG.OrderedGhostStripTransport
public import TFIMCKG.OrderedGhostColumnIntegrals

/-! Actual continuum comparison by physical finite boxes. Each good
row site uses its own literal incidence-preserving local chart. The
only chart hypotheses specify finite spatial geometry, not the law
after conditioning or a limiting boundary effect. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval

-- Instances must reduce to the exact finite enumerations used in the definitions.
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

structure OrderedStripLocalChart {W F H : Type}
    (s d : F → W) (line : H → W) (J : F → ℝ) (S : W → Prop) (j : H) where
  Core : Type
  Outer : Type
  Inside : Type
  Outside : Type
  Face : Type
  CoreLine : Type
  OuterLine : Type
  coreFinite : Fintype Core
  outerFinite : Fintype Outer
  insideFinite : Fintype Inside
  outsideFinite : Fintype Outside
  faceFinite : Fintype Face
  coreLineFinite : Fintype CoreLine
  outerLineFinite : Fintype OuterLine
  vIso : Core ⊕ Outer ≃ W
  eIso : (Inside ⊕ Outside) ⊕ Face ≃ F
  hIso : CoreLine ⊕ OuterLine ≃ H
  src : Inside → Core
  dst : Inside → Core
  srcOuter : Outside → Outer
  dstOuter : Outside → Outer
  srcFace : Face → Core
  dstFace : Face → Outer
  coreField : CoreLine → Core
  outerField : OuterLine → Outer
  faceUnique : Function.Injective dstFace
  incidence : orderedIncidenceIso vIso eIso (orderedGhostPhysSrc src srcOuter srcFace)
    (orderedGhostPhysDst dst dstOuter dstFace) s d
  fieldIncidence : ∀ k, vIso (orderedGhostPhysField coreField outerField k) = line (hIso k)
  separated : ∀ x : Core, ¬S (vIso (.inl x))
  test : CoreLine
  testIndex : hIso (.inl test) = j
  target : OuterLine
  outsidePaths : ∀ x : Outer, fkIntrinsicConnected srcOuter dstOuter
    (fun e => decide (0 < J (eIso (.inl (.inr e))))) x (outerField target)

namespace OrderedStripLocalChart
variable {W F H : Type} {s d : F → W} {line : H → W} {J : F → ℝ} {S : W → Prop} {j : H}
variable (Q : OrderedStripLocalChart s d line J S j)

def localJ (e : Q.Inside) : ℝ := J (Q.eIso (.inl (.inl e)))
def outsideJ (e : Q.Outside) : ℝ := J (Q.eIso (.inl (.inr e)))
def faceJ (e : Q.Face) : ℝ := J (Q.eIso (.inr e))

def meshResponse (g : ℝ) (M : ℕ) (t : ℝ) (i : Fin (M+1)) : ℝ :=
  letI := Q.coreFinite
  letI := Q.insideFinite
  letI := Q.coreLineFinite
  letI := Q.faceFinite
  orderedLocalGhostMeshMean M Q.src Q.dst (Sum.elim Q.coreField Q.srcFace) Q.localJ
    (Sum.elim (fun _ => t) Q.faceJ) g (Q.coreField Q.test) i -
  orderedLocalGhostMeshMean M Q.src Q.dst Q.coreField Q.localJ
    (fun _ => t) g (Q.coreField Q.test) i

def quantumResponse (g t : ℝ) : ℝ :=
  letI := Q.coreFinite
  letI := Q.insideFinite
  letI := Q.coreLineFinite
  letI := Q.faceFinite
  orderedLocalGhostQuantumMean Q.src Q.dst (Sum.elim Q.coreField Q.srcFace) Q.localJ
    (Sum.elim (fun _ => t) Q.faceJ) g (Q.coreField Q.test) -
  orderedLocalGhostQuantumMean Q.src Q.dst Q.coreField Q.localJ
    (fun _ => t) g (Q.coreField Q.test)

theorem meshResponse_eq_timeZero (g : ℝ) (M : ℕ) (t : ℝ) (i : Fin (M+1)) :
    Q.meshResponse g M t i = Q.meshResponse g M t 0 := by
  letI := Q.coreFinite
  letI := Q.insideFinite
  letI := Q.coreLineFinite
  letI := Q.faceFinite
  unfold meshResponse orderedLocalGhostMeshMean
  exact congrArg₂ (· - ·)
    (ghostTrotterConnection_eq_timeZero M Q.src Q.dst (Sum.elim Q.coreField Q.srcFace) Q.localJ g
      (Sum.elim (fun _ => t) Q.faceJ) (Q.coreField Q.test) i)
    (ghostTrotterConnection_eq_timeZero M Q.src Q.dst Q.coreField Q.localJ g
      (fun _ => t) (Q.coreField Q.test) i)

theorem meshResponse_continuous (g : ℝ) (M : ℕ) (i : Fin (M+1)) :
    Continuous (fun t => Q.meshResponse g M t i) := by
  letI := Q.coreFinite
  letI := Q.insideFinite
  letI := Q.coreLineFinite
  letI := Q.faceFinite
  unfold meshResponse
  exact (orderedLocalGhostMeshMean_continuous_line M Q.src Q.dst (Sum.elim Q.coreField Q.srcFace)
    Q.localJ (fun t => Sum.elim (fun _ => t) Q.faceJ)
    (fun k => by cases k <;> first | exact continuous_id | exact continuous_const) g (Q.coreField Q.test) i).sub
    (orderedLocalGhostMeshMean_continuous_line M Q.src Q.dst Q.coreField Q.localJ (fun t _ => t)
    (fun _ => continuous_id) g (Q.coreField Q.test) i)

theorem meshResponse_abs_le (g : ℝ) (hg : 0 < g) (hJ : ∀ f, 0 ≤ J f)
    (M : ℕ) (t : ℝ) (ht : 0 ≤ t) (i : Fin (M+1)) :
    |Q.meshResponse g M t i| ≤ 1 := by
  letI := Q.coreFinite
  letI := Q.insideFinite
  letI := Q.coreLineFinite
  letI := Q.faceFinite
  have hp := orderedLocalGhostMeshMean_mem_Icc M Q.src Q.dst (Sum.elim Q.coreField Q.srcFace)
    Q.localJ (Sum.elim (fun _ => t) Q.faceJ) g (Q.coreField Q.test) i
    (fun _ => hJ _) (fun k => by cases k <;> first | exact ht | exact hJ _) hg
  have hf := orderedLocalGhostMeshMean_mem_Icc M Q.src Q.dst Q.coreField Q.localJ
    (fun _ => t) g (Q.coreField Q.test) i (fun _ => hJ _) (fun _ => ht) hg
  unfold meshResponse
  exact abs_le.mpr ⟨by linarith [hp.1,hf.2],by linarith [hp.2,hf.1]⟩

theorem meshResponse_tendsto (g : ℝ) (hg : 0 < g) (t : ℝ) (i : (M : ℕ) → Fin (M+1)) :
    Tendsto (fun M => Q.meshResponse g M t (i M)) atTop (𝓝 (Q.quantumResponse g t)) := by
  letI := Q.coreFinite
  letI := Q.insideFinite
  letI := Q.coreLineFinite
  letI := Q.faceFinite
  exact orderedLocalLineResponse_tendsto Q.src Q.dst (Sum.elim Q.coreField Q.srcFace) Q.coreField
    Q.localJ (Sum.elim (fun _ => t) Q.faceJ) (fun _ => t) g hg (Q.coreField Q.test) i

variable [Fintype W] [Fintype F] [Fintype H]

theorem meshInfluence_le (M : ℕ) (g t : ℝ) (hg : 0 < g) (ht : 0 < t)
    (hJ : ∀ e, 0 ≤ J e) (m : F → Bool) (A B : W → Prop)
    (hAB : ∀ x, A x → ¬B x) (hA : ∀ x, A x → S x)
    (hM : ∀ e, m e = true → S (s e) ∧ S (d e)) (i : Fin (M+1)) :
    ghostMeshLineConnection M s d line J (fun _ => 1) g (fun _ => True) t (j,i) -
      ghostMeshLineConnection M s d line J (fun _ => 1) g
        (fun ω => ¬meshMaskedColumnCross s d m A B ω) t (j,i) ≤ Q.meshResponse g M t 0 := by
  letI := Q.coreFinite
  letI := Q.outerFinite
  letI := Q.insideFinite
  letI := Q.outsideFinite
  letI := Q.coreLineFinite
  letI := Q.outerLineFinite
  letI := Q.faceFinite
  let s₀ := orderedGhostPhysSrc Q.src Q.srcOuter Q.srcFace
  let d₀ := orderedGhostPhysDst Q.dst Q.dstOuter Q.dstFace
  let l₀ := orderedGhostPhysField Q.coreField Q.outerField
  let J₀ := Sum.elim (Sum.elim Q.localJ Q.outsideJ) Q.faceJ
  let D₀ : Q.CoreLine ⊕ Q.OuterLine → ℝ := Sum.elim (fun _ => t) (fun _ => t)
  let P₀ := fun ω : GraphFKEdge (Q.Core ⊕ Q.Outer) ((Q.Inside ⊕ Q.Outside) ⊕ Q.Face) M → Bool =>
    ¬meshMaskedColumnCross s₀ d₀ (m ∘ Q.eIso) (A ∘ Q.vIso) (B ∘ Q.vIso) ω
  let P := fun ω : GraphFKEdge W F M → Bool => ¬meshMaskedColumnCross s d m A B ω
  have hj (e) : J₀ e = J (Q.eIso e) := by rcases e with (e|e)|e <;> rfl
  have hT (e) : D₀ e = t := by cases e <;> rfl
  have hP (ω) : P₀ (ω ∘ orderedMeshEdgeEquiv M Q.vIso Q.eIso) ↔ P ω :=
    (orderedMeshColumnCross_iso M Q.vIso Q.eIso s₀ d₀ s d Q.incidence m A B ω).not
  have hline (P₁ : (GraphFKEdge (Q.Core ⊕ Q.Outer) ((Q.Inside ⊕ Q.Outside) ⊕ Q.Face) M → Bool) → Prop)
      (P₂ : (GraphFKEdge W F M → Bool) → Prop)
      (hp : ∀ ω, P₁ (ω ∘ orderedMeshEdgeEquiv M Q.vIso Q.eIso) ↔ P₂ ω) :
      ghostMeshLineConnection M s₀ d₀ l₀ J₀ D₀ g P₁ 1 (.inl Q.test,i) =
      ghostMeshLineConnection M s d line J (fun _ => 1) g P₂ t (j,i) := by
    rw [ghostMeshLineConnection_iso M Q.vIso Q.eIso Q.hIso s₀ d₀ s d l₀ line Q.incidence
      Q.fieldIncidence J₀ J D₀ (fun _ => t * 1) hj (fun e => by simp [hT e]) g P₁ P₂ hp,
      Q.testIndex,ghostMeshLineConnection_scale]
  have hK (e : GhostTrotterEdge (Q.Core ⊕ Q.Outer) ((Q.Inside ⊕ Q.Outside) ⊕ Q.Face)
      (Q.CoreLine ⊕ Q.OuterLine) M) : 0 ≤ ghostTrotterStrength M J₀ g D₀ e := by
    rcases e with e|⟨e,k⟩
    · exact graphFKCoupling_nonneg M J₀ g hg (fun f => by rw [hj]; exact hJ _) _
    · exact div_nonneg (by rw [hT]; exact ht.le) (by positivity)
  have hs (e) (he : (m ∘ Q.eIso) e = true) : (S ∘ Q.vIso) (s₀ e) ∧ (S ∘ Q.vIso) (d₀ e) := by
    have hh := hM (Q.eIso e) he
    rcases Q.incidence e with ⟨h1,h2⟩|⟨h1,h2⟩
    · change S (Q.vIso (s₀ e)) ∧ S (Q.vIso (d₀ e))
      rw [h1,h2]
      exact hh
    · change S (Q.vIso (s₀ e)) ∧ S (Q.vIso (d₀ e))
      rw [h1,h2]
      exact hh.symm
  have hSplit := orderedGhostSplit_masked_strip_influence_le M Q.src Q.dst Q.srcOuter Q.dstOuter
    Q.srcFace Q.dstFace Q.faceUnique Q.coreField Q.outerField Q.localJ Q.outsideJ Q.faceJ
    (fun _ => t) (fun _ => t) g hK (m ∘ Q.eIso) (A ∘ Q.vIso) (B ∘ Q.vIso) (S ∘ Q.vIso)
    (fun x => hAB (Q.vIso x)) (fun x => hA (Q.vIso x)) hs Q.separated Q.target ht Q.outsidePaths
    (Q.coreField Q.test) i
  dsimp only at hSplit
  rw [← Q.meshResponse_eq_timeZero g M t i]
  rw [← hline (fun _ => True) (fun _ => True) (fun _ => Iff.rfl),← hline P₀ P hP]
  apply le_trans (le_abs_self _) ?_
  have hComm (T : (GraphFKEdge (Q.Core ⊕ Q.Outer) ((Q.Inside ⊕ Q.Outside) ⊕ Q.Face) M → Bool) → Prop) :
      ghostMeshLineConnection M s₀ d₀ l₀ J₀ D₀ g T 1 (.inl Q.test,i) =
        fkGhostConditionalConnection (Sum.inl ∘ graphFKSrc (M := M) s₀)
          (Sum.inl ∘ graphFKDst (M := M) d₀) (fun e => .inl (l₀ e.1,e.2))
          (fun _ => .inr ()) (graphFKCoupling M J₀ g) (ghostLineMeshDirections M D₀)
          T 1 (.inr ()) (.inl (.inl (Q.coreField Q.test),i)) :=
    fkGhostConditionalConnection_comm _ _ _ _ _ _ T 1 _ _
  rw [abs_sub_comm,hComm,hComm]
  simpa only [meshResponse] using hSplit

end OrderedStripLocalChart

section Continuum
variable {W F H : Type} [Fintype W] [Fintype F] [Fintype H]
variable [MeasurableSpace ((F ⊕ H) ⊕ (W ⊕ Unit))]
variable [MeasurableSingletonClass ((F ⊕ H) ⊕ (W ⊕ Unit))]

/-- The physical continuum inequality: the entire line-removal fee
is the sum of exact, finite quantum plus-minus-free responses, plus
one per exceptional column. The proof uses the common Poisson law,
literal masked path events, and the exact normalized local Trotter law. -/
theorem orderedGhostPhysicalContinuum_log_compare (s d : F → W) (line : H → W)
    (J : F → ℝ) (g : ℝ) (m : F → Bool) (A B S : W → Prop)
    (hAB : ∀ x, A x → ¬ B x) (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g)
    (hA : ∀ x, A x → S x) (hM : ∀ e, m e = true → S (s e) ∧ S (d e))
    (u : ℝ) (hu : 0 ≤ u) (good : Finset H)
    (Q : ∀ j, j ∈ good → OrderedStripLocalChart s d line J S j) :
    let hD : ∀ _h : H, 0 ≤ (1:ℝ) := fun _ => zero_le_one
    Real.log (ghostContinuumLineNoCross s d line J (fun _ => 1) g m A B 0 hJ hD hg.le le_rfl) -
      Real.log (ghostContinuumLineNoCross s d line J (fun _ => 1) g m A B u hJ hD hg.le hu) ≤
      (∑ j ∈ good, ∫ t in (0:ℝ)..u, if hj : j ∈ good then (Q j hj).quantumResponse g t else 0) +
        ((Fintype.card H - good.card : ℕ) : ℝ)*u := by
  apply ghostContinuumLineNoCross_log_column_integrals s d line J g m A B hAB hJ hg u hu good
    (fun M t j => if hj : j ∈ good then (Q j hj).meshResponse g M t 0 else 0)
    (fun t j => if hj : j ∈ good then (Q j hj).quantumResponse g t else 0)
  · intro M j hj
    simpa only [dite_eq_left hj] using ((Q j hj).meshResponse_continuous g M 0).measurable
  · intro M t ht j hj
    simpa only [dite_eq_left hj] using (Q j hj).meshResponse_abs_le g hg hJ M t ht.1.le 0
  · intro t _ j hj
    simpa only [dite_eq_left hj] using (Q j hj).meshResponse_tendsto g hg t (fun _ => 0)
  · intro M t ht j hj i
    simpa only [dite_eq_left hj] using (Q j hj).meshInfluence_le M g t hg ht.1 hJ m A B hAB hA hM i

end Continuum
end TFIMCKG
