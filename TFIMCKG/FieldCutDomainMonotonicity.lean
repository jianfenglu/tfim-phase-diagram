module
public import TFIMCKG.FieldCutLongitudinalGibbs
public import TFIMCKG.CriticalSquareEmbedding
/-! A common permanent plus ghost survives every domain extension. The
new sites and edges may be arbitrary; old bonds retain their couplings.
Used to construct, rather than assume, positive-field thermodynamic limits. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical BigOperators Topology

theorem fieldCut_FK_embedding {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    (a:V↪W) (b:E↪F) (s d:E→V) (s' d':F→W) (J:E→ℝ) (P:F→ℝ)
    (hp:∀f,0≤P f) (he:∀e,J e=P (b e))
    (hs:∀e,(a (s e)=s' (b e) ∧ a (d e)=d' (b e)) ∨ (a (s e)=d' (b e) ∧ a (d e)=s' (b e)))
    (x y:V) : fkConnectionProb s d J x y ≤ fkConnectionProb s' d' P (a x) (a y) := by
  let A:=embeddingComplementEquiv a
  let B:=embeddingComplementEquiv b
  let S:=fun f=>A.symm (s' (B (.inr f)))
  let D:=fun f=>A.symm (d' (B (.inr f)))
  let U:=fun f=>P (B (.inr f))
  have h:=fkConnectionProb_extend s d J S D U (fun e=>(he e) ▸ hp (b e)) (fun f=>hp _) x y
  refine h.trans_eq (fkFreeConnection_iso A B _ _ _ s' d' P ?_ ?_ (.inl x) (.inl y))
  · rintro (e|f)
    · exact he e
    · rfl
  · rintro (e|f)
    · exact hs e
    · exact Or.inl ⟨A.apply_symm_apply _,A.apply_symm_apply _⟩

def fieldCutSpaceMap {V W:Type*} (a:V↪W) (M:ℕ) : GhostTrotterVertex V M ↪ GhostTrotterVertex W M :=
  (a.prodMap (Function.Embedding.refl _)).sumMap (Function.Embedding.refl _)

def fieldCutBondMap {V W E F:Type*} (a:V↪W) (b:E↪F) (M:ℕ) :
    GhostTrotterEdge V E V M ↪ GhostTrotterEdge W F W M :=
  ((b.prodMap (Function.Embedding.refl _)).sumMap (a.prodMap (Function.Embedding.refl _))).sumMap
    (a.prodMap (Function.Embedding.refl _))

theorem fieldCut_ghostMesh_le_domain {V W E F:Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    (a:V↪W) (b:E↪F) (s d:E→V) (s' d':F→W)
    (hs:∀e,(a (s e)=s' (b e) ∧ a (d e)=d' (b e)) ∨ (a (s e)=d' (b e) ∧ a (d e)=s' (b e)))
    (K g v:ℝ) (hK:0≤K) (hg:0<g) (hv:0≤v) (M:ℕ) (x:V) :
    ghostTrotterMean M s d id (fun _=>K) (fun _=>v) g x 0 ≤
    ghostTrotterMean M s' d' id (fun _=>K) (fun _=>v) g (a x) 0 := by
  unfold ghostTrotterMean
  apply fieldCut_FK_embedding (fieldCutSpaceMap a M) (fieldCutBondMap a b M)
  · rintro (e|f)
    · exact graphFKCoupling_nonneg M (fun _:F=>K) g hg (fun _=>hK) e
    · exact div_nonneg hv (by positivity)
  · rintro ((⟨e,t⟩|⟨x,t⟩)|⟨z,t⟩) <;> rfl
  · rintro ((⟨e,t⟩|⟨x,t⟩)|⟨z,t⟩)
    · rcases hs e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact Or.inl ⟨congrArg Sum.inl (Prod.ext h₁ rfl),congrArg Sum.inl (Prod.ext h₂ rfl)⟩
      · exact Or.inr ⟨congrArg Sum.inl (Prod.ext h₁ rfl),congrArg Sum.inl (Prod.ext h₂ rfl)⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩

theorem fieldCut_ghostQuantum_le_domain {V W E F:Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    (a:V↪W) (b:E↪F) (s d:E→V) (s' d':F→W)
    (hs:∀e,(a (s e)=s' (b e) ∧ a (d e)=d' (b e)) ∨ (a (s e)=d' (b e) ∧ a (d e)=s' (b e)))
    (K g v:ℝ) (hK:0≤K) (hg:0≤g) (hv:0≤v) (x:V) :
    ghostPinnedQuantumMean s d id (fun _=>K) (fun _=>v) g x ≤
    ghostPinnedQuantumMean s' d' id (fun _=>K) (fun _=>v) g (a x) := by
  have H (t:ℝ) (ht:0<t) :
      ghostPinnedQuantumMean s d id (fun _=>K) (fun _=>v) t x ≤
      ghostPinnedQuantumMean s' d' id (fun _=>K) (fun _=>v) t (a x) :=
    le_of_tendsto_of_tendsto' (ghost_trotterMean_tendsto_pinnedQuantum _ _ _ _ _ t ht _)
      (ghost_trotterMean_tendsto_pinnedQuantum _ _ _ _ _ t ht _)
      (fun M=>fieldCut_ghostMesh_le_domain a b s d s' d' hs K t v hK ht hv M x)
  rcases hg.eq_or_lt with h|h
  · subst g
    let ε (n:ℕ):ℝ:=1/((n:ℝ)+1)
    have hε:Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto_of_tendsto' ((ghostPinnedQuantumMean_field_continuous _ _ _ _ _ _).continuousAt.tendsto.comp hε)
      ((ghostPinnedQuantumMean_field_continuous _ _ _ _ _ _).continuousAt.tendsto.comp hε)
      (fun n=>H (ε n) (by dsimp [ε];positivity))
  · exact H g h
end TFIMCKG
