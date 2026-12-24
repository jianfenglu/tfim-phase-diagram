module
public import TFIMCKG.FieldCutThermodynamicLimit
public import TFIMCKG.CriticalExteriorMean
/-! All fixed displacements about a growing free-square center have the same
positive-longitudinal-field thermodynamic limit. Squeezing uses genuine
translated free-square inclusions at each finite volume. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology Classical

def fieldSquareTranslate {L N a b:ℕ} (h₁:a+L≤N) (h₂:b+L≤N) : Site L ↪ Site N where
  toFun x := (⟨a+x.1,by have:=x.1.isLt;omega⟩,⟨b+x.2,by have:=x.2.isLt;omega⟩)
  inj' := by
    intro x y he
    have h1:=congrArg (fun z:Site N=>z.1.val) he;have h2:=congrArg (fun z:Site N=>z.2.val) he
    apply Prod.ext <;> apply Fin.ext <;> dsimp at * <;> omega

private theorem fieldSquareTranslate_adj {L N a b:ℕ} (h₁:a+L≤N) (h₂:b+L≤N) (x y:Site L)
    (h:adjacent .free x y=true) : adjacent .free (fieldSquareTranslate h₁ h₂ x) (fieldSquareTranslate h₁ h₂ y)=true := by
  simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h ⊢
  refine ⟨fun he=>h.1 ((fieldSquareTranslate h₁ h₂).injective he),?_⟩
  rcases h.2 with ⟨he,hn⟩|⟨he,hn⟩
  · left;constructor
    · apply Fin.ext;change a+x.1.val=a+y.1.val;rw [he]
    · change decide (_ ∨ _)=true;apply decide_eq_true
      have hh:=of_decide_eq_true hn
      change x.2.val+1=y.2.val ∨ y.2.val+1=x.2.val at hh
      change b+x.2.val+1=b+y.2.val ∨ b+y.2.val+1=b+x.2.val
      omega
  · right;constructor
    · apply Fin.ext;change b+x.2.val=b+y.2.val;rw [he]
    · change decide (_ ∨ _)=true;apply decide_eq_true
      have hh:=of_decide_eq_true hn
      change x.1.val+1=y.1.val ∨ y.1.val+1=x.1.val at hh
      change a+x.1.val+1=a+y.1.val ∨ a+y.1.val+1=a+x.1.val
      omega

def fieldSquareTranslateBond {L N a b:ℕ} (h₁:a+L≤N) (h₂:b+L≤N) :
    SpinSpatialBond L .free ↪ SpinSpatialBond N .free where
  toFun e := ⟨e.val.map (fieldSquareTranslate h₁ h₂),by
    obtain ⟨⟨x,y⟩,hp,he⟩:=Finset.mem_image.mp e.2
    change {x,y}=e.val at he
    rw [←he,Finset.map_insert,Finset.map_singleton]
    exact Finset.mem_image.mpr ⟨(_, _),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fieldSquareTranslate_adj h₁ h₂ _ _ (Finset.mem_filter.mp hp).2⟩,rfl⟩⟩
  inj' := fun _ _ he=>Subtype.ext ((Finset.map_injective _) (congrArg Subtype.val he))

private theorem fieldTranslate_incidence {L N a b:ℕ} (h₁:a+L≤N) (h₂:b+L≤N) (e:SpinSpatialBond L .free) :
    let f:=fieldSquareTranslate h₁ h₂
    let j:=fieldSquareTranslateBond h₁ h₂ e
    (f (spinSpatialSrc e)=spinSpatialSrc j ∧ f (spinSpatialDst e)=spinSpatialDst j) ∨
    (f (spinSpatialSrc e)=spinSpatialDst j ∧ f (spinSpatialDst e)=spinSpatialSrc j) := by
  intro f j
  have he:({f (spinSpatialSrc e),f (spinSpatialDst e)}:Finset (Site N))={spinSpatialSrc j,spinSpatialDst j}:=by
    trans e.val.map f
    · rw [fkSpatialEdgePair_unordered e,Finset.map_insert,Finset.map_singleton];rfl
    · exact fkSpatialEdgePair_unordered j
  have hA:f (spinSpatialSrc e)=spinSpatialSrc j ∨ f (spinSpatialSrc e)=spinSpatialDst j:=by
    have hh:f (spinSpatialSrc e)∈({f (spinSpatialSrc e),f (spinSpatialDst e)}:Finset (Site N)):=by simp
    rwa [he,Finset.mem_insert,Finset.mem_singleton] at hh
  have hB:f (spinSpatialDst e)=spinSpatialSrc j ∨ f (spinSpatialDst e)=spinSpatialDst j:=by
    have hh:f (spinSpatialDst e)∈({f (spinSpatialSrc e),f (spinSpatialDst e)}:Finset (Site N)):=by simp
    rwa [he,Finset.mem_insert,Finset.mem_singleton] at hh
  have hne:f (spinSpatialSrc e)≠f (spinSpatialDst e):=by
    intro hh;exact (fkSpatialEdge_ends e).choose_spec.choose_spec.1 (f.injective hh)
  rcases hA with u|u <;> rcases hB with v|v
  · exact (hne (u.trans v.symm)).elim
  · exact Or.inl ⟨u,v⟩
  · exact Or.inr ⟨u,v⟩
  · exact (hne (u.trans v.symm)).elim

theorem fieldMean_translate_le {L N a b:ℕ} (h₁:a+L≤N) (h₂:b+L≤N) {K g v:ℝ}
    (hK:0≤K) (hg:0≤g) (hv:0≤v) (x:Site L) :
    tfimLongitudinalFiniteMean L .free K g v x ≤
      tfimLongitudinalFiniteMean N .free K g v (fieldSquareTranslate h₁ h₂ x) := by
  rw [←fieldGhost_quantumMean_eq,←fieldGhost_quantumMean_eq]
  exact fieldCut_ghostQuantum_le_domain _ (fieldSquareTranslateBond h₁ h₂) _ _ _ _
    (fieldTranslate_incidence h₁ h₂) K g v hK hg hv _

theorem fieldMean_offcenter_sandwich {R k:ℕ} (hR:k≤R) (x:Site (2*R+1))
    (hx:R-k≤x.1.val ∧ x.1.val≤R+k) (hy:R-k≤x.2.val ∧ x.2.val≤R+k)
    {K g v:ℝ} (hK:0≤K) (hg:0≤g) (hv:0≤v) :
    thermalCenteredMean (R-k) K g v ≤ tfimLongitudinalFiniteMean (2*R+1) .free K g v x ∧
    tfimLongitudinalFiniteMean (2*R+1) .free K g v x ≤ thermalCenteredMean (R+k) K g v := by
  have ha:x.1.val-(R-k)+(2*(R-k)+1)≤2*R+1:=by omega
  have hb:x.2.val-(R-k)+(2*(R-k)+1)≤2*R+1:=by omega
  have hc:R+k-x.1.val+(2*R+1)≤2*(R+k)+1:=by omega
  have hd:R+k-x.2.val+(2*R+1)≤2*(R+k)+1:=by omega
  have h1:fieldSquareTranslate ha hb (criticalBoxCenter (R-k))=x:=by
    apply Prod.ext <;> apply Fin.ext
    · change x.1.val-(R-k)+(R-k)=x.1.val;omega
    · change x.2.val-(R-k)+(R-k)=x.2.val;omega
  have h2:fieldSquareTranslate hc hd x=criticalBoxCenter (R+k):=by
    apply Prod.ext <;> apply Fin.ext
    · change R+k-x.1.val+x.1.val=R+k;omega
    · change R+k-x.2.val+x.2.val=R+k;omega
  exact ⟨(fieldMean_translate_le ha hb hK hg hv _).trans_eq (congrArg (tfimLongitudinalFiniteMean _ .free K g v) h1),
    (fieldMean_translate_le hc hd hK hg hv _).trans_eq (congrArg (tfimLongitudinalFiniteMean _ .free K g v) h2)⟩

theorem fieldMean_outerMarked_tendsto (r:ℕ) (i:Option (CriticalSquareExit r))
    {K g v:ℝ} (hK:0≤K) (hg:0≤g) (hv:0≤v) :
    Tendsto (fun n:ℕ=>tfimLongitudinalFiniteMean (2*(criticalExteriorRadius r n)+1) .free K g v
      (criticalOuterMarked (criticalExteriorRadius_gt r n) i)) atTop (𝓝 (thermalInfinitePositiveField K g v)) := by
  let k:=r+1
  let R:=criticalExteriorRadius r
  let x:=fun n=>criticalOuterMarked (criticalExteriorRadius_gt r n) i
  have hb (n:ℕ) : (R n-k≤(x n).1.val ∧ (x n).1.val≤R n+k) ∧
      (R n-k≤(x n).2.val ∧ (x n).2.val≤R n+k) := by
    cases i with
    | none =>
      change ((r+1+n)-(r+1)≤r+1+n-r+r ∧ r+1+n-r+r≤r+1+n+(r+1)) ∧ _
      change ((r+1+n)-(r+1)≤r+1+n-r+r ∧ r+1+n-r+r≤r+1+n+(r+1)) ∧ ((r+1+n)-(r+1)≤r+1+n-r+r ∧ r+1+n-r+r≤r+1+n+(r+1))
      omega
    | some e =>
      have ht:=e.2.isLt
      dsimp only [x,R,k,criticalOuterMarked,Option.elim_some,criticalExitOuter,criticalExteriorRadius]
      split_ifs <;> dsimp <;> omega
  have hs (n:ℕ) := fieldMean_offcenter_sandwich (k:=k) (R:=R n) (by dsimp [R,k,criticalExteriorRadius];omega) (x n)
      (hb n).1 (hb n).2 hK hg hv
  have hT:=thermalPositiveField_tendsto hK hg hv
  have h₁:Tendsto (fun n=>R n-k) atTop atTop := by
    apply tendsto_atTop.2;intro N;filter_upwards [eventually_ge_atTop N] with n hn;dsimp [R,k,criticalExteriorRadius];omega
  have h₂:Tendsto (fun n=>R n+k) atTop atTop := by
    apply tendsto_atTop.2;intro N;filter_upwards [eventually_ge_atTop N] with n hn;dsimp [R,k,criticalExteriorRadius];omega
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hT.comp h₁) (hT.comp h₂) (fun n=>(hs n).1) (fun n=>(hs n).2)
end TFIMCKG
