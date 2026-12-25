import AdS4CFT3.UpstreamFock.WeylOp
import AdS4CFT3.OneParticleUnitary
import AdS4CFT3.BoostStone
import AdS4CFT3.UnitaryTime

/-! # Fock lifting of the independent AdS₄ KG / CFT₃ scalar correspondence
The exponential kernel, the two Fock completions, and the Weyl isometries
are the credited QIQT-H dependency, not new results here. The transfer
below goes between *different* one-particle spaces, has an explicit inverse
and acts on the physical AdS modes via the already proved KG normalization. -/
namespace AdS4CFT3.FockDictionary
open QIQTH.Fock HilbertPackets OneParticleUnitary
open scoped InnerProductSpace BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Change the label set of finite coherent expansions by the actual one-particle unitary. -/
def pre (U : E ≃ₗᵢ[ℂ] F) : FockPre E ≃ₗ[ℂ] FockPre F := Finsupp.domLCongr U.toEquiv

theorem pre_single (U : E ≃ₗᵢ[ℂ] F) (x : E) (s : ℂ) :
    pre U (Finsupp.single x s)=Finsupp.single (U x) s := Finsupp.domLCongr_single U.toEquiv x s

theorem pre_atom (U : E ≃ₗᵢ[ℂ] F) (x : E) :
    pre U (FockPre.expVec x)=FockPre.expVec (U x) := pre_single U x 1

theorem pre_pair (U : E ≃ₗᵢ[ℂ] F) (p q : FockPre E) : inner ℂ (pre U p) (pre U q)=inner ℂ p q := by
  let f : E→₀ℂ := p
  let g : E→₀ℂ := q
  change fockInner (Finsupp.equivMapDomain U.toEquiv f) (Finsupp.equivMapDomain U.toEquiv g)=fockInner f g
  unfold fockInner
  simp only [Finsupp.equivMapDomain_eq_mapDomain]
  rw [Finsupp.sum_mapDomain_index (fun _=>by simp) (fun _ s t=>by simp [add_mul,Finsupp.sum_add])]
  apply Finsupp.sum_congr;intro x hx
  rw [Finsupp.sum_mapDomain_index (fun _=>by simp) (fun _ s t=>by simp [mul_add])]
  apply Finsupp.sum_congr;intro y hy;rw [show inner ℂ (U.toEquiv x) (U.toEquiv y)=inner ℂ x y from U.inner_map_map x y]

def preIso (U : E ≃ₗᵢ[ℂ] F) := (pre U).toLinearMap.isometryOfInner (pre_pair U)

theorem pre_inverse (U : E ≃ₗᵢ[ℂ] F) (p : FockPre F) : pre U (pre U.symm p)=p := by
  exact (pre U).apply_symm_apply p

/-- Completion through the separated Hilbert target: the coherent pre-space itself is only seminormed. -/
def ex {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [NormedSpace ℂ X] [NormedSpace ℂ Y]
    (A : X →ₗᵢ[ℂ] Y) : UniformSpace.Completion X →ₗᵢ[ℂ] UniformSpace.Completion Y :=
  ((UniformSpace.Completion.toComplₗᵢ (𝕜:=ℂ) (E:=Y)).comp A).fromCompletion
theorem ex_coe {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [NormedSpace ℂ X] [NormedSpace ℂ Y]
    (A : X →ₗᵢ[ℂ] Y) (x : X) : ex A (↑x:UniformSpace.Completion X)=(↑(A x):UniformSpace.Completion Y) :=
  ((UniformSpace.Completion.toComplₗᵢ (𝕜:=ℂ) (E:=Y)).comp A).fromCompletion_apply_coe x

theorem complete_inverse (U : E ≃ₗᵢ[ℂ] F) (p : Fock F) :
    (ex (preIso U)) ((ex (preIso U.symm)) p)=p := by
  refine UniformSpace.Completion.induction_on (p:=fun p:Fock F=>(ex (preIso U)) ((ex (preIso U.symm)) p)=p) p
    (isClosed_eq ((ex (preIso U)).continuous.comp (ex (preIso U.symm)).continuous) continuous_id) ?_
  intro q;rw [ex_coe,ex_coe]
  exact congrArg (fun r:FockPre F=>(↑r:Fock F)) (pre_inverse U q)

def lift (U : E ≃ₗᵢ[ℂ] F) : Fock E ≃ₗᵢ[ℂ] Fock F := LinearIsometryEquiv.ofSurjective (ex (preIso U))
  (fun p=>⟨(ex (preIso U.symm)) p,complete_inverse U p⟩)

theorem lift_coe (U : E ≃ₗᵢ[ℂ] F) (p : FockPre E) : lift U (↑p:Fock E)=(↑(pre U p):Fock F) :=
  ex_coe (preIso U) p
theorem lift_atom (U : E ≃ₗᵢ[ℂ] F) (x : E) : lift U (Fock.expVec x)=Fock.expVec (U x) := by
  rw [Fock.expVec,lift_coe,pre_atom];rfl
theorem lift_vacuum (U : E ≃ₗᵢ[ℂ] F) : lift U Fock.vacuum=Fock.vacuum := by
  rw [Fock.vacuum,lift_atom,map_zero];rfl

def W (x : E) : Fock E →ₗᵢ[ℂ] Fock E := ex (weylₗᵢ x)
theorem W_coe (x : E) (p : FockPre E) : W x (↑p:Fock E)=(↑(weylPre x p):Fock E) := ex_coe (weylₗᵢ x) p

theorem W_atom (x y : E) : W x (Fock.expVec y)=Weyl.weylCoeff x y • Fock.expVec (y+x) := by
  rw [Fock.expVec,W_coe,weylPre_expVec,UniformSpace.Completion.coe_smul];rfl

theorem c_cross (U : E ≃ₗᵢ[ℂ] F) (x y : E) : Weyl.weylCoeff (U x) (U y)=Weyl.weylCoeff x y := by
  unfold Weyl.weylCoeff;rw [U.inner_map_map,U.inner_map_map]

theorem pre_W (U : E ≃ₗᵢ[ℂ] F) (x : E) :
    (pre U).toLinearMap.comp (weylPre x)=(weylPre (U x)).comp (pre U).toLinearMap := by
  apply Finsupp.lhom_ext;intro y c
  change pre U (weylPre x (Finsupp.single y c))=weylPre (U x) (pre U (Finsupp.single y c))
  have hh : (Finsupp.single y c : FockPre E)=c • FockPre.expVec y := by
    change (Finsupp.single y c : E→₀ℂ)=c • Finsupp.single y 1
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  simp only [hh,map_smul,weylPre_expVec,pre_atom,c_cross,map_add]

theorem intertwines (U : E ≃ₗᵢ[ℂ] F) (x : E) (p : Fock E) :
    lift U (W x p)=W (U x) (lift U p) := by
  refine UniformSpace.Completion.induction_on (p:=fun p:Fock E=>lift U (W x p)=W (U x) (lift U p)) p
    (isClosed_eq ((lift U).continuous.comp (W x).continuous) ((W (U x)).continuous.comp (lift U).continuous)) ?_
  intro q;rw [W_coe,lift_coe,lift_coe,W_coe]
  exact congrArg (fun r:FockPre F=>(↑r:Fock F)) (LinearMap.congr_fun (pre_W U x) q)

/-- Two independent Hilbert completions are used, not two copies of a chosen Fock norm. -/
def physical (d : Dimension) : Fock (UniformSpace.Completion (Boundary d)) ≃ₗᵢ[ℂ] Fock bulkSpace :=
  lift (OneParticleUnitary.unitary d)

theorem physical_atom (d : Dimension) (p : Boundary d) :
    physical d (Fock.expVec (↑p:UniformSpace.Completion (Boundary d)))=Fock.expVec (into d p) := by
  rw [physical,lift_atom];congr 1;apply Subtype.ext;exact unitary_on_polynomial d p

/-- A Weyl operator labeled by an actual boundary PBW packet matches the independently
normalized KG packet; this is not an assumed vacuum-covariance identification. -/
theorem physical_Weyl (d : Dimension) (p : Boundary d) (v : Fock (UniformSpace.Completion (Boundary d))) :
    physical d (W (↑p:UniformSpace.Completion (Boundary d)) v)=W (into d p) (physical d v) := by
  rw [physical,intertwines]
  have h : unitary d (↑p:UniformSpace.Completion (Boundary d))=into d p :=
    Subtype.ext (unitary_on_polynomial d p)
  rw [h]

#print axioms physical
#print axioms physical_Weyl
end
end AdS4CFT3.FockDictionary
