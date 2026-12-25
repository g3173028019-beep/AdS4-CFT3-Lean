import AdS4CFT3.LensRSymmetry
import AdS4CFT3.SphereOrbitalLie
/-! The equivalence from physical bracket-generated sphere Killing
fields to the even internal so(N) block is faithful, onto, and intertwines
Lie brackets. It is not merely an equality of dimensions. -/
noncomputable section
namespace AdS4CFT3.LensOrbitalIso
open LensRRank LensRSymmetry LensUnitary LensTraceSplit InternalKillingBracket
open KillingSuperalgebra Orthosymplectic BivectorLift FockSpinMetric SpinCommutator Matrix
variable {k : ℕ} {q : ℤ}
def skewMatrix (ι : Type*) [Fintype ι] : Submodule ℝ (Internal ι) where
  carrier := {A | A.transpose= -A}
  zero_mem' := by simp
  add_mem' := by intro A B hA hB;change A.transpose= -A at hA;change B.transpose= -B at hB
                 change (A+B).transpose= -(A+B);rw [Matrix.transpose_add,hA,hB,neg_add]
  smul_mem' := by intro t A hA;change A.transpose= -A at hA;change (t • A).transpose= -(t • A)
                  rw [Matrix.transpose_smul,hA,smul_neg]

theorem restricted (k : ℕ) (q : ℤ) : core k q≤(skewMatrix _).comap (spinM k q) := by
  apply Submodule.span_le.mpr;rintro _ ⟨⟨Q,P⟩,rfl⟩
  change (spinM k q (physical Q P)).transpose= -_
  rw [spinM_field];exact ri_skew Q P

def morph (k : ℕ) (q : ℤ) : core k q→ₗ[ℝ]skewMatrix (Label k q) :=
  ((spinM k q).comp (core k q).subtype).codRestrict _ fun A=>restricted k q A.property

theorem rank_eq (k : ℕ) [NeZero k] : Module.finrank ℝ (core k 0)=Fintype.card (Pairs (N k 0)) := by
  apply le_antisymm _ (geometric_rank k 0)
  by_cases hk : k≤2
  · rw [enhanced k hk,N_standard,if_pos hk,show Fintype.card (Pairs 8)=28 by decide]
    simpa using soCoords.finrank_le_finrank_of_injective injective_so
  · have hsu : Module.finrank ℝ tracelessFields≤15 := (Submodule.equivMapOfInjective embed
        (show Function.Injective embed from realify_injective) su).finrank_eq.symm.le.trans su_upper
    rw [unenhanced (lt_of_not_ge hk),N_standard,if_neg hk,show Fintype.card (Pairs 6)=15 by decide];exact hsu

private theorem dimensional {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (f : E→ₗ[ℝ]F) (hd : Module.finrank ℝ E=Module.finrank ℝ F)
    (hs : Function.Surjective f) : Function.Injective f :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=f) hd).mpr hs

set_option maxHeartbeats 1500000 in
theorem faithful (k : ℕ) [NeZero k] : Function.Injective (morph k 0) := by
  have dim : Module.finrank ℝ (core k 0)=Module.finrank ℝ (Pairs (N k 0)→ℝ) := by rw [Module.finrank_pi,rank_eq]
  have hi : Function.Injective (extract k 0) := dimensional (E:=↥(core k 0)) (F:=Pairs (N k 0)→ℝ) (extract k 0) dim (extract_onto k 0)
  intro A B he;apply hi;funext p
  exact congrFun (congrFun (congrArg Subtype.val he) p.val.1) p.val.2

def equiv (k : ℕ) [NeZero k] : core k 0≃ₗ[ℝ]skewMatrix (Label k 0) :=
  LinearEquiv.ofBijective (morph k 0) ⟨faithful k,fun D=>by
    obtain ⟨A,hA,he⟩:=realizes (k:=k) (q:=0) D.val D.property
    exact ⟨⟨A,hA⟩,Subtype.ext he⟩⟩

theorem action (A : LensUnitary.Map) (hA : A∈core k q) (w : RealSpin k q) :
    lift A w.val=((coords k q).symm (spinM k q A *ᵥ coords k q w)).val := by
  change A∈Submodule.span ℝ _ at hA
  change liftMap A w.val=_
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨Q,P⟩,rfl⟩:=hx
    rw [spinM_field];exact internal_Dirac_bracket _ _ _
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add,LinearMap.add_apply,Matrix.add_mulVec,Submodule.coe_add,hx,hy]
  | smul t x _ hx =>
    simp only [map_smul,LinearMap.smul_apply,Matrix.smul_mulVec,Submodule.coe_smul_of_tower,hx]

theorem spin_comm (A B : LensUnitary.Map) (hA : A∈core k q) (hB : B∈core k q) :
    spinM k q (br A B)=br (spinM k q A) (spinM k q B) := by
  ext i j
  let w:=basisSpin k q j
  change h (basisSpin k q i).val (lift (br A B) w.val)=_
  rw [SphereOrbitalLie.lift_bracket A B (core_le_so k q hA) (core_le_so k q hB)]
  change h (basisSpin k q i).val (lift A (lift B w.val)-lift B (lift A w.val))=_
  rw [action B hB w,action A hA w,action A hA,action B hB]
  simp only [LinearEquiv.apply_symm_apply,Matrix.mulVec_mulVec,←Submodule.coe_sub,←map_sub,←Matrix.sub_mulVec]
  change (∑ s,inner ℝ ((basisSpin k q i).val s) (((coords k q).symm (_ *ᵥ coords k q w)).val s))=_
  rw [←metric_coords];simp only [w,basisSpin,LinearEquiv.apply_symm_apply,SuperalgebraGenerated.e,
    Matrix.mulVec_single]
  change Pi.single i (1:ℝ) ⬝ᵥ _=_
  simp [br]

private theorem skew_closed (A B : LensUnitary.Map) (hA : Skew A) (hB : Skew B) : Skew (br A B) := by
  intro x y
  have h₁:=hA (B x) y;have h₂:=hB x (A y)
  have h₃:=hB (A x) y;have h₄:=hA x (B y)
  change SphereSpinConnection.dot (A (B x)-B (A x)) y+SphereSpinConnection.dot x (A (B y)-B (A y))=0
  have subl (a b t) : SphereSpinConnection.dot (a-b) t=SphereSpinConnection.dot a t-SphereSpinConnection.dot b t := by
    simp only [SphereSpinConnection.dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  have subr (a b t) : SphereSpinConnection.dot t (a-b)=SphereSpinConnection.dot t a-SphereSpinConnection.dot t b := by
    simp only [SphereSpinConnection.dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [subl,subr];linarith

theorem closed (k : ℕ) [NeZero k] (A B : core k 0) : br A.val B.val∈core k 0 := by
  rcases A with ⟨A,hA⟩;rcases B with ⟨B,hB⟩
  change br A B∈core k 0
  by_cases hk : k≤2
  · rw [enhanced k hk];exact skew_closed _ _ (core_le_so _ _ hA) (core_le_so _ _ hB)
  · have he:=unenhanced (lt_of_not_ge hk)
    rw [he] at hA hB
    obtain ⟨Z,⟨hZ,_⟩,eA⟩:∃ X∈su,embed X=A:=hA
    obtain ⟨T,⟨hT,_⟩,eB⟩:∃ X∈su,embed X=B:=hB
    rw [he];refine ⟨Z*T-T*Z,⟨?_,?_⟩,?_⟩
    · simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hZ,hT,Matrix.neg_mul,Matrix.mul_neg,neg_neg];abel
    · rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]
    · rw [←eA,←eB];exact preserves_commutator Z T

/-- Bracket-preserving real linear isomorphism for the actual orbital
Lie algebra at every positive standard level. -/
theorem intertwines (k : ℕ) [NeZero k] (A B : core k 0) :
    (equiv k ⟨br A.val B.val,closed k A B⟩).val=br (equiv k A).val (equiv k B).val :=
  spin_comm A.val B.val A.property B.property
end AdS4CFT3.LensOrbitalIso
#print axioms AdS4CFT3.LensOrbitalIso.intertwines
