import AdS4CFT3.DibaryonAdSTransverse
import AdS4CFT3.ProjectiveBandTheory
import AdS4CFT3.ProjectiveSectionDifferential
import Mathlib.Data.Nat.Choose.Cast
/-! Complete neutral CP² tower of each external AdS₄ polarization.
Units of frequency use the dimensionless global AdS time. These are small
bosonic probe fluctuations, not a statement about finite-rank exact
operator dimensions in the interacting boundary theory. -/
noncomputable section
namespace AdS4CFT3.DibaryonAdSModes
open ProjectiveBiform ProjectiveBochner ProjectiveSectionBasis ProjectiveSectionDifferential ToricGram ProjectiveLandauWaves ProjectiveLandauOperator DibaryonNormalDynamics HilbertResolvent Filter
open scoped BigOperators LinearPMap Topology
def omega2 (j:ℕ):ℝ:=((j:ℝ)+1)^2
/-- Neutral spatial Hessian from the actual DBI density with K=1−Δ/4. -/
def Jac (P:MixedPolynomial 2):MixedPolynomial 2:=P+(1/4:ℂ) • diff 2 P
def op (f:Fun 2) (t p:Vec 2):ℂ:=f t p-lap 0 f t p/4
theorem geometric {j:ℕ} {P:MixedPolynomial 2} (H:P∈biSpace 2 j j) (t p:Vec 2) (ht:Regular t):
    evaluate 2 (Jac P) t p=op (evaluate 2 P) t p:=by
  have G:=ProjectiveSectionDifferential.geometric 2 H t p ht
  rw [sub_self] at G
  change MvPolynomial.eval _ (P+ (1/4:ℂ) • diff 2 P)=_
  rw [map_add,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C]
  change evaluate 2 P t p+1/4*evaluate 2 (diff 2 P) t p=_
  rw [G,op];ring
theorem harmonic (j:ℕ) (P:harmonicBiforms 2 j j):Jac P.val.val=(omega2 j:ℂ) • P.val.val:=by
  rw [Jac,global_formula 2 P.val.property,show mixedTrace 2 P.val.val=0 from P.property,mul_zero,smul_zero,sub_zero,smul_smul]
  have E:(omega2 j:ℂ)=1+1/4*(lambda 2 j j:ℂ):=by unfold omega2 lambda;push_cast;ring
  rw [E,add_smul,one_smul]
theorem physical_eigen (j:ℕ) (P:harmonicBiforms 2 j j) (t p:Vec 2) (ht:Regular t):
    op (evaluate 2 P.val.val) t p=(omega2 j:ℂ)*evaluate 2 P.val.val t p:=by
  rw [←geometric P.val.property t p ht,harmonic]
  change MvPolynomial.eval _ (_ • _)=_
  rw [MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C];rfl
theorem frequencies (j:ℕ) (ω:ℝ) {u:ℂ} (hu:u≠0):
    -(ω:ℂ)^2*u+(omega2 j:ℂ)*u=0↔ω=(j:ℝ)+1 ∨ ω= -((j:ℝ)+1):=by
  have t:(-(ω:ℂ)^2*u+(omega2 j:ℂ)*u)=((j+1:ℂ)-ω)*((j+1:ℂ)+ω)*u:=by unfold omega2;push_cast;ring
  rw [t];simp only [mul_eq_zero,hu,or_false,sub_eq_zero,add_eq_zero_iff_eq_neg]
  constructor
  · rintro (h|h)
    · left;exact_mod_cast h.symm
    · right;exact_mod_cast (show (ω:ℂ)= -((j:ℂ)+1) by linear_combination h)
  · rintro (rfl|rfl) <;> push_cast <;> simp
theorem dimension (j:ℕ):mult 2 0 j=(j+1)^3:=by
  unfold mult;rw [zero_add];cases j with
  | zero=>rw [dim_zero];decide
  | succ j=>
    rw [dim_succ]
    let A:=(j+1+2).choose 2;let B:=(j+2).choose 2
    have BA:B≤A:=Nat.choose_le_choose _ (by omega)
    have H:B*B≤A*A:=Nat.mul_le_mul BA BA
    change A*A-B*B=_
    apply (Nat.cast_inj (R:=ℚ)).mp
    rw [Nat.cast_sub H,Nat.cast_mul,Nat.cast_mul]
    dsimp only [A,B];simp only [Nat.cast_choose_two,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat];ring
theorem monotone:StrictMono omega2:=by
  apply strictMono_nat_of_lt_succ;intro j;unfold omega2;push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) j]
theorem escapes:Tendsto omega2 atTop atTop:=by
  apply Filter.tendsto_atTop.mpr;intro a;obtain ⟨m,M⟩:=exists_nat_gt a
  filter_upwards [Filter.eventually_ge_atTop m] with j hj
  have H:(m:ℝ)≤j:=by exact_mod_cast hj
  unfold omega2;nlinarith [sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]
theorem positive (j:ℕ):0<mult 2 0 j:=by rw [dimension];positivity
abbrev hessian:=ProjectiveBandTheory.positiveLaplacian 2 0 omega2
theorem selfAdjointHessian:IsSelfAdjoint hessian:=ProjectiveBandTheory.selfAdjoint _ _ _
theorem multiplicity (j:ℕ):
    Module.finrank ℂ (ProjectiveBandTheory.eigenspace 2 0 omega2 (omega2 j))=(j+1)^3:=
  (ProjectiveBandTheory.exact_multiplicity _ _ _ monotone.injective j).trans (dimension j)
theorem complete_spectrum (z:ℂ):¬HilbertResolvent.Regular hessian z↔∃j:ℕ,z=(omega2 j:ℂ):=
  ProjectiveBandTheory.spectrum_exact _ _ _ escapes positive z
theorem compact_inverse (z:ℂ) (hz:¬∃j:ℕ,z=(omega2 j:ℂ)):
    ∃R:Space 2 0→L[ℂ]Space 2 0,Resolves hessian z R ∧ IsCompactOperator R:=
  ProjectiveBandTheory.compact_inverse _ _ _ escapes positive z hz
end AdS4CFT3.DibaryonAdSModes
#print axioms AdS4CFT3.DibaryonAdSModes.physical_eigen
#print axioms AdS4CFT3.DibaryonAdSModes.multiplicity
#print axioms AdS4CFT3.DibaryonAdSModes.complete_spectrum
