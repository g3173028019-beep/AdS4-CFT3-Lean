import AdS4CFT3.ProjectiveBandCore
import AdS4CFT3.DibaryonAdSModes
import AdS4CFT3.DibaryonNormalCore
/-! Actual spacetime Jacobi equations in both D4 scalar channels, with
genuine time derivatives and the spatial toric differential. This keeps
the sign of the Wess–Zumino orientation visible before taking energies. -/
noncomputable section
namespace AdS4CFT3.DibaryonSpacetimeModes
open ProjectiveBiform ProjectiveBochner ProjectiveLandauWaves ProjectiveLandauJets ProjectiveLandauOperator ToricGram Complex
open scoped BigOperators LinearPMap
abbrev Wave:=ℝ→Fun 2
def mode (ω:ℝ) (f:Fun 2):Wave:=fun τ=>DibaryonNormalDynamics.wave ω τ • f
def dtime (F:Wave):Wave:=fun τ t p=>deriv (fun s:ℝ=>F s t p) τ
theorem first (ω τ:ℝ) (f:Fun 2) (t p:Vec 2):
    dtime (mode ω f) τ t p=I*ω*DibaryonNormalDynamics.wave ω τ*f t p:=
  ((DibaryonNormalDynamics.timeJet ω τ).1.mul_const (f t p)).deriv
theorem second (ω τ:ℝ) (f:Fun 2) (t p:Vec 2):
    dtime (dtime (mode ω f)) τ t p= -(ω:ℂ)^2*DibaryonNormalDynamics.wave ω τ*f t p:=by
  change deriv (fun s:ℝ=>dtime (mode ω f) s t p) τ=_
  simp only [first];exact ((DibaryonNormalDynamics.timeJet ω τ).2.mul_const (f t p)).deriv
def charged (F:Wave) (τ:ℝ) (t p:Vec 2):ℂ:=
  4*dtime (dtime F) τ t p+12*I*dtime F τ t p-DibaryonNormalDynamics.spatialOp (F τ) t p
def neutral (F:Wave) (τ:ℝ) (t p:Vec 2):ℂ:=
  dtime (dtime F) τ t p+DibaryonAdSModes.op (F τ) t p
theorem charged_factor (ω τ:ℝ) (j:ℕ) (P:harmonicBiforms 2 (j+1) j) (t p:Vec 2) (ht:Regular t):
    charged (mode ω (evaluate 2 P.val.val)) τ t p=
      4*(((j:ℂ)-ω)*(j+ω+3))*mode ω (evaluate 2 P.val.val) τ t p:=by
  let f:=evaluate 2 P.val.val
  have SM:=((compute 2 P.val.property).1)
  rw [show ((j+1:ℕ):ℝ)-j=1 by push_cast;ring] at SM
  have S:=lap_smul (DibaryonNormalDynamics.wave ω τ) SM t p ht
  simp only [Pi.smul_apply,smul_eq_mul] at S
  rw [ProjectiveBochner.normal j P t p ht] at S
  rw [charged,first,second,DibaryonNormalDynamics.spatialOp,mode,S]
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination (12*(ω:ℂ)*DibaryonNormalDynamics.wave ω τ*evaluate 2 P.val.val t p)*Complex.I_mul_I
theorem neutral_factor (ω τ:ℝ) (j:ℕ) (P:harmonicBiforms 2 j j) (t p:Vec 2) (ht:Regular t):
    neutral (mode ω (evaluate 2 P.val.val)) τ t p=
       (((j:ℂ)+1)^2-(ω:ℂ)^2)*mode ω (evaluate 2 P.val.val) τ t p:=by
  have SM:Smooth 0 (evaluate 2 P.val.val):=by simpa using (compute 2 P.val.property).1
  have S:=lap_smul (DibaryonNormalDynamics.wave ω τ) SM t p ht
  have E:=DibaryonAdSModes.physical_eigen j P t p ht
  rw [DibaryonAdSModes.op] at E;rw [neutral,second,DibaryonAdSModes.op,mode,S]
  simp only [Pi.smul_apply,smul_eq_mul]
  unfold DibaryonAdSModes.omega2 at E;push_cast at E
  linear_combination DibaryonNormalDynamics.wave ω τ*E
theorem charged_branches (j:ℕ) (P:harmonicBiforms 2 (j+1) j) (τ:ℝ) (t p:Vec 2) (ht:Regular t):
    charged (mode j (evaluate 2 P.val.val)) τ t p=0 ∧
    charged (mode (-((j:ℝ)+3)) (evaluate 2 P.val.val)) τ t p=0:=by
  simp only [charged_factor _ _ _ _ _ _ ht];push_cast;constructor <;> ring
theorem neutral_branches (j:ℕ) (P:harmonicBiforms 2 j j) (τ:ℝ) (t p:Vec 2) (ht:Regular t):
    neutral (mode ((j:ℝ)+1) (evaluate 2 P.val.val)) τ t p=0 ∧
    neutral (mode (-((j:ℝ)+1)) (evaluate 2 P.val.val)) τ t p=0:=by
  simp only [neutral_factor _ _ _ _ _ _ ht];push_cast;constructor <;> ring
theorem neutral_closure:(ProjectiveBandCore.core 2 0 DibaryonAdSModes.Jac).closure=DibaryonAdSModes.hessian:=by
  apply ProjectiveBandCore.closure_eq
  intro j P
  rw [DibaryonAdSModes.Jac,ProjectiveSectionDifferential.global_formula 2 P.val.property,
    show mixedTrace 2 P.val.val=0 from P.property,mul_zero,smul_zero,sub_zero,smul_smul]
  have e:(DibaryonAdSModes.omega2 j:ℂ)=1+1/4*(lambda 2 (0+j) j:ℂ):=by unfold DibaryonAdSModes.omega2 lambda;push_cast;ring
  rw [e,add_smul,one_smul]
end AdS4CFT3.DibaryonSpacetimeModes
#print axioms AdS4CFT3.DibaryonSpacetimeModes.charged_branches
#print axioms AdS4CFT3.DibaryonSpacetimeModes.neutral_branches
#print axioms AdS4CFT3.DibaryonSpacetimeModes.neutral_closure
