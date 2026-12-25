import AdS4CFT3.D4FluxTTConstraintWeylCommutators
import AdS4CFT3.D4FluxPolynomialOrbitalOperator

/-! # Exact invariance of normal, gamma and gradient test families

On the true round sphere the angular Dirac shifts by a constant from
the Weyl–Clifford operator L. The three weak transverse tests are
normal multiplication X_a, ambient gamma multiplication and projected
gradient K_a. The commutators close on these three types of tests:
the gamma evolution includes the projected gradient of normal
Clifford multiplication, which must not be discarded.

This closure is the algebraic input for reduction of the actual
Hilbert spectral projections to the physical transverse subspace. -/
noncomputable section
namespace AdS4CFT3.D4FluxTTConstraintSphereInvariance
open D4FluxRaritaWeylCliffordAlgebra
open D4FluxRaritaActualPolynomialOps (F actual value)
open D4FluxRaritaPolynomialFieldJets (Spin G G_full evaluate evaluate_X evaluate_Gamma)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify complex_unit)
open D4FluxAmbientSphereCliffordSplit (normal normal_square normal_apply unit)
open D4FluxTTConstraintWeylCommutators
open D4FluxOrdinarySphereContinuousCore (Fun evF evF_apply)
open D4FluxOrdinaryPolynomialOrbit (atPoint at_evF angular_match orbit)
open D4FluxActualOrdinarySphereModes (projectedJet jet angularD spinJet slash_eval projected_radial_zero)
open D4FluxOrdinarySpinorGreen (angular)
abbrev T:=L actual
abbrev P:=K actual

theorem eval_slash_square (n:Sphere) (f:F):
    evaluate (complexify n.1) (slash actual (slash actual f))=evaluate (complexify n.1) f:=by
  rw [show evaluate (complexify n.1) (slash actual (slash actual f))=
    normal G (complexify n.1) (evaluate (complexify n.1) (slash actual f)) from slash_eval _ _,
    show evaluate (complexify n.1) (slash actual f)=normal G (complexify n.1) (evaluate (complexify n.1) f)
      from slash_eval _ _,normal_square G G_full _ (complex_unit n)]

theorem eval_T_slash (n:Sphere) (f:F):
    evaluate (complexify n.1) (D actual f-slash actual (Euler actual f))=
      evaluate (complexify n.1) (slash actual (T f)):=by
  simp only [L_apply,map_sub,eval_slash_square]
theorem T_X (n:Sphere) (f:F) (a:Axis):
    evaluate (complexify n.1) (T (actual.X a f))=
      evaluate (complexify n.1) (actual.X a (T f+f)-actual.Γ a (slash actual f)):=by rw [L_X]
theorem T_gamma (n:Sphere) (f:F) (a:Axis):
    evaluate (complexify n.1) (T (actual.Γ a f))=
      evaluate (complexify n.1) (actual.Γ a (T f-(2:ℂ) • f)+(2:ℂ) • P a (slash actual f)+
        (2:ℂ) • actual.X a (slash actual (f-T f))):=by
  rw [L_gamma]
  have E:=eval_T_slash n f
  simp only [map_sub] at E
  simp only [map_add,map_sub,map_smul,evaluate_X,evaluate_Gamma]
  rw [←E]
  module
theorem T_gradient (n:Sphere) (f:F) (a:Axis):
    evaluate (complexify n.1) (T (P a f))=
      evaluate (complexify n.1) (P a (T f+f)-actual.Γ a (slash actual (T f))):=by
  rw [L_K]
  rw [map_sub,evaluate_Gamma, eval_T_slash,map_sub,evaluate_Gamma]

theorem grad_eval (n:Sphere) (f:F) (a:Axis):
    evaluate (complexify n.1) (P a f)=projectedJet (complexify n.1) f a:=by
  simp only [K_apply,map_sub,evaluate_X,projectedJet,jet,Euler_apply,map_sum,Finset.smul_sum]

theorem continuous_T (f:F):evF (T f)=angular (evF f) (orbit f)+(7/2:ℂ) • evF f:=
  D4FluxPolynomialOrbitalOperator.continuous_T f

def testNormal (f:F) : Axis→Fun:=fun a=>evF (actual.X a f)
def testGamma (f:F) : Axis→Fun:=fun a=>evF (actual.Γ a f)
def testGradient (f:F) : Axis→Fun:=fun a=>evF (P a f)
def testSpan:Submodule ℂ (Axis→Fun):=
  Submodule.span ℂ (Set.range testNormal ∪ Set.range testGamma ∪ Set.range testGradient)
theorem normal_mem (f:F):testNormal f∈testSpan:=
  Submodule.subset_span (Or.inl (Or.inl ⟨f,rfl⟩))
theorem gamma_mem (f:F):testGamma f∈testSpan:=
  Submodule.subset_span (Or.inl (Or.inr ⟨f,rfl⟩))
theorem gradient_mem (f:F):testGradient f∈testSpan:=
  Submodule.subset_span (Or.inr ⟨f,rfl⟩)

theorem T_on_normal (f:F):(fun a=>evF (T (actual.X a f)))=
    testNormal (T f+f)-testGamma (slash actual f):=by
  funext a
  change evF _=evF _-evF _
  rw [←map_sub]
  funext c s;ext n
  have E:=T_X n f a
  simpa only [testNormal,testGamma,testGradient,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,evF_apply] using congrFun (congrFun E c) s
theorem T_on_gamma (f:F):(fun a=>evF (T (actual.Γ a f)))=
    testGamma (T f-(2:ℂ) • f)+(2:ℂ) • testGradient (slash actual f)+
      (2:ℂ) • testNormal (slash actual (f-T f)):=by
  funext a
  change evF _=evF _+(2:ℂ) • evF _+(2:ℂ) • evF _
  rw [←evF.map_smul,←evF.map_smul,←evF.map_add,←evF.map_add]
  funext c s;ext n
  have E:=T_gamma n f a
  simpa only [testNormal,testGamma,testGradient,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,evF_apply] using congrFun (congrFun E c) s
theorem T_on_gradient (f:F):(fun a=>evF (T (P a f)))=
    testGradient (T f+f)-testGamma (slash actual (T f)):=by
  funext a
  change evF _=evF _-evF _
  rw [←map_sub]
  funext c s;ext n
  have E:=T_gradient n f a
  simpa only [testNormal,testGamma,testGradient,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,evF_apply] using congrFun (congrFun E c) s
theorem invariant_normal (f:F):(fun a=>evF (T (actual.X a f)))∈testSpan:=by
  rw [T_on_normal];exact testSpan.sub_mem (normal_mem _) (gamma_mem _)
theorem invariant_gamma (f:F):(fun a=>evF (T (actual.Γ a f)))∈testSpan:=by
  rw [T_on_gamma]
  exact testSpan.add_mem (testSpan.add_mem (gamma_mem _) (testSpan.smul_mem _ (gradient_mem _)))
    (testSpan.smul_mem _ (normal_mem _))
theorem invariant_gradient (f:F):(fun a=>evF (T (P a f)))∈testSpan:=by
  rw [T_on_gradient];exact testSpan.sub_mem (gradient_mem _) (gamma_mem _)
end D4FluxTTConstraintSphereInvariance
#print axioms AdS4CFT3.D4FluxTTConstraintSphereInvariance.invariant_normal
#print axioms AdS4CFT3.D4FluxTTConstraintSphereInvariance.invariant_gamma
#print axioms AdS4CFT3.D4FluxTTConstraintSphereInvariance.invariant_gradient
