import AdS4CFT3.ThermalHairHomogeneousEFModeLinearization
import AdS4CFT3.ThermalHairHomogeneousActualJostConnection

/-!
# True advanced EF original constrained metric and Jost scalar master

The exact EF Einstein momentum and radial-null tangent constraints
are precisely the same blackening and lapse derivative relations
in regular advanced amplitudes as their exterior diagonal forms.
The actual EF KG tangent has radial momentum
r²[S h'+(D f+S rho)p+z h] and temporal density z r² h'.
Eliminating the genuine metric constraints yields

  (r² S h')' = (Uradial-2 z r)h - 2 z r² h',

where Uradial=r² D V''+2 gamma (r³ S p²)'. This is exactly the
original named Jost.Master of the actual finite-hair load. Both
directions are verified, reconstructing the actual EF metric
constraints and angular Einstein row from the regular advanced
Jost wave for z!=0, without a singular diagonal coordinate gauge.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def advancedLinearKGMomentum (z:ℂ) (d s p f ρ h u:ℝ→ℂ) (r:ℝ):ℂ:=
  linearKGMomentum d s p f ρ u r+z*(r:ℂ)^2*h r

def ActualAdvancedLinearKGRow (R:ℝ) (z:ℂ) (d s p b M f ρ h u:ℝ→ℂ):Prop:=
  ∀r>R,HasDerivAt (advancedLinearKGMomentum z d s p f ρ h u)
    ((r:ℂ)^2*d r*(b r*ρ r+M r*h r)-z*(r:ℂ)^2*u r) r

def ActualAdvancedMasterRow (R:ℝ) (γ z:ℂ) (d s p M h u:ℝ→ℂ):Prop:=
  ∀r>R,HasDerivAt (scalarMomentum s u)
    (masterLoad γ 0 d s p M h r-2*z*(r:ℂ)*h r-2*z*(r:ℂ)^2*u r) r

theorem actual_advanced_KG_momentum_elimination
    {R:ℝ} {γ z:ℂ} {d s p b f ρ h u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b)
    (A:NonstaticConstraintRows R γ z d s p f ρ h u) (zn:z≠0)
    {r:ℝ} (hr:R<r):
    advancedLinearKGMomentum z d s p f ρ h u r=
      scalarMomentum s u r+(backgroundMomentum s p r*ρ r-2*γ*backreaction s p r*h r+
        z*(r:ℂ)^2*h r):=by
  unfold advancedLinearKGMomentum
  rw [actual_KG_momentum_eliminated G A zn hr]
  ring

theorem actual_advanced_lapse_plus_time_jet
    {R:ℝ} {γ z:ℂ} {d s p b f ρ h u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b)
    (A:NonstaticConstraintRows R γ z d s p f ρ h u)
    {r:ℝ} (hr:R<r):
    HasDerivAt (fun t=>backgroundMomentum s p t*ρ t-2*γ*backreaction s p t*h t+
      z*(t:ℂ)^2*h t)
      ((r:ℂ)^2*d r*b r*ρ r-2*γ*deriv (backreaction s p) r*h r+
        z*(2*(r:ℂ)*h r+(r:ℂ)^2*u r)) r:=by
  have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have T:=((I.fun_pow 2).fun_mul (A.scalar r hr)).const_mul z
  have E:=actual_lapse_backreaction_derivative G A hr
  apply ((E.fun_add T).congr_of_eventuallyEq (Eventually.of_forall (fun t=>by ring))).congr_deriv
  ring

theorem true_advanced_homogeneous_master_equivalence
    {R:ℝ} {γ z:ℂ} {d s p b M f ρ h u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) (A:NonstaticConstraintRows R γ z d s p f ρ h u)
    (zn:z≠0):
    ActualAdvancedLinearKGRow R z d s p b M f ρ h u↔
      ActualAdvancedMasterRow R γ z d s p M h u:=by
  have eq(r:ℝ)(hr:R<r):advancedLinearKGMomentum z d s p f ρ h u=ᶠ[𝓝 r]
      (fun t=>scalarMomentum s u t+(backgroundMomentum s p t*ρ t-2*γ*backreaction s p t*h t+
        z*(t:ℂ)^2*h t)):=by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact actual_advanced_KG_momentum_elimination G A zn ht
  constructor
  · intro L r hr
    have K:=(L r hr).congr_of_eventuallyEq (eq r hr).symm
    have E:=actual_advanced_lapse_plus_time_jet G A hr
    apply ((K.fun_sub E).congr_of_eventuallyEq (Eventually.of_forall (fun t=>by ring))).congr_deriv
    unfold masterLoad
    ring
  · intro L r hr
    have E:=actual_advanced_lapse_plus_time_jet G A hr
    apply (((L r hr).fun_add E).congr_of_eventuallyEq (eq r hr)).congr_deriv
    unfold masterLoad
    ring

theorem actual_advanced_master_iff_Jost_physical {P:PhysicalWeylProblem}
    (B:WeylBackground P) (z:ℂ) (h:ℝ→ℂ) (V:∀r>P.R,DifferentiableAt ℝ h r):
    ActualAdvancedMasterRow P.R P.g z (realLift P.d) (realLift P.s)
      (realLift P.p) (realLift P.M) h (deriv h)↔
      Jost.Master P.R z P.s (actualHomogeneousRadialLoad P) h:=by
  have momentum:scalarMomentum (realLift P.s) (deriv h)=Jost.momentum (Jost.principal P.s) h:=by
    funext r
    unfold scalarMomentum Jost.momentum Jost.principal realLift
    push_cast
    rfl
  have eq(r:ℝ)(hr:P.R<r):masterLoad P.g 0 (realLift P.d) (realLift P.s) (realLift P.p)
      (realLift P.M) h r-2*z*(r:ℂ)*h r-2*z*(r:ℂ)^2*deriv h r=
        Jost.load z (actualHomogeneousRadialLoad P) r*h r-2*z*(r:ℂ)^2*deriv h r:=by
    rw [actual_homogeneous_master_Jost_load B hr 0 h]
    unfold Jost.load
    ring
  constructor
  · intro H
    refine ⟨V,?_⟩
    intro r hr
    have E:=H r hr
    rwa [momentum,eq r hr] at E
  · intro H r hr
    rw [momentum,eq r hr]
    exact H.kg r hr

theorem reconstruct_actual_advanced_EF_Jost_master
    {P:PhysicalWeylProblem} (B:WeylBackground P) {z:ℂ} (zn:z≠0)
    {h ρ:ℝ→ℂ} (M:Jost.Master P.R z P.s (actualHomogeneousRadialLoad P) h)
    (L:∀r>P.R,HasDerivAt ρ (2*(P.g:ℂ)*(r:ℂ)*realLift P.p r*deriv h r) r):
    let f:=fun r:ℝ=>-2*(P.g:ℂ)*(r:ℂ)*black (realLift P.d) (realLift P.s) r*realLift P.p r*h r
    NonstaticConstraintRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) f ρ h (deriv h)∧
      ActualAdvancedLinearKGRow P.R z (realLift P.d) (realLift P.s) (realLift P.p)
        (realLift P.b) (realLift P.M) f ρ h (deriv h)∧
      ∀r>P.R,f r+(r:ℂ)*deriv f r+(r:ℂ)*f r*(deriv (realLift P.d) r/realLift P.d r)+
        (r:ℂ)*black (realLift P.d) (realLift P.s) r*deriv ρ r+
        2*(P.g:ℂ)*(r:ℂ)^2*realLift P.b r*h r=0:=by
  let G:=actual_homogeneous_background B
  let f:=fun r:ℝ=>-2*(P.g:ℂ)*(r:ℂ)*black (realLift P.d) (realLift P.s) r*realLift P.p r*h r
  have A:NonstaticConstraintRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) f ρ h (deriv h):=
    ⟨fun r hr=>(M.field r hr).hasDerivAt,fun r hr=>by dsimp [f];ring,L⟩
  have K:=(actual_advanced_master_iff_Jost_physical B z h M.field).mpr M
  exact ⟨A,(true_advanced_homogeneous_master_equivalence G A zn).mpr K,
    fun r hr=>actual_nonstatic_angular_constraint G A zn hr⟩

#print axioms true_advanced_homogeneous_master_equivalence
#print axioms actual_advanced_master_iff_Jost_physical
#print axioms reconstruct_actual_advanced_EF_Jost_master
end AdS4CFT3.Scalar.Thermal.Homogeneous
