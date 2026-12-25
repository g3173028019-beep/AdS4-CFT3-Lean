import AdS4CFT3.VaidyaDiskOnShellVariation
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Finite-cutoff dynamical disk entropy for moving HRT embeddings

The profile may change radius, depth, and time. The meridian velocities
used in its action are the actual `deriv` of the embeddings. A
differentiable two-parameter family about the vacuum hemisphere with
a fixed UV rim has the same first variation as the frozen hemisphere:
the difference is an exactly integrated boundary current. A standard
local integrable Lipschitz bound suffices to exchange differentiation
and the integral. This is an envelope statement, not an assertion of
existence of a nonlinear HRT branch for every source.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.VaidyaDisk
open AdS4CFT3.AnnularRT AdS4CFT3.AnnularHRT

structure PolarFamily where
  r : ℝ→ℝ→ℝ
  z : ℝ→ℝ→ℝ
  T : ℝ→ℝ→ℝ

def PolarFamily.mass (F : PolarFamily) (M : ℝ→ℝ) (η s : ℝ) := η*M (F.T η s-F.z η s)
def PolarFamily.density (F : PolarFamily) (M : ℝ→ℝ) (η s : ℝ) :=
  curveDensity (F.r η s) (F.z η s) (deriv (F.r η) s) (deriv (F.z η) s)
    (deriv (F.T η) s) (F.mass M η s)
def PolarFamily.area (F : PolarFamily) (M : ℝ→ℝ) (a η : ℝ) := ∫s in a..π/2,F.density M η s

def PolarFamily.Vacuum (F : PolarFamily) (R t : ℝ) : Prop :=
  F.r 0=(fun s=>R*cos s) ∧ F.z 0=(fun s=>R*sin s) ∧ F.T 0=(fun _=>t)
def PolarFamily.FixedRim (F : PolarFamily) (a : ℝ) : Prop :=
  (∀η,F.r η a=F.r 0 a) ∧ ∀η,F.z η a=F.z 0 a

structure FamilyJets (F : PolarFamily) (a : ℝ) where
  radial : ℝ→ℝ
  vertical : ℝ→ℝ
  radialSlope : ℝ→ℝ
  verticalSlope : ℝ→ℝ
  timeSlope : ℝ→ℝ
  radialJet : ∀s∈Icc a (π/2),HasDerivAt (fun η=>F.r η s) (radial s) 0
  verticalJet : ∀s∈Icc a (π/2),HasDerivAt (fun η=>F.z η s) (vertical s) 0
  radialSlopeJet : ∀s∈Icc a (π/2),HasDerivAt (fun η=>deriv (F.r η) s) (radialSlope s) 0
  verticalSlopeJet : ∀s∈Icc a (π/2),HasDerivAt (fun η=>deriv (F.z η) s) (verticalSlope s) 0
  timeSlopeJet : ∀s∈Icc a (π/2),HasDerivAt (fun η=>deriv (F.T η) s) (timeSlope s) 0
  radialMixed : ∀s∈Icc a (π/2),HasDerivAt radial (radialSlope s) s
  verticalMixed : ∀s∈Icc a (π/2),HasDerivAt vertical (verticalSlope s) s

def FamilyJets.shape {F : PolarFamily} {a : ℝ} (J : FamilyJets F a) (R s : ℝ) :=
  shapeRate R s (J.radial s) (J.vertical s) (J.radialSlope s) (J.verticalSlope s)

theorem PolarFamily.actual_tangent (F : PolarFamily) {η s : ℝ} (φ : ℝ)
    (Hr : DifferentiableAt ℝ (F.r η) s) (Hz : DifferentiableAt ℝ (F.z η) s) (Ht : DifferentiableAt ℝ (F.T η) s) :
    EventVelocityAt (fun h=>revEvent (F.T η h) (F.r η h) (F.z η h) φ)
      (revVelocity (F.r η s) φ (deriv (F.r η) s) (deriv (F.z η) s) (deriv (F.T η) s) 0) s :=
  revolved_event_velocity Hr.hasDerivAt Hz.hasDerivAt Ht.hasDerivAt (hasDerivAt_const s φ)

theorem sin_pos_polar_interval {a s : ℝ} (A : 0<a) (S : s∈Icc a (π/2)) : 0<sin s :=
  sin_pos_of_pos_of_lt_pi (A.trans_le S.1) (by linarith only [S.2,pi_pos])

theorem vacuum_jets {F : PolarFamily} {R t : ℝ} (V : F.Vacuum R t) (s : ℝ) :
    deriv (F.r 0) s= -R*sin s ∧ deriv (F.z 0) s=R*cos s ∧ deriv (F.T 0) s=0 := by
  rw [V.1,V.2.1,V.2.2]
  exact ⟨by simpa only [mul_neg,neg_mul] using ((hasDerivAt_cos s).const_mul R).deriv,
    ((hasDerivAt_sin s).const_mul R).deriv,(hasDerivAt_const s t).deriv⟩

theorem fixed_rim_current {F : PolarFamily} {a : ℝ} (J : FamilyJets F a) (A : a≤π/2) (H : F.FixedRim a) (R : ℝ) :
    boundaryCurrent R J.radial J.vertical a=0 := by
  have r0 : HasDerivAt (fun η=>F.r η a) 0 0 := by simpa only [H.1] using (hasDerivAt_const (0:ℝ) (F.r 0 a))
  have z0 : HasDerivAt (fun η=>F.z η a) 0 0 := by simpa only [H.2] using (hasDerivAt_const (0:ℝ) (F.z 0 a))
  have r := (J.radialJet a ⟨le_rfl,A⟩).unique r0
  have z := (J.verticalJet a ⟨le_rfl,A⟩).unique z0
  simp [boundaryCurrent,r,z]

theorem family_density_variation {F : PolarFamily} {R a t s : ℝ} (P : 0<R) (A : 0<a) (S : s∈Icc a (π/2))
    (V : F.Vacuum R t) (J : FamilyJets F a) (M : ℝ→ℝ) (C : ContinuousAt (fun η=>M (F.T η s-F.z η s)) 0) :
    HasDerivAt (fun η=>F.density M η s) (J.shape R s+fieldRate R t M s) 0 := by
  obtain ⟨u,v,w⟩ := vacuum_jets V s
  have B : HasDerivAt (fun η=>F.mass M η s) (M (t-R*sin s)) 0 := by
    simpa only [PolarFamily.mass,V.2.1,V.2.2] using injection_derivative C
  exact full_hemisphere_derivative P (sin_pos_polar_interval A S) M
    (J.radialJet s S) (J.verticalJet s S) (J.radialSlopeJet s S) (J.verticalSlopeJet s S)
    (J.timeSlopeJet s S) B (congrFun V.1 s) (congrFun V.2.1 s) u v w (zero_mul _)

theorem integrated_shape_vanishes {F : PolarFamily} {R a : ℝ} (P : 0<R) (A : a∈Ioc (0:ℝ) (π/2))
    (J : FamilyJets F a) (H : F.FixedRim a) (I : IntervalIntegrable (J.shape R) volume a (π/2)) :
    (∫s in a..π/2,J.shape R s)=0 := by
  have X := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=boundaryCurrent R J.radial J.vertical) (fun s S=>by
    rw [uIcc_of_le A.2] at S
    exact spatial_rate_is_boundary P (sin_pos_polar_interval A.1 S).ne' (J.radialMixed s S) (J.verticalMixed s S)) I
  simpa only [tip_has_no_current,fixed_rim_current J A.2 H R,sub_zero] using X

theorem regulated_moving_area_response {F : PolarFamily} {R a t : ℝ} (P : 0<R) (A : a∈Ioc (0:ℝ) (π/2))
    (V : F.Vacuum R t) (J : FamilyJets F a) (H : F.FixedRim a) (M : ℝ→ℝ)
    (SI : IntervalIntegrable (J.shape R) volume a (π/2)) (MI : IntervalIntegrable (fieldRate R t M) volume a (π/2))
    (C : ∀ᵐ s ∂volume.restrict (Ioc a (π/2)),ContinuousAt (fun η=>M (F.T η s-F.z η s)) 0)
    {U : Set ℝ} (NU : U∈𝓝 (0:ℝ)) {bound : ℝ→ℝ}
    (ME : ∀ᶠ η in 𝓝 (0:ℝ), AEStronglyMeasurable (F.density M η) (volume.restrict (Ioc a (π/2))))
    (base : IntegrableOn (F.density M 0) (Ioc a (π/2)))
    (lip : ∀ᵐ s ∂volume.restrict (Ioc a (π/2)),LipschitzOnWith (Real.nnabs (bound s)) (fun η=>F.density M η s) U)
    (bd : IntegrableOn bound (Ioc a (π/2))) :
    HasDerivAt (F.area M a) (∫z in R*sin a..R,M (t-z)*weight R z) 0 := by
  have I := (intervalIntegrable_iff_integrableOn_Ioc_of_le A.2).mp (SI.add MI)
  have DX := hasDerivAt_integral_of_dominated_loc_of_lip NU ME base I.aestronglyMeasurable lip bd (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc,C] with s (Q : s∈Ioc a (π/2)) X
    exact family_density_variation P A.1 ⟨Q.1.le,Q.2⟩ V J M X)
  have F0 := integrated_shape_vanishes P A J H SI
  have eq : (∫ s in a..π/2,J.shape R s+fieldRate R t M s)=∫z in R*sin a..R,M (t-z)*weight R z := by
    rw [intervalIntegral.integral_add SI MI,F0,zero_add,angular_source_integral P ⟨A.1.le,A.2⟩]
  unfold PolarFamily.area
  simp_rw [intervalIntegral.integral_of_le A.2] at eq ⊢
  exact DX.2.congr_deriv eq

#print axioms integrated_shape_vanishes
#print axioms regulated_moving_area_response
end AdS4CFT3.VaidyaDisk
