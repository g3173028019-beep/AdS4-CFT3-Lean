import AdS4CFT3.HydroElectricRNDyonicAxialVariation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!
# Constructing the regular axial first-variation on the full interval

Let ψ=φ I and integrate its Wronskian from the horizon. Its apparent
double pole at u=1 is removable: rescaling v=1−t(1−u) in the tail
integral gives a regular kernel on the fixed square 0≤u,t≤1. Thus the
first variation underlying the sign bound exists globally; its boundary
normalization does not enter the transverse physical admittance.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.SeedMoment
open AdS4CFT3.Planar

def photonAtom (u:ℝ):ℝ:=u*(1-u)*seed u
def tailMoment (u:ℝ):ℝ:=∫v in u..1,photonAtom v
def point (u t:ℝ):ℝ:=1-(1-u)*t
def cap (u:ℝ):ℝ:=∫t in (0:ℝ)..1,t*point u t*seed (point u t)
def speed (u:ℝ):ℝ:=cap u/(g u*seed u)

theorem seedContinuous:Continuous seed:=by
  apply continuous_iff_continuousAt.mpr;intro u
  exact (integrand_cont.integral_hasStrictDerivAt 1 u).hasDerivAt.exp.continuousAt

theorem capContinuous:Continuous cap:=by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p:ℝ×ℝ=>p.2*point p.1 p.2*seed (point p.1 p.2))
  have cp:Continuous (fun p:ℝ×ℝ=>point p.1 p.2):=by unfold point;fun_prop
  exact (continuous_snd.mul cp).mul (seedContinuous.comp cp)

theorem speedOn {u:ℝ} (h:u∈Icc (0:ℝ) 1):ContinuousAt speed u:=by
  exact capContinuous.continuousAt.div ((gD u).continuousAt.mul seedContinuous.continuousAt)
    (mul_ne_zero (positive h).1.ne' (Real.exp_ne_zero _))

theorem horizon_speed:speed 1=1/(2*g 1):=by
  have h:cap 1=1/2:=by
    have e:(fun t:ℝ=>t*point 1 t*seed (point 1 t))=fun t=>t:=by
      funext t;simpa [point,seed]
    rw [cap,e,integral_id];norm_num
  rw [speed,h,show seed 1=1 from actual.normalized];ring

theorem tail_identity (u:ℝ):tailMoment u=(1-u)^2*cap u:=by
  have s:=intervalIntegral.smul_integral_comp_mul_add (a:=(0:ℝ)) (b:=1) photonAtom (u-1) 1
  have t:(fun z:ℝ=>photonAtom ((u-1)*z+1))=(fun z=>(1-u)*(z*point u z*seed (point u z))):=by
    funext z;unfold photonAtom;rw [show (u-1)*z+1=point u z by unfold point;ring]
    unfold point;ring
  rw [t,intervalIntegral.integral_const_mul] at s
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] at s
  unfold tailMoment cap;rw [intervalIntegral.integral_symm]
  linear_combination (norm:=ring) s

theorem flux_identity {u:ℝ} (hu:u∈Icc (0:ℝ) 1):
    aweight u*seed u*speed u=tailMoment u:=by
  rw [tail_identity];unfold aweight speed
  field_simp [(positive hu).1.ne',show seed u≠0 from Real.exp_ne_zero _] <;> ring

def extension (u:ℝ):ℝ:=speed (DC.clip u)

theorem extensionContinuous:Continuous extension:=by
  apply continuous_iff_continuousAt.mpr;intro u
  exact (speedOn (DC.clip u).property).comp (f:=fun t:ℝ=>(DC.clip t:ℝ)) ((continuous_subtype_val.comp DC.clipC).continuousAt)

def intSpeed (u:ℝ):ℝ:=∫x in (1:ℝ)..u,extension x
def firstField (u:ℝ):ℝ:=seed u*intSpeed u
def firstMomentum (u:ℝ):ℝ:=ratio u*firstField u+seed u*speed u

theorem first_deriv {u:ℝ} (hu:u∈Icc (0:ℝ) 1):HasDerivAt firstField (firstMomentum u) u:=by
  have d:HasDerivAt intSpeed (speed u) u:=by
    apply (extensionContinuous.integral_hasStrictDerivAt 1 u).hasDerivAt.congr_deriv
    simp [extension,DC.clip,projIcc_of_mem zero_le_one hu]
  apply ((actual_seed hu).fun_mul d).congr_deriv;unfold firstMomentum firstField;ring

theorem horizon_variation:firstField 1=0 ∧ firstMomentum 1=1/(2*g 1):=by
  have f1:firstField 1=0:=by simp [firstField,intSpeed]
  refine ⟨f1,?_⟩;rw [firstMomentum,f1,mul_zero,zero_add,
    show seed 1=1 from actual.normalized,one_mul,horizon_speed]

theorem tailD (u:ℝ):HasDerivAt tailMoment (-photonAtom u) u:=by
  have c:Continuous photonAtom:=(continuous_id.mul (continuous_const.sub continuous_id)).mul seedContinuous
  exact intervalIntegral.integral_hasDerivAt_left (c.intervalIntegrable ..)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem regular_flux {u:ℝ} (hu:u∈Icc (0:ℝ) 1):
    flux firstField firstMomentum u=tailMoment u:=by
  unfold flux firstMomentum
  calc _=aweight u*seed u*speed u:=by ring
       _=_:=flux_identity hu

def solved_variation:Variation actual:=by
  refine ⟨firstField,firstMomentum,fun u h=>(first_deriv h).continuousAt.continuousWithinAt,?_,?_⟩
  · intro u hu;exact ((ratio_cont hu).mul (first_deriv hu).continuousAt |>.add
      (seedContinuous.continuousAt.mul (speedOn hu))).continuousWithinAt
  · intro u hu
    have hc:u∈Icc (0:ℝ) 1:=⟨hu.1.le,hu.2.le⟩
    have nz:aweight u≠0:=mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hu.2.ne')) (positive hc).1.ne'
    have pos:(1-u)≠0:=sub_ne_zero.mpr hu.2.ne'
    have mem:∀ᶠx in 𝓝 u,x∈Ioo (0:ℝ) 1:=Ioo_mem_nhds hu.1 hu.2
    have eq: firstMomentum=ᶠ[𝓝 u] fun z=>tailMoment z/aweight z+ratio z*firstField z:=by
      filter_upwards [mem] with z hz
      have w:=regular_flux ⟨hz.1.le,hz.2.le⟩
      have nz':aweight z≠0:=mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hz.2.ne'))
        (positive ⟨hz.1.le,hz.2.le⟩).1.ne'
      unfold flux at w;field_simp [nz'];linear_combination (norm:=ring) w
    have D:=(((tailD u).fun_div (weightD u) nz).fun_add
      ((ratioD hc).fun_mul (first_deriv hc))).congr_of_eventuallyEq eq
    let z:=deriv firstMomentum u
    have dz:HasDerivAt firstMomentum z u:=D.differentiableAt.hasDerivAt
    refine ⟨z,first_deriv hc,dz,?_⟩
    have equalFlux:flux firstField firstMomentum=ᶠ[𝓝 u] tailMoment:=by
      filter_upwards [mem] with x hx;exact regular_flux ⟨hx.1.le,hx.2.le⟩
    have direct:HasDerivAt (flux firstField firstMomentum) (-photonAtom u) u:=
      (tailD u).congr_of_eventuallyEq equalFlux
    have chain:=((weightD u).fun_mul (dz.fun_sub ((ratioD hc).fun_mul (first_deriv hc))))
    have exactSlope:=chain.unique direct
    have e1:= (adjoint hc).1;have e2:= (adjoint hc).2
    have aw:aweight u=(1-u)*f u:=by unfold aweight f;ring
    have out:(1-u)*(f u*z+(fp u-χ)*firstMomentum u-
        potential u*firstField u+u*seed u)=0:=by
      unfold photonAtom at exactSlope
      linear_combination (norm:=ring) exactSlope-firstMomentum u*e1+firstField u*e2-z*aw
    simpa only [actual,neg_mul] using eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp out).resolve_left pos)

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.SeedMoment
