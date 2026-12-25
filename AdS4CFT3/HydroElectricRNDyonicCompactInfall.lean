import AdS4CFT3.HydroElectricRNDyonicOddAnalyticDoublet
import AdS4CFT3.HydroElectricRNDyonicAxialVariation
/-!
# Actual source-normalized ingoing axial family at the RN collision

The compact kernel is instantiated with the explicit regular seed. It
provides Y and Y' at *every* exterior radius, jointly analytic in the
physical quotient coordinates. The equation below is the conserved
radial form, with future-horizon flux fixed by the integral to u=1.
-/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
open AdS4CFT3.Planar
namespace RN
open SeedMoment

private theorem seedC:Continuous seed:=by
  apply continuous_iff_continuousAt.mpr;intro u
  exact (integrand_cont.integral_hasStrictDerivAt 1 u).hasDerivAt.exp.continuousAt

def φ:X:=⟨fun u=>(seed u:ℂ),Complex.continuous_ofReal.comp (seedC.comp continuous_subtype_val)⟩
def β:X:=⟨fun u=>(ratio u:ℂ),by
  apply continuous_iff_continuousAt.mpr;intro u
  exact Complex.continuous_ofReal.continuousAt.comp ((ratio_cont u.property).comp continuous_subtype_val.continuousAt)⟩
def D:X:=⟨fun u=>(((g u*seed u)⁻¹:ℝ):ℂ),by
  apply continuous_iff_continuousAt.mpr;intro u
  have nz:g u*seed u≠0:=mul_ne_zero (SeedMoment.positive u.property).1.ne' (Real.exp_ne_zero _)
  exact Complex.continuous_ofReal.continuousAt.comp
    (((((gD u).continuousAt.mul seedC.continuousAt).inv₀ nz)).comp continuous_subtype_val.continuousAt)⟩
def actual:InverseData:=⟨inverseFlux D φ,β⟩

def speed (p:Param) (t:ℂ):X:=actual.sheet p t
def relative (p:Param) (t:ℂ):X:=1-primitive (speed p t)
def field (p:Param) (t:ℂ):X:=φ*relative p t
def momentum (p:Param) (t:ℂ):X:=β*field p t+φ*speed p t

def eve (p:Param):X:=φ*(1-primitive (actual.sol p).1)
def odd (p:Param):X:= -(φ*primitive (actual.sol p).2)
def eveP (p:Param):X:=β*eve p+φ*(actual.sol p).1
def oddP (p:Param):X:=β*odd p+φ*(actual.sol p).2

lemma field_split (p:Param) (t:ℂ):field p t=eve p+t • odd p:=by
  unfold field relative speed InverseData.sheet eve odd
  rw [map_add,map_smul];ext u
  simp only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.add_apply,
    ContinuousMap.neg_apply,ContinuousMap.one_apply,ContinuousMap.smul_apply,smul_eq_mul];ring
lemma momentum_split (p:Param) (t:ℂ):momentum p t=eveP p+t • oddP p:=by
  unfold momentum eveP oddP;rw [field_split];unfold speed InverseData.sheet;ext u
  simp only [ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul];ring

theorem analytic_fields:
    AnalyticAt ℂ eve 0 ∧AnalyticAt ℂ odd 0 ∧AnalyticAt ℂ eveP 0 ∧AnalyticAt ℂ oddP 0:=by
  have A:=actual.analytic
  have e:AnalyticAt ℂ (fun p=>(actual.sol p).1) 0:=analyticAt_fst.comp A
  have o:AnalyticAt ℂ (fun p=>(actual.sol p).2) 0:=analyticAt_snd.comp A
  have le:AnalyticAt ℂ eve 0:=analyticAt_const.fun_mul
    (analyticAt_const.fun_sub ((primitive.analyticAt _).comp e))
  have lo:AnalyticAt ℂ odd 0:=(analyticAt_const.fun_mul ((primitive.analyticAt _).comp o)).neg
  exact ⟨le,lo,(analyticAt_const.fun_mul le).fun_add (analyticAt_const.fun_mul e),
    (analyticAt_const.fun_mul lo).fun_add (analyticAt_const.fun_mul o)⟩

def Hrange (u:ℝ) (hu:u∈Icc (0:ℝ) 1):Dom:=⟨u,hu⟩
lemma lift_φ {v:ℝ} (hv:v∈Icc (0:ℝ) 1):DC.lift φ v=(seed v:ℂ):=by
  change (seed (DC.clip v):ℂ)=_;rw [DC.clip_val hv]

theorem horizon (p:Param) (t:ℂ):field p t (Hrange 1 (by norm_num))=1:=by
  change (seed 1:ℂ)*(1-(primitive (speed p t)) (Hrange 1 _))=1
  rw [integral_substitution,show seed 1=1 from SeedMoment.actual.normalized];simp [Hrange]

def driving (p:Param) (t:ℂ):X:=actual.drive p t*relative p t+(2*p.2) • speed p t

theorem exterior:∀ᶠp in 𝓝 (0:Param),∀t:ℂ,t^2=p.1 → ∀u:Dom,
    (((1-(u:ℝ))^2*g u*seed u:ℝ):ℂ)*(speed p t u)=
       -(∫v in (u:ℝ)..1,(1-(v:ℂ))*DC.lift (φ*driving p t) v):=by
  filter_upwards [actual.sheet_equation] with p e;intro t tt u
  have hh:speed p t= -(inverseFlux D φ (driving p t)):=e t tt
  have F:=flux_substitution D φ (driving p t) u
  have nz:g u*seed u≠0:=mul_ne_zero (SeedMoment.positive u.property).1.ne' (Real.exp_ne_zero _)
  have c:((g u:ℂ)*(seed u:ℂ))≠0:=by exact_mod_cast nz
  rw [hh];push_cast;change _*(-(inverseFlux D φ (driving p t) u))=_
  change (1-(u:ℂ))^2*(inverseFlux D φ (driving p t)) u=
    (((g u*seed u)⁻¹:ℝ):ℂ)*_ at F
  push_cast at F
  have bound:(1-(u:ℂ))^2*(inverseFlux D φ (driving p t)) u*((g u:ℂ)*(seed u:ℂ))=
      ∫v in (u:ℝ)..1,(1-(v:ℂ))*DC.lift (φ*driving p t) v:=by
    apply (eq_div_iff c).mp
    simpa only [div_eq_inv_mul] using F
  linear_combination (norm:=ring) -bound

def modR (p:Param) (t:ℂ) (u:ℝ):ℂ:=1-∫v in u..1,DC.lift (speed p t) v
theorem relative_eval (p:Param) (t:ℂ) (u:Dom):relative p t u=modR p t u:=by
  change 1-primitive _ u=1-_;rw [integral_substitution] <;> rfl

theorem relativeD (p:Param) (t:ℂ) (u:ℝ):HasDerivAt (modR p t) (DC.lift (speed p t) u) u:=by
  have c:=DC.liftC (speed p t)
  have d:=intervalIntegral.integral_hasDerivAt_left (a:=u) (b:=(1:ℝ)) (c.intervalIntegrable ..)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  apply ((hasDerivAt_const u (1:ℂ)).fun_sub d).congr_deriv;ring

theorem fieldD {u:ℝ} (hu:u∈Icc (0:ℝ) 1) (p:Param) (t:ℂ):
    HasDerivAt (fun v:ℝ=>(seed v:ℂ)*modR p t v)
      (momentum p t (Hrange u hu)) u:=by
  apply (((actual_seed hu).ofReal_comp).fun_mul (relativeD p t u)).congr_deriv
  change _= (ratio u:ℂ)*((seed u:ℂ)*relative p t (Hrange u hu))+
    (seed u:ℂ)*speed p t (Hrange u hu)
  rw [relative_eval];push_cast
  have eq:DC.clip u=Hrange u hu:=Subtype.ext (DC.clip_val hu)
  unfold DC.lift;rw [eq];dsimp only [Hrange];ring

end RN
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd

