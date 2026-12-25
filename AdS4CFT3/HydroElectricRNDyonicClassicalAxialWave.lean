import AdS4CFT3.HydroElectricRNDyonicCompactMasterODE
import AdS4CFT3.HydroElectricRNDyonicInfallUniqueness
/-!
# From a classical horizon-regular master wave back to the compact kernel

This direction is needed for uniqueness. Merely constructing an
analytic family does not by itself rule out a second nonanalytic choice
of future-horizon solution. The endpoint condition here is exactly
C¹-regularity in ingoing coordinates, with Y(1)=1; no derivative
at the singular endpoint is prescribed.
-/
noncomputable section
open Set Complex Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN
open AdS4CFT3.Planar SeedMoment
structure RegularEF (q:Param) where
  Y : ℝ→ℂ
  W : ℝ→ℂ
  regularY : ContinuousOn Y (Icc (0:ℝ) 1)
  regularW : ContinuousOn W (Icc (0:ℝ) 1)
  normalization : Y 1=1
  equation : ∀u∈Ioo (0:ℝ) 1, ∃z:ℂ,HasDerivAt Y (W u) u ∧ HasDerivAt W z u ∧
    (f u:ℂ)*z+((SeedMoment.fp u:ℂ)-(χ:ℂ)-2*q.2)*W u-
    ((potential u:ℂ)+deltaV (cover q) q.1 u)*Y u=0

namespace RegularEF
variable {q:Param} (Z:RegularEF q)
def relativeWave (u:ℝ):ℂ:=Z.Y u/(seed u:ℂ)
def derivativeWave (u:ℝ):ℂ:=(Z.W u-(ratio u:ℂ)*Z.Y u)/(seed u:ℂ)
lemma seed_nz (u:ℝ):(seed u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
lemma relC:ContinuousOn Z.relativeWave (Icc (0:ℝ) 1):=
  Z.regularY.div (Complex.continuous_ofReal.comp seedContinuous).continuousOn (fun u _=>seed_nz u)
lemma derC:ContinuousOn Z.derivativeWave (Icc (0:ℝ) 1):=by
  have b:ContinuousOn (fun u:ℝ=>(ratio u:ℂ)) (Icc (0:ℝ) 1):=
    fun u h=>Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (ratio_cont h).continuousWithinAt
  exact (Z.regularW.sub (b.mul Z.regularY)).div (Complex.continuous_ofReal.comp seedContinuous).continuousOn
    (fun u _=>seed_nz u)
def normalizedSlope:X:=⟨fun u=>Z.derivativeWave u,Z.derC.domRestrict⟩

lemma actual_slope {u:ℝ} (h:u∈Icc (0:ℝ) 1):DC.lift Z.normalizedSlope u=Z.derivativeWave u:=by
  rw [liftEq _ h];rfl

lemma relD {u:ℝ} (h:u∈Ioo (0:ℝ) 1):HasDerivAt Z.relativeWave (Z.derivativeWave u) u:=by
  obtain ⟨_,hy,_,_⟩:=Z.equation u h
  apply (hy.fun_div (actual_seed ⟨h.1.le,h.2.le⟩).ofReal_comp (seed_nz u)).congr_deriv
  unfold derivativeWave;push_cast;field_simp [seed_nz] <;> ring

theorem recover_field (u:Dom):
    Z.relativeWave u=1-primitive Z.normalizedSlope u:=by
  have sub:Icc (u:ℝ) 1⊆Icc (0:ℝ) 1:=fun v h=>⟨u.property.1.trans h.1,h.2⟩
  have i:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.property.2 (Z.relC.mono sub)
    (fun v (h:v∈Ioo (u:ℝ) 1)=>Z.relD ⟨u.property.1.trans_lt h.1,h.2⟩)
    ((Z.derC.mono sub).intervalIntegrable_of_Icc u.property.2)
  have b:Z.relativeWave 1=1:=by simp [relativeWave,Z.normalization,SeedMoment.actual.normalized]
  rw [b] at i;rw [integral_substitution]
  have same:(∫v in (u:ℝ)..1,DC.lift Z.normalizedSlope v)=∫v in (u:ℝ)..1,Z.derivativeWave v:=by
    apply intervalIntegral.integral_congr;intro v h;rw [uIcc_of_le u.property.2] at h;exact Z.actual_slope (sub h)
  rw [same,i];ring

def flux (u:ℝ):ℂ:=(aweight u:ℂ)*(Z.W u-(ratio u:ℂ)*Z.Y u)
def forcing (u:ℝ):ℂ:=(1-(u:ℂ))*(deltaV (cover q) q.1 u*Z.Y u+2*q.2*Z.W u)
lemma fluxC:ContinuousOn Z.flux (Icc (0:ℝ) 1):=by
  have a:Continuous (fun u:ℝ=>(aweight u:ℂ)):=by unfold aweight g;fun_prop
  have b:ContinuousOn (fun u:ℝ=>(ratio u:ℂ)) (Icc (0:ℝ) 1):=fun u h=>
    Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (ratio_cont h).continuousWithinAt
  exact a.continuousOn.mul (Z.regularW.sub (b.mul Z.regularY))
lemma forceC:ContinuousOn Z.forcing (Icc (0:ℝ) 1):=by
  have v:Continuous (deltaV (cover q) q.1):=by unfold deltaV;fun_prop
  exact (continuous_const.sub Complex.continuous_ofReal).continuousOn.mul
    ((v.continuousOn.mul Z.regularY).add (continuousOn_const.mul Z.regularW))

lemma fluxD {u:ℝ} (h:u∈Ioo (0:ℝ) 1):HasDerivAt Z.flux (Z.forcing u) u:=by
  obtain ⟨z,dy,dw,ode⟩:=Z.equation u h
  have hu:u∈Icc (0:ℝ) 1:=⟨h.1.le,h.2.le⟩
  apply ((weightD u).ofReal_comp.fun_mul (dw.fun_sub ((ratioD hu).ofReal_comp.fun_mul dy))).congr_deriv
  have ww:aweight u=(1-u)*f u:=by unfold aweight f;ring
  obtain ⟨aa,bb⟩:=adjoint hu
  have w:=congrArg (fun x:ℝ=>(x:ℂ)) ww
  have a:=congrArg (fun x:ℝ=>(x:ℂ)) aa
  have b:=congrArg (fun x:ℝ=>(x:ℂ)) bb
  push_cast at a b w ⊢;unfold forcing
  linear_combination (norm:=ring) (1-(u:ℂ))*ode+Z.W u*a-Z.Y u*b+z*w

theorem recover_flux (u:Dom):Z.flux u= -(∫v in (u:ℝ)..1,Z.forcing v):=by
  have sub:Icc (u:ℝ) 1⊆Icc (0:ℝ) 1:=fun v h=>⟨u.property.1.trans h.1,h.2⟩
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.property.2 (Z.fluxC.mono sub)
    (fun v (h:v∈Ioo (u:ℝ) 1)=>Z.fluxD ⟨u.property.1.trans_lt h.1,h.2⟩)
    ((Z.forceC.mono sub).intervalIntegrable_of_Icc u.property.2)
  have horizonFlux:Z.flux 1=0:=by simp [flux,aweight]
  rw [horizonFlux,zero_sub] at eq;rw [eq,neg_neg]

end RegularEF
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN

noncomputable section
open Set Complex Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.RegularEF
open AdS4CFT3.Planar SeedMoment
variable {q:Param} (Z:RegularEF q)

def forcingProfile:X:=actual.drive (cover q) q.1*(1-primitive Z.normalizedSlope)+
  (2*q.2) • Z.normalizedSlope

lemma forcing_identification {u:ℝ} (h:u∈Icc (0:ℝ) 1):
    Z.forcing u=(1-(u:ℂ))*DC.lift (φ*Z.forcingProfile) u:=by
  rw [liftEq _ h];unfold forcingProfile
  change _=(1-(u:ℂ))*((seed u:ℂ)*(((5/12*(cover q).1)*1+2*q.2*(ratio u:ℂ)-q.1*(u:ℂ))*
    (1-primitive Z.normalizedSlope (Hrange u h))+(2*q.2)*Z.derivativeWave u))
  rw [←Z.recover_field];unfold forcing deltaV relativeWave derivativeWave
  field_simp [seed_nz] <;> ring

lemma flux_identification (u:Dom):Z.flux u=
    (((1-(u:ℝ))^2*g u*seed u:ℝ):ℂ)*Z.normalizedSlope u:=by
  unfold flux;change _=_*Z.derivativeWave u
  unfold derivativeWave aweight;push_cast;field_simp [seed_nz] <;> ring

theorem kernel_solution:actual.regularSolution q Z.normalizedSlope:=by
  change Z.normalizedSlope= -(inverseFlux D φ Z.forcingProfile)
  let F:=inverseFlux D φ Z.forcingProfile
  have interior:EqOn (DC.lift Z.normalizedSlope) (fun u=> -(DC.lift F u)) (Ico (0:ℝ) 1):=by
    intro u hu
    have h:u∈Icc (0:ℝ) 1:=⟨hu.1,hu.2.le⟩
    let v:=Hrange u h
    have I:(∫x in (u:ℝ)..1,Z.forcing x)=∫x in u..1,
      (1-(x:ℂ))*DC.lift (φ*Z.forcingProfile) x:=by
      apply intervalIntegral.integral_congr;intro x hx
      rw [uIcc_of_le hu.2.le] at hx;exact Z.forcing_identification ⟨hu.1.trans hx.1,hx.2⟩
    have eq:=Z.recover_flux v
    change Z.flux u= -(∫x in (u:ℝ)..1,Z.forcing x) at eq
    rw [I] at eq
    have ident:=Z.flux_identification v
    have H:=flux_substitution D φ Z.forcingProfile v
    change (1-(u:ℂ))^2*F v=(((g u*seed u)⁻¹:ℝ):ℂ)*_ at H
    have gn:(g u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (positive h).1.ne'
    have ud:(1-(u:ℂ))≠0:=sub_ne_zero.mpr (by exact_mod_cast hu.2.ne')
    rw [liftEq _ h,liftEq _ h]
    rw [←eq,ident] at H
    push_cast at H;field_simp [gn,seed_nz,ud] at H
    apply (mul_left_cancel₀ (pow_ne_zero 2 ud))
    linear_combination (norm:=ring) -H
  have closed:=interior.closure (DC.liftC _) (DC.liftC _).neg
  rw [closure_Ico zero_ne_one] at closed
  ext u
  have H:=closed u.property
  rw [liftEq _ u.property,liftEq _ u.property] at H;exact H

/-- The competitor need not be analytic in frequency, and no outgoing
choice can be added to the horizon-regular solution. Both UV data are
identical, including on the unsplit sheet. -/
theorem all_solutions_equal:∀ᶠq in 𝓝 (0:Param),∀Z:RegularEF q,∀u:Dom,
    Z.Y u=field (cover q) q.1 u ∧ Z.W u=momentum (cover q) q.1 u:=by
  filter_upwards [actual.single_unique] with q unique
  intro Z u
  have equal:Z.normalizedSlope=speed (cover q) q.1:=(unique _).mp Z.kernel_solution
  have div:=Z.recover_field u;unfold relativeWave at div;rw [equal] at div
  change Z.Y u/(seed u:ℂ)=relative (cover q) q.1 u at div
  have val:Z.Y u=field (cover q) q.1 u:=by
    change Z.Y u=(seed u:ℂ)*relative (cover q) q.1 u
    rw [mul_comm];exact (div_eq_iff (seed_nz u)).mp div
  refine ⟨val,?_⟩
  have m:=congrArg (fun P:X=>P u) equal
  change (Z.W u-(ratio u:ℂ)*Z.Y u)/(seed u:ℂ)=speed (cover q) q.1 u at m
  have mom:=(div_eq_iff (seed_nz u)).mp m
  rw [val] at mom
  change Z.W u=(ratio u:ℂ)*field (cover q) q.1 u+(seed u:ℂ)*speed (cover q) q.1 u
  linear_combination (norm:=ring) mom

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.RegularEF
