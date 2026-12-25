import AdS4CFT3.HydroElectricRNDyonicCompactInfall
import AdS4CFT3.HydroElectricRNDyonicChargeNeighborhood
/-!
# Analytic control of the varying RN lapse on the *whole* exterior

Although f₀/fₐ is naively 0/0 at u=1, the ratio g₀/gₐ is a
well-defined bounded continuous profile at the horizon. We construct its
holomorphic inverse in the actual complex algebra C([0,1]), so the
neighborhood in (a,k²,ω) is common to all exterior radii.
-/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
open ChargeVariation
namespace ChargeBulk

def scalar:ℂ→L[ℂ]X:=ContinuousLinearMap.toSpanSingleton ℂ 1
lemma scalar_eval (v:ℂ) (u:Dom):scalar v u=v:=by change v*1=v;ring

def dividing:X:=⟨fun u=>(u:ℂ)^3/(SeedMoment.g u:ℂ),by
  apply continuous_iff_continuousAt.mpr;intro u
  have a:=Complex.continuous_ofReal.continuousAt.comp continuous_subtypeVal.continuousAt (x:=u)
  have b:ContinuousAt (fun v:Dom=>(SeedMoment.g v:ℂ)) u:=
    Complex.continuous_ofReal.continuousAt.comp ((SeedMoment.gD u).continuousAt.comp continuous_subtypeVal.continuousAt)
  exact (a.pow 3).div b (Complex.ofReal_ne_zero.mpr (SeedMoment.positive u.property).1.ne')⟩

def denominator (p:Parameters):X:=1-p.1 • dividing
def mu (p:Parameters):X:=Ring.inverse (denominator p)

lemma old_g (u:Dom):g a0 (u:ℂ)=(SeedMoment.g u:ℂ):=by
  unfold g a0 SeedMoment.g;push_cast;ring

lemma denominator0:denominator 0=1:=by
  apply ContinuousMap.ext;intro u;change 1-(0:ℂ)*dividing u=1;ring
lemma mu0:mu 0=1:=by rw [mu,denominator0,Ring.inverse_one]

lemma den_hol:AnalyticAt ℂ denominator 0:=
  analyticAt_const.fun_sub (analyticAt_fst.fun_smul analyticAt_const)
lemma mu_hol:AnalyticAt ℂ mu 0:=by
  have u:IsUnit (denominator 0):=denominator0 ▸ isUnit_one
  have A:AnalyticAt ℂ Ring.inverse (denominator 0):=
    analyticAt_inverse (𝕜:=ℂ) (A:=X) u.unit
  exact A.comp den_hol

lemma den_units:∀ᶠp in 𝓝 (0:Parameters),IsUnit (denominator p):=by
  have O:IsOpen {x:X|IsUnit x}:=Units.isOpen (R:=X)
  apply den_hol.continuousAt.tendsto.eventually (O.mem_nhds ?_);rw [denominator0];exact isUnit_one

theorem actual_ratio:∀ᶠp in 𝓝 (0:Parameters),∀u:Dom,
    g (charge p) (u:ℂ)≠0 ∧ mu p u=xratio p (u:ℂ):=by
  filter_upwards [den_units] with p und;intro u
  have G: g a0 (u:ℂ)≠0:=old_g u ▸ Complex.ofReal_ne_zero.mpr (SeedMoment.positive u.property).1.ne'
  have D:denominator p u=g (charge p) (u:ℂ)/g a0 (u:ℂ):=by
    change 1-p.1*((u:ℂ)^3/(SeedMoment.g u:ℂ))=_
    rw [←old_g];field_simp [G];unfold g charge;ring
  have H:=congrArg (fun F:X=>F u) (Ring.inverse_mul_cancel (denominator p) und)
  change mu p u*denominator p u=1 at H
  rw [D] at H
  have nz:g (charge p) (u:ℂ)≠0:=by intro z;rw [z,zero_div,mul_zero] at H;exact zero_ne_one H
  refine ⟨nz,?_⟩;unfold xratio;apply (eq_div_iff nz).mpr
  field_simp [G] at H;linear_combination (norm:=ring) H

lemma chargeA:AnalyticAt ℂ charge 0:=analyticAt_const.fun_add analyticAt_fst
lemma centerA:AnalyticAt ℂ (fun p=>center (charge p)) 0:=
  (analyticAt_const.fun_mul (analyticAt_const.fun_add chargeA)).fun_div analyticAt_const (by norm_num)
lemma chiA:AnalyticAt ℂ (fun p=>chi (charge p)) 0:=analyticAt_const.fun_sub chargeA
lemma momA:AnalyticAt ℂ mom 0:=by
  have e:AnalyticAt ℂ (fun p:Parameters=>p.2.1) 0:=analyticAt_fst.comp analyticAt_snd
  exact (e.fun_sub (centerA.pow 2)).fun_div (analyticAt_const.fun_mul chargeA)
    (by change 4*(a0+0)≠0;norm_num [a0])
lemma freqA:AnalyticAt ℂ freq 0:=
  (chiA.fun_div analyticAt_const (by norm_num)).fun_add (analyticAt_snd.comp analyticAt_snd)

end ChargeBulk
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
