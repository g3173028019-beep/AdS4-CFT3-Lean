import AdS4CFT3.ScalarAlternateAction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Sharp finite-energy Dirichlet principle for the true AdS scalar mode.
No boundedness, prescribed asymptotics or cutoff boundary condition is
assumed at the interior end of the competitor. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def radialEnergy (s w:ℝ)(u:ℝ→ℝ):=∫z in Ioi (0:ℝ),weightedDirichletDensity s w u z
def radialEnergyFinite (s w:ℝ)(u:ℝ→ℝ):=IntegrableOn (weightedDirichletDensity s w u) (Ioi (0:ℝ))

def radialEnergyPair (s w:ℝ)(u:ℝ→ℝ)(z:ℝ):=
  z^(1-2*s)*(deriv (altProfile s w) z*deriv u z+4*w*altProfile s w z*u z)
def radialFluxPair (s w:ℝ)(u:ℝ→ℝ)(z:ℝ):=
  -dtnWeight s w*altProfile (1-s) w z*u z

theorem radialFluxPair_derivative {s w z:ℝ}{u:ℝ→ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(hz:0<z)(hu:DifferentiableAt ℝ u z):
    HasDerivAt (radialFluxPair s w u) (radialEnergyPair s w u z) z := by
  have H:=(altProfile_weighted_EL hs ht hw hz).mul hu.hasDerivAt
  have he:(radialFluxPair s w u)=ᶠ[𝓝 z] (fun t:ℝ=>t^(1-2*s)*deriv (altProfile s w) t*u t) := by
    filter_upwards [lt_mem_nhds hz] with t ht'
    unfold radialFluxPair;linear_combination (u t)*altProfile_flux hs ht hw ht'
  apply (H.congr_of_eventuallyEq he).congr_deriv
  unfold radialEnergyPair;ring

theorem radialEnergyDensity_nonneg {s w z:ℝ}(hw:0≤w)(hz:0<z)(u:ℝ→ℝ):0≤weightedDirichletDensity s w u z := by
  unfold weightedDirichletDensity;positivity
theorem radialEnergyPair_bound {s w z:ℝ}(hw:0≤w)(hz:0<z)(u:ℝ→ℝ):
    |radialEnergyPair s w u z| ≤ weightedDirichletDensity s w (altProfile s w) z+weightedDirichletDensity s w u z := by
  let U:=altProfile s w;let a:=z^(1-2*s);have ha:0≤a:=rpow_nonneg hz.le _
  have hwa:0≤4*w*a:=by positivity
  change |a*(deriv U z*deriv u z+4*w*U z*u z)|≤a*((deriv U z)^2+4*w*(U z)^2)/2+a*((deriv u z)^2+4*w*(u z)^2)/2
  rw [abs_le];constructor
  · nlinarith only [mul_nonneg ha (sq_nonneg (deriv U z+deriv u z)),mul_nonneg hwa (sq_nonneg (U z+u z))]
  · nlinarith only [mul_nonneg ha (sq_nonneg (deriv U z-deriv u z)),mul_nonneg hwa (sq_nonneg (U z-u z))]

theorem altProfile_at_zero {s:ℝ}(hs:0<s)(w:ℝ):altProfile s w 0=1 := by simp[altProfile,modeProfile_at_zero hs]
theorem altProfile_rightContinuous {s w:ℝ}(hs:0<s)(hw:0<w):ContinuousWithinAt (altProfile s w) (Ici 0) 0 := by
  apply continuousWithinAt_Ioi_iff_Ici.mp
  change Tendsto (altProfile s w) (𝓝[>]0) (𝓝 (altProfile s w 0));rw[altProfile_at_zero hs];exact altProfile_UV hs hw

private theorem regularPrimitive {s w z:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(hz:0<z):
    HasDerivAt (fun t:ℝ=>radialFluxPair s w (altProfile s w) t/2)
      (weightedDirichletDensity s w (altProfile s w) z) z := by
  apply ((radialFluxPair_derivative hs ht hw hz (altProfile_derivative hs ht hw hz).differentiableAt).div_const 2).congr_deriv
  unfold radialEnergyPair weightedDirichletDensity;ring

/-- On the entire half-line the regular mode has genuinely finite energy,
and the Lebesgue integral, not a formal cutoff finite part, equals λ/2. -/
theorem regular_radial_energy {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w):
    radialEnergyFinite s w (altProfile s w) ∧ radialEnergy s w (altProfile s w)=dtnWeight s w/2 := by
  let U:=altProfile s w;let F:=fun z:ℝ=>radialFluxPair s w U z/2
  have hp:0<1-s:=by linarith
  have hc:ContinuousWithinAt F (Ici 0) 0:=((continuousWithinAt_const.mul (altProfile_rightContinuous hp hw)).mul (altProfile_rightContinuous hs hw)).div_const 2
  have hI:Tendsto F atTop (𝓝 0) := by
    have H:=(((altProfile_IR hp hw).const_mul (-dtnWeight s w)).mul (altProfile_IR hs hw)).div_const 2
    simpa only[F,radialFluxPair,U,mul_zero,zero_div] using H
  have hn(z:ℝ)(hz:z∈Ioi (0:ℝ)):0≤weightedDirichletDensity s w U z:=radialEnergyDensity_nonneg hw.le hz U
  have hd(z:ℝ)(hz:z∈Ioi (0:ℝ)):=regularPrimitive hs ht hw hz
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hn hI,?_⟩
  unfold radialEnergy;rw[integral_Ioi_of_hasDerivAt_of_nonneg hc hd hn hI];dsimp[F,radialFluxPair,U];rw[altProfile_at_zero hp,altProfile_at_zero hs];ring

/-- Finite action itself forces a subsequence of interior cutoffs with
bounded data. No IR regularity assumption on the competitor is needed. -/
theorem finiteEnergy_bounded_cutoffs {s w:ℝ}(ht:s<1)(hw:0<w){u:ℝ→ℝ}(hE:radialEnergyFinite s w u):
    ∃R:ℕ→ℝ,(∀n,0<R n) ∧ Tendsto R atTop atTop ∧ ∀n,|u (R n)|≤1 := by
  have he(b:ℝ)(hb:0<b):∃z:ℝ,b≤z ∧ |u z|≤1 := by
    by_contra! H
    apply not_integrableOn_Ioi_rpow_of_neg_one_le (a:=b) (s:=1-2*s) (by linarith)
    have hlocal:=hE.mono_set (Ioi_subset_Ioi hb.le)
    apply (hlocal.div_const (2*w)).mono' (show Measurable (fun z:ℝ=>z^(1-2*s)) by fun_prop).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=b))] with z hz
    have hp:0<z:=hb.trans hz;have hbz:=H z (le_of_lt hz)
    have hu2:1≤(u z)^2:= by rw[←sq_abs];nlinarith
    have ha:0≤z^(1-2*s):=rpow_nonneg hp.le _
    rw[Real.norm_of_nonneg ha];apply (le_div_iff₀ (show 0<2*w by positivity)).2
    unfold weightedDirichletDensity
    nlinarith only [mul_nonneg (mul_nonneg ha hw.le) (sub_nonneg.mpr hu2),mul_nonneg ha (sq_nonneg (deriv u z))]
  choose R hR hb using fun n:ℕ=>he ((n:ℝ)+1) (by positivity)
  refine ⟨R,fun n=>lt_of_lt_of_le (by positivity) (hR n),?_,hb⟩
  exact tendsto_atTop_mono (fun n=>le_trans (by linarith:(n:ℝ)≤n+1) (hR n)) tendsto_natCast_atTop_atTop

theorem radialEnergyPair_integrable {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w){u:ℝ→ℝ}
    (hU:ContinuousOn u (Ioi (0:ℝ)))(hi:radialEnergyFinite s w u): IntegrableOn (radialEnergyPair s w u) (Ioi (0:ℝ)) := by
  have hV:ContinuousOn (altProfile s w) (Ioi (0:ℝ)):=fun z hz=>(altProfile_derivative hs ht hw hz).continuousAt.continuousWithinAt
  have hm:AEStronglyMeasurable (radialEnergyPair s w u) (volume.restrict (Ioi (0:ℝ))) := by
    apply (show AEMeasurable (radialEnergyPair s w u) _ from ?_).aestronglyMeasurable
    have hpow:Measurable (fun z:ℝ=>z^(1-2*s)):=by fun_prop
    exact hpow.aemeasurable.mul (((measurable_deriv _).aemeasurable.mul (measurable_deriv _).aemeasurable).add
      ((aemeasurable_const.mul (hV.aemeasurable measurableSet_Ioi)).mul (hU.aemeasurable measurableSet_Ioi)))
  apply ((regular_radial_energy hs ht hw).1.add hi).mono' hm
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz using radialEnergyPair_bound hw.le hz u

private theorem cross_integral {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w){u:ℝ→ℝ}
    (hu:∀z,0<z→DifferentiableAt ℝ u z)(h0:ContinuousWithinAt u (Ici 0) 0)(hi:radialEnergyFinite s w u):
    ∫z in Ioi (0:ℝ),radialEnergyPair s w u z=dtnWeight s w*u 0 := by
  obtain ⟨R,hpos,hR,hb⟩:=finiteEnergy_bounded_cutoffs ht hw hi
  have hp:0<1-s:=by linarith
  have hFi:=radialEnergyPair_integrable hs ht hw (fun z hz=>(hu z hz).continuousAt.continuousWithinAt) hi
  have hFc:ContinuousOn (radialFluxPair s w u) (Ici 0) := by
    intro z hz;rcases (show 0≤z from hz).eq_or_lt with rfl | hz
    · exact (continuousWithinAt_const.mul (altProfile_rightContinuous hp hw)).mul h0
    · exact (radialFluxPair_derivative hs ht hw hz (hu z hz)).continuousAt.continuousWithinAt
  have hEnd:Tendsto (fun n:ℕ=>radialFluxPair s w u (R n)) atTop (𝓝 0) := by
    have H:=(altProfile_IR hp hw).comp hR
    have hb' : IsBoundedUnder (·≤·) atTop ((fun x:ℝ=>‖x‖) ∘ (fun n:ℕ=>u (R n))) :=
      isBoundedUnder_of ⟨1,fun n:ℕ=>hb n⟩
    have hh:=((H.zero_mul_isBoundedUnder_le hb').const_mul (-dtnWeight s w))
    simpa only[radialFluxPair,Function.comp_apply,mul_zero,←mul_assoc] using hh
  have hE(n:ℕ):(∫z in (0:ℝ)..R n,radialEnergyPair s w u z)=radialFluxPair s w u (R n)-radialFluxPair s w u 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hpos n).le (hFc.mono Icc_subset_Ici_self)
      (fun z hz=>radialFluxPair_derivative hs ht hw hz.1 (hu z hz.1)) ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hpos n).le).mpr (hFi.mono_set Ioc_subset_Ioi_self))
  have H:=tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hFi hR)
    ((hEnd.sub_const (radialFluxPair s w u 0)).congr (fun n=>(hE n).symm))
  rw[H];unfold radialFluxPair;rw[altProfile_at_zero hp];ring

def radialRemainder (s w J:ℝ)(u:ℝ→ℝ)(z:ℝ):=u z-J*altProfile s w z

theorem radialRemainder_density {s w z:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(hz:0<z)(J:ℝ){u:ℝ→ℝ}(hu:DifferentiableAt ℝ u z):
    weightedDirichletDensity s w (radialRemainder s w J u) z=
    weightedDirichletDensity s w u z-J*radialEnergyPair s w u z+J^2*weightedDirichletDensity s w (altProfile s w) z := by
  have hd:HasDerivAt (radialRemainder s w J u) (deriv u z-J*deriv (altProfile s w) z) z :=
    hu.hasDerivAt.sub (((altProfile_derivative hs ht hw hz).differentiableAt.hasDerivAt).const_mul J)
  unfold weightedDirichletDensity radialEnergyPair;rw[hd.deriv];unfold radialRemainder;ring

/-- Abstract energy polarization; the strong and weak boundary-value
principles share this argument, after deriving their own Green identity. -/
theorem radial_gap_of_Green {s w J:ℝ}(hs:0<s)(ht:s<1)(hw:0<w){u:ℝ→ℝ}
    (hU:ContinuousOn u (Ioi (0:ℝ)))(hd:∀ᵐ z∂volume.restrict (Ioi (0:ℝ)),DifferentiableAt ℝ u z)
    (hi:radialEnergyFinite s w u)(hGreen:(∫z in Ioi (0:ℝ),radialEnergyPair s w u z)=dtnWeight s w*J):
    radialEnergyFinite s w (radialRemainder s w J u) ∧
    radialEnergy s w u=J^2*dtnWeight s w/2+radialEnergy s w (radialRemainder s w J u) := by
  let A:=weightedDirichletDensity s w u;let B:=radialEnergyPair s w u
  let C:=weightedDirichletDensity s w (altProfile s w)
  let v:=radialRemainder s w J u
  have he:weightedDirichletDensity s w v=ᵐ[volume.restrict (Ioi (0:ℝ))] fun z=>A z-J*B z+J^2*C z := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ))),hd] with z hz hdz using radialRemainder_density hs ht hw hz J hdz
  have hBi:IntegrableOn (fun z=>J*B z) (Ioi (0:ℝ)) :=(radialEnergyPair_integrable hs ht hw hU hi).const_mul J
  have hCi:IntegrableOn (fun z=>J^2*C z) (Ioi (0:ℝ)) :=(regular_radial_energy hs ht hw).1.const_mul (J^2)
  have hAB:IntegrableOn (fun z=>A z-J*B z) (Ioi (0:ℝ)):=hi.sub hBi
  refine ⟨(hAB.add hCi).congr he.symm,?_⟩
  have hv:radialEnergy s w v=radialEnergy s w u-J*(dtnWeight s w*J)+J^2*(dtnWeight s w/2) := by
    unfold radialEnergy;rw[integral_congr_ae he,integral_add (f:=fun z=>A z-J*B z) (g:=fun z=>J^2*C z) hAB hCi,
      integral_sub (f:=A) (g:=fun z=>J*B z) hi hBi,integral_const_mul,integral_const_mul]
    change _-J*(∫z in Ioi (0:ℝ),radialEnergyPair s w u z)+J^2*radialEnergy s w (altProfile s w)=_
    rw[hGreen,(regular_radial_energy hs ht hw).2]
  change radialEnergy s w u=J^2*dtnWeight s w/2+radialEnergy s w v
  rw[hv];ring

/-- Exact squared-energy gap on the complete half-line. A competitor need
only be differentiable on (0,∞), have finite energy and possess the stated
UV trace. Neither its derivative nor its interior values must be bounded. -/
theorem radial_Dirichlet_gap {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w){u:ℝ→ℝ}
    (hu:∀z,0<z→DifferentiableAt ℝ u z)(h0:ContinuousWithinAt u (Ici 0) 0)(hi:radialEnergyFinite s w u):
    radialEnergyFinite s w (radialRemainder s w (u 0) u) ∧
    radialEnergy s w u=(u 0)^2*dtnWeight s w/2+radialEnergy s w (radialRemainder s w (u 0) u) := by
  apply radial_gap_of_Green hs ht hw (fun z hz=>(hu z hz).continuousAt.continuousWithinAt) _ hi (cross_integral hs ht hw hu h0 hi)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz using hu z hz

/-- Positivity and equality rigidity are independent of how Green’s
identity was obtained; continuous representatives agree everywhere. -/
theorem radial_minimum_of_gap {s w J:ℝ}(hs:0<s)(ht:s<1)(hw:0<w){u:ℝ→ℝ}
    (hU:ContinuousOn u (Ioi (0:ℝ)))(hvi:radialEnergyFinite s w (radialRemainder s w J u))
    (hv:radialEnergy s w u=J^2*dtnWeight s w/2+radialEnergy s w (radialRemainder s w J u)):
    J^2*dtnWeight s w/2≤radialEnergy s w u ∧
    (radialEnergy s w u=J^2*dtnWeight s w/2 ↔ ∀z,0<z→u z=J*altProfile s w z) := by
  let U:=altProfile s w;let v:=radialRemainder s w J u
  have hn:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] weightedDirichletDensity s w v := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht' using radialEnergyDensity_nonneg hw.le ht' v
  have hpos:0≤radialEnergy s w v:=integral_nonneg_of_ae hn
  change radialEnergy s w u=J^2*dtnWeight s w/2+radialEnergy s w v at hv
  change J^2*dtnWeight s w/2≤radialEnergy s w u ∧ (radialEnergy s w u=J^2*dtnWeight s w/2 ↔ ∀z,0<z→u z=J*U z)
  refine ⟨by linarith,?_⟩
  constructor
  · intro he
    have hzero:radialEnergy s w v=0:=by linarith
    have hae:weightedDirichletDensity s w v=ᵐ[volume.restrict (Ioi (0:ℝ))] 0:=(integral_eq_zero_iff_of_nonneg_ae hn hvi).mp hzero
    have heq:u=ᵐ[volume.restrict (Ioi (0:ℝ))] fun z=>J*U z := by
      filter_upwards [hae,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz hp
      change z^(1-2*s)*((deriv v z)^2+4*w*(v z)^2)/2=0 at hz
      have hzz : (deriv v z)^2+4*w*(v z)^2=0:=(mul_eq_zero.mp (show z^(1-2*s)*((deriv v z)^2+4*w*(v z)^2)=0 by linarith)).resolve_left (rpow_pos_of_pos hp _).ne'
      have hval:v z=0:=by by_contra hv';have H:=mul_pos (show 0<4*w by positivity) (sq_pos_of_ne_zero hv');linarith[sq_nonneg (deriv v z)]
      exact sub_eq_zero.mp hval
    exact fun z hz=>Measure.eqOn_open_of_ae_eq heq isOpen_Ioi hU
      (continuousOn_const.mul (fun t ht'=>(altProfile_derivative hs ht hw ht').continuousAt.continuousWithinAt)) hz
  · intro he
    have hzero:weightedDirichletDensity s w v=ᵐ[volume.restrict (Ioi (0:ℝ))] 0 := by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
      change 0<z at hz
      have hloc:v=ᶠ[𝓝 z] fun _=>0 := by filter_upwards [lt_mem_nhds hz] with t ht';exact sub_eq_zero.mpr (he t ht')
      have hD:deriv v z=0:=( (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq hloc).deriv
      have hZ:v z=0:=sub_eq_zero.mpr (he z hz)
      change weightedDirichletDensity s w v z=0;simp[weightedDirichletDensity,hD,hZ]
    have hv0:radialEnergy s w v=0:=(integral_eq_zero_iff_of_nonneg_ae hn hvi).mpr hzero
    linarith

/-- Sharp bound and equality characterization at every positive depth, not
merely a.e.: a finite-energy field with prescribed trace uniquely minimizes
the positive renormalized bulk functional iff it is the regular KG mode. -/
theorem radial_Dirichlet_principle {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w){u:ℝ→ℝ}
    (hu:∀z,0<z→DifferentiableAt ℝ u z)(h0:ContinuousWithinAt u (Ici 0) 0)(hi:radialEnergyFinite s w u):
    (u 0)^2*dtnWeight s w/2≤radialEnergy s w u ∧
    (radialEnergy s w u=(u 0)^2*dtnWeight s w/2 ↔
      ∀z,0<z→u z=u 0*altProfile s w z) := by
  obtain ⟨hr,hg⟩:=radial_Dirichlet_gap hs ht hw hu h0 hi
  exact radial_minimum_of_gap hs ht hw (fun z hz=>(hu z hz).continuousAt.continuousWithinAt) hr hg

/-- The bound is attained at every real source amplitude, not just unit
normalization, with the correct trace and actual interior decay. -/
theorem radial_minimizer_exists {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(J:ℝ):
    ∃u:ℝ→ℝ, u 0=J ∧ ContinuousWithinAt u (Ici 0) 0 ∧
      (∀z,0<z→DifferentiableAt ℝ u z) ∧ radialEnergyFinite s w u ∧
      radialEnergy s w u=J^2*dtnWeight s w/2 ∧ Tendsto u atTop (𝓝 0) := by
  let u:=fun z:ℝ=>J*altProfile s w z
  have he:weightedDirichletDensity s w u=ᵐ[volume.restrict (Ioi (0:ℝ))] fun z=>J^2*weightedDirichletDensity s w (altProfile s w) z := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    have H:=((altProfile_derivative hs ht hw hz).differentiableAt.hasDerivAt).const_mul J
    change HasDerivAt u (J*deriv (altProfile s w) z) z at H;unfold weightedDirichletDensity;rw[H.deriv];dsimp[u];ring
  refine ⟨u,by simp[u,altProfile_at_zero hs],continuousWithinAt_const.mul (altProfile_rightContinuous hs hw),
    (fun z hz=>((altProfile_derivative hs ht hw hz).const_mul J).differentiableAt),((regular_radial_energy hs ht hw).1.const_mul (J^2)).congr he.symm,?_,?_⟩
  · unfold radialEnergy;rw[integral_congr_ae he,integral_const_mul];change J^2*radialEnergy s w (altProfile s w)=_;rw[(regular_radial_energy hs ht hw).2];ring
  · simpa only[mul_zero] using (altProfile_IR hs hw).const_mul J

#print axioms radial_Dirichlet_principle
#print axioms radial_minimizer_exists
end
end AdS4CFT3.Scalar
