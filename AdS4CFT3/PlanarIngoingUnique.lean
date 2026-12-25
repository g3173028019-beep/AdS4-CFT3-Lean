import AdS4CFT3.PlanarVolterraEquation
import AdS4CFT3.PlanarOptical
/-! # The integral equation selects precisely the retarded zero-mode-normalized bulk solution
The upper endpoint condition is imposed on the actual canonical Maxwell momentum,
not on a presumed Frobenius series. An arbitrary continuous photon profile
is representable because Z>0 throughout the compact exterior interval. -/
noncomputable section
namespace AdS4CFT3.Planar.DC
open Complex Real Filter Set
open scoped Topology
def photon(a:ℝ)(Y:Space)(u:ℝ):=(zeroMode a u:ℂ)*lift Y u
def electricFlux(a:ℝ)(Y:Space)(u:ℝ):=(f a u:ℂ)*deriv (photon a Y) u
structure Regular(a ω:ℝ)(Y:Space):Prop where
  diff:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (lift Y) u
  eq:∀u∈Ioo (0:ℝ) 1,HasDerivAt (electricFlux a Y) (((4*a*u^2:ℝ):ℂ)*photon a Y u-2*I*ω*deriv (photon a Y) u) u
  amplitude:lift Y 1=1
  horizon:Tendsto (electricFlux a Y) (𝓝[<] 1) (𝓝 0)
lemma end_value{G:ℝ→ℂ}{c:ℂ}(hd:∀u∈Ioo (0:ℝ) 1,HasDerivAt G 0 u)(hc:Tendsto G (𝓝[<] 1) (𝓝 c)):
    ∀u∈Ioo (0:ℝ) 1,G u=c:=by
  obtain ⟨d,h⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu=>(hd u hu).differentiableAt.differentiableWithinAt) (fun u hu=>(hd u hu).deriv)
  have id:d=c:=tendsto_nhds_unique (f:=G) (tendsto_const_nhds.congr' (right_end.mono (fun u hu=>(h u hu).symm))) hc
  intro u hu;exact (h u hu).trans id
lemma photonD{a u:ℝ}{Y:Space}(d:DifferentiableAt ℝ (lift Y) u):
    HasDerivAt (photon a Y) (-(b a:ℂ)*lift Y u+(zeroMode a u:ℂ)*deriv (lift Y) u) u:=by
  unfold photon;simpa only [Complex.ofReal_neg,Function.comp_def] using (zD a u).ofReal_comp.fun_mul d.hasDerivAt
lemma rewritten{a u:ℝ}{Y:Space}(d:DifferentiableAt ℝ (lift Y) u):
    Yflux a (lift Y) u=(zeroMode a u:ℂ)*electricFlux a Y u-(f a u:ℂ)*(-(b a:ℂ))*photon a Y u:=by
  unfold electricFlux;rw [(photonD d).deriv];unfold Yflux photon;push_cast;ring
lemma photonC(a:ℝ)(Y:Space):Continuous (photon a Y):=(show Continuous (zeroMode a) by unfold zeroMode;fun_prop).ofReal.mul (liftC Y)
lemma transformed{a ω u:ℝ}{Y:Space}(ha:0≤a)(p:Regular a ω Y)(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (Yflux a (lift Y))
      (-2*I*ω*((zeroMode a u:ℂ)^2*deriv (lift Y) u+(zeroMode a u:ℂ)*(-(b a:ℂ))*lift Y u)) u:=by
  have pd:=photonD (a:=a) (p.diff u hu)
  have d:=((zD a u).ofReal_comp.fun_mul (p.eq u hu)).fun_sub (((fD a u).ofReal_comp.mul_const (-(b a:ℂ))).fun_mul pd)
  apply (d.congr_of_eventuallyEq ?_).congr_deriv
  · unfold electricFlux;rw [pd.deriv];unfold photon
    have su:fp a u*(-b a)=4*a*u^2*zeroMode a u:=by
      have h:=((fD a u).mul_const (-b a)).unique (show HasDerivAt (fun t=>f a t*(-b a)) _ u by simpa only [(zD a _).deriv] using static ha u);exact h
    have q:(fp a u:ℂ)*(-(b a:ℂ))=((4*a*u^2:ℝ):ℂ)*(zeroMode a u:ℂ):=by exact_mod_cast su
    push_cast at q ⊢;linear_combination (norm:=ring) (-(zeroMode a u:ℂ)*lift Y u)*q
  · filter_upwards [isOpen_Ioo.mem_nhds hu] with t h using rewritten (p.diff t h)
lemma irflux{a ω:ℝ}{Y:Space}(p:Regular a ω Y):Tendsto (Yflux a (lift Y)) (𝓝[<] 1) (𝓝 0):=by
  have A:Tendsto (fun r:ℝ=>(zeroMode a r:ℂ)) (𝓝[<] 1) (𝓝 (zeroMode a 1:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.comp ((zD a 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have F:Tendsto (fun r:ℝ=>(f a r:ℂ)) (𝓝[<] 1) (𝓝 (f a 1:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.comp ((fD a 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have Q:=(photonC a Y).continuousAt (x:=1) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  have l:=(A.mul p.horizon).sub ((F.mul_const (-(b a:ℂ))).mul Q)
  simp only [f1,Complex.ofReal_zero,mul_zero,zero_mul,sub_zero] at l
  apply l.congr';filter_upwards [right_end] with u hu using (rewritten (p.diff u hu)).symm
lemma recovered_flux{a ω:ℝ}{Y:Space}(ha:0≤a)(ht:a<3)(p:Regular a ω Y){u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    phase a ω u*Yflux a (lift Y) u=2*I*ω*tail a ω Y u:=by
  let K:=fun t:ℝ=>phase a ω t*Yflux a (lift Y) t-2*I*ω*tail a ω Y t
  have d:∀v∈Ioo (0:ℝ) 1,HasDerivAt K 0 v:=by
    intro v hv
    apply (((phaseD ht hv ω).fun_mul (transformed ha p hv)).fun_sub ((tailD ha ht ω Y hv).const_mul (2*I*ω))).congr_deriv
    unfold Yflux;push_cast;have f0:(f a v:ℂ)≠0:=by exact_mod_cast (positive ht hv.1.le hv.2).ne'
    field_simp [f0] <;> ring
  have t0:Tendsto (tail a ω Y) (𝓝[<] 1) (𝓝 0):=by simpa only [tail,intervalIntegral.integral_same] using (tail_cont ha ht ω Y).continuousAt (x:=1) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  have l:Tendsto (fun v=>phase a ω v*Yflux a (lift Y) v) (𝓝[<] 1) (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr;simpa only [norm_mul,phase_norm,one_mul] using (tendsto_zero_iff_norm_tendsto_zero.mp (irflux p))
  have k:Tendsto K (𝓝[<] 1) (𝓝 0):=by simpa only [mul_zero,sub_zero] using l.sub (t0.const_mul (2*I*ω))
  exact sub_eq_zero.mp (end_value d k u hu)
theorem uniqueness{a ω:ℝ}{Y:Space}(ha:0≤a)(ht:a<3)(hw:abs ω<radius a)(p:Regular a ω Y):Y=mode ha ht ω:=by
  apply fixed_unique ha ht hw
  have d:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun v=>lift Y v+2*I*ω*V a ω Y v) 0 u:=by
    intro u hu;apply ((p.diff u hu).hasDerivAt.fun_add ((VD ha ht ω Y hu).const_mul (2*I*ω))).congr_deriv
    have eq:=recovered_flux ha ht p hu;unfold Yflux at eq;rw [source_formula Y ⟨hu.1.le,hu.2⟩]
    have f0:(f a u:ℂ)≠0:=by exact_mod_cast (positive ht hu.1.le hu.2).ne'
    have z:(zeroMode a u:ℂ)≠0:=by exact_mod_cast ((hp ha ht).trans_le (bound ha hu.2.le)).ne'
    push_cast at eq ⊢;field_simp [f0,z,phase_ne a ω u];linear_combination (norm:=ring) eq
  have k:Tendsto (fun v=>lift Y v+2*I*ω*V a ω Y v) (𝓝[<] 1) (𝓝 1):=by
    have c:Continuous (fun v=>lift Y v+2*I*ω*V a ω Y v):=(liftC _).add (continuous_const.mul (VC ha ht ω _))
    simpa only [p.amplitude,V,intervalIntegral.integral_same,mul_zero,add_zero] using c.continuousAt (x:=1) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  have q:EqOn (fun v=>1-2*I*ω*V a ω Y v) (lift Y) (Ioo 0 1):=by intro u hu;linear_combination (norm:=ring) -(end_value d k u hu)
  have bound:=q.closure (continuous_const.sub (continuous_const.mul (VC ha ht ω _))) (liftC _)
  rw [closure_Ioo (zero_ne_one: (0:ℝ)≠1)] at bound
  ext x;have z:=bound x.property;simpa [phi,lift,clip,projIcc_of_mem zero_le_one x.property] using z
end AdS4CFT3.Planar.DC
