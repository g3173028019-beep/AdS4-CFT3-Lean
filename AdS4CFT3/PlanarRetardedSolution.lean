import AdS4CFT3.PlanarKubo
import AdS4CFT3.PlanarIngoingUnique
/-! # One unique normalized infalling solution underlies both pieces of the Kubo answer
Normalization is on the horizon before division by the nonzero boundary source.
No restriction to a guessed shape of the EF field is made: positive static
factorization is bijective on the space of *all* continuous radial profiles. -/
noncomputable section
namespace AdS4CFT3.Planar.DC
open Real Complex Filter Set
open scoped Topology
def profileMap(a:ℝ)(Y:Space):Space where
  toFun u:=(zeroMode a u:ℂ)*Y u
  continuous_toFun:=((show Continuous (zeroMode a) by unfold zeroMode;fun_prop).ofReal.comp continuous_subtype_val).mul Y.continuous
theorem all_profiles{a:ℝ}(ha:0≤a)(ht:a<3):Function.Bijective (profileMap a):=by
  have n(u:Dom):(zeroMode a u:ℂ)≠0:=by exact_mod_cast ((hp ha ht).trans_le (bound ha u.property.2)).ne'
  refine ⟨?_,?_⟩
  · intro X Y e;ext t;exact mul_left_cancel₀ (n t) (congrArg (fun Z:Space=>Z t) e)
  · intro X
    let Y:Space:=⟨fun t=>X t/(zeroMode a t:ℂ),X.continuous.div ((show Continuous (zeroMode a) by unfold zeroMode;fun_prop).ofReal.comp continuous_subtype_val) n⟩
    exact ⟨Y,by ext t;change (zeroMode a t:ℂ)*(X t/(zeroMode a t:ℂ))=X t;field_simp [n t]⟩
lemma reduced_IR{a ω:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<radius a):
    Tendsto (Yflux a (reducedMode ha ht ω)) (𝓝[<] 1) (𝓝 0):=by
  let Y:=mode ha ht ω
  have ir:Tendsto (tail a ω Y) (𝓝[<] 1) (𝓝 0):=by simpa only [tail,intervalIntegral.integral_same] using (tail_cont ha ht ω Y).continuousAt (x:=1) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have l:=(tendsto_zero_iff_norm_tendsto_zero.mp ir).const_mul ‖2*I*(ω:ℂ)‖;rw [mul_zero] at l
  apply l.congr';filter_upwards [right_end] with u h;rw [flux_value ha ht hw h,norm_div,phase_norm,div_one];simp only [norm_mul,Y]
theorem regular{a ω:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<radius a):Regular a ω (mode ha ht ω):=by
  let Y:=mode ha ht ω
  refine ⟨fun u h=>(modeD ha ht hw h).differentiableAt,fun u h=>solves ha ht hw h,?_,?_⟩
  · simpa [V] using mode_formula ha ht hw (show (1:ℝ)∈Icc 0 1 by simp)
  · have z:Tendsto (fun u:ℝ=>(zeroMode a u:ℂ)) (𝓝[<] 1) (𝓝 (h a:ℂ)):=by
      rw [←tip ha];exact Complex.continuous_ofReal.continuousAt.tendsto.comp ((zD a 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have f0:Tendsto (fun u:ℝ=>(f a u:ℂ)) (𝓝[<] 1) (𝓝 0):=by
      have k:Tendsto (fun u:ℝ=>(f a u:ℂ)) (𝓝[<] 1) (𝓝 (f a 1:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.comp ((fD a 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      simpa only [f1,Complex.ofReal_zero] using k
    have yy:Tendsto (lift Y) (𝓝[<] 1) (𝓝 (lift Y 1)):=(liftC Y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have q:(h a:ℂ)≠0:=by exact_mod_cast (hp ha ht).ne'
    have l:=((f0.mul_const (-(b a:ℂ))).mul yy).add ((reduced_IR ha ht hw).div z q)
    simp only [zero_mul,zero_div,add_zero] at l
    apply l.congr';filter_upwards [right_end] with u h using (psi_flux ha ht hw h).symm
theorem unique_regular{a ω:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<radius a):∃!Y:Space,Regular a ω Y:=
  ⟨_,regular ha ht hw,fun _ h=>uniqueness ha ht hw h⟩
theorem holographic_transport{a μ g:ℝ}(ha:0≤a)(ht:a<3)(q:μ^2=4*a):
    (∀ω:ℝ,abs ω<radius a→ω≠0→(∃!Y:Space,Regular a ω Y) ∧
      Tendsto (fun u:ℝ=>((g:ℂ)^2)⁻¹*density ha ht μ ω u/(I*ω*source ha ht ω)) (𝓝[>] 0) (𝓝 (optical ha ht g ω))) ∧
    Tendsto (fun ω:ℝ=>optical ha ht g ω-I*((μ:ℂ)^2/((g:ℂ)^2*enthalpy a))/ω) (𝓝[≠] 0)
      (𝓝 ((((entropy*temp a/enthalpy a)^2/g^2:ℝ):ℂ))) :=
  ⟨fun _ h w=>⟨unique_regular ha ht h,Kubo_actual ha ht h w μ⟩,pole_subtracted ha ht q⟩
end AdS4CFT3.Planar.DC
