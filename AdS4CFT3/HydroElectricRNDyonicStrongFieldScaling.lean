import AdS4CFT3.HydroElectricRNDyonicMHDTransport
/-!
# The fixed-μ/T strong-field limit, rather than an arbitrary extremal limit

Set the horizon radius to one using planar scaling, t=T/h and μ/h=c t.
The chosen magnetic induction makes the state exactly a hot RN solution
with this temperature. Along it B/T² diverges, the mixed diffusion
coefficient approaches the calorimetric one, and both approach the
standard shock-wave scale. Keeping n and B fixed while sending T to
zero would be a different limit and is not asserted here.
-/
noncomputable section
set_option maxHeartbeats 330000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Magnetofluid
namespace Strong

def rad (c t:ℝ):ℝ:=12-16*Real.pi*t-(c*t)^2
def field (c t:ℝ):ℝ:=Real.sqrt (rad c t)
def sig (c t:ℝ):ℝ:=(4*Real.pi/(4*Real.pi+c^2*t))^2
def ratioFn (c t:ℝ):ℝ:=(12-16*Real.pi*t)/((c*t)^2+rad c t*(sig c t)^2)

theorem isHot (c:ℝ): ∀ᶠ t in 𝓝[>] (0:ℝ),
    0<t ∧ 0<field c t ∧ temperature 1 (c*t*1) (field c t)=t:=by
  have C:Continuous (rad c):=by unfold rad;fun_prop
  have R:∀ᶠ t in 𝓝 (0:ℝ),0<rad c t:=C.continuousAt.tendsto.eventually_const_lt (by norm_num [rad])
  filter_upwards [self_mem_nhdsWithin, R.filter_mono nhdsWithin_le_nhds] with t h r
  refine ⟨h,Real.sqrt_pos.mpr r,?_⟩
  unfold temperature field;rw [Real.sq_sqrt r.le];unfold rad;field_simp [Real.pi_ne_zero] <;>ring

theorem diverges (c:ℝ):Tendsto (fun t=>field c t/t^2) (𝓝[>] (0:ℝ)) atTop:=by
  have H:Continuous (field c):=by unfold field rad;fun_prop
  have P:Tendsto (fun t:ℝ=>(t⁻¹)^2) (𝓝[>] 0) atTop:=(tendsto_pow_atTop (by norm_num : (2:ℕ)≠0)).comp tendsto_inv_nhdsGT_zero
  have L:Tendsto (field c) (𝓝[>] 0) (𝓝 (field c 0)):=H.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have p:0<field c 0:=by norm_num [field,rad]
  exact (L.pos_mul_atTop p P).congr (fun t=>by simp [div_eq_mul_inv])

theorem supplied_sigma {t:ℝ} (tp:0<t) (c:ℝ) (T:temperature 1 (c*t*1) (field c t)=t):
    intrinsic 1 (c*t) (field c t)=sig c t:=by
  have den:0<4*Real.pi+c^2*t:=by positivity
  have den':0<4*Real.pi*t+(c*t)*(c*t):=by have:=sq_nonneg (c*t);nlinarith only [mul_pos (show 0<4*Real.pi by positivity) tp,this]
  unfold intrinsic enthalpy entropy sig;rw [T];simp only [one_pow,mul_one]
  congr 1;field_simp [tp.ne',den.ne',den'.ne'] <;>ring

theorem actual_ratio (c:ℝ):∀ᶠ t in 𝓝[>] (0:ℝ),
    (rn 1 (c*t) (field c t)).diffusion/Caloric.energyDiffusion 1 (c*t*1) (field c t)=ratioFn c t:=by
  filter_upwards [isHot c] with t H
  obtain ⟨tp,fp,T⟩:=H
  have R:0<rad c t:=Real.sqrt_pos.mp fp
  have hot:0<temperature 1 (c*t*1) (field c t):=by rwa [T]
  rw [ratio one_pos hot fp.ne',supplied_sigma tp c T]
  simp only [mul_one];unfold ratioFn field;rw [Real.sq_sqrt R.le];unfold rad;ring

theorem relative_limit (c:ℝ):
    Tendsto (fun t=>(rn 1 (c*t) (field c t)).diffusion/Caloric.energyDiffusion 1 (c*t*1) (field c t))
      (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have p:4*Real.pi≠0:=by positivity
  have C:ContinuousAt (ratioFn c) 0:=by
    unfold ratioFn rad sig;fun_prop (disch:=simp [p,Real.pi_ne_zero])
  have v:ratioFn c 0=1:=by norm_num [ratioFn,rad,sig,Real.pi_ne_zero]
  have L:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)));rw [v] at L
  exact L.congr' ((actual_ratio c).mono fun _ e=>e.symm)

theorem caloric_limit (c:ℝ):
    Tendsto (fun t=>Caloric.energyDiffusion 1 (c*t*1) (field c t)/Caloric.chaosTimeLength 1 t) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have C:ContinuousAt (fun t:ℝ=>1+(3-(3-4*Real.pi*t))/(4*(3-4*Real.pi*t))) 0:=by fun_prop (disch:=norm_num)
  have L:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  norm_num only [mul_zero,sub_zero,sub_self,zero_div,add_zero] at L
  apply L.congr'
  filter_upwards [isHot c] with t H
  obtain ⟨tp,fp,T⟩:=H
  have hot:0<temperature 1 (c*t*1) (field c t):=by rwa [T]
  have a:Caloric.a 1 (c*t*1) (field c t)=3-4*Real.pi*t:=by
    unfold Caloric.a field;rw [Real.sq_sqrt (Real.sqrt_pos.mp fp).le];unfold rad;ring
  have Y:=Caloric.excess one_pos hot fp.ne'
  rw [T,a] at Y;exact Y.symm

theorem pole_to_chaos (c:ℝ):
    Tendsto (fun t=>(rn 1 (c*t) (field c t)).diffusion/Caloric.chaosTimeLength 1 t) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have L:=(relative_limit c).mul (caloric_limit c);rw [one_mul] at L;apply L.congr'
  filter_upwards [isHot c] with t H
  obtain ⟨tp,fp,T⟩:=H;have hot:0<temperature 1 (c*t*1) (field c t):=by rwa [T]
  have Q:0<Caloric.energyDiffusion 1 (c*t*1) (field c t):=by
    rw [Caloric.mass_identity one_pos hot fp.ne'];unfold mass
    have d:=Membrane.positive_resistance fp.ne' (c*t*1);change 0<(c*t*1)^2+(field c t)^2 at d
    positivity
  exact div_mul_div_cancel₀ Q.ne'

end Strong
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Magnetofluid
