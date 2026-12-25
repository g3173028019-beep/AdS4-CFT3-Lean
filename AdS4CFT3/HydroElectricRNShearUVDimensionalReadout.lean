import AdS4CFT3.HydroElectricRNShearUVAsymptotics
import AdS4CFT3.HydroElectricRNShearUVUnitSource
import AdS4CFT3.PlanarStatic
/-!
# Unit-source vacuum subtraction and the stress UV coefficients

Restore the horizon scale h after taking the UV regulator to zero.
In the parity-even AdS₄ Einstein-Maxwell model, units L=16πG=g²=1,
this identifies the constant as 3ε/8 and the first charge-sensitive
tail as −ρ²/(4Ω). The vanishing Ω⁻² term is an estimate, not a
parity assumption about a formal asymptotic power series.
-/
noncomputable section
set_option maxHeartbeats 360000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

theorem pure_ads_value {k δ:ℝ} (kp:0<k) (dp:0<δ):
    IntegrableOn (pure k) (Ioi δ) ∧
      (∫z in Ioi δ,pure k z)/(vac k δ)^2 = k^2/(δ*(1+k*δ)):=by
  have D:∀z∈Ici δ,HasDerivAt (fun x=>flux k x*vac k x) (pure k z) z:=
    fun _ h=>vacuum_action_boundary (dp.trans_le h)
  have H:∀z∈Ioi δ,0≤pure k z:=by intro z hz;unfold pure energy;positivity
  have G:Tendsto (fun z:ℝ=>flux k z*vac k z) atTop (𝓝 0):=by
    have K:Tendsto (fun z:ℝ=>Real.exp (-z*(2*k))) atTop (𝓝 0):=by
      simpa only [pow_zero,one_mul] using damped_power (show 0<2*k by positivity) 0
    have W:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).add_const k).mul K
    have Z:=W.const_mul (-k^2)
    simp only [zero_add,mul_zero] at Z
    apply Z.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with z zp
    have e:(decay k z)^2=Real.exp (-z*(2*k)):=by unfold decay;rw [sq,←Real.exp_add];congr 1;ring
    unfold flux vac
    change -k^2*((z⁻¹+k)*Real.exp (-z*(2*k)))=_
    rw [←e];field_simp [zp.ne'] <;>ring
  have I:=integral_Ioi_of_hasDerivAt_of_nonneg' D H G
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' D H G,?_⟩
  rw [I,zero_sub]
  have n:1+k*δ≠0:=by positivity
  have u:decay k δ≠0:=(Real.exp_pos _).ne'
  unfold flux vac;field_simp [dp.ne',n,u] <;>ring

theorem second_order_vanish {a:ℝ} (an:0≤a) (hot:a<3):
    Tendsto (fun k:ℝ=>k^2*(boundaryValue a k-(uvCoefficient a-a/k))) atTop (𝓝 0):=by
  have Z:Tendsto (fun k:ℝ=>325/k) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul 325
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ Z
  filter_upwards [cubic_remainder an hot,eventually_gt_atTop (0:ℝ)] with k e kp
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg k)]
  calc k^2*|boundaryValue a k-(uvCoefficient a-a/k)|≤k^2*(325/k^3):=
         mul_le_mul_of_nonneg_left e (sq_nonneg k)
       _=325/k:=by field_simp [kp.ne'] <;>ring

theorem shear_uv_limits {a:ℝ} (an:0≤a) (hot:a<3):
    Tendsto (boundaryValue a) atTop (𝓝 (uvCoefficient a)) ∧
    Tendsto (fun k:ℝ=>k*(boundaryValue a k-uvCoefficient a)) atTop (𝓝 (-a)) :=by
  have I:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have e:=(second_order_vanish an hot).mul I
  have s:=e.sub_const a;simp only [mul_zero,zero_mul,zero_sub] at s
  have K:Tendsto (fun k:ℝ=>k*(boundaryValue a k-uvCoefficient a)) atTop (𝓝 (-a)):=by
    apply s.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with k kp
    change k^2*(boundaryValue a k-(uvCoefficient a-a/k))*k⁻¹-a=_
    field_simp [kp.ne'] <;>ring
  have D:=(K.mul I).add_const (uvCoefficient a);simp only [mul_zero,zero_add] at D
  refine ⟨D.congr' ?_,K⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k kp
  change k*(boundaryValue a k-uvCoefficient a)*k⁻¹+uvCoefficient a=_
  field_simp [kp.ne'] <;>ring

def physicalAction (h q Ω:ℝ):ℝ:=h^3*boundaryValue (q^2) (Ω/h)
def physicalEnergy (h q:ℝ):ℝ:=h^3*DC.energy (q^2)
def physicalDensity (h q:ℝ):ℝ:=2*q*h^2

theorem physical_coefficients {h q:ℝ} (hp:0<h) (hot:q^2<3):
    Tendsto (physicalAction h q) atTop (𝓝 (3*physicalEnergy h q/8)) ∧
    Tendsto (fun Ω:ℝ=>Ω*(physicalAction h q Ω-3*physicalEnergy h q/8)) atTop
      (𝓝 (-(physicalDensity h q)^2/4)):=by
  have K:Tendsto (fun Ω:ℝ=>Ω/h) atTop atTop:=by
    simpa only [div_eq_mul_inv,id_eq] using tendsto_id.atTop_mul_const (inv_pos.mpr hp)
  have T:=shear_uv_limits (sq_nonneg q) hot
  have H:3*physicalEnergy h q/8=h^3*uvCoefficient (q^2):=by unfold physicalEnergy DC.energy uvCoefficient;ring
  have Z:-(physicalDensity h q)^2/4=h^4*(-q^2):=by unfold physicalDensity;ring
  rw [H,Z];refine ⟨(T.1.comp K).const_mul (h^3),?_⟩
  apply ((T.2.comp K).const_mul (h^4)).congr'
  filter_upwards with Ω;change h^4*((Ω/h)*(boundaryValue (q^2) (Ω/h)-uvCoefficient (q^2)))=
    Ω*(physicalAction h q Ω-h^3*uvCoefficient (q^2))
  unfold physicalAction;field_simp [hp.ne'] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
