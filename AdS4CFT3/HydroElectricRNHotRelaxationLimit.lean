import AdS4CFT3.HydroElectricRNChargedRelaxationIntegral
/-!
# Low-temperature boundary layer of the charged shear relaxation integral

The nonextremal coefficient has a logarithmic horizon layer when Q²↑3.
The singular kernel 4/[6(1−u)+ε] is subtracted before integrating; its
remainder is bounded uniformly even at the horizon. This is a statement
about coefficients obtained at *fixed* nonzero temperature, not an
exchange of extremal and low-frequency limits.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.LowTemperature
open ChargeCoefficient

def linearLayer (e u:ℝ):ℝ:=6*(1-u)+e
def num (e u:ℝ):ℝ:=(1+u^2)*(1-(3-e)*u)

theorem denominators {e u:ℝ} (ep:0<e) (eh:e≤1) (h:u∈Icc (0:ℝ) 1) :
    let y:=1-u;let D:=Tensor.regularizer (3-e) u;let H:=linearLayer e u
    (y+e)/8≤D ∧ y+e≤H ∧ 0≤H-D ∧ H-D≤8*(y+e)^2 := by
  let y:=1-u;let D:=Tensor.regularizer (3-e) u;let H:=linearLayer e u
  have yp:0≤y:=sub_nonneg.mpr h.2
  have dd:D=y*(1+2*u+3*u^2)+e*u^3:=by unfold D Tensor.regularizer y;ring
  have hh:H=6*y+e:=rfl
  have z:D≥y+e*u^3:=by rw [dd];nlinarith only [mul_nonneg yp h.1,mul_nonneg yp (sq_nonneg u)]
  have dlow:(y+e)/8≤D:=by
    by_cases mid:1/2≤u
    · have cube:(1/2:ℝ)^3≤u^3:=pow_le_pow_left₀ (by norm_num) mid _
      nlinarith only [z,yp,mul_le_mul_of_nonneg_left cube ep.le]
    · have yp2:1/2≤y:=by unfold y;linarith only [lt_of_not_ge mid]
      nlinarith only [z,yp2,eh,mul_nonneg ep.le (pow_nonneg h.1 3)]
  have gap:H-D=y^2*(5+3*u)+e*y*(1+u+u^2):=by rw [hh,dd];unfold y;ring
  have u2:u^2≤1:=by nlinarith only [mul_nonneg yp (show 0≤1+u by linarith only [h.1]),show y=1-u from rfl]
  refine ⟨dlow,?_,?_,?_⟩
  · change y+e≤H;rw [hh];linarith
  · change 0≤H-D;rw [gap];have up:=h.1;positivity
  · change H-D≤8*(y+e)^2;rw [gap]
    nlinarith only [mul_le_mul_of_nonneg_left (show 5+3*u≤8 by linarith only [h.2]) (sq_nonneg y),
      mul_le_mul_of_nonneg_left (show 1+u+u^2≤3 by linarith only [h.2,u2]) (mul_nonneg ep.le yp),
      sq_nonneg e,mul_nonneg ep.le yp]

theorem numerator_bound {e u:ℝ} (ep:0<e) (h:u∈Icc (0:ℝ) 1) :
    0≤num e u+4 ∧ num e u+4≤10*((1-u)+e) := by
  have up:0≤1-u:=sub_nonneg.mpr h.2
  have u2:u^2≤1:=by nlinarith only [mul_nonneg up (show 0≤1+u by linarith only [h.1])]
  have eq:num e u+4=(1-u)*(3*u^2+2*u+5)+e*u*(1+u^2):=by unfold num;ring
  rw [eq];constructor
  · exact add_nonneg (mul_nonneg up (by nlinarith only [h.1,sq_nonneg u])) (mul_nonneg (mul_nonneg ep.le h.1) (by positivity))
  · have X:3*u^2+2*u+5≤10:=by linarith only [u2,h.2]
    have Y:e*u*(1+u^2)≤e*2:=mul_le_mul (by simpa using (mul_le_mul_of_nonneg_left h.2 ep.le)) (by linarith only [u2]) (by positivity) ep.le
    nlinarith only [mul_le_mul_of_nonneg_left X up,Y,ep]

theorem uniform_residual {e u:ℝ} (ep:0<e) (eh:e≤1) (h:u∈Icc (0:ℝ) 1) :
    |weight (3-e) u+4/linearLayer e u|≤256 := by
  let y:=1-u;let D:=Tensor.regularizer (3-e) u;let H:=linearLayer e u;let N:=num e u
  have L:=denominators ep eh h;have B:=numerator_bound ep h
  have yp:0<y+e:=add_pos_of_nonneg_of_pos (sub_nonneg.mpr h.2) ep
  have d:(y+e)/8≤D:=L.1;have w:y+e≤H:=L.2.1
  have dp:0<D:=lt_of_lt_of_le (by positivity) d;have wp:0<H:=yp.trans_le w
  have a:(N+4)/D≤80:=(div_le_iff₀ dp).mpr (by linarith only [B.2,d])
  have an:0≤(N+4)/D:=div_nonneg B.1 dp.le
  have b:4*(H-D)/(D*H)≤256:=by
    apply (div_le_iff₀ (mul_pos dp wp)).mpr
    have prod:=mul_le_mul d w yp.le dp.le
    nlinarith only [prod,L.2.2.2]
  have bn:0≤4*(H-D)/(D*H):=div_nonneg (mul_nonneg (by norm_num) L.2.2.1) (mul_pos dp wp).le
  change |N/D+4/H|≤256
  rw [show N/D+4/H=(N+4)/D-4*(H-D)/(D*H) by field_simp [dp.ne',wp.ne'];ring]
  exact abs_le.mpr ⟨by linarith only [an,b],by linarith only [a,bn]⟩

theorem layer_integral {e:ℝ} (ep:0<e) :
    (∫u in (0:ℝ)..1,4/linearLayer e u)=(2/3)*(Real.log (6+e)-Real.log e) := by
  have p (u:ℝ) (h:u∈Icc (0:ℝ) 1):0<linearLayer e u:=by unfold linearLayer;linarith only [h.2,ep]
  have C:Continuous (linearLayer e):=by unfold linearLayer;fun_prop
  have c:ContinuousOn (fun u:ℝ=>4/linearLayer e u) (Icc 0 1):=(show Continuous (fun _:ℝ=>(4:ℝ)) from continuous_const).continuousOn.div C.continuousOn (fun u hu=>(p u hu).ne')
  have D (u:ℝ) (h:u∈uIcc (0:ℝ) 1):HasDerivAt (fun t:ℝ=> -(2/3)*Real.log (linearLayer e t)) (4/linearLayer e u) u:=by
    rw [uIcc_of_le zero_le_one] at h
    have H:HasDerivAt (linearLayer e) (-6) u:=by apply ((((hasDerivAt_id' u).const_sub 1).const_mul 6).add_const e).congr_deriv;ring
    apply ((H.log (p u h).ne').const_mul (-(2/3):ℝ)).congr_deriv;ring
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt D (c.intervalIntegrable_of_Icc zero_le_one)
  rw [E];norm_num [linearLayer];ring

theorem logarithmic_layer {e:ℝ} (ep:0<e) (eh:e≤1):
    |value (3-e)+(2/3)*(Real.log (6+e)-Real.log e)|≤256 := by
  have hot:3-e<3:=by linarith
  have w:IntervalIntegrable (weight (3-e)) volume 0 1:=(continuous_weight hot).intervalIntegrable_of_Icc zero_le_one
  have C:Continuous (linearLayer e):=by unfold linearLayer;fun_prop
  have p (u:ℝ) (h:u∈Icc (0:ℝ) 1):0<linearLayer e u:=by unfold linearLayer;linarith only [h.2,ep]
  have c:ContinuousOn (fun u:ℝ=>4/linearLayer e u) (Icc 0 1):=(show Continuous (fun _:ℝ=>(4:ℝ)) from continuous_const).continuousOn.div C.continuousOn (fun u hu=>(p u hu).ne')
  unfold value;rw [←layer_integral ep,←intervalIntegral.integral_add w (c.intervalIntegrable_of_Icc zero_le_one)]
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1) (f:=fun u=>weight (3-e) u+4/linearLayer e u)
    (C:=256) (fun u hu=>by rw [Real.norm_eq_abs];apply uniform_residual ep eh;rw [uIoc_of_le zero_le_one] at hu;exact ⟨hu.1.le,hu.2⟩)
  simpa using H

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.LowTemperature
