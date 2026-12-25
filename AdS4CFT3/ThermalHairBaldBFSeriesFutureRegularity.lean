import AdS4CFT3.ThermalHairBaldBFSeriesHorizonMaster
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Future-regular scalar amplitude of every real-growth unit-radius mode

The radial power x^(z/2) differs from the true optical phase only by
((r+1)/r)^z. The regular advanced scalar field is therefore an
ordinary C¹ function through r=1 with nonzero value 2^z. The
check controls the regular normal derivative as well, not just a
vanishing stationary power at the future horizon.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

def scalarField (lam z r : ℝ):=field lam z r/(r*sqrt r)
def regularScalar (lam z r : ℝ):=
  ((r+1)/r)^z/(r*sqrt r)*raw lam z (coordinate r)
def optical (r : ℝ):=(log (r-1)-log (r+1))/2
def clock (z r : ℝ):=exp (z*optical r)

theorem actual_clock_jet {r : ℝ} (hr : 1<r) : HasDerivAt optical (1/RealWeyl.f 1 r) r:=by
  have p:0<r-1:=sub_pos.mpr hr
  have q:0<r+1:=by linarith
  have a:HasDerivAt (fun t=>log (t-1)) (1/(r-1)) r:=by
    convert (Real.hasDerivAt_log p.ne').comp r ((hasDerivAt_id' r).sub_const 1) using 1 <;> first | rfl | ring
  have b:HasDerivAt (fun t=>log (t+1)) (1/(r+1)) r:=by
    convert (Real.hasDerivAt_log q.ne').comp r ((hasDerivAt_id' r).add_const 1) using 1 <;> first | rfl | ring
  apply ((a.fun_sub b).div_const 2).congr_deriv
  have e:RealWeyl.f 1 r=(r-1)*(r+1):=by simp [RealWeyl.f];ring
  rw [e];field_simp [p.ne',q.ne'] <;> ring

theorem exact_phase_factor {r : ℝ} (hr : 1<r) (z : ℝ):
    amplitude z (coordinate r)=clock z r*((r+1)/r)^z:=by
  have p:0<r:=by linarith
  have q:0<r-1:=sub_pos.mpr hr
  have u:0<r+1:=by linarith
  have X:=coordinate_range hr
  rw [amplitude,Real.rpow_def_of_pos X.1,clock,Real.rpow_def_of_pos (div_pos u p),←exp_add]
  congr 1
  have e:coordinate r=(r-1)*(r+1)/r^2:=by dsimp [coordinate];field_simp [p.ne'] <;> ring
  rw [e,log_div (mul_ne_zero q.ne' u.ne') (pow_ne_zero 2 p.ne'),log_mul q.ne' u.ne',
    log_pow,log_div u.ne' p.ne']
  dsimp [optical];push_cast;ring

theorem actual_regular_factor {r : ℝ} (hr : 1<r) (lam z : ℝ):
    scalarField lam z r=clock z r*regularScalar lam z r:=by
  dsimp [scalarField,regularScalar,field,fieldShape];rw [exact_phase_factor hr z];ring

theorem raw_contDiffAt {lam z x : ℝ} (lp : 0<lam) (zp : 0≤z) (hx : |x|<1):
    ContDiffAt ℝ 1 (raw lam z) x:=by
  let I:Set ℝ:=Ioo (-1) 1
  have P:=physical_params lp zp
  have diff:ContDiffOn ℝ 1 (raw lam z) I:=by
    apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
    have j : ∀t∈I,HasDerivAt (raw lam z) (first lam z t) t:=
      fun t h=>wave_first_jet P.1 P.2 (abs_lt.mpr h)
    constructor
    · exact fun t ht=>(j t ht).differentiableAt.differentiableWithinAt
    · have c:ContinuousOn (first lam z) I:=fun t h=>(wave_second_jet P.1 P.2 (abs_lt.mpr h)).continuousAt.continuousWithinAt
      apply c.congr
      intro y hy
      rw [derivWithin_of_isOpen isOpen_Ioo hy,(j y hy).deriv]
  exact diff.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hx))

theorem regular_tip_C1 {lam z : ℝ} (lp : 0<lam) (zp : 0≤z):ContDiffAt ℝ 1 (regularScalar lam z) 1:=by
  have id:ContDiffAt ℝ 1 (fun r : ℝ=>r) 1:=contDiffAt_id
  have coord:ContDiffAt ℝ 1 coordinate 1:=by
    unfold coordinate;fun_prop (disch:=norm_num)
  have frac:ContDiffAt ℝ 1 (fun r : ℝ=>(r+1)/r) 1:=by fun_prop (disch:=norm_num)
  have power:=frac.rpow_const_of_ne (p:=z) (by norm_num)
  have den:ContDiffAt ℝ 1 (fun r : ℝ=>r*sqrt r) 1:=id.mul (id.sqrt one_ne_zero)
  have e:coordinate 1=0:=by simp [coordinate]
  have F:ContDiffAt ℝ 1 (raw lam z) (coordinate 1):=raw_contDiffAt lp zp (by rw [e];norm_num)
  unfold regularScalar
  exact (power.div den (by norm_num)).mul (F.comp 1 coord)

theorem actual_regular_tip {lam z : ℝ} (lp : 0<lam) (zp : 0≤z):
    Tendsto (regularScalar lam z) (𝓝[>]1) (𝓝 (2^z)) ∧
    Tendsto (deriv (regularScalar lam z)) (𝓝[>]1) (𝓝 (deriv (regularScalar lam z) 1)):=by
  have j:=regular_tip_C1 lp zp
  have val:regularScalar lam z 1=2^z:=by
    have e:coordinate 1=0:=by simp [coordinate]
    rw [regularScalar,e];norm_num [raw,wave_tip]
  constructor
  · rw [←val];exact j.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · exact (j.derivWithin (m:=0) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

#print axioms actual_clock_jet
#print axioms exact_phase_factor
#print axioms actual_regular_tip
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
