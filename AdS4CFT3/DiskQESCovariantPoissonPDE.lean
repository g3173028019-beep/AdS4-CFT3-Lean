import AdS4CFT3.DiskQESCovariantPoissonKernel
import AdS4CFT3.DiskQESCovariantNullModes

/-!
# The positive extension kernel solves the actual transverse area equation

A positive normalized angular averaging kernel would not by itself
identify HRT. In the physical coordinate t=z/√(r²+z²) we differentiate
both fluxes of the squared-pole kernel explicitly. The curvature
relation a²+t²=1 and sin²+cos²=1 cancel their divergence. The operator
is exactly the one derived from the two-normal Gram variation.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.ConeKernel
open Covariant

def lat (t : ℝ) := sqrt (1-t^2)
def denom (t φ : ℝ) := 1-lat t*cos φ
def bulk (t φ : ℝ) := t^3/denom t φ^2
def radial (t φ : ℝ) := 3*lat t^2/denom t φ^2-2*t^2*lat t*cos φ/denom t φ^3
def angular (t φ : ℝ) := -2*t*sin φ/(lat t*denom t φ^3)

theorem lat_data {t : ℝ} (T : t∈Ioo (0:ℝ) 1) : 0<lat t ∧ lat t<1 ∧ lat t^2=1-t^2 := by
  have P:=Renyi.Disk.gap T.1.le T.2
  exact ⟨sqrt_pos.mpr P,(sqrt_lt' zero_lt_one).mpr (by nlinarith only [sq_pos_of_pos T.1]),sq_sqrt P.le⟩

theorem denom_pos {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) : 0<denom t φ :=
  sub_pos.mpr ((mul_le_of_le_one_right (lat_data T).1.le (cos_le_one φ)).trans_lt (lat_data T).2.1)

theorem lat_jet {t : ℝ} (T : t∈Ioo (0:ℝ) 1) : HasDerivAt lat (-t/lat t) t := by
  apply ((((hasDerivAt_id' t).fun_pow 2).const_sub 1).sqrt (Renyi.Disk.gap T.1.le T.2).ne').congr_deriv
  unfold lat; ring

theorem metric_kernel {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) (φ : ℝ) : K q φ=bulk (depth q) φ := by
  obtain ⟨A,_,_,S⟩:=foliation Q
  have F : lat (depth q)=latitude q := by unfold lat; rw [show 1-depth q^2=latitude q^2 by linarith only [S],sqrt_sq A]
  unfold K bulk denom; rw [F]

theorem denom_radial {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun x=>denom x φ) (t*cos φ/lat t) t := by
  apply (((lat_jet T).mul_const (cos φ)).const_sub 1).congr_deriv; ring

theorem denom_angular (t φ : ℝ) : HasDerivAt (denom t) (lat t*sin φ) φ := by
  apply (((hasDerivAt_cos φ).const_mul (lat t)).const_sub 1).congr_deriv; ring

theorem true_currents {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    radialCurrent bulk φ t=radial t φ ∧ angleCurrent bulk t φ=angular t φ := by
  have A:=lat_data T; have E:=denom_pos T φ; have d:=hasDerivAt_id' t
  have V:=((d.fun_pow 3).fun_div ((denom_radial T φ).fun_pow 2) (pow_ne_zero 2 E.ne')).deriv
  have W:=((hasDerivAt_const φ (t^3)).fun_div ((denom_angular t φ).fun_pow 2) (pow_ne_zero 2 E.ne')).deriv
  unfold radialCurrent angleCurrent radial angular
  change ((1-t^2)/t^2)*deriv (fun x=>x^3/denom x φ^2) t=_ ∧
    (1/(t^2*(1-t^2)))*deriv (fun y=>t^3/denom t y^2) φ=_
  rw [V,W,←A.2.2]; constructor <;> field_simp [T.1.ne',E.ne',A.1.ne'] <;> ring

def radialDiv (t φ : ℝ) := -6*t/denom t φ^2-10*t*lat t*cos φ/denom t φ^3+
  2*t^3*cos φ/(lat t*denom t φ^3)+6*t^3*cos φ^2/denom t φ^4
def angularDiv (t φ : ℝ) := -2*t*cos φ/(lat t*denom t φ^3)+6*t*sin φ^2/denom t φ^4

theorem radial_jet {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) : HasDerivAt (fun x=>radial x φ) (radialDiv t φ) t := by
  have A:=lat_jet T; have D:=denom_radial T φ; have E:=(denom_pos T φ).ne'; have F:=(lat_data T).1.ne'
  have P:=((A.fun_pow 2).const_mul 3).fun_div (D.fun_pow 2) (pow_ne_zero 2 E)
  have V:=(((((hasDerivAt_id' t).fun_pow 2).const_mul 2).fun_mul A).mul_const (cos φ)).fun_div (D.fun_pow 3) (pow_ne_zero 3 E)
  apply (P.fun_sub V).congr_deriv; unfold radialDiv; field_simp [E,F] <;> ring

theorem angular_jet {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) : HasDerivAt (angular t) (angularDiv t φ) φ := by
  have D:=denom_angular t φ; have E:=(denom_pos T φ).ne'; have F:=(lat_data T).1.ne'
  have U:=((D.fun_pow 3).const_mul (lat t))
  apply (((hasDerivAt_sin φ).const_mul (-2*t)).fun_div U (mul_ne_zero F (pow_ne_zero 3 E))).congr_deriv
  unfold angularDiv; field_simp [E,F] <;> ring

theorem flux_cancel {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) : radialDiv t φ+angularDiv t φ=0 := by
  let a:=lat t; let c:=cos φ; let s:=sin φ
  have A : a≠0:=(lat_data T).1.ne'
  have B : 1-a*c≠0:=(denom_pos T φ).ne'
  have p : t^3=t*(1-a^2) := by rw [(lat_data T).2.2]; ring
  have q : s^2=1-c^2 := by linarith only [sin_sq_add_cos_sq φ]
  unfold radialDiv angularDiv denom
  change (-6*t/(1-a*c)^2-10*t*a*c/(1-a*c)^3+2*t^3*c/(a*(1-a*c)^3)+6*t^3*c^2/(1-a*c)^4)+
    (-2*t*c/(a*(1-a*c)^3)+6*t*s^2/(1-a*c)^4)=0
  rw [p,q]; field_simp [A,B] <;> ring

theorem kernel_extremal {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) : transverseEuler bulk t φ=0 := by
  have H : radialCurrent bulk φ =ᶠ[𝓝 t] (fun y=>radial y φ) := by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with y Y using (true_currents Y φ).1
  have R:= (radial_jet T φ).congr_of_eventuallyEq H
  have V : angleCurrent bulk t=angular t := funext (fun y=>(true_currents T y).2)
  unfold transverseEuler; rw [R.deriv,V,(angular_jet T φ).deriv]; exact flux_cancel T φ

#print axioms true_currents
#print axioms kernel_extremal
end AdS4CFT3.DiskQES.ConeKernel
