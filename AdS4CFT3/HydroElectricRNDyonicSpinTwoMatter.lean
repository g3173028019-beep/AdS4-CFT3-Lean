import AdS4CFT3.HydroElectricRNDyonicMembraneMatrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!
# Magnetic Einstein–Maxwell matter in both tensor polarizations

The spatial strain is an arbitrary homogeneous traceless symmetric
2×2 matrix, encoded by its plus and cross components z. The magnetic
two-form *must* be raised using its strained spatial inverse. Its mixed
spatial stress remains a scalar times the identity, even before taking
the first variation. No Hall-odd spin-two forcing can be hidden in a
background F_xy. The electric and magnetic volume densities have zero
linear variation for either polarization.
-/
noncomputable section
set_option maxHeartbeats 330000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticTensor

abbrev Plane:=Fin 2
def delta (e:ℝ) (z:ℂ):ℝ:=1-e^2*(z.re^2+z.im^2)
def strain (r e:ℝ) (z:ℂ) (i j:Plane):ℝ:=r^2*
  (if i=0 ∧ j=0 then 1+e*z.re else if i=1 ∧ j=1 then 1-e*z.re else e*z.im)
def inverse (r e:ℝ) (z:ℂ) (i j:Plane):ℝ:=
  (if i=0 ∧ j=0 then 1-e*z.re else if i=1 ∧ j=1 then 1+e*z.re else -e*z.im)/(r^2*delta e z)
def magnetic (b:ℝ) (i j:Plane):ℝ:=if i=j then 0 else if i=0 then b else -b
def raised (r b e:ℝ) (z:ℂ) (i j:Plane):ℝ:=
  ∑k:Plane,∑l:Plane,inverse r e z i k*inverse r e z j l*magnetic b k l

theorem spatial_inverse {r e:ℝ} (rp:0<r) {z:ℂ} (nz:delta e z≠0) (i j:Plane):
    (∑k:Plane,inverse r e z i k*strain r e z k j)=if i=j then 1 else 0:=by
  fin_cases i <;>fin_cases j <;>norm_num [inverse,strain,Fin.sum_univ_two] <;>
    field_simp [rp.ne',nz] <;>unfold delta <;>ring

theorem true_raised {r e:ℝ} (rp:0<r) {z:ℂ} (nz:delta e z≠0) (b:ℝ) (i j:Plane):
    raised r b e z i j=magnetic (b/(r^4*delta e z)) i j:=by
  fin_cases i <;>fin_cases j <;>norm_num [raised,inverse,magnetic,Fin.sum_univ_two] <;>
    field_simp [rp.ne',nz] <;>unfold delta <;>ring

def invariant (r n b e:ℝ) (z:ℂ):ℝ:=
  2*(-n^2/r^4)+∑i:Plane,∑j:Plane,raised r b e z i j*magnetic b i j
def mixed (r n b e:ℝ) (z:ℂ) (i j:Plane):ℝ:=
  ((∑k:Plane,raised r b e z i k*magnetic b j k)-
    (if i=j then invariant r n b e z/4 else 0))/2

theorem invariant_eq {r e:ℝ} (rp:0<r) {z:ℂ} (nz:delta e z≠0) (n b:ℝ):
    invariant r n b e z=2*(b^2/(r^4*delta e z)-n^2/r^4):=by
  simp [invariant,true_raised rp nz,magnetic,Fin.sum_univ_two];ring

theorem no_anisotropic_stress {r e:ℝ} (rp:0<r) {z:ℂ} (nz:delta e z≠0) (n b:ℝ) (i j:Plane):
    mixed r n b e z i j=if i=j then (b^2/(r^4*delta e z)+n^2/r^4)/4 else 0:=by
  fin_cases i <;>fin_cases j <;>norm_num [mixed,invariant_eq rp nz,true_raised rp nz,magnetic,Fin.sum_univ_two] <;>ring

theorem no_linear_stress {r:ℝ} (rp:0<r) (z:ℂ) (n b:ℝ) (i j:Plane):
    HasDerivAt (fun e=>mixed r n b e z i j) 0 0:=by
  have D:HasDerivAt (fun e=>delta e z) 0 0:=by
    apply ((((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const _).const_sub _).congr_deriv;ring
  have z0:delta 0 z≠0:=by simp [delta]
  have event:=D.continuousAt.eventually_ne z0
  by_cases h:i=j
  · have d:=(((((hasDerivAt_const 0 (b^2)).fun_div (D.const_mul (r^4)) (mul_ne_zero (pow_ne_zero _ rp.ne') z0)).add_const (n^2/r^4))).div_const 4)
    apply (d.congr_of_eventuallyEq ?_).congr_deriv
    · ring
    · filter_upwards [event] with e ne using (no_anisotropic_stress rp ne n b i j).trans (if_pos h)
  · apply (hasDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq
    filter_upwards [event] with e ne using (no_anisotropic_stress rp ne n b i j).trans (if_neg h)

theorem area_jet (z:ℂ):
    HasDerivAt (fun e=>Real.sqrt (delta e z)) 0 0:=by
  have D:HasDerivAt (fun e=>delta e z) 0 0:=by
    apply ((((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const (z.re^2+z.im^2)).const_sub (1:ℝ)).congr_deriv
    norm_num
  have nz:delta 0 z≠0:=by simp [delta]
  have d:=D.sqrt nz
  exact d.congr_deriv (zero_div _)

theorem no_linear_Maxwell_density {r:ℝ} (rp:0<r) (z:ℂ) (n b:ℝ):
    HasDerivAt (fun e=> -n*Real.sqrt (delta e z)) 0 0 ∧
    HasDerivAt (fun e=>b/(r^2*Real.sqrt (delta e z))) 0 0:=by
  have A:=area_jet z
  have P:HasDerivAt (fun e=>r^2*Real.sqrt (delta e z)) 0 0:=(A.const_mul (r^2)).congr_deriv (mul_zero _)
  have H:delta 0 z=1:=by simp [delta]
  have nz:r^2*Real.sqrt (delta 0 z)≠0:=by rw [H,Real.sqrt_one,mul_one];exact pow_ne_zero _ rp.ne'
  exact ⟨(A.const_mul (-n)).congr_deriv (mul_zero _),
    ((hasDerivAt_const (0:ℝ) b).fun_div P nz).congr_deriv (by simp only [zero_mul,mul_zero,sub_zero,zero_div])⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticTensor
