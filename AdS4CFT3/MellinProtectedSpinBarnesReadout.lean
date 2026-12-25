import AdS4CFT3.MellinProtectedScalarBarnesMoments
import AdS4CFT3.MellinProtectedEulerSpinResolution
/-!
# The actual all-V R⁴ Barnes integral on the short-collinear pole

The signed [0200] integrand is Q(y)Γ(y)²Γ(1−y)²V^{-y}.
Shifted Euler pairs prove its true transform, not an extrapolation
from a few V-derivatives. Here the integral is taken after the
local radial residue and no bound on a displaced U contour is assumed.
-/
namespace AdS4CFT3.MellinProtectedSpinBarnesReadout
open Real Set MeasureTheory FourierTransform
open scoped FourierTransform
open MellinContactDoubleFourier (phase)
open MellinContactSphereBetaTriangle (pair ft_cont)
open MellinContactPhysicalBetaProfile (h hc)
open MellinProtectedScalarBarnesMoments (shifted y weight)
open MellinProtectedCollinearDbar (profile)
open MellinProtectedEulerSpinResolution (mon den block0 block2)
noncomputable section
abbrev P:=MellinContactSphereActualBarnes.actual
def moment (n:ℕ) (v:ℝ):ℂ:=(1/sqrt v:ℝ)*(∫z,phase z (-log v)*shifted n z)
def readout (v:ℝ):ℂ:=(1/sqrt v:ℝ)*(∫z,phase z (-log v)*(weight (y z)*shifted 0 z))

theorem phase_integrable (v:ℝ) (n:ℕ):Integrable (fun z=>phase z (-log v)*shifted n z):=by
  have I:=MellinProtectedScalarBarnesMoments.shifted_abs n
  apply I.norm.mono'
  · apply AEStronglyMeasurable.mul _ I.aestronglyMeasurable
    unfold phase;fun_prop
  · filter_upwards with z;simp [norm_mul,MellinContactDoubleFourier.phase_norm]

theorem opened (n:ℕ) (v:ℝ):
    (∫z,phase z (-log v)*shifted n z)=
      (n.factorial:ℂ)*(∫s,profile s*hc (1/2) (1/2+n) (s-log v)):=by
  have h1:(0:ℝ)<1/2:=by norm_num
  have hN:(0:ℝ)<1/2+n:=by positivity
  have h:=MellinContactDoubleFourier.translated (P.h (1/2) (1/2)) (𝓕 (P.h (1/2+n) (1/2)))
    (P.cont _ _) (ft_cont _ (P.integ hN h1)) (P.integ h1 h1) (P.freqInt hN h1) (-log v)
  simp_rw [P.twice hN h1] at h
  have w (z:ℝ):shifted n z=(n.factorial:ℂ)*(𝓕 (P.h (1/2+n) (1/2)) z*𝓕 (P.h (1/2) (1/2)) z):=by
    unfold shifted
    rw [P.vertical_pair hN h1,P.vertical_pair h1 h1,
      show (1/2+(n:ℝ))+1/2=n+1 by ring,show (1/2:ℝ)+1/2=1 by norm_num,
      Gamma_nat_eq_factorial,Gamma_one];push_cast;ring
  simp_rw [w,show ∀z:ℝ,phase z (-log v)*((n.factorial:ℂ)*(𝓕 (P.h (1/2+n) (1/2)) z*𝓕 (P.h (1/2) (1/2)) z))=
    (n.factorial:ℂ)*(phase z (-log v)*(𝓕 (P.h (1/2+n) (1/2)) z*𝓕 (P.h (1/2) (1/2)) z)) by intro;ring]
  rw [integral_const_mul,←h]
  rfl

theorem shifted_h (n:ℕ) (x:ℝ):
    h (1/2) (1/2+n) x=h (1/2) (1/2) x*(1-sigmoid x)^n:=by
  unfold h
  rw [rpow_add (sub_pos.mpr (sigmoid_lt_one x)),rpow_natCast];ring

theorem one_minus {v:ℝ} (hv:0<v) (s:ℝ):
    1-sigmoid (s-log v)=MellinProtectedEulerSpinResolution.weight v (sigmoid s)/den v (sigmoid s):=by
  have A:0<exp (-s):=exp_pos _
  have B:exp (-(s-log v))=v*exp (-s):=by rw [show -(s-log v)=log v+(-s) by ring,exp_add,exp_log hv]
  have D:den v (sigmoid s)=(1+v*exp (-s))/(1+exp (-s)):=by unfold den;rw [sigmoid_def];field_simp <;> ring
  rw [D];unfold MellinProtectedEulerSpinResolution.weight
  simp only [sigmoid_def,B]
  field_simp <;> ring

theorem pushforward {v:ℝ} (hv:0<v) (n:ℕ):
    (1/sqrt v:ℝ)*(∫s,profile s*hc (1/2) (1/2+n) (s-log v))=
      ((∫u in (0:ℝ)..1,mon v n u):ℝ):=by
  have E:=integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=univ)
    MeasurableSet.univ (fun x _=>(hasDerivAt_sigmoid x).hasDerivWithinAt)
    (sigmoid_strictMono.monotone.monotoneOn univ) (mon v n)
  rw [image_univ,range_sigmoid,setIntegral_univ,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le zero_le_one] at E
  rw [←integral_const_mul,E,←integral_complex_ofReal]
  apply integral_congr_ae (.of_forall ?_);intro s
  unfold profile hc
  rw [shifted_h,one_minus hv,smul_eq_mul]
  have H:=MellinProtectedCollinearDbar.half_product hv s
  change _=sigmoid s*(1-sigmoid s)/den v (sigmoid s) at H
  let w:=MellinProtectedEulerSpinResolution.weight v (sigmoid s)
  let d:=den v (sigmoid s)
  have hD:0<d:=MellinProtectedEulerSpinResolution.den_pos hv ⟨(sigmoid_pos _).le,(sigmoid_lt_one _).le⟩
  have R:1/sqrt v*(h (1/2) (1/2) s*(h (1/2) (1/2) (s-log v)*(w/d)^n))=
      sigmoid s*(1-sigmoid s)*mon v n (sigmoid s):=by
    unfold mon
    change _=sigmoid s*(1-sigmoid s)*(w^n/d^(n+1))
    calc _=(h (1/2) (1/2) s*h (1/2) (1/2) (s-log v)/sqrt v)*(w/d)^n:=by ring
         _=_:=by rw [H];change sigmoid s*(1-sigmoid s)/d*(w/d)^n=_;rw [div_pow,pow_succ];ring
  exact_mod_cast R

theorem euler_moment {v:ℝ} (hv:0<v) (n:ℕ):
    moment n v=((n.factorial:ℝ)*(∫u in (0:ℝ)..1,mon v n u):ℝ):=by
  rw [moment,opened]
  rw [show ((1/sqrt v:ℝ):ℂ)*((n.factorial:ℂ)*(∫s,profile s*hc (1/2) (1/2+n) (s-log v)))=
      (n.factorial:ℂ)*((1/sqrt v:ℝ)*(∫s,profile s*hc (1/2) (1/2+n) (s-log v))) by ring,
    pushforward hv];push_cast;rfl

theorem three_pieces (v:ℝ):readout v=3*moment 2 v-6*moment 1 v+2*moment 0 v:=by
  have A:=phase_integrable v 2;have B:=phase_integrable v 1;have C:=phase_integrable v 0
  have E (z:ℝ):phase z (-log v)*(weight (y z)*shifted 0 z)=
      3*(phase z (-log v)*shifted 2 z)-6*(phase z (-log v)*shifted 1 z)+2*(phase z (-log v)*shifted 0 z):=by
    rw [MellinProtectedScalarBarnesMoments.polynomial];ring
  unfold readout moment
  simp_rw [E]
  rw [integral_add ((A.const_mul 3).sub (B.const_mul 6)) (C.const_mul 2),integral_sub (A.const_mul 3) (B.const_mul 6)]
  simp_rw [integral_const_mul];ring

theorem true_spins {v:ℝ} (hv:0<v):readout v=((block0 v+block2 v/30:ℝ):ℂ):=by
  rw [three_pieces,euler_moment hv,euler_moment hv,euler_moment hv,←MellinProtectedEulerSpinResolution.readout hv]
  unfold MellinProtectedEulerSpinResolution.kernel
  have I (n:ℕ):IntervalIntegrable (mon v n) volume 0 1:=(MellinProtectedEulerSpinResolution.cont_mon hv n).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_add (((I 2).const_mul 6).sub ((I 1).const_mul 6)) ((I 0).const_mul 2),
    intervalIntegral.integral_sub ((I 2).const_mul 6) ((I 1).const_mul 6)]
  simp_rw [intervalIntegral.integral_const_mul]
  norm_num;push_cast;ring
#print axioms euler_moment
#print axioms true_spins
end
end AdS4CFT3.MellinProtectedSpinBarnesReadout
