import AdS4CFT3.MellinProtectedRawHarmonics
import AdS4CFT3.MellinProtectedTaylorGammaShift
import AdS4CFT3.MellinProtectedWickHead
/-!
# The first absolute long anomalous dimension from the independent stress R⁴ contact

Project the original M4 coefficients on the SO(8) singlet before
taking the double pole. The unshifted vertical scalar is integrated
exactly and compared with the independent normalized (averageR4)
Gamma expression, not with a fitted level shift. Units are the
common positive R⁴ factor 2^(1/3)/(3^(2/3)π^(8/3)k^(2/3)).
-/
namespace AdS4CFT3.MellinR4StressScalarGamma
open Real MeasureTheory Filter
open scoped Topology
open MellinProtectedRawHarmonics (fixedk0 fixedfirst fixedmixed fixedtwoL fixedcross fixedtwoR)
open MellinProtectedScalarBarnesMoments (shifted y shifted_abs shifted_value)
noncomputable section

/-- In the CLPY Y_nm basis the singlet linear functional on
(1,σ,τ,σ²,στ,τ²) is (1,1/8,1/8,1/35,3/280,1/35). -/
def project (s t:ℂ):ℂ:=fixedk0 s t+(fixedfirst s t+fixedmixed s t)/8+
  (fixedtwoL s t+fixedtwoR s t)/35+3*fixedcross s t/280

def Q (y:ℂ):ℂ:=35*y^4-70*y^3+85*y^2-50*y+24

theorem local_tensor (y:ℂ):project 2 (2-2*y)=(16/35)*Q y:=by
  unfold project Q fixedk0 fixedfirst fixedmixed fixedtwoL fixedtwoR fixedcross;ring

theorem principal (y:ℂ):
    Tendsto (fun z:ℂ=>z^2*(1120*Complex.Gamma z^2*project (2-2*z) (2-2*y)))
      (𝓝[≠] 0) (𝓝 (1120*(16/35)*Q y)):=by
  let q (a b c d e z:ℂ):ℂ:=((((a*z+b)*z+c)*z+d)*z+e)
  have spec (z:ℂ):project (2-2*z) (2-2*y)=q
    (16/35)
    (32*(35*y-71)/245)
    (16*(1575*y^2-2475*y+2341)/1225)
    (16*(2450*y^3-4575*y^2+3875*y-2434)/1225)
    (16*(35*y^4-70*y^3+85*y^2-50*y+24)/35) z:=by
    unfold project fixedk0 fixedfirst fixedmixed fixedtwoL fixedtwoR fixedcross q;ring
  have Hq (a b c d e:ℂ):Continuous (q a b c d e):=by unfold q;fun_prop
  have C:Continuous (fun z:ℂ=>project (2-2*z) (2-2*y)):=by
    simp_rw [spec];exact Hq _ _ _ _ _
  have H:=((tendsto_const_nhds (x:=(1120:ℂ))).mul
    (Complex.tendsto_self_mul_Gamma_nhds_zero.pow 2)).mul
    (C.continuousAt (x:=0)).continuousWithinAt.tendsto
  simp only [mul_zero,sub_zero,one_pow,mul_one,local_tensor] at H
  convert H using 1
  · funext z;ring
  · congr 1;ring

theorem resolvent (ξ:ℝ):Q (y ξ)*shifted 0 ξ=
    35*shifted 4 ξ-280*shifted 3 ξ+540*shifted 2 ξ-240*shifted 1 ξ+24*shifted 0 ξ:=by
  have E:=fun n=>MellinProtectedTaylorGammaShift.recur n ξ
  rw [E 3,E 2,E 1,E 0]
  unfold Q;norm_num;ring

theorem exact_mass:Integrable (fun ξ=>Q (y ξ)*shifted 0 ξ) ∧
    (∫ξ,Q (y ξ)*shifted 0 ξ)=12:=by
  have I (n:ℕ) (C:ℂ):Integrable (fun ξ=>C*shifted n ξ):=(shifted_abs n).const_mul C
  simp_rw [resolvent]
  refine ⟨(((((I 4 35).sub (I 3 280)).add (I 2 540)).sub (I 1 240)).add (I 0 24)),?_⟩
  rw [integral_add (f:=fun ξ=>35*shifted 4 ξ-280*shifted 3 ξ+540*shifted 2 ξ-240*shifted 1 ξ) (g:=fun ξ=>24*shifted 0 ξ) ((((I 4 35).sub (I 3 280)).add (I 2 540)).sub (I 1 240)) (I 0 24),
    integral_sub (f:=fun ξ=>35*shifted 4 ξ-280*shifted 3 ξ+540*shifted 2 ξ) (g:=fun ξ=>240*shifted 1 ξ) (((I 4 35).sub (I 3 280)).add (I 2 540)) (I 1 240),
    integral_add (f:=fun ξ=>35*shifted 4 ξ-280*shifted 3 ξ) (g:=fun ξ=>540*shifted 2 ξ) ((I 4 35).sub (I 3 280)) (I 2 540),
    integral_sub (f:=fun ξ=>35*shifted 4 ξ) (g:=fun ξ=>280*shifted 3 ξ) (I 4 35) (I 3 280)]
  simp_rw [integral_const_mul,shifted_value]
  norm_num

theorem log_derivative (U:ℝ):HasDerivAt (fun z:ℂ=>Complex.exp (-z*(log U:ℂ))) (-(log U:ℂ)) 0:=by
  simpa only [Pi.neg_apply,id_eq,neg_zero,zero_mul,Complex.exp_zero,one_mul,neg_mul,
    mul_one] using (((hasDerivAt_id (0:ℂ)).neg.mul_const (log U:ℂ)).cexp)

def logMass:ℂ:= -1120*(16/35)*(∫ξ,Q (y ξ)*shifted 0 ξ)

theorem physical:logMass= -6144:=by rw [logMass,exact_mass.2];norm_num

/-- The separate CFT weighted formula at p=t=2 after removing only
the common units. The Γ(9/2) factors are positive at these actual
arguments, so cancellation cannot change the sign. -/
def published:ℝ:=
  -(3*2^(2+2+8:ℕ)*Gamma 3*Gamma 5*Gamma (9/2))/
    (3*Gamma 1*Gamma (9/2)*Gamma 1)

theorem published_value:published= -196608:=by
  have A:Gamma 3=2:=by rw [show (3:ℝ)=(2:ℕ)+1 by norm_num,Gamma_nat_eq_factorial];norm_num
  have B:Gamma 5=24:=by rw [show (5:ℝ)=(4:ℕ)+1 by norm_num,Gamma_nat_eq_factorial];norm_num
  have G:Gamma (9/2)≠0:=(Gamma_pos_of_pos (by norm_num)).ne'
  unfold published;rw [A,B,Gamma_one];field_simp [G] <;> ring

theorem absolutely_matched {free gamma:ℝ}
    (wick:free/16=2/35) (OPE:free*gamma/32=logMass.re):
    free=32/35 ∧ gamma= -215040 ∧ free*gamma=published:=by
  rw [physical] at OPE
  norm_num at OPE
  have F:free=32/35:=by linarith
  rw [F] at OPE ⊢
  rw [published_value]
  exact ⟨rfl,by linarith,by linarith⟩

#print axioms principal
#print axioms exact_mass
#print axioms absolutely_matched
end
end AdS4CFT3.MellinR4StressScalarGamma
