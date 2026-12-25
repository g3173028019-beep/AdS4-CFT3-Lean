import AdS4CFT3.MellinEvenDigammaWallisBand
/-!
# Two finite-curvature orders beyond the leading even KK residue

In the natural inverse shell size u=1/(m+1)=2/T, the π-normalized
T⁻⁵ digamma amplitude has coefficients 9/56, −225/224 and 7785/1792.
The ratio to the physical hypergeometric term instead has coefficients
9/5, −63/4 and 69993/800 after its seventh power is stripped. These are
limits of explicitly normalized differences, not formal Stirling series.
-/
namespace AdS4CFT3.MellinEvenDigammaSecondCoefficient
open Real Filter
open scoped Topology
open MellinEvenDigammaWallisBand (D D_pos band u_le bracket)
open MellinEvenDigammaFlatRate (u u_pos inverse gamma gamma_pos compact relative secondary)
open MellinEvenOddFiniteCurvature (even shellWeight)
noncomputable section

def curvature (m:ℕ):ℝ:=(π*(((m:ℝ)+1)^5*(even m:ℝ))-9/56+(225/224)*u m)/(u m)^2
def quotient (m:ℕ):ℝ:=(π*(((m:ℝ)+1)^7*relative m)-9/5+(63/4)*u m)/(u m)^2
def poly (a z:ℝ):ℝ:= -9*(3600*a*z^5+4824*a*z^4-4264*a*z^3-8856*a*z^2-3464*a*z-
  3750*z^5-1625*z^4+8731*z^3+4485*z^2-5389*z-3460)/64
def regular (a z:ℝ):ℝ:=poly a z/(D a z*112*(1+z)^2*(1+2*z)*(1+3*z))

theorem identity {a z:ℝ} (ha:0<a) (hz:0<z) (hu:z≤1):
    (band a z*gamma z-9/56+(225/224)*z)/z^2=regular a z :=by
  have d:=D_pos ha hz hu
  unfold regular poly band gamma
  field_simp (disch:=first|positivity|exact d.ne')
  unfold D;ring

theorem enclosed (m:ℕ):regular (1/4) (u m)≤curvature m ∧ curvature m≤regular (1/2) (u m) :=by
  rw [←identity (by norm_num) (u_pos m) (u_le _),←identity (by norm_num) (u_pos m) (u_le _)]
  have L:=mul_le_mul_of_nonneg_right (bracket m).1 (gamma_pos (u_pos m).le).le
  have U:=mul_le_mul_of_nonneg_right (bracket m).2 (gamma_pos (u_pos m).le).le
  unfold curvature;rw [compact]
  constructor <;> apply div_le_div_of_nonneg_right _ (sq_nonneg _) <;> linarith only [L,U]

theorem regular_limit (a:ℝ):Tendsto (fun m=>regular a (u m)) atTop (𝓝 (7785/1792)) :=by
  have c:ContinuousAt (regular a) 0:=by unfold regular D poly;fun_prop (disch:=norm_num)
  have e:regular a 0=7785/1792:=by norm_num [regular,poly,D]
  simpa only [Function.comp_def,e] using c.tendsto.comp inverse

theorem absolute_second:Tendsto curvature atTop (𝓝 (7785/1792)):=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (regular_limit (1/4)) (regular_limit (1/2))
    (fun m=>(enclosed m).1) (fun m=>(enclosed m).2)

theorem transport (m:ℕ):quotient m=(112*curvature m+7767/20+(189/4)*u m)/(10+25*u m+3*u m^2) :=by
  unfold quotient curvature;rw [secondary]
  have z:=u_pos m
  field_simp (disch:=positivity) <;> ring

theorem relative_second:Tendsto quotient atTop (𝓝 (69993/800)) :=by
  have N:=((absolute_second.const_mul 112).add_const (7767/20)).add (inverse.const_mul (189/4))
  have Dn:=((tendsto_const_nhds (x:=(10:ℝ))).add (inverse.const_mul 25)).add ((inverse.pow 2).const_mul 3)
  have L:=N.div Dn (by norm_num : (10:ℝ)+25*0+3*0^2≠0)
  rw [show (112*(7785/1792:ℝ)+7767/20+189/4*0)/(10+25*0+3*0^2)=69993/800 by norm_num] at L
  apply L.congr';exact .of_forall fun m=>(transport m).symm

#print axioms absolute_second
#print axioms relative_second
end
end AdS4CFT3.MellinEvenDigammaSecondCoefficient
