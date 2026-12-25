import AdS4CFT3.MellinInversionIntegral
import AdS4CFT3.MellinInversionEuler
import Mathlib.MeasureTheory.Function.JacobianOneDim
/-! # Return the protected [0040] inversion integral to its physical z̄ coordinate
The crossed DD below is the explicitly resummed ABJM R × R⁴ cut of
Alday–Chester–Raj (ancillary [0040] z coefficient). Its resummation over
*all* twists is a named input, not inferred from just the two lowest twists.
The lightcone kernel is given by its positive Euler representation. -/
namespace AdS4CFT3.MellinInversionCrossed
open Real MeasureTheory Set Filter Finset MellinInversionZeta MellinInversionResolvent
open MellinInversionLegendre MellinInversionIntegral MellinInversionEuler
noncomputable section
def zz (x:ℝ):=1/(1+x)
def pp (w:ℝ):=35+2*w*(1295+w*(7224+w*(6677+874*w)))
def qq (w:ℝ):=35+w*(665+w*(1827+8*w*(122+9*w)))
def crossed (z:ℝ):=(pp (1-z)*sqrt z+9*qq (1-z)*sqrt (1-z)*arcsin (sqrt (1-z)))/(z^4*sqrt z)
def block (z:ℝ):=z^6*(∫t,t^6*(1-t)^6/(1-z+z*t)^7 ∂mu)
theorem cut_eq {x:ℝ}(hx:0<x):crossed (zz x)=cut x:=by
  have b:0<1+x:=by positivity
  have hs:=sqrt_pos.mpr hx;have hb:=sqrt_pos.mpr b
  have c:1-zz x=x/(1+x):=by unfold zz;field_simp;ring
  have yh:sqrt (zz x)=1/sqrt (1+x):=by rw [zz,sqrt_div (by norm_num:0≤(1:ℝ)),sqrt_one]
  have wh:sqrt (1-zz x)=sqrt x/sqrt (1+x):=by rw [c,sqrt_div hx.le]
  have da:arcsin (sqrt (1-zz x))=arctan (sqrt x):=by rw [arctan_eq_arcsin,wh,sq_sqrt hx.le]
  unfold crossed cut;rw [da,wh,yh,c];unfold zz pp qq MellinInversionFubini.theta
  norm_num [Fin.sum_univ_succ,p,q];field_simp [hs.ne',hb.ne']
  have sq:=sq_sqrt hx.le;generalize ey:sqrt x=y at sq ⊢;rw [←sq];ring
theorem block_eq {x:ℝ}(hx:0<x):zz x*block (zz x)=euler x:=by
  unfold block euler;rw [←integral_const_mul,←integral_const_mul];apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have t':0<t:=ht.1;have d:0<1+x:=by positivity
  have g:1-zz x+zz x*t=(x+t)/(1+x):=by unfold zz;field_simp;ring
  rw [g,zz];field_simp <;>ring
theorem jac (f:ℝ→ℝ):(∫z,f z ∂mu)=∫x,(zz x)^2*f (zz x) ∂nu:=by
  have image:zz '' Ioi 0=I:=by
    ext z;constructor
    · rintro ⟨x,hx,rfl⟩;have a:0<x:=hx;constructor
      · unfold zz;positivity
      · unfold zz;rw [div_lt_one (by positivity)];linarith
    · rintro ⟨hp,hl⟩;refine ⟨1/z-1,?_,?_⟩
      · change 0<1/z-1;rw [sub_pos,lt_div_iff₀ hp];linarith
      · unfold zz;field_simp;ring
  have J:=integral_image_eq_integral_abs_deriv_smul (f:=zz) (f':=fun x=> -(zz x)^2) measurableSet_Ioi
    (fun x (hx:x∈Ioi (0:ℝ))=>by
      have hp:0<x:=hx;have d:=((hasDerivAt_id x).const_add 1).inv (by change 1+x≠0;positivity)
      apply HasDerivAt.hasDerivWithinAt;convert! d using 1
      · funext t;simp [zz,Pi.inv_apply]
      · simp [zz,div_eq_mul_inv])
    (by intro a ha b hb eqn;unfold zz at eqn;simpa using eqn) f
  rw [image] at J;unfold mu nu;rw [J];apply integral_congr_ae
  filter_upwards with x;simp [abs_of_nonneg (sq_nonneg (zz x)),smul_eq_mul]
theorem physical:∫z,block z/z*crossed z ∂mu=20761/3920+272640/1062347*π^2:=by
  rw [jac,←protect];apply integral_congr_ae;filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp:0<x:=hx;have hz:0<zz x:=by unfold zz;positivity
  rw [cut_eq hp,←also_stieltjes hp,←block_eq hp];field_simp
#print axioms physical
end
end AdS4CFT3.MellinInversionCrossed
