import AdS4CFT3.HorizonShell
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # The spatially localized 2D screened kernel on a symmetry ray
In the transverse Fourier variable (angular momentum p), the decaying
normal Green mode is exp(−√(m²+p²)x)/(2√(m²+p²)), x>0.
The even p integral divided by π gives its inverse transform at y=0.
All positivity and upper/lower tail estimates below are for that actual
integral, not for a homogeneous sheet or a postulated asymptotic. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hor.PointShock
def screenExp(m p:ℝ):=Real.sqrt (m^2+p^2)
def mode(m x p:ℝ):=Real.exp (-(screenExp m p)*x)/(2*screenExp m p)
def axis(m x:ℝ):=(∫ p in Ioi (0:ℝ),mode m x p)/π
lemma lam_ge(m p:ℝ):|m|≤screenExp m p ∧ |p|≤screenExp m p:=by
  unfold screenExp
  constructor <;> apply Real.le_sqrt_of_sq_le <;> rw [sq_abs] <;> nlinarith [sq_nonneg m,sq_nonneg p]
lemma lam_le {m p:ℝ}(a:0≤m)(b:0≤p):screenExp m p≤m+p:=by
  unfold screenExp;apply Real.sqrt_le_iff.mpr;constructor <;> nlinarith [mul_nonneg a b]
lemma pos{m:ℝ}(hm:0<m)(p:ℝ):0<screenExp m p:=
  lt_of_lt_of_le hm ((le_abs_self m).trans (lam_ge m p).1)
lemma nonneg(m x p:ℝ):0≤mode m x p:=by unfold mode screenExp;positivity
lemma env{m x:ℝ}(hm:0<m)(hx:0≤x)(p:ℝ):
    mode m x p≤Real.exp (-x*p)/(2*m):=by
  have h:=pos hm p
  have l:p≤screenExp m p:=(le_abs_self _).trans (lam_ge _ _).2
  have k:m≤screenExp m p:=(le_abs_self _).trans (lam_ge _ _).1
  apply div_le_div₀ (Real.exp_pos _).le ((Real.exp_le_exp).2 (by nlinarith [mul_le_mul_of_nonneg_right l hx])) (by positivity) (by linarith)
lemma integrable {m x:ℝ}(hm:0<m)(hx:0<x):IntegrableOn (mode m x) (Ioi 0):=by
  have h:= (integrableOn_exp_mul_Ioi (by linarith : -x<0) 0).div_const (2*m)
  have c:Continuous (mode m x):=by
    unfold mode;apply Continuous.div ?_ ?_ (fun p=>(mul_pos (by norm_num) (pos hm p)).ne');all_goals unfold screenExp;fun_prop
  apply h.mono' c.aestronglyMeasurable
  exact ae_of_all _ (fun p=>by rw [Real.norm_eq_abs,abs_of_nonneg (nonneg ..)];exact env hm hx.le p)
lemma axis_nonneg(m x:ℝ):0≤axis m x:=div_nonneg (integral_nonneg (nonneg m x)) Real.pi_pos.le
lemma upper {m x:ℝ}(hm:0<m)(hx:1≤x):
    axis m x≤Real.exp (-m*(x-1))*axis m 1:=by
  have h:=integrable hm (show (0:ℝ)<1 by norm_num)
  have z:∫ p in Ioi (0:ℝ),mode m x p ≤ ∫ p in Ioi (0:ℝ),Real.exp (-m*(x-1))*mode m 1 p:=by
    apply setIntegral_mono_on (integrable hm (by linarith)) (h.const_mul _) measurableSet_Ioi
    intro p _
    have k:m≤screenExp m p:=(le_abs_self _).trans (lam_ge _ _).1
    have hz:=pos hm p
    unfold mode;rw [←mul_div_assoc,←Real.exp_add]
    apply div_le_div_of_nonneg_right _ (by positivity);apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_right k (show 0≤x-1 by linarith)]
  rw [integral_const_mul] at z
  unfold axis;rw [←mul_div_assoc];exact div_le_div_of_nonneg_right z Real.pi_pos.le
/-- Positive-measure low transverse momentum supplies the matching exponential
rate from below; one may use *any* M above m. -/
lemma lower {m x M:ℝ}(hm:0<m)(hx:0<x)(hM:m<M):
   (M-m)/(2*M*π)*Real.exp (-M*x)≤axis m x:=by
  let C:=Real.exp (-M*x)/(2*M)
  have d:0<M-m:=sub_pos.mpr hM
  have sub:Ioc 0 (M-m)⊆Ioi 0:=fun _ hp=>hp.1
  have a:IntegrableOn (mode m x) (Ioi 0):=integrable hm hx
  have c:IntegrableOn (fun _:ℝ=>C) (Ioc 0 (M-m)):=integrableOn_const (hs:=by simp)
  have lo:∫ _ in Ioc 0 (M-m),C ≤ ∫ p in Ioc 0 (M-m),mode m x p:=by
    apply setIntegral_mono_on c (a.mono_set sub) measurableSet_Ioc
    intro p hp
    have l:screenExp m p≤M:=le_trans (lam_le hm.le hp.1.le) (by linarith [hp.2])
    have lp:=pos hm p
    apply div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right l hx.le])) (by positivity) (by linarith)
  have hi:=setIntegral_mono_set a (ae_of_all _ fun p=>nonneg m x p) (ae_of_all _ fun p=>@sub p)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le d.le,sub_zero,smul_eq_mul] at lo
  have e:=div_le_div_of_nonneg_right (lo.trans hi) Real.pi_pos.le
  unfold C at e;unfold axis;convert e using 1 <;> ring
end AdS4CFT3.Planar.Hor.PointShock
