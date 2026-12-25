import AdS4CFT3.TwistedRankTwoRegular
import Mathlib.Analysis.Complex.RealDeriv
/-! # Complex linear secants of the BAE on the whole right-half chamber
For log-holonomy differences with imaginary part strictly between −π/2 and
π/2, both principal logarithms avoid their cut. The finite difference of the
interaction is difference times a genuine averaged scattering derivative.
Its imaginary part is strictly negative for *any two* endpoints in this
open strip, not just infinitesimally or on the explicit trial. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber
open Complex Set Filter MeasureTheory
def InStrip (a:ℂ):Prop:=a.im∈Ioo (-(Real.pi/2)) (Real.pi/2)
def L (a:ℂ):ℂ:=2*(Complex.log (1-I*Complex.exp a)-Complex.log (1+I*Complex.exp a))
def line (a b:ℂ)(t:ℝ):ℂ:=a+(t:ℂ)*(b-a)
def avg (a b:ℂ):ℂ:=∫t in (0:ℝ)..1,scatter (Complex.exp (line a b t))
theorem along {a b:ℂ}(ha:InStrip a)(hb:InStrip b){t:ℝ}(ht:t∈Icc 0 1):InStrip (line a b t):=by
  have e:(line a b t).im=(1-t)*a.im+t*b.im:=by simp [line,Complex.mul_im];ring
  unfold InStrip;rw [e]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.1.le),mul_nonneg ht.1 (sub_nonneg.mpr hb.1.le),lt_min ha.1 hb.1,
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (min_le_left a.im b.im)),mul_nonneg ht.1 (sub_nonneg.mpr (min_le_right a.im b.im))]
  · nlinarith [max_lt ha.2 hb.2,mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (le_max_left a.im b.im)),mul_nonneg ht.1 (sub_nonneg.mpr (le_max_right a.im b.im))]
theorem inside {a:ℂ}(ha:InStrip a):0<(Complex.exp a).re:=by rw [Complex.exp_re];exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ha)
theorem cut_free {z:ℂ}(h:0<z.re):1-I*z∈Complex.slitPlane ∧ 1+I*z∈Complex.slitPlane:=by
  constructor <;>rw [Complex.mem_slitPlane_iff] <;>right <;>simp [Complex.mul_im,h.ne']
theorem L_deriv {a:ℂ}(h:InStrip a):HasDerivAt L (scatter (Complex.exp a)) a:=by
  have e:HasDerivAt (fun z=>I*Complex.exp z) (I*Complex.exp a) a:=(Complex.hasDerivAt_exp a).const_mul I
  obtain ⟨c1,c2⟩:=cut_free (inside h)
  have d:=(((e.const_sub 1).clog c1).sub ((e.const_add 1).clog c2)).const_mul 2
  apply d.congr_deriv;unfold scatter
  obtain ⟨h1,h2⟩:=right_regular (inside h)
  field_simp [h1,h2];ring
private theorem cont_scatter {z:ℂ}(h:0<z.re):ContinuousAt scatter z:=by
  obtain ⟨h1,h2⟩:=right_regular h;unfold scatter
  fun_prop (disch:=exact mul_ne_zero h1 h2)
private theorem path_deriv (a b:ℂ)(t:ℝ):HasDerivAt (fun s:ℂ=>a+s*(b-a)) (b-a) (t:ℂ):=by
  simpa using ((hasDerivAt_id' (t:ℂ)).mul_const (b-a)).const_add a
attribute [local irreducible] L scatter in
private theorem edge_deriv {a b:ℂ}{t:ℝ}(h:InStrip (line a b t)):
    HasDerivAt (fun s:ℝ=>L (line a b s)) (scatter (Complex.exp (line a b t))*(b-a)) t:=by
  have d:=L_deriv h
  change HasDerivAt L (scatter (Complex.exp (line a b t))) (a+(t:ℂ)*(b-a)) at d
  have e:HasDerivAt (fun s:ℂ=>L (a+s*(b-a))) (scatter (Complex.exp (line a b t))*(b-a)) (t:ℂ):=
    d.comp (t:ℂ) (path_deriv a b t)
  exact e.comp_ofReal
private theorem avg_cont {a b:ℂ}(ha:InStrip a)(hb:InStrip b):ContinuousOn (fun t=>scatter (Complex.exp (line a b t))) (Icc (0:ℝ) 1):=by
  intro t ht
  have c:Continuous (fun x:ℝ=>Complex.exp (line a b x)):=by unfold line;fun_prop
  exact (ContinuousAt.comp (f:=fun x:ℝ=>Complex.exp (line a b x)) (cont_scatter (inside (along ha hb ht))) c.continuousAt).continuousWithinAt
attribute [local irreducible] L scatter in
theorem averaged_dissipative {a b:ℂ}(ha:InStrip a)(hb:InStrip b):
    L b-L a=avg a b*(b-a) ∧ 0< -(avg a b).im:=by
  let g:=fun t:ℝ=>scatter (Complex.exp (line a b t))
  have cont:ContinuousOn g (Icc (0:ℝ) 1):=avg_cont ha hb
  have gi:IntervalIntegrable g volume 0 1:=by apply ContinuousOn.intervalIntegrable;simpa only [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using cont
  have neg(t:ℝ)(ht:t∈Icc 0 1):0< -(g t).im:=scatter_dissipative (inside (along ha hb ht))
  constructor
  · have d(t:ℝ)(ht:t∈uIcc 0 1):HasDerivAt (fun t:ℝ=>L (line a b t)) (g t*(b-a)) t:=by
      rw [uIcc_of_le (by norm_num)] at ht;exact edge_deriv (along ha hb ht)
    have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt d (gi.mul_const (b-a))
    rw [intervalIntegral.integral_mul_const] at eq
    have zero:line a b 0=a:=by simp [line]
    have one:line a b 1=b:=by simp [line]
    rw [zero,one] at eq;exact eq.symm
  · have hpos:=intervalIntegral.integral_pos (show (0:ℝ)<1 by norm_num) ((Complex.continuous_im.comp_continuousOn cont).neg)
        (fun t ht=>(neg t ⟨ht.1.le,ht.2⟩).le) ⟨0,⟨le_rfl,by norm_num⟩,neg 0 ⟨le_rfl,by norm_num⟩⟩
    change 0<∫t in (0:ℝ)..1,-(g t).im at hpos
    rw [intervalIntegral.integral_neg] at hpos
    have e:(∫t in (0:ℝ)..1,(g t).im)=(∫t in (0:ℝ)..1,g t).im:=intervalIntegral.intervalIntegral_im gi
    rw [e] at hpos;exact hpos
#print axioms averaged_dissipative
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber
