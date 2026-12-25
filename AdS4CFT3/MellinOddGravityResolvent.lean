import AdS4CFT3.MellinOddKKBulkCut
/-! # Uniform summable remainder for the crossed Einstein propagator

On the vertical physical Barnes line, moving one numerator Gamma
upward yields an exact finite resolvent expansion. The remainder in
operator norm is bounded in L¹ by a constant times a/(a+N). This is
a derivation for a genuine nonpolynomial exchange denominator. -/
namespace AdS4CFT3.MellinOddGravityResolvent
open Real ComplexConjugate MeasureTheory Set Filter BarnesAsym BarnesFirst BarnesProfile
open MellinOddKKSource MellinOddKKThreshold
open scoped Topology
noncomputable section
theorem gamma_bound {a:ℝ}(ha:0<a)(y:ℝ):‖G a y‖≤Gamma a:=by
  have zr:(z a y).re=a:=by simp [z]
  rw [G,Complex.Gamma_eq_integral (by rw [zr];exact ha),Complex.GammaIntegral,Real.Gamma_eq_integral ha]
  refine le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)
  apply setIntegral_congr_fun measurableSet_Ioi;intro t ht
  dsimp only;rw [norm_mul,Complex.norm_of_nonneg (exp_pos _).le,Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp [zr]
theorem sq_int {a:ℝ}(ha:0<a):Integrable (fun y:ℝ=>‖G a (-y)‖^2):=by
  have q:Integrable (fun y:ℝ=>‖G a y‖^2):=
    (integrable_comp_mul_left_iff (fun y:ℝ=>‖G a y‖^2) (by positivity: -2*π≠0)).1 (gsq ha)
  exact q.comp_neg
def den (a x y:ℝ):ℂ:=(x:ℂ)-z a y
theorem gap {a x:ℝ}(h:a+1≤x)(y:ℝ):1≤‖den a x y‖:=by
  have q:=Complex.re_le_norm (den a x y)
  have e:(den a x y).re=x-a:=by simp [den,z]
  rw [e] at q;linarith
theorem nz_den {a x:ℝ}(h:a+1≤x)(y:ℝ):den a x y≠0:=by
  intro hh;have u:=gap h y;rw [hh,norm_zero] at u;linarith
theorem rp {x:ℝ}(hx:0<x)(n:ℕ):0<rising n x:=by
  induction n with
  | zero=>simp [rising]
  | succ n ih=>rw [rising];positivity
theorem mono {a x:ℝ}(ha:0<a)(h:a≤x)(n:ℕ):rising n a≤rising n x:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [rising];exact mul_le_mul (by linarith) ih (rp ha _).le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
theorem tail {a x:ℝ}(ha:0<a)(hx:a+1≤x)(n:ℕ):
    Gamma (a+n)/rising n x≤Gamma a*a/(a+n):=by
  have ax:0<x:=by linarith
  have m:=mono (show 0<a+1 by linarith) hx n
  have z:Gamma (a+n)*(a+n)=Gamma a*a*rising n (a+1):=by
    have d:=positive_shift (show 0<a+1 by linarith) n
    rw [show a+1+n=(a+n)+1 by ring,Gamma_add_one (by positivity),Gamma_add_one ha.ne'] at d
    linear_combination d
  apply (div_le_div_iff₀ (rp ax _) (by positivity:0<a+n)).2
  rw [z];exact mul_le_mul_of_nonneg_left m (by positivity)
def major (b c d y:ℝ):ℝ:=Gamma b*(‖G c (-y)‖^2+‖G d (-y)‖^2)/2
theorem major_int {b c d:ℝ}(hc:0<c)(hd:0<d):Integrable (major b c d):=
  (((sq_int hc).add (sq_int hd)).const_mul (Gamma b)).div_const 2
def U (a b c d x:ℝ)(n:ℕ)(y:ℝ):ℂ:=P (a+n) b c d y/((rising n x:ℂ)*den a x y)
theorem bound {a b c d x:ℝ}(ha:0<a)(hb:0<b)(hx:a+1≤x)(n:ℕ)(y:ℝ):
    ‖U a b c d x n y‖≤(Gamma a*a/(a+n))*major b c d y:=by
  have ax:0<x:=by linarith
  let v:=‖G c (-y)‖;let w:=‖G d (-y)‖
  have nn:0≤v*w:=mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have m:v*w≤(v^2+w^2)/2:=by nlinarith [sq_nonneg (v-w)]
  have h:0<rising n x:=rp ax _
  have e:‖U a b c d x n y‖=
      ((‖G (a+n) y‖/rising n x)*‖G b y‖*(v*w))/‖den a x y‖:=by
    simp only [U,P,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,v,w]
    simp only [div_eq_mul_inv,mul_inv_rev];ring
  rw [e];apply le_trans (div_le_self (by positivity) (gap hx y))
  have u:‖G (a+n) y‖/rising n x≤Gamma a*a/(a+n):=
    (div_le_div_of_nonneg_right (gamma_bound (by positivity) y) h.le).trans (tail ha hx n)
  have g:‖G b y‖≤Gamma b:=gamma_bound hb y
  calc
    _≤(Gamma a*a/(a+n)*Gamma b)*((v^2+w^2)/2):=
      mul_le_mul (mul_le_mul u g (norm_nonneg _) (by positivity)) m nn (by positivity)
    _=_:=by unfold major;dsimp only [v,w];ring
theorem intU {a b c d x:ℝ}(ha:0<a)(hb:0<b)(hc:0<c)(hd:0<d)(hx:a+1≤x)(n:ℕ):
    Integrable (U a b c d x n):=by
  apply ((major_int (b:=b) hc hd).const_mul (Gamma a*a/(a+n))).mono'
  · have cc:Continuous (fun y:ℝ=>(rising n x:ℂ)*den a x y):=by unfold den z;fun_prop
    change AEStronglyMeasurable ((P (a+n) b c d)/(fun y:ℝ=>(rising n x:ℂ)*den a x y)) volume
    exact ((BarnesFirst.integrable (by positivity:0<a+n) hb hc hd).aemeasurable.div cc.aemeasurable).aestronglyMeasurable
  · exact .of_forall (bound ha hb hx n)
theorem vanishes {a b c d x:ℝ}(ha:0<a)(hb:0<b)(hc:0<c)(hd:0<d)(hx:a+1≤x):
    Tendsto (fun n=>BarnesFirst.B (U a b c d x n)) atTop (𝓝 0):=by
  have dr:Tendsto (fun n:ℕ=>(a+(n:ℝ))) atTop atTop:=by
    simpa [add_comm] using (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=a))
  have dec:Tendsto (fun n:ℕ=>(Gamma a*a)/(a+n)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop dr
  have v:Tendsto (fun n=>∫y:ℝ,U a b c d x n y) atTop (𝓝 0):=by
    apply squeeze_zero_norm (fun n=>le_trans (norm_integral_le_integral_norm _) ?_)
      (show Tendsto (fun n:ℕ=>Gamma a*a/(a+n)*(∫y:ℝ,major b c d y)) atTop (𝓝 0) by simpa using dec.mul_const (∫y:ℝ,major b c d y))
    rw [←integral_const_mul]
    exact integral_mono_ae (intU ha hb hc hd hx n).norm ((major_int hc hd).const_mul _) (.of_forall (bound ha hb hx n))
  simpa [BarnesFirst.B] using (tendsto_const_nhds (x:=((1/(2*π):ℝ):ℂ))).mul v
#print axioms vanishes
end
end AdS4CFT3.MellinOddGravityResolvent
