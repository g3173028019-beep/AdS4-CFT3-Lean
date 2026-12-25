import AdS4CFT3.RankOneTwistedSector
import Mathlib.Analysis.Meromorphic.Order
/-! The unrefined equal-fugacity point lies on the *unregulated real
holonomy contour*.  We take the magnetic-flux limit first in a genuinely
pole-free horizontal chamber, then remove an explicitly balanced flavor
tilt.  At k=1 every integral background twist of sum 2 gives −1/2 in
our symmetric Ramond normalization.  In the two-line sector, exceptional
levels divisible by four instead have an honest double pole. -/
noncomputable section
namespace AdS4CFT3.RankOneTwistedBoundary
open MeasureTheory Complex Filter RankOneBF RankOneTwistedABJM RankOneTwistedSector
open TwistedCircleProduct TwistedChiralFactor TwistedABJMMatter
open scoped BigOperators Topology
def tilt (ε:ℝ):Fl→ℂ:=flavors (delta+I*(ε:ℂ)) (delta+I*(ε:ℂ)) (delta-I*(ε:ℂ)) (delta-I*(ε:ℂ))
theorem tilt_sum (ε:ℝ):∑i:Fl,tilt ε i=2*(Real.pi:ℂ):=by
  simp [Fin.sum_univ_succ,tilt,flavors,delta];ring
theorem no_tilt_poles (n:Fl→ℤ) {ε:ℝ} (h:0<ε):contour n (tilt ε) 0:=by
  have F (i:Fl):(tilt ε i).im≠0:=by fin_cases i <;>simp [tilt,flavors,delta,Complex.div_ofNat_im,h.ne']
  simpa using horizontal_contour n _ F 0
theorem half_index:weight delta^2= -(1/2:ℂ):=by
  rw [weight,div_pow,half_squared,f_delta];norm_num [Complex.ext_iff,Complex.div_re,Complex.div_im,Complex.normSq_apply,pow_two]
theorem sym_weight_ne:weight delta≠0:=by intro e;have:=half_index;rw [e] at this;norm_num at this
theorem sym_four {n:Fl→ℤ} (tw:twist n):four 0 n (tilt 0) 0 0= -(1/2:ℂ):=by
  simp only [zero_omega,matter,factor]
  have F (i:Fl):tilt 0 i=delta:=by fin_cases i <;>simp [tilt,flavors]
  simp only [F,zero_add,neg_zero,←zpow_add₀ sym_weight_ne]
  rw [show exponent 0 (n 0)+exponent 0 (n 1)+exponent 0 (n 2)+exponent 0 (n 3)=2 by unfold exponent;unfold twist at tw;omega]
  exact half_index
theorem cont_weight:ContinuousAt weight delta:=by
  have A:Continuous half:=by unfold half;fun_prop
  have B:Continuous (fun z:ℂ=>1-fugacity z):=by unfold fugacity;fun_prop
  exact A.continuousAt.div (g:=fun z:ℂ=>1-fugacity z) B.continuousAt (by dsimp;rw [f_delta];norm_num [Complex.ext_iff])
theorem tilt_smooth (n:Fl→ℤ):ContinuousAt (fun ε:ℝ=>four 0 n (tilt ε) 0 0) 0:=by
  simp only [zero_omega,matter,factor,zero_add,neg_zero]
  have H (p:ℤ) (j:Fl):ContinuousAt (fun ε:ℝ=>weight (tilt ε j)^p) 0:=by
    have S:tilt 0 j=delta:=by fin_cases j <;>simp [tilt,flavors]
    have C:Continuous (fun ε:ℝ=>tilt ε j):=by fin_cases j <;>simp [tilt,flavors] <;>fun_prop
    have W:ContinuousAt weight (tilt 0 j):=S.symm ▸ cont_weight
    have D:ContinuousAt (fun ε:ℝ=>weight (tilt ε j)) 0:=ContinuousAt.comp (f:=fun ε:ℝ=>tilt ε j) (g:=weight) W C.continuousAt
    exact D.zpow₀ _ (Or.inl (by simpa [S] using sym_weight_ne))
  exact (((H _ _).mul (H _ _)).mul (H _ _)).mul (H _ _)
theorem regulated_level_one {n:Fl→ℤ} (tw:twist n) (D:ℕ→Finset ℤ) (hD:∀M,0∈D M):
    (∀ε:ℝ,∀h:0<ε,
      Tendsto (fun M=>rawProject 1 M 0 (D M) (fun d=>hol d tw (no_tilt_poles n h))) atTop
        (𝓝 (four 0 n (tilt ε) 0 0))) ∧
    Tendsto (fun ε:ℝ=>four 0 n (tilt ε) 0 0) (𝓝[>] 0) (𝓝 (-(1/2:ℂ))):=by
  constructor
  · intro ε h;simpa [angle] using level_one 0 tw (no_tilt_poles n h) D hD
  · rw [←sym_four tw];exact (tilt_smooth n).continuousWithinAt

def value (k:ℕ) (z:ℂ):ℂ:=k*z^k/(1-z^k)^2
def wall (k:ℕ) (z:ℂ):ℂ:=1-z^k
theorem analytic_wall (k:ℕ) (z:ℂ):AnalyticAt ℂ (wall k) z:=by unfold wall;fun_prop
theorem wall_deriv (k:ℕ) (z:ℂ):HasDerivAt (wall k) (-(k:ℂ)*z^(k-1)) z:=by
  convert (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).pow k) using 1 <;>first | rfl | (simp <;>ring)
theorem wall_order (k:ℕ) [NeZero k] {z:ℂ} (h:z^k=1):meromorphicOrderAt (wall k) z=1:=by
  have nz:z≠0:=by intro u;rw [u,zero_pow (NeZero.ne k)] at h;exact zero_ne_one h
  have H:wall k z=0:=by simp [wall,h]
  have A:=analytic_wall k z
  rw [A.meromorphicOrderAt_eq,A.analyticOrderAt_eq_one_of_zero_deriv_ne_zero H (by rw [(wall_deriv k z).deriv];exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne k))) (pow_ne_zero _ nz))];rfl
theorem pole_order (k:ℕ) [NeZero k] {z:ℂ} (h:z^k=1):meromorphicOrderAt (value k) z=(-2:ℤ):=by
  let n:=fun v:ℂ=>(k:ℂ)*v^k
  have A:AnalyticAt ℂ n z:=by dsimp [n];fun_prop
  have nz:n z≠0:=by simp [n,h,NeZero.ne k]
  have ne:meromorphicOrderAt n z=0:=by rw [A.meromorphicOrderAt_eq,analyticOrderAt_eq_zero.mpr (Or.inr nz)];rfl
  change meromorphicOrderAt (n*(wall k)^(-2:ℤ)) z=_
  rw [meromorphicOrderAt_mul A.meromorphicAt ((analytic_wall k z).meromorphicAt.zpow _),ne,meromorphicOrderAt_zpow (analytic_wall k z).meromorphicAt,wall_order k h];norm_num
theorem residue_coefficient (k:ℕ) [NeZero k] {z:ℂ} (h:z^k=1):
    Tendsto (fun v:ℂ=>(v-z)^2*value k v) (𝓝[≠] z) (𝓝 (z^2/k)):=by
  have nz:z≠0:=by intro u;rw [u,zero_pow (NeZero.ne k)] at h;exact zero_ne_one h
  have nk:(k:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne k)
  have H:wall k z=0:=by simp [wall,h]
  have T:Tendsto (fun v:ℂ=>wall k v/(v-z)) (𝓝[≠] z) (𝓝 (-(k:ℂ)*z^(k-1))):=by
    simpa only [slope_fun_def_field,H,sub_zero] using (wall_deriv k z).tendsto_slope
  have C:Tendsto (fun v:ℂ=>(k:ℂ)*v^k) (𝓝[≠] z) (𝓝 ((k:ℂ)*z^k)):=(continuous_const.mul (continuous_id.pow k)).continuousAt.continuousWithinAt
  have E:z*z^(k-1)=1:=by rw [←pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne k)),h]
  have D:=C.div (T.pow 2) (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr nk) (pow_ne_zero _ nz)))
  have V:((k:ℂ)*z^k)/(-(k:ℂ)*z^(k-1))^2=z^2/k:=by
    rw [h];apply (div_eq_div_iff (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr nk) (pow_ne_zero _ nz))) nk).2
    linear_combination -(k:ℂ)^2*(z*z^(k-1)+1)*E
  rw [V] at D
  apply D.congr;intro v
  change ((k:ℂ)*v^k)/((1-v^k)/(v-z))^2=(v-z)^2*((k:ℂ)*v^k/(1-v^k)^2)
  rw [div_pow,div_div_eq_mul_div];ring
theorem tilt_fug (ε:ℝ):combined 0 (delta+I*(ε:ℂ))=I*(Real.exp (-ε):ℝ):=by
  rw [combined,f_add,f_delta];simp only [angle,Complex.ofReal_zero,mul_zero,fugacity,Complex.exp_zero,one_mul]
  rw [←mul_assoc,I_mul_I,neg_one_mul,Complex.ofReal_exp,Complex.ofReal_neg]
theorem small_tilt {ε:ℝ} (h:0<ε):‖combined 0 (delta+I*(ε:ℂ))‖<1:=by
  rw [tilt_fug,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff];linarith
def ztilt (ε:ℝ):ℂ:=combined 0 (delta+I*(ε:ℂ))
theorem cont_ztilt:Continuous ztilt:=by
  have F:ztilt=fun ε:ℝ=>I*(Real.exp (-ε):ℝ):=funext tilt_fug
  rw [F];fun_prop
theorem ztilt_zero:ztilt 0=I:=by unfold ztilt;rw [tilt_fug];simp
theorem sector_level (k:ℕ) [NeZero k] (D:ℕ→Finset ℤ) (hD:∀M,0∈D M) {ε:ℝ} (h:0<ε):
    Tendsto (fun M=>rawProject k M 0 (D M) (fun d=>hol d flux_ok (no_tilt_poles flux h))) atTop (𝓝 (value k (ztilt ε))):=by
  have E:‖(ztilt ε)^k‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (small_tilt h) (NeZero.ne k)
  have ne:(ztilt ε)^k≠1:=by intro H;rw [H,norm_one] at E;exact lt_irrefl _ E
  exact equal_index k 0 (no_tilt_poles flux h) ne D hD
theorem regular_value (k:ℕ) [NeZero k] (h:¬4∣k):
    Tendsto (fun ε:ℝ=>value k (ztilt ε)) (𝓝[>] 0) (𝓝 (k*I^k/(1-I^k)^2)):=by
  have nz:1-I^k≠0:=fun e=>h ((Complex.isPrimitiveRoot_I.pow_eq_one_iff_dvd k).1 (sub_eq_zero.mp e).symm)
  have V:ContinuousAt (value k) I:=by
    have A:Continuous (fun z:ℂ=>(k:ℂ)*z^k):=by fun_prop
    have B:Continuous (fun z:ℂ=>(1-z^k)^2):=by fun_prop
    exact A.continuousAt.div (g:=fun z:ℂ=>(1-z^k)^2) B.continuousAt (pow_ne_zero _ nz)
  rw [←ztilt_zero] at V
  change Tendsto (value k ∘ ztilt) _ (𝓝 (value k I));rw [←ztilt_zero]
  exact (ContinuousAt.comp (f:=ztilt) (g:=value k) V cont_ztilt.continuousAt).continuousWithinAt
theorem exceptional (k:ℕ) [NeZero k] (h:4∣k):
    meromorphicOrderAt (value k) I=(-2:ℤ) ∧
    Tendsto (fun v:ℂ=>(v-I)^2*value k v) (𝓝[≠] I) (𝓝 (-1/(k:ℂ))):=by
  have H: I^k=1:=(Complex.isPrimitiveRoot_I.pow_eq_one_iff_dvd k).2 h
  exact ⟨pole_order k H,by simpa only [I_sq] using residue_coefficient k H⟩
end AdS4CFT3.RankOneTwistedBoundary
#print axioms AdS4CFT3.RankOneTwistedBoundary.regulated_level_one
#print axioms AdS4CFT3.RankOneTwistedBoundary.pole_order
#print axioms AdS4CFT3.RankOneTwistedBoundary.residue_coefficient
