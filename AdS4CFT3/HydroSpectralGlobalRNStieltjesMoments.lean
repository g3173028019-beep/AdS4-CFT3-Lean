import AdS4CFT3.HydroSpectralGlobalRNEuclideanPositive
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Every Euclidean derivative is an absolute moment of the real spectrum

The measured variable here is t=x². The compact-frequency domination
is proved before differentiating under the integral: the ultraviolet
input is exactly the finite static spectral budget, not finiteness of
the unweighted thermal mass or of its positive-power moments.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

def momentWeight (n : ℕ) (t ω : ℝ) := ω^2*((t+ω^2)⁻¹)^(n+1)

def stieltjesMoment (S : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  (1/Real.pi)*∫ω:ℝ,momentWeight n t ω*S ω

theorem momentWeight_nonnegative (n : ℕ) {t : ℝ} (p : 0<t) (ω : ℝ) :
    0≤momentWeight n t ω := by unfold momentWeight; positivity

theorem momentWeight_positive (n : ℕ) {t ω : ℝ} (p : 0<t) (hn : ω≠0) :
    0<momentWeight n t ω := mul_pos (sq_pos_of_ne_zero hn) (pow_pos (inv_pos.mpr (add_pos_of_pos_of_nonneg p (sq_nonneg _))) _)

theorem momentWeight_bound (n : ℕ) {b t : ℝ} (bp : 0<b) (bt : b≤t) (ω : ℝ) :
    ‖momentWeight n t ω‖≤(b⁻¹)^n := by
  have tp:=bp.trans_le bt
  have dp:=add_pos_of_pos_of_nonneg tp (sq_nonneg ω)
  have h₁ : ω^2*(t+ω^2)⁻¹≤1 := by rw [←div_eq_mul_inv,div_le_one dp]; linarith
  have h₂ := pow_le_pow_left₀ (inv_pos.mpr dp).le (inv_anti₀ bp (bt.trans (le_add_of_nonneg_right (sq_nonneg ω)))) n
  rw [Real.norm_of_nonneg (momentWeight_nonnegative n tp ω),momentWeight,pow_succ]
  calc ω^2*(((t+ω^2)⁻¹)^n*(t+ω^2)⁻¹)=(ω^2*(t+ω^2)⁻¹)*((t+ω^2)⁻¹)^n := by ring
       _≤1*(b⁻¹)^n := mul_le_mul h₁ h₂ (by positivity) zero_le_one
       _=_ := one_mul _

theorem momentWeight_continuous (n : ℕ) {t : ℝ} (p : 0<t) :
    Continuous (momentWeight n t) :=
  (continuous_id.pow 2).mul (((continuous_const.add (continuous_id.pow 2)).inv₀
    (fun ω=>(add_pos_of_pos_of_nonneg p (sq_nonneg ω)).ne')).pow (n+1))

theorem moment_integrable {S : ℝ → ℝ} (I : Integrable S) (n : ℕ) {t : ℝ} (p : 0<t) :
    Integrable (fun ω:ℝ=>momentWeight n t ω*S ω) :=
  I.bdd_mul (momentWeight_continuous n p).aestronglyMeasurable (ae_of_all _ (momentWeight_bound n p le_rfl))

theorem momentWeight_deriv (n : ℕ) {t : ℝ} (tp : 0<t) (ω : ℝ) :
    HasDerivAt (fun y=>momentWeight n y ω) (-((n:ℝ)+1)*momentWeight (n+1) t ω) t := by
  have d:=((hasDerivAt_id' t).add_const (ω^2)).inv (add_pos_of_pos_of_nonneg tp (sq_nonneg ω)).ne'
  apply (((d.pow (n+1))).const_mul (ω^2)).congr_deriv
  unfold momentWeight
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ,div_eq_mul_inv,one_mul,neg_mul,
    Pi.inv_apply, inv_pow, pow_zero,one_mul, mul_inv_rev]
  ring

theorem moment_deriv {S : ℝ → ℝ} (I : Integrable S) (n : ℕ) {t : ℝ} (tp : 0<t) :
    HasDerivAt (stieltjesMoment S n) (-((n:ℝ)+1)*stieltjesMoment S (n+1) t) t := by
  let F:=fun y ω:ℝ=>momentWeight n y ω*S ω
  let V:=fun y ω:ℝ=>-((n:ℝ)+1)*(momentWeight (n+1) y ω*S ω)
  let b:=t/2
  have bp:0<b := half_pos tp
  have lt:b<t := half_lt_self tp
  let C:=((n:ℝ)+1)*(b⁻¹)^(n+1)
  have h:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=V) (μ:=volume)
    (bound:=fun ω:ℝ=>C*‖S ω‖) (s:=Ioi b) (x₀:=t)
    (Ioi_mem_nhds lt)
    (show ∀ᶠ y in 𝓝 t,AEStronglyMeasurable (F y) volume from
      (eventually_gt_nhds tp).mono fun y yp=>(moment_integrable I n yp).aestronglyMeasurable)
    (moment_integrable I n tp)
    ((moment_integrable I (n+1) tp).aestronglyMeasurable.const_mul (-((n:ℝ)+1)))
    (by
      apply ae_of_all; intro ω y hy
      have bnd:=momentWeight_bound (n+1) bp (le_of_lt hy) ω
      unfold V C; rw [norm_mul,norm_neg,norm_mul,Real.norm_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bnd (norm_nonneg _)) (by positivity))
    (I.norm.const_mul C) (by
      apply ae_of_all; intro ω y hy
      exact ((momentWeight_deriv n (bp.trans hy) ω).mul_const (S ω)).congr_deriv (by unfold V; ring))
  apply (h.2.const_mul (1/Real.pi)).congr_deriv
  unfold V stieltjesMoment
  rw [integral_const_mul]; ring

theorem moment_strict {a ν q t : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (tp : 0<t) (v : Source) (nz : v≠0) (n : ℕ) : 0<stieltjesMoment (staticSpectrum ha ν v v q) n t := by
  apply mul_pos (one_div_pos.mpr Real.pi_pos)
  apply positive_integral (moment_integrable (physical_dispersion ap ha qn vn v v).1 n tp)
  filter_upwards [spectral_strict_ae ap ha qn vn v nz,volume.ae_ne (0:ℝ)] with ω h e
  exact mul_pos (momentWeight_positive n tp e) h

theorem euclidean_moment_zero {a ν q t : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (tp : 0<t) (u v : Source) :
    euclidean ha ν u v q (Real.sqrt t)=stieltjesMoment (staticSpectrum ha ν u v q) 0 t := by
  have E:=congrArg Complex.re (positive_frequency_formula ap ha qn vn (Real.sqrt_pos.mpr tp) u v).2
  rw [Complex.ofReal_re] at E; unfold euclidean stieltjesMoment; rw [E]
  congr 1; apply integral_congr_ae; apply ae_of_all; intro ω
  unfold momentWeight screen; rw [Real.sq_sqrt tp.le]; ring

theorem all_derivatives {a ν q t : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (tp : 0<t) (u v : Source) (n : ℕ) :
    iteratedDeriv n (fun τ:ℝ=>euclidean ha ν u v q (Real.sqrt τ)) t=
      (-1:ℝ)^n*(n.factorial:ℝ)*stieltjesMoment (staticSpectrum ha ν u v q) n t := by
  induction n generalizing t with
  | zero => rw [iteratedDeriv_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,one_mul]; exact euclidean_moment_zero ap ha qn vn tp u v
  | succ n ih =>
    have ev : iteratedDeriv n (fun τ:ℝ=>euclidean ha ν u v q (Real.sqrt τ)) =ᶠ[𝓝 t]
        fun y:ℝ=>(-1:ℝ)^n*(n.factorial:ℝ)*stieltjesMoment (staticSpectrum ha ν u v q) n y :=
      (eventually_gt_nhds tp).mono fun y p=>ih p
    rw [iteratedDeriv_succ,ev.deriv_eq,((moment_deriv (S:=staticSpectrum ha ν u v q) (physical_dispersion ap ha qn vn u v).1 n tp).const_mul
      ((-1:ℝ)^n*(n.factorial:ℝ))).deriv,Nat.factorial_succ,pow_succ]
    push_cast; ring

/-- Strict complete monotonicity for any nonzero diagonal physical
detector in squared Euclidean frequency. -/
theorem completely_monotone {a ν q t : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (tp : 0<t) (v : Source) (nz : v≠0) (n : ℕ) :
    0<(-1:ℝ)^n*iteratedDeriv n (fun τ:ℝ=>euclidean ha ν v v q (Real.sqrt τ)) t := by
  rw [all_derivatives ap ha qn vn tp]
  have h:(-1:ℝ)^n*((-1:ℝ)^n)=1 := by rw [←mul_pow]; norm_num
  have p:=moment_strict ap ha qn vn tp v nz n
  calc 0 < (n.factorial:ℝ)*stieltjesMoment (staticSpectrum ha ν v v q) n t :=
          mul_pos (Nat.cast_pos.mpr n.factorial_pos) p
       _ = _ := by linear_combination (norm:=ring) -((n.factorial:ℝ)*stieltjesMoment (staticSpectrum ha ν v v q) n t)*h

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
