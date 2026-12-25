import AdS4CFT3.MellinKOneEulerOrthogonality
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
/-!
# Sharp endpoint of the *unsubtracted* odd-twist Lorentzian inversion

At the first excluded physical spin, polynomial growth of the genuine
incoming cut makes the positive Euler integrand nonintegrable. This
provides the converse to the integrability statements of the preceding
modules, not an assumption of Regge boundedness. After subtractions
or added contact data, low spins are a different problem.
-/
namespace AdS4CFT3.MellinKOneInversionRange
open Real MeasureTheory Set Finset
open MellinKOneEulerResolvent (euler unit_integrable)
open MellinOddKKHalfResolvent (unit ray)
open MellinOddKKHalfSpinProjection (polynomial shadow)
noncomputable section

def weight (n:ℕ) (t:ℝ):ℝ:=t^n*(1-t)^n
def betaN (n:ℕ):ℝ:=∫t,weight n t ∂unit

theorem weight_pos (n:ℕ) {t:ℝ} (ht:t∈Set.Ioo 0 1):0<weight n t:=by
  have h:0<t:=ht.1
  have e:0<1-t:=sub_pos.mpr ht.2
  unfold weight;positivity

theorem on_interval {f:ℝ→ℝ} (int:Integrable f unit)
    (pos:∀ t:ℝ,t∈Set.Ioo 0 1→0<f t):0<∫t,f t ∂unit:=by
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ int).2
  · have eq:Function.support f ∩ Set.Ioo 0 1=Set.Ioo 0 1:=by
      ext t
      constructor
      · exact fun h=>h.2
      · intro h;exact ⟨(pos t h).ne',h⟩
    simp [eq,Real.volume_Ioo]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (pos t ht).le

theorem beta_pos (n:ℕ):0<betaN n:=by
  exact on_interval (unit_integrable (by unfold weight;fun_prop)) (fun _ h=>weight_pos n h)

theorem kernel_int (n:ℕ) {x:ℝ} (pos:0<x):
    Integrable (fun t=>weight n t/(x+t)^(n+1)) unit:=by
  apply unit_integrable
  have nz:∀t∈Set.Icc (0:ℝ) 1,(x+t)^(n+1)≠0:=fun t ht=>pow_ne_zero _ (by linarith [ht.1])
  unfold weight;fun_prop (disch:=exact nz)

theorem euler_pos (n:ℕ) {x:ℝ} (pos:0<x):0<euler n x:=by
  apply on_interval (kernel_int n pos)
  intro t ht
  have T:0<t:=ht.1
  exact div_pos (weight_pos n ht) (by positivity)

/-- Uniform tail lower bound. Retaining the positive beta constant
avoids an unproved asymptotic exchange under the t integral. -/
theorem tail (n:ℕ) {x:ℝ} (hx:1≤x):betaN n/(2*x)^(n+1)≤euler n x:=by
  have X:0<x:=by linarith
  unfold betaN euler
  rw [←integral_div]
  apply integral_mono_ae ((unit_integrable (f:=weight n) (by unfold weight;fun_prop)).div_const _)
    (kernel_int n X)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have T:0<t:=ht.1
  have D:x+t≤2*x:=by linarith [ht.2]
  exact div_le_div_of_nonneg_left (weight_pos n ht).le (by positivity)
    (pow_le_pow_left₀ (by positivity) D _)

theorem monomial {d:ℕ} (q:Fin (d+1)→ℚ) (nn:∀ i,0≤q i) {x:ℝ} (hx:0≤x):
    (q (Fin.last d):ℝ)*x^d≤polynomial q x:=by
  unfold polynomial
  exact single_le_sum (f:=fun i:Fin (d+1)=>(q i:ℝ)*x^i.val)
    (fun i _=>mul_nonneg (by exact_mod_cast nn i) (pow_nonneg hx _)) (mem_univ (Fin.last d))

def angular {d:ℕ} (q:Fin d→ℚ) (n:ℕ) (x:ℝ):ℝ:=euler n x*(sqrt x*polynomial q x)

theorem no_lower_spin {n d:ℕ} (q:Fin (d+1)→ℚ) (low:n≤d)
    (nn:∀ i,0≤q i) (top:0<q (Fin.last d)) : ¬Integrable (angular q n) ray:=by
  let C:ℝ:=betaN n*(q (Fin.last d):ℝ)/2^(n+1)
  have T:0<(q (Fin.last d):ℝ):=by exact_mod_cast top
  have cp:0<C:=by dsimp [C];positivity [beta_pos n]
  have bound (x:ℝ) (hx:1<x): C/x ≤ angular q n x:=by
    have X:0<x:=by linarith
    have sq:1≤sqrt x:=by rw [Real.one_le_sqrt];exact hx.le
    have order:x^n≤x^d:=pow_le_pow_right₀ hx.le low
    have Q:(q (Fin.last d):ℝ)*x^n≤polynomial q x:=
      (mul_le_mul_of_nonneg_left order T.le).trans (monomial q nn X.le)
    have Qpos:0≤polynomial q x:=(mul_nonneg T.le (pow_nonneg X.le _)).trans Q
    have D:(q (Fin.last d):ℝ)*x^n≤sqrt x*polynomial q x:=
      Q.trans (le_mul_of_one_le_left Qpos sq)
    have E:=mul_le_mul (tail n hx.le) D (mul_nonneg T.le (pow_nonneg X.le _)) (euler_pos n X).le
    calc C/x=(betaN n/(2*x)^(n+1))*((q (Fin.last d):ℝ)*x^n):=by
          dsimp [C];rw [mul_pow,pow_succ x n];field_simp [X.ne'] <;> ring
         _≤angular q n x:=E
  intro H
  have localI:IntegrableOn (angular q n) (Set.Ioi 1):=
    (show IntegrableOn (angular q n) (Set.Ioi (0:ℝ)) volume from H).mono_set (Set.Ioi_subset_Ioi (show (0:ℝ)≤1 by norm_num))
  have I:IntegrableOn (fun x:ℝ=>C/x) (Set.Ioi 1):=by
    apply localI.mono' (measurable_const.div measurable_id).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have X:1<x:=hx
    change ‖C/x‖≤angular q n x
    rw [Real.norm_of_nonneg (by positivity:0≤C/x)]
    exact bound x X
  apply (not_integrableOn_Ioi_inv (a:=(1:ℝ)))
  have J:IntegrableOn (fun x:ℝ=>C⁻¹*(C/x)) (Set.Ioi (1:ℝ)) volume:=I.const_mul C⁻¹
  apply J.congr_fun _ measurableSet_Ioi
  intro x hx
  change C⁻¹*(C/x)=x⁻¹
  field_simp [cp.ne']

/-- For a nonnegative polynomial of known exact degree the large-x
obstruction and the constructive positive-half-power Fubini result
meet without a gap. -/
theorem sharp {n d:ℕ} (q:Fin (d+1)→ℚ) (nn:∀ i,0≤q i) (top:0<q (Fin.last d)):
    Integrable (angular q n) ray ↔ d+1≤n:=by
  constructor
  · intro H;by_contra h;exact no_lower_spin q (by omega) nn top H
  · intro h
    exact (MellinOddKKHalfSpinProjection.cut q h (MellinKOneEulerOrthogonality.actual_kernel n)).1
#print axioms sharp
end
end AdS4CFT3.MellinKOneInversionRange
