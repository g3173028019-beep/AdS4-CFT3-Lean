import AdS4CFT3.BallRank
import AdS4CFT3.BallBoost
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Prod

/-! # Normalizability and operational faithfulness on the real ball
The standard spherical integration density for each finite compact-energy
wave is integrable over all angles and the full radial interval if Δ>1/2.
Distinct formal polynomial states differ as functions at actual real
interior points, not only as algebraic coefficient families. -/
namespace AdS4CFT3.BallNorm
open MvPolynomial CartesianHarmonics BallBoost BallPBW BallRank GlobalSpectrum MeasureTheory Set
open scoped BigOperators Polynomial
noncomputable section

/-- A Cartesian polynomial is bounded on the closed real unit cube. -/
theorem polynomial_bound (p : CPoly) :
    ∃ b : ℝ,0≤b ∧ ∀ y : Y,(∀ i,|y i|≤1) → ‖atY p y‖≤b := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨‖c‖,norm_nonneg _,fun y _=>by simp [atY]⟩
  | add p q hp hq =>
    obtain ⟨b,hb,h⟩ := hp; obtain ⟨c,hc,h'⟩ := hq
    exact ⟨b+c,by positivity,fun y hy=>by rw [atY,map_add]; exact (norm_add_le _ _).trans (add_le_add (h y hy) (h' y hy))⟩
  | mul_X p i hp =>
    obtain ⟨b,hb,h⟩ := hp
    refine ⟨b,hb,fun y hy=>?_⟩
    change ‖eval (fun j=>(y j:ℂ)) (p*X i)‖≤b
    rw [map_mul,eval_X,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hy i)).trans (h y hy)

/-- The clamp only extends the integrand outside the integration interval;
on 0≤x≤1, the factor is the physical sinρ=√x. -/
def shellPoint (u : ℝ×(ℝ×ℝ)) (j : Fin 3) : ℝ :=
  min 1 (Real.sqrt u.1)*![Real.sin u.2.1*Real.cos u.2.2,Real.sin u.2.1*Real.sin u.2.2,Real.cos u.2.1] j

theorem shellPoint_bound (u : ℝ×(ℝ×ℝ)) (j : Fin 3) : |shellPoint u j|≤1 := by
  have h : |min 1 (Real.sqrt u.1)|≤1 := by rw [abs_of_nonneg (le_min (by norm_num) (Real.sqrt_nonneg _))];exact min_le_left _ _
  unfold shellPoint; rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans
  rw [one_mul]
  fin_cases j
  · change |Real.sin u.2.1*Real.cos u.2.2|≤1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_sin_le_one _)
  · change |Real.sin u.2.1*Real.sin u.2.2|≤1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (Real.abs_sin_le_one _)
  · exact Real.abs_cos_le_one _

def radialMeasure : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
def angularBox : Measure (ℝ×ℝ) :=
  (volume.restrict (Icc (0:ℝ) Real.pi)).prod (volume.restrict (Icc (0:ℝ) (2*Real.pi)))

def density (Δ : ℝ) (p : CPoly) (u : ℝ×(ℝ×ℝ)) :=
  normWeight Δ 0 1 u.1*(Real.sin u.2.1*‖atY p (shellPoint u)‖^2)

/-- Full absolute radial-angular KG norm density, in the standard angular
coordinates and x=sin²ρ. -/
theorem KG_norm_integrable {Δ : ℝ} (hΔ : 1/2<Δ) (p : CPoly) :
    Integrable (density Δ p) (radialMeasure.prod angularBox) := by
  let f := fun u : ℝ×(ℝ×ℝ) => Real.sin u.2.1*‖atY p (shellPoint u)‖^2
  have hf : Continuous f := by
    have he : Continuous (fun u : ℝ×(ℝ×ℝ) => atY p (shellPoint u)) := by
      apply p.continuous_eval.comp
      apply continuous_pi; intro j
      fin_cases j <;> simp [shellPoint] <;> fun_prop
    exact (Real.continuous_sin.comp continuous_snd.fst).mul (he.norm.pow 2)
  obtain ⟨b,hb,h⟩ := polynomial_bound p
  have hbd (u : ℝ×(ℝ×ℝ)) : ‖f u‖≤b^2 := by
    simp only [f,norm_mul,Real.norm_eq_abs,abs_pow,abs_of_nonneg (norm_nonneg _)]
    exact (mul_le_of_le_one_left (sq_nonneg _) (Real.abs_sin_le_one _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (h _ (shellPoint_bound u)) 2)
  have hr : Integrable (normWeight Δ 0 1) radialMeasure :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (mode_radial_normalizable Δ 0 1 hΔ)
  let : IsFiniteMeasure angularBox := by unfold angularBox;infer_instance
  have ha : Integrable (fun _ : ℝ×ℝ => (1:ℝ)) angularBox := integrable_const _
  have hw := (hr.mul_prod ha).mul_bdd hf.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
  change Integrable (fun u : ℝ×(ℝ×ℝ) => normWeight Δ 0 1 u.1*f u) _
  simpa only [mul_one] using hw

/-- Polynomial identity on a small cubic patch lying strictly inside
the physical ball, using independently variable real coordinates. -/
theorem zero_on_ball {p : CPoly} (h : ∀ y:Y,normSq y<1 → atY p y=0) : p=0 := by
  let S : Set ℂ := (fun r:ℝ=>(r:ℂ)) '' Ioo (0:ℝ) (1/4)
  have hS : S.Infinite := (Set.Ioo_infinite (by norm_num : (0:ℝ)<1/4)).image (Complex.ofReal_injective.injOn)
  apply MvPolynomial.funext_set (fun _=>S) (fun _=>hS)
  intro y hy
  choose r hr her using fun i => hy i (Set.mem_univ i)
  have hball : normSq r<1 := by
    have ht (i : Fin 3) : (r i)^2<(1/4:ℝ)^2 := by
      exact pow_lt_pow_left₀ (hr i).2 (hr i).1.le (by decide)
    simp only [normSq,Fin.sum_univ_three]
    linarith [ht 0,ht 1,ht 2]
  have he : y=fun i=>(r i:ℂ) := funext fun i=>(her i).symm
  rw [he]; simpa [atY] using h r hball

theorem mode_faithful (Δ k : ℝ) (p q : CPoly)
    (he : ∀ y:Y,normSq y<1 → mode Δ k p 0 y=mode Δ k q 0 y) : p=q := by
  apply sub_eq_zero.mp; apply zero_on_ball
  intro y hy
  have h := he y hy
  have hw : (1-normSq y)^(Δ/2)≠0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  simp only [mode,GlobalWave.phase,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul] at h
  have hW : (((1-normSq y)^(Δ/2):ℝ):ℂ)≠0 := by exact_mod_cast hw
  have ham := mul_left_cancel₀ hW h
  simpa [atY] using sub_eq_zero.mpr ham

/-- Faithfulness now tested by ordinary real interior spacetime values:
if all physical grade modes agree at just t=0 throughout the ball,
the original PBW polynomial sources were equal. -/
theorem physical_embed_injective {Δ : ℝ} (hΔ : 0<Δ) {p q : CPoly}
    (h : ∀ (n:ℤ) (y:Y),normSq y<1 → mode Δ (n:ℝ) (embed (Δ:ℂ) p n) 0 y=
      mode Δ (n:ℝ) (embed (Δ:ℂ) q n) 0 y) : p=q := by
  apply embed_injective hΔ
  funext n; exact mode_faithful Δ n _ _ (h n)


/-- On the actual open radial interval, the chart is unclamped and
the integrable expression equals tan²ρ dρ/dx times the actual squared
physical spacetime mode and the ordinary spherical-area Jacobian. -/
theorem density_from_physical (Δ k x θ φ : ℝ) (p : CPoly) (hx : 0<x) (h1 : x<1) :
    density Δ p (x,θ,φ)=
      (x/(1-x))/(2*x^(1/2:ℝ)*(1-x)^(1/2:ℝ))*Real.sin θ*
        ‖mode Δ k p 0 (shellPoint (x,θ,φ))‖^2 := by
  have hmin : min 1 (Real.sqrt x)=Real.sqrt x := min_eq_right (by rw [Real.sqrt_le_one]; exact h1.le)
  have hS : normSq (shellPoint (x,θ,φ))=x := by
    simp [normSq,shellPoint,Fin.sum_univ_three,hmin,mul_pow]
    have ht := Real.sin_sq_add_cos_sq θ
    have hf := Real.sin_sq_add_cos_sq φ
    nlinarith [Real.sq_sqrt hx.le,congrArg (fun r:ℝ=>x*Real.sin θ^2*r) hf,
      congrArg (fun r:ℝ=>x*r) ht]
  have hw := normWeight_from_jacobian Δ 0 (1:Polynomial ℝ) hx h1
  simp only [prefactor,Nat.cast_zero,zero_div,Real.rpow_zero,one_mul,Polynomial.eval_one,mul_one] at hw
  have hp : 0≤(1-x)^(Δ/2) := (Real.rpow_pos_of_pos (by linarith) _).le
  simp only [density,hw,mode,GlobalWave.phase,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,hS,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  ring

#print axioms density_from_physical

#print axioms KG_norm_integrable
#print axioms physical_embed_injective
end
end AdS4CFT3.BallNorm

