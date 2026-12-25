import AdS4CFT3.HydroElectricRNAllMomentumCrossing
import AdS4CFT3.HydroNonlinearRNPolarizedKernel

/-!
# A common ultraviolet window for every real planar source polarization

Separate asymptotic positivity for each source does not give one uniform
frequency threshold. Here the high-frequency entry limits and the strict
low-dimensional determinant margin give *simultaneous* positivity of the
whole finite-bias spectral difference on the same window.
-/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand

def densityTail (β α b : ℝ) := ((stateDensity β b)^2-(stateDensity β α)^2)/(4*β)

theorem positive_tail_scale {β α b : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) : 0<densityTail β α b := by
  obtain ⟨p,h⟩:=positive_density_pair bp ap lt
  apply div_pos _ (by positivity); exact sub_pos.mpr (sq_lt_sq' (by linarith) h)

theorem uv_entries {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (bt : 0<b) (kn : K≠0) :
    let F:=difference β α b K; let H:=densityTail β α b
    Tendsto (fun ω:ℝ=>ω^4*F metric metric ω) atTop (𝓝 (H*K^4)) ∧
    Tendsto (fun ω:ℝ=>ω^4*F metric electricSource ω) atTop (𝓝 0) ∧
    Tendsto (fun ω:ℝ=>ω^4*F electricSource electricSource ω) atTop (𝓝 (H*K^2)) := by
  dsimp only; refine ⟨?_,?_,?_⟩
  · convert ultraviolet_bias_coefficient bp ap bt kn metric metric using 2 <;>
      simp [physicalContinuum,metric,densityTail] <;> ring
  · simpa [physicalContinuum,metric,electricSource] using ultraviolet_bias_coefficient bp ap bt kn metric electricSource
  · convert ultraviolet_bias_coefficient bp ap bt kn electricSource electricSource using 2 <;>
      simp [physicalContinuum,electricSource,densityTail] <;> ring

/-- Positivity at all high frequencies of the determinant itself,
which vanishes to order eight before frequency renormalization. -/
theorem quartic_determinant_limit {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (bt : 0<b) (kn : K≠0) :
    let F:=difference β α b K; let H:=densityTail β α b
    Tendsto (fun ω:ℝ=>ω^8*(F metric metric ω*F electricSource electricSource ω-(F metric electricSource ω)^2))
      atTop (𝓝 (H^2*K^6)) := by
  obtain ⟨A,B,C⟩:=uv_entries bp ap bt kn
  have d:=(A.mul C).sub (B.pow 2)
  dsimp only; convert d using 2 <;> ring

theorem quadratic_positive {A B C x y : ℝ} (ap : 0<A) (det : 0<A*C-B^2) (xy : x≠0 ∨ y≠0) :
    0<x^2*A+2*x*y*B+y^2*C := by
  apply pos_of_mul_pos_right (a:=A) _ ap.le
  have e:A*(x^2*A+2*x*y*B+y^2*C)=(A*x+B*y)^2+(A*C-B^2)*y^2 := by ring
  rw [e]; by_cases yn:y=0
  · rw [yn]; simp only [mul_zero,add_zero,zero_pow (by decide : 2≠0)]
    exact sq_pos_of_ne_zero (mul_ne_zero ap.ne' (xy.resolve_right (not_not_intro yn)))
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos det (sq_pos_of_ne_zero yn))

theorem uniform_pair_cone {A B C : ℝ→ℝ} {d : ℝ} (dp : 0<d)
    (first : ∃R>0,∀ω:ℝ,R≤ω → 0<A ω)
    (limit : Tendsto (fun ω:ℝ=>ω^8*(A ω*C ω-(B ω)^2)) atTop (𝓝 d)) :
    ∃Ω>0,∀ω≥Ω,∀x y:ℝ,x≠0 ∨ y≠0 → 0<x^2*A ω+2*x*y*B ω+y^2*C ω := by
  obtain ⟨R,p,H⟩:=first
  obtain ⟨S,hs⟩:=eventually_atTop.mp ((tendsto_order.mp limit).1 0 dp)
  refine ⟨max R S,p.trans_le (le_max_left ..),?_⟩; intro ω h x y un
  have rr:R≤ω := (le_max_left _ _).trans h;have ss:S≤ω := (le_max_right _ _).trans h
  have dd:0<A ω*C ω-(B ω)^2 := pos_of_mul_pos_right (hs ω ss) (pow_nonneg (p.le.trans rr) 8)
  exact quadratic_positive (H ω rr) dd un

/-- The same Ω works even if the experimental source direction is
chosen after the frequency, or made frequency-dependent. -/
theorem common_polarization_window {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    ∃Ω>0,∀ω≥Ω,∀u:Source,u≠0 → 0<difference β α b K u u ω := by
  let F:=difference β α b K
  have mn : metric≠0 := by intro e; have q:=congrArg Prod.fst e; norm_num [metric] at q
  have dp:0<(densityTail β α b)^2*K^6 := mul_pos (sq_pos_of_pos (positive_tail_scale bp ap lt))
    (by rw [show (6:ℕ)=2*3 by decide,pow_mul]; exact pow_pos (sq_pos_of_ne_zero kn) 3)
  obtain ⟨Ω,p,h⟩:=uniform_pair_cone (A:=F metric metric) (B:=F metric electricSource) (C:=F electricSource electricSource) dp
    (high_frequency_gain (u:=metric) bp ap lt kn mn) (quartic_determinant_limit bp ap (ap.trans lt) kn)
  refine ⟨Ω,p,?_⟩;intro ω hw u un
  have nn:u.1≠0 ∨ u.2≠0 := by by_contra! both; exact un (Prod.ext both.1 both.2)
  rw [quadratic_difference β α b K ω u];exact h ω hw u.1 u.2 nn

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
