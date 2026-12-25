import AdS4CFT3.DistantDiskFLMScalarHypergeometricSeries
import AdS4CFT3.DistantDiskFLMScalarCoefficientLimit

/-!
# Exact conformal scalar cross-checks at Δ=1 and Δ=2

These are the two conformally coupled m²L²=-2 boundary conditions.
In both cases the hypergeometric power series is geometric to all
orders, not just at leading large distance. The two invariant
branches differ by the actual factor ξ rather than by normalization.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

theorem unit_step_one (n : ℕ) : step 1 0 n=1 := by
  unfold step hyperA hyperB hyperC
  push_cast;norm_num
  have N:(0:ℝ)<1+n:=by positivity
  have H:(0:ℝ)<(1:ℝ)/2+n:=by positivity
  field_simp [N.ne',H.ne'] <;> try ring
  all_goals constructor <;> linarith only [N,H]

theorem unit_step_two (n : ℕ) : step 2 0 n=1 := by
  unfold step hyperA hyperB hyperC
  push_cast;norm_num
  have N:(0:ℝ)<1+n:=by positivity
  have H:(0:ℝ)<(3:ℝ)/2+n:=by positivity
  field_simp [N.ne',H.ne'] <;> try ring
  all_goals constructor <;> linarith only [N,H]

theorem unit_coefficients {d : ℝ} (D : d=1 ∨ d=2) (n : ℕ) :
    coefficient d n=1 := by
  have H : ∀n,step d 0 n=1 := by
    rcases D with rfl|rfl
    · exact unit_step_one
    · exact unit_step_two
  induction n with
  | zero=>rfl
  | succ n N=>rw [coefficient,H,N,mul_one]

theorem conformal_series {d w : ℝ} (D : d=1 ∨ d=2) (P : 0≤w) (W : w<1) :
    hyperSeries d 0 w=(1-w)⁻¹ := by
  unfold hyperSeries
  simpa only [seriesJet,unit_coefficients D,one_mul] using tsum_geometric_of_lt_one P W

theorem conformal_pole_amplitude {d : ℝ} (D : d=1 ∨ d=2) :
    poleAmplitude d=1 := by
  have X:1/2<d:=by rcases D with rfl|rfl <;>norm_num
  have H:=coefficient_limit X
  have C:Tendsto (coefficient d) atTop (𝓝 1) := by
    exact (tendsto_const_nhds (x:=(1:ℝ))).congr (fun n=>(unit_coefficients D n).symm)
  exact tendsto_nhds_unique H C

theorem geometric_weight_sum {w : ℝ} (P : 0≤w) (W : w<1) :
    HasSum (fun n:ℕ=>((n:ℝ)+1)*w^n) ((1-w)⁻¹^2) := by
  have X:|w|<1:=by rwa [abs_of_nonneg P]
  have J:=hyper_derivative (d:=1) (by norm_num) 0 X
  have P0 : (0:ℝ)<1-w:=sub_pos.mpr W
  have E : ∀v:ℝ, |v|<1 → hyperSeries 1 0 v=(1-v)⁻¹ := by
    intro v V
    unfold hyperSeries
    simp only [seriesJet,unit_coefficients (Or.inl (rfl : (1:ℝ)=1)),one_mul]
    exact tsum_geometric_of_norm_lt_one (by simpa only [Real.norm_eq_abs] using V)
  have F : HasDerivAt (fun v:ℝ=>(1-v)⁻¹) ((1-w)⁻¹^2) w := by
    apply (((hasDerivAt_id' w).const_sub 1).inv P0.ne').congr_deriv
    field_simp [P0.ne'] <;>ring
  have G:=J.congr_of_eventuallyEq (by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds X] with v V
    exact (E v V).symm)
  have eqn:=G.unique F
  have S:HasSum (fun n:ℕ=>seriesJet 1 1 n*w^n) (hyperSeries 1 1 w) :=
    (series_summable (d:=1) (by norm_num) 1 X).hasSum
  rw [eqn] at S
  simpa only [seriesJet,unit_coefficients (Or.inl (rfl : (1:ℝ)=1)),Nat.cast_add,Nat.cast_one,mul_one] using S

#print axioms geometric_weight_sum
end AdS4CFT3.DistantDiskFLM.ScalarGreen
