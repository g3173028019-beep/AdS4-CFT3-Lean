import AdS4CFT3.EinsteinCornerLegendreIntegral

/-!
# Convex supporting slopes for the full holographic corner function

The Hamiltonian first variation is used on the actual unique branch,
not just in a Taylor expansion. For any two positive turning parameters,
the finite-area secant is between the two endpoint momenta. This proves
monotonicity and gives the physical tangent without assuming that the
inverse angle chart is differentiable or that Ω′ never vanishes.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner.Hamilton

def tilted (q t : ℝ) := potential t-p t*q/2
def secant (u v : ℝ) := -2*(finitePart v⁻¹-finitePart u⁻¹)/(opening v-opening u)

theorem momentum_pos {u : ℝ} (h : 0<u) : 0<p u := by unfold p; positivity
theorem momentum_slope_pos (u : ℝ) : 0<pSlope u := by unfold pSlope; positivity
theorem opening_lt {u v : ℝ} (h : 0<u) (J : u<v) : opening v<opening u := by
  rw [←atlas_matches h,←atlas_matches (h.trans J)]; exact opening_strict h.le (h.trans J).le J

theorem opening_le {u v : ℝ} (h : 0<u) (J : u≤v) : opening v≤opening u := by
  rcases J.eq_or_lt with rfl|z
  · exact le_rfl
  · exact (opening_lt h z).le

theorem tilted_slope (q : ℝ) {t : ℝ} (h : 0<t) :
    HasDerivAt (tilted q) (pSlope t*(opening t-q)/2) t := by
  apply ((first_law_potential h).fun_sub (((momentum_slope t).mul_const q).div_const 2)).congr_deriv
  ring

theorem finite_support {u v : ℝ} (h : 0<u) (H : u≤v) :
    p u*(opening u-opening v)/2≤finitePart v⁻¹-finitePart u⁻¹ ∧
    finitePart v⁻¹-finitePart u⁻¹≤p v*(opening u-opening v)/2 := by
  have C (q : ℝ) : ContinuousOn (tilted q) (Icc u v) :=
    fun t T=>(tilted_slope q (h.trans_le T.1)).continuousAt.continuousWithinAt
  have D (q : ℝ) (t:ℝ) (T : t∈interior (Icc u v)) :=
    (tilted_slope q (h.trans_le (interior_subset T).1)).hasDerivWithinAt (s:=interior (Icc u v))
  have A : MonotoneOn (tilted (opening v)) (Icc u v) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun t=>pSlope t*(opening t-opening v)/2) (convex_Icc ..) (C _) (D _)
    intro t T; have y:=interior_subset T
    exact div_nonneg (mul_nonneg (momentum_slope_pos t).le (sub_nonneg.mpr (opening_le (h.trans_le y.1) y.2))) zero_le_two
  have B : AntitoneOn (tilted (opening u)) (Icc u v) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun t=>pSlope t*(opening t-opening u)/2) (convex_Icc ..) (C _) (D _)
    intro t T; have y:=interior_subset T
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (momentum_slope_pos t).le (sub_nonpos.mpr (opening_le h y.1))) zero_le_two
  have a:=A (left_mem_Icc.mpr H) (right_mem_Icc.mpr H) H
  have b:=B (left_mem_Icc.mpr H) (right_mem_Icc.mpr H) H
  unfold tilted potential at a b
  constructor <;> linarith only [a,b]

theorem ordered_secant {u v : ℝ} (h : 0<u) (H : u<v) : secant u v∈Icc (p u) (p v) := by
  obtain ⟨L,U⟩:=finite_support h H.le; have e:=sub_pos.mpr (opening_lt h H)
  have V : secant u v=2*(finitePart v⁻¹-finitePart u⁻¹)/(opening u-opening v) := by
    unfold secant; rw [←neg_div_neg_eq]; congr 1 <;> ring
  rw [V]; exact ⟨(le_div_iff₀ e).mpr (by linarith only [L]),(div_le_iff₀ e).mpr (by linarith only [U])⟩

theorem reversed_secant (u v : ℝ) : secant v u=secant u v := by
  unfold secant; rw [←neg_div_neg_eq (-2*(finitePart u⁻¹-finitePart v⁻¹))]; congr 1 <;> ring

theorem positive_secant {u v : ℝ} (U : 0<u) (V : 0<v) (N : v≠u) :
    min (p u) (p v)≤secant u v ∧ secant u v≤max (p u) (p v) := by
  rcases lt_or_gt_of_ne N with left|right
  · have B:=ordered_secant V left; rw [←reversed_secant u v]
    exact ⟨(min_le_right _ _).trans B.1,B.2.trans (le_max_left _ _)⟩
  · have B:=ordered_secant U right
    exact ⟨(min_le_left _ _).trans B.1,B.2.trans (le_max_right _ _)⟩

theorem full_tangent {u : ℝ} (H : 0<u) : Tendsto (secant u) (𝓝[≠] u) (𝓝 (p u)) := by
  have D:=(momentum_slope u).continuousAt.continuousWithinAt.tendsto (s:={u}ᶜ)
  have K : Tendsto (fun _ : ℝ=>p u) (𝓝[≠] u) (𝓝 (p u)):=tendsto_const_nhds
  have low:=K.min D; have up:=K.max D
  simp only [min_self,max_self] at low up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low up
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds H)] with v N V
    exact (positive_secant H V N).1
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds H)] with v N V
    exact (positive_secant H V N).2

theorem finite_angle_response (L G : ℝ) {u : ℝ} (H : 0<u) :
    Tendsto (fun v=>(coefficient L G v⁻¹-coefficient L G u⁻¹)/(opening v-opening u)) (𝓝[≠] u)
      (𝓝 (-(L^2/(4*G))*p u)) := by
  apply ((full_tangent H).const_mul (-(L^2/(4*G)))).congr
  intro v; unfold coefficient secant
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

#print axioms finite_support
#print axioms finite_angle_response
end AdS4CFT3.EinsteinCorner.Hamilton
