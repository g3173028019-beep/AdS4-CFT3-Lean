import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Genuine CFT₃ entropy bound from the angular SSA inequality

Take the known Lorentz-boosted wedge strong-subadditivity consequence
a″(θ) sin θ+a′(θ)≥0 as the quantum field theoretic input, not
the desired integrated bound. With finite smooth coefficient σ and
a(π)=0 it forces a(θ)≥−8σ log sin(θ/2). The proof retains the
singular smooth-angle boundary and does not assume finite derivatives
of a formal inverse opening. Bueno–Witczak-Krempa, arXiv:1511.04077 §II.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.EinsteinCorner.AngularSSA

structure EntropyData where
  entropy : ℝ→ℝ
  slope : ℝ→ℝ
  second : ℝ→ℝ
  sigma : ℝ
  first_jet : ∀t∈Ioo (0:ℝ) π,HasDerivAt entropy (slope t) t
  second_jet : ∀t∈Ioo (0:ℝ) π,HasDerivAt slope (second t) t
  boosted_SSA : ∀t∈Ioo (0:ℝ) π,0≤slope t+second t*sin t
  straight_value : Tendsto entropy (𝓝[<] π) (𝓝 0)
  straight_slope : Tendsto (fun t=>slope t/(π-t)) (𝓝[<] π) (𝓝 (-2*sigma))

def lowerShape (σ t : ℝ) := -8*σ*log (sin (t/2))
def weighted (S : EntropyData) (t : ℝ) := S.slope t*sin (t/2)/cos (t/2)

theorem half_angles {t : ℝ} (T : t∈Ioo (0:ℝ) π) :
    0<sin (t/2) ∧ 0<cos (t/2) := by
  refine ⟨sin_pos_of_pos_of_lt_pi (half_pos T.1) ((half_lt_self T.1).trans T.2),?_⟩
  exact cos_pos_of_mem_Ioo ⟨by linarith only [pi_pos,T.1],by linarith only [T.2]⟩

theorem weighted_jet (S : EntropyData) {t : ℝ} (T : t∈Ioo (0:ℝ) π) :
    HasDerivAt (weighted S) ((S.slope t+S.second t*sin t)/(2*cos (t/2)^2)) t := by
  have H:=(hasDerivAt_id' t).div_const 2
  apply (((S.second_jet t T).fun_mul H.sin).fun_div H.cos (half_angles T).2.ne').congr_deriv
  have D : sin t=2*sin (t/2)*cos (t/2) := by simpa only [show 2*(t/2)=t by ring] using sin_two_mul (t/2)
  rw [D]; field_simp [(half_angles T).2.ne']
  linear_combination (norm:=ring_nf) S.slope t*(sin_sq_add_cos_sq (t/2))

theorem weighted_monotone (S : EntropyData) : MonotoneOn (weighted S) (Ioo (0:ℝ) π) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun t=>(S.slope t+S.second t*sin t)/(2*cos (t/2)^2)) (convex_Ioo ..)
  · exact fun t T=>(weighted_jet S T).continuousAt.continuousWithinAt
  · exact fun t T=>(weighted_jet S (interior_subset T)).hasDerivWithinAt
  · exact fun t T=>div_nonneg (S.boosted_SSA t (interior_subset T)) (mul_nonneg zero_le_two (sq_nonneg _))

theorem weighted_endpoint (S : EntropyData) : Tendsto (weighted S) (𝓝[<] π) (𝓝 (-4*S.sigma)) := by
  have H:=((hasDerivAt_id' π).div_const 2).cos
  have V : HasDerivAt (fun t:ℝ=>cos (t/2)) (-1/2) π := by
    apply H.congr_deriv; rw [sin_pi_div_two]; ring
  have C:= (hasDerivAt_iff_tendsto_slope_left_right.mp V).1
  have D : Tendsto (fun t:ℝ=>cos (t/2)/(t-π)) (𝓝[<] π) (𝓝 (-1/2)) := C.congr (fun t=>by rw [slope_def_field,cos_pi_div_two,sub_zero])
  have P : Tendsto (fun t:ℝ=>sin (t/2)) (𝓝[<] π) (𝓝 1) := by
    rw [←sin_pi_div_two]; exact (continuous_sin.comp (continuous_id.div_const 2)).continuousAt.continuousWithinAt.tendsto
  have A:=((S.straight_slope.div D (by norm_num)).mul P).neg
  rw [show -((-2*S.sigma)/(-1/2)*1)= -4*S.sigma by ring] at A
  apply A.congr'; filter_upwards [Ioo_mem_nhdsLT pi_pos] with t T
  change -(S.slope t/(π-t)/(cos (t/2)/(t-π))*sin (t/2))=weighted S t
  unfold weighted; rw [show t-π= -(π-t) by ring]; field_simp [(sub_pos.mpr T.2).ne',(half_angles T).2.ne'] <;> ring

theorem tangent_lower (S : EntropyData) {t : ℝ} (T : t∈Ioo (0:ℝ) π) :
    S.slope t≤ -4*S.sigma*cos (t/2)/sin (t/2) := by
  have W : weighted S t≤ -4*S.sigma := by
    apply ge_of_tendsto (weighted_endpoint S)
    filter_upwards [Ioo_mem_nhdsLT T.2] with y Y
    exact weighted_monotone S T ⟨T.1.trans Y.1,Y.2⟩ Y.1.le
  unfold weighted at W
  rw [div_le_iff₀ (half_angles T).2] at W
  exact (le_div_iff₀ (half_angles T).1).mpr W

theorem lower_jet (σ : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) π) :
    HasDerivAt (lowerShape σ) (-4*σ*cos (t/2)/sin (t/2)) t := by
  apply (((((hasDerivAt_id' t).div_const 2).sin).log (half_angles T).1.ne').const_mul (-8*σ)).congr_deriv
  ring

theorem envelope (S : EntropyData) {t : ℝ} (T : t∈Ioo (0:ℝ) π) : lowerShape S.sigma t≤S.entropy t := by
  let f:=fun x=>S.entropy x-lowerShape S.sigma x
  have J (x:ℝ) (X:x∈Ioo (0:ℝ) π) := (S.first_jet x X).fun_sub (lower_jet S.sigma X)
  have M : AntitoneOn f (Ioo (0:ℝ) π) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun x=>S.slope x-(-4*S.sigma*cos (x/2)/sin (x/2))) (convex_Ioo ..)
    · exact fun x X=>(J x X).continuousAt.continuousWithinAt
    · exact fun x X=>(J x (interior_subset X)).hasDerivWithinAt
    · exact fun x X=>sub_nonpos.mpr (tangent_lower S (interior_subset X))
  have P : ContinuousAt (lowerShape S.sigma) π := by
    have e : sin (π/2)≠0 := by rw [sin_pi_div_two]; norm_num
    exact (((continuous_sin.comp (continuous_id.div_const 2)).continuousAt.log e).const_mul _)
  have E:=S.straight_value.sub (P.continuousWithinAt.tendsto (s:=Iio π))
  have Z : lowerShape S.sigma π=0 := by simp [lowerShape,sin_pi_div_two]
  rw [Z,sub_zero] at E
  apply sub_nonneg.mp (le_of_tendsto E ?_)
  filter_upwards [Ioo_mem_nhdsLT T.2] with y Y
  exact M T ⟨T.1.trans Y.1,Y.2⟩ Y.1.le

#print axioms weighted_endpoint
#print axioms envelope
end AdS4CFT3.EinsteinCorner.AngularSSA
