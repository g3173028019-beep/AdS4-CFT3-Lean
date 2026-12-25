import AdS4CFT3.EinsteinCornerCFTLowerEnvelope
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Lower bound on the subleading smooth corner datum of any CFT₃

The general SSA logarithmic envelope is expanded by genuine limits.
Two applications of l'Hôpital involve only the actual tan and
log-cos functions; we never compare two uncontrolled formal series.
If the subleading CFT datum σ′ exists then σ′≥σ/24.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.EinsteinCorner.AngularSSA

theorem local_cos {x : ℝ} (H : x∈Ioo (0:ℝ) (π/2)) : 0<cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith only [H.1,pi_pos],H.2⟩

theorem tan_cubic :
    Tendsto (fun x:ℝ=>(tan x-x)/x^3) (𝓝[>] 0) (𝓝 (1/3)) := by
  let f:=fun x:ℝ=>tan x-x
  have F (x : ℝ) (X:x∈Ioo (0:ℝ) (π/2)) : HasDerivAt f (tan x^2) x := by
    have e:=(local_cos X).ne'
    apply ((hasDerivAt_tan e).sub (hasDerivAt_id' x)).congr_deriv
    rw [tan_eq_sin_div_cos]; field_simp [e]
    nlinarith only [sin_sq_add_cos_sq x]
  have C : ContinuousAt f 0 := (continuousAt_tan.mpr (by norm_num : cos (0:ℝ)≠0)).sub continuousAt_id
  have J:=((tendsto_tan_div_nhdsNE_zero.mono_left (show 𝓝[>] (0:ℝ)≤𝓝[≠] 0 from nhdsWithin_mono _ (fun x H=>ne_of_gt H))).pow 2).div_const 3
  rw [one_pow] at J
  apply HasDerivAt.lhopital_zero_nhdsGT (f:=f) (g:=fun x:ℝ=>x^3) (f':=fun x=>tan x^2) (g':=fun x=>3*x^2)
  · filter_upwards [Ioo_mem_nhdsGT (half_pos pi_pos)] with x X using F x X
  · exact Eventually.of_forall fun x=>by simpa using (hasDerivAt_id' x).fun_pow 3
  · filter_upwards [self_mem_nhdsWithin] with x (X:0<x); positivity
  · simpa only [f,tan_zero,sub_zero] using C.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  · have h : Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h.pow 3
  · apply J.congr; intro x; rw [div_pow]; ring

theorem logcos_quartic :
    Tendsto (fun x:ℝ=>(-log (cos x)-x^2/2)/x^4) (𝓝[>] 0) (𝓝 (1/12)) := by
  let f:=fun x:ℝ=> -log (cos x)-x^2/2
  have F (x : ℝ) (X:x∈Ioo (0:ℝ) (π/2)) : HasDerivAt f (tan x-x) x := by
    apply ((((hasDerivAt_cos x).log (local_cos X).ne').neg).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 2)).congr_deriv
    rw [tan_eq_sin_div_cos]; ring
  have C : ContinuousAt f 0 := ((continuous_cos.continuousAt.log (by norm_num : cos (0:ℝ)≠0)).neg).sub ((continuousAt_id.pow 2).div_const 2)
  have J:=tan_cubic.div_const 4; rw [show (1/3:ℝ)/4=1/12 by norm_num] at J
  apply HasDerivAt.lhopital_zero_nhdsGT (f:=f) (g:=fun x:ℝ=>x^4) (f':=fun x=>tan x-x) (g':=fun x=>4*x^3)
  · filter_upwards [Ioo_mem_nhdsGT (half_pos pi_pos)] with x X using F x X
  · exact Eventually.of_forall fun x=>by simpa using (hasDerivAt_id' x).fun_pow 4
  · filter_upwards [self_mem_nhdsWithin] with x (X:0<x); positivity
  · simpa [f] using C.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  · have h : Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h.pow 4
  · apply J.congr; intro x; simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem envelope_angle_expansion (σ : ℝ) :
    Tendsto (fun δ:ℝ=>(lowerShape σ (π-δ)-σ*δ^2)/δ^4) (𝓝[>] 0) (𝓝 (σ/24)) := by
  have D : Tendsto (fun δ:ℝ=>δ/2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr; refine ⟨?_,?_⟩
    · simpa [Pi.div_apply,id_eq] using (continuous_id.div_const (2:ℝ)).continuousAt.continuousWithinAt.tendsto (x:=0) (s:=Ioi (0:ℝ))
    · filter_upwards [self_mem_nhdsWithin] with δ (H:0<δ) using half_pos H
  have J:=(logcos_quartic.comp D).const_mul (σ/2)
  rw [show (σ/2)*(1/12)=σ/24 by ring] at J; apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with δ (H:0<δ)
  change (σ/2)*((-log (cos (δ/2))-(δ/2)^2/2)/(δ/2)^4)=_
  unfold lowerShape; rw [show (π-δ)/2=π/2-δ/2 by ring,sin_pi_div_two_sub]; field_simp [H.ne'] <;> ring

theorem sigma_prime_lower (S : EntropyData) {q : ℝ}
    (Q : Tendsto (fun δ:ℝ=>(S.entropy (π-δ)-S.sigma*δ^2)/δ^4) (𝓝[>] 0) (𝓝 q)) :
    S.sigma/24≤q := by
  apply le_of_tendsto_of_tendsto (envelope_angle_expansion S.sigma) Q
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with δ D
  have U : π-δ∈Ioo (0:ℝ) π := ⟨sub_pos.mpr D.2,sub_lt_self _ D.1⟩
  exact div_le_div_of_nonneg_right (sub_le_sub_right (envelope S U) _) (pow_nonneg D.1.le _)

#print axioms envelope_angle_expansion
#print axioms sigma_prime_lower
end AdS4CFT3.EinsteinCorner.AngularSSA
