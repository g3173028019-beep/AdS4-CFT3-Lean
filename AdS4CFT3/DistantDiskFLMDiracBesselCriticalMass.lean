import AdS4CFT3.DistantDiskFLMDiracBesselBoundary
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The critical m=1/2 mass has a genuine logarithmic source term

The derivative of K₀(e⁻ᵗ) is e⁻ᵗK₁(e⁻ᵗ)→1 by the already
derived Gamma asymptotic. Convex-domain derivative comparison
then proves K₀(x)/(−log x)→1, not an assumed special-function
expansion. At m=1/2, the horizon-regular Dirac spinor has
f(z)∼−p s √z(−log(pz)) at fixed source s. This logarithmic
term is the actual leading source-induced divergence at the
endpoint of alternate quantization.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel
open DiracRadial (Pair)

/-- If a differentiable profile has asymptotic derivative one,
the asymptotic slope from the origin is one. The fixed comparison
point may be chosen separately for each desired bound. -/
theorem derivative_asymptotic_slope {F D : ℝ→ℝ}
    (J : ∀ t, HasDerivAt F (D t) t) (H : Tendsto D atTop (𝓝 1)) :
    Tendsto (fun t=>F t/t) atTop (𝓝 1) := by
  have C : Continuous F := continuous_iff_continuousAt.mpr fun t=>(J t).continuousAt
  apply tendsto_order.mpr; constructor
  · intro a A
    let c : ℝ := (a+1)/2
    have hc : c<1 := by dsimp [c]; linarith
    have ac : a<c := by dsimp [c]; linarith
    obtain ⟨T,HT⟩:=eventually_atTop.mp ((tendsto_order.mp H).1 c hc)
    have M : MonotoneOn (fun t=>F t-c*t) (Ici T) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T) ((C.sub (continuous_const.mul continuous_id)).continuousOn)
        (f':=fun t=>D t-c)
      · intro t Tt
        change HasDerivWithinAt (fun x:ℝ=>F x-c*x) (D t-c) (interior (Ici T)) t
        have Q : HasDerivAt (fun x:ℝ=>c*x) c t := by simpa using (hasDerivAt_id' t).const_mul c
        exact ((J t).fun_sub Q).hasDerivWithinAt
      · intro t Tt; exact sub_nonneg.mpr (HT t (interior_subset Tt)).le
    have L : Tendsto (fun t:ℝ=>c+(F T-c*T)/t) atTop (𝓝 c) := by
      have Q:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (F T-c*T)).const_add c
      simpa [div_eq_mul_inv] using Q
    filter_upwards [(tendsto_order.mp L).1 a ac,eventually_ge_atTop T,eventually_gt_atTop (0:ℝ)] with t Lt Tt t0
    apply Lt.trans_le; apply (le_div_iff₀ t0).mpr
    have U:=M (mem_Ici.mpr le_rfl) (mem_Ici.mpr Tt) Tt
    rw [add_mul,div_mul_cancel₀ _ t0.ne']; linarith
  · intro b B
    let c : ℝ := (1+b)/2
    have hc : 1<c := by dsimp [c]; linarith
    have cb : c<b := by dsimp [c]; linarith
    obtain ⟨T,HT⟩:=eventually_atTop.mp ((tendsto_order.mp H).2 c hc)
    have M : AntitoneOn (fun t=>F t-c*t) (Ici T) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T) ((C.sub (continuous_const.mul continuous_id)).continuousOn)
        (f':=fun t=>D t-c)
      · intro t Tt
        change HasDerivWithinAt (fun x:ℝ=>F x-c*x) (D t-c) (interior (Ici T)) t
        have Q : HasDerivAt (fun x:ℝ=>c*x) c t := by simpa using (hasDerivAt_id' t).const_mul c
        exact ((J t).fun_sub Q).hasDerivWithinAt
      · intro t Tt; exact sub_nonpos.mpr (HT t (interior_subset Tt)).le
    have L : Tendsto (fun t:ℝ=>c+(F T-c*T)/t) atTop (𝓝 c) := by
      have Q:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (F T-c*T)).const_add c
      simpa [div_eq_mul_inv] using Q
    filter_upwards [(tendsto_order.mp L).2 b cb,eventually_ge_atTop T,eventually_gt_atTop (0:ℝ)] with t Lt Tt t0
    apply lt_of_le_of_lt _ Lt; apply (div_le_iff₀ t0).mpr
    have U:=M (mem_Ici.mpr le_rfl) (mem_Ici.mpr Tt) Tt
    rw [add_mul,div_mul_cancel₀ _ t0.ne']; linarith

theorem critical_log_derivative (t : ℝ) :
    HasDerivAt (fun t:ℝ=>bessel 0 (exp (-t))) (exp (-t)*bessel 1 (exp (-t))) t := by
  have A:=(hasDerivAt_exp (-t)).comp t (hasDerivAt_neg' t)
  have B:=(upper_order_derivative (exp_pos (-t)) 0).comp t A
  apply B.congr_deriv
  simp only [Function.comp_apply,zero_div,zero_add,zero_sub]; ring

theorem critical_log_growth :
    Tendsto (fun x:ℝ=>bessel 0 x/(-log x)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have V : Tendsto (fun t:ℝ=>exp (-t)) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_exp_atBot.comp tendsto_neg_atTop_atBot,Eventually.of_forall fun t=>exp_pos (-t)⟩
  have U:=((UV_coefficient (ν:=1) one_pos).comp V)
  have L : Tendsto (fun t:ℝ=>exp (-t)*bessel 1 (exp (-t))) atTop (𝓝 1) := by
    simpa [Gamma_one,Function.comp_def] using U
  have Q:=derivative_asymptotic_slope critical_log_derivative L
  have A:=Q.comp (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
  simp [Function.comp_apply,exp_log X]

theorem critical_bulk_log {p : ℝ} (P : 0<p) :
    Tendsto (fun z:ℝ=>(spinor p (1/2)).f z/(z^(1/2:ℝ)*(-log (p*z))))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have V : Tendsto (fun z:ℝ=>p*z) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have J : Continuous (fun z:ℝ=>p*z):=continuous_const.mul continuous_id
      simpa using J.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
    · filter_upwards [self_mem_nhdsWithin] with z (Z:0<z); exact mul_pos P Z
  apply (critical_log_growth.comp V).congr'
  filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
  unfold spinor; dsimp only; norm_num
  rw [←mul_neg,mul_div_mul_left _ _ (rpow_pos_of_pos Z (1/2:ℝ)).ne']

theorem critical_fixed_source {p s : ℝ} (P : 0<p) {Y : Pair}
    (H : DiracRadial.Solution p (1/2) Y) (F : Tendsto Y.f atTop (𝓝 0))
    (G : Tendsto Y.g atTop (𝓝 0))
    (S : Tendsto (fun z:ℝ=>z^(1/2:ℝ)*Y.g z) (𝓝[>] (0:ℝ)) (𝓝 s)) :
    Tendsto (fun z:ℝ=>Y.f z/(z^(1/2:ℝ)*(-log (p*z)))) (𝓝[>] (0:ℝ)) (𝓝 (-p*s)) := by
  obtain ⟨a,A⟩:=unique_regular P H F G
  have E : source p (1/2)= -1/p := by unfold source amplitude; norm_num [Gamma_one]; ring
  have U:=(physical_source P (m:=1/2) (by norm_num)).const_mul a
  rw [E] at U
  have J : Tendsto (fun z:ℝ=>z^(1/2:ℝ)*Y.g z) (𝓝[>] (0:ℝ)) (𝓝 (a*(-1/p))) := by
    apply U.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z); rw [(A z Z).2]; ring
  have Eq:=tendsto_nhds_unique J S
  have R : a= -p*s := by field_simp [P.ne'] at Eq; linarith only [Eq]
  have Q:=(critical_bulk_log P).const_mul a; rw [mul_one,R] at Q
  apply Q.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
  rw [(A z Z).1,R]; ring

#print axioms critical_log_growth
#print axioms critical_fixed_source
end AdS4CFT3.DistantDiskFLM.DiracBessel
