import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! # Parameter-uniform lapse and polar cubic estimates

The real normalized lapse obeys D'=γ r D φ_r² and D→1.
A bound |r²φ_r|≤δ controls the difference to one uniformly
on the whole positive exterior by γδ²/(2r²). This applies
to any genuinely on-shell member, with the same constant.
Stronger BF weights r^(3/8)P and r^(3/8)Q imply joint decay
of both exact cubic mixing terms even when the background
and the radial variable vary together.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Real Set Filter
open scoped Topology

theorem actual_lapse_bounded_by_inverse_square {R γ δ:ℝ}
    (Rp:0<R) (gp:0≤γ) {d p:ℝ→ℝ}
    (dp:∀r>R,0<d r)
    (J:∀r>R,HasDerivAt d (γ*r*d r*(p r)^2) r)
    (dl:Tendsto d atTop (𝓝 1))
    (P:∀r>R,|r^2*p r|≤δ):
    ∀r>R,0≤1-d r∧1-d r≤γ*δ^2/(2*r^2):=by
  have mono:MonotoneOn d (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R) (fun r hr=>(J r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ioi] at hr
      exact (J r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      rw [(J r hr).deriv]
      exact mul_nonneg (mul_nonneg (mul_nonneg gp (Rp.trans hr).le) (dp r hr).le) (sq_nonneg _)
  have d1 (r:ℝ)(hr:R<r):d r≤1:=by
    apply ge_of_tendsto dl
    filter_upwards [eventually_ge_atTop r] with t ht
    exact mono hr (hr.trans_le ht) ht
  let c:=γ*δ^2/2
  let f:=fun r=>d r-1+c*(r⁻¹)^2
  have F(r:ℝ)(hr:R<r):HasDerivAt f (γ*r*d r*(p r)^2-γ*δ^2/r^3) r:=by
    have rp:=Rp.trans hr
    apply (((J r hr).sub_const 1).add (((hasDerivAt_inv rp.ne').fun_pow 2).const_mul c)).congr_deriv
    dsimp [c]
    field_simp [rp.ne'] <;> ring
  have nonpos(r:ℝ)(hr:R<r):γ*r*d r*(p r)^2-γ*δ^2/r^3≤0:=by
    have rp:=Rp.trans hr
    have e: (r^2*p r)^2≤δ^2:=by
      have t: |r^2*p r|^2≤δ^2:= (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (P r hr))).mpr (P r hr)
      simpa only [sq_abs] using t
    have E: r^4*(p r)^2≤δ^2:=by convert e using 1 <;> ring
    have q: d r*(r^4*(p r)^2)≤δ^2:=
      (mul_le_mul_of_nonneg_right (d1 r hr) (by positivity)).trans (by simpa using E)
    apply sub_nonpos.mpr
    apply (le_div_iff₀ (pow_pos rp 3)).mpr
    calc
      γ*r*d r*(p r)^2*r^3=γ*(d r*(r^4*(p r)^2)):=by ring
      _≤γ*δ^2:=mul_le_mul_of_nonneg_left q gp
  have anti:AntitoneOn f (Ioi R):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi R) (fun r hr=>(F r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ioi] at hr
      exact (F r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      rw [(F r hr).deriv]
      exact nonpos r hr
  have ft:Tendsto f atTop (𝓝 0):=by
    simpa [f] using (dl.sub_const 1).add (((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).const_mul c)
  intro r hr
  have h:0≤f r:=by
    apply le_of_tendsto ft
    filter_upwards [eventually_ge_atTop r] with t ht
    exact anti hr (hr.trans_le ht) ht
  have rp:=Rp.trans hr
  refine ⟨sub_nonneg.mpr (d1 r hr),?_⟩
  dsimp [f,c] at h
  have E:γ*δ^2/2*(r⁻¹)^2=γ*δ^2/(2*r^2):=by field_simp [rp.ne'] <;> ring
  rw [E] at h
  linarith

theorem joint_BF_weight_to_unweighted
    {X:Type*} {l:Filter X} {r P: X→ℝ} {e:ℝ}
    (R:Tendsto r l atTop) (ep:0<e)
    (Q:Tendsto (fun w=>r w^e*P w) l (𝓝 0)):
    Tendsto P l (𝓝 0):=by
  have A: Tendsto (fun w=>r w^(-e)) l (𝓝 0):=(tendsto_rpow_neg_atTop ep).comp R
  apply (show Tendsto (fun w=>(r w^e*P w)*r w^(-e)) l (𝓝 0) by simpa using Q.mul A).congr'
  filter_upwards [R.eventually (eventually_gt_atTop (0:ℝ))] with w rw
  rw [mul_right_comm,←Real.rpow_add rw,add_neg_cancel,Real.rpow_zero,one_mul]

theorem joint_BF_weighted_cubic
    {X:Type*} {l:Filter X} {r P Q:X→ℝ}
    (R:Tendsto r l atTop)
    (A:Tendsto (fun w=>r w^(3/8:ℝ)*P w) l (𝓝 0))
    (B:Tendsto (fun w=>r w^(3/8:ℝ)*Q w) l (𝓝 0)):
    Tendsto (fun w=>r w*P w^3) l (𝓝 0) ∧
      Tendsto (fun w=>r w*P w^2*Q w) l (𝓝 0):=by
  have T:Tendsto (fun w=>r w^(-(1/8):ℝ)) l (𝓝 0):=(tendsto_rpow_neg_atTop (by norm_num:0<(1/8:ℝ))).comp R
  have factor(w:X)(rp:0<r w):r w^(-(1/8):ℝ)*(r w^(3/8:ℝ))^3=r w:=by
    rw [←Real.rpow_mul_natCast rp.le]
    rw [←Real.rpow_add rp]
    norm_num
  constructor
  · apply (show Tendsto (fun w=>r w^(-(1/8):ℝ)*(r w^(3/8:ℝ)*P w)^3) l (𝓝 0) by simpa using T.mul (A.pow 3)).congr'
    filter_upwards [R.eventually (eventually_gt_atTop (0:ℝ))] with w rp
    calc
      _=(r w^(-(1/8):ℝ)*(r w^(3/8:ℝ))^3)*P w^3:=by ring
      _=_:=by rw [factor w rp]
  · apply (show Tendsto (fun w=>r w^(-(1/8):ℝ)*(r w^(3/8:ℝ)*P w)^2*(r w^(3/8:ℝ)*Q w)) l (𝓝 0) by simpa using (T.mul (A.pow 2)).mul B).congr'
    filter_upwards [R.eventually (eventually_gt_atTop (0:ℝ))] with w rp
    calc
      _=(r w^(-(1/8):ℝ)*(r w^(3/8:ℝ))^3)*P w^2*Q w:=by ring
      _=_:=by rw [factor w rp]

#print axioms actual_lapse_bounded_by_inverse_square
#print axioms joint_BF_weighted_cubic
end AdS4CFT3.Scalar.Thermal.Homogeneous

