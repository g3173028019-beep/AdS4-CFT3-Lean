import AdS4CFT3.RenyiShapeBYStress
import AdS4CFT3.RenyiShapeFGWard
/-! # Independent renormalized stress: Brown–York and genuine FG give the same shape response
The derivative of each finite-radius tensor is taken first. The linearly divergent
normal-derivative and intrinsic-curvature pieces then cancel in the actual UV limit.
No boundary expansion of v′ is stipulated. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.Cut
open Graviton Tensor General Real Filter Set
open scoped Topology
lemma lapse_uv(M Q:ℝ):Tendsto (fun r:ℝ=>r/sqrt (f M Q r)) atTop (𝓝 1) ∧
    Tendsto (fun r:ℝ=>r^2/sqrt (f M Q r)-r) atTop (𝓝 0):=by
  let S:=FGC.R M Q
  have d:HasDerivAt (fun u:ℝ=>1/S u) 0 0:=by
    simpa [S] using (hasDerivAt_const (0:ℝ) (1:ℝ)).fun_div (FGC.RD0 M Q) (by simp)
  have u:Tendsto (fun r:ℝ=>1/r) atTop (𝓝[>] 0):=by simpa only [one_div] using (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ))
  have l:=d.continuousAt.tendsto.comp (u.mono_right nhdsWithin_le_nhds)
  have b:=(FGC.secant d).comp u
  have s0:(1:ℝ)/S 0=1:=by simp [S]
  simp only [Function.comp_apply,s0] at l b
  have h:∀ᶠ r:ℝ in atTop,0<r ∧ sqrt (f M Q r)=r*S (1/r):=by
    have pp:=(BY.regularity M Q).1.eventually_const_lt (by norm_num:(1/2:ℝ)<1)
    filter_upwards [eventually_gt_atTop (0:ℝ),pp] with t ht hh
    refine ⟨ht,?_⟩;rw [rad_at_cut M Q ht,sqrt_mul (sq_nonneg _),sqrt_sq ht.le]
    unfold S FGC.R;rw [max_eq_left (show 1/2≤F M Q (1/t) from hh.le)];rfl
  constructor
  · apply l.congr';filter_upwards [h] with t ht;simp only [Function.comp_apply];rw [ht.2];field_simp [ht.1.ne',(FGC.Rp M Q (1/t)).ne']
  · apply b.congr';filter_upwards [h] with t ht;simp only [Function.comp_apply];rw [ht.2];field_simp [ht.1.ne',(FGC.Rp M Q (1/t)).ne'] <;> ring
lemma cut_flux {H M Q R:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(hr:H<R):
    kcut M Q R (y R) (deriv y R)=2*y R*BY.P M Q R+
      R/sqrt (f M Q R)*((R^2/sqrt (f M Q R)-R)*y R-M*y R-defect M Q y R):=by
  have f0:=e.outside _ hr;have s:=sq_sqrt f0.le
  unfold kcut defect flux
  have n:sqrt (f M Q R)≠0:=(sqrt_pos.mpr f0).ne'
  rw [←s];simp only [sqrt_sq (sqrt_nonneg _)];field_simp [n] <;> ring
theorem UV{H M Q β:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(b:UVcoefficient y β):
    Tendsto (fun r:ℝ=>kcut M Q r (y r) (deriv y r)) atTop (𝓝 (2*M+3*β)):=by
  obtain ⟨d,_,_,hd⟩:=sum_rule e m
  have eq:β= -(M+d)/3:=tendsto_nhds_unique b (General.beta e m hd)
  obtain ⟨s,t⟩:=lapse_uv M Q
  have w:=((m.uv.mul (BY.renormalized M Q).2).const_mul 2).add (s.mul (((t.mul m.uv).sub (m.uv.const_mul M)).sub hd))
  rw [show 2*(1*M)+1*(0*1-M*1-d)=2*M+3*β by rw [eq];ring] at w
  apply w.congr';filter_upwards [eventually_gt_atTop H] with r hr using (by simpa only [mul_assoc] using (cut_flux (y:=y) e hr).symm)
/-- Rotated positive shear component at τ=0 equals the convention of unit ∂K after undoing
the 45° coordinate change; the antisymmetric scalar current is not substituted for the stress. -/
def measured(M Q L G:ℝ)(y:ℝ→ℝ)(r:ℝ):=FGC.P L G*deriv (fun e=>
  BYtensor r (f M Q r) (fp M Q r) (fpp M Q r) 1 (y r) (deriv y r) (deriv (deriv y) r) 1 0 e 2) 0
theorem from_tensor{H M Q β:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(b:UVcoefficient y β)(L G:ℝ):
    Tendsto (measured M Q L G y) atTop (𝓝 (FGC.k L G M β)):=by
  have h:=(UV e m b).const_mul (FGC.P L G);apply h.congr'
  filter_upwards [eventually_gt_atTop H] with r hr
  unfold measured;rw [(measured_cutoff (M:=M) (Q:=Q) (e.positive.trans hr) (e.outside _ hr) one_ne_zero _ _ _ _ _ 2 (Or.inl rfl)).deriv];simp [orient]
theorem matching{q η L G:ℝ}(hq:0<q)(a:η^2≤1/4)(hL:L≠0)(hG:0<G):
    ∃y:ℝ→ℝ,Tensor.BoundaryProblem (Chemical.R q η) (Chemical.M q η) (Chemical.Q q η) y ∧ ∃β:ℝ,
      UVcoefficient y β ∧ Tendsto (measured (Chemical.M q η) (Chemical.Q q η) L G y) atTop (𝓝 (FGC.k L G (Chemical.M q η) β)) ∧
      Tendsto (FGC.fgStress L G (Chemical.M q η) (Chemical.Q q η) y) (𝓝[>] 0) (𝓝 (FGC.k L G (Chemical.M q η) β)) ∧
      (∀D:ℝ,FGC.Ward q (Twist.weight q L G (Chemical.M q η)) (FGC.k L G (Chemical.M q η) β) D→D=FGgeneral q L G (Chemical.M q η) β) ∧
      RN.Comparison q L G (Chemical.M q η) β (RN.threshold q η):=by
  obtain ⟨y,p,β,b,h,w,c⟩:=FGC.charged_dictionary hq a hL hG
  obtain ⟨d,r,z⟩:=RN.safe hq a;let e:=(RN.chemBolt hq d.le r z).toExterior
  exact ⟨y,p,β,b,from_tensor e ((Tensor.equivalence e).1 p) b L G,h,w,c⟩
end AdS4CFT3.Renyi.Shape.Cut
