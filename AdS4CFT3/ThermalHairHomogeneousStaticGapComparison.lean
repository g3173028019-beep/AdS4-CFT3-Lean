import AdS4CFT3.ThermalHairHomogeneousStaticCrossWronskian

/-!
# Real positive small-growth gap by actual horizon cross-Wronskian

This scalar argument handles a static source zero without requiring
a nonzero static determinant or analytic continuation across z=0.
A common positive advanced tip seed gives, on the first exterior
segment, W(a) ≥ n m² exp(n tau(a)) for the cross-Wronskian
between the true n and zero-frequency selected continuations.
This uses d exp(n tau)/dr = n exp(n tau)/S exactly, including
the horizon singularity. A finite common exterior field bound
and an upper optical-clock bound imply W(r)≥W(a)-n² C on the
rest of the exterior. For n small the positive order-n tip term
dominates the O(n²) tail loss, so W has a nonzero BF limit.
The result applies in particular at critical real Robin coupling.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem static_cross_Wronskian_tip_lower
    {R a n m:ℝ} (ra:R<a) (np:0<n) (mp:0 < m)
    {s U τ:ℝ→ℝ} (sp:∀r>R,0<s r)
    (clock:∀r>R,HasDerivAt τ (1/s r) r) (opt:Tendsto τ (𝓝[>]R) atBot)
    {ψ₀ η₀ ψ η:ℝ→ℂ}
    (S:RealOpticalMasterRows R 0 s U ψ₀ η₀)
    (H:RealOpticalMasterRows R (n:ℂ) s U ψ η)
    (tip:Tendsto (realStaticCrossWronskian ψ₀ η₀ ψ η) (𝓝[>]R) (𝓝 0))
    (lower:∀r∈Ioc R a,m≤(ψ₀ r).re∧m*Real.exp (n*τ r)≤(ψ r).re):
    n*m^2*Real.exp (n*τ a)≤realStaticCrossWronskian ψ₀ η₀ ψ η a:=by
  let F:=fun r=>realStaticCrossWronskian ψ₀ η₀ ψ η r-n*m^2*Real.exp (n*τ r)
  have expJ(r:ℝ)(hr:R<r):HasDerivAt (fun t=>Real.exp (n*τ t))
      (n/s r*Real.exp (n*τ r)) r:=by
    apply ((clock r hr).const_mul n).exp.congr_deriv
    ring
  have J(r:ℝ)(hr:R<r):HasDerivAt F
      (n^2/s r*(ψ₀ r).re*(ψ r).re-n*m^2*(n/s r*Real.exp (n*τ r))) r:=
    (real_static_cross_Wronskian_jet S H hr (sp r hr).ne').sub ((expJ r hr).const_mul (n*m^2))
  have mono:MonotoneOn F (Ioc R a):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc R a) (fun r hr=>(J r hr.1).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ioc] at hr
      exact (J r hr.1).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioc] at hr
      rw [(J r hr.1).deriv]
      have low:=lower r ⟨hr.1,hr.2.le⟩
      have e:m*(m*Real.exp (n*τ r))≤(ψ₀ r).re*(ψ r).re:=
        mul_le_mul low.1 low.2 (mul_nonneg mp.le (Real.exp_nonneg _)) (mp.le.trans low.1)
      have q:=mul_le_mul_of_nonneg_left e (div_nonneg (sq_nonneg n) (sp r hr.1).le)
      have f:n^2/s r*(m*(m*Real.exp (n*τ r)))=n*m^2*(n/s r*Real.exp (n*τ r)):=by ring
      rw [f] at q
      exact sub_nonneg.mpr (by simpa only [mul_assoc] using q)
  have phase:Tendsto (fun r=>Real.exp (n*τ r)) (𝓝[>]R) (𝓝 0):=
    Real.tendsto_exp_atBot.comp (opt.const_mul_atBot np)
  have ir:Tendsto F (𝓝[>]R) (𝓝 0):=by
    simpa only [F,mul_zero,sub_zero] using tip.sub (phase.const_mul (n*m^2))
  have nonneg:0≤F a:=by
    apply le_of_tendsto ir
    filter_upwards [Ioo_mem_nhdsGT ra] with r hr
    exact mono ⟨hr.1,hr.2.le⟩ ⟨ra,le_rfl⟩ hr.2.le
  exact sub_nonneg.mp nonneg

theorem real_cross_Wronskian_bounded_tail
    {R a n K Δ:ℝ} (ra:R<a) (Kp:0≤K)
    {s U τ:ℝ→ℝ} (sp:∀r>R,0<s r)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (upper:∀r≥a,τ r-τ a≤Δ)
    {ψ₀ η₀ ψ η:ℝ→ℂ}
    (S:RealOpticalMasterRows R 0 s U ψ₀ η₀)
    (H:RealOpticalMasterRows R (n:ℂ) s U ψ η)
    (bounded:∀r≥a,|(ψ₀ r).re|≤K∧|(ψ r).re|≤K):
    ∀r≥a,realStaticCrossWronskian ψ₀ η₀ ψ η a-n^2*K^2*Δ≤
      realStaticCrossWronskian ψ₀ η₀ ψ η r:=by
  let W:=realStaticCrossWronskian ψ₀ η₀ ψ η
  let F:=fun r=>W r+n^2*K^2*τ r
  have J(r:ℝ)(hr:a≤r):HasDerivAt F
      (n^2/s r*(ψ₀ r).re*(ψ r).re+n^2*K^2*(1/s r)) r:=
    (real_static_cross_Wronskian_jet S H (ra.trans_le hr) (sp r (ra.trans_le hr)).ne').add
      ((clock r (ra.trans_le hr)).const_mul (n^2*K^2))
  have mono:MonotoneOn F (Ici a):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a) (fun r hr=>(J r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ici] at hr
      exact (J r hr.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(J r hr.le).deriv]
      have b:=bounded r hr.le
      have power:|(ψ₀ r).re*(ψ r).re|≤K^2:=by
        rw [abs_mul,pow_two]
        exact mul_le_mul b.1 b.2 (abs_nonneg _) Kp
      have e: -K^2≤(ψ₀ r).re*(ψ r).re:=
        (neg_le_neg power).trans (neg_abs_le _)
      have q:=mul_le_mul_of_nonneg_left e (div_nonneg (sq_nonneg n) (sp r (ra.trans hr)).le)
      have v:n^2/s r*(-K^2)=-(n^2*K^2*(1/s r)):=by ring
      rw [v] at q
      have e':-(n^2*K^2*(1/s r))≤n^2/s r*(ψ₀ r).re*(ψ r).re:=by simpa only [mul_assoc] using q
      linarith
  intro r hr
  have cmp:=mono (mem_Ici.mpr le_rfl) hr hr
  have e:=mul_le_mul_of_nonneg_left (upper r hr) (mul_nonneg (sq_nonneg n) (sq_nonneg K))
  unfold F W at cmp
  nlinarith only [cmp,e]

theorem actual_static_gap_cross_Wronskian
    {R a n m K Δ:ℝ} (ra:R<a) (np:0<n) (mp:0 < m) (Kp:0≤K)
    {s U τ:ℝ→ℝ} (sp:∀r>R,0<s r)
    (clock:∀r>R,HasDerivAt τ (1/s r) r) (opt:Tendsto τ (𝓝[>]R) atBot)
    (upper:∀r≥a,τ r-τ a≤Δ)
    {ψ₀ η₀ ψ η:ℝ→ℂ}
    (S:RealOpticalMasterRows R 0 s U ψ₀ η₀)
    (H:RealOpticalMasterRows R (n:ℂ) s U ψ η)
    (tip:Tendsto (realStaticCrossWronskian ψ₀ η₀ ψ η) (𝓝[>]R) (𝓝 0))
    (lower:∀r∈Ioc R a,m≤(ψ₀ r).re∧m*Real.exp (n*τ r)≤(ψ r).re)
    (bounded:∀r≥a,|(ψ₀ r).re|≤K∧|(ψ r).re|≤K)
    (dominance:n^2*K^2*Δ<n*m^2*Real.exp (n*τ a))
    {J:ℝ} (uv:Tendsto (realStaticCrossWronskian ψ₀ η₀ ψ η) atTop (𝓝 J)):
    0<J:=by
  have L:=static_cross_Wronskian_tip_lower ra np mp sp clock opt S H tip lower
  have T:=real_cross_Wronskian_bounded_tail ra Kp sp clock upper S H bounded
  have e:n*m^2*Real.exp (n*τ a)-n^2*K^2*Δ≤J:=by
    apply ge_of_tendsto uv
    filter_upwards [eventually_ge_atTop a] with r hr
    exact (sub_le_sub_right L _).trans (T r hr)
  exact (sub_pos.mpr dominance).trans_le e

theorem actual_cross_Wronskian_small_growth_dominance {m K Δ t:ℝ}
    (mp:0 < m) (Kp:0≤K) (Dp:0≤Δ):
    ∃ε:ℝ,0<ε∧∀n:ℝ,0<n→n<ε→n^2*K^2*Δ<n*m^2*Real.exp (n*t):=by
  let f:=fun n:ℝ=>m^2*Real.exp (n*t)-n*K^2*Δ
  have C:Continuous f:=by unfold f;fun_prop
  have z:f 0=m^2:=by simp [f]
  have p:0<f 0:=z ▸ sq_pos_of_pos mp
  have ev:∀ᶠ n:ℝ in 𝓝 0,0<f n:=C.continuousAt.eventually (Ioi_mem_nhds p)
  obtain ⟨ε,ep,E⟩:=Metric.mem_nhds_iff.mp ev
  refine ⟨ε,ep,?_⟩
  intro n np ne
  have q:n∈Metric.ball (0:ℝ) ε:=by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos np] using ne
  have h:=E q
  dsimp [f] at h
  have s:=mul_pos np h
  nlinarith only [s]

#print axioms static_cross_Wronskian_tip_lower
#print axioms real_cross_Wronskian_bounded_tail
#print axioms actual_static_gap_cross_Wronskian
end AdS4CFT3.Scalar.Thermal.Homogeneous
