import AdS4CFT3.TwistedVacuumEmpirical
/-! # Convergence against bulk empirical observables, with no sampling ansatz
The square-root coercive estimate first controls kernel-dominated tests
of arbitrary modulus of continuity. The reference expectation is the
uniform law in the scaled radial coordinate. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Real Set
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
theorem meshwidth_vanishes:Tendsto binWidth atTop (𝓝 0):= (tendsto_const_nhds (x:=2*Λ)).div_atTop tendsto_natCast_atTop_atTop
theorem loss_mesh_bound {M:ℕ}(mp:0<M):∀ᶠ N:ℕ in atTop,∀w:Point N,State 1 w→sampledLoss mp w≤binWidth M*(Real.pi/4+1):=by
  have hp:0<binWidth M/2:=by positivity [width_pos mp]
  filter_upwards [true_mesh_eventually mp hp,sharp_upper_eventually hp] with N a b
  intro w S;linarith [a w S,b w S,exteriorLoss_nonneg w]
theorem weighted_test_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(f:ℝ→ℝ)(hf:Continuous f){C:ℝ}(cp:0≤C)(fc:∀x,f x^2≤C*weight x):
    Tendsto (fun N=>radialAverage (w N) f) atTop (𝓝 (uniformAverage f)):=by
  have outside(x:ℝ)(h:x≤-Λ ∨ Λ≤x):f x=0:=by
    have wz:weight x=0:=by rcases h with h|h;exact mass_left h;exact mass_right h
    have z:=fc x;rw [wz,mul_zero] at z;nlinarith [sq_nonneg (f x)]
  rw [Metric.tendsto_nhds];intro ε ep
  let e:=ε/4;have e0:0<e:=by dsimp [e];positivity
  obtain ⟨u,up,modc⟩:=Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Set.Icc (-Λ) Λ) hf.continuousOn) e e0
  have kl:Tendsto (fun M:ℕ=>(2*Λ*C)*(binWidth M*(Real.pi/4+1))) atTop (𝓝 0):=by
    simpa using (meshwidth_vanishes.mul_const (Real.pi/4+1)).const_mul (2*Λ*C)
  have grid:∀ᶠ M:ℕ in atTop,|gridMean M f-uniformAverage f|<e:=by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (uniform_grid_limit f hf) e e0)
  obtain ⟨M,mp,wu,cost,err⟩:=((eventually_gt_atTop (0:ℕ)).and ((meshwidth_vanishes.eventually_lt_const up).and ((kl.eventually_lt_const (sq_pos_of_pos e0)).and grid))).exists
  have mud(x:ℝ)(hx:x∈Set.Icc (-Λ) Λ)(y:ℝ)(hy:y∈Set.Icc (-Λ) Λ)(hd:|x-y|≤binWidth M):|f x-f y|≤e:=by
    have dd:dist x y<u:=by rw [Real.dist_eq];exact hd.trans_lt wu
    simpa [Real.dist_eq] using (modc x hx y hy dd).le
  filter_upwards [eventually_gt_atTop (0:ℕ),loss_mesh_bound mp] with N np sr
  have b1:=bin_linear_error np mp (w N) f outside e0.le mud
  have b2:=weighted_grid N M mp (w N) f cp fc
  have c0:0≤2*Λ*C:=by positivity [L_pos]
  have bound:|binMean mp (w N) f-gridMean M f|<e:=abs_lt_of_sq_lt_sq (b2.trans_lt ((mul_le_mul_of_nonneg_left (sr (w N) (S N)) c0).trans_lt cost)) e0.le
  rw [Real.dist_eq,abs_lt];have h1:=abs_le.mp b1;have h2:=abs_lt.mp bound;have h3:=abs_lt.mp err
  dsimp [e] at *;constructor <;>linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]
#print axioms weighted_test_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

