import AdS4CFT3.TwistedGeneralLevelEmpirical
/-! Genuine fixed-level empirical weak convergence in the natural
coordinate r / √(N/k), with no continuum saddle hypothesis. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Set Filter Real MeasureTheory
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
theorem level_loss_mesh_bound (K:ℕ)(kp:0<K){M:ℕ}(mp:0<M):∀ᶠ N:ℕ in atTop,∀w:Point N,State (levelTime K kp) w→levelSampledLoss K mp w≤binWidth M*(Real.pi/4+1):=by
  have hp:0<binWidth M/2:=by positivity [width_pos mp]
  filter_upwards [level_mesh_eventually K kp mp hp,level_normalized_upper_eventually K kp hp] with N a b
  intro w S;linarith [a w S,b w S,levelExteriorLoss_nonneg K w]
theorem level_weighted_test_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))(f:ℝ→ℝ)(hf:Continuous f){C:ℝ}(cp:0≤C)(fc:∀x,f x^2≤C*weight x):
    Tendsto (fun N=>levelRadialAverage K (w N) f) atTop (𝓝 (uniformAverage f)):=by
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
  filter_upwards [eventually_gt_atTop (0:ℕ),level_loss_mesh_bound K kp mp] with N np sr
  have b1:=level_bin_linear_error K np mp (w N) f outside e0.le mud
  have b2:=level_weighted_grid K N M mp (w N) f cp fc
  have c0:0≤2*Λ*C:=by positivity [L_pos]
  have bound:|levelBinMean K mp (w N) f-gridMean M f|<e:=abs_lt_of_sq_lt_sq (b2.trans_lt ((mul_le_mul_of_nonneg_left (sr (w N) (S N)) c0).trans_lt cost)) e0.le
  rw [Real.dist_eq,abs_lt];have h1:=abs_le.mp b1;have h2:=abs_lt.mp bound;have h3:=abs_lt.mp err
  dsimp [e] at *;constructor <;>linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]
theorem level_average_mask_error {N:ℕ}(K:ℕ)(hN:0<N)(w:Point N)(f:ℝ→ℝ){B:ℝ}(fb:∀x,|f x|≤B)(n:ℕ):
    |levelRadialAverage K w f-levelRadialAverage K w (fun x=>f x*edgeMask n x)|≤B*(1-levelRadialAverage K w (edgeMask n)):=by
  have np:0<(N:ℝ):=by exact_mod_cast hN
  let x:=levelRadialX K w
  have pt(i:Fin N):|f (x i)-f (x i)*edgeMask n (x i)|≤B*(1-edgeMask n (x i)):=by
    rw [show f (x i)-f (x i)*edgeMask n (x i)=f (x i)*(1-edgeMask n (x i)) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr (edgeMask_mem n _).2)]
    exact mul_le_mul_of_nonneg_right (fb _) (sub_nonneg.mpr (edgeMask_mem n _).2)
  have xsum:=(abs_sum_le_sum_abs (fun i=>f (x i)-f (x i)*edgeMask n (x i)) univ).trans (sum_le_sum (s:=univ) (fun i _=>pt i))
  simp only [sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at xsum
  unfold levelRadialAverage;rw [←sub_div,abs_div,abs_of_pos np,div_le_iff₀ np]
  apply xsum.trans_eq;field_simp [np.ne'] <;>ring
theorem level_bounded_test_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))(f:ℝ→ℝ)(hf:Continuous f){B:ℝ}(fb:∀x,|f x|≤B):
    Tendsto (fun N=>levelRadialAverage K (w N) f) atTop (𝓝 (uniformAverage f)):=by
  have b0:0≤B:=(abs_nonneg (f 0)).trans (fb 0)
  have ms:Tendsto (fun n=>uniformAverage (edgeMask n)) atTop (𝓝 1):=by
    simpa only [one_mul,uniform_one] using mask_integral_limit (fun _=>(1:ℝ)) continuous_const (B:=1) (fun _=>by norm_num)
  have limitCost:Tendsto (fun n=>B*(1-uniformAverage (edgeMask n))) atTop (𝓝 0):=by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub ms).const_mul B
  rw [Metric.tendsto_nhds];intro ε ep
  let e:=ε/4;have e0:0<e:=by dsimp [e];positivity
  obtain ⟨n,cost,approx⟩:=((limitCost.eventually_lt_const e0).and (Metric.tendsto_nhds.mp (mask_integral_limit f hf fb) e e0)).exists
  let g:=fun x=>f x*edgeMask n x
  have fg(x:ℝ):g x^2≤(B^2*(n:ℝ))*weight x:=by
    dsimp [g];rw [mul_pow]
    have sq:f x^2≤B^2:=sq_le_sq.mpr (by simpa [abs_of_nonneg b0] using fb x)
    calc
      _≤B^2*((n:ℝ)*weight x):=mul_le_mul sq (edgeMask_sq n x) (sq_nonneg _) (sq_nonneg _)
      _=_:=by ring
  have gl:=level_weighted_test_limit K kp w S g (hf.mul (edgeMask_cont n)) (C:=B^2*(n:ℝ)) (by positivity) fg
  have ml:=level_weighted_test_limit K kp w S (edgeMask n) (edgeMask_cont n) (C:=(n:ℝ)) (by positivity) (edgeMask_sq n)
  have mc:Tendsto (fun N=>B*(1-levelRadialAverage K (w N) (edgeMask n))) atTop (𝓝 (B*(1-uniformAverage (edgeMask n)))):=(tendsto_const_nhds.sub ml).const_mul B
  filter_upwards [eventually_gt_atTop (0:ℕ),mc.eventually_lt_const (by linarith [cost]:B*(1-uniformAverage (edgeMask n))<2*e),Metric.tendsto_nhds.mp gl e e0] with N np cc gg
  have a:|levelRadialAverage K (w N) f-levelRadialAverage K (w N) g|<2*e:=(level_average_mask_error K np _ f fb n).trans_lt cc
  rw [Real.dist_eq,abs_lt] at gg approx ⊢;have ar:=abs_lt.mp a
  dsimp only [g] at gg ar
  dsimp [e] at *;constructor <;>linarith [ar.1,ar.2,gg.1,gg.2,approx.1,approx.2]

theorem genuine_level_radial_weak_limit (K:ℕ)(kp:0<K)(f:ℝ→ℝ)(hf:Continuous f){B:ℝ}(fb:∀x,|f x|≤B):
    Tendsto (fun N=>levelRadialAverage K (genuineLevelVacuum K kp N) f) atTop (𝓝 (uniformAverage f)):=
  level_bounded_test_limit K kp (genuineLevelVacuum K kp) (genuineLevelVacuum_state K kp) f hf fb
#print axioms genuine_level_radial_weak_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
