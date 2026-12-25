import AdS4CFT3.TwistedVacuumBulkLaw
/-! # Weak convergence of the actual solved radial Bethe distribution
For every bounded continuous test the empirical law of r_i/√N
converges to the uniform probability on [-π/√2,π/√2]. A kernel cutoff
and bounded convergence remove the endpoint degeneracy of the bulk
certificate. No trial-root approximation is an input. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Real Set MeasureTheory Finset
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def edgeMask (n:ℕ)(x:ℝ):ℝ:=min 1 ((n:ℝ)*weight x)
theorem edgeMask_cont (n:ℕ):Continuous (edgeMask n):=continuous_const.min (continuous_const.mul weight_cont)
theorem edgeMask_mem (n:ℕ)(x:ℝ):edgeMask n x∈Set.Icc 0 1:=⟨le_min (by norm_num) (mul_nonneg (by positivity) (weight_nonneg x)),min_le_left ..⟩
theorem edgeMask_sq (n:ℕ)(x:ℝ):edgeMask n x^2≤(n:ℝ)*weight x:=by
  have p:=edgeMask_mem n x;exact (show edgeMask n x^2≤edgeMask n x by nlinarith [mul_nonneg p.1 (sub_nonneg.mpr p.2)]).trans (min_le_right ..)
theorem mask_to_one {x:ℝ}(xp:x∈Set.Ioo (-Λ) Λ):Tendsto (fun n:ℕ=>edgeMask n x) atTop (𝓝 1):=by
  have lim:Tendsto (fun n:ℕ=>weight x*(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.const_mul_atTop (mass_pos xp)
  apply tendsto_const_nhds.congr';filter_upwards [lim.eventually_ge_atTop 1] with n hn
  unfold edgeMask;rw [mul_comm,min_eq_left hn]
theorem mask_integral_limit (f:ℝ→ℝ)(hf:Continuous f){B:ℝ}(fb:∀x,|f x|≤B):
    Tendsto (fun n=>uniformAverage (fun x=>f x*edgeMask n x)) atTop (𝓝 (uniformAverage f)):=by
  let μ:=volume.restrict (Set.Ico (0:ℝ) 1)
  have ae:∀ᵐ t ∂μ,t∈Set.Ioo (0:ℝ) 1:=by
    unfold μ;rw [←Measure.restrict_congr_set (Ioo_ae_eq_Ico (μ:=volume) (a:=(0:ℝ)) (b:=1))];exact ae_restrict_mem measurableSet_Ioo
  have bd(n:ℕ)(t:ℝ):‖f (quantileMap t)*edgeMask n (quantileMap t)‖≤B:=by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (edgeMask_mem _ _).1]
    exact (mul_le_mul_of_nonneg_left (edgeMask_mem n _).2 (abs_nonneg _)).trans (by simpa using fb (quantileMap t))
  apply tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun _=>B)
  · exact .of_forall (fun n=>((hf.mul (edgeMask_cont n)).comp quantile_cont).aestronglyMeasurable)
  · exact .of_forall (fun n=>.of_forall (bd n))
  · exact integrableOn_const (by finiteness)
  · filter_upwards [ae] with t ht;simpa using (mask_to_one (quantile_inside ht)).const_mul (f (quantileMap t))
theorem uniform_one:uniformAverage (fun _=>(1:ℝ))=1:=by
  unfold uniformAverage;rw [setIntegral_const,Real.volume_real_Ico_of_le (by norm_num)];norm_num
theorem average_mask_error {N:ℕ}(hN:0<N)(w:Point N)(f:ℝ→ℝ){B:ℝ}(fb:∀x,|f x|≤B)(n:ℕ):
    |radialAverage w f-radialAverage w (fun x=>f x*edgeMask n x)|≤B*(1-radialAverage w (edgeMask n)):=by
  have np:0<(N:ℝ):=by exact_mod_cast hN
  let x:=radialX w
  have pt(i:Fin N):|f (x i)-f (x i)*edgeMask n (x i)|≤B*(1-edgeMask n (x i)):=by
    rw [show f (x i)-f (x i)*edgeMask n (x i)=f (x i)*(1-edgeMask n (x i)) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr (edgeMask_mem n _).2)]
    exact mul_le_mul_of_nonneg_right (fb _) (sub_nonneg.mpr (edgeMask_mem n _).2)
  have xsum:=(abs_sum_le_sum_abs (fun i=>f (x i)-f (x i)*edgeMask n (x i)) univ).trans (sum_le_sum (s:=univ) (fun i _=>pt i))
  simp only [sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at xsum
  unfold radialAverage;rw [←sub_div,abs_div,abs_of_pos np,div_le_iff₀ np]
  apply xsum.trans_eq;field_simp [np.ne'] <;>ring
theorem bounded_test_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(f:ℝ→ℝ)(hf:Continuous f){B:ℝ}(fb:∀x,|f x|≤B):
    Tendsto (fun N=>radialAverage (w N) f) atTop (𝓝 (uniformAverage f)):=by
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
  have gl:=weighted_test_limit w S g (hf.mul (edgeMask_cont n)) (C:=B^2*(n:ℝ)) (by positivity) fg
  have ml:=weighted_test_limit w S (edgeMask n) (edgeMask_cont n) (C:=(n:ℝ)) (by positivity) (edgeMask_sq n)
  have mc:Tendsto (fun N=>B*(1-radialAverage (w N) (edgeMask n))) atTop (𝓝 (B*(1-uniformAverage (edgeMask n)))):=(tendsto_const_nhds.sub ml).const_mul B
  filter_upwards [eventually_gt_atTop (0:ℕ),mc.eventually_lt_const (by linarith [cost]:B*(1-uniformAverage (edgeMask n))<2*e),Metric.tendsto_nhds.mp gl e e0] with N np cc gg
  have a:|radialAverage (w N) f-radialAverage (w N) g|<2*e:=(average_mask_error np _ f fb n).trans_lt cc
  rw [Real.dist_eq,abs_lt] at gg approx ⊢;have ar:=abs_lt.mp a
  dsimp only [g] at gg ar
  dsimp [e] at *;constructor <;>linarith [ar.1,ar.2,gg.1,gg.2,approx.1,approx.2]
theorem genuine_radial_weak_limit (f:ℝ→ℝ)(hf:Continuous f){B:ℝ}(fb:∀x,|f x|≤B):
    Tendsto (fun N=>radialAverage (genuineVacuum N) f) atTop (𝓝 (uniformAverage f)):=bounded_test_limit genuineVacuum genuineVacuum_state f hf fb
#print axioms genuine_radial_weak_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

