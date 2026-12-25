import AdS4CFT3.TwistedVacuumGlobalPairs
/-! # Two-scale neighbor law for every bounded continuous position test
The first endpoint may be anywhere in the genuine cloud; all exterior
and angular outlier pairs have already been controlled using the saddle.
The macroscopic and flat microscopic measures therefore factor for these
rectangle tests without an independence assumption. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Finset Real MeasureTheory
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def positionForm {N:ℕ}(w:Point N)(F:ℝ→ℝ):(ℝ→ℝ)→ₗ[ℝ]ℝ where
  toFun f:=localPairForm w f F
  map_add' f g:=by unfold localPairForm;simp only [LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,add_mul,sum_add_distrib,add_div]
  map_smul' z f:=by
    unfold localPairForm;simp only [LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,←mul_div_assoc]
    congr 1;rw [mul_sum];apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intros;ring
theorem position_mono {N:ℕ}(w:Point N)(F:ℝ→ℝ)(p:∀s,0≤s→0≤F s){f g:ℝ→ℝ}(m:∀x,f x≤g x):
    positionForm w F f≤positionForm w F g:=by
  change (∑i,∑j,f (radialX w i)*F |rpart w i-rpart w j|)/((N:ℝ)*sqrt N)≤(∑i,∑j,g (radialX w i)*F |rpart w i-rpart w j|)/((N:ℝ)*sqrt N)
  apply div_le_div_of_nonneg_right _ (by positivity);apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
  exact mul_le_mul_of_nonneg_right (m _) (p _ (abs_nonneg _))
theorem cutoff_neighbor {N:ℕ}(w:Point N)(f g:ℝ→ℝ)(fb:∀x,f x∈Set.Icc 0 1)(gb:∀x,g x∈Set.Icc 0 1)(R:ℝ):
    0≤neighborCount w f R-neighborCount w (fun x=>f x*g x) R ∧
    neighborCount w f R-neighborCount w (fun x=>f x*g x) R≤neighborCount w (fun _=>1) R-neighborCount w g R:=by
  let ν:=positionForm w (fun s=>if s≤R then (1:ℝ) else 0)
  have mn(f g:ℝ→ℝ)(h:∀x,f x≤g x):ν f≤ν g:=position_mono w _ (fun s _=>by split <;>norm_num) h
  change 0≤ν f-ν (fun x=>f x*g x) ∧ ν f-ν (fun x=>f x*g x)≤ν (fun _=>1)-ν g
  rw [←map_sub,←map_sub];constructor
  · rw [←map_zero ν];apply mn;intro x;change 0≤f x-f x*g x;nlinarith [mul_nonneg (fb x).1 (sub_nonneg.mpr (gb x).2)]
  · apply mn;intro x;change f x-f x*g x≤1-g x;nlinarith [mul_nonneg (sub_nonneg.mpr (fb x).2) (sub_nonneg.mpr (gb x).2)]
theorem average_integrable (f:ℝ→ℝ)(fc:Continuous f):IntegrableOn (fun t=>f (quantileMap t)) (Set.Ico (0:ℝ) 1):=((fc.comp quantile_cont).continuousOn.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
theorem cutoff_average (f g:ℝ→ℝ)(fc:Continuous f)(gc:Continuous g)(fb:∀x,f x∈Set.Icc 0 1)(gb:∀x,g x∈Set.Icc 0 1):
    0≤uniformAverage f-uniformAverage (fun x=>f x*g x) ∧ uniformAverage f-uniformAverage (fun x=>f x*g x)≤1-uniformAverage g:=by
  have hi:=average_integrable f fc;have hj:=average_integrable (fun x=>f x*g x) (fc.mul gc);have ho:=average_integrable (fun _=>(1:ℝ)) continuous_const;have hg:=average_integrable g gc
  have p(x:ℝ):0≤f x-f x*g x ∧ f x-f x*g x≤1-g x:=⟨by nlinarith [mul_nonneg (fb x).1 (sub_nonneg.mpr (gb x).2)],by nlinarith [mul_nonneg (sub_nonneg.mpr (fb x).2) (sub_nonneg.mpr (gb x).2)]⟩
  have one:uniformAverage (fun _=>(1:ℝ))=1:=uniform_one
  rw [←one];unfold uniformAverage;rw [←integral_sub hi hj,←integral_sub ho hg]
  exact ⟨integral_nonneg (fun t=>(p _).1),integral_mono (hi.sub hj) (ho.sub hg) (fun t=>(p _).2)⟩
theorem core_nonnegative (n:ℕ):0≤coreRadius n:=by
  have pp:1≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h:1/((n:ℝ)+1)≤1:=(div_le_one (by positivity)).mpr pp
  have L1:1≤Λ:=by unfold AdS4CFT3.TwistedContinuumCertificate.L;rw [le_div_iff₀ (by positivity)];nlinarith [Real.pi_gt_three,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg (2:ℝ)]
  unfold coreRadius;linarith
theorem all_neighbor_tests (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(f:ℝ→ℝ)(fc:Continuous f)(fb:∀x,f x∈Set.Icc 0 1){R:ℝ}(rp:0<R):
    Tendsto (fun N=>neighborCount (w N) f R) atTop (𝓝 (2*R*rho0*uniformAverage f)):=by
  let D:=2*R*rho0;have dp:0≤D:=by dsimp [D];positivity [rho0_pos]
  have hg:Tendsto (fun n:ℕ=>D*(1-uniformAverage (coreMask n))) atTop (𝓝 0):=by simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub core_integral).const_mul D
  rw [Metric.tendsto_nhds];intro ε ep;have e0:0<ε/5:=by positivity
  obtain ⟨n,sm⟩:=(hg.eventually_lt_const e0).exists
  let g:=coreMask n;let h:=fun x=>f x*g x
  have rr:coreRadius n<Λ:=by unfold coreRadius;linarith [show 0<1/((n:ℝ)+1) by positivity]
  have gb:=coreMask_unit n;have hc:Continuous h:=fc.mul (coreMask_cont n)
  have b(x:ℝ):h x∈Set.Icc 0 1:=⟨mul_nonneg (fb x).1 (gb x).1,(mul_le_mul (fb x).2 (gb x).2 (gb x).1 zero_le_one).trans_eq (one_mul _)⟩
  have bl:=actual_neighbor_count_limit w S h hc b (core_nonnegative n) rr (fun x v=>by simp [h,g,coreMask_zero n v.le]) rp
  have gl:=actual_neighbor_count_limit w S g (coreMask_cont n) gb (core_nonnegative n) rr (fun x v=>coreMask_zero n v.le) rp
  have al:=actual_global_neighbors w S rp
  have loss:=al.sub gl
  have u:=cutoff_average f g fc (coreMask_cont n) fb gb
  have U0:=mul_nonneg dp u.1;have U1:=mul_le_mul_of_nonneg_left u.2 dp
  change D*(1-uniformAverage g)<ε/5 at sm
  have sz:D-D*uniformAverage g<2*ε/5:=by linarith
  filter_upwards [Metric.tendsto_nhds.mp bl (ε/5) e0,loss.eventually_lt_const sz] with N e m
  have c:=cutoff_neighbor (w N) f g fb gb R
  change 0≤neighborCount (w N) f R-neighborCount (w N) h R ∧ _ at c
  rw [Real.dist_eq,abs_lt] at e ⊢
  change _<neighborCount (w N) h R-D*uniformAverage h ∧ _ at e
  change D*(uniformAverage f-uniformAverage h)≤_ at U1;change 0≤D*(uniformAverage f-uniformAverage h) at U0
  change neighborCount (w N) (fun _=>1) R-neighborCount (w N) g R<2*ε/5 at m
  change -(ε)<neighborCount (w N) f R-D*uniformAverage f ∧ neighborCount (w N) f R-D*uniformAverage f<ε
  constructor <;>linarith only [c.1,c.2,e.1,e.2,m,U0,U1,sm,ep]
#print axioms all_neighbor_tests
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

