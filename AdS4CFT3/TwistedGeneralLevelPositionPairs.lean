import AdS4CFT3.TwistedGeneralLevelGlobalPairs
import AdS4CFT3.TwistedVacuumPositionPairs
/-! General-level two-scale microscopic neighbor density for every
bounded continuous position mark. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Finset Real MeasureTheory
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def levelPositionForm {N:ℕ}(C:ℕ)(w:Point N)(F:ℝ→ℝ):(ℝ→ℝ)→ₗ[ℝ]ℝ where
  toFun f:=levelLocalPairForm C w f F
  map_add' f g:=by unfold levelLocalPairForm;simp only [LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,add_mul,sum_add_distrib,add_div]
  map_smul' z f:=by
    unfold levelLocalPairForm;simp only [LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,←mul_div_assoc]
    congr 1;rw [mul_sum];apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intros;ring
theorem level_position_mono {N:ℕ}(C:ℕ)(w:Point N)(F:ℝ→ℝ)(p:∀s,0≤s→0≤F s){f g:ℝ→ℝ}(m:∀x,f x≤g x):
    levelPositionForm C w F f≤levelPositionForm C w F g:=by
  change (∑i,∑j,f (levelRadialX C w i)*F |rpart w i-rpart w j|)/((N:ℝ)*(C:ℝ)*levelWidth C N)≤(∑i,∑j,g (levelRadialX C w i)*F |rpart w i-rpart w j|)/((N:ℝ)*(C:ℝ)*levelWidth C N)
  apply div_le_div_of_nonneg_right _ (by unfold levelWidth;positivity);apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
  exact mul_le_mul_of_nonneg_right (m _) (p _ (abs_nonneg _))
theorem level_cutoff_neighbor {N:ℕ}(C:ℕ)(w:Point N)(f g:ℝ→ℝ)(fb:∀x,f x∈Set.Icc 0 1)(gb:∀x,g x∈Set.Icc 0 1)(R:ℝ):
    0≤levelNeighborCount C w f R-levelNeighborCount C w (fun x=>f x*g x) R ∧
    levelNeighborCount C w f R-levelNeighborCount C w (fun x=>f x*g x) R≤levelNeighborCount C w (fun _=>1) R-levelNeighborCount C w g R:=by
  let ν:=levelPositionForm C w (fun s=>if s≤R then (1:ℝ) else 0)
  have mn(f g:ℝ→ℝ)(h:∀x,f x≤g x):ν f≤ν g:=level_position_mono C w _ (fun s _=>by split <;>norm_num) h
  change 0≤ν f-ν (fun x=>f x*g x) ∧ ν f-ν (fun x=>f x*g x)≤ν (fun _=>1)-ν g
  rw [←map_sub,←map_sub];constructor
  · rw [←map_zero ν];apply mn;intro x;change 0≤f x-f x*g x;nlinarith [mul_nonneg (fb x).1 (sub_nonneg.mpr (gb x).2)]
  · apply mn;intro x;change f x-f x*g x≤1-g x;nlinarith [mul_nonneg (sub_nonneg.mpr (fb x).2) (sub_nonneg.mpr (gb x).2)]
theorem level_all_neighbor_tests (C:ℕ)(cp:0<C)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime C cp) (w N))(f:ℝ→ℝ)(fc:Continuous f)(fb:∀x,f x∈Set.Icc 0 1){R:ℝ}(rp:0<R):
    Tendsto (fun N=>levelNeighborCount C (w N) f R) atTop (𝓝 (2*R*rho0*uniformAverage f)):=by
  let D:=2*R*rho0;have dp:0≤D:=by dsimp [D];positivity [rho0_pos]
  have hg:Tendsto (fun n:ℕ=>D*(1-uniformAverage (coreMask n))) atTop (𝓝 0):=by simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub core_integral).const_mul D
  rw [Metric.tendsto_nhds];intro ε ep;have e0:0<ε/5:=by positivity
  obtain ⟨n,sm⟩:=(hg.eventually_lt_const e0).exists
  let g:=coreMask n;let h:=fun x=>f x*g x
  have rr:coreRadius n<Λ:=by unfold coreRadius;linarith [show 0<1/((n:ℝ)+1) by positivity]
  have gb:=coreMask_unit n;have hc:Continuous h:=fc.mul (coreMask_cont n)
  have b(x:ℝ):h x∈Set.Icc 0 1:=⟨mul_nonneg (fb x).1 (gb x).1,(mul_le_mul (fb x).2 (gb x).2 (gb x).1 zero_le_one).trans_eq (one_mul _)⟩
  have bl:=level_neighbor_count_limit C cp w S h hc b (core_nonnegative n) rr (fun x v=>by simp [h,g,coreMask_zero n v.le]) rp
  have gl:=level_neighbor_count_limit C cp w S g (coreMask_cont n) gb (core_nonnegative n) rr (fun x v=>coreMask_zero n v.le) rp
  have al:=level_actual_global_neighbors C cp w S rp
  have loss:=al.sub gl
  have u:=cutoff_average f g fc (coreMask_cont n) fb gb
  have U0:=mul_nonneg dp u.1;have U1:=mul_le_mul_of_nonneg_left u.2 dp
  change D*(1-uniformAverage g)<ε/5 at sm
  have sz:D-D*uniformAverage g<2*ε/5:=by linarith
  filter_upwards [Metric.tendsto_nhds.mp bl (ε/5) e0,loss.eventually_lt_const sz] with N e m
  have c:=level_cutoff_neighbor C (w N) f g fb gb R
  change 0≤levelNeighborCount C (w N) f R-levelNeighborCount C (w N) h R ∧ _ at c
  rw [Real.dist_eq,abs_lt] at e ⊢
  change _<levelNeighborCount C (w N) h R-D*uniformAverage h ∧ _ at e
  change D*(uniformAverage f-uniformAverage h)≤_ at U1;change 0≤D*(uniformAverage f-uniformAverage h) at U0
  change levelNeighborCount C (w N) (fun _=>1) R-levelNeighborCount C (w N) g R<2*ε/5 at m
  change -(ε)<levelNeighborCount C (w N) f R-D*uniformAverage f ∧ levelNeighborCount C (w N) f R-D*uniformAverage f<ε
  constructor <;>linarith only [c.1,c.2,e.1,e.2,m,U0,U1,sm,ep]

#print axioms level_all_neighbor_tests
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
