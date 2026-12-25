import AdS4CFT3.TwistedGeneralLevelMarkedLaw
import AdS4CFT3.TwistedVacuumGlobalPairs
/-! All-space microscopic neighbor law for every fixed positive k. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Finset Real
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def levelEdgeRows {N:ℕ}(C:ℕ)(w:Point N)(n:ℕ):Finset (Fin N):=univ.filter (fun i=>coreMask (2*n+1) (levelRadialX C w i)≠1)
theorem level_edge_mass {N:ℕ}(C:ℕ)(np:0<N)(w:Point N)(n:ℕ):markMass (levelEdgeRows C w n)≤1-levelRadialAverage C w (coreMask n):=by
  let U:=levelEdgeRows C w n;let f:=fun i=>coreMask n (levelRadialX C w i)
  have p(i:Fin N):(if i∈U then (1:ℝ) else 0)≤1-f i:=by
    by_cases h:i∈U
    · have e:coreMask (2*n+1) (levelRadialX C w i)≠1:=(mem_filter.mp h).2
      have z:¬0<f i:=fun h=>e (double_core h)
      rw [if_pos h,show f i=0 from le_antisymm (le_of_not_gt z) (coreMask_unit n _).1];simp
    · rw [if_neg h];linarith [(coreMask_unit n (levelRadialX C w i)).2]
  have a:=sum_le_sum (s:=univ) (fun i _=>p i)
  simp only [sum_boole,filter_mem_eq_inter,univ_inter,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at a
  have nr:0<(N:ℝ):=by exact_mod_cast np
  unfold markMass levelRadialAverage;rw [←div_self nr.ne',←sub_div];exact div_le_div_of_nonneg_right a nr.le
theorem level_edge_neighbors {N:ℕ}(C:ℕ)(w:Point N)(n:ℕ)(R:ℝ):
    0≤levelNeighborCount C w (fun _=>1) R-levelNeighborCount C w (coreMask (2*n+1)) R ∧
    levelNeighborCount C w (fun _=>1) R-levelNeighborCount C w (coreMask (2*n+1)) R≤levelMarkNeighbors C (levelEdgeRows C w n) w R:=by
  let U:=levelEdgeRows C w n;let f:=fun i=>coreMask (2*n+1) (levelRadialX C w i);let d:=fun i j=>|rpart w i-rpart w j|
  let H:=fun i j:Fin N=>((1-f i)*(if d i j≤R then (1:ℝ) else 0))
  have eq:levelNeighborCount C w (fun _=>1) R-levelNeighborCount C w (coreMask (2*n+1)) R=(∑i,∑j,H i j)/((N:ℝ)*(C:ℝ)*levelWidth C N):=by
    unfold levelNeighborCount levelLocalPairForm;simp only [LinearMap.coe_mk,AddHom.coe_mk,one_mul];rw [←sub_div];congr 1;unfold H;simp only [sub_mul,one_mul,sum_sub_distrib];rfl
  have p(i j:Fin N):0≤H i j ∧ H i j≤(if i∈U ∧ d i j≤R then (1:ℝ) else 0):=by
    have fj:=coreMask_unit (2*n+1) (levelRadialX C w i);change f i∈Set.Icc 0 1 at fj
    by_cases h:d i j≤R
    · simp only [H,h,and_true,ite_true,mul_one]
      by_cases z:i∈U
      · rw [if_pos z];exact ⟨by linarith [fj.2],by linarith [fj.1]⟩
      · have e:f i=1:=by by_contra ne;exact z (mem_filter.mpr ⟨mem_univ _,ne⟩)
        simp [z,e]
    · simp [H,h]
  rw [eq];constructor
  · exact div_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>(p i j).1) (by unfold levelWidth;positivity)
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _=>sum_le_sum (fun j _=>(p i j).2))) (by unfold levelWidth;positivity)
theorem level_actual_global_neighbors (C:ℕ)(cp:0<C)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime C cp) (w N)){R:ℝ}(rp:0<R):
    Tendsto (fun N=>levelNeighborCount C (w N) (fun _=>1) R) atTop (𝓝 (2*R*rho0)):=by
  let D:=2*R*rho0
  have dp:0<D:=by dsimp [D];positivity [rho0_pos]
  have nn:Tendsto (fun n:ℕ=>2*n+1) atTop atTop:=tendsto_atTop_mono (fun n=>by change n≤2*n+1;omega) tendsto_id
  have core:Tendsto (fun n:ℕ=>D*uniformAverage (coreMask (2*n+1))) atTop (𝓝 D):=by simpa using (core_integral.comp nn).const_mul D
  rw [Metric.tendsto_nhds];intro ε ep
  have hp:0<ε/4:=by positivity
  obtain ⟨ξ,xp,ac⟩:=level_global_mark_absolute_continuity C cp (R:=R+1) (by linarith) (show 0<ε/8 by positivity)
  have gap:=((tendsto_const_nhds (x:=(1:ℝ))).sub core_integral).eventually_lt_const (show 1-1<ξ/2 by linarith)
  obtain ⟨n,lo,near⟩:=(gap.and (Metric.tendsto_nhds.mp core (ε/4) hp)).exists
  let m:=2*n+1
  have B0:0≤coreRadius m:=by
    have pp:1≤(m:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
    have h:1/((m:ℝ)+1)≤1:=by rw [div_le_one (by positivity)];exact pp
    have L1:1≤Λ:=by unfold AdS4CFT3.TwistedContinuumCertificate.L;rw [le_div_iff₀ (by positivity)];nlinarith [Real.pi_gt_three,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg (2:ℝ)]
    unfold coreRadius;linarith
  have Bi:coreRadius m<Λ:=by unfold coreRadius;linarith [show 0<1/((m:ℝ)+1) by positivity]
  have loc:=level_neighbor_count_limit C cp w S (coreMask m) (coreMask_cont m) (coreMask_unit m) B0 Bi (fun x h=>coreMask_zero m h.le) rp
  have rad:=level_bounded_test_limit C cp w S (coreMask n) (coreMask_cont n) (B:=1) (fun x=>by rw [abs_of_nonneg (coreMask_unit n _).1];exact (coreMask_unit n x).2)
  have lb:=((tendsto_const_nhds (x:=(1:ℝ))).sub rad).eventually_lt_const (show 1-uniformAverage (coreMask n)<ξ by linarith)
  filter_upwards [eventually_gt_atTop (0:ℕ),ac,lb,Metric.tendsto_nhds.mp loc (ε/4) hp] with N np H mass tight
  let U:=levelEdgeRows C (w N) n
  have good:markMass U≤ξ:=(level_edge_mass C np (w N) n).trans mass.le
  have mark:levelMarkProbe C U (w N) (R+1)<ε/8:=H _ (S N) U good
  have count:levelMarkNeighbors C U (w N) R≤2*levelMarkProbe C U (w N) (R+1):=(level_mark_count_le C _ _ rp.le).2
  have edges:=level_edge_neighbors C (w N) n R
  rw [Real.dist_eq,abs_lt] at near
  change -(ε/4)<D*uniformAverage (coreMask m)-D ∧ D*uniformAverage (coreMask m)-D<ε/4 at near
  rw [Real.dist_eq,abs_lt] at tight ⊢
  change 0≤levelNeighborCount C (w N) (fun _=>1) R-levelNeighborCount C (w N) (coreMask m) R ∧ _ at edges
  change _<levelNeighborCount C (w N) (coreMask m) R-D*uniformAverage (coreMask m) ∧ _ at tight
  have er:levelNeighborCount C (w N) (fun _=>1) R-levelNeighborCount C (w N) (coreMask m) R≤levelMarkNeighbors C U (w N) R:=edges.2
  constructor <;>linarith only [near.1,near.2,tight.1,tight.2,edges.1,er,count,mark,ep]
theorem level_actual_collisions_vanish (C:ℕ)(cp:0<C)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime C cp) (w N))(h:ℕ→ℝ)(hz:Tendsto h atTop (𝓝 0)):
    Tendsto (fun N=>levelNeighborCount C (w N) (fun _=>1) (h N)) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds];intro ε ep
  let R:=ε/(8*rho0);have rp:0<R:=by dsimp [R];positivity [rho0_pos]
  have e:2*R*rho0=ε/4:=by dsimp [R];field_simp [rho0_pos.ne'] <;>ring
  have coarse:=(level_actual_global_neighbors C cp w S rp).eventually_lt_const (show 2*R*rho0<ε by rw [e];linarith)
  filter_upwards [hz.eventually_lt_const rp,coarse] with N a b
  have eq(t:ℝ):0≤levelNeighborCount C (w N) (fun _=>1) t:=by apply div_nonneg _ (by unfold levelWidth;positivity);apply sum_nonneg;intro i _;apply sum_nonneg;intro j _;simp only [one_mul];split <;>norm_num
  have ab:levelNeighborCount C (w N) (fun _=>1) (h N)≤levelNeighborCount C (w N) (fun _=>1) R:=by
    apply level_localPairForm_mono C _ _ (fun _=>zero_le_one);intro s _
    by_cases h1:s≤h N
    · simp [h1,h1.trans a.le]
    · simp only [if_neg h1];split <;>norm_num
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (eq _)];exact ab.trans_lt b

#print axioms level_actual_global_neighbors
#print axioms level_actual_collisions_vanish
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
