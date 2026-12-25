import AdS4CFT3.DiskQESCovariantStaticTimeReflectionSaddle

/-! # Explicit actual time-symmetric vacuum covariant disk saddle

The Poincare AdS disk hemisphere is represented by the zero
log-radius graph and zero temporal normal. Both are literal
physical graphs. The source-free static finite part is
globally minimal by the nonnegative actual area defect;
the fixed-spatial temporal score has its genuine unique
complete weak maximum at zero. The static-to-covariant
sufficiency theorem then gives a genuinely realized local
covariant saddle at the true physical-z cutoff, rather than
only necessary stationarity or the assumption of a regular
solution. This is the explicit vacuum case, not general HRT.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def covariantVacuumGraph : ℝ→ℝ→ℝ:=fun _ _=>0
def covariantVacuumField : ℝ×ℝ→ℝ:=fun _=>0

def covariantVacuumPhysical : PhysicalFiniteGraph covariantVacuumGraph :=
  compact_chart_trial_physical (ψ:=covariantVacuumField) contDiff_const (fun _ _=>rfl)
    (a:=1/4) (b:=3/4) (by norm_num) (by norm_num) (fun _ _=>rfl)

theorem covariantVacuumPeriodic : CirclePeriodicGraph covariantVacuumGraph:=fun _ _=>rfl

theorem covariant_vacuum_measured_graph_zero:
    measuredGraphHeight covariantVacuumGraph=(fun _=>0) ∧
    measuredGraphR covariantVacuumGraph=(fun _=>0) ∧
    measuredGraphA covariantVacuumGraph=(fun _=>0) := by
  refine ⟨rfl,?_,?_⟩
  · funext x; simp [measuredGraphR,graphRadial,covariantVacuumGraph]
  · funext x; change deriv (fun _ : ℝ=>0) x.2=0; simp

theorem covariant_vacuum_temporal_bounds : FixedSpatialTemporalBounds covariantVacuumGraph 0 1 1 := by
  obtain ⟨H,R,A⟩:=covariant_vacuum_measured_graph_zero
  refine ⟨covariantVacuumPhysical,le_rfl,zero_lt_one,zero_lt_one,?_,?_,?_⟩
  · unfold spatialGraphScaledSlopeBound
    rw [R,A]
    exact ae_of_all _ fun x=>by simp [K]
  · rw [H]; exact ae_of_all _ fun x=>by norm_num [redshift]
  · rw [H]; exact ae_of_all _ fun x=>by norm_num [redshift]

theorem covariant_vacuum_regular_model:
    RegularTemporalChartModel covariantVacuumGraph (0:DiskEnergyHilbert)
      covariantVacuumField covariantVacuumField covariantVacuumField covariantVacuumField covariantVacuumField := by
  obtain ⟨H,R,A⟩:=covariant_vacuum_measured_graph_zero
  have C:ContDiff ℝ 3 covariantVacuumField:=contDiff_const
  have P:CirclePeriodicGraph (compactChartGraph covariantVacuumField):=fun _ _=>rfl
  refine ⟨C,C,C,C,C,P,P,P,P,P,?_,?_,?_,?_,?_,?_⟩
  · rw [H];rfl
  · rw [R];rfl
  · rw [A];rfl
  · filter_upwards [Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=diskMeasure)] with x X
    change ((0:DiskGradientL2) x)/sqrt (radialWeight x.1)=0
    have E:(0:DiskGradientL2) x=0:=X
    rw [E,zero_div]
  · filter_upwards [Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=diskMeasure)] with x X
    change ((0:DiskGradientL2) x)/sqrt (angularWeight x.1)=0
    have E:(0:DiskGradientL2) x=0:=X
    rw [E,zero_div]
  · intro x T
    unfold regularTemporalDeterminant covariantVacuumField
    rw [static_limit]
    simp [K]

theorem covariant_vacuum_static_global_minimum {eps : ℝ} (E : 0<eps):
    ActualStaticPeriodicFinitePartMinimum covariantVacuumGraph (fun _=>0) eps := by
  intro g G P
  obtain ⟨_,R,A⟩:=covariant_vacuum_measured_graph_zero
  have Z:fullAreaDefect (measuredGraphR covariantVacuumGraph) (measuredGraphA covariantVacuumGraph) 1=0:=by
    rw [R,A]
    unfold fullAreaDefect subDensity density gramRoot K
    simp [base_root]
  have D:0≤fullAreaDefect (measuredGraphR g) (measuredGraphA g) 1:=by
    unfold fullAreaDefect
    apply integral_nonneg_of_ae
    filter_upwards [ae_actual_depth] with x T
    simp only [sqrt_one,one_mul]
    unfold subDensity density gramRoot
    have L:1≤sqrt (1+K x.1 (measuredGraphR g x) (measuredGraphA g x)):=by
      calc
        (1:ℝ)=sqrt 1:=sqrt_one.symm
        _≤_:=sqrt_le_sqrt (le_add_of_nonneg_right (K_nonneg T _ _))
    have E0:K x.1 0 0=0:=by simp [K]
    rw [E0,add_zero,sqrt_one]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right L (sq_nonneg x.1))
  unfold actualAffineShapeEntropy affineSourceValue
  simp only [zero_mul,integral_zero,Z,zero_div,add_zero]
  exact div_nonneg D E.le

theorem actual_covariant_vacuum_saddle_exists:
    ActualCovariantLocalSpatialMinimum covariantVacuumGraph (0:DiskEnergyHilbert) (fun _=>0) 1 ∧
    (0:periodicPhysicalClosure covariantVacuumPhysical covariantVacuumPeriodic)∈
      periodicTemporalDomain covariantVacuumPhysical covariantVacuumPeriodic ∧
      ∀w∈periodicTemporalDomain covariantVacuumPhysical covariantVacuumPeriodic,
        actualWeakTemporalNegativeScore covariantVacuumPhysical covariantVacuumPeriodic 0 0 0≤
          actualWeakTemporalNegativeScore covariantVacuumPhysical covariantVacuumPeriodic 0 0 w :=
  actual_covariant_time_reflection_saddle_of_static_minimum covariant_vacuum_temporal_bounds covariantVacuumPeriodic
    covariant_vacuum_regular_model continuous_const 0 zero_lt_one (covariant_vacuum_static_global_minimum zero_lt_one)

#print axioms actual_covariant_vacuum_saddle_exists
end AdS4CFT3.DiskQES.Covariant
