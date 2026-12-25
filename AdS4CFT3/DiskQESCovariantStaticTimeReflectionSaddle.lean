import AdS4CFT3.DiskQESCovariantCoupledNormalEuler
import AdS4CFT3.DiskQESCovariantTemporalUnforcedMaximum
import AdS4CFT3.DiskQESAngularWeakAffineEntropyLimit

/-! # A genuine sufficient condition for the time-reflection-symmetric saddle

With absent affine temporal work, the actual fixed-spatial
temporal maximum is exactly the zero gradient. The genuine
covariant physical-z area there is the static physical-z
area, for every spatial graph and cutoff. Moreover an actual
static periodic physical renormalized-area-plus-state global
minimum gives the actual compact physical-z spatial local
minimum under regular static representatives: the compact
line area difference is exactly cutoff independent below
one common physical-z threshold. Its value equals the
difference of the true static finite parts, not an assumed
renormalized variation. This gives a real sufficient
condition for the covariant local saddle without claiming
it for general nonzero temporal forcing.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem actual_covariant_zero_temporal_cut_eq_static (h : ℝ→ℝ→ℝ) (p : ℝ):
    weakTemporalCovariantCutArea p h (0:DiskEnergyHilbert)=
      fullPhysicalArea p (measuredGraphHeight h) (measuredGraphR h) (measuredGraphA h) := by
  have Z:weakTemporalCovariantAreaDensity h (0:DiskEnergyHilbert)=ᵐ[diskMeasure]
    (fun x=>density x.1 (measuredGraphR h x) (measuredGraphA h x)):=by
    filter_upwards [Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=diskMeasure)] with x Y
    have X:(0:DiskGradientL2) x=0:=Y
    unfold weakTemporalCovariantAreaDensity weakTemporalDeterminant weakUnweightedR weakUnweightedA
    change sqrt (determinant x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x)
      ((0:DiskGradientL2) x/sqrt (radialWeight x.1)) ((0:DiskGradientL2) x/sqrt (angularWeight x.1)))/x.1^2=_
    rw [X,zero_div,zero_div,static_limit]
    rfl
  unfold weakTemporalCovariantCutArea fullPhysicalArea
  exact integral_congr_ae (Z.filter_mono (ae_mono Measure.restrict_le_self))

theorem actual_covariant_unforced_temporal_zero_maximum {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h) (F : DiskGradientL2):
    (0:periodicPhysicalClosure S.shape P0)∈periodicTemporalDomain S.shape P0 ∧
      ∀w:(periodicPhysicalClosure S.shape P0),w∈periodicTemporalDomain S.shape P0→
        actualWeakTemporalNegativeScore S.shape P0 F 0 0≤actualWeakTemporalNegativeScore S.shape P0 F 0 w := by
  refine ⟨weak_temporal_zero_feasible h,?_⟩
  intro w W
  have A:=actual_weak_temporal_loss_coercive S W
  have C:0≤lo/(2*sqrt (1+B)):=div_nonneg S.redshiftLowerPos.le (by positivity)
  have N:0≤actualWeakTemporalLoss h w.1:=(mul_nonneg C (sq_nonneg ‖w.1‖)).trans A
  unfold actualWeakTemporalNegativeScore
  simp only [zero_mul,sub_zero]
  change actualWeakTemporalLoss h (0:DiskEnergyHilbert)≤actualWeakTemporalLoss h w.1
  rw [actual_weak_temporal_loss_zero]
  exact N

def ActualStaticPeriodicFinitePartMinimum (h : ℝ→ℝ→ℝ) (F : ℝ×ℝ→ℝ) (eps : ℝ):Prop:=
  ∀g:ℝ→ℝ→ℝ,PhysicalFiniteGraph g→CirclePeriodicGraph g→
    actualAffineShapeEntropy F h eps≤actualAffineShapeEntropy F g eps

theorem actual_affine_compact_spatial_line_work {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {ψ F : ℝ×ℝ→ℝ} (Cψ : ContDiff ℝ 2 ψ) (Pψ : CirclePeriodicGraph (compactChartGraph ψ))
    {a b : ℝ} (A0 : 0<a) (B0 : b<1) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0)
    (CF : Continuous F) (s : ℝ):
    affineSourceValue F (physicalCovariantSpatialLine h ψ s)=affineSourceValue F h+s*(∫x,F x*ψ x ∂diskMeasure) := by
  let G:=compact_chart_trial_physical Cψ Pψ A0 B0 Z
  have IF:=actual_prescribed_continuous_source_disk_memLp CF
  have IH:Integrable (fun x=>F x*measuredGraphHeight h x) diskMeasure:=IF.integrable_mul (physical_graph_height_memLp H0)
  have Iψ:Integrable (fun x=>F x*ψ x) diskMeasure:=IF.integrable_mul (physical_graph_height_memLp G)
  unfold affineSourceValue
  have E:(fun x=>F x*measuredGraphHeight (physicalCovariantSpatialLine h ψ s) x)=
      (fun x=>F x*measuredGraphHeight h x+s*(F x*ψ x)):=by
    funext x
    unfold physicalCovariantSpatialLine sumPhysicalGraph scalePhysicalGraph measuredGraphHeight compactChartGraph
    ring
  rw [E,integral_add IH (Iψ.const_mul s),integral_const_mul]

set_option maxHeartbeats 650000 in
theorem actual_static_finite_part_minimum_covariant_spatial_local {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h)
    {H P Q : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h (0:DiskEnergyHilbert) H P Q (fun _=>0) (fun _=>0))
    {F : ℝ×ℝ→ℝ} (CF : Continuous F) {eps : ℝ} (E0 : 0<eps)
    (Min : ActualStaticPeriodicFinitePartMinimum h F eps):
    ActualCovariantLocalSpatialMinimum h (0:DiskEnergyHilbert) F eps := by
  intro ψ Cψ Pψ a b A0 B0 AB Z
  let χ:=fun _ : ℝ×ℝ=>(0:ℝ)
  have Cχ:ContDiff ℝ 2 χ:=contDiff_const
  have Pχ:CirclePeriodicGraph (compactChartGraph χ):=fun _ _=>rfl
  have Zχ:∀x:ℝ×ℝ,x.1∉Icc a b→χ x=0:=fun _ _=>rfl
  let G:=compact_chart_trial_physical Cχ Pχ A0 B0 Zχ
  have E:∀s,physicalCovariantTemporalLine (0:DiskEnergyHilbert) G s=0:=fun s=>by
    unfold physicalCovariantTemporalLine
    rw [covariant_zero_physical_gradient G,smul_zero,add_zero]
  obtain ⟨δ,δ0,p0,p0pos,_,D,_⟩:=actual_covariant_physical_compact_normal_variation S
    (weak_temporal_zero_feasible h) M Cψ Cχ A0 B0 Pψ Pχ Z Zχ
  refine ⟨p0,p0pos,?_⟩
  intro p Pp
  have hZ:physicalCovariantSpatialLine h ψ 0=h:=by
    funext t φ; simp [physicalCovariantSpatialLine,sumPhysicalGraph,scalePhysicalGraph]
  change ∀ᶠs in 𝓝 (0:ℝ),
    weakTemporalCovariantCutArea p (physicalCovariantSpatialLine h ψ 0) (0:DiskEnergyHilbert)+0*(∫x,eps*F x*ψ x ∂diskMeasure)≤
      weakTemporalCovariantCutArea p (physicalCovariantSpatialLine h ψ s) (0:DiskEnergyHilbert)+s*(∫x,eps*F x*ψ x ∂diskMeasure)
  rw [hZ]
  filter_upwards [Icc_mem_nhds (neg_neg_of_pos δ0) δ0] with s Ts
  let h1:=physicalCovariantSpatialLine h ψ s
  let K:=Icc a b×ˢIcc (0:ℝ) (2*π)
  let c:=(∫x in K,covariantChartLineArea H P Q (fun _=>0) (fun _=>0) ψ χ (s,x) ∂diskMeasure)-
      (∫x in K,covariantChartLineArea H P Q (fun _=>0) (fun _=>0) ψ χ (0,x) ∂diskMeasure)
  have C:∀ε∈Ioo (0:ℝ) p0,weakTemporalCovariantCutArea ε h1 (0:DiskEnergyHilbert)-
    weakTemporalCovariantCutArea ε h (0:DiskEnergyHilbert)=c:=by
    intro ε Pε
    have Z0:=D s Ts ε Pε
    rw [E s] at Z0
    exact Z0
  let H1:=actual_covariant_spatial_line_physical S.shape Cψ Pψ A0 B0 Z s
  have P1:=actual_covariant_spatial_line_periodic P0 Pψ s
  have L0:=actual_affine_general_graph_cutoff F S.shape E0
  have L1:=actual_affine_general_graph_cutoff F H1 E0
  have L:actualAffineShapeEntropy F h eps≤actualAffineShapeEntropy F h1 eps:=Min h1 H1 P1
  have Work:=actual_affine_compact_spatial_line_work S.shape Cψ Pψ A0 B0 Z CF s
  have V0:Tendsto (fun ε=>actualAffinePhysicalEntropy F h1 eps ε-actualAffinePhysicalEntropy F h eps ε) (𝓝[>] (0:ℝ))
      (𝓝 (actualAffineShapeEntropy F h1 eps-actualAffineShapeEntropy F h eps)):=by
  
    have W:=L1.sub L0
    have E:(-2*π/eps+actualAffineShapeEntropy F h1 eps)-(-2*π/eps+actualAffineShapeEntropy F h eps)=actualAffineShapeEntropy F h1 eps-actualAffineShapeEntropy F h eps:=by ring
    change Tendsto (fun ε=>actualAffinePhysicalEntropy F h1 eps ε-actualAffinePhysicalEntropy F h eps ε) _
      (𝓝 ((-2*π/eps+actualAffineShapeEntropy F h1 eps)-(-2*π/eps+actualAffineShapeEntropy F h eps))) at W
    rw [E] at W;exact W
  have V1:Tendsto (fun ε=>actualAffinePhysicalEntropy F h1 eps ε-actualAffinePhysicalEntropy F h eps ε) (𝓝[>] (0:ℝ))
      (𝓝 (c/eps+s*(∫x,F x*ψ x ∂diskMeasure))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT p0pos] with ε Pε
    have X:=C ε Pε
    rw [actual_covariant_zero_temporal_cut_eq_static,actual_covariant_zero_temporal_cut_eq_static] at X
    unfold actualAffinePhysicalEntropy
    change c/eps+s*(∫x,F x*ψ x ∂diskMeasure)=_
    rw [Work]
    rw [←X]
    ring
  have Z0:=tendsto_nhds_unique V0 V1
  have Y:0≤c/eps+s*(∫x,F x*ψ x ∂diskMeasure):=by linarith only [Z0,L]
  have Q:=mul_nonneg E0.le Y
  have V:=C p Pp
  rw [show (fun x=>eps*F x*ψ x)=(fun x=>eps*(F x*ψ x)) by funext x;ring,integral_const_mul]
  have F0:eps*(c/eps+s*(∫x,F x*ψ x ∂diskMeasure))=c+s*(eps*(∫x,F x*ψ x ∂diskMeasure)):=by field_simp [E0.ne'] <;> ring
  rw [F0] at Q
  linarith only [Q,V]

theorem actual_covariant_time_reflection_saddle_of_static_minimum {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h)
    {H P Q : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h (0:DiskEnergyHilbert) H P Q (fun _=>0) (fun _=>0))
    {F : ℝ×ℝ→ℝ} (CF : Continuous F) (Fτ : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (L : ActualStaticPeriodicFinitePartMinimum h F eps):
    ActualCovariantLocalSpatialMinimum h (0:DiskEnergyHilbert) F eps ∧
    (0:periodicPhysicalClosure S.shape P0)∈periodicTemporalDomain S.shape P0 ∧
      (∀w∈periodicTemporalDomain S.shape P0,
        actualWeakTemporalNegativeScore S.shape P0 Fτ 0 0≤actualWeakTemporalNegativeScore S.shape P0 Fτ 0 w) :=
  ⟨actual_static_finite_part_minimum_covariant_spatial_local S P0 M CF E L,
    actual_covariant_unforced_temporal_zero_maximum S P0 Fτ⟩

#print axioms actual_covariant_time_reflection_saddle_of_static_minimum
end AdS4CFT3.DiskQES.Covariant
