import AdS4CFT3.DiskQESCovariantTemporalWeakMaximum
import AdS4CFT3.DiskQESCovariantWeakTemporalScale

/-! # The actual fixed-spatial temporal maximizer is strictly spacelike a.e.

An optimum cannot remain null on a positive physical measure set.
Scaling its actual weak temporal gradient by 1−s is feasible,
and on the actual saturated set loss decreases by at least √s.
The total affine state work changes only linearly in s. The
actual optimality inequality, then s→0+, forces the measure
of the saturation set to vanish. This proves positive
determinant almost everywhere for the original nonlinear
temporal norm maximizer, without a uniform-spacelike gap
or a classical regularity claim.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem actual_fixed_spatial_temporal_maximum_positive_gap {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (u : periodicPhysicalClosure S.shape P) (U : u∈periodicTemporalDomain S.shape P)
    (M : ∀v∈periodicTemporalDomain S.shape P,
      actualWeakTemporalNegativeScore S.shape P F eps u≤actualWeakTemporalNegativeScore S.shape P F eps v):
    ∀ᵐx ∂diskMeasure,0<weakTemporalDeterminant h u.1 x := by
  let D:=weakTemporalDeterminant h u.1
  have DM:=weak_temporal_determinant_aemeasurable S.shape u.1
  let e:=(fun x=>DM.mk D x)
  let E:={x:ℝ×ℝ | e x=0}
  have EM:MeasurableSet E:=measurableSet_eq_fun DM.measurable_mk measurable_const
  have DX:D=ᵐ[diskMeasure] e:=DM.ae_eq_mk
  let m:=diskMeasure.real E
  have M0:0≤m:=measureReal_nonneg
  let W:=eps*inner ℝ F (periodicHeightOperator S.shape P u)
  have I0:=actual_weak_temporal_loss_integrable S U
  have B0:∀s∈Ioc (0:ℝ) 1,m*sqrt s≤s*W:=by
    intro s T
    let v:periodicPhysicalClosure S.shape P:=(1-s) • u
    have V:v∈periodicTemporalDomain S.shape P:=weak_temporal_scaled_feasible U T.1.le T.2
    have I:=actual_weak_temporal_loss_integrable S V
    let g:=E.indicator (fun _ : ℝ×ℝ=>sqrt s)
    have J:Integrable g diskMeasure:=(integrable_const _).indicator EM
    have L:=weak_temporal_scale_loss_gain (h:=h) (u:=u.1) T.1.le T.2
    have K:(∫x,g x ∂diskMeasure)≤actualWeakTemporalLoss h u.1-actualWeakTemporalLoss h v.1:=by
      have G:∀ᵐx ∂diskMeasure,g x≤weakTemporalLossDensity h u.1 x-weakTemporalLossDensity h v.1 x:=by
        filter_upwards [L,DX] with x X Y
        change g x≤weakTemporalLossDensity h u.1 x-weakTemporalLossDensity h ((1-s) • u.1) x
        by_cases Z:x∈E
        · unfold g;rw [indicator_of_mem Z]
          exact X.2 (Y.trans Z)
        · unfold g;rw [indicator_of_notMem Z]
          exact X.1
      have Q:=integral_mono_ae J (I0.sub I) G
      change (∫x,g x ∂diskMeasure)≤∫x,weakTemporalLossDensity h u.1 x-weakTemporalLossDensity h v.1 x ∂diskMeasure at Q
      rw [integral_sub I0 I] at Q
      exact Q
    have E0:(∫x,g x ∂diskMeasure)=m*sqrt s:=by
      unfold g
      rw [integral_indicator EM,integral_const]
      simp only [Measure.restrict_apply_univ,smul_eq_mul,Measure.real,m]
    rw [E0] at K
    have O:=M v V
    have Q:periodicHeightOperator S.shape P v=(1-s) • periodicHeightOperator S.shape P u:=by
      unfold v;rw [map_smul]
    unfold actualWeakTemporalNegativeScore at O
    rw [Q,real_inner_smul_right,←mul_assoc eps (1-s),mul_comm eps (1-s),mul_assoc (1-s) eps] at O
    change actualWeakTemporalLoss h u.1-W≤
      actualWeakTemporalLoss h v.1-(1-s)*W at O
    linarith only [K,O]
  have L:∀ᶠs in 𝓝[>] (0:ℝ),m≤sqrt s*W:=by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s T
    have B:=B0 s (Ioo_subset_Ioc_self T)
    have E:0<sqrt s:=sqrt_pos.mpr T.1
    have Q:m*sqrt s≤sqrt s*(sqrt s*W):=by
      rw [←mul_assoc,←pow_two,sq_sqrt T.1.le];exact B
    exact le_of_mul_le_mul_left (by rw [mul_comm (sqrt s) m];exact Q) E
  have T:Tendsto (fun s:ℝ=>sqrt s*W) (𝓝[>] 0) (𝓝 0):=by
    have B:Tendsto (fun s:ℝ=>sqrt s*W) (𝓝[>] 0) (𝓝 (sqrt 0*W)):=
      ((continuous_sqrt.mul continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    simpa only [sqrt_zero,zero_mul] using B
  have Z:m=0:=le_antisymm (ge_of_tendsto T L) M0
  have E0:diskMeasure E=0:=by
    have N:diskMeasure E≠⊤:=measure_ne_top _ _
    have A:(diskMeasure E).toReal=0:=Z
    have H:=ENNReal.ofReal_toReal N
    rw [A,ENNReal.ofReal_zero] at H
    exact H.symm
  have Q:∀ᵐx ∂diskMeasure,x∉E:=by
    apply ae_iff.mpr
    simp only [not_not]
    change diskMeasure E=0
    exact E0
  change ∀ᵐx ∂diskMeasure,0≤D x at U
  filter_upwards [DX,Q,U] with x V W N
  change 0<D x
  exact lt_of_le_of_ne N (by intro X;apply W;change e x=0;exact V.symm.trans X.symm)

#print axioms actual_fixed_spatial_temporal_maximum_positive_gap
end AdS4CFT3.DiskQES.Covariant
