import AdS4CFT3.DiskQESCovariantTemporalMaximumScaleWork

/-! # Integrable exact covariant temporal conjugate size at an optimum

In the physical t-rescaled positive-definite temporal Gram
metric the true conjugate norm is sqrt(αQ)/(t sqrt D).
This may be large near the null boundary. Actual finite scale
work controls this norm in L¹ without a uniform gap: where
sqrt(αQ)/t≥1/2 the conjugate size is at most twice the scale
work, and otherwise D≥3/4. This gives a genuine integrable
temporal momentum pairing bound for bounded physical tests,
not an unsupported L²-current or all-H¹ Euler claim.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

def temporalDualSize (t h p q a b : ℝ):ℝ:=
  sqrt (redshift h*temporalQuadratic t p q a b)/(t*sqrt (determinant t h p q a b))

theorem temporal_dual_size_bounded_by_scale_work {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b : ℝ) (D : 0<determinant t h p q a b):
    temporalDualSize t h p q a b≤
      2+2*(redshift h*temporalQuadratic t p q a b/(t^2*sqrt (determinant t h p q a b))) := by
  let y:=redshift h*temporalQuadratic t p q a b
  let d:=determinant t h p q a b
  have Y:0≤y:=mul_nonneg (temporal_redshift_positive h).le (temporal_quadratic_nonneg T _ _ _ _)
  have D0:0<sqrt d:=sqrt_pos.mpr D
  let x:=sqrt y/t
  have X:0≤x:=div_nonneg (sqrt_nonneg _) T.1.le
  have A:x^2=y/t^2:=by unfold x;rw [div_pow,sq_sqrt Y]
  have E:temporalDualSize t h p q a b=x/sqrt d:=by unfold temporalDualSize x y d;ring
  have F:y/(t^2*sqrt d)=x^2/sqrt d:=by rw [A];ring
  rw [E]
  change x/sqrt d≤2+2*(y/(t^2*sqrt d))
  rw [F]
  by_cases Z:1/2≤x
  · have L:x≤2*x^2:=by nlinarith only [mul_nonneg X (sub_nonneg.mpr Z)]
    have W:=div_le_div_of_nonneg_right L D0.le
    rw [mul_div_assoc] at W
    linarith only [W]
  · have V:x<1/2:=lt_of_not_ge Z
    have C:x^2≤1/4:=by nlinarith only [mul_nonneg (sub_nonneg.mpr V.le) (show 0≤(1/2:ℝ)+x by linarith only [X])]
    have G:y/t^2≤1/4:=A ▸ C
    have G0:y≤1/4:=by
      have J: y≤(1/4:ℝ)*t^2:=(div_le_iff₀ (sq_pos_of_pos T.1)).mp G
      exact J.trans (by nlinarith only [pow_le_one₀ T.1.le T.2.le (n:=2)])
    have K0:d=spatialGramFactor t p q-y:=temporal_determinant_exact t h p q a b
    have K1:1≤spatialGramFactor t p q:=by unfold spatialGramFactor;linarith only [K_nonneg T p q]
    have K2:(1/4:ℝ)≤d:=by linarith only [K0,K1,G0]
    have H:(1/2:ℝ)≤sqrt d:=by
      apply (le_sqrt (by norm_num : (0:ℝ)≤1/2) (by linarith only [K2] : 0≤d)).mpr
      norm_num
      exact K2
    have J:x/sqrt d≤1:=(div_le_one D0).mpr (V.le.trans H)
    have NN:0≤x^2/sqrt d:=div_nonneg (sq_nonneg _) D0.le
    linarith only [J,NN]

def weakTemporalDualSize (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  temporalDualSize x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x)
    (weakUnweightedR u x) (weakUnweightedA u x)

theorem weak_temporal_dual_size_aemeasurable {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (u : DiskEnergyHilbert):
    AEMeasurable (weakTemporalDualSize h u) diskMeasure := by
  have C:AEMeasurable (fun x:ℝ×ℝ=>spatialGramFactor x.1 (measuredGraphR h x) (measuredGraphA h x)) diskMeasure:=by
    have B:Measurable (fun x:ℝ×ℝ=>ang x.1):=by unfold ang;fun_prop
    unfold spatialGramFactor K
    exact aemeasurable_const.add ((B.aemeasurable.mul (H.measuredR.pow_const (2:ℕ))).add
      ((H.measuredA.pow_const (2:ℕ)).div B.aemeasurable))
  have D:=weak_temporal_determinant_aemeasurable H u
  have Q:AEMeasurable (fun x:ℝ×ℝ=>redshift (measuredGraphHeight h x)*
      temporalQuadratic x.1 (measuredGraphR h x) (measuredGraphA h x) (weakUnweightedR u x) (weakUnweightedA u x)) diskMeasure:=by
    have E:=C.sub D
    apply E.congr
    exact ae_of_all _ fun x=>by
      change spatialGramFactor x.1 (measuredGraphR h x) (measuredGraphA h x)-
        determinant x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x)
          (weakUnweightedR u x) (weakUnweightedA u x)=_
      rw [temporal_determinant_exact]
      unfold spatialGramFactor
      ring
  unfold weakTemporalDualSize temporalDualSize
  exact (continuous_sqrt.measurable.comp_aemeasurable Q).div (measurable_fst.aemeasurable.mul
    (continuous_sqrt.measurable.comp_aemeasurable D))

theorem actual_fixed_spatial_temporal_maximum_dual_size_integrable {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (u : periodicPhysicalClosure S.shape P) (U : u∈periodicTemporalDomain S.shape P)
    (M : ∀v∈periodicTemporalDomain S.shape P,
      actualWeakTemporalNegativeScore S.shape P F eps u≤actualWeakTemporalNegativeScore S.shape P F eps v):
    Integrable (weakTemporalDualSize h u.1) diskMeasure := by
  have D:=actual_fixed_spatial_temporal_maximum_positive_gap S P F eps u U M
  have I:Integrable (fun x=>2+2*weakTemporalScaleWorkDensity h u.1 x) diskMeasure:=
    (integrable_const 2).add ((actual_fixed_spatial_temporal_maximum_scale_work_bound S P F eps u U M).1.const_mul 2)
  apply I.mono' (weak_temporal_dual_size_aemeasurable S.shape u.1).aestronglyMeasurable
  filter_upwards [D,ae_actual_depth] with x G T
  have N:0≤weakTemporalDualSize h u.1 x:=by
    unfold weakTemporalDualSize temporalDualSize
    exact div_nonneg (sqrt_nonneg _) (mul_nonneg T.1.le (sqrt_nonneg _))
  rw [Real.norm_of_nonneg N]
  exact temporal_dual_size_bounded_by_scale_work T _ _ _ _ _ G

#print axioms actual_fixed_spatial_temporal_maximum_dual_size_integrable
end AdS4CFT3.DiskQES.Covariant
