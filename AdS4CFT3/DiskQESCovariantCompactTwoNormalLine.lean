import AdS4CFT3.DiskQESCovariantCompactVariationAnalysis
import AdS4CFT3.DiskQESCovariantRegularTemporalChartModel

/-! # Actual compact two-normal covariant area variation

Simultaneous physical spatial and temporal chart tests vary
the measured spatial logarithmic height, both spatial jets
and both temporal jets. On any compact interior collar the
actual strict determinant gives a uniform positive parameter
strip. The exact nonlinear density and its five-jet first
variation are continuous on that strip, so the restricted
integral is genuinely differentiable with the explicit
covariant normal momenta and height force.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def covariantVariedChart (f g : ℝ×ℝ→ℝ) (z : ℝ×(ℝ×ℝ)):ℝ:=f z.2+z.1*g z.2

def covariantChartLineDeterminant (H P Q R A ψ χ : ℝ×ℝ→ℝ) (z : ℝ×(ℝ×ℝ)):ℝ:=
  determinant z.2.1 (covariantVariedChart H ψ z) (covariantVariedChart P (compactChartPartialR ψ) z)
    (covariantVariedChart Q (compactChartPartialA ψ) z) (covariantVariedChart R (compactChartPartialR χ) z)
    (covariantVariedChart A (compactChartPartialA χ) z)

def covariantChartLineArea (H P Q R A ψ χ : ℝ×ℝ→ℝ) (z : ℝ×(ℝ×ℝ)):ℝ:=
  temporalFixedSpatialAreaDensity z.2.1 (covariantVariedChart H ψ z) (covariantVariedChart P (compactChartPartialR ψ) z)
    (covariantVariedChart Q (compactChartPartialA ψ) z) (covariantVariedChart R (compactChartPartialR χ) z)
    (covariantVariedChart A (compactChartPartialA χ) z)

def covariantChartLineDerivative (H P Q R A ψ χ : ℝ×ℝ→ℝ) (z : ℝ×(ℝ×ℝ)):ℝ:=
  covariantNormalFirstVariationDensity z.2.1 (covariantVariedChart H ψ z) (covariantVariedChart P (compactChartPartialR ψ) z)
    (covariantVariedChart Q (compactChartPartialA ψ) z) (covariantVariedChart R (compactChartPartialR χ) z)
    (covariantVariedChart A (compactChartPartialA χ) z)
    (ψ z.2) (compactChartPartialR ψ z.2) (compactChartPartialA ψ z.2)
    (compactChartPartialR χ z.2) (compactChartPartialA χ z.2)

theorem covariant_varied_chart_continuous {f g : ℝ×ℝ→ℝ} (F : Continuous f) (G : Continuous g):
    Continuous (covariantVariedChart f g):=
  (F.comp continuous_snd).add (continuous_fst.mul (G.comp continuous_snd))

theorem covariant_chart_line_det_continuousAt {H P Q R A ψ χ : ℝ×ℝ→ℝ}
    (CH : Continuous H) (CP : Continuous P) (CQ : Continuous Q) (CR : Continuous R) (CA : Continuous A)
    (Cψ : ContDiff ℝ 2 ψ) (Cχ : ContDiff ℝ 2 χ)
    {z : ℝ×(ℝ×ℝ)} (T : z.2.1∈Ioo (0:ℝ) 1):
    ContinuousAt (covariantChartLineDeterminant H P Q R A ψ χ) z := by
  obtain ⟨ψR,ψA⟩:=compact_chart_partials_differentiable Cψ
  obtain ⟨χR,χA⟩:=compact_chart_partials_differentiable Cχ
  have H0:ContinuousAt (covariantVariedChart H ψ) z:=(covariant_varied_chart_continuous CH Cψ.continuous).continuousAt
  have P0:ContinuousAt (covariantVariedChart P (compactChartPartialR ψ)) z:=(covariant_varied_chart_continuous CP ψR.continuous).continuousAt
  have Q0:ContinuousAt (covariantVariedChart Q (compactChartPartialA ψ)) z:=(covariant_varied_chart_continuous CQ ψA.continuous).continuousAt
  have R0:ContinuousAt (covariantVariedChart R (compactChartPartialR χ)) z:=(covariant_varied_chart_continuous CR χR.continuous).continuousAt
  have A0:ContinuousAt (covariantVariedChart A (compactChartPartialA χ)) z:=(covariant_varied_chart_continuous CA χA.continuous).continuousAt
  have V:ContinuousAt (fun z:ℝ×(ℝ×ℝ)=>ang z.2.1) z:=by unfold ang;fun_prop
  have α:ContinuousAt (fun z=>redshift (covariantVariedChart H ψ z)) z:=by unfold redshift;exact (Real.continuous_exp.continuousAt.comp H0.neg).pow 2
  have K1:ContinuousAt (fun z=>K z.2.1 (covariantVariedChart P (compactChartPartialR ψ) z)
      (covariantVariedChart Q (compactChartPartialA ψ) z)) z:=
    (V.mul (P0.pow 2)).add ((Q0.pow 2).div V (ang_pos T).ne')
  have K2:ContinuousAt (fun z=>K z.2.1 (covariantVariedChart R (compactChartPartialR χ) z)
      (covariantVariedChart A (compactChartPartialA χ) z)) z:=
    (V.mul (R0.pow 2)).add ((A0.pow 2).div V (ang_pos T).ne')
  have J:ContinuousAt (fun z=>minor (covariantVariedChart P (compactChartPartialR ψ) z)
    (covariantVariedChart Q (compactChartPartialA ψ) z) (covariantVariedChart R (compactChartPartialR χ) z)
    (covariantVariedChart A (compactChartPartialA χ) z)) z:=(P0.mul A0).sub (Q0.mul R0)
  unfold covariantChartLineDeterminant determinant
  exact ((continuousAt_const.add K1).sub (α.mul K2)).sub (α.mul (J.pow 2))

theorem covariant_chart_line_area_continuousAt {H P Q R A ψ χ : ℝ×ℝ→ℝ}
    (CH : Continuous H) (CP : Continuous P) (CQ : Continuous Q) (CR : Continuous R) (CA : Continuous A)
    (Cψ : ContDiff ℝ 2 ψ) (Cχ : ContDiff ℝ 2 χ)
    {z : ℝ×(ℝ×ℝ)} (T : z.2.1∈Ioo (0:ℝ) 1):
    ContinuousAt (covariantChartLineArea H P Q R A ψ χ) z := by
  have E:=covariant_chart_line_det_continuousAt CH CP CQ CR CA Cψ Cχ T
  exact (continuous_sqrt.continuousAt.comp E).div ((continuous_fst.comp continuous_snd).continuousAt.pow 2)
    (sq_pos_of_pos T.1).ne'

set_option maxHeartbeats 600000 in
theorem covariant_chart_line_derivative_continuousAt {H P Q R A ψ χ : ℝ×ℝ→ℝ}
    (CH : Continuous H) (CP : Continuous P) (CQ : Continuous Q) (CR : Continuous R) (CA : Continuous A)
    (Cψ : ContDiff ℝ 2 ψ) (Cχ : ContDiff ℝ 2 χ)
    {z : ℝ×(ℝ×ℝ)} (T : z.2.1∈Ioo (0:ℝ) 1) (D : 0<covariantChartLineDeterminant H P Q R A ψ χ z):
    ContinuousAt (covariantChartLineDerivative H P Q R A ψ χ) z := by
  obtain ⟨ψR,ψA⟩:=compact_chart_partials_differentiable Cψ
  obtain ⟨χR,χA⟩:=compact_chart_partials_differentiable Cχ
  have H0:ContinuousAt (covariantVariedChart H ψ) z:=(covariant_varied_chart_continuous CH Cψ.continuous).continuousAt
  have P0:ContinuousAt (covariantVariedChart P (compactChartPartialR ψ)) z:=(covariant_varied_chart_continuous CP ψR.continuous).continuousAt
  have Q0:ContinuousAt (covariantVariedChart Q (compactChartPartialA ψ)) z:=(covariant_varied_chart_continuous CQ ψA.continuous).continuousAt
  have R0:ContinuousAt (covariantVariedChart R (compactChartPartialR χ)) z:=(covariant_varied_chart_continuous CR χR.continuous).continuousAt
  have A0:ContinuousAt (covariantVariedChart A (compactChartPartialA χ)) z:=(covariant_varied_chart_continuous CA χA.continuous).continuousAt
  have V:ContinuousAt (fun z:ℝ×(ℝ×ℝ)=>ang z.2.1) z:=by unfold ang;fun_prop
  have α:ContinuousAt (fun z=>redshift (covariantVariedChart H ψ z)) z:=by unfold redshift;exact (Real.continuous_exp.continuousAt.comp H0.neg).pow 2
  have K2:ContinuousAt (fun z=>K z.2.1 (covariantVariedChart R (compactChartPartialR χ) z)
      (covariantVariedChart A (compactChartPartialA χ) z)) z:=
    (V.mul (R0.pow 2)).add ((A0.pow 2).div V (ang_pos T).ne')
  have J:ContinuousAt (fun z=>minor (covariantVariedChart P (compactChartPartialR ψ) z)
    (covariantVariedChart Q (compactChartPartialA ψ) z) (covariantVariedChart R (compactChartPartialR χ) z)
    (covariantVariedChart A (compactChartPartialA χ) z)) z:=(P0.mul A0).sub (Q0.mul R0)
  have Z:=covariant_chart_line_det_continuousAt CH CP CQ CR CA Cψ Cχ T
  have Z0:ContinuousAt (fun z=>sqrt (covariantChartLineDeterminant H P Q R A ψ χ z)) z:=continuous_sqrt.continuousAt.comp Z
  have Z1:sqrt (covariantChartLineDeterminant H P Q R A ψ χ z)≠0:=(sqrt_pos.mpr D).ne'
  have K0:ContinuousAt (fun z=>temporalQuadratic z.2.1 (covariantVariedChart P (compactChartPartialR ψ) z)
    (covariantVariedChart Q (compactChartPartialA ψ) z) (covariantVariedChart R (compactChartPartialR χ) z)
    (covariantVariedChart A (compactChartPartialA χ) z)) z:=K2.add (J.pow 2)
  have FR:ContinuousAt (fun z=>temporalMatrixRadial z.2.1 (covariantVariedChart P (compactChartPartialR ψ) z)
    (covariantVariedChart Q (compactChartPartialA ψ) z) (covariantVariedChart R (compactChartPartialR χ) z)
    (covariantVariedChart A (compactChartPartialA χ) z)) z:=by
    unfold temporalMatrixRadial temporal11 temporal12
    exact ((V.add (Q0.pow 2)).mul R0).add ((P0.neg.mul Q0).mul A0)
  have FA:ContinuousAt (fun z=>temporalMatrixAngular z.2.1 (covariantVariedChart P (compactChartPartialR ψ) z)
    (covariantVariedChart Q (compactChartPartialA ψ) z) (covariantVariedChart R (compactChartPartialR χ) z)
    (covariantVariedChart A (compactChartPartialA χ) z)) z:=by
    unfold temporalMatrixAngular temporal12 temporal22
    exact ((P0.neg.mul Q0).mul R0).add (((continuousAt_const.div V (ang_pos T).ne').add (P0.pow 2)).mul A0)
  have SR:ContinuousAt (fun z=>spatialConjugateMomentumR z.2.1 (covariantVariedChart H ψ z)
    (covariantVariedChart P (compactChartPartialR ψ) z) (covariantVariedChart Q (compactChartPartialA ψ) z)
    (covariantVariedChart R (compactChartPartialR χ) z) (covariantVariedChart A (compactChartPartialA χ) z)) z:=
    ((V.mul P0).sub ((α.mul A0).mul J)).div Z0 Z1
  have SA:ContinuousAt (fun z=>spatialConjugateMomentumA z.2.1 (covariantVariedChart H ψ z)
    (covariantVariedChart P (compactChartPartialR ψ) z) (covariantVariedChart Q (compactChartPartialA ψ) z)
    (covariantVariedChart R (compactChartPartialR χ) z) (covariantVariedChart A (compactChartPartialA χ) z)) z:=
    ((Q0.div V (ang_pos T).ne').add ((α.mul R0).mul J)).div Z0 Z1
  have SH:ContinuousAt (fun z=>explicitSpatialHeightForce z.2.1 (covariantVariedChart H ψ z)
    (covariantVariedChart P (compactChartPartialR ψ) z) (covariantVariedChart Q (compactChartPartialA ψ) z)
    (covariantVariedChart R (compactChartPartialR χ) z) (covariantVariedChart A (compactChartPartialA χ) z)) z:=(α.mul K0).div Z0 Z1
  unfold covariantChartLineDerivative covariantNormalFirstVariationDensity
  exact (((((SH.mul (Cψ.continuous.comp continuous_snd).continuousAt).add
      (SR.mul (ψR.continuous.comp continuous_snd).continuousAt)).add
      (SA.mul (ψA.continuous.comp continuous_snd).continuousAt)).sub
      (((α.mul FR).mul (χR.continuous.comp continuous_snd).continuousAt).div Z0 Z1)).sub
      (((α.mul FA).mul (χA.continuous.comp continuous_snd).continuousAt).div Z0 Z1)).div
    ((continuous_fst.comp continuous_snd).continuousAt.pow 2) (sq_pos_of_pos T.1).ne'

theorem covariant_chart_line_zero_det (H P Q R A ψ χ : ℝ×ℝ→ℝ) (x : ℝ×ℝ):
    covariantChartLineDeterminant H P Q R A ψ χ (0,x)=regularTemporalDeterminant H P Q R A x := by
  unfold covariantChartLineDeterminant covariantVariedChart regularTemporalDeterminant
  simp

#print axioms covariant_chart_line_derivative_continuousAt
end AdS4CFT3.DiskQES.Covariant
