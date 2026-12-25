import AdS4CFT3.DiskQESCovariantNormalHessianShift
import AdS4CFT3.DiskQESCovariantCompactTwoNormalLine

/-! # True twice differentiable physical collar area

For continuous actual normal chart fields and C² tests, a
strictly spacelike compact collar admits a uniform parameter
strip on which the actual Lorentzian normal density, first
variation and second variation are continuous. Twice applying
compact dominated differentiation gives the genuine integrated
second derivative, with only the actual strict chart assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def covariantChartLineHessian (H P Q R A ψ χ : ℝ×ℝ→ℝ) (z : ℝ×(ℝ×ℝ)):ℝ:=
  covariantNormalSecondVariationDensity z.2.1 (covariantVariedChart H ψ z)
    (covariantVariedChart P (compactChartPartialR ψ) z) (covariantVariedChart Q (compactChartPartialA ψ) z)
    (covariantVariedChart R (compactChartPartialR χ) z) (covariantVariedChart A (compactChartPartialA χ) z)
    (ψ z.2) (compactChartPartialR ψ z.2) (compactChartPartialA ψ z.2)
    (compactChartPartialR χ z.2) (compactChartPartialA χ z.2)

set_option maxHeartbeats 500000 in
theorem covariant_chart_line_hessian_continuousAt {H P Q R A ψ χ : ℝ×ℝ→ℝ}
    (CH : Continuous H) (CP : Continuous P) (CQ : Continuous Q) (CR : Continuous R) (CA : Continuous A)
    (Cψ : ContDiff ℝ 2 ψ) (Cχ : ContDiff ℝ 2 χ)
    {z : ℝ×(ℝ×ℝ)} (T : z.2.1∈Ioo (0:ℝ) 1) (D : 0<covariantChartLineDeterminant H P Q R A ψ χ z):
    ContinuousAt (covariantChartLineHessian H P Q R A ψ χ) z := by
  obtain ⟨ψR,ψA⟩:=compact_chart_partials_differentiable Cψ
  obtain ⟨χR,χA⟩:=compact_chart_partials_differentiable Cχ
  have H0:Continuous (covariantVariedChart H ψ):=covariant_varied_chart_continuous CH Cψ.continuous
  have P0:Continuous (covariantVariedChart P (compactChartPartialR ψ)):=covariant_varied_chart_continuous CP ψR.continuous
  have Q0:Continuous (covariantVariedChart Q (compactChartPartialA ψ)):=covariant_varied_chart_continuous CQ ψA.continuous
  have R0:Continuous (covariantVariedChart R (compactChartPartialR χ)):=covariant_varied_chart_continuous CR χR.continuous
  have A0:Continuous (covariantVariedChart A (compactChartPartialA χ)):=covariant_varied_chart_continuous CA χA.continuous
  have D0:=covariant_chart_line_det_continuousAt CH CP CQ CR CA Cψ Cχ T
  have G0:ContinuousAt (fun z:ℝ×(ℝ×ℝ)=>z.2.1^2*(sqrt (covariantChartLineDeterminant H P Q R A ψ χ z))^3) z:=
    ((continuous_fst.comp continuous_snd).continuousAt.pow 2).mul ((continuous_sqrt.continuousAt.comp D0).pow 3)
  let F:=fun z:ℝ×(ℝ×ℝ)=>covariantDetFirstHalf z.2.1 (covariantVariedChart H ψ z)
      (covariantVariedChart P (compactChartPartialR ψ) z) (covariantVariedChart Q (compactChartPartialA ψ) z)
      (covariantVariedChart R (compactChartPartialR χ) z) (covariantVariedChart A (compactChartPartialA χ) z)
      (ψ z.2) (compactChartPartialR ψ z.2) (compactChartPartialA ψ z.2)
      (compactChartPartialR χ z.2) (compactChartPartialA χ z.2)
  let J:=fun z:ℝ×(ℝ×ℝ)=>covariantDetSecondHalf z.2.1 (covariantVariedChart H ψ z)
      (covariantVariedChart P (compactChartPartialR ψ) z) (covariantVariedChart Q (compactChartPartialA ψ) z)
      (covariantVariedChart R (compactChartPartialR χ) z) (covariantVariedChart A (compactChartPartialA χ) z)
      (ψ z.2) (compactChartPartialR ψ z.2) (compactChartPartialA ψ z.2)
      (compactChartPartialR χ z.2) (compactChartPartialA χ z.2)
  have V:ContinuousAt (fun w:ℝ×(ℝ×ℝ)=>ang w.2.1) z:=by unfold ang;fun_prop
  have VN:ang z.2.1≠0:=(ang_pos T).ne'
  have Hr:=H0.continuousAt (x:=z)
  have Pr:=P0.continuousAt (x:=z)
  have Qr:=Q0.continuousAt (x:=z)
  have Rr:=R0.continuousAt (x:=z)
  have Ar:=A0.continuousAt (x:=z)
  have k:ContinuousAt (fun w:ℝ×(ℝ×ℝ)=>ψ w.2) z:=Cψ.continuous.continuousAt.comp continuous_snd.continuousAt
  have r:ContinuousAt (fun w:ℝ×(ℝ×ℝ)=>compactChartPartialR ψ w.2) z:=ψR.continuous.continuousAt.comp continuous_snd.continuousAt
  have s:ContinuousAt (fun w:ℝ×(ℝ×ℝ)=>compactChartPartialA ψ w.2) z:=ψA.continuous.continuousAt.comp continuous_snd.continuousAt
  have u:ContinuousAt (fun w:ℝ×(ℝ×ℝ)=>compactChartPartialR χ w.2) z:=χR.continuous.continuousAt.comp continuous_snd.continuousAt
  have v:ContinuousAt (fun w:ℝ×(ℝ×ℝ)=>compactChartPartialA χ w.2) z:=χA.continuous.continuousAt.comp continuous_snd.continuousAt
  have α:ContinuousAt (fun w=>redshift (covariantVariedChart H ψ w)) z:=by
    unfold redshift
    exact (Real.continuous_exp.continuousAt.comp Hr.neg).pow 2
  have M:ContinuousAt (fun w=>minor (covariantVariedChart P (compactChartPartialR ψ) w)
      (covariantVariedChart Q (compactChartPartialA ψ) w) (covariantVariedChart R (compactChartPartialR χ) w)
      (covariantVariedChart A (compactChartPartialA χ) w)) z:=(Pr.mul Ar).sub (Qr.mul Rr)
  have M1:ContinuousAt (fun w=>normalMinorFirst (covariantVariedChart P (compactChartPartialR ψ) w)
      (covariantVariedChart Q (compactChartPartialA ψ) w) (covariantVariedChart R (compactChartPartialR χ) w)
      (covariantVariedChart A (compactChartPartialA χ) w) (compactChartPartialR ψ w.2) (compactChartPartialA ψ w.2)
      (compactChartPartialR χ w.2) (compactChartPartialA χ w.2)) z:=
    (((r.mul Ar).add (Pr.mul v)).sub (s.mul Rr)).sub (Qr.mul u)
  have M2:ContinuousAt (fun w=>normalMinorSecondHalf (compactChartPartialR ψ w.2) (compactChartPartialA ψ w.2)
      (compactChartPartialR χ w.2) (compactChartPartialA χ w.2)) z:=(r.mul v).sub (s.mul u)
  have Kt:ContinuousAt (fun w=>temporalQuadratic w.2.1 (covariantVariedChart P (compactChartPartialR ψ) w)
      (covariantVariedChart Q (compactChartPartialA ψ) w) (covariantVariedChart R (compactChartPartialR χ) w)
      (covariantVariedChart A (compactChartPartialA χ) w)) z:=
    ((V.mul (Rr.pow 2)).add ((Ar.pow 2).div V VN)).add (M.pow 2)
  have T1:ContinuousAt (fun w=>normalTemporalMixFirst w.2.1 (covariantVariedChart P (compactChartPartialR ψ) w)
      (covariantVariedChart Q (compactChartPartialA ψ) w) (covariantVariedChart R (compactChartPartialR χ) w)
      (covariantVariedChart A (compactChartPartialA χ) w) (compactChartPartialR ψ w.2) (compactChartPartialA ψ w.2)
      (compactChartPartialR χ w.2) (compactChartPartialA χ w.2)) z:=
    (((V.mul Rr).mul u).add ((Ar.mul v).div V VN)).add (M.mul M1)
  have T2:ContinuousAt (fun w=>normalTemporalMixSecondHalf w.2.1 (covariantVariedChart P (compactChartPartialR ψ) w)
      (covariantVariedChart Q (compactChartPartialA ψ) w) (covariantVariedChart R (compactChartPartialR χ) w)
      (covariantVariedChart A (compactChartPartialA χ) w) (compactChartPartialR ψ w.2) (compactChartPartialA ψ w.2)
      (compactChartPartialR χ w.2) (compactChartPartialA χ w.2)) z:=
    (((V.mul (u.pow 2)).add ((v.pow 2).div V VN)).add (M1.pow 2)).add ((M.const_mul 2).mul M2)
  have FC:ContinuousAt F z:=
    ((((V.mul Pr).mul r).add ((Qr.mul s).div V VN)).add ((α.mul k).mul Kt)).sub (α.mul T1)
  have Jnum:=(((k.pow 2).const_mul 2).mul Kt).sub ((k.const_mul 4).mul T1)
  have JC:ContinuousAt J z:=
    ((V.mul (r.pow 2)).add ((s.pow 2).div V VN)).sub (α.mul (Jnum.add T2))
  change ContinuousAt (fun w=>(covariantChartLineDeterminant H P Q R A ψ χ w*J w-(F w)^2)/
    (w.2.1^2*(sqrt (covariantChartLineDeterminant H P Q R A ψ χ w))^3)) z
  exact ((D0.mul JC).sub (FC.pow 2)).div G0 (mul_ne_zero (sq_pos_of_pos T.1).ne' (pow_ne_zero _ (sqrt_pos.mpr D).ne'))


end AdS4CFT3.DiskQES.Covariant
