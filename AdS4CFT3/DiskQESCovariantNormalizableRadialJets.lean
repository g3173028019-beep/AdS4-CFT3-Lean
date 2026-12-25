import AdS4CFT3.DiskQESCovariantCoupledRescaledRim

/-! # Actual normalizable radial UV jets of both regular covariant normals

The first rim derivative of the nonlinear rescaled spatial
momentum equals the first derivative of its radial spatial
jet. Likewise the positive temporal loss momentum derivative
equals the first temporal radial derivative times the
strictly positive rim redshift. The full mixed terms have
zero derivative at the rim because their slopes vanish
there by finite energy. The coupled strong equations then
force both actual linear radial UV coefficients to vanish.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem actual_regular_covariant_rescaled_first_radial_jet {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A) (φ : ℝ):
    compactChartPartialR (rescaledSpatialR H P Q R A) (0,φ)=compactChartPartialR P (0,φ) ∧
    compactChartPartialR (rescaledTemporalR H P Q R A) (0,φ)=
      redshift (H (0,φ))*compactChartPartialR R (0,φ) := by
  obtain ⟨p,q,r,a,_,_⟩:=actual_regular_covariant_normal_traces H0 M
  have D1:=actual_regular_covariant_rim_det_one H0 M φ
  have D0:0<regularTemporalDeterminant H P Q R A (0,φ):=by rw [D1];norm_num
  have T0:ang (0:ℝ)≠0:=by norm_num [ang]
  obtain ⟨SR,_,TR,_,_⟩:=regular_covariant_rescaled_currents_contDiffAt M (x:=(0,φ)) T0 D0
  have pD:=covariant_local_chart_radial_derivative (M.spatialRadialSmooth.differentiable (by decide) (0,φ))
  have qD:=covariant_local_chart_radial_derivative (M.spatialAngularSmooth.differentiable (by decide) (0,φ))
  have rD:=covariant_local_chart_radial_derivative (M.temporalRadialSmooth.differentiable (by decide) (0,φ))
  have aD:=covariant_local_chart_radial_derivative (M.temporalAngularSmooth.differentiable (by decide) (0,φ))
  have hD:=covariant_local_chart_radial_derivative (M.heightSmooth.differentiable (by decide) (0,φ))
  let g:=fun t:ℝ=>sqrt (regularTemporalDeterminant H P Q R A (t,φ))
  have gD0:DifferentiableAt ℝ (fun x:ℝ×ℝ=>sqrt (regularTemporalDeterminant H P Q R A x)) (0,φ):=
    ((regular_covariant_det_contDiffAt_of_ang_ne M (x:=(0,φ)) T0).sqrt D0.ne').differentiableAt (by decide)
  have gD:=covariant_local_chart_radial_derivative gD0
  have g0:sqrt (regularTemporalDeterminant H P Q R A (0,φ))=1:=by rw [D1,sqrt_one]
  have gne:sqrt (regularTemporalDeterminant H P Q R A (0,φ))≠0:=by rw [g0];norm_num
  have vD:HasDerivAt ang (0:ℝ) 0:=by
    unfold ang
    simpa using (((hasDerivAt_id' (0:ℝ)).fun_pow 2).const_sub 1)
  have αD:HasDerivAt (fun t:ℝ=>redshift (H (t,φ))) (-2*redshift (H (0,φ))*compactChartPartialR H (0,φ)) 0:=by
    unfold redshift
    convert hD.neg.exp.fun_pow 2 using 1 <;> simp <;> ring
  have mD:HasDerivAt (fun t:ℝ=>minor (P (t,φ)) (Q (t,φ)) (R (t,φ)) (A (t,φ))) (0:ℝ) 0:=by
    unfold minor
    simpa [p φ,q φ,r φ,a φ] using (pD.fun_mul aD).fun_sub (qD.fun_mul rD)
  have m0:minor (P (0,φ)) (Q (0,φ)) (R (0,φ)) (A (0,φ))=0:=by simp [minor,p φ,q φ,r φ,a φ]
  have Snum:HasDerivAt (fun t:ℝ=>ang t*P (t,φ)-redshift (H (t,φ))*A (t,φ)*
    minor (P (t,φ)) (Q (t,φ)) (R (t,φ)) (A (t,φ))) (compactChartPartialR P (0,φ)) 0:=by
    simpa [ang,minor,p φ,q φ,r φ,a φ] using (vD.fun_mul pD).fun_sub ((αD.fun_mul aD).fun_mul mD)
  have Tnum:HasDerivAt (fun t:ℝ=>redshift (H (t,φ))*(ang t*R (t,φ)-Q (t,φ)*
      minor (P (t,φ)) (Q (t,φ)) (R (t,φ)) (A (t,φ))))
      (redshift (H (0,φ))*compactChartPartialR R (0,φ)) 0:=by
    simpa [ang,minor,p φ,q φ,r φ,a φ,mul_comm] using αD.fun_mul ((vD.fun_mul rD).fun_sub (qD.fun_mul mD))
  have Sder:HasDerivAt (fun t:ℝ=>rescaledSpatialR H P Q R A (t,φ)) (compactChartPartialR P (0,φ)) 0:=by
    unfold rescaledSpatialR spatialConjugateMomentumR
    simpa [g0,ang,p φ,q φ,r φ,a φ,m0,regularTemporalDeterminant,determinant,K,minor] using Snum.fun_div gD gne
  have Tder:HasDerivAt (fun t:ℝ=>rescaledTemporalR H P Q R A (t,φ))
      (redshift (H (0,φ))*compactChartPartialR R (0,φ)) 0:=by
    have E:(fun t:ℝ=>rescaledTemporalR H P Q R A (t,φ))=
      (fun t:ℝ=>redshift (H (t,φ))*(ang t*R (t,φ)-Q (t,φ)*
      minor (P (t,φ)) (Q (t,φ)) (R (t,φ)) (A (t,φ)))/sqrt (regularTemporalDeterminant H P Q R A (t,φ))) := by
      funext t
      unfold rescaledTemporalR temporalMatrixRadial temporal11 temporal12 minor;ring
    rw [E]
    simpa [g0,ang,r φ,q φ,m0] using Tnum.fun_div gD gne
  exact ⟨(covariant_local_chart_radial_derivative (SR.differentiableAt (by decide))).unique Sder,
    (covariant_local_chart_radial_derivative (TR.differentiableAt (by decide))).unique Tder⟩

theorem actual_covariant_coupled_normalizable_radial_jets {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure S.shape P0) (U : u∈periodicTemporalDomain S.shape P0)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u.1 H P Q R A)
    {Fs Ft : ℝ×ℝ→ℝ} (CS : ContDiff ℝ 2 Fs) (CT : ContDiff ℝ 2 Ft)
    (PS : CirclePeriodicGraph (compactChartGraph Fs)) (PT : CirclePeriodicGraph (compactChartGraph Ft))
    (epsS epsT : ℝ) (LS : ActualCovariantLocalSpatialMinimum h u.1 Fs epsS)
    (LT : ∀w∈periodicTemporalDomain S.shape P0,
      actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT u≤
        actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT w)
    {φ : ℝ} (V : φ∈Ioo (0:ℝ) (2*π)):
    compactChartPartialR P (0,φ)=0 ∧ compactChartPartialR R (0,φ)=0 := by
  have E:=fun t T=>actual_regular_covariant_coupled_normal_euler S P0 u U M CS CT PS PT epsS epsT LS LT (t:=t) T V
  obtain ⟨J,K⟩:=actual_covariant_coupled_uv_linear_rescaled_zero S.shape M CS.continuous CT.continuous epsS epsT φ
    (fun t T=>(E t T).1) (fun t T=>(E t T).2)
  obtain ⟨A,B⟩:=actual_regular_covariant_rescaled_first_radial_jet S.shape M φ
  refine ⟨A.symm.trans J,?_⟩
  have C:redshift (H (0,φ))*compactChartPartialR R (0,φ)=0:=B.symm.trans K
  exact (mul_eq_zero.mp C).resolve_left (by unfold redshift;positivity)

#print axioms actual_covariant_coupled_normalizable_radial_jets
end AdS4CFT3.DiskQES.Covariant
