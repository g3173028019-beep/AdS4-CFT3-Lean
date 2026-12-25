import AdS4CFT3.ThermalHairBaldFamilyMode

/-!
# The strong BF derivative trace on nonunit Schwarzschild backgrounds

C42 proves the finite boundary response from the doubled compact
coordinate. Here the differentiated BF datum is recovered at the
log-weighted rate needed by the renormalized quadratic form. The
two 1/log terms (one from the field multiplier, one from its slope)
cancel using the same actual boundary moment. Mere convergence of
the leading scalar mode would not imply this statement.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qSchwCompactX (t z : ℝ) := qRed (z^2)*qRadiusRel t z

def qSchwCompactY (t z : ℝ) := -z*deriv (qSchwCompactX t) z

lemma qSchwMultiplier_limit {t : ℝ} (T : qRadiusSmall t) :
    Tendsto (qRadiusRel t) (𝓝[>](0:ℝ)) (𝓝 1) := by
  have E := qWG_zero (qRadiusWeight_cont T.1) (qRadiusLoad_cont t)
  have J := (tendsto_const_nhds (x:=(1:ℝ))).sub (E.const_mul t)
  change Tendsto (fun z => 1-t*qWG (qRadiusWeight t) (qRadiusLoad t) z) _ _
  simpa only [mul_zero,sub_zero] using J

lemma qSchwMultiplier_moment {t : ℝ} (T : qRadiusSmall t) :
    Tendsto (fun z => qRed (z^2)*(qRadiusRel t z-1)) (𝓝[>](0:ℝ)) (𝓝 (-t*qRadiusMean t)) := by
  have H := qWG_response (qRadiusWeight_cont T.1) (qRadiusLoad_cont t)
  rw [qRadiusWeight_zero] at H
  have J := (qRed_doubled.mul H).const_mul (-t)
  have C : -t*(2*((1/2)*qRadiusMean t))= -t*qRadiusMean t := by ring
  change Tendsto _ _ (𝓝 (-t*(2*((1/2)*qRadiusMean t)))) at J
  rw [C] at J; apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with z p
  have P := (qRed_positive (show 0<z from p)).ne'
  unfold qRadiusRel; field_simp [P]; ring

lemma qSchwSlope_moment_kernel {t z : ℝ} (T : qRadiusSmall t) (p : z∈Ioo (0:ℝ) 1) :
    z*qRed (z^2)^2*qWS (qRadiusWeight t) (qRadiusLoad t) z=
      qTailAvg (qRadiusLoad t) z/(1+z+t*z^2) := by
  rw [qWS,qLoad,qClamp_eq (Ioo_subset_Icc_self p)]
  unfold qRadiusWeight qDoubleRatio qGreenSlope; rw [if_neg p.1.ne']
  have H := (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (qRadiusDen T.1 (Ioo_subset_Icc_self p))).ne'
  field_simp [H,p.1.ne',(qRed_positive p.1).ne',(qRed_positive (sq_pos_of_pos p.1)).ne'] <;> ring

lemma qSchwSlope_moment {t : ℝ} (T : qRadiusSmall t) :
    Tendsto (fun z => z*qRed (z^2)^2*qWS (qRadiusWeight t) (qRadiusLoad t) z)
      (𝓝[>](0:ℝ)) (𝓝 (qRadiusMean t)) := by
  have C := (qTailAvg_cont (qRadiusLoad_cont t)).continuousAt (x:=0)
  have Z : Tendsto id (𝓝[>](0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have D : Tendsto (fun z : ℝ => 1+z+t*z^2) (𝓝[>]0) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add Z).add ((Z.pow 2).const_mul t)
  have J := (C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).div D one_ne_zero
  rw [qTailAvg_zero,div_one] at J
  apply J.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z p using (qSchwSlope_moment_kernel T p).symm

lemma qSchwCompactX_jet {t z : ℝ} (T : qRadiusSmall t) (p : z∈Ioc (0:ℝ) 1) :
    HasDerivAt (qSchwCompactX t)
      ((deriv qRed (z^2)*(2*z))*qRadiusRel t z+qRed (z^2)*(-t*qWS (qRadiusWeight t) (qRadiusLoad t) z)) z := by
  have D := ((qRed_diff (sq_pos_of_pos p.1)).hasDerivAt.comp z ((hasDerivAt_id' z).fun_pow 2)).fun_mul (qRadiusRel_jet T p)
  apply D.congr_deriv; simp only [Function.comp_apply]; ring

theorem qSchwCompact_flux_refined {t : ℝ} (T : qRadiusSmall t) (ℓ : ℝ) :
    Tendsto (fun z => (qLarge (z^2)+ℓ)*(qSchwCompactY t z-1)) (𝓝[>](0:ℝ)) (𝓝 0) := by
  have A := (((qFlux_error_refined.comp qSquare_zero).const_mul (-2:ℝ)).mul (qSchwMultiplier_limit T))
  have H := (A.add (qSchwMultiplier_moment T)).add ((qSchwSlope_moment T).const_mul t)
  have J : Tendsto (fun z => qRed (z^2)*(qSchwCompactY t z-1)) (𝓝[>](0:ℝ)) (𝓝 0) := by
    change Tendsto _ _ (𝓝 ((-2*0*1 + -t*qRadiusMean t)+t*qRadiusMean t)) at H
    rw [show (-2*0*1 + -t*qRadiusMean t)+t*qRadiusMean t=0 by ring] at H
    apply H.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z p
    unfold qSchwCompactY; rw [(qSchwCompactX_jet T (Ioo_subset_Ioc_self p)).deriv]
    dsimp only [Function.comp_apply]; ring
  have F : Tendsto (fun z => (qLarge (z^2)+ℓ)/qRed (z^2)) (𝓝[>](0:ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def,inv_div,inv_one] using ((qRed_over_offset ℓ).inv₀ one_ne_zero).comp qSquare_zero
  have K := F.mul J; rw [mul_zero] at K
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin] with z p
  field_simp [(qRed_positive (sq_pos_of_pos (show 0<z from p))).ne']

#print axioms qSchwSlope_moment
#print axioms qSchwCompact_flux_refined
end
end AdS4CFT3.Scalar.Thermal
