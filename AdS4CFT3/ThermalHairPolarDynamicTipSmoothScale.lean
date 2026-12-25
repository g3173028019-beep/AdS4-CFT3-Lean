import AdS4CFT3.ThermalHairPolarDynamicTipExactCancellation
import AdS4CFT3.ThermalHairPolarDynamicUVSmoothCoefficients

/-!
# C¹ continuation of the weighted finite-hair potential through the tip

The horizon weighted coefficients have no pole at F=0. Their
only denominators are the nondegenerate gravity/matter chart
determinant and the nonzero angular and coupling parameters.
This allows the exact cancellation face to give a true vanishing
limit for every regular finite-hair horizon trace.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Tip
open Set Filter
open scoped Topology

structure NondegenerateTip (q:Data):Prop where
  lapse : q.d≠0
  ell : q.L≠0
  coupling : q.gamma≠0
  harmonic : q.lam≠0
  angular : q.lam+2≠0
  total : T q≠0

theorem NondegenerateTip.frame {q:Data} (H:NondegenerateTip q):Delta q≠0:=by
  unfold Delta
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 H.lapse)) H.coupling) H.harmonic) H.angular) H.total

theorem regular_weighted_tip (g l:ℝ) (x:Coordinates)
    (H:NondegenerateTip (fromCoordinates g l x)):
    regularAt g l x gravV ∧ regularAt g l x mixedV ∧ regularAt g l x scalarV:=by
  have dn:=H.lapse
  have en:=H.ell
  have gn:=H.coupling
  have ln:=H.harmonic
  have l2:=H.angular
  have tn:=H.total
  have deln:=H.frame
  have coord_d:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).d) x:=by
    simp only [fromCoordinates]
    fun_prop
  have coord_F:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).F) x:=by
    simp only [fromCoordinates]
    fun_prop
  have coord_L:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).L) x:=by
    simp only [fromCoordinates]
    fun_prop
  have coord_P:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).P) x:=by
    simp only [fromCoordinates]
    fun_prop
  have coord_Q:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).Q) x:=by
    simp only [fromCoordinates]
    fun_prop
  have coord_rho:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).rho) x:=by
    simp only [fromCoordinates]
    fun_prop
  have coord_gamma:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).gamma) x:=by
    simp only [fromCoordinates]
    fun_prop
  have coord_lam:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).lam) x:=by
    simp only [fromCoordinates]
    fun_prop
  have coord_mass:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).mass) x:=by
    simp only [fromCoordinates]
    fun_prop
  have smooth_E:ContDiffAt ℝ 1 (fun y:Coordinates=>E (fromCoordinates g l y)) x:=by
    simp only [E]
    fun_prop (disch := first | assumption | positivity)
  have smooth_T:ContDiffAt ℝ 1 (fun y:Coordinates=>T (fromCoordinates g l y)) x:=by
    simp only [T]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Bhat:ContDiffAt ℝ 1 (fun y:Coordinates=>Bhat (fromCoordinates g l y)) x:=by
    simp only [Bhat]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Dhat:ContDiffAt ℝ 1 (fun y:Coordinates=>Dhat (fromCoordinates g l y)) x:=by
    simp only [Dhat]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Kform:ContDiffAt ℝ 1 (fun y:Coordinates=>Kform (fromCoordinates g l y)) x:=by
    simp only [Kform]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Delta:ContDiffAt ℝ 1 (fun y:Coordinates=>Delta (fromCoordinates g l y)) x:=by
    simp only [Delta]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Cunit:ContDiffAt ℝ 1 (fun y:Coordinates=>Cunit (fromCoordinates g l y)) x:=by
    simp only [Cunit]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Punit:ContDiffAt ℝ 1 (fun y:Coordinates=>Punit (fromCoordinates g l y)) x:=by
    simp only [Punit]
    fun_prop (disch := first | assumption | positivity)
  have smooth_hV:ContDiffAt ℝ 1 (fun y:Coordinates=>hV (fromCoordinates g l y)) x:=by
    simp only [hV]
    fun_prop (disch := first | assumption | positivity)
  have smooth_hP:ContDiffAt ℝ 1 (fun y:Coordinates=>hP (fromCoordinates g l y)) x:=by
    simp only [hP]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Vunit:ContDiffAt ℝ 1 (fun y:Coordinates=>Vunit (fromCoordinates g l y)) x:=by
    simp only [Vunit]
    fun_prop (disch := first | assumption | positivity)
  have smooth_qforce:ContDiffAt ℝ 1 (fun y:Coordinates=>qforce (fromCoordinates g l y)) x:=by
    simp only [qforce]
    fun_prop (disch := first | assumption | positivity)
  have smooth_UVScale_dDot:ContDiffAt ℝ 1 (fun y:Coordinates=>UVScale.dDot (fromCoordinates g l y)) x:=by
    simp only [UVScale.dDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_FDot:ContDiffAt ℝ 1 (fun y:Coordinates=>FDot (fromCoordinates g l y)) x:=by
    simp only [FDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_LDot:ContDiffAt ℝ 1 (fun y:Coordinates=>LDot (fromCoordinates g l y)) x:=by
    simp only [LDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_QDot:ContDiffAt ℝ 1 (fun y:Coordinates=>QDot (fromCoordinates g l y)) x:=by
    simp only [QDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_rhoDot:ContDiffAt ℝ 1 (fun y:Coordinates=>rhoDot (fromCoordinates g l y)) x:=by
    simp only [rhoDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Dload:ContDiffAt ℝ 1 (fun y:Coordinates=>Dload (fromCoordinates g l y)) x:=by
    simp only [Dload]
    fun_prop (disch := first | assumption | positivity)
  have smooth_aHat:ContDiffAt ℝ 1 (fun y:Coordinates=>aHat (fromCoordinates g l y)) x:=by
    simp only [aHat]
    fun_prop (disch := first | assumption | positivity)
  have smooth_aHatDot:ContDiffAt ℝ 1 (fun y:Coordinates=>aHatDot (fromCoordinates g l y)) x:=by
    simp only [aHatDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_bHat:ContDiffAt ℝ 1 (fun y:Coordinates=>bHat (fromCoordinates g l y)) x:=by
    simp only [bHat]
    fun_prop (disch := first | assumption | positivity)
  have smooth_cHat:ContDiffAt ℝ 1 (fun y:Coordinates=>cHat (fromCoordinates g l y)) x:=by
    simp only [cHat]
    fun_prop (disch := first | assumption | positivity)
  have smooth_bHatDot:ContDiffAt ℝ 1 (fun y:Coordinates=>bHatDot (fromCoordinates g l y)) x:=by
    simp only [bHatDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_extraBload:ContDiffAt ℝ 1 (fun y:Coordinates=>extraBload (fromCoordinates g l y)) x:=by
    simp only [extraBload]
    fun_prop (disch := first | assumption | positivity)
  have smooth_extraBhat:ContDiffAt ℝ 1 (fun y:Coordinates=>extraBhat (fromCoordinates g l y)) x:=by
    simp only [extraBhat]
    fun_prop (disch := first | assumption | positivity)
  have smooth_correctedBhat:ContDiffAt ℝ 1 (fun y:Coordinates=>correctedBhat (fromCoordinates g l y)) x:=by
    simp only [correctedBhat]
    fun_prop (disch := first | assumption | positivity)
  have smooth_pDotW:ContDiffAt ℝ 1 (fun y:Coordinates=>pDotW (fromCoordinates g l y)) x:=by
    simp only [pDotW]
    fun_prop (disch := first | assumption | positivity)
  have smooth_tDotW:ContDiffAt ℝ 1 (fun y:Coordinates=>tDotW (fromCoordinates g l y)) x:=by
    simp only [tDotW]
    fun_prop (disch := first | assumption | positivity)
  have smooth_kDotW:ContDiffAt ℝ 1 (fun y:Coordinates=>kDotW (fromCoordinates g l y)) x:=by
    simp only [kDotW]
    fun_prop (disch := first | assumption | positivity)
  have smooth_dLoadDotW:ContDiffAt ℝ 1 (fun y:Coordinates=>dLoadDotW (fromCoordinates g l y)) x:=by
    simp only [dLoadDotW]
    fun_prop (disch := first | assumption | positivity)
  have smooth_dDotW:ContDiffAt ℝ 1 (fun y:Coordinates=>dDotW (fromCoordinates g l y)) x:=by
    simp only [dDotW]
    fun_prop (disch := first | assumption | positivity)
  have smooth_hcW:ContDiffAt ℝ 1 (fun y:Coordinates=>hcW (fromCoordinates g l y)) x:=by
    simp only [hcW]
    fun_prop (disch := first | assumption | positivity)
  have smooth_hU:ContDiffAt ℝ 1 (fun y:Coordinates=>hU (fromCoordinates g l y)) x:=by
    simp only [hU]
    fun_prop (disch := first | assumption | positivity)
  have smooth_areaW:ContDiffAt ℝ 1 (fun y:Coordinates=>areaW (fromCoordinates g l y)) x:=by
    simp only [areaW]
    fun_prop (disch := first | assumption | positivity)
  have smooth_normalW:ContDiffAt ℝ 1 (fun y:Coordinates=>normalW (fromCoordinates g l y)) x:=by
    simp only [normalW]
    fun_prop (disch := first | assumption | positivity)
  have smooth_k11W:ContDiffAt ℝ 1 (fun y:Coordinates=>k11W (fromCoordinates g l y)) x:=by
    simp only [k11W]
    fun_prop (disch := first | assumption | positivity)
  have smooth_k12W:ContDiffAt ℝ 1 (fun y:Coordinates=>k12W (fromCoordinates g l y)) x:=by
    simp only [k12W]
    fun_prop (disch := first | assumption | positivity)
  have smooth_k22W:ContDiffAt ℝ 1 (fun y:Coordinates=>k22W (fromCoordinates g l y)) x:=by
    simp only [k22W]
    fun_prop (disch := first | assumption | positivity)
  have smooth_gAreaW:ContDiffAt ℝ 1 (fun y:Coordinates=>gAreaW (fromCoordinates g l y)) x:=by
    simp only [gAreaW]
    fun_prop (disch := first | assumption | positivity)
  have smooth_gNormalW:ContDiffAt ℝ 1 (fun y:Coordinates=>gNormalW (fromCoordinates g l y)) x:=by
    simp only [gNormalW]
    fun_prop (disch := first | assumption | positivity)
  have smooth_d11W:ContDiffAt ℝ 1 (fun y:Coordinates=>d11W (fromCoordinates g l y)) x:=by
    simp only [d11W]
    fun_prop (disch := first | assumption | positivity)
  have smooth_d12W:ContDiffAt ℝ 1 (fun y:Coordinates=>d12W (fromCoordinates g l y)) x:=by
    simp only [d12W]
    fun_prop (disch := first | assumption | positivity)
  have smooth_d21W:ContDiffAt ℝ 1 (fun y:Coordinates=>d21W (fromCoordinates g l y)) x:=by
    simp only [d21W]
    fun_prop (disch := first | assumption | positivity)
  have smooth_d22W:ContDiffAt ℝ 1 (fun y:Coordinates=>d22W (fromCoordinates g l y)) x:=by
    simp only [d22W]
    fun_prop (disch := first | assumption | positivity)
  have smooth_cDotW:ContDiffAt ℝ 1 (fun y:Coordinates=>cDotW (fromCoordinates g l y)) x:=by
    simp only [cDotW]
    fun_prop (disch := first | assumption | positivity)
  have smooth_extraLoadDotW:ContDiffAt ℝ 1 (fun y:Coordinates=>extraLoadDotW (fromCoordinates g l y)) x:=by
    simp only [extraLoadDotW]
    fun_prop (disch := first | assumption | positivity)
  have smooth_extraDotW:ContDiffAt ℝ 1 (fun y:Coordinates=>extraDotW (fromCoordinates g l y)) x:=by
    simp only [extraDotW]
    fun_prop (disch := first | assumption | positivity)
  have smooth_gravV:ContDiffAt ℝ 1 (fun y:Coordinates=>gravV (fromCoordinates g l y)) x:=by
    simp only [gravV]
    fun_prop (disch := first | assumption | positivity)
  have smooth_mixedV:ContDiffAt ℝ 1 (fun y:Coordinates=>mixedV (fromCoordinates g l y)) x:=by
    simp only [mixedV]
    fun_prop (disch := first | assumption | positivity)
  have smooth_scalarV:ContDiffAt ℝ 1 (fun y:Coordinates=>scalarV (fromCoordinates g l y)) x:=by
    simp only [scalarV]
    fun_prop (disch := first | assumption | positivity)
  exact ⟨smooth_gravV,smooth_mixedV,smooth_scalarV⟩

theorem actual_weighted_tip_limits {R g l:ℝ} {x:ℝ → Coordinates} {x0:Coordinates}
    (X:Tendsto x (𝓝[>]R) (𝓝 x0))
    (H:NondegenerateTip (fromCoordinates g l x0))
    (f:(fromCoordinates g l x0).F=0)
    (reg:(fromCoordinates g l x0).d*(fromCoordinates g l x0).Q=
      (fromCoordinates g l x0).P*E (fromCoordinates g l x0)*(fromCoordinates g l x0).rho)
    (A:∀ᶠ r in 𝓝[>]R,Nondegenerate (fromCoordinates g l (x r))):
    Tendsto (fun r=>(fromCoordinates g l (x r)).F*deformedV11normalized (fromCoordinates g l (x r)))
      (𝓝[>]R) (𝓝 0) ∧
    Tendsto (fun r=>(fromCoordinates g l (x r)).F*correctedV12 (fromCoordinates g l (x r)))
      (𝓝[>]R) (𝓝 0) ∧
    Tendsto (fun r=>(fromCoordinates g l (x r)).F*correctedV22scaled (fromCoordinates g l (x r)))
      (𝓝[>]R) (𝓝 0):=by
  obtain ⟨s1,s2,s3⟩:=regular_weighted_tip g l x0 H
  obtain ⟨z1,z2,z3⟩:=all_horizon_weighted_zero _ f H.lapse H.ell H.harmonic H.angular reg
  have j1:ContinuousAt (fun y=>gravV (fromCoordinates g l y)) x0:=
    (show ContDiffAt ℝ 1 _ _ from s1).continuousAt
  have j2:ContinuousAt (fun y=>mixedV (fromCoordinates g l y)) x0:=
    (show ContDiffAt ℝ 1 _ _ from s2).continuousAt
  have j3:ContinuousAt (fun y=>scalarV (fromCoordinates g l y)) x0:=
    (show ContDiffAt ℝ 1 _ _ from s3).continuousAt
  have a:=j1.tendsto.comp X
  have b:=j2.tendsto.comp X
  have c:=j3.tendsto.comp X
  have w:∀ᶠ r in 𝓝[>]R,
    gravV (fromCoordinates g l (x r))=
      (fromCoordinates g l (x r)).F*deformedV11normalized (fromCoordinates g l (x r)) ∧
    mixedV (fromCoordinates g l (x r))=
      (fromCoordinates g l (x r)).F*correctedV12 (fromCoordinates g l (x r)) ∧
    scalarV (fromCoordinates g l (x r))=
      (fromCoordinates g l (x r)).F*correctedV22scaled (fromCoordinates g l (x r)):=by
    filter_upwards [A] with r h
    exact weighted_potential_exact _ h.speed h.lapse h.coupling h.harmonic h.angular h.total
  rw [z1] at a
  rw [z2] at b
  rw [z3] at c
  exact ⟨a.congr' (w.mono fun _ h=>h.1),b.congr' (w.mono fun _ h=>h.2.1),
    c.congr' (w.mono fun _ h=>h.2.2)⟩

#print axioms regular_weighted_tip
#print axioms actual_weighted_tip_limits
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Tip
