import AdS4CFT3.ThermalHairVariationalBoundary
/-!
# The moving endpoint of the actual hairy family

There is no requirement that a family of exterior solutions have been
extended differentiably through a moving horizon. We take one-sided
limits of tangents at points *strictly outside* the reference horizon.
This avoids using the usually invalid two-sided derivative of a clamped
profile at a moving endpoint. At the horizon the mass constraint leaves
only the potential density. Transport of this term gives the difference
between the fixed-areal and the horizon-following mass variations.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

private def qHorWin : QWindow := ⟨1/2,1,by norm_num,by norm_num,le_rfl⟩

private lemma qHorWin_near : ∀ᶠ u : ℝ in 𝓝[<]1, u ∈ qHorWin.mid :=
  Ioo_mem_nhdsLT (by norm_num : (1/2:ℝ) < 1)

private lemma qId_limHor : Tendsto (id : ℝ → ℝ) (𝓝[<]1) (𝓝 1) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private lemma qFromLeft_Ioc : Tendsto (id : ℝ → ℝ) (𝓝[<]1) (𝓝[Ioc 0 1]1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨qId_limHor,?_⟩
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with u U
  exact ⟨U.1,U.2.le⟩

private lemma qFromLeft_Icc : Tendsto (id : ℝ → ℝ) (𝓝[<]1) (𝓝[Icc 0 1]1) :=
  qFromLeft_Ioc.mono_right (nhdsWithin_mono _ Ioc_subset_Icc_self)

/-- The radial compact coordinate approaches 1 *from below*, not just 1. -/
lemma qUAR_to_horizon {R : ℝ} (A : 0 < R) :
    Tendsto (qUAR R) (𝓝[>]R) (𝓝[<]1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have H := (qUAR_jet R A.ne').continuousAt.tendsto
    rw [show qUAR R R = 1 by simp [qUAR,A.ne'] ] at H
    exact H.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r B using (qUAR_mem A B).2

/-- A uniform differentiable continuous profile on a closed radial window
has no lost parameter derivative at its boundary. Only continuity from
inside the window is required to identify the endpoint representative. -/
private lemma qRep_endpoint_tangent
    {b : ℝ} {F : ℝ → ℝ → ℝ} (Rep : QParamRep qHorWin b F)
    (Trace : ∀ᶠ s : ℝ in 𝓝 b, Tendsto (F s) (𝓝[<]1) (𝓝 (F s 1))) :
    Tendsto (qPDot F b) (𝓝[<]1) (𝓝 (deriv (fun s => F s 1) b)) := by
  obtain ⟨k,D,H⟩ := Rep
  have Ext : ∀ᶠ s : ℝ in 𝓝 b, F s 1 = qEvaluate (k s) 1 := by
    filter_upwards [H,Trace] with s Hs T
    have C := ((qEvaluate_cont (k s)).continuousAt (x:=1)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
    exact tendsto_nhds_unique T (C.congr' (qHorWin_near.mono fun u X => (Hs u X).symm))
  have E := ((qClEv 1).hasFDerivAt.comp_hasDerivAt b D.hasDerivAt).congr_of_eventuallyEq Ext
  rw [E.deriv]
  have Z := ((qEvaluate_cont (deriv k b)).continuousAt (x:=1)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  apply Z.congr'
  filter_upwards [qHorWin_near] with u V
  exact (((qClEv u).hasFDerivAt.comp_hasDerivAt b D.hasDerivAt).congr_of_eventuallyEq
    (H.mono fun s Hs => Hs u V)).deriv.symm

private lemma qWarp_endpoint_jet
    {b df dfu : ℝ} {R : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {fu : ℝ → ℝ}
    (A : 0 < R b) (D : DifferentiableAt ℝ R b)
    (Rep : QParamRep qHorWin b F)
    (Fdot : Tendsto (qPDot F b) (𝓝[<]1) (𝓝 df))
    (Fprime : ∀ u ∈ qHorWin.mid, HasDerivAt (F b) (fu u) u)
    (Fu : Tendsto fu (𝓝[<]1) (𝓝 dfu)) :
    Tendsto (qPDot (qWarp R F) b) (𝓝[>](R b))
      (𝓝 (df + dfu * (2*deriv R b / R b))) := by
  have U := qUAR_to_horizon A
  have S := (((qId_limHor.const_mul 2).mul_const (deriv R b)).div_const (R b))
  have L := (Fdot.add (Fu.mul S)).comp U
  apply (show Tendsto (fun r => qPDot F b (qUAR (R b) r)+
      fu (qUAR (R b) r)*(2*qUAR (R b) r*deriv R b/(R b)))
      (𝓝[>](R b)) (𝓝 (df+dfu*(2*deriv R b/R b))) by
      simpa only [id_eq,mul_one,Function.comp_def] using L).congr'
  filter_upwards [self_mem_nhdsWithin,U.eventually qHorWin_near] with r B X
  exact (qRep_move Rep (qUAR_param D.hasDerivAt A (A.trans B)) X
    (Fprime _ X)).deriv.symm

lemma qAreaMass_horizon_trace (g γ t : ℝ) {v : ℝ → ℝ} (S : QGravitySeed v) :
    Tendsto (qAreaMass g γ t v) (𝓝[<]1) (𝓝 0) := by
  have A := ((qAreaA_jet t (by norm_num : (0:ℝ)<1)).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have E := ((qSolvedLapse_cont S γ) 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp qFromLeft_Icc
  have V := qLocalTail_endpoint (qAreaDensity_cont g γ t S)
  have L : Tendsto (qAreaTail g γ t v) (𝓝[<]1) (𝓝 0) := by
    have J := V.mul (qId_limHor.const_sub 1)
    apply (show Tendsto (fun u => ((∫ x in u..1,qAreaDensity g γ t v x)/(1-u))*(1-u))
      (𝓝[<]1) (𝓝 0) by simpa using J).congr'
    filter_upwards [self_mem_nhdsWithin] with u U
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (show u<1 from U).ne')
  unfold qAreaMass
  have K := ((A.sub ((Real.continuous_exp.continuousAt.tendsto.comp E).mul L)).div_const 2)
  simpa only [Function.comp_def,id_eq,qAreaA,qCigarA,Real.one_rpow,sub_self,
    zero_mul,mul_zero,add_zero,sub_zero,zero_div] using K

private lemma qHair_field_horizon_trace (a : ℝ) (y : QSY) :
    Tendsto (qHairField a y.1) (𝓝[<]1) (𝓝 (qHairField a y.1 1)) ∧
    Tendsto (deriv (qHairField a y.1)) (𝓝[<]1) (𝓝 (deriv (qHairField a y.1) 1)) := by
  have S := qFromRatio_seed (qHairH_reg a y.1)
  exact ⟨((S.trace 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp qFromLeft_Icc),
    ((S.regular 1 ⟨zero_lt_one,le_rfl⟩).tendsto.comp qFromLeft_Ioc)⟩

private lemma qPMC_horizon_trace (g γ : ℝ) (R a c : ℝ → ℝ) (y : ℝ → QSY) (b : ℝ) :
    Tendsto (qPMC g γ R a c y b) (𝓝[<]1) (𝓝 (qVacMass (R b))) := by
  have V := qAreaMass_horizon_trace g γ ((a b)^2*c b) (qFromRatio_seed (qHairH_reg (a b) (y b).1))
  change Tendsto (fun u => qVacMass (R b)+(R b)^3*qAreaMass g γ ((a b)^2*c b)
    (qFromRatio (qHairH (a b) (y b).1)) u) _ _
  simpa only [mul_zero,add_zero] using
    (V.const_mul ((R b)^3)).const_add (qVacMass (R b))

private lemma qPMC_one (g γ : ℝ) (R a c : ℝ → ℝ) (y : ℝ → QSY) (s : ℝ) :
    qPMC g γ R a c y s 1 = qVacMass (R s) := by
  simp only [qPMC,qPM0,qAreaMass_horizon,mul_zero,add_zero]

private lemma qMUC_horizon_trace (g γ : ℝ) (R a c : ℝ → ℝ) (y : ℝ → QSY) (b : ℝ) :
    Tendsto (qMUC g γ R a c y b) (𝓝[<]1)
      (𝓝 (-(R b)^3*γ*qPotential g (qPVC a y b 1)/2)) := by
  obtain ⟨V,Z⟩ := qHair_field_horizon_trace (a b) (y b)
  have M := qAreaMass_horizon_trace g γ ((a b)^2*c b) (qFromRatio_seed (qHairH_reg (a b) (y b).1))
  have P := (qP_jet (by norm_num : (0:ℝ)<1)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have W := (qShapeWeight_diff (by norm_num : (0:ℝ)<1)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have I := (Real.continuousAt_rpow_const (1:ℝ) (-(5/2):ℝ) (Or.inl one_ne_zero)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have Q := (qPotential_jet g _).continuousAt.tendsto.comp V
  have J := (((((qId_limHor.const_mul (2*γ)).mul (Z.pow 2)).mul M).sub
    ((((P.add (W.const_mul ((a b)^2*c b))).mul (Z.pow 2)).add
    ((I.const_mul (1/2:ℝ)).mul Q)).const_mul γ)).const_mul ((R b)^3))
  convert J using 1 <;> first | rfl | norm_num [qP,qShapeWeight,qPVC] <;> ring

/-- Moving a horizon changes the *fixed-areal* mass tangent. The radial
Einstein equation sets the transport coefficient without dividing by the
temperature, scalar gradient, or amplitude. -/
theorem moving_hair_mass_at_horizon {g γ b : ℝ} {R a c : ℝ → ℝ} {y : ℝ → QSY}
    (P : QHairPath g γ R a c y b) :
    Tendsto (qPDot (qWPM g γ R a c y) b) (𝓝[>](R b))
      (𝓝 ((((3*(R b)^2-1)/2)-γ*(R b)^2*qPotential g (qPVC a y b 1))*deriv R b)) := by
  have Rep := (qRep_mass P qHorWin).1
  have T := qRep_endpoint_tangent Rep <|
    Eventually.of_forall (fun s => by rw [qPMC_one]; exact qPMC_horizon_trace g γ R a c y s)
  have E := ((qVacMass_jet (R b)).comp b P.rd.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall (qPMC_one g γ R a c y))
  rw [E.deriv] at T
  have K := qWarp_endpoint_jet P.radius P.rd Rep T
    (fun _ U => qPMC_jet g γ R a c y b (qHorWin.inside U)) (qMUC_horizon_trace g γ R a c y b)
  convert K using 1 <;> first | rfl | congr 1 <;> field_simp [P.radius.ne'] <;> ring

/-- The fixed-areal scalar variation has a finite horizon trace even
though its particular value depends on the variation of horizon hair. -/
theorem moving_hair_scalar_at_horizon {g γ b : ℝ} {R a c : ℝ → ℝ} {y : ℝ → QSY}
    (P : QHairPath g γ R a c y b) :
    Tendsto (qPDot (qWPV R a y) b) (𝓝[>](R b))
      (𝓝 (deriv (fun s => qPVC a y s 1) b+
        qVUC a y b 1 * (2*deriv R b/(R b)))) := by
  have Rep := (qRep_scalar P qHorWin).1
  have T := qRep_endpoint_tangent Rep <|
    Eventually.of_forall (fun s => (qHair_field_horizon_trace (a s) (y s)).1)
  exact qWarp_endpoint_jet P.radius P.rd Rep T
    (fun _ X => qPVC_jet a y b ⟨(qHorWin.inside X).1,(qHorWin.inside X).2.le⟩)
    (qHair_field_horizon_trace (a b) (y b)).2

/-- The redshift remains the lapse obtained by the same normalized radial
constraint, including its nonzero horizon value. -/
lemma qWPL_limitH {R a : ℝ → ℝ} {b : ℝ} (γ : ℝ) (y : ℝ → QSY) (A : 0 < R b) :
    Tendsto (qWPL γ R a y b) (𝓝[>](R b))
      (𝓝 (qSolvedLapse γ (qPVC a y b) 1)) := by
  have S := qFromRatio_seed (qHairH_reg (a b) (y b).1)
  exact (((qSolvedLapse_cont S γ) 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp qFromLeft_Icc).comp
    (qUAR_to_horizon A)

lemma qWPM_black_limitH {R a c : ℝ → ℝ} {b : ℝ}
    (g γ : ℝ) (y : ℝ → QSY) (A : 0 < R b) :
    Tendsto (qAF (qWPM g γ R a c y b)) (𝓝[>](R b)) (𝓝 0) := by
  have M := (qPMC_horizon_trace g γ R a c y b).comp (qUAR_to_horizon A)
  have r : Tendsto id (𝓝[>](R b)) (𝓝 (R b)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have K := ((r.pow 2).sub_const 1).sub ((M.const_mul 2).div r A.ne')
  convert K using 1 <;> first | rfl | congr 1 <;> unfold qVacMass <;> field_simp [A.ne'] <;> ring

lemma qWPV_deriv_limitH {R a : ℝ → ℝ} {b : ℝ}
    (y : ℝ → QSY) (A : 0 < R b) :
    Tendsto (deriv (qWPV R a y b)) (𝓝[>](R b))
      (𝓝 (qVUC a y b 1*(-2/(R b)))) := by
  have D := (qHair_field_horizon_trace (a b) (y b)).2.comp (qUAR_to_horizon A)
  have t := ((qUAR_jet (R b) A.ne').continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (R b))))
  rw [show qUAR (R b) (R b) = 1 by simp [qUAR,A.ne'] ] at t
  have r : Tendsto id (𝓝[>](R b)) (𝓝 (R b)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have j := D.mul ((t.const_mul (-2:ℝ)).div r A.ne')
  apply (show Tendsto (fun r => deriv (qHairField (a b) (y b).1) (qUAR (R b) r)*qUDr (R b) r)
      (𝓝[>](R b)) (𝓝 (qVUC a y b 1*(-2/(R b)))) by
    simpa only [qUDr,qVUC,qPVC,Pi.div_apply,mul_one,Function.comp_def,id_eq] using j).congr'
  filter_upwards [self_mem_nhdsWithin] with r B
  have U := qUAR_mem A B
  exact (qPull_jet (A.trans B).ne' (qPVC_jet a y b ⟨U.1,U.2.le⟩)).deriv.symm

/-- At the horizon the scalar boundary surface term vanishes due to the
blackening zero, *not* because the hairy field or its derivative vanishes. -/
theorem moving_hair_surface_vanishes {g γ b : ℝ}
    {R a c : ℝ → ℝ} {y : ℝ → QSY} (P : QHairPath g γ R a c y b) :
    Tendsto (fun r => qKGSurface (qWPM g γ R a c y b) (qWPL γ R a y b)
      (qWPV R a y b) r * qPDot (qWPV R a y) b r) (𝓝[>](R b)) (𝓝 0) := by
  have r : Tendsto id (𝓝[>](R b)) (𝓝 (R b)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have e := Real.continuous_exp.continuousAt.tendsto.comp (qWPL_limitH (a:=a) γ y P.radius).neg
  have h := ((((e.mul (r.pow 2)).mul (qWPM_black_limitH (a:=a) (c:=c) g γ y P.radius)).mul
      (qWPV_deriv_limitH (a:=a) y P.radius)).mul (moving_hair_scalar_at_horizon P))
  simpa only [qKGSurface,Function.comp_def,id_eq,mul_zero,zero_mul] using h

/-- First-law charge measured anywhere outside the black hole, *expressed
in terms of the actual Euclidean conical temperature and area change*. -/
theorem actual_horizon_first_law {g γ b J : ℝ}
    {R a c : ℝ → ℝ} {y : ℝ → QSY} (P : QHairPath g γ R a c y b) (Y : γ ≠ 0)
    (HC : ∀ r, R b < r →
      qFirstFlux γ (qWPM g γ R a c y b) (qWPL γ R a y b)
      (qWPV R a y b) (qPDot (qWPM g γ R a c y) b)
      (qPDot (qWPV R a y) b) r = J) :
    J/γ = qAreaTemperature g γ (R b) (qPVC a y b)/(4*Real.pi)
      * (2*Real.pi*(R b)*deriv R b/γ) := by
  have e := Real.continuous_exp.continuousAt.tendsto.comp (qWPL_limitH (a:=a) γ y P.radius).neg
  have j := (e.mul (moving_hair_mass_at_horizon P)).sub
    ((moving_hair_surface_vanishes P).const_mul γ)
  have C := j.congr' (show (fun r => Real.exp (-(qWPL γ R a y b r)) *
      qPDot (qWPM g γ R a c y) b r -
      γ * (qKGSurface (qWPM g γ R a c y b) (qWPL γ R a y b) (qWPV R a y b) r *
      qPDot (qWPV R a y) b r)) =ᶠ[𝓝[>](R b)] (fun _ => J) from by
    filter_upwards [self_mem_nhdsWithin] with r B
    rw [← HC r B]; unfold qFirstFlux; ring)
  have EQ := tendsto_nhds_unique tendsto_const_nhds C
  rw [EQ]
  unfold qAreaTemperature
  field_simp [Y, Real.pi_ne_zero, P.radius.ne'] <;> ring

#print axioms moving_hair_mass_at_horizon
#print axioms actual_horizon_first_law
end
end AdS4CFT3.Scalar.Thermal
