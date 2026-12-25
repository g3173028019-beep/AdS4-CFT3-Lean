import AdS4CFT3.ThermalHairIsoAreaSusceptibility

/-!
# Desingularized fixed-physical-radius perturbations of the two-control chart

On an arbitrary small resolved background (s,c)=(a²,c), a variation
at fixed horizon has t²c(t)=a²c. The apparent derivative dc/dt=−2c/a
is singular as the bifurcation is approached. The sourced BF profile,
however, always occurs as t³ Y(t²,c(t)); its derivative extends through
the origin after division by a². This keeps the shape response rather
than incorrectly holding the chart parameter c fixed.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qLevelControl (a c t : ℝ) : QControl := (t^2,a^2*c/t^2)

def qLevelVector (x : QControl) : QControl := (x.1,-x.2)

lemma qLevelControl_self {a : ℝ} (A : a≠0) (c : ℝ) : qLevelControl a c a=(a^2,c) := by
  ext <;> simp [qLevelControl,A]

lemma qLevelControl_shape {t : ℝ} (T : t≠0) (a c : ℝ) : t^2*(qLevelControl a c t).2=a^2*c := by
  unfold qLevelControl; dsimp; field_simp [T]

lemma qLevelControl_jet {a : ℝ} (A : a≠0) (c : ℝ) :
    HasDerivAt (qLevelControl a c) ((2/a) • qLevelVector (a^2,c)) a := by
  have P := (hasDerivAt_id' a).fun_pow 2
  have Q := (hasDerivAt_const a (a^2*c)).fun_div P (pow_ne_zero 2 A)
  apply (P.prodMk Q).congr_deriv
  ext <;> simp [qLevelVector] <;> field_simp [A] <;> ring

/-- The weighted parameter variation of any C¹ Banach readout in the
free-radius chart. This single identity applies to both the interior
profile and the finite scalar boundary response. -/
theorem qLevel_weighted_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a c : ℝ} {f : QControl → E} (A : a≠0) (D : DifferentiableAt ℝ f (a^2,c)) :
    HasDerivAt (fun t => t^3 • f (qLevelControl a c t))
      (a^2 • ((3:ℝ) • f (a^2,c)+(2:ℝ) • fderiv ℝ f (a^2,c) (qLevelVector (a^2,c)))) a := by
  have J := D.hasFDerivAt
  rw [←qLevelControl_self A c] at J
  have T := J.comp_hasDerivAt a (qLevelControl_jet A c)
  apply (((hasDerivAt_id' a).fun_pow 3).smul T).congr_deriv
  rw [qLevelControl_self A c]
  have V : a^3*(2/a)=a^2*2 := by field_simp [A] <;> ring
  simp only [Function.comp_apply,qLevelControl_self A c,map_smul,smul_add,smul_smul,V]
  module

/-- The control velocity is singular, but the weighted response
coefficient has a continuous extension at every chart center. -/
def qLevelJetCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : QControl → E) (x : QControl) : E :=
  (3:ℝ) • f x+(2:ℝ) • fderiv ℝ f x (qLevelVector x)

lemma qLevelJetCoeff_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : QControl → E} {x : QControl} (C : ContDiffAt ℝ 1 f x) :
    ContinuousAt (qLevelJetCoeff f) x := by
  have V : ContinuousAt qLevelVector x := continuousAt_fst.prodMk continuousAt_snd.neg
  exact (continuousAt_const.smul C.continuousAt).add
    (continuousAt_const.smul ((C.continuousAt_fderiv one_ne_zero).clm_apply V))

def qLevelGapCoeff (g γ b : ℝ) (x : QControl) : ℝ :=
  -2*(qFreeP g γ b x+fderiv ℝ (qFreeP g γ b) x (qLevelVector x))

lemma qFreeP_C1_center (g γ b : ℝ) : ContDiffAt ℝ 1 (qFreeP g γ b) (0,b) :=
  qReadHair.contDiff.contDiffAt.comp _ (qFreeState_C1 g γ b)

lemma qFreeP_vertical (g γ b : ℝ) :
    fderiv ℝ (qFreeP g γ b) (0,b) ((0,1):QControl)= -2*qShapeOverlap := by
  have J := (qFreeP_C1_center g γ b).differentiableAt one_ne_zero |>.hasFDerivAt
  have A := J.comp_hasDerivAt b ((hasDerivAt_const b (0:ℝ)).prodMk (hasDerivAt_id' b))
  have B := (hasDerivAt_const b (-qBareFourth g γ)).fun_sub
    (((hasDerivAt_id' b).const_mul 2).mul_const qShapeOverlap)
  have E := B.congr_of_eventuallyEq (qFreeP_slice g γ b)
  exact (A.unique E).trans (by ring)

/-- The shift of the background response at a changed radius is
cancelled precisely by the transport of c at fixed horizon. The limit
of the gap is independent of the desingularization center b. -/
theorem qLevelGapCoeff_center (g γ b : ℝ) : qLevelGapCoeff g γ b (0,b)=2*qBareFourth g γ := by
  have T : qLevelVector (0,b)=(-b) • ((0,1):QControl) := by ext <;> simp [qLevelVector]
  unfold qLevelGapCoeff
  rw [T,map_smul,smul_eq_mul,qFreeP_vertical,(qFreeP_slice g γ b).self_of_nhds]
  ring

lemma qLevelGapCoeff_cont (g γ b : ℝ) : ContinuousAt (qLevelGapCoeff g γ b) (0,b) := by
  have C := qFreeP_C1_center g γ b
  have V : ContinuousAt qLevelVector ((0,b):QControl) := continuousAt_fst.prodMk continuousAt_snd.neg
  exact continuousAt_const.mul (C.continuousAt.add ((C.continuousAt_fderiv one_ne_zero).clm_apply V))

lemma qFixedControls_tendsto (g γ : ℝ) :
    Tendsto (fun a : ℝ => qFixedX g γ (a^2)) (𝓝 0) (𝓝 (0,qFixBase g γ)) := by
  obtain ⟨_,J⟩ := qFixedX_strict g γ
  have T := J.continuousAt.tendsto.comp qSquare_at_zero
  simpa only [Function.comp_def,qFixedX_zero] using T

/-- A quantitative margin at the actual fixed-κ thermal curve, not
merely on the auxiliary c=0 reference slice. Geometric realization
of its tangent is addressed separately. -/
theorem fixed_boundary_level_gap_limit (g γ : ℝ) :
    Tendsto (fun a : ℝ => qLevelGapCoeff g γ (qFixBase g γ) (qFixedX g γ (a^2)))
      (𝓝 0) (𝓝 (2*qBareFourth g γ)) := by
  rw [←qLevelGapCoeff_center g γ (qFixBase g γ)]
  exact (qLevelGapCoeff_cont g γ _).tendsto.comp (qFixedControls_tendsto g γ)

#print axioms qLevel_weighted_jet
#print axioms qLevelGapCoeff_center
#print axioms fixed_boundary_level_gap_limit
end
end AdS4CFT3.Scalar.Thermal
