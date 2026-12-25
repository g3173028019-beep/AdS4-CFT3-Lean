import AdS4CFT3.ThermalHairJacobiReduction
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Derivatives of the nonlinear areal Einstein–KG family

The preceding reduction takes a linearized Einstein–KG solution. Here
the required radial and parameter jets are computed from ordinary
two-variable functions, keeping the nonlinear KG momentum as a field.
In particular its parameter derivative contains *both* the variation
of the lapse and the variation of the blackening factor.

We only need joint C² at the points of one open exterior: a family is
not extended smoothly through a moving horizon. C² of the KG momentum
is stated separately; no hidden appeal to third derivatives of φ occurs.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

abbrev QBFArealChart := ℝ × ℝ

def qBFFamilySlice (f : QBFArealChart → ℝ) (s r : ℝ) : ℝ := f (s,r)

def qBFParamPartial (f : QBFArealChart → ℝ) (s r : ℝ) : ℝ :=
  fderiv ℝ f (s,r) (1,0)

def qBFRadPartial (f : QBFArealChart → ℝ) (s r : ℝ) : ℝ :=
  fderiv ℝ f (s,r) (0,1)

lemma qBFparam_slice_jet {f : QBFArealChart → ℝ} {s r : ℝ}
    (H : DifferentiableAt ℝ f (s,r)) :
    HasDerivAt (fun x => f (x,r)) (qBFParamPartial f s r) s :=
  H.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s r))

lemma qBFrad_slice_jet {f : QBFArealChart → ℝ} {s r : ℝ}
    (H : DifferentiableAt ℝ f (s,r)) :
    HasDerivAt (qBFFamilySlice f s) (qBFRadPartial f s r) r :=
  H.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r s).prodMk (hasDerivAt_id' r))

private lemma qBFpartial_jet {f : QBFArealChart → ℝ} {p : QBFArealChart}
    (H : ContDiffAt ℝ 2 f p) (v : QBFArealChart) :
    HasFDerivAt (fun x => fderiv ℝ f x v)
      ((ContinuousLinearMap.apply ℝ ℝ v) ∘L fderiv ℝ (fderiv ℝ f) p) p := by
  have K : ContDiffAt ℝ 1 (fderiv ℝ f) p := H.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p
    (K.differentiableAt one_ne_zero).hasFDerivAt

def qBFMixedCoeff (f : QBFArealChart → ℝ) (s r : ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ f) (s,r) (1,0) (0,1)

lemma qBFpartial_s_of_r_jet {f : QBFArealChart → ℝ} {s r : ℝ}
    (H : ContDiffAt ℝ 2 f (s,r)) :
    HasDerivAt (fun x => qBFRadPartial f x r) (qBFMixedCoeff f s r) s := by
  have E := (qBFpartial_jet H (0,1)).comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s r))
  exact E

lemma qBFpartial_r_of_s_jet {f : QBFArealChart → ℝ} {s r : ℝ}
    (H : ContDiffAt ℝ 2 f (s,r)) :
    HasDerivAt (qBFParamPartial f s) (qBFMixedCoeff f s r) r := by
  have H1 := (qBFpartial_jet H (1,0)).comp_hasDerivAt r
    ((hasDerivAt_const r s).prodMk (hasDerivAt_id' r))
  apply H1.congr_deriv
  exact (H.isSymmSndFDerivAt (by norm_num)).eq (0,1) (1,0)

lemma qBFpartial_swap {f : QBFArealChart → ℝ} {s r h : ℝ}
    (H : ContDiffAt ℝ 2 f (s,r)) (D : HasDerivAt (fun b => qBFRadPartial f b r) h s) :
    HasDerivAt (qBFParamPartial f s) h r :=
  (qBFpartial_r_of_s_jet H).congr_deriv ((qBFpartial_s_of_r_jet H).unique D)

lemma qBFslice_second_rad {f : QBFArealChart → ℝ} {s R r : ℝ} (P : R<r)
    (H : ∀ x, R<x → ContDiffAt ℝ 2 f (s,x)) :
    DifferentiableAt ℝ (deriv (qBFFamilySlice f s)) r := by
  have E := (qBFpartial_jet (H r P) (0,1)).comp_hasDerivAt r
    ((hasDerivAt_const r s).prodMk (hasDerivAt_id' r))
  apply E.differentiableAt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds P] with t Q
  exact (qBFrad_slice_jet ((H t Q).differentiableAt (by norm_num))).deriv

/-- Hyperbolic areal gauge, AdS radius one. -/
def qBFMetricBlack (M : QBFArealChart → ℝ) (s r : ℝ) : ℝ :=
  r^2-1-2*M (s,r)/r

def qBFMetricLapse (χ : QBFArealChart → ℝ) (s r : ℝ) : ℝ :=
  Real.exp (-(χ (s,r)))

lemma qBFMetricBlack_param {M : QBFArealChart → ℝ} {s r : ℝ}
    (H : DifferentiableAt ℝ M (s,r)) :
    HasDerivAt (fun t => qBFMetricBlack M t r) (-(2*qBFParamPartial M s r/r)) s := by
  unfold qBFMetricBlack
  simpa only [neg_mul] using
    (((qBFparam_slice_jet H).const_mul 2).div_const r).const_sub (r^2-1)

lemma qBFMetricLapse_param {χ : QBFArealChart → ℝ} {s r : ℝ}
    (H : DifferentiableAt ℝ χ (s,r)) :
    HasDerivAt (fun t => qBFMetricLapse χ t r)
      (-(qBFMetricLapse χ s r*qBFParamPartial χ s r)) s := by
  apply (qBFparam_slice_jet H).neg.exp.congr_deriv
  unfold qBFMetricLapse; simp only [Pi.neg_apply]; ring

/-- Independent one-variable variation of the mass ODE. -/
lemma qBFNonlinearMass_variation {s r γ : ℝ} {M φ : QBFArealChart → ℝ}
    {V : ℝ → ℝ} {v1 : ℝ} (N : r ≠ 0)
    (A : DifferentiableAt ℝ M (s,r)) (B : ContDiffAt ℝ 2 φ (s,r))
    (V1 : HasDerivAt V v1 (φ (s,r))) :
    HasDerivAt (fun t => γ*r^2*(qBFMetricBlack M t r*(qBFRadPartial φ t r)^2/2+
      V (φ (t,r)))) (qBFJacobiMassLoad γ (qBFMetricBlack M s) (qBFFamilySlice φ s)
        (fun _ => v1) (qBFParamPartial M s) (qBFParamPartial φ s) r) s := by
  have P := qBFparam_slice_jet (B.differentiableAt (by norm_num))
  have X := ((qBFMetricBlack_param A).fun_mul ((qBFpartial_s_of_r_jet B).fun_pow 2)).div_const 2
  apply ((X.fun_add (V1.comp s P)).const_mul (γ*r^2)).congr_deriv
  unfold qBFJacobiMassLoad
  rw [(qBFrad_slice_jet (B.differentiableAt (by norm_num))).deriv,(qBFpartial_r_of_s_jet B).deriv]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [N]; ring

lemma qBFNonlinearLapse_variation {s r γ : ℝ} {φ : QBFArealChart → ℝ}
    (B : ContDiffAt ℝ 2 φ (s,r)) :
    HasDerivAt (fun t => -(γ*r)*(qBFRadPartial φ t r)^2)
      (qBFJacobiLapseLoad γ (qBFFamilySlice φ s) (qBFParamPartial φ s) r) s := by
  apply (((qBFpartial_s_of_r_jet B).fun_pow 2).const_mul (-(γ*r))).congr_deriv
  unfold qBFJacobiLapseLoad
  rw [(qBFrad_slice_jet (B.differentiableAt (by norm_num))).deriv,(qBFpartial_r_of_s_jet B).deriv]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

/-- Compute the parameter derivative of P=D r² F φ′ directly. This is
where treating the perturbation as a probe would give a wrong answer. -/
lemma qBFNonlinearMomentum_variation {s r : ℝ} {M χ φ : QBFArealChart → ℝ}
    (N : r≠0) (A : DifferentiableAt ℝ M (s,r)) (B : ContDiffAt ℝ 2 φ (s,r))
    (C : DifferentiableAt ℝ χ (s,r)) :
    HasDerivAt (fun t => qBFMetricLapse χ t r*r^2*qBFMetricBlack M t r*qBFRadPartial φ t r)
      (qBFJacobiMomentum (qBFMetricLapse χ s) (qBFMetricBlack M s) (qBFFamilySlice φ s)
        (qBFParamPartial M s) (qBFParamPartial χ s) (qBFParamPartial φ s) r) s := by
  apply ((((qBFMetricLapse_param C).mul_const (r^2)).fun_mul (qBFMetricBlack_param A)).fun_mul
    (qBFpartial_s_of_r_jet B)).congr_deriv
  unfold qBFJacobiMomentum qBFRadialMomentum
  rw [(qBFrad_slice_jet (B.differentiableAt (by norm_num))).deriv,(qBFpartial_r_of_s_jet B).deriv]
  field_simp [N]; ring

lemma qBFNonlinearKG_variation {s r v2 : ℝ} {χ φ : QBFArealChart → ℝ} {v1 : ℝ → ℝ}
    (B : DifferentiableAt ℝ φ (s,r)) (C : DifferentiableAt ℝ χ (s,r))
    (V2 : HasDerivAt v1 v2 (φ (s,r))) :
    HasDerivAt (fun t => qBFMetricLapse χ t r*r^2*v1 (φ (t,r)))
      (qBFMetricLapse χ s r*r^2*(v2*qBFParamPartial φ s r-
        qBFParamPartial χ s r*v1 (φ (s,r)))) s := by
  apply (((qBFMetricLapse_param C).mul_const (r^2)).fun_mul
    (V2.comp s (qBFparam_slice_jet B))).congr_deriv
  simp only [Function.comp_apply]
  ring

#print axioms qBFNonlinearMomentum_variation
#print axioms qBFNonlinearKG_variation
end
end AdS4CFT3.Scalar.Thermal
