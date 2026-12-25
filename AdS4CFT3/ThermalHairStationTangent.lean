import AdS4CFT3.ThermalHairFixedRadiusMaster
import AdS4CFT3.ThermalHairIsoAreaRegular

/-!
# Reconstructing the tangent at an arbitrary fixed physical radius

Only the weighted source profile Z(t)=t³y₁(t) enters the tangent field.
The unbounded unweighted chart slope on the transverse paths is harmless.
The strong BF coefficients scale with R^(3/2), and the physical horizon
limit is always taken from the exterior.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qStationZ (y : ℝ → QSY) (t : ℝ) := t^3 • (y t).1

lemma qStation_compact_mem {R r : ℝ} (A : 0<R) (p : R≤r) : qUAR R r∈Icc (0:ℝ) 1 := by
  rcases eq_or_lt_of_le p with E|E
  · subst r; simp [qUAR,A.ne']
  · exact Ioo_subset_Icc_self (qUAR_mem A E)

/-- Equality in physical coordinates between the actual parameter
derivative and a source-one *compact* reconstruction. The physical
source is consequently R^(3/2), not one for a general radius. -/
theorem qStation_tangent_reconstruction {R a r : ℝ} {y : ℝ → QSY} (A : 0<R) (p : R≤r)
    (D : DifferentiableAt ℝ (qStationZ y) a) :
    qPDot (qStationV R y) a r=qPull R (qHairField 1 (deriv (qStationZ y) a)) r := by
  let u := qUAR R r
  let z := deriv (qStationZ y) a
  have U := qStation_compact_mem A p
  have G := qTangentGreen.hasFDerivAt.comp_hasDerivAt a D.hasDerivAt
  have S := ((hasDerivAt_id' a).smul_const (1:QProfile)).fun_add G
  have T : HasDerivAt (fun b => qRatioP b (y b)) (1+qTangentGreen z) a :=
    (S.congr_of_eventuallyEq (Eventually.of_forall fun b => qRatioP_source_splitting b _)).congr_deriv (by simp [z])
  have J := ((qClEv u).hasFDerivAt.comp_hasDerivAt a T).const_mul (qStatic u)
  have E : (fun b => qStationV R y b r)=ᶠ[𝓝 a] (fun b => qStatic u*qClEv u (qRatioP b (y b))) := by
    apply Eventually.of_forall; intro b
    change qStatic u*qHairH b (y b).1 u=qStatic u*qEvaluate (qRatioP b (y b)) u
    rw [qRatioP_eval _ _ U]
  apply (J.congr_of_eventuallyEq E).deriv.trans
  change qStatic u*(1+qEvaluate (qTangentGreen z) u)=qStatic u*qHairH 1 z u
  rw [←qRatioP_eval 1 (z,0) U,qRatioP_source_splitting]
  simp [qEvaluate,u]

lemma qStation_tangent_local {R a r : ℝ} {y : ℝ → QSY} (A : 0<R) (p : R<r)
    (D : DifferentiableAt ℝ (qStationZ y) a) :
    qPDot (qStationV R y) a=ᶠ[𝓝 r] qPull R (qHairField 1 (deriv (qStationZ y) a)) := by
  filter_upwards [Ioi_mem_nhds p] with x X using qStation_tangent_reconstruction A X.le D

/-- Uniform compact relative control is valid all the way from the
horizon through the noncompact areal end, unlike an absolute C⁰
perturbation bound on the decaying physical field. -/
theorem qStation_tangent_positive {R a : ℝ} {y : ℝ → QSY} (A : 0<R) (D : DifferentiableAt ℝ (qStationZ y) a)
    (K : ‖qTangentGreen (deriv (qStationZ y) a)‖<1) :
    ∀ r, R≤r → 0<qPDot (qStationV R y) a r := by
  intro r p
  let u := qUAR R r
  let z := deriv (qStationZ y) a
  have U := qStation_compact_mem A p
  have V : 0<u := sq_pos_of_pos (div_pos A (A.trans_le p))
  rw [qStation_tangent_reconstruction A p D]
  change 0<qStatic u*qHairH 1 z u
  rw [←qRatioP_eval 1 (z,0) U,qRatioP_source_splitting]
  simp only [one_pow,one_smul]
  apply mul_pos (qStatic_pos V)
  have N := ((qTangentGreen z).norm_coe_le_norm ⟨qClamp u,qClamp_mem u⟩).trans_lt K
  change 0<1+qEvaluate (qTangentGreen z) u
  linarith [(abs_lt.mp (show |qEvaluate (qTangentGreen z) u|<1 from N)).1]

lemma qRaw_pull_BF {R μ : ℝ} (A : 0<R) (U : 0<μ) (a : ℝ) (z : QProfile) :
    QBFScalarTraceAt μ (qPull R (qHairField a z)) ⟨qBFAlpha R a,qBFBeta R μ a z⟩ := by
  obtain ⟨V,Z⟩ := qPhysical_BF_data A U a z
  exact ⟨V,Z⟩

theorem qStation_tangent_BF {R μ a : ℝ} {y : ℝ → QSY} (A : 0<R) (U : 0<μ)
    (D : DifferentiableAt ℝ (qStationZ y) a) :
    QBFScalarTraceAt μ (qPDot (qStationV R y) a)
      ⟨qBFAlpha R 1,qBFBeta R μ 1 (deriv (qStationZ y) a)⟩ :=
  (qRaw_pull_BF A U 1 _).congr_exterior (R:=R) (fun _ p => qStation_tangent_reconstruction A p.le D)

lemma qStation_tangent_slope_cont {R a : ℝ} {y : ℝ → QSY} (A : 0<R)
    (D : DifferentiableAt ℝ (qStationZ y) a) :
    ContinuousOn (deriv (qPDot (qStationV R y) a)) (Ioi R) := by
  let z := deriv (qStationZ y) a
  have V : ContinuousOn (deriv (qPull R (qHairField 1 z))) (Ioi R) := by
    intro r p; refine (qPull_diff2 A p ?_ ?_).continuousAt.continuousWithinAt
    · exact fun u h => (qFromRatio_jet (qHairH_reg 1 z) ⟨h.1,h.2.le⟩).differentiableAt
    · exact qHairField_diff2 1 z (qUAR_mem A p)
  exact V.congr (fun _ p => (qStation_tangent_local A p D).deriv_eq)

lemma qStation_tangent_horizon {R a : ℝ} {y : ℝ → QSY} (A : 0<R)
    (D : DifferentiableAt ℝ (qStationZ y) a) :
    ∃ d : ℝ, Tendsto (qPDot (qStationV R y) a) (𝓝[>]R) (𝓝 (qPDot (qStationV R y) a R)) ∧
      Tendsto (deriv (qPDot (qStationV R y) a)) (𝓝[>]R) (𝓝 d) := by
  let z := deriv (qStationZ y) a
  have U : Tendsto (qUAR R) (𝓝[>]R) (𝓝[Icc 0 1]1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(qUAR_to_horizon A).mono_right nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r p using Ioo_subset_Icc_self (qUAR_mem A p)
  have H := ((qFromRatio_seed (qHairH_reg 1 z)).trace 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp U
  have T := qWPV_deriv_limitH (b:=a) (R:=fun _ => R) (a:=fun _ => 1) (fun _ => (z,0)) A
  refine ⟨qVUC (fun _ => 1) (fun _ => (z,0)) a 1*(-2/R),?_,?_⟩
  · rw [qStation_tangent_reconstruction A le_rfl D]
    change Tendsto _ _ (𝓝 (qHairField 1 z (qUAR R R)))
    rw [show qUAR R R=1 by simp [qUAR,A.ne']]
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with r p
    exact (qStation_tangent_reconstruction A (show R<r from p).le D).symm
  · apply T.congr'
    filter_upwards [self_mem_nhdsWithin] with r p
    exact (qStation_tangent_local A p D).deriv_eq.symm

#print axioms qStation_tangent_reconstruction
#print axioms qStation_tangent_positive
#print axioms qStation_tangent_BF
end
end AdS4CFT3.Scalar.Thermal
