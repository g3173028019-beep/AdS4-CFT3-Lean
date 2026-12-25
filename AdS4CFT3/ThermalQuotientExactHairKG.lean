import AdS4CFT3.ThermalQuotientHairForce

/-! Existence of actual finite-amplitude, homogeneous radial hair solving
the nonlinear Einstein-constrained Klein–Gordon equation, not a residual
estimate. Horizon area is allowed to vary along the branch. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem finite_amplitude_KG (g γ a:ℝ){y:QSY}(Y:y=qCombinedStep g γ (a^2,y)){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    let t:=a^2*qCSection g γ (a^2,y);let v:=qHairField a y.1
    qAreaKG g t (qAreaMass g γ t v) (qSolvedLapse γ v) v u=0:=by
  let w:QSD:=(a^2,y);let t:=a^2*qCSection g γ w;let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩;let v:=qHairField a y.1;let k:=1+a^2*qKSection g γ w e
  let n:=qForceN g γ (a^2) (qCSection g γ w) u (qMS γ w e) (qHSection w e) (qASection w e)
  have D:=exact_kg_drift g γ t k (qFromRatio_seed (qHairH_reg a y.1)) U (qHairField_diff2 a y.1 U) (qHair_Kmetric g γ a Y U)
  have G:=qHair_forceN g γ a Y U
  change qHairForce g γ t (qAreaMass g γ t v u) (v u) (deriv v u) k u=a^3*n at G
  change qStatic u*qAreaKG g t (qAreaMass g γ t v) (qSolvedLapse γ v) v u=k*(qStatic u*qLinear v u)-qHairForce g γ t (qAreaMass g γ t v u) (v u) (deriv v u) k u at D
  rw[show qStatic u*qLinear v u=_ from qHairLinear a y.1 U,G,qEvalP_at _ e.2] at D
  have Z:y.1=qZStep g γ w:=congrArg Prod.fst Y
  have B:=qZ_forceN g γ w e U.1
  change qZStep g γ w e+(a^2)*qKSection g γ w e*y.1 e=sqrt u*n at B
  rw[←Z] at B;have T:k*y.1 e=sqrt u*n:=by unfold k;linear_combination B
  have S:qZW u=1/sqrt u:=by rw[qZW,Real.rpow_neg U.1.le,←Real.sqrt_eq_rpow,one_div]
  apply (mul_eq_zero.mp (show qStatic u*qAreaKG g t (qAreaMass g γ t v) (qSolvedLapse γ v) v u=0 from ?_)).resolve_left (qStatic_pos U.1).ne'
  rw[D,S];field_simp[(Real.sqrt_pos.mpr U.1).ne'];linear_combination (a^3)*T

def qHairParam (g γ a:ℝ):QSD:=(a^2,qHairState g γ (a^2))
def qHairSolution (g γ a:ℝ):ℝ→ℝ:=qHairField a (qHairState g γ (a^2)).1
def qHairT (g γ a:ℝ):ℝ:=a^2*qCSection g γ (qHairParam g γ a)
lemma qHair_eventual (g γ:ℝ):∀ᶠ a:ℝ in 𝓝 0,qHairState g γ (a^2)=qCombinedStep g γ (qHairParam g γ a):=by
  exact (show Tendsto (fun a:ℝ=>a^2) (𝓝 0) (𝓝 0) by simpa[Pi.pow_def] using (continuous_id.pow 2).continuousAt (x:=(0:ℝ)) |>.tendsto).eventually (isothermal_integral_branch g γ)
lemma qHairParam_limit (g γ:ℝ):Tendsto (qHairParam g γ) (𝓝 0) (𝓝 (qBaseD g γ)):=by
  have P:Tendsto (fun a:ℝ=>a^2) (𝓝 0) (𝓝 0):=by simpa[Pi.pow_def] using ((continuous_id.pow 2).continuousAt (x:=(0:ℝ))).tendsto
  exact P.prodMk_nhds ((isothermal_integral_limit g γ).comp P)
theorem finite_amplitude_Einstein_KG (g γ:ℝ):∀ᶠ a:ℝ in 𝓝 0,∀u∈Ioo (0:ℝ) 1,
    let v:=qHairSolution g γ a;let t:=qHairT g γ a;let m:=qAreaMass g γ t v;let χ:=qSolvedLapse γ v
    deriv χ u=2*γ*u*(deriv v u)^2 ∧
    deriv m u=2*γ*qSeedNorm v u*m u-γ*qAreaLoad g t v u ∧
    qAreaKG g t m χ v u=0:=by
  filter_upwards[qHair_eventual g γ] with a Y u U
  have V:=qFromRatio_seed (qHairH_reg a (qHairState g γ (a^2)).1)
  refine ⟨?_,(qAreaMass_jet g γ (qHairT g γ a) V U).deriv,finite_amplitude_KG g γ a Y U⟩
  change deriv (qSolvedLapse γ (qFromRatio (qHairH a (qHairState g γ (a^2)).1))) u=_
  rw[(qSolvedLapse_jet V γ U).deriv,qSeedNorm];unfold qHairSolution qHairField;ring
#print axioms finite_amplitude_Einstein_KG
end
end AdS4CFT3.Scalar.Thermal
