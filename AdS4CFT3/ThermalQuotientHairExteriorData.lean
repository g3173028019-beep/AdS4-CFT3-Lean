import AdS4CFT3.ThermalQuotientHairArealKG
/-! The actual nonperturbative compact-BF branch supplies all regular
areal-radius ODE data used in the coordinate Einstein tensor. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qMassPrime (g γ:ℝ)(M φ:ℝ→ℝ)(r:ℝ):ℝ:=γ*r^2*(qBlack r (M r)*(deriv φ r)^2/2+qPotential g (φ r))
def qChiPrime (γ:ℝ)(φ:ℝ→ℝ)(r:ℝ):ℝ:= -γ*r*(deriv φ r)^2
structure QArealExterior (g γ R:ℝ)(M χ φ:ℝ→ℝ):Prop where
  radius:0<R
  black:∀r,R<r→0<qBlack r (M r)
  scalar:∀r,R<r→DifferentiableAt ℝ φ r
  scalar₂:∀r,R<r→DifferentiableAt ℝ (deriv φ) r
  mass:∀r,R<r→HasDerivAt M (qMassPrime g γ M φ r) r
  lapse:∀r,R<r→HasDerivAt χ (qChiPrime γ φ r) r
  kg:∀r,R<r→qArealKGValue r (qBlack r (M r)) (qBlackD r (M r) (qMassPrime g γ M φ r)) (qChiPrime γ φ r) (deriv φ r) (deriv (deriv φ) r) (qPotentialD g (φ r))=0
set_option maxHeartbeats 900000 in
theorem qArealData_of_compact (g γ:ℝ){R:ℝ}(A:0<R){v:ℝ→ℝ}(V:QGravitySeed v)
    (D:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ v u)(D2:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (deriv v) u)
    (F:∀u∈Ioo (0:ℝ) 1,0<qBlack (R/sqrt u) (qVacMass R+R^3*qAreaMass g γ (qShapeShift R) v u))
    (K:∀u∈Ioo (0:ℝ) 1,qAreaKG g (qShapeShift R) (qAreaMass g γ (qShapeShift R) v) (qSolvedLapse γ v) v u=0):
    QArealExterior g γ R (qPhysM R (qAreaMass g γ (qShapeShift R) v)) (qPull R (qSolvedLapse γ v)) (qPull R v):=by
  let t:=qShapeShift R;let m:=qAreaMass g γ t v;let χ:=qSolvedLapse γ v
  let φ:=qPull R v;let M:=qPhysM R m
  have M1(r:ℝ)(B:R<r):HasDerivAt M (qMassPrime g γ M φ r) r:=by
    have P:=A.trans B;let u:=qUAR R r;have U:=qUAR_mem A B
    have J:=(qPull_jet P.ne' (qAreaMass_jet g γ t V U)).const_mul (R^3)
    apply (J.const_add (qVacMass R)).congr_deriv
    have T:=qMass_radial A B m (deriv v u) (qPotential g (v u)) γ
    unfold qMassPrime;rw[show deriv φ r=_ from (qPull_jet P.ne' (D u U).hasDerivAt).deriv]
    unfold qAreaLoad qSeedNorm at *;convert T using 1 <;> first | rfl | ring
  have C1(r:ℝ)(B:R<r):HasDerivAt (qPull R χ) (qChiPrime γ φ r) r:=by
    have P:=A.trans B;let u:=qUAR R r;have U:=qUAR_mem A B
    apply (qPull_jet P.ne' (qSolvedLapse_jet V γ U)).congr_deriv
    unfold qChiPrime;rw[show deriv φ r=_ from (qPull_jet P.ne' (D u U).hasDerivAt).deriv];unfold qSeedNorm;linear_combination qLapse_radial A B (deriv v u) γ
  refine ⟨A,?_,fun r B=>(qPull_jet (A.trans B).ne' (D _ (qUAR_mem A B)).hasDerivAt).differentiableAt,
    fun r B=>qPull_diff2 A B D (D2 _ (qUAR_mem A B)),M1,C1,?_⟩
  · intro r B;let u:=qUAR R r;have U:=qUAR_mem A B
    have G:=F u U;change 0<qBlack (R/sqrt u) (qVacMass R+R^3*m u) at G
    have E:R/sqrt u=r:=by rw[show sqrt u=R/r from qUAR_sqrt A B];field_simp[(A.trans B).ne',A.ne']
    rw[E] at G;exact G
  · intro r B;let u:=qUAR R r;have U:=qUAR_mem A B;have P:=A.trans B
    have J:=K u U
    have W:=qCompFlux_d g t U.1 (qAreaMass_jet g γ t V U).differentiableAt (qSolvedLapse_jet V γ U).differentiableAt (D2 u U) J
    exact qArealFlux_residual g P.ne' m χ v (qBlack_jet P.ne' (M1 r B)) (C1 r B) (qPull_diff2 A B D (D2 u U)).hasDerivAt (qAreal_flux_kg g A B m χ v D W)
set_option maxHeartbeats 900000 in
theorem hair_areal_data (g γ:ℝ):∀ᶠ a:ℝ in 𝓝 0,
    let R:=qHairR g γ a;let v:=qHairSolution g γ a;let m:=qAreaMass g γ (qShapeShift R) v;let χ:=qSolvedLapse γ v
    QArealExterior g γ R (qPhysM R m) (qPull R χ) (qPull R v):=by
  filter_upwards[hair_cone_exact g γ,globally_regular_hair_exterior g γ,finite_amplitude_Einstein_KG g γ] with a C F K
  let R:=qHairR g γ a;let v:=qHairSolution g γ a;let t:=qShapeShift R;let m:=qAreaMass g γ t v;let χ:=qSolvedLapse γ v
  let φ:=qPull R v;let M:=qPhysM R m;have A:0<R:=C.1
  have V:QGravitySeed v:=qFromRatio_seed (qHairH_reg a _)
  have D(u:ℝ)(U:u∈Ioo (0:ℝ) 1):DifferentiableAt ℝ v u:=(qFromRatio_jet (qHairH_reg a _) ⟨U.1,U.2.le⟩).differentiableAt
  have D2(u:ℝ)(U:u∈Ioo (0:ℝ) 1):DifferentiableAt ℝ (deriv v) u:=qHairField_diff2 a _ U
  apply qArealData_of_compact g γ A V D D2 F
  intro u U;rw[show qShapeShift R=qHairT g γ a from C.2.1];exact (K u U).2.2
#print axioms hair_areal_data
end
end AdS4CFT3.Scalar.Thermal
