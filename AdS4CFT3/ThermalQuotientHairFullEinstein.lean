import AdS4CFT3.ThermalQuotientHairMetricJets
import AdS4CFT3.RenyiFields

/-! In a horocyclic chart of the compact hyperbolic surface, all sixteen
Einstein–scalar equations with actual coordinate derivatives of the
Christoffels, on the nonlinear BF hair branch. The quotient itself is a
global geometric input; the tensor field equations are local. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter AdS4CFT3.Graviton
open scoped Topology
noncomputable section

def qTranslatedField (R:ℝ)(f p b:ℝ→ℝ)(D:∀r,R<r→HasDerivAt f (p r) r)(E:∀r,R<r→HasDerivAt p (b r) r):Field:=
  Renyi.single (fun x=>f (R+x)) (fun x=>p (R+x)) (fun x=>b (R+x))
    (fun x X=>by apply ((D _ (by linarith)).comp x ((hasDerivAt_id' x).const_add R)).congr_deriv;ring)
    (fun x X=>by apply ((E _ (by linarith)).comp x ((hasDerivAt_id' x).const_add R)).congr_deriv;ring)
variable {g γ R:ℝ}{M χ φ:ℝ→ℝ}(A:QArealExterior g γ R M χ φ)
def qEinsteinField (i:I):Field:=
  if i=0 then qTranslatedField R (qAInv M) (qAInvP g γ M φ) (qAInvB g γ M φ) (fun _ B=>qMetricInv_jet A B) (fun _ B=>qMetricInv_second A B)
  else if i=1 then qTranslatedField R (qAT M χ) (qATP g γ M χ φ) (qATB g γ M χ φ) (fun _ B=>qMetricT_jet A B) (fun _ B=>qMetricT_second A B)
  else if i=2 then (Renyi.sqRad R).prod Renyi.horo else Renyi.sqRad R
def qArealGrid (g γ:ℝ)(M χ φ:ℝ→ℝ)(r η:ℝ):I→Grid:=qGravityGrid r (qAF M r) (qAFP g γ M φ r) (qAFB g γ M φ r) (qAT M χ r) (qATP g γ M χ φ r) (qATB g γ M χ φ r) (Real.exp (2*η))
lemma qEinsteinField_jet (x η:ℝ):eval (qEinsteinField A) x η=qArealGrid g γ M χ φ (R+x) η:=by
  funext i;fin_cases i <;> simp[qEinsteinField,qArealGrid,qGravityGrid,Renyi.grid,qTranslatedField,Renyi.single,Renyi.sqRad,Renyi.horo,Field.prod,Grid.prod,eval,qAInv,qAInvP,qAInvB] <;> ring <;> simp
def qActualRic (f:I→Field)(x η:ℝ)(j k:I):ℝ:=
  (∑ i:I,(coordD i (fun t s=>gamma (eval f t s) i j k) x η-coordD k (fun t s=>gamma (eval f t s) i j i) x η))+
  ∑i:I,∑l:I,(gamma (eval f x η) i i l*gamma (eval f x η) l j k-gamma (eval f x η) i k l*gamma (eval f x η) l j i)
theorem exact_chart_einstein (x η:ℝ)(X:0<x)(i j:I):
    let r:=R+x;let G:=qEinsteinField A;let e:=eval G x η
    qActualRic G x η i j=(-3+2*γ*qPotential g (φ r))*(if i=j then (e i).v else 0)+(if i=0 ∧ j=0 then 2*γ*(deriv φ r)^2 else 0):=by
  let r:=R+x;have B:R<r:=by dsimp [r];linarith
  have P:=A.radius.trans B
  have F:qAF M r≠0:=(A.black r B).ne';have E:Real.exp (-2*χ r)≠0:=Real.exp_ne_zero _;have H:Real.exp (2*η)≠0:=Real.exp_ne_zero _
  have N(l:I):((qEinsteinField A l).jet x η).v≠0:=by
    change (eval (qEinsteinField A) x η l).v≠0;rw[qEinsteinField_jet];change (qArealGrid g γ M χ φ r η l).v≠0
    fin_cases l <;> norm_num[qArealGrid,qGravityGrid,Renyi.grid,qAT,F,P.ne',E,H]
  dsimp only;rw[show qActualRic (qEinsteinField A) x η i j=ricci (eval (qEinsteinField A) x η) i j from (ricci_from_actual_derivatives _ X N i j).symm,qEinsteinField_jet]
  exact curvature_all_sourced r (M r) (qMassPrime g γ M φ r) (χ r) (deriv φ r) (deriv (deriv φ) r) (qPotential g (φ r)) (qPotentialD g (φ r)) γ (Real.exp (2*η)) P.ne' F H rfl (A.kg r B) i j
theorem exact_hairy_four_dimensional (g γ:ℝ):∀ᶠ a:ℝ in 𝓝 0,
    let R:=qHairR g γ a;let v:=qHairSolution g γ a;let m:=qAreaMass g γ (qShapeShift R) v;let χ:=qSolvedLapse γ v;let φ:=qPull R v
    ∃G:I→Field,(∀x η,eval G x η=qArealGrid g γ (qPhysM R m) (qPull R χ) φ (R+x) η) ∧
    ∀x η,0<x→∀i j:I,qActualRic G x η i j=(-3+2*γ*qPotential g (φ (R+x)))*(if i=j then (eval G x η i).v else 0)+(if i=0 ∧ j=0 then 2*γ*(deriv φ (R+x))^2 else 0):=by
  filter_upwards[hair_areal_data g γ] with a A;exact ⟨qEinsteinField A,qEinsteinField_jet A,exact_chart_einstein A⟩
#print axioms exact_hairy_four_dimensional
end
end AdS4CFT3.Scalar.Thermal
