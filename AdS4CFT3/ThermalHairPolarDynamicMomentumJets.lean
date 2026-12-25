import AdS4CFT3.ThermalHairPolarDynamicFullCoordinateVelocity

/-!
# Actual momentum evolution in the finite-hair Darboux chart

The canonical momenta depend on the real physical background and
the original constrained fields. Differentiating their actual
coefficients and the original C and scalar normal rows yields
the exact momentum evolution. The formula contains only local
background derivatives and the physical five-cell velocity,
rather than an unproved frequency-dependent potential.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

variable {R : ℝ} {d s Z p b mass : ℝ→ℂ} {γ lam z : ℂ}

def coeffA (d s Z p b : ℝ→ℂ) (γ lam : ℂ) (r : ℝ):ℂ:=
  formA r (d r) (s r) (Z r) (p r) (b r) γ lam
def coeffB (d s Z p b : ℝ→ℂ) (γ lam z : ℂ) (r : ℝ):ℂ:=
  formB r (d r) (s r) (Z r) (p r) (b r) γ lam z
def coeffC (d s Z p : ℝ→ℂ) (γ lam : ℂ) (r : ℝ):ℂ:=
  formC r (d r) (s r) (Z r) (p r) γ lam
def coeffD (d s Z p b : ℝ→ℂ) (γ lam : ℂ) (r : ℝ):ℂ:=
  formD r (d r) (s r) (Z r) (p r) (b r) γ lam
def coeffK (d s Z p : ℝ→ℂ) (γ lam : ℂ) (r : ℝ):ℂ:=
  formK r (d r) (s r) (Z r) (p r) γ lam

structure SmoothBackground (R : ℝ) (d s Z p b : ℝ→ℂ) : Prop where
  lapse : ∀r>R,DifferentiableAt ℝ d r
  speed : ∀r>R,DifferentiableAt ℝ s r
  redshift : ∀r>R,DifferentiableAt ℝ Z r
  gradient : ∀r>R,DifferentiableAt ℝ p r
  force : ∀r>R,DifferentiableAt ℝ b r

theorem coefficient_differentiable (G : PhysicalJets (lam:=lam) R d s Z p b γ)
    (S : SmoothBackground R d s Z p b) {r : ℝ} (hr : R<r):
    DifferentiableAt ℝ (coeffA d s Z p b γ lam) r ∧
    DifferentiableAt ℝ (coeffB d s Z p b γ lam z) r ∧
    DifferentiableAt ℝ (coeffC d s Z p γ lam) r ∧
    DifferentiableAt ℝ (coeffD d s Z p b γ lam) r ∧
    DifferentiableAt ℝ (coeffK d s Z p γ lam) r:=by
  have j:=S.lapse r hr;have k:=S.speed r hr;have l:=S.redshift r hr
  have m:=S.gradient r hr;have n:=S.force r hr
  have tn:=G.chartTotal r hr
  have x:DifferentiableAt ℝ (fun t : ℝ=>(t:ℂ)) r:=Complex.ofRealCLM.differentiableAt
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    first | unfold coeffA formA | unfold coeffB formB | unfold coeffC formC | unfold coeffD formD | unfold coeffK formK
    unfold total ell at tn ⊢
    fun_prop (disch:=exact tn)

def gravMomentumCurve (d s Z p b : ℝ→ℂ) (γ lam z : ℂ) (w : ℝ→Cell) (r : ℝ):ℂ:=
  gravMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam z (curve s p z w r)
def scalarMomentumCurve (d s Z p b : ℝ→ℂ) (γ lam z : ℂ) (w : ℝ→Cell) (r : ℝ):ℂ:=
  scalarMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam (curve s p z w r)

def gravMomentumVelocity (d s Z p b mass : ℝ→ℂ) (γ lam z : ℂ) (r : ℝ) (w : Cell):ℂ:=
  let u:=read r (s r) (p r) z w
  let v:=velocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z w
  deriv (coeffA d s Z p b γ lam) r*u.area+coeffA d s Z p b γ lam r*v 2+
  deriv (coeffB d s Z p b γ lam z) r*u.scalar+
    coeffB d s Z p b γ lam z r*scalarVelocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z w+
  deriv (coeffC d s Z p γ lam) r*u.normal+coeffC d s Z p γ lam r*v 4

def scalarMomentumVelocity (d s Z p b mass : ℝ→ℂ) (γ lam z : ℂ) (r : ℝ) (w : Cell):ℂ:=
  let u:=read r (s r) (p r) z w
  let v:=velocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z w
  deriv (coeffK d s Z p γ lam) r*u.normal+coeffK d s Z p γ lam r*v 4-
    (deriv (coeffD d s Z p b γ lam) r*u.area+coeffD d s Z p b γ lam r*v 2)

theorem true_canonical_momentum_jets (G : PhysicalJets (lam:=lam) R d s Z p b γ)
    (S : SmoothBackground R d s Z p b) {w : ℝ→Cell} (W : OnShell R d s Z p b mass γ lam z w)
    {r : ℝ} (hr : R<r):
    HasDerivAt (gravMomentumCurve d s Z p b γ lam z w)
      (gravMomentumVelocity d s Z p b mass γ lam z r (w r)) r ∧
    HasDerivAt (scalarMomentumCurve d s Z p b γ lam z w)
      (scalarMomentumVelocity d s Z p b mass γ lam z r (w r)) r:=by
  obtain ⟨A,B,C,D,K⟩:=coefficient_differentiable (z:=z) G S hr
  have area:=W.wave r hr 2
  have matter:=actual_scalar_jet G W hr
  have normal:=W.wave r hr 4
  constructor
  · have j:=((A.hasDerivAt.fun_mul area).fun_add (B.hasDerivAt.fun_mul matter)).fun_add
      (C.hasDerivAt.fun_mul normal)
    change HasDerivAt (fun t=>coeffA d s Z p b γ lam t*w t 2+
      coeffB d s Z p b γ lam z t*(curve s p z w t).scalar+coeffC d s Z p γ lam t*w t 4) _ r
    apply j.congr_deriv
    dsimp only [gravMomentumVelocity,curve,read];ring
  · have j:=(K.hasDerivAt.fun_mul normal).fun_sub (D.hasDerivAt.fun_mul area)
    change HasDerivAt (fun t=>coeffK d s Z p γ lam t*w t 4-coeffD d s Z p b γ lam t*w t 2) _ r
    exact j

#print axioms coefficient_differentiable
#print axioms true_canonical_momentum_jets
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
