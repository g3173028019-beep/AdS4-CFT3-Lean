import AdS4CFT3.ThermalHairShearWarpedConnection
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Intrinsic two-dimensional curvature variation in the longitudinal orbit

The otherwise undetermined trace of δRic^(2) does not enter its mixed
or trace-free Einstein components. This follows from Ric^(2)=K g for
Lorentzian as well as Riemannian metrics. Rather than assuming that
cancellation, the four-index curvature is reduced by its two pair
antisymmetries, contracted with the explicit inverse of an arbitrary
symmetric 2×2 metric, and differentiated along a metric family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open AxialGeometry Set Filter
open scoped Topology

abbrev Curv2 := I→I→I→I→ℝ

def epsO (a b : I) : ℝ := if a=b then 0 else if a=0 then 1 else -1

theorem gauss_pair (F : Curv2) (ab : ∀ a b c d,F a b c d= -(F b a c d))
    (cd : ∀ a b c d,F a b c d= -(F a b d c)) (a b c d : I) :
    F a b c d=F 0 1 0 1*epsO a b*epsO c d := by
  have za (a c d : I) : F a a c d=0:=by linarith [ab a a c d]
  have zc (a b c : I) : F a b c c=0:=by linarith [cd a b c c]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [epsO,za,zc] <;> linarith [ab 0 1 1 0,ab 0 1 0 1,cd 0 1 0 1]

def metric2 (a b c : ℝ) : V2 := ![![a,b],![b,c]]
def inverse2 (a b c : ℝ) : V2 :=
  ![![c/(a*c-b^2),-b/(a*c-b^2)],![-b/(a*c-b^2),a/(a*c-b^2)]]
def contract2 (G : V2) (F : Curv2) (i j : I) :=
  ∑ x:I,∑ y:I,G x y*F x i y j

theorem metric_inverse {a b c : ℝ} (D : a*c-b^2≠0) (i j : I) :
    (∑ x:I,inverse2 a b c i x*metric2 a b c x j)=delta i j := by
  have D':c*a-b^2≠0:=by simpa [mul_comm] using D
  fin_cases i <;> fin_cases j <;> simp [inverse2,metric2,delta,Fin.sum_univ_two] <;>
    field_simp [D,D'] <;> ring

theorem two_dimensional_ricci (a b c : ℝ) (F : Curv2)
    (ab : ∀ a b c d,F a b c d= -(F b a c d)) (cd : ∀ a b c d,F a b c d= -(F a b d c))
    (i j : I) : contract2 (inverse2 a b c) F i j =
      (F 0 1 0 1/(a*c-b^2))*metric2 a b c i j := by
  let U:=F 0 1 0 1
  have shape:F=fun a b c d=>U*epsO a b*epsO c d:=
    funext (fun a=>funext (fun b=>funext (fun c=>funext (gauss_pair F ab cd a b c))))
  change _=(U/(a*c-b^2))*metric2 a b c i j
  conv_lhs => rw [shape]
  fin_cases i <;> fin_cases j <;>
    simp [contract2,inverse2,metric2,Fin.sum_univ_two,epsO] <;> ring

/-- If R=K g in a neighborhood in the deformation parameter,
dR/dε=K h+K' g. Both terms refer to the same varying orbit metric. -/
theorem intrinsic_metric_derivative {K g R : ℝ→ℝ} {k h e : ℝ}
    (D : HasDerivAt K k e) (G : HasDerivAt g h e)
    (GE : R=ᶠ[𝓝 e] fun t=>K t*g t) :
    HasDerivAt R (K e*h+k*g e) e := by
  exact ((D.fun_mul G).congr_of_eventuallyEq GE).congr_deriv (by ring)

/-- The off-diagonal curvature of a varied diagonal background is
K δg_tr. The second (trace-free) combination cancels δK as well. -/
theorem gauss_constraints {A B : ℝ} (a : A≠0) (b : B≠0) (K dK H Atr : ℝ) :
    K*Atr+dK*0=K*Atr ∧
    (K*(A*H)+dK*(-A))/A+(K*(B*H)+dK*B)/B=2*K*H := by
  constructor
  · ring
  · field_simp; ring

#print axioms two_dimensional_ricci
end AdS4CFT3.Scalar.Thermal.Polar
