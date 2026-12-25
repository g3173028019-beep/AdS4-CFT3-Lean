import AdS4CFT3.DiskQESNonradialCorrectedNorm
import AdS4CFT3.DiskQESAngularHemisphere

/-!
# The actual two-dimensional nonlinear QES residual with the cubic graph

For two genuine graph functions h and k, suppose that their first
partial derivatives are differentiable in both spatial directions in
the interior. The graph εh+ε³k then has exact nonlinear radial and
angular area momenta. After subtracting ε times the linear Jacobi
operator, dividing by ε³ and taking ε→0, their combined *actual*
divergence is Jacobi(k)+div of the geometric cubic current of h.
Thus solving the cubic correction equation cancels the actual
nonlinear Euler residual, not just an algebraically defined source.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES
open AnnularRT

structure InteriorGraphJets (h : ℝ→ℝ→ℝ) : Prop where
  p0 : ∀t∈Ioo (0:ℝ) 1,∀φ,DifferentiableAt ℝ (fun x=>h x φ) t
  q0 : ∀t∈Ioo (0:ℝ) 1,∀φ,DifferentiableAt ℝ (h t) φ
  pt : ∀t∈Ioo (0:ℝ) 1,∀φ,DifferentiableAt ℝ (fun x=>graphRadial h x φ) t
  qt : ∀t∈Ioo (0:ℝ) 1,∀φ,DifferentiableAt ℝ (fun x=>graphAngular h x φ) t
  pφ : ∀t∈Ioo (0:ℝ) 1,∀φ,DifferentiableAt ℝ (graphRadial h t) φ
  qφ : ∀t∈Ioo (0:ℝ) 1,∀φ,DifferentiableAt ℝ (graphAngular h t) φ

def linearRadial (h : ℝ→ℝ→ℝ) (t φ : ℝ) := radialWeight t*graphRadial h t φ
def linearAngular (h : ℝ→ℝ→ℝ) (t φ : ℝ) := angularWeight t*graphAngular h t φ

theorem radial_weight_diff {t : ℝ} (T : t∈Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ radialWeight t := by
  unfold radialWeight ang
  fun_prop (disch:=exact pow_ne_zero _ T.1.ne')

theorem linear_radial_diff {h : ℝ→ℝ→ℝ} (H : InteriorGraphJets h)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    DifferentiableAt ℝ (fun x=>linearRadial h x φ) t :=
  (radial_weight_diff T).mul (H.pt t T φ)

theorem linear_angular_diff {h : ℝ→ℝ→ℝ} (H : InteriorGraphJets h)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    DifferentiableAt ℝ (linearAngular h t) φ :=
  (H.qφ t T φ).const_mul _

theorem graph_norm_radial_diff {h : ℝ→ℝ→ℝ} (H : InteriorGraphJets h)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    DifferentiableAt ℝ (fun x=>graphNorm h x φ) t := by
  have J : DifferentiableAt ℝ ang t:=by unfold ang;fun_prop
  exact norm_coordinate_jet (ang_pos T).ne' J.hasDerivAt (H.pt t T φ).hasDerivAt (H.qt t T φ).hasDerivAt

theorem graph_norm_angular_diff {h : ℝ→ℝ→ℝ} (H : InteriorGraphJets h)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    DifferentiableAt ℝ (graphNorm h t) φ :=
  norm_coordinate_jet (ang_pos T).ne' (hasDerivAt_const φ (ang t)) (H.pφ t T φ).hasDerivAt (H.qφ t T φ).hasDerivAt

theorem graph_mixed_radial_diff {h k : ℝ→ℝ→ℝ} (H : InteriorGraphJets h) (J : InteriorGraphJets k)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    DifferentiableAt ℝ (fun x=>graphMixedNorm h k x φ) t := by
  have A : DifferentiableAt ℝ ang t:=by unfold ang;fun_prop
  exact mixed_coordinate_jet (ang_pos T).ne' A.hasDerivAt (H.pt t T φ).hasDerivAt (H.qt t T φ).hasDerivAt
    (J.pt t T φ).hasDerivAt (J.qt t T φ).hasDerivAt

theorem graph_mixed_angular_diff {h k : ℝ→ℝ→ℝ} (H : InteriorGraphJets h) (J : InteriorGraphJets k)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    DifferentiableAt ℝ (graphMixedNorm h k t) φ :=
  mixed_coordinate_jet (ang_pos T).ne' (hasDerivAt_const φ (ang t)) (H.pφ t T φ).hasDerivAt (H.qφ t T φ).hasDerivAt
    (J.pφ t T φ).hasDerivAt (J.qφ t T φ).hasDerivAt

def physicalRadialCurrent (h : ℝ→ℝ→ℝ) (t φ : ℝ) :=
  radialMomentum t (graphRadial h t φ) (graphAngular h t φ)
def physicalAngularCurrent (h : ℝ→ℝ→ℝ) (t φ : ℝ) :=
  angularMomentum t (graphRadial h t φ) (graphAngular h t φ)
def nonlinearGraphEuler (h : ℝ→ℝ→ℝ) (t φ : ℝ) :=
  deriv (fun x=>physicalRadialCurrent h x φ) t+deriv (physicalAngularCurrent h t) φ

theorem corrected_physical_current_forms {h k : ℝ→ℝ→ℝ}
    (H : InteriorGraphJets h) (J : InteriorGraphJets k)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ eps : ℝ):
    physicalRadialCurrent (correctedGraph h k eps) t φ=
      correctedCurrent eps (fun x=>linearRadial h x φ) (fun x=>linearRadial k x φ)
        (fun eps x=>scaledCorrectedNorm h k eps x φ) t ∧
    physicalAngularCurrent (correctedGraph h k eps) t φ=
      correctedCurrent eps (linearAngular h t) (linearAngular k t) (fun eps=>scaledCorrectedNorm h k eps t) φ := by
  have P:=physical_radial_derivative (H.p0 t T φ) (J.p0 t T φ) eps
  have Q:=physical_angular_derivative (H.q0 t T φ) (J.q0 t T φ) eps
  have E (p q : ℝ):K t (eps*p) (eps*q)=eps^2*K t p q:=by unfold K;ring
  constructor
  · unfold physicalRadialCurrent;rw [P,Q]
    unfold radialMomentum gramRoot correctedCurrent currentProfile scaledCorrectedNorm linearRadial
    rw [E];ring
  · unfold physicalAngularCurrent;rw [P,Q]
    unfold angularMomentum gramRoot correctedCurrent currentProfile scaledCorrectedNorm linearAngular
    rw [E];ring

theorem corrected_radial_divergence_eq {h k : ℝ→ℝ→ℝ} (H : InteriorGraphJets h) (J : InteriorGraphJets k)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ eps : ℝ) :
    deriv (fun x=>physicalRadialCurrent (correctedGraph h k eps) x φ) t=
      deriv (correctedCurrent eps (fun x=>linearRadial h x φ) (fun x=>linearRadial k x φ)
        (fun eps x=>scaledCorrectedNorm h k eps x φ)) t := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using (corrected_physical_current_forms H J X φ eps).1

theorem corrected_angular_divergence_eq {h k : ℝ→ℝ→ℝ} (H : InteriorGraphJets h) (J : InteriorGraphJets k)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ eps : ℝ) :
    deriv (physicalAngularCurrent (correctedGraph h k eps) t) φ=
      deriv (correctedCurrent eps (linearAngular h t) (linearAngular k t)
        (fun eps=>scaledCorrectedNorm h k eps t)) φ := by
  rw [show physicalAngularCurrent (correctedGraph h k eps) t=
    correctedCurrent eps (linearAngular h t) (linearAngular k t) (fun eps=>scaledCorrectedNorm h k eps t) from
    funext fun θ=>(corrected_physical_current_forms H J T θ eps).2]

theorem jacobi_divergence (h : ℝ→ℝ→ℝ) (t φ : ℝ) :
    Angular.jacobiPDE h t φ=deriv (fun x=>linearRadial h x φ) t+
      deriv (linearAngular h t) φ := by
  unfold Angular.jacobiPDE linearRadial graphRadial linearAngular graphAngular
  rw [deriv_const_mul_field]

#print axioms corrected_physical_current_forms
end AdS4CFT3.DiskQES
