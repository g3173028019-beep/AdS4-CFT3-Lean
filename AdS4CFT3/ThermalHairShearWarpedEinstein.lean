import AdS4CFT3.ThermalHairShearWarpedRicci
import AdS4CFT3.ThermalHairShearHyperbolicChart

/-!
# Curvature-shifted vector equation from the warped Einstein–scalar tensor

For a radial real scalar, the mixed variation of the trace-reversed
matter equation is its background angular Ricci multiplier times h_ai.
Subtracting it from the Palatini mixed Ricci leaves the antisymmetric
orbit curl plus −K times B_a and δdV_i/2. The orbit geometry, including
the lapse derivative through the orbit covariant curl divergence, is
not replaced by a flat or vacuum black-hole background. The closure
at K=−1 gives (D_b(r⁴K_a{}^b)/r² + (λ+2)B_a)V_i/2.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.AxialGeometry
open HorizonVector

abbrev V3 := I→I→I→ℝ

/-- Partial derivative of C^b_a along coordinate b in the intrinsic orbit
normal frame, with the derivative of its freely varying orbit curl supplied
as its actual covariant jet DK_cab=∇_c(∇_a B_b−∇_b B_a). -/
def derivativeC (r : ℝ) (dr B : V1) (Hess DB : V2) (DK : V3) (a b : I) :=
  r*dr b*signO b*(DB a b-DB b a) + r^2/2*signO b*DK b a b -
    (dr b*signO b*dr b+r*signO b*Hess b b)*B a-r*signO b*dr b*DB b a

def divergenceC (r : ℝ) (dr B : V1) (Hess DB : V2) (DK : V3) (a : I) :=
  ∑ b:I,derivativeC r dr B Hess DB DK a b

def boxRadius (Hess : V2) := ∑ b:I,signO b*Hess b b

/-- r² Ric^i_i of the unperturbed warped product (no sum over i). -/
def backgroundAngular (K r : ℝ) (dr : V1) (Hess : V2) :=
  K-r*boxRadius Hess-innerO dr dr

/-- D_b(r⁴ K_a{}^b). This is a covector on the orbit. -/
def weightedOrbitCurl (r : ℝ) (dr : V1) (DB : V2) (DK : V3) (a : I) :=
  ∑ b:I,signO b*(4*r^3*dr b*(DB a b-DB b a)+r^4*DK b a b)

def mixedEinstein (K r : ℝ) (dr B V : V1) (Hess DB DV : V2)
    (DK : V3) (ddV : V1) (a i : I) :=
  mixedRicci r dr B V DB DV (divergenceC r dr B Hess DB DK) ddV a i -
  backgroundAngular K r dr Hess*B a*V i

/-- Before separation of variables or imposing a harmonic eigenvalue. -/
theorem mixed_palatini (K : ℝ) {r : ℝ} (hr : r≠0) (dr B V : V1) (Hess DB DV : V2)
    (DK : V3) (ddV : V1) (a i : I) :
    mixedEinstein K r dr B V Hess DB DV DK ddV a i =
      (weightedOrbitCurl r dr DB DK a/(2*r^2)-K*B a)*V i+B a/2*ddV i := by
  unfold mixedEinstein mixedRicci
  rw [correction_mixed dr B V DB DV hr]
  simp only [backgroundAngular,boxRadius,weightedOrbitCurl,divergenceC,derivativeC,
    mixedC,mixedP,innerO,Fin.sum_univ_two]
  field_simp
  ring

theorem hodge_delta_d {Γ : Type*} {T : Γ→DeckMap} {f : Form} {lam : ℝ}
    (V : Admissible T lam f) (y x : ℝ) :
    let u:=f.jet y x
    deltaTwo (Real.exp y) (exterior u) (gradExterior u)=mulPair lam u.v := by
  have h:=V.hodge y x
  unfold hodgeLaplace at h
  rw [f.coclosed_gradient V.coclosed] at h
  simpa using h

/-- For every co-closed mode, the apparent curvature mass arises from
the actual background matter subtraction and the Hodge curl; it is not
prescribed as an orbit source by assumption. -/
theorem hyperbolic_vector_projection {r : ℝ} (hr : r≠0) (lam : ℝ) (dr B V : V1)
    (Hess DB DV : V2) (DK : V3) (ddV : V1) (h : ∀ i,ddV i=lam*V i) (a i : I) :
    mixedEinstein (-1) r dr B V Hess DB DV DK ddV a i =
      (weightedOrbitCurl r dr DB DK a/r^2+axialMass lam*B a)*V i/2 := by
  rw [mixed_palatini _ hr,h]
  unfold axialMass
  ring

/-- Horocyclic covector components converted to an orthonormal fiber
frame. The scale in the x component also converts δdV; hence the same
separation factor holds in the frame used for the curvature calculation. -/
def frameForm (L : ℝ) (v : Pair) : V1 := ![v.1,v.2/L]

theorem frame_eigen (L c : ℝ) (u v : Pair) (e : u=mulPair c v) (i : I) :
    frameForm L u i=c*frameForm L v i := by
  rw [e]
  fin_cases i <;> simp [frameForm,mulPair] <;> ring

theorem compact_angular_mixed {Γ : Type*} {T : Γ→DeckMap} {f : Form} {lam r : ℝ}
    (V : Admissible T lam f) (hr : r≠0) (y x : ℝ) (dr B : V1)
    (Hess DB DV : V2) (DK : V3) (a i : I) :
    let u:=f.jet y x; let L:=Real.exp y; let v:=frameForm L u.v
    let dd:=frameForm L (deltaTwo L (exterior u) (gradExterior u))
    mixedEinstein (-1) r dr B v Hess DB DV DK dd a i =
      (weightedOrbitCurl r dr DB DK a/r^2+axialMass lam*B a)*v i/2 := by
  dsimp only
  apply hyperbolic_vector_projection hr
  exact frame_eigen _ _ _ _ (hodge_delta_d V y x)

/-- The scalar perturbation in the axial tensor gauge vanishes. The
background scalar has no angular gradient; its scalar-equation variation
has only the trace of the symmetric angular strain. -/
theorem scalar_source_trace (r : ℝ) (B : V1) (DV : V2) (a : I)
    (c : DV 0 0+DV 1 1=0) :
    (∑ i:I,r^2/2*signO a*B a*(DV i i+DV i i))=0 := by
  rw [Fin.sum_univ_two]
  linear_combination r^2*signO a*B a*c

#print axioms compact_angular_mixed
end AdS4CFT3.Scalar.Thermal.AxialGeometry
