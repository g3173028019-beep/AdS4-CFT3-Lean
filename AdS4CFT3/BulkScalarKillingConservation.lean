import AdS4CFT3.BulkScalarCurrentJets

/-!
# Off-shell Ward identity and local conservation of modular energy

Differentiate the densitized true scalar stress current in four
directions. The symmetric spacetime Hessian cancels before imposing
the equation of motion. The remaining metric terms vanish by the
conformal-Killing identities of the disk boost on the Poincaré chart.
Thus the divergence at every positive-depth event is the off-shell
Klein–Gordon residual times the boost derivative of the field.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.ScalarModularCurrent
open BulkDiskModular

def residual (M f : ℝ) (X p : Vec) (s : Fin 4→Vec) :=
  -s 0 0+s 1 1+s 2 2+s 3 3-2*p 3/X 3-M*f/(X 3)^2
def traceK (B : Fin 4→Vec) := four (fun i=>B i i)
def shearK (p : Vec) (B : Fin 4→Vec) := four (fun i=>sign i*p i*pairing p (B i))
def geometryDefect (M f : ℝ) (X p k : Vec) (B : Fin 4→Vec) :=
  (traceK B-2*k 3/X 3)*massLag M f X p-shearK p B-M*f^2*k 3/(X 3)^3

def generalJet (L M f : ℝ) (X p k : Vec) (s B : Fin 4→Vec) (i : Fin 4) :=
  conformalJet L X (basis i)*(k i*massLag M f X p-sign i*p i*pairing p k)+
    conformal L X*(B i i*massLag M f X p+k i*lagJet M f (p i) X (basis i) p (s i)-
      sign i*(s i i*pairing p k+p i*(pairing (s i) k+pairing p (B i))))

set_option maxHeartbeats 600000 in
theorem ward_decomposition (L M f : ℝ) (X p k : Vec) (s B : Fin 4→Vec)
    (Z : 0<X 3) (sym : ∀i j,s i j=s j i) :
    four (generalJet L M f X p k s B)=
      -(conformal L X)*residual M f X p s*pairing p k+conformal L X*geometryDefect M f X p k B := by
  simp [generalJet,residual,geometryDefect,traceK,shearK,four,conformal,conformalJet,massLag,lagJet,
    mink,pairing,sign,basis,sym 1 0,sym 2 0,sym 3 0,sym 2 1,sym 3 1,sym 3 2]
  field_simp [Z.ne']; ring

theorem boost_trace (R : ℝ) (X : Vec) (Z : 0<X 3) :
    traceK (fun i=>boostJet R X (basis i))=4*boost R X 3/X 3 := by
  simp [traceK,four,boostJet,boost,basis,v4]
  field_simp [Z.ne']; ring

theorem boost_shear (R : ℝ) (X p : Vec) (Z : 0<X 3) :
    shearK p (fun i=>boostJet R X (basis i))=boost R X 3/X 3*mink p p := by
  simp [shearK,four,boostJet,boost,basis,v4,mink,pairing,sign]
  field_simp [Z.ne']; ring

theorem geometry_cancels (R M f : ℝ) (X p : Vec) (Z : 0<X 3) :
    geometryDefect M f X p (boost R X) (fun i=>boostJet R X (basis i))=0 := by
  unfold geometryDefect; rw [boost_trace _ _ Z,boost_shear _ _ _ Z]
  unfold massLag; field_simp [Z.ne']; ring

def densitizedDivergence (φ : Vec→ℝ) (L M R : ℝ) (X : Vec) :=
  four (fun j=>deriv (fun s=>let Y:=line X (basis j) s
    current L M R (φ Y) Y (grad φ Y) j) 0)

theorem off_shell {φ : Vec→ℝ} (C : ContDiff ℝ 2 φ) (L M R : ℝ) (X : Vec) (Z : 0<X 3) :
    densitizedDivergence φ L M R X=
      -(conformal L X)*residual M (φ X) X (grad φ X) (hess φ X)*pairing (grad φ X) (boost R X) := by
  have J (i:Fin 4) := (current_jet C L M R X Z i i).deriv
  unfold densitizedDivergence
  simp_rw [J]
  change four (generalJet L M (φ X) X (grad φ X) (boost R X)
    (hess φ X) (fun i=>boostJet R X (basis i)))=_
  rw [ward_decomposition _ _ _ _ _ _ _ _ Z (hess_symm C X),geometry_cancels _ _ _ _ _ Z]
  ring

theorem on_shell_conservation {φ : Vec→ℝ} (C : ContDiff ℝ 2 φ) (L M R : ℝ) (X : Vec)
    (Z : 0<X 3) (KG : residual M (φ X) X (grad φ X) (hess φ X)=0) :
    densitizedDivergence φ L M R X=0 := by rw [off_shell C L M R X Z,KG]; ring

/-- The covariant scalar equation (Box_g - m²)Φ; here m²=M/L². -/
def kgScalar (L M f : ℝ) (X p : Vec) (s : Fin 4→Vec) :=
  (X 3)^2/L^2*(-s 0 0+s 1 1+s 2 2+s 3 3-2*p 3/X 3)-M/L^2*f

theorem densitized_covariant_identity {φ : Vec→ℝ} (C : ContDiff ℝ 2 φ) (L M R : ℝ) (X : Vec)
    (lp : 0<L) (Z : 0<X 3) : densitizedDivergence φ L M R X=
      -(L^4/(X 3)^4)*kgScalar L M (φ X) X (grad φ X) (hess φ X)*
        pairing (grad φ X) (boost R X) := by
  rw [off_shell C L M R X Z]; unfold conformal residual kgScalar
  field_simp [lp.ne',Z.ne'] <;> ring

#print axioms densitized_covariant_identity
#print axioms on_shell_conservation
end AdS4CFT3.ScalarModularCurrent
