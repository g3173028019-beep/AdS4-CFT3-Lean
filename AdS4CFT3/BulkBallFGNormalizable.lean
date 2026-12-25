import AdS4CFT3.BulkBallFGCurvature
import AdS4CFT3.BulkBallSignedStress

/-!
# The actual FG Hamiltonian component measured by off-center disks

For a normalizable spatial perturbation h=z³(A,B;B,C), differentiating the
actual profiles supplies all coordinate jets that enter δR. On a time-
reflection-symmetric slice the extrinsic-curvature terms in the Hamiltonian
constraint vanish at linear order, leaving δR=16πG δT_nn. The disk weight
thus probes exactly the normalized proper matter density T_nn/z⁴.
No Einstein equation is assumed to obtain the geometric source.
-/
noncomputable section
open Real Set MeasureTheory
namespace AdS4CFT3.BulkBallGravity
open BulkBallTomography

def normalized (f : Field) : Field := fun x y z=>z^3*f x y z
def axisD : Fin 3→Field→Field := ![dx,dy,dz]
def J1 (f : Field) (x y z : ℝ) (i : Fin 3) := axisD i f x y z
def J2 (f : Field) (x y z : ℝ) (i j : Fin 3) := axisD i (axisD j f) x y z

theorem normalize_x (f : Field) : dx (normalized f)=normalized (dx f) := by
  funext x y z; unfold dx normalized
  exact deriv_const_mul_field (z^3)

theorem normalize_y (f : Field) : dy (normalized f)=normalized (dy f) := by
  funext x y z; unfold dy normalized
  exact deriv_const_mul_field (z^3)

theorem normalize_z {f : Field} (J : FirstJets f) : dz (normalized f)=
    fun x y z=>3*z^2*f x y z+z^3*dz f x y z := by
  funext x y z
  apply (((hasDerivAt_id' z).fun_pow 3).fun_mul (J.Z x y z).hasDerivAt).deriv.trans
  unfold dz; ring

theorem normalize_zz {f : Field} (J : SmoothJets f) (x y z : ℝ) :
    dz (dz (normalized f)) x y z=6*z*f x y z+6*z^2*dz f x y z+z^3*dz (dz f) x y z := by
  rw [normalize_z J.base]
  have Z:=hasDerivAt_id' z
  apply ((((Z.fun_pow 2).const_mul 3).fun_mul (J.base.Z x y z).hasDerivAt).fun_add
    ((Z.fun_pow 3).fun_mul (J.firstZ.Z x y z).hasDerivAt)).deriv.trans
  unfold dz; ring

def fgScalar (L : ℝ) (A B C : Field) (x y z : ℝ) :=
  curvaturePert L z (block (normalized A x y z) (normalized B x y z) (normalized C x y z))
    (fun i=>block (J1 (normalized A) x y z i) (J1 (normalized B) x y z i) (J1 (normalized C) x y z i))
    (fun i j=>block (J2 (normalized A) x y z i j) (J2 (normalized B) x y z i j) (J2 (normalized C) x y z i j))

theorem normalizable_scalar {L z : ℝ} (lp : 0<L) (Z : 0<z) {A C : Field} (B : Field)
    (J : SmoothJets A) (K : SmoothJets C) (x y : ℝ) :
    fgScalar L A B C x y z=z^4/L^2*localDefect A B C x y z := by
  unfold fgScalar
  rw [full_curvature lp Z]
  simp only [J2,J1,show axisD 0=dx from rfl,show axisD 1=dy from rfl,show axisD 2=dz from rfl,
    normalize_x,normalize_y]
  rw [normalize_zz J,normalize_zz K,normalize_z J.base,normalize_z K.base]
  unfold localDefect normalized
  field_simp [Z.ne',lp.ne'] <;> ring

def geometricStress (L G : ℝ) (A B C : Field) (P : HalfSpace) :=
  localDefect A B C P.1 P.2.1 P.2.2/(16*π*G*L^2)
def measuredStress (e : Field) (P : HalfSpace) := e P.1 P.2.1 P.2.2/(P.2.2:ℝ)^4

theorem proper_local_constraint {L G : ℝ} (lp : 0<L) (gp : 0<G) {A C : Field} (B e : Field)
    (J : SmoothJets A) (K : SmoothJets C) (P : HalfSpace) (Z : 0<(P.2.2:ℝ)) :
    geometricStress L G A B C P=measuredStress e P ↔
      fgScalar L A B C P.1 P.2.1 P.2.2=16*π*G*e P.1 P.2.1 P.2.2 := by
  unfold geometricStress measuredStress; rw [normalizable_scalar lp Z B J K]
  field_simp [lp.ne',gp.ne',pi_ne_zero,Z.ne'] <;> constructor <;> intro h <;> linear_combination h

/-- The off-center volume transform is injective for the actual normalized
curvature. Relating the transformed geometry independently to the boundary
RT/Brown–York flux still requires the half-ball divergence theorem. -/
theorem all_volume_balances_iff_hamiltonian {L G : ℝ} (lp : 0<L) (gp : 0<G)
    {A C : Field} (B e : Field) (J : SmoothJets A) (K : SmoothJets C) (μ : Measure HalfSpace)
    (F : Integrable (geometricStress L G A B C) μ) (M : Integrable (measuredStress e) μ)
    (interior : ∀ᵐ P ∂μ,0<(P.2.2:ℝ)) :
    (∀a b R,0<R→modularSignal L μ (geometricStress L G A B C) a b R=
      modularSignal L μ (measuredStress e) a b R) ↔
    ∀ᵐ P ∂μ,fgScalar L A B C P.1 P.2.1 P.2.2=16*π*G*e P.1 P.2.1 P.2.2 := by
  constructor
  · intro V
    filter_upwards [physical_signals_identify F M lp V,interior] with P h Z
    exact (proper_local_constraint lp gp B e J K P Z).mp h
  · intro H a b R _
    unfold modularSignal signedBall; congr 1; apply integral_congr_ae
    filter_upwards [H,interior] with P h Z
    rw [(proper_local_constraint lp gp B e J K P Z).mpr h]

#print axioms normalizable_scalar
#print axioms all_volume_balances_iff_hamiltonian
end AdS4CFT3.BulkBallGravity
