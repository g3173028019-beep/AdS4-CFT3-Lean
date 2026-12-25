import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Coupled scalar / Chern–Simons vector pencil at one nonzero GNO site

Take the standard unitary-gauge linearized equation of Kim–Madhu,
arXiv:0906.4751 (2.28)–(2.32), on the cylinder. The background
Yukawa/Higgs vacuum has one site bearing n>0 units of flux while the
other endpoint bears zero. This is NOT the spectrum of a free scalar:
we keep the radial CS constraint as the third row. Both gauge nodes,
complex amplitudes, a possible missing helicity, and the isolated
vector branch are treated explicitly. -/
noncomputable section
namespace AdS4CFT3.D4FluxCSVectorPencil
open Matrix Complex Real
inductive Node | left | right deriving DecidableEq
def Node.sgn : Node→ℝ | .left=>1 | .right=> -1
def plusSq (j q:ℝ):ℝ:=(j*(j+1)-q^2+q)/2
def minusSq (j q:ℝ):ℝ:=(j*(j+1)-q^2-q)/2
def plus (j q:ℝ):ℝ:=Real.sqrt (plusSq j q)
def minus (j q:ℝ):ℝ:=Real.sqrt (minusSq j q)
theorem plus_factor (j q:ℝ):plusSq j q=(j+q)*(j-q+1)/2:=by unfold plusSq;ring
theorem minus_factor (j q:ℝ):minusSq j q=(j-q)*(j+q+1)/2:=by unfold minusSq;ring
theorem squares {j q:ℝ} (q0:0≤q) (qj:q≤j) :
    plus j q^2=plusSq j q ∧ minus j q^2=minusSq j q := by
  constructor
  · apply Real.sq_sqrt;rw [plus_factor];positivity [sub_nonneg.mpr qj,q0.trans qj]
  · apply Real.sq_sqrt;rw [minus_factor];positivity [sub_nonneg.mpr qj,q0.trans qj]

def pencil (c:Node) (j q ω:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  !![ω+c.sgn*q,0,plus j q; 0,ω-c.sgn*q,minus j q; plus j q,-minus j q,-c.sgn*q]
def cpencil (c:Node) (j q ω:ℝ):Matrix (Fin 3) (Fin 3) ℂ:=
  (pencil c j q ω).map Complex.ofReal
def Oscillator (c:Node) (j q ω:ℝ) : Prop:=∃a:Fin 3→ℂ,a≠0 ∧ cpencil c j q ω *ᵥ a=0

theorem determinant (c:Node) {j q:ℝ} (q0:0≤q) (qj:q≤j) (ω:ℝ) :
    (pencil c j q ω).det= -c.sgn*q*(ω-c.sgn*j)*(ω+c.sgn*(j+1)) := by
  obtain ⟨u,v⟩:=squares q0 qj
  unfold plusSq at u;unfold minusSq at v
  rw [Matrix.det_fin_three]
  cases c <;> simp [pencil,Node.sgn] <;>
    first | linear_combination (q-ω)*u+(q+ω)*v | linear_combination (-q-ω)*u+(-q+ω)*v
theorem paired (c:Node) {j q:ℝ} (q0:0<q) (qj:q<j) (ω:ℝ) :
    Oscillator c j q ω ↔ ω=c.sgn*j ∨ ω= -c.sgn*(j+1) := by
  rw [Oscillator,Matrix.exists_mulVec_eq_zero_iff]
  have H:(cpencil c j q ω).det=((pencil c j q ω).det:ℂ):=
    (Complex.ofRealHom.map_det _).symm
  rw [H,Complex.ofReal_eq_zero,determinant c q0.le qj.le]
  cases c <;> simp [Node.sgn,q0.ne',sub_eq_zero,add_eq_zero_iff_eq_neg]

/-- At j=q, the complete vector harmonic multiplet no longer has the
    minus helicity. Taking the full 3x3 determinant here gives an unphysical
    root. Instead reduce to the two actually existing polarizations. -/
def threshold (c:Node) (q ω:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![ω+c.sgn*q,plus q q;plus q q,-c.sgn*q]
def Resonance (c:Node) (q ω:ℝ):Prop:=
  ∃a:Fin 2→ℂ,a≠0 ∧ (threshold c q ω).map Complex.ofReal *ᵥ a=0
theorem threshold_couplings {q:ℝ} (q0:0≤q) :
    plus q q^2=q ∧ minus q q=0 := by
  obtain ⟨u,v⟩:=squares q0 (le_refl q)
  rw [plusSq] at u;rw [minusSq] at v
  constructor <;> nlinarith
theorem threshold_det (c:Node) {q:ℝ} (q0:0≤q) (ω:ℝ) :
    (threshold c q ω).det= -c.sgn*q*(ω+c.sgn*(q+1)) := by
  have u:=(threshold_couplings q0).1
  rw [Matrix.det_fin_two]
  cases c <;> simp [threshold,Node.sgn] <;> linear_combination -u
theorem threshold_root (c:Node) {q:ℝ} (q0:0<q) (ω:ℝ) :
    Resonance c q ω ↔ ω= -c.sgn*(q+1) := by
  rw [Resonance,Matrix.exists_mulVec_eq_zero_iff]
  have h:((threshold c q ω).map Complex.ofReal).det=((threshold c q ω).det:ℂ):=
    (Complex.ofRealHom.map_det _).symm
  rw [h,Complex.ofReal_eq_zero,threshold_det c q0.le]
  cases c <;> simp [Node.sgn,q0.ne',add_eq_zero_iff_eq_neg,sub_eq_zero]
theorem missing_root (c:Node) {q:ℝ} (q0:0<q) : ¬Resonance c q (c.sgn*q) := by
  rw [threshold_root c q0];cases c <;> simp [Node.sgn] <;> linarith

/-- At spin j=q−1 only the plus helicity exists, if n=2q≥2. This
    branch has no scalar spherical harmonic of the same angular momentum. -/
def Exceptional (c:Node) (q ω:ℝ):Prop:=∃u:ℂ,u≠0 ∧ ((ω+c.sgn*q:ℝ):ℂ)*u=0
theorem exceptional_root (c:Node) (q ω:ℝ) : Exceptional c q ω ↔ ω= -c.sgn*q := by
  constructor
  · rintro ⟨u,uz,e⟩;have z:=Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp e).resolve_right uz)
    linarith
  · intro e;refine ⟨1,one_ne_zero,?_⟩;rw [show ω+c.sgn*q=0 by linarith];simp
theorem longitudinal_shift (c:Node) {j q:ℝ} (q0:0<q) (qj:q<j) (ω:ℝ) :
    Oscillator c j q ω ↔ ω+c.sgn/2=c.sgn*(j+1/2) ∨ ω+c.sgn/2= -c.sgn*(j+1/2) := by
  rw [paired c q0 qj];constructor <;> rintro (e|e)
  · left;linarith
  · right;linarith
  · left;linarith
  · right;linarith
theorem shifted_threshold (c:Node) {q:ℝ} (q0:0<q) (ω:ℝ) :
    Resonance c q ω ↔ ω+c.sgn/2= -c.sgn*(q+1/2) := by
  rw [threshold_root c q0];constructor <;> intro e <;> linarith
end AdS4CFT3.D4FluxCSVectorPencil
#print axioms AdS4CFT3.D4FluxCSVectorPencil.paired
#print axioms AdS4CFT3.D4FluxCSVectorPencil.threshold_root
#print axioms AdS4CFT3.D4FluxCSVectorPencil.exceptional_root
