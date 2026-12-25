import AdS4CFT3.D4FluxActualScalarCubicAngularSelection
import AdS4CFT3.D4FluxActualTensorTestAdjoints
import AdS4CFT3.D4FluxActualHaarFormCircleAction

/-! # Exact continuous Hopf-charge conservation of actual scalar angular products

The real-sphere Hopf pullback is a genuine Haar-preserving linear
isometry. Therefore any two unequal continuous Hopf eigencharacters
are orthogonal in the actual scalar L² pairing. Products of charged
polynomials carry the exactly added character, so the cubic overlap
vanishes unless q_out=q_1+q_2, not merely modulo the lens level k.
Combining this with the independent all-degree harmonic triangle
and parity theorem gives the physical KK scalar angular selection
rules, before interacting AdS/OPE factors. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarCubicHopfSelection
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep)
open D4FluxActualTensorTestAdjoints (scalar_pair)
open D4FluxActualFormHopfPullback (polyRotate hopf preserving)
open D4FluxActualHaarFormCircleAction (scalarTurn scalarTurn_poly)
open D4FluxActualFormCircleCharacter (phase phase_add_charge)
open D4FluxRealSphereRotationalGreen (pair integral_pair)
open D4FluxRealSphereAngularMeasure (embed HilbScalar)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory MvPolynomial
def Charged (q:ℤ) (f:P):Prop:=
  ∀t:ℝ,polyRotate t f=phase q t • f
theorem product_has_charge {q r:ℤ} {f g:P} (hf:Charged q f) (hg:Charged r g):
    Charged (q+r) (f*g):=by
  intro t
  rw [map_mul,hf t,hg t,phase_add_charge,smul_mul_assoc,mul_smul_comm,smul_smul]
theorem phase_star (q:ℤ) (t:ℝ):(starRingEnd ℂ) (phase q t)=phase (-q) t:=by
  unfold phase
  change conj (Complex.exp _)=_
  rw [←Complex.exp_conj]
  congr 1
  push_cast
  simp [map_mul,Complex.conj_I] <;> ring
theorem turn_inner (t:ℝ) (x y:HilbScalar):
    inner ℂ (scalarTurn t x) (scalarTurn t y)=inner ℂ x y:=
  (Lp.compMeasurePreservingₗᵢ ℂ (hopf t) (preserving t)).inner_map_map x y
theorem unequal_charge_orthogonal {q r:ℤ} {f g:P}
    (hf:Charged q f) (hg:Charged r g) (ne:q≠r):
    inner ℂ (scalarRep f) (scalarRep g)=0:=by
  rw [scalar_pair]
  let t:ℝ:=Real.pi/(r-q:ℤ)
  have N:((r-q:ℤ):ℂ)≠0:=by exact_mod_cast (sub_ne_zero.mpr ne.symm)
  have N':(r:ℂ)-(q:ℂ)≠0:=by simpa only [Int.cast_sub] using N
  have E:phase (r-q) t= -1:=by
    unfold phase t
    rw [show (Complex.I*((r-q:ℤ):ℂ)*((Real.pi/(r-q:ℤ):ℝ):ℂ))=
        (Real.pi:ℂ)*Complex.I by push_cast;field_simp [N,N'] <;> ring]
    exact Complex.exp_pi_mul_I
  have H:=turn_inner t (embed (evalPoly f)) (embed (evalPoly g))
  rw [scalarTurn_poly,scalarTurn_poly,hf t,hg t,map_smul,map_smul,map_smul,map_smul,
    inner_smul_left,inner_smul_right,phase_star,←mul_assoc,←phase_add_charge,
    show -q+r=r-q by omega,E] at H
  unfold pair
  linear_combination (-1/2:ℂ)*H
theorem exact_charge_selection {q r s:ℤ} {p f g:P}
    (hp:Charged q p) (hf:Charged r f) (hg:Charged s g) (ne:q+r≠s):
    inner ℂ (scalarRep g) (scalarRep (p*f))=0:=
  unequal_charge_orthogonal hg (product_has_charge hp hf) ne.symm
theorem actual_cubic_combined_selection {a b c:ℕ} {q r s:ℤ} {p f g:P}
    (hp:scalarHarmonic a p) (hf:scalarHarmonic b f) (hg:scalarHarmonic c g)
    (QP:Charged q p) (QF:Charged r f) (QG:Charged s g)
    (H:a+b<c ∨ a+c<b ∨ b+c<a ∨ (a+b+c)%2≠0 ∨ q+r≠s):
    inner ℂ (scalarRep g) (scalarRep (p*f))=0:=by
  by_cases ne:q+r≠s
  · exact exact_charge_selection QP QF QG ne
  · apply D4FluxActualScalarCubicAngularSelection.exact_scalar_cubic_selection hp hf hg
    tauto
end AdS4CFT3.D4FluxActualScalarCubicHopfSelection
#print axioms AdS4CFT3.D4FluxActualScalarCubicHopfSelection.actual_cubic_combined_selection
