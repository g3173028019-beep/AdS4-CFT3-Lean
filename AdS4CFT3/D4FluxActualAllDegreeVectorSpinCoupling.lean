import AdS4CFT3.D4FluxActualScalarSpinHarmonicCoupling
import AdS4CFT3.D4FluxActualTensorVectorHarmonic

/-! # Every actual homogeneous TT spinor-vector resolves into vector × Fock polarizations

The genuine ambient Dirac square and the actual tangency
identities imply that every monogenic transverse
spinor-vector polynomial has coefficientwise harmonic
scalar vectors, zero coordinate tangency, zero ordinary
divergence, and zero gamma trace. In particular each
fixed Fock coordinate of a physical chiral homogeneous
RS mode is a genuine tangential coclosed harmonic vector
coefficient, in the exact scalar polynomial system of the
earlier complete coexact-vector Haar tower.

Resolve the actual fixed-chirality Fock identity to
reconstruct every such transverse RS coefficient field
as a finite sum of these actual harmonic vectors times
constant Fock polarizations. Conversely, these polarized
vectors automatically retain harmonicity, tangency and
divergence; the actual monogenic constraint selects the
true transverse RS subspace. This extends the earlier
genuine lowest Killing-vector coupling to all polynomial
degrees, without asserting an arbitrary single product
is already gamma-transverse or all interacting SUSY
transformations follow from this decomposition.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualAllDegreeVectorSpinCoupling
open D4FluxActualScalarSpinHarmonicCoupling (Spin polarize polarize_apply supported scalar_spin_harmonic component_lap)
open D4FluxActualDiracLaplacianFischer (harmonic lap dirac_square)
open D4FluxActualTensorVectorHarmonic (vH vN vD)
open D4FluxActualTensorPolynomialTT (VecField scalarHarmonic)
open D4FluxRaritaActualPolynomialOps (P F actual x_apply dp_apply)
open D4FluxRaritaWeylCliffordAlgebra (Axis D Euler tangency)
open D4FluxRaritaPolynomialGrades (mono hom D_tangent D2_tangent)
open D4FluxRaritaActualEulerHomogeneity (actual_euler scalarEuler)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

abbrev SpinVector:=Axis→F

def ambientDiv (w:SpinVector):F:=∑i:Axis,actual.deriv i (w i)
def gammaTrace (w:SpinVector):F:=∑i:Axis,actual.Γ i (w i)

theorem true_gamma_trace {w:SpinVector} {n:ℕ} (hm:∀i,mono actual (n:ℂ) (w i))
    (ht:tangency actual w=0):gammaTrace w=0:=by
  have H:=D_tangent actual w (fun i=>(hm i).2)
  rw [ht,map_zero] at H
  exact H.symm

theorem true_divergence {w:SpinVector} {n:ℕ} (hm:∀i,mono actual (n:ℂ) (w i))
    (ht:tangency actual w=0):ambientDiv w=0:=by
  have H:=D2_tangent actual w (fun i=>(hm i).2)
  rw [ht,map_zero,map_zero] at H
  exact (smul_eq_zero.mp H.symm).resolve_left (by norm_num:(2:ℂ)≠0)

def coefficient (w:SpinVector) (c:Bool) (s:Ket):VecField:=fun i=>w i c s

def vectorHarmonic (n:ℕ) (v:VecField):Prop:=vH n v∧vN v=0∧vD v=0

theorem component_harmonic {w:SpinVector} {n:ℕ} (hm:∀i,mono actual (n:ℂ) (w i)) (c:Bool) (s:Ket):
    vH n (coefficient w c s):=by
  intro i
  constructor
  · have E:=congrArg (fun z:F=>z c s) (hm i).1
    change Euler actual (w i) c s=((n:ℂ) • w i) c s at E
    rw [actual_euler] at E
    exact E
  · have E:D actual (D actual (w i))=0:=by rw [(hm i).2,map_zero]
    rw [dirac_square] at E
    have Q:=congrArg (fun z:F=>z c s) E
    rw [component_lap] at Q
    exact Q

theorem coefficient_tangent {w:SpinVector} (ht:tangency actual w=0) (c:Bool) (s:Ket):
    vN (coefficient w c s)=0:=by
  have E:=congrArg (fun z:F=>z c s) ht
  change (∑i:Axis,actual.X i (w i)) c s=0 at E
  simp only [Finset.sum_apply,D4FluxRaritaActualPolynomialOps.actual,x_apply] at E
  exact E

theorem coefficient_divergence {w:SpinVector} (hd:ambientDiv w=0) (c:Bool) (s:Ket):
    vD (coefficient w c s)=0:=by
  have E:=congrArg (fun z:F=>z c s) hd
  change (∑i:Axis,actual.deriv i (w i)) c s=0 at E
  simp only [Finset.sum_apply,D4FluxRaritaActualPolynomialOps.actual,dp_apply] at E
  exact E

theorem true_vector_components {w:SpinVector} {n:ℕ}
    (hm:∀i,mono actual (n:ℂ) (w i)) (ht:tangency actual w=0) (c:Bool) (s:Ket):
    vectorHarmonic n (coefficient w c s):=
  ⟨component_harmonic hm c s,coefficient_tangent ht c s,coefficient_divergence (true_divergence hm ht) c s⟩

def polarization (η:Spin) (v:VecField):SpinVector:=fun i=>polarize η (v i)

theorem polarized_harmonic {n:ℕ} {v:VecField} (h:vectorHarmonic n v) (η:Spin):
    ∀i,harmonic actual (n:ℂ) (polarization η v i):=
  fun i=>scalar_spin_harmonic (h.1 i) η

theorem polarized_tangent {n:ℕ} {v:VecField} (h:vectorHarmonic n v) (η:Spin):
    tangency actual (polarization η v)=0:=by
  funext c s
  change (∑i:Axis,actual.X i (polarize η (v i))) c s=0
  simp only [Finset.sum_apply,D4FluxRaritaActualPolynomialOps.actual,x_apply,polarize_apply]
  calc
    _=C (η c s)*vN v:=by
      unfold vN
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _=0:=by rw [h.2.1,mul_zero]

theorem polarized_divergence {n:ℕ} {v:VecField} (h:vectorHarmonic n v) (η:Spin):
    ambientDiv (polarization η v)=0:=by
  funext c s
  change (∑i:Axis,actual.deriv i (polarize η (v i))) c s=0
  simp only [Finset.sum_apply,D4FluxRaritaActualPolynomialOps.actual,dp_apply,polarize_apply,pderiv_C_mul]
  rw [←Finset.mul_sum,show (∑i:Axis,pderiv i (v i))=vD v by rfl,h.2.2,mul_zero]

def basisPolar (c:Bool) (s:Ket):Spin:=fun b t=>if b=c∧t=s then 1 else 0

theorem actual_chiral_expansion (c:Bool) (w:SpinVector) (h:∀i,supported c (w i)):
    (∑s:Ket,polarization (basisPolar c s) (coefficient w c s))=w:=by
  funext i b t
  simp only [Finset.sum_apply,polarization,polarize_apply,basisPolar,coefficient]
  by_cases H:b=c
  · subst b
    simp [Finset.sum_ite_eq',ite_mul]
  · simp [H,h i b H t]

theorem physical_vector_polarization_span {n:ℕ} (c:Bool) (w:SpinVector)
    (hm:∀i,mono actual (n:ℂ) (w i)) (ht:tangency actual w=0) (hc:∀i,supported c (w i)):
    ∃v:Ket→VecField,(∀s,vectorHarmonic n (v s))∧
      (∑s:Ket,polarization (basisPolar c s) (v s))=w:=
  ⟨coefficient w c,fun s=>true_vector_components hm ht c s,actual_chiral_expansion c w hc⟩

end D4FluxActualAllDegreeVectorSpinCoupling
#print axioms AdS4CFT3.D4FluxActualAllDegreeVectorSpinCoupling.physical_vector_polarization_span
