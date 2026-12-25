import AdS4CFT3.QuaternionClebschGordan
import AdS4CFT3.QuaternionModes
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Algebra.MvPolynomial
/-! # Density of all SU(2) matrix-coefficient angular modes on unit S³
This is a concrete Stone–Weierstrass argument. Determinant straightening shows
the *linear* span, not merely the generated algebra, contains all coordinate
polynomials. No harmonic basis theorem is an input. -/
noncomputable section
namespace AdS4CFT3.OneLoop.MatrixModes
open MvPolynomial Frame Complex
open scoped Quaternion
section
variable {A : Type*} [CommRing A] [Algebra ℂ A]
theorem generator_mul_mem (a b c d:A) (h:a*d-b*c=1) (i:Fin 4) {f:A}
    (hf:f∈spanModes a b c d) : ![a,b,c,d] i*f∈spanModes a b c d := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,s,m,rfl⟩:=hx
    fin_cases i
    · exact mul_a_coeff _ _ _ _ h r s m
    · exact mul_b_coeff _ _ _ _ h r s m
    · exact mul_c_coeff _ _ _ _ h r s m
    · exact mul_d_coeff _ _ _ _ h r s m
  | zero => simpa using (spanModes a b c d).zero_mem
  | add x y _ _ hx hy => rw [mul_add];exact (spanModes a b c d).add_mem hx hy
  | smul z f _ hf => rw [mul_smul_comm];exact (spanModes a b c d).smul_mem z hf
theorem polynomial_mem (a b c d:A) (h:a*d-b*c=1) (P : MvPolynomial (Fin 4) ℂ) :
    aeval ![a,b,c,d] P ∈spanModes a b c d := by
  induction P using MvPolynomial.induction_on with
  | C z => simpa [Algebra.smul_def] using (spanModes a b c d).smul_mem z (one_mem a b c d)
  | add p q hp hq => simpa using (spanModes a b c d).add_mem hp hq
  | mul_X p i hp => rw [map_mul,aeval_X,mul_comm];exact generator_mul_mem a b c d h i hp
end
abbrev S3 := Metric.sphere (0 : H) 1
abbrev CC := C(S3,ℂ)
def entry (f : H →L[ℝ] ℂ) : CC :=
  ⟨fun x => f x.val,f.continuous.comp continuous_subtype_val⟩
def qa : CC := entry (aCL 1 0)
def qb : CC := entry (bCL 1 0)
def qc : CC := entry (aCL 0 1)
def qd : CC := entry (bCL 0 1)
private theorem forms (q:S3) :
    qa q=(q.val.re:ℂ)-I*q.val.imK ∧ qb q= -I*q.val.imI-q.val.imJ ∧
    qc q= -I*q.val.imI+q.val.imJ ∧ qd q=(q.val.re:ℂ)+I*q.val.imK := by
  change 1*((q.val.re:ℂ)-I*q.val.imK)+0*(-I*q.val.imI+q.val.imJ)=_ ∧
    1*(-I*q.val.imI-q.val.imJ)+0*((q.val.re:ℂ)+I*q.val.imK)=_ ∧
    0*((q.val.re:ℂ)-I*q.val.imK)+1*(-I*q.val.imI+q.val.imJ)=_ ∧
    0*(-I*q.val.imI-q.val.imJ)+1*((q.val.re:ℂ)+I*q.val.imK)=_
  simp
theorem quaternion_det : qa*qd-qb*qc=1 := by
  ext p
  change qa p*qd p-qb p*qc p=1
  obtain ⟨ha,hb,hc,hd⟩:=forms p
  rw [ha,hb,hc,hd]
  have hn := mem_sphere_zero_iff_norm.mp p.property
  have hs : Quaternion.normSq p.val=1:=by rw [Quaternion.normSq_eq_norm_mul_self,hn,one_mul]
  rw [Quaternion.normSq_def'] at hs
  have he:=congrArg Complex.ofReal hs
  push_cast at he;ring_nf;rw [I_sq];linear_combination he
def entries : Fin 4 → CC := ![qa,qb,qc,qd]
def alg : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] CC := aeval entries
private theorem star_entries :
    star qa=qd ∧ star qb= -qc ∧ star qc= -qb ∧ star qd=qa := by
  constructor
  · ext q;obtain ⟨ha,hb,hc,hd⟩:=forms q
    change star (qa q)=qd q;rw [ha,hd];simp <;> ring
  constructor
  · ext q;obtain ⟨ha,hb,hc,hd⟩:=forms q
    change star (qb q)= -qc q;rw [hb,hc];simp <;> ring
  constructor
  · ext q;obtain ⟨ha,hb,hc,hd⟩:=forms q
    change star (qc q)= -qb q;rw [hc,hb];simp <;> ring
  · ext q;obtain ⟨ha,hb,hc,hd⟩:=forms q
    change star (qd q)=qa q;rw [hd,ha];simp <;> ring
theorem star_algebra (P : MvPolynomial (Fin 4) ℂ) : star (alg P)∈alg.range := by
  induction P using MvPolynomial.induction_on with
  | C z => exact ⟨C (star z),by ext p;simp [alg]⟩
  | add p q hp hq => rw [map_add,star_add];exact alg.range.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,star_mul];apply alg.range.mul_mem _ hp
    obtain ⟨ha,hb,hc,hd⟩:=star_entries
    have he (j:Fin 4):alg (X j)=entries j:=aeval_X .. 
    fin_cases i
    · exact ⟨X 3,by simpa [he,entries] using ha.symm⟩
    · exact ⟨-X 2,by simpa [he,entries] using hb.symm⟩
    · exact ⟨-X 1,by simpa [he,entries] using hc.symm⟩
    · exact ⟨X 0,by simpa [he,entries] using hd.symm⟩
def starAlg : StarSubalgebra ℂ CC where
  toSubalgebra:=alg.range
  star_mem':=by rintro f ⟨p,rfl⟩;exact star_algebra p
theorem separates : starAlg.SeparatesPoints := by
  intro x y h
  have hdiff : qa x≠qa y ∨ qb x≠qb y := by
    by_contra! he
    obtain ⟨xa,xb,xc,xd⟩:=forms x
    obtain ⟨ya,yb,yc,yd⟩:=forms y
    obtain ⟨h1,h2⟩:=he
    rw [xa,ya] at h1;rw [xb,yb] at h2
    have e1:=congrArg Complex.re h1;have e2:=congrArg Complex.im h1
    have e3:=congrArg Complex.re h2;have e4:=congrArg Complex.im h2
    simp [Complex.mul_re,Complex.mul_im] at e1 e2 e3 e4
    exact h (Subtype.ext (Quaternion.ext x.val y.val e1 e4 e3 e2))
  rcases hdiff with ha|hb
  · exact ⟨qa,⟨qa,⟨X 0,aeval_X ..⟩,rfl⟩,ha⟩
  · exact ⟨qb,⟨qb,⟨X 1,aeval_X ..⟩,rfl⟩,hb⟩
/-- The linear span of the full matrix coefficients λ^m of
(A+λ C)^r (B+λ D)^s is uniformly dense in the continuous functions. -/
theorem matrix_modes_dense : Dense (spanModes qa qb qc qd : Set CC) := by
  have hs : Dense (starAlg : Set CC) := by
    rw [dense_iff_closure_eq,←StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ separates]
    rfl
  apply hs.mono
  rintro f ⟨P,rfl⟩
  exact polynomial_mem qa qb qc qd quaternion_det P
#print axioms matrix_modes_dense
end AdS4CFT3.OneLoop.MatrixModes
