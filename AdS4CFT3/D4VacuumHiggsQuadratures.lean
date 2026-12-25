import AdS4CFT3.D4VacuumHiggsMomentMap

/-! # Real/imaginary quadratures of the finite-color Higgs action

The Hermitian Hilbert--Schmidt trace makes imaginary and real
skew-adjoint commutators orthogonal *as real vectors*. The entrywise
statement is false: color trace cyclicity is essential. Summing the
holomorphic and mixed complex brackets eliminates all spurious
cross couplings and exposes the four real commutator squares for
each pair of complex flavors. -/
noncomputable section
namespace AdS4CFT3.D4VacuumHiggsQuadratures
open Matrix Complex
open ABJM (ColorMatrix hilbertSchmidtSq)
open D4VacuumEnhancedCommutators (herm comm)
open D4VacuumBiunitaryHessian (hs_trace)
abbrev H := @herm
def imag {n : ℕ} (A : ColorMatrix n) := (-I/2:ℂ) • (A-star A)

theorem imag_hermitian {n : ℕ} (A : ColorMatrix n) : star (imag A)=imag A := by
  simp only [imag,star_smul,star_div₀,star_neg,star_ofNat,star_sub,star_star,
    Complex.star_def,Complex.conj_I,neg_neg]
  have sh:star A-A= -(A-star A):=by abel
  rw [sh,smul_neg,← neg_smul];congr 1;ring

theorem reconstruct {n : ℕ} (A : ColorMatrix n) : A=herm A+I • imag A := by
  have c:I*(-I/2:ℂ)=1/2:=by rw [neg_div,mul_neg,← mul_div_assoc,I_mul_I];ring
  rw [herm,imag,smul_smul,c];module

theorem star_reconstruct {n : ℕ} (A : ColorMatrix n) : star A=herm A-I • imag A := by
  calc
    star A = star (herm A+I • imag A):=congrArg star (reconstruct A)
    _ = _:=by simp [star_smul,D4VacuumEnhancedCommutators.self_herm,imag_hermitian,sub_eq_add_neg]

theorem comm_star {n : ℕ} {A B : ColorMatrix n} (a : star A=A) (b : star B=B) :
    star (comm A B)= -comm A B := by
  simp [D4VacuumEnhancedCommutators.comm,a,b]

theorem skew_add {n : ℕ} {A B : ColorMatrix n} (a : star A= -A) (b : star B= -B) :
    star (A+B)= -(A+B) := by rw [star_add,a,b,neg_add]
theorem skew_sub {n : ℕ} {A B : ColorMatrix n} (a : star A= -A) (b : star B= -B) :
    star (A-B)= -(A-B) := by rw [star_sub,a,b];abel

theorem parallelogram {n : ℕ} (A B : ColorMatrix n) :
    hilbertSchmidtSq (A+B)+hilbertSchmidtSq (A-B)=2*(hilbertSchmidtSq A+hilbertSchmidtSq B) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,hs_trace,star_add,star_sub,
    mul_add,add_mul,mul_sub,sub_mul,Matrix.trace_add,Matrix.trace_sub];ring

theorem skew_i {n : ℕ} {A B : ColorMatrix n} (a : star A= -A) (b : star B= -B) :
    hilbertSchmidtSq (A+I • B)=hilbertSchmidtSq A+hilbertSchmidtSq B := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,hs_trace,star_add,star_smul,Complex.star_def,Complex.conj_I,
    a,b,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_neg,neg_mul,
    I_mul_I,neg_neg,one_smul,neg_one_smul,Matrix.trace_add,Matrix.trace_neg,Matrix.trace_smul,
    smul_neg,neg_smul,smul_eq_mul]
  rw [Matrix.trace_mul_comm A B];ring

theorem extend {n : ℕ} (a b c d : ColorMatrix n) :
    comm (a+I • b) (c+I • d)=
      (comm a c-comm b d)+I • (comm a d+comm b c) := by
  simp only [D4VacuumEnhancedCommutators.comm,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,I_mul_I,neg_one_smul,smul_add,smul_sub];abel

theorem conjugate_extend {n : ℕ} (a b c d : ColorMatrix n) :
    comm (a-I • b) (c+I • d)=
      (comm a c+comm b d)+I • (comm a d-comm b c) := by
  simp only [D4VacuumEnhancedCommutators.comm,mul_add,sub_mul,mul_sub,add_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,I_mul_I,neg_one_smul,smul_add,smul_sub];abel

/-- Two complex bracket squares = twice the four Hermitian squares.
Applies also to repeated flavors; it then produces the normality
commutator of one complex adjoint with its own adjoint. -/
theorem four_real {n : ℕ} (X Y : ColorMatrix n) :
    hilbertSchmidtSq (comm X Y)+hilbertSchmidtSq (comm (star X) Y)=
    2*(hilbertSchmidtSq (comm (herm X) (herm Y))+
      hilbertSchmidtSq (comm (herm X) (imag Y))+
      hilbertSchmidtSq (comm (imag X) (herm Y))+
      hilbertSchmidtSq (comm (imag X) (imag Y))) := by
  have A:=comm_star (D4VacuumEnhancedCommutators.self_herm X) (D4VacuumEnhancedCommutators.self_herm Y)
  have B:=comm_star (D4VacuumEnhancedCommutators.self_herm X) (imag_hermitian Y)
  have C:=comm_star (imag_hermitian X) (D4VacuumEnhancedCommutators.self_herm Y)
  have D:=comm_star (imag_hermitian X) (imag_hermitian Y)
  have E:comm X Y=comm (herm X+I • imag X) (herm Y+I • imag Y):=congrArg₂ comm (reconstruct X) (reconstruct Y)
  have F:comm (star X) Y=comm (herm X-I • imag X) (herm Y+I • imag Y):=congrArg₂ comm (star_reconstruct X) (reconstruct Y)
  rw [E,F,extend,conjugate_extend,skew_i (skew_sub A D) (skew_add B C),skew_i (skew_add A D) (skew_sub B C)]
  linarith only [parallelogram (comm (herm X) (herm Y)) (comm (imag X) (imag Y)),
    parallelogram (comm (herm X) (imag Y)) (comm (imag X) (herm Y))]

theorem hs_scale {n : ℕ} (z:ℂ) (A : ColorMatrix n) :
    hilbertSchmidtSq (z • A)=normSq z*hilbertSchmidtSq A := by
  simp [hilbertSchmidtSq,Complex.normSq_mul,Finset.mul_sum]

theorem radial_real {n : ℕ} (X Y : ColorMatrix n) :
    hilbertSchmidtSq (comm (X+star X) Y)=
      4*(hilbertSchmidtSq (comm (herm X) (herm Y))+hilbertSchmidtSq (comm (herm X) (imag Y))) := by
  have T:X+star X=(2:ℂ) • herm X:=by
    rw [herm,smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul]
  have r:comm (X+star X) Y=(2:ℂ) • (comm (herm X) (herm Y)+I • comm (herm X) (imag Y)):=by
    calc
      _ = comm ((2:ℂ) • herm X) (herm Y+I • imag Y):=congrArg₂ comm T (reconstruct Y)
      _ = _:=by
        simp only [D4VacuumEnhancedCommutators.comm,smul_add,smul_sub,mul_add,add_mul,
          Matrix.mul_smul,Matrix.smul_mul,smul_smul]
        module
  rw [r,hs_scale,skew_i (comm_star (D4VacuumEnhancedCommutators.self_herm _) (D4VacuumEnhancedCommutators.self_herm _))
    (comm_star (D4VacuumEnhancedCommutators.self_herm _) (imag_hermitian _))]
  norm_num [Complex.normSq_apply]

end AdS4CFT3.D4VacuumHiggsQuadratures
#print axioms AdS4CFT3.D4VacuumHiggsQuadratures.four_real
