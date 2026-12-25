import AdS4CFT3.M2ActualProtectedSymmetricQuotient
/-!
# Graded algebra laws of the actual measured highest-weight product

The physical extremal three-point product on the nondegenerate
localized Gram quotient intertwines the literal symmetric polynomial
product. We use that injective actual diagonal comparison to prove
associativity with its precise dependent degree casts, commutativity,
bilinearity, a vacuum unit, and absence of zero divisors. These are
laws of the specific measured sector, not of the whole nonextremal
ordered quantum algebra.
-/
noncomputable section
open scoped Classical
open AdS4CFT3.M2AllRankTraceGram
open AdS4CFT3.M2ActualProtectedDiagonalTraceSpace
open AdS4CFT3.M2ActualProtectedSymmetricQuotient
namespace AdS4CFT3.M2AllRankMeasuredGraded
variable {N l m n:ℕ}

def protectedValue (A:RealizedProtected N n):DiagPoly N:=
  (measuredSymmetricEquiv N n A).val

theorem protectedValue_injective:
    Function.Injective (@protectedValue N n):=by
  intro A B H
  apply (measuredSymmetricEquiv N n).injective
  exact Subtype.ext H

theorem protectedValue_mul (A:RealizedProtected N m) (B:RealizedProtected N n):
    protectedValue (realizedProduct A B)=protectedValue A*protectedValue B:=
  actual_measured_product_diagonal A B

@[simp] theorem protectedValue_zero:protectedValue (0:RealizedProtected N n)=0:=by
  simp [protectedValue]

@[simp] theorem protectedValue_add (A B:RealizedProtected N n):
    protectedValue (A+B)=protectedValue A+protectedValue B:=by
  simp [protectedValue]

@[simp] theorem protectedValue_smul (z:ℂ) (A:RealizedProtected N n):
    protectedValue (z • A)=z • protectedValue A:=by
  simp [protectedValue]

def transportDegree (h:m=n) (A:RealizedProtected N m):RealizedProtected N n:=h ▸ A

@[simp] theorem protectedValue_transport (h:m=n) (A:RealizedProtected N m):
    protectedValue (transportDegree h A)=protectedValue A:=by subst n; rfl

theorem actual_measured_associative (A:RealizedProtected N l) (B:RealizedProtected N m)
    (C:RealizedProtected N n):
    transportDegree (Nat.add_assoc l m n) (realizedProduct (realizedProduct A B) C)=
      realizedProduct A (realizedProduct B C):=by
  apply protectedValue_injective
  simp only [protectedValue_transport,protectedValue_mul,mul_assoc]

theorem actual_measured_commutative (A:RealizedProtected N m) (B:RealizedProtected N n):
    transportDegree (Nat.add_comm m n) (realizedProduct A B)=realizedProduct B A:=by
  apply protectedValue_injective
  simp only [protectedValue_transport,protectedValue_mul,mul_comm]

theorem actual_measured_left_add (A B:RealizedProtected N m) (C:RealizedProtected N n):
    realizedProduct (A+B) C=realizedProduct A C+realizedProduct B C:=by
  apply protectedValue_injective
  simp only [protectedValue_mul,protectedValue_add,add_mul]

theorem actual_measured_right_add (A:RealizedProtected N m) (B C:RealizedProtected N n):
    realizedProduct A (B+C)=realizedProduct A B+realizedProduct A C:=by
  apply protectedValue_injective
  simp only [protectedValue_mul,protectedValue_add,mul_add]

theorem actual_measured_left_smul (z:ℂ) (A:RealizedProtected N m) (B:RealizedProtected N n):
    realizedProduct (z • A) B=z • realizedProduct A B:=by
  apply protectedValue_injective
  simp only [protectedValue_mul,protectedValue_smul,smul_mul_assoc]

theorem actual_measured_right_smul (z:ℂ) (A:RealizedProtected N m) (B:RealizedProtected N n):
    realizedProduct A (z • B)=z • realizedProduct A B:=by
  apply protectedValue_injective
  simp only [protectedValue_mul,protectedValue_smul,mul_smul_comm]

def measuredVacuum (N:ℕ):RealizedProtected N 0:=
  (measuredSymmetricEquiv N 0).symm ⟨1,MvPolynomial.isHomogeneous_one (Fin N) ℂ,
    MvPolynomial.IsSymmetric.one⟩

@[simp] theorem protectedValue_vacuum:
    protectedValue (measuredVacuum N)=1:=by simp [measuredVacuum,protectedValue]

theorem actual_measured_vacuum_left (A:RealizedProtected N n):
    transportDegree (Nat.zero_add n) (realizedProduct (measuredVacuum N) A)=A:=by
  apply protectedValue_injective
  simp only [protectedValue_transport,protectedValue_mul,protectedValue_vacuum,one_mul]

theorem actual_measured_vacuum_right (A:RealizedProtected N n):
    transportDegree (Nat.add_zero n) (realizedProduct A (measuredVacuum N))=A:=by
  apply protectedValue_injective
  simp only [protectedValue_transport,protectedValue_mul,protectedValue_vacuum,mul_one]

theorem actual_measured_product_zero_iff (A:RealizedProtected N m) (B:RealizedProtected N n):
    realizedProduct A B=0↔A=0∨B=0:=by
  constructor
  · intro H
    have E:=congrArg protectedValue H
    rw [protectedValue_mul,protectedValue_zero,mul_eq_zero] at E
    rcases E with E|E
    · left
      apply protectedValue_injective
      simpa using E
    · right
      apply protectedValue_injective
      simpa using E
  · rintro (H|H)
    all_goals
      apply protectedValue_injective
      simp [H,protectedValue_mul]

end AdS4CFT3.M2AllRankMeasuredGraded
