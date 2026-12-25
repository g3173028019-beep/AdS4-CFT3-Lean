import AdS4CFT3.TwistedABJMCyclicWeylMeasure
/-! # Four chiral and Cartan prefactors of the true cyclic ABJM handle
The two factors linear in the upper eigenvalue have a sign on an even
number of sheets; those two signs cancel, not the signs of four
unrelated factors. The Cartan determinant monomial is also evaluated
on the actual lifted rather than powered rank. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Complex Finset
variable {d:ℕ}{ω:ℂ}{J:Type*}[Fintype J]

def fourChirals (Y:Flavors)(a b:ℂ):ℂ:=
  (b-Y 0*a)*(b-Y 1*a)*(a-Y 2*b)*(a-Y 3*b)

theorem chiral_reversal (hω:IsPrimitiveRoot ω d)(hd:0<d)(a b v:ℂ):
    (∏t:Fin d,(sheet ω t b-v*a))=(-1:ℂ)^d*((v*a)^d-b^d):=by
  have eq(t:Fin d):sheet ω t b-v*a=(-1:ℂ)*(v*a-sheet ω t b):=by ring
  simp only [eq,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,all_linear_factors hω hd]

theorem chiral_forward (hω:IsPrimitiveRoot ω d)(hd:0<d)(a b v:ℂ):
    (∏t:Fin d,(a-v*sheet ω t b))=a^d-(v*b)^d:=by
  have eq(t:Fin d):v*sheet ω t b=sheet ω t (v*b):=by unfold sheet;ring
  simp only [eq,all_linear_factors hω hd]

theorem genuine_chiral_row (hω:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(a b:ℂ)(s:Fin d):
    (∏t:Fin d,fourChirals Y (sheet ω s a) (sheet ω t b))=fourChirals (powered d Y) (a^d) (b^d):=by
  have sg:((-1:ℂ)^d)^2=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  simp only [fourChirals,prod_mul_distrib,chiral_reversal hω hd,chiral_forward hω hd,mul_pow,forget_sheet hω,powered]
  linear_combination ((Y 0)^d*a^d-b^d)*((Y 1)^d*a^d-b^d)*(a^d-(Y 2)^d*b^d)*(a^d-(Y 3)^d*b^d)*sg

def chiralNumerator (Y:Flavors)(u v:J→ℂ):ℂ:=∏i:J,∏j:J,fourChirals Y (u i) (v j)
def cartanWeight (u v:J→ℂ):ℂ:=∏i:J,(u i*v i)^(Fintype.card J)
def fullDenominator [DecidableEq J](u v:J→ℂ):ℂ:=cartanWeight u v*(vectorWeyl u*vectorWeyl v)

theorem genuine_chiral_product (hω:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(u v:J→ℂ):
    chiralNumerator Y (spread ω u:J×Fin d→ℂ) (spread ω v)=
      (chiralNumerator (powered d Y) (quotientPoint d u) (quotientPoint d v))^d:=by
  simp only [chiralNumerator,Fintype.prod_prod_type,spread,genuine_chiral_row hω hd,
    prod_const,card_univ,Fintype.card_fin,Finset.prod_pow,quotientPoint]

theorem genuine_cartan_product (hω:IsPrimitiveRoot ω d)(u v:J→ℂ):
    cartanWeight (spread ω u:J×Fin d→ℂ) (spread ω v)=
      (cartanWeight (quotientPoint d u) (quotientPoint d v))^d:=by
  have e(i:J)(s:Fin d):(sheet ω s (u i)*sheet ω s (v i))^(Fintype.card J*d)=
      ((u i)^d*(v i)^d)^(Fintype.card J):=by
    rw [Nat.mul_comm,pow_mul,mul_pow,forget_sheet hω,forget_sheet hω]
  simp only [cartanWeight,Fintype.prod_prod_type,Fintype.card_prod,Fintype.card_fin,spread,e,
    prod_const,card_univ,Finset.prod_pow,quotientPoint]
  rw [←pow_mul,←pow_mul,Nat.mul_comm d]

theorem genuine_full_denominator (hω:IsPrimitiveRoot ω d)(hd:0<d)(u v:J→ℂ)(nu:∀i,u i≠0)(nv:∀j,v j≠0):
    fullDenominator (spread ω u:J×Fin d→ℂ) (spread ω v)=
      (d:ℂ)^(2*(Fintype.card J*d))*(fullDenominator (quotientPoint d u) (quotientPoint d v))^d:=by
  rw [fullDenominator,genuine_cartan_product hω,both_gauge_nodes_Weyl hω hd u v nu nv,fullDenominator,mul_pow];ring

#print axioms genuine_chiral_product
#print axioms genuine_full_denominator
end AdS4CFT3.Twisted.CyclicSector
