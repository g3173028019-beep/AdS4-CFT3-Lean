import AdS4CFT3.TwistedABJMPhysicalEdgeReflection
import AdS4CFT3.TwistedABJMGeneralChiralEscapeLinks
import AdS4CFT3.TwistedABJMCyclicTangentScore
/-! # Exact four-letter normalized matter and the superpotential square loop
The genuine scattering factor is the product of two normalized
numerator defects divided by the two denominator defects. For
a four-edge alternating square with one defect of each flavor,
the balanced superpotential fugacity constraint gives an exact
multiplicative loop identity, before taking any singular limit.
This is the closure condition missing from a tree or path
normal-resolution argument for general principal-angle collisions. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex

def letterDefect(Y:Flavors)(r:ℂ)(a:Fin 4):ℂ:=1-normalizedLetter Y r a

theorem matter_normalized_defects(Y:Flavors)(r:ℂ)(ny:∀a,Y a≠0):
    matter Y r=(letterDefect Y r 2*letterDefect Y r 3)/(letterDefect Y r 0*letterDefect Y r 1):=by
  have E0:1-r/Y 0=(Y 0-r)/Y 0:=by field_simp [ny 0]
  have E1:1-r/Y 1=(Y 1-r)/Y 1:=by field_simp [ny 1]
  change matter Y r=((1-Y 2*r)*(1-Y 3*r))/((1-r/Y 0)*(1-r/Y 1))
  unfold matter numerator denominator
  rw [E0,E1,div_mul_div_comm,div_div_eq_mul_div,←mul_div_assoc,mul_comm (Y 0*Y 1)]

theorem regular_letter_defect_nonzero(Y:Flavors)(r:ℂ)(ny:∀a,Y a≠0)(R:regular Y r)(a:Fin 4):
    letterDefect Y r a≠0:=by
  have P:powered 1 Y=Y:=funext (fun a=>pow_one (Y a))
  have S:regular (powered 1 Y) (r^1):=by rw [P,pow_one];exact R
  exact sub_ne_zero.mpr (by
    simpa only [pow_one] using (protected_letters_safe (d:=1) Y r S ny a).symm)

def squareZeroA(Y:Flavors)(x u:ℂ):ℂ:=letterDefect Y (u/x) 2
def squareZeroB(Y:Flavors)(y v:ℂ):ℂ:=letterDefect Y (v/y) 3
def squarePoleC(Y:Flavors)(y u:ℂ):ℂ:=letterDefect Y (u/y) 0
def squarePoleD(Y:Flavors)(x v:ℂ):ℂ:=letterDefect Y (v/x) 1

theorem genuine_balanced_square_loop(Y:Flavors)(x y u v:ℂ)
    (ny:∀a,Y a≠0)(B:balanced Y)(nx:x≠0)(nz:y≠0):
    (1-squareZeroA Y x u)*(1-squareZeroB Y y v)=
      (1-squarePoleC Y y u)*(1-squarePoleD Y x v):=by
  unfold squareZeroA squareZeroB squarePoleC squarePoleD letterDefect
  simp only [sub_sub_cancel]
  change (Y 2*(u/x))*(Y 3*(v/y))=((u/y)/Y 0)*((v/x)/Y 1)
  have C:Y 0*Y 1*Y 2*Y 3=1:=by simpa only [balanced,Fin.prod_univ_four] using B
  field_simp [ny 0,ny 1,nx,nz]
  linear_combination u*v*C

/-! The four true regular residues retain the three nonsingular
letters on a singular edge. A numerator defect is a factor in
the scattering, while a denominator defect is its reciprocal.
The signs and actual physical flavor assignments remain fixed. -/
def squareResidueA(Y:Flavors)(r:ℂ):ℂ:=
  letterDefect Y r 3/(letterDefect Y r 0*letterDefect Y r 1)
def squareResidueB(Y:Flavors)(r:ℂ):ℂ:=
  letterDefect Y r 2/(letterDefect Y r 0*letterDefect Y r 1)
def squareResidueC(Y:Flavors)(r:ℂ):ℂ:=
  (letterDefect Y r 2*letterDefect Y r 3)/letterDefect Y r 1
def squareResidueD(Y:Flavors)(r:ℂ):ℂ:=
  (letterDefect Y r 2*letterDefect Y r 3)/letterDefect Y r 0

theorem genuine_square_zeroA_factor(Y:Flavors)(x u:ℂ)(ny:∀a,Y a≠0):
    matter Y (u/x)=squareZeroA Y x u*squareResidueA Y (u/x):=by
  rw [matter_normalized_defects _ _ ny,squareZeroA,squareResidueA,←mul_div_assoc]
theorem genuine_square_zeroB_factor(Y:Flavors)(y v:ℂ)(ny:∀a,Y a≠0):
    matter Y (v/y)=squareZeroB Y y v*squareResidueB Y (v/y):=by
  rw [matter_normalized_defects _ _ ny,squareZeroB,squareResidueB,←mul_div_assoc,mul_comm (letterDefect Y (v/y) 2)]
theorem genuine_square_poleC_factor(Y:Flavors)(y u:ℂ)(ny:∀a,Y a≠0):
    matter Y (u/y)=squareResidueC Y (u/y)/squarePoleC Y y u:=by
  rw [matter_normalized_defects _ _ ny,squarePoleC,squareResidueC,div_div,mul_comm (letterDefect Y (u/y) 1)]
theorem genuine_square_poleD_factor(Y:Flavors)(x v:ℂ)(ny:∀a,Y a≠0):
    matter Y (v/x)=squareResidueD Y (v/x)/squarePoleD Y x v:=by
  rw [matter_normalized_defects _ _ ny,squarePoleD,squareResidueD,div_div]

#print axioms genuine_balanced_square_loop
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
