import AdS4CFT3.TwistedABJMClosedSquareNormalizedDefects
/-! # True microscopic Bethe rows at an alternating four-edge square
For two specified distinct lower and upper labels, keep all
other original matter factors in the exterior row products.
The four internal zero/pole links give four *exact* relations
d=A a, b=B c, b=C a, d=D c between the normalized defects,
where A,B,C,D are the actual original Chern-Simons row
powers times the three-letter internal residues and all
exterior physical matter factors. No limiting holonomy
equation is yet imposed or omitted. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {N:ℕ}

def squareExteriorProduct(f:Fin N→ℂ)(i j:Fin N):ℂ:=
  ∏h∈univ\{i,j},f h

theorem square_split_product(f:Fin N→ℂ){i j:Fin N}(ne:i≠j):
    (∏h:Fin N,f h)=f i*f j*squareExteriorProduct f i j:=by
  calc
    _=(∏h∈univ\{i,j},f h)*(∏h∈{i,j},f h):=(prod_sdiff (subset_univ ({i,j}:Finset (Fin N)))).symm
    _=_:=by rw [prod_pair ne,squareExteriorProduct];ring

structure AlternatingSquareLabels(N:ℕ) where
  x:Fin N
  y:Fin N
  u:Fin N
  v:Fin N
  lowerDistinct:x≠y
  upperDistinct:u≠v

namespace AlternatingSquareLabels
variable (L:AlternatingSquareLabels N)
def a(Y:Flavors)(x y:Fin N→ℂ):ℂ:=squareZeroA Y (x L.x) (y L.u)
def b(Y:Flavors)(x y:Fin N→ℂ):ℂ:=squarePoleC Y (x L.y) (y L.u)
def c(Y:Flavors)(x y:Fin N→ℂ):ℂ:=squareZeroB Y (x L.y) (y L.v)
def d(Y:Flavors)(x y:Fin N→ℂ):ℂ:=squarePoleD Y (x L.x) (y L.v)

def lowerA(k:ℕ)(Y:Flavors)(x y:Fin N→ℂ):ℂ:=
  (x L.x)^k*squareResidueA Y (y L.u/x L.x)*squareResidueD Y (y L.v/x L.x)*
    squareExteriorProduct (fun j=>matter Y (y j/x L.x)) L.u L.v
def lowerB(k:ℕ)(Y:Flavors)(x y:Fin N→ℂ):ℂ:=
  (x L.y)^k*squareResidueC Y (y L.u/x L.y)*squareResidueB Y (y L.v/x L.y)*
    squareExteriorProduct (fun j=>matter Y (y j/x L.y)) L.u L.v
def upperC(k:ℕ)(τ:ℂ)(Y:Flavors)(x y:Fin N→ℂ):ℂ:=
  τ*(y L.u)^k*squareResidueA Y (y L.u/x L.x)*squareResidueC Y (y L.u/x L.y)*
    squareExteriorProduct (fun i=>matter Y (y L.u/x i)) L.x L.y
def upperD(k:ℕ)(τ:ℂ)(Y:Flavors)(x y:Fin N→ℂ):ℂ:=
  τ*(y L.v)^k*squareResidueD Y (y L.v/x L.x)*squareResidueB Y (y L.v/x L.y)*
    squareExteriorProduct (fun i=>matter Y (y L.v/x i)) L.x L.y

theorem genuine_lowerA_relation {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:Fin N→ℂ}
    (ny:∀a,Y a≠0)(R:configurationRegular Y x y)(S:solutions k τ Y x y):
    L.d Y x y=L.lowerA k Y x y*L.a Y x y:=by
  have h:=S.1 L.x
  rw [lowRow,square_split_product _ L.upperDistinct,genuine_square_zeroA_factor _ _ _ ny,
    genuine_square_poleD_factor _ _ _ ny] at h
  have nz:L.d Y x y≠0:=regular_letter_defect_nonzero _ _ ny (R.2.2 L.x L.v) 1
  calc
    _=L.d Y x y*1:=by ring
    _=L.d Y x y*((x L.x)^k*((L.a Y x y*squareResidueA Y (y L.u/x L.x))*
        (squareResidueD Y (y L.v/x L.x)/L.d Y x y)*
        squareExteriorProduct (fun j=>matter Y (y j/x L.x)) L.u L.v)):=congrArg (fun t=>L.d Y x y*t) h.symm
    _=_:=by unfold lowerA;field_simp [nz] <;>ring

theorem genuine_lowerB_relation {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:Fin N→ℂ}
    (ny:∀a,Y a≠0)(R:configurationRegular Y x y)(S:solutions k τ Y x y):
    L.b Y x y=L.lowerB k Y x y*L.c Y x y:=by
  have h:=S.1 L.y
  rw [lowRow,square_split_product _ L.upperDistinct,genuine_square_poleC_factor _ _ _ ny,
    genuine_square_zeroB_factor _ _ _ ny] at h
  have nz:L.b Y x y≠0:=regular_letter_defect_nonzero _ _ ny (R.2.2 L.y L.u) 0
  calc
    _=L.b Y x y*1:=by ring
    _=L.b Y x y*((x L.y)^k*((squareResidueC Y (y L.u/x L.y)/L.b Y x y)*
        (L.c Y x y*squareResidueB Y (y L.v/x L.y))*
        squareExteriorProduct (fun j=>matter Y (y j/x L.y)) L.u L.v)):=congrArg (fun t=>L.b Y x y*t) h.symm
    _=_:=by unfold lowerB;field_simp [nz] <;>ring

theorem genuine_upperC_relation {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:Fin N→ℂ}
    (ny:∀a,Y a≠0)(R:configurationRegular Y x y)(S:solutions k τ Y x y):
    L.b Y x y=L.upperC k τ Y x y*L.a Y x y:=by
  have h:=S.2 L.u
  rw [highRow,square_split_product _ L.lowerDistinct,genuine_square_zeroA_factor _ _ _ ny,
    genuine_square_poleC_factor _ _ _ ny] at h
  have nz:L.b Y x y≠0:=regular_letter_defect_nonzero _ _ ny (R.2.2 L.y L.u) 0
  calc
    _=L.b Y x y*1:=by ring
    _=L.b Y x y*(τ*((y L.u)^k*((L.a Y x y*squareResidueA Y (y L.u/x L.x))*
        (squareResidueC Y (y L.u/x L.y)/L.b Y x y)*
        squareExteriorProduct (fun i=>matter Y (y L.u/x i)) L.x L.y))):=congrArg (fun t=>L.b Y x y*t) h.symm
    _=_:=by unfold upperC;field_simp [nz] <;>ring

theorem genuine_upperD_relation {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:Fin N→ℂ}
    (ny:∀a,Y a≠0)(R:configurationRegular Y x y)(S:solutions k τ Y x y):
    L.d Y x y=L.upperD k τ Y x y*L.c Y x y:=by
  have h:=S.2 L.v
  rw [highRow,square_split_product _ L.lowerDistinct,genuine_square_poleD_factor _ _ _ ny,
    genuine_square_zeroB_factor _ _ _ ny] at h
  have nz:L.d Y x y≠0:=regular_letter_defect_nonzero _ _ ny (R.2.2 L.x L.v) 1
  calc
    _=L.d Y x y*1:=by ring
    _=L.d Y x y*(τ*((y L.v)^k*((squareResidueD Y (y L.v/x L.x)/L.d Y x y)*
        (L.c Y x y*squareResidueB Y (y L.v/x L.y))*
        squareExteriorProduct (fun i=>matter Y (y L.v/x i)) L.x L.y))):=congrArg (fun t=>L.d Y x y*t) h.symm
    _=_:=by unfold upperD;field_simp [nz] <;>ring

theorem actual_square_defect_relations {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:Fin N→ℂ}
    (ny:∀a,Y a≠0)(R:configurationRegular Y x y)(S:solutions k τ Y x y):
    L.d Y x y=L.lowerA k Y x y*L.a Y x y∧
    L.b Y x y=L.lowerB k Y x y*L.c Y x y∧
    L.b Y x y=L.upperC k τ Y x y*L.a Y x y∧
    L.d Y x y=L.upperD k τ Y x y*L.c Y x y:=
  ⟨L.genuine_lowerA_relation ny R S,L.genuine_lowerB_relation ny R S,
    L.genuine_upperC_relation ny R S,L.genuine_upperD_relation ny R S⟩

#print axioms actual_square_defect_relations
end AlternatingSquareLabels
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
