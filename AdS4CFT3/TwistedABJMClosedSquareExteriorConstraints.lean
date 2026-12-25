import AdS4CFT3.TwistedABJMClosedSquareFlavorSimplification
import AdS4CFT3.TwistedABJMIsolatedPhysicalSquareLimit
/-! # Physical cyclic closure expressed only in the exterior row factors
At a regular-flavor balanced isolated four-edge square, its
four internal residue products are ±K. Define the true
exterior row factors A_e,B_e,C_e,D_e (including original
Chern-Simons powers). The exact necessary finite collision
conditions become
A_e B_e=C_e D_e and C_e−B_e=K B_e(A_e−C_e).
All singular internal scales and all three-letter residues have
been eliminated; each exterior matter factor remains exactly
physical. This is useful for the first possible general
principal-angle cyclic boundary at N≥3. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
variable {N:ℕ}
namespace AlternatingSquareLabels
variable (L:AlternatingSquareLabels N)

def exteriorA(k:ℕ)(Y:Flavors)(x y:Fin N→ℂ):ℂ:=
  (x L.x)^k*squareExteriorProduct (fun j=>matter Y (y j/x L.x)) L.u L.v
def exteriorB(k:ℕ)(Y:Flavors)(x y:Fin N→ℂ):ℂ:=
  (x L.y)^k*squareExteriorProduct (fun j=>matter Y (y j/x L.y)) L.u L.v
def exteriorC(k:ℕ)(τ:ℂ)(Y:Flavors)(x y:Fin N→ℂ):ℂ:=
  τ*(y L.u)^k*squareExteriorProduct (fun i=>matter Y (y L.u/x i)) L.x L.y
def exteriorD(k:ℕ)(τ:ℂ)(Y:Flavors)(x y:Fin N→ℂ):ℂ:=
  τ*(y L.v)^k*squareExteriorProduct (fun i=>matter Y (y L.v/x i)) L.x L.y

theorem boundary_row_exterior_factorization(k:ℕ)(τ:ℂ){Y:Flavors}{ξ η:Fin N→ℂ}
    (F:SquareFlavorRegular Y)(H:L.IsolatedBoundary Y ξ η):
    L.lowerA k Y ξ η= -squareFlavorK Y*L.exteriorA k Y ξ η∧
    L.lowerB k Y ξ η= -squareFlavorK Y*L.exteriorB k Y ξ η∧
    L.upperC k τ Y ξ η=squareFlavorK Y*L.exteriorC k τ Y ξ η∧
    L.upperD k τ Y ξ η=squareFlavorK Y*L.exteriorD k τ Y ξ η:=by
  obtain ⟨A,B,C,D⟩:=L.isolated_boundary_ratio_values F.ny H
  obtain ⟨a,b,c,d⟩:=squareFlavorRegular_residue_products F
  have EA: squareResidueA Y (η L.u/ξ L.x)*squareResidueD Y (η L.v/ξ L.x)=-squareFlavorK Y:=by rw [A,D,a]
  have EB: squareResidueC Y (η L.u/ξ L.y)*squareResidueB Y (η L.v/ξ L.y)=-squareFlavorK Y:=by rw [C,B,b]
  have EC: squareResidueA Y (η L.u/ξ L.x)*squareResidueC Y (η L.u/ξ L.y)=squareFlavorK Y:=by rw [A,C,c]
  have ED: squareResidueD Y (η L.v/ξ L.x)*squareResidueB Y (η L.v/ξ L.y)=squareFlavorK Y:=by rw [D,B,d]
  refine ⟨?_,?_,?_,?_⟩
  · unfold lowerA exteriorA
    rw [mul_assoc ((ξ L.x)^k),EA]
    ring
  · unfold lowerB exteriorB
    rw [mul_assoc ((ξ L.y)^k),EB]
    ring
  · unfold upperC exteriorC
    rw [mul_assoc (τ*(η L.u)^k),EC]
    ring
  · unfold upperD exteriorD
    rw [mul_assoc (τ*(η L.v)^k),ED]
    ring

theorem square_exterior_constraint_algebra {A B C D K:ℂ}(kn:K≠0)
    (H:(-K*A)*(-K*B)=(K*C)*(K*D))
    (E:-K*B+K*C=(-K*B)*(K*C+-K*A)):
    A*B=C*D∧C-B=K*B*(A-C):=by
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 kn)
    linear_combination H
  · apply mul_left_cancel₀ kn
    linear_combination E

variable {ι:Type*}{l:Filter ι}[NeBot l]
theorem actual_isolated_square_exterior_limit(k:ℕ)(τ:ℂ)(Y:ι→Flavors)(x y:ι→Fin N→ℂ)
    (Y₀:Flavors)(ξ η:Fin N→ℂ)(FR:SquareFlavorRegular Y₀)(H:L.IsolatedBoundary Y₀ ξ η)
    (HY:Tendsto Y l (𝓝 Y₀))
    (NX:∀i,Tendsto (fun t=>x t i) l (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) l (𝓝 (η j)))
    (B:∀ᶠt in l,balanced (Y t)∧∀a,Y t a≠0)
    (R:∀ᶠt in l,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in l,solutions k τ (Y t) (x t) (y t)):
    L.exteriorA k Y₀ ξ η*L.exteriorB k Y₀ ξ η=L.exteriorC k τ Y₀ ξ η*L.exteriorD k τ Y₀ ξ η∧
    L.exteriorC k τ Y₀ ξ η-L.exteriorB k Y₀ ξ η=
      squareFlavorK Y₀*L.exteriorB k Y₀ ξ η*(L.exteriorA k Y₀ ξ η-L.exteriorC k τ Y₀ ξ η):=by
  obtain ⟨P,Q⟩:=L.actual_isolated_square_limit_constraints k τ Y x y Y₀ ξ η FR.ny H HY NX NZ B R S
  obtain ⟨A,B,C,D⟩:=L.boundary_row_exterior_factorization k τ FR H
  rw [A,B,C,D] at P
  rw [A,B,C] at Q
  exact square_exterior_constraint_algebra (squareFlavorK_nonzero FR) P Q

#print axioms actual_isolated_square_exterior_limit
end AlternatingSquareLabels
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
