import AdS4CFT3.TwistedABJMClosedSquareActualRows
/-! # Exact alternating square loop and its finite-singularity constraints
An actual alternating square has four nonzero defects off the
singular locus and four exact row relations. The independent
superpotential loop identity does not reduce to ordinary
cluster determinant conservation: after cancellation of one
small defect a it gives the additional finite identity
B+C−B(C+A)=a(C−BCA), with AB=CD. At a zero-defect limit
with finite row coefficients this forces B+C=B(C+A)
in addition to AB=CD. These are actual necessary conditions,
not a sufficiency claim for a singular branch. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset

theorem closed_square_loop_algebra {a b c d A B C D:ℂ}(na:a≠0)
    (L:d=A*a)(M:b=B*c)(N:b=C*a)(P:d=D*c)
    (loop:(1-a)*(1-c)=(1-b)*(1-d)):
    A*B=C*D∧B+C-B*(C+A)=a*(C-B*C*A):=by
  have H:B*c=C*a:=M.symm.trans N
  have E:A*a=D*c:=L.symm.trans P
  constructor
  · apply mul_right_cancel₀ na
    linear_combination B*E+D*H
  · rw [N,L] at loop
    apply mul_left_cancel₀ na
    linear_combination -B*loop-(1-a)*H

variable {N:ℕ}
namespace AlternatingSquareLabels
variable (L:AlternatingSquareLabels N)

theorem actual_closed_square_loop_constraint {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:Fin N→ℂ}
    (ny:∀a,Y a≠0)(B:balanced Y)(R:configurationRegular Y x y)(S:solutions k τ Y x y):
    L.lowerA k Y x y*L.lowerB k Y x y=L.upperC k τ Y x y*L.upperD k τ Y x y∧
    L.lowerB k Y x y+L.upperC k τ Y x y-
      L.lowerB k Y x y*(L.upperC k τ Y x y+L.lowerA k Y x y)=
      L.a Y x y*(L.upperC k τ Y x y-
        L.lowerB k Y x y*L.upperC k τ Y x y*L.lowerA k Y x y):=by
  obtain ⟨A,B',C,D⟩:=L.actual_square_defect_relations ny R S
  exact closed_square_loop_algebra (regular_letter_defect_nonzero _ _ ny (R.2.2 L.x L.u) 2)
    A B' C D (genuine_balanced_square_loop Y _ _ _ _ ny B (R.1 L.x) (R.1 L.y))

end AlternatingSquareLabels

theorem finite_closed_square_loop_limit {ι:Type*}{F:Filter ι}[NeBot F]
    (a A B C D:ι→ℂ)(A₀ B₀ C₀ D₀:ℂ)
    (az:Tendsto a F (𝓝 0))(HA:Tendsto A F (𝓝 A₀))(HB:Tendsto B F (𝓝 B₀))
    (HC:Tendsto C F (𝓝 C₀))(HD:Tendsto D F (𝓝 D₀))
    (E:∀ᶠt in F,A t*B t=C t*D t∧
      B t+C t-B t*(C t+A t)=a t*(C t-B t*C t*A t)):
    A₀*B₀=C₀*D₀∧B₀+C₀=B₀*(C₀+A₀):=by
  have P:=tendsto_nhds_unique (HA.mul HB) ((HC.mul HD).congr' (E.mono (fun t h=>h.1.symm)))
  have L: Tendsto (fun t=>B t+C t-B t*(C t+A t)) F (𝓝 (B₀+C₀-B₀*(C₀+A₀))):=
    (HB.add HC).sub (HB.mul (HC.add HA))
  have R: Tendsto (fun t=>a t*(C t-B t*C t*A t)) F (𝓝 0):=by
    simpa only [zero_mul] using az.mul (HC.sub ((HB.mul HC).mul HA))
  exact ⟨P,sub_eq_zero.mp (tendsto_nhds_unique L (R.congr' (E.mono (fun t h=>h.2.symm))))⟩

#print axioms AlternatingSquareLabels.actual_closed_square_loop_constraint
#print axioms finite_closed_square_loop_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
