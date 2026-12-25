import AdS4CFT3.D4FluxSevenFrameVectorSpinor

/-! # The unprojected 4d residual on a genuine transverse internal one-jet

The standard spherical spectrum is often given only for the projected
internal Rarita operator. The transverse jet identity allows that
input to be used in the original, unprojected 4d Dirac residual.
The seven actual frame matrices are fixed, not supplied as parameters.
-/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaTrueFieldResidual
open D4FluxInternalRaritaSchwingerProjection (Fiber projector reduced mass trace)
open D4FluxRaritaTransverseJet (dirac Jet traceJet divergence)
open D4FluxSevenFrameVectorSpinor (S G)
open D4FluxFreundRubinSpinorMassOperators (angularValue)
theorem original {R:ℝ} (H:R≠0) (p:ℕ) (b:Bool) (w K:Fiber S) (J:Jet S)
    (algebraic:trace G w=0) (compatible:∀j,traceJet G J j=0) (transverse:divergence J=0)
    (spectrum:projector G (dirac G J)=angularValue p R b • w):
    (K-reduced R w (dirac G J)=0 ↔ K=(mass p b:ℂ) • w) :=by
  have full:=D4FluxSevenFrameVectorSpinor.clifford
  have C:=D4FluxRaritaTransverseJet.squares G full
  have D:projector G (dirac G J)=dirac G J:=(D4FluxSevenFrameVectorSpinor.differential J compatible).mpr transverse
  have W:projector G w=w:=(D4FluxInternalRaritaSchwingerProjection.fixed G C w).mpr algebraic
  rw [D] at spectrum
  have E:=D4FluxInternalRaritaSchwingerProjection.eigen_projection G C H p b w (dirac G J) algebraic spectrum
  have P:projector G (reduced R w (dirac G J))=reduced R w (dirac G J):=by
    unfold reduced;rw [map_smul,map_sub,map_smul,map_smul,W,D]
  rw [P] at E;rw [E,sub_eq_zero]
end AdS4CFT3.D4FluxRaritaTrueFieldResidual
#print axioms AdS4CFT3.D4FluxRaritaTrueFieldResidual.original
