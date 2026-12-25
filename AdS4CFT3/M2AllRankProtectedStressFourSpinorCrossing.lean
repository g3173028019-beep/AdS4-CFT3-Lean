import AdS4CFT3.M2AllRankProtectedStressFourSpinorReadout
/-!
# Direct ordered topological crossing of the actual four-site box

Exchange the first and third external spinors (with their
ordered sites kept as specified). The two physical box
invariants are simultaneously unchanged. Consequently both
the true full and the center-removed localized four-point
readout satisfy this crossing directly, for every external
spinor and every finite rank. No crossing hypothesis or OPE
coefficient is used in this argument.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open M2AllRankOrdered M2FIRankTwo.Ordered
noncomputable section

def exchange02 (y:Fin 4→Spinor):Fin 4→Spinor:=y ∘ Equiv.swap 0 2

theorem exchange_brackets (y:Fin 4→Spinor):
    crossA (exchange02 y)= -crossC y∧
    crossB (exchange02 y)= -crossB y∧
    crossC (exchange02 y)= -crossA y:=by
  constructor
  · simp [exchange02,crossA,crossB,crossC,eps,flavor,Equiv.swap_apply_def] <;>ring
  constructor <;>
    simp [exchange02,crossA,crossB,crossC,eps,flavor,Equiv.swap_apply_def] <;>ring

theorem exchange_invariants (y:Fin 4→Spinor):
    traceFlavor (exchange02 y)=traceFlavor y∧
      crossA (exchange02 y)*crossC (exchange02 y)=crossA y*crossC y:=by
  rcases exchange_brackets y with ⟨A,B,C⟩
  constructor
  · unfold traceFlavor
    rw [A,B,C]
    ring
  · rw [A,C]
    ring

theorem full_box_true_crossing (N:ℕ) (y:Fin 4→Spinor):
    fullBoxReadout N (exchange02 y)=fullBoxReadout N y:=by
  rw [full_box_readout,full_box_readout,(exchange_invariants y).1]
  rcases exchange_brackets y with ⟨A,_,C⟩
  rw [A,C]
  ring

theorem relative_box_true_crossing {N:ℕ} (i:Fin N) (y:Fin 4→Spinor):
    relativeBoxReadout i (exchange02 y)=relativeBoxReadout i y:=by
  rw [relative_box_readout,relative_box_readout,(exchange_invariants y).1]
  rcases exchange_brackets y with ⟨A,_,C⟩
  rw [A,C]
  ring

end
end AdS4CFT3.M2AllRankProtectedStressBounds
