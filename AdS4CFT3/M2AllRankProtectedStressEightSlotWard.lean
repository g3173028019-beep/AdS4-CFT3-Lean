import AdS4CFT3.M2AllRankProtectedStressEightSlotPhysicalReadout
/-! Final physical source-to-Ward endpoint: the original literal ordered
all-rank four-stress Wick sum, and its genuine unit-center subtraction,
recover the previously independently checked Ward arrays. The statement
is about this protected localized stress source, not the full quantum
ABJM Hilbert algebra or a finite-N quantum KK map. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankProtectedStressEightSlot
open Finset Oscillatory M2AllRankOrdered M2FIRankTwo.Ordered M2AllRankProtectedStressBounds
variable {N:ℕ}

def relativeLiteral (x:Vec N) (i:Fin N) (y:Fin 4→Spinor):ℂ:=
    fullOrdered x stressNetwork y-
      (boxCycle x y (i,i)+((quadraticWick x:ℂ)^2-(relativeMoment x i 1:ℂ)^2)*traceFlavor y)

theorem relative_literal_eq (x:Vec N) (i:Fin N) (y:Fin 4→Spinor):
    relativeLiteral x i y=relativeFourPointSewings x i y:=
  (center_subtraction_literal x i y).symm

theorem actual_relative_literal_readout (i:Fin N) (y:Fin 4→Spinor):
    normalized 0 (fun x:Vec N=>relativeLiteral x i y)=relativeBoxReadout i y:=by
  unfold relativeBoxReadout
  simp_rw [relative_literal_eq]

theorem actual_literal_unique_Ward (H:0<N) {s b c:ℝ}:
    (∀ y:Fin 4→Spinor,normalized 0 (fun x:Vec N=>fullOrdered x stressNetwork y)/(G N:ℂ)^2=
      projectedTripletWard s b c y)↔WardValues N s b c:=by
  simpa only [actual_literal_readout,fullUnitBox] using (full_source_unique_Ward H (s:=s) (b:=b) (c:=c))

theorem actual_relative_literal_unique_Ward (H:2≤N) (i:Fin N) {s b c:ℝ}:
    (∀y:Fin 4→Spinor,normalized 0 (fun x:Vec N=>relativeLiteral x i y)/(relativeG N:ℂ)^2=
      projectedTripletWard s b c y)↔RelativeWardValues N s b c:=by
  simpa only [actual_relative_literal_readout,relativeUnitBox] using (relative_source_unique_Ward H i (s:=s) (b:=b) (c:=c))

#print axioms full_ordered_box
#print axioms actual_literal_unique_Ward
#print axioms actual_relative_literal_unique_Ward
end AdS4CFT3.M2AllRankProtectedStressEightSlot
