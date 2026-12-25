import AdS4CFT3.M2AllRankOrderedStressBox
import AdS4CFT3.M2AllRankProtectedStressCenterPhysicalWard
/-!
# Original finite-rank four-site box correlator and center subtraction

The actual defined three connected color cycles and their
three disconnected double-edge contributions are retained.
Their arbitrary external spinor dependence is completely
specified by the same independently measured grouped
stress second/fourth moments. Remove precisely one unit
diagonal cycle block and use the true traceless quadratic
norm to obtain the corresponding center-stripped Gaussian
source expression. No assertion is made here that a separate
enumeration of every labeled eight-slot involution has
already been identified with this box definition.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open Finset Oscillatory M2AllRankOrdered M2FIRankTwo.Ordered
noncomputable section
variable {N:ℕ}

theorem full_box_grouped_modes (x:Vec N) (y:Fin 4→Spinor):
    fourPointSewings x y=(extremalMoment x 2:ℂ)/2*traceFlavor y+
      4*(quadraticWick x:ℂ)*crossA y*crossC y:=by
  have S:(∑p:Block N,(thermalSquare x p)^2)=quarticContact 0 x:=fast_ring x
  rw [full_box_modes,←norm_from_rows,←S,second_grouped_exact]
  push_cast
  ring

def boxCycle (x:Vec N) (y:Fin 4→Spinor) (p:BoxColor N):ℂ:=
  16*boxEdges x y orderA p+16*boxEdges x y orderB p+16*boxEdges x y orderC p

theorem diagonal_box_cycle (x:Vec N) (y:Fin 4→Spinor) (i:Fin N):
    boxCycle x y (i,i)=traceFlavor y/2+2*crossA y*crossC y:=by
  rcases individual_rings x y (i,i) with ⟨S,T,U⟩
  unfold boxCycle
  rw [S,T,U]
  have H:sAt x (i,i)=1:=thermal_diag x i
  rw [H,neutral_contact]
  norm_num
  unfold traceFlavor
  rw [←flavor_pluecker]
  ring

theorem remove_center_cycle (x:Vec N) (y:Fin 4→Spinor) (i:Fin N):
    connectedBoxes x y=
      (∑p∈remainingBlocks i,boxCycle x y p)+boxCycle x y (i,i):=by
  unfold connectedBoxes remainingBlocks boxCycle
  exact (sum_erase_add (univ:Finset (BoxColor N)) _ (mem_univ (i,i))).symm

/-- Actual center-removed three-cycle expression: exclude one unit
diagonal link, use the true relative quadratic normalizing norm. -/
def relativeFourPointSewings (x:Vec N) (i:Fin N) (y:Fin 4→Spinor):ℂ:=
    (relativeMoment x i 1:ℂ)^2*traceFlavor y+
      ∑p∈remainingBlocks i,boxCycle x y p

theorem relative_box_grouped_modes (x:Vec N) (i:Fin N) (y:Fin 4→Spinor):
    relativeFourPointSewings x i y=(relativeMoment x i 2:ℂ)/2*traceFlavor y+
      4*(relativeMoment x i 1:ℂ)*crossA y*crossC y:=by
  have H:=full_box_grouped_modes x y
  rw [fourPointSewings,disconnectedBoxes,remove_center_cycle x y i,
    diagonal_box_cycle] at H
  unfold relativeFourPointSewings
  rw [relative_first,relative_second_subtraction]
  push_cast
  linear_combination H

theorem relative_box_independent (x:Vec N) (i j:Fin N) (y:Fin 4→Spinor):
    relativeFourPointSewings x i y=relativeFourPointSewings x j y:=by
  rw [relative_box_grouped_modes,relative_box_grouped_modes]
  simp only [relative_first,relative_second_subtraction]

end
end AdS4CFT3.M2AllRankProtectedStressBounds
