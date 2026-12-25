import AdS4CFT3.M2AllRankProtectedStressFourSpinorBoxes
/-!
# True finite-rank arbitrary-spinor four-site integrated readout

The same actual positive vacuum-normalized Cartan integral
now transports the original box coefficients for all four
spinors, not merely the identical-index or extremal mass
probes. The relative expression uses the actual unit-block
center removal and true traceless moment. Its two constants
are exactly the newly determined relative G,A.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open Finset Oscillatory M2AllRankOrdered M2FIRankTwo.Ordered MeasureTheory
open M2AllRankTraceGram
noncomputable section
variable {N:ℕ}

theorem normalized_add_pair {f g:Vec N→ℂ} (F:Tame f) (H:Tame g):
    normalized 0 (fun x=>f x+g x)=normalized 0 f+normalized 0 g:=by
  unfold normalized unnormalized
  simp_rw [mul_add]
  rw [integral_add (absolute_convergence 0 F) (absolute_convergence 0 H)]
  ring

theorem real_pair_integrated (a b:ℂ) {f g:Vec N→ℝ}
    (F:Tame (fun x=>(f x:ℂ))) (H:Tame (fun x=>(g x:ℂ))):
    normalized 0 (fun x=>a*(f x:ℂ)+b*(g x:ℂ))=
      a*(average f:ℂ)+b*(average g:ℂ):=by
  rw [normalized_add_pair ((tame_const a).mul F) ((tame_const b).mul H),
    factored_readout, factored_readout,normalized_zero_real,normalized_zero_real]
  rfl

def fullBoxReadout (N:ℕ) (y:Fin 4→Spinor):ℂ:=
    normalized 0 (fun x:Vec N=>fourPointSewings x y)

theorem full_box_readout (N:ℕ) (y:Fin 4→Spinor):
    fullBoxReadout N y=(A N:ℂ)/2*traceFlavor y+4*(G N:ℂ)*crossA y*crossC y:=by
  have E:(fun x:Vec N=>fourPointSewings x y)=
    (fun x=>(traceFlavor y/2)*(extremalMoment x 2:ℂ)+
      (4*crossA y*crossC y)*(quadraticWick x:ℂ)):=by
    funext x
    rw [full_box_grouped_modes]
    ring
  unfold fullBoxReadout
  rw [E,real_pair_integrated _ _ (fourth_tame N) (quadratic_tame N),←A_actual,←G_actual]
  ring

theorem relative_first_tame (i:Fin N):
    Tame (fun x:Vec N=>(relativeMoment x i 1:ℂ)):=by
  have T:=affine_tame (quadratic_tame N) 1 (-1/2)
  convert T using 1
  funext x
  rw [relative_first]
  push_cast
  ring

theorem relative_second_tame (i:Fin N):
    Tame (fun x:Vec N=>(relativeMoment x i 2:ℂ)):=by
  have T:=(fourth_tame N).add (affine_tame (quadratic_tame N) (-2) (-1/2))
  convert T using 1
  funext x
  rw [relative_second_subtraction]
  push_cast
  ring

def relativeBoxReadout (i:Fin N) (y:Fin 4→Spinor):ℂ:=
    normalized 0 (fun x:Vec N=>relativeFourPointSewings x i y)

theorem relative_box_readout (i:Fin N) (y:Fin 4→Spinor):
    relativeBoxReadout i y=(relativeA N:ℂ)/2*traceFlavor y+
      4*(relativeG N:ℂ)*crossA y*crossC y:=by
  have E:(fun x:Vec N=>relativeFourPointSewings x i y)=
    (fun x=>(traceFlavor y/2)*(relativeMoment x i 2:ℂ)+
      (4*crossA y*crossC y)*(relativeMoment x i 1:ℂ)):=by
    funext x
    rw [relative_box_grouped_modes]
    ring
  unfold relativeBoxReadout
  rw [E,real_pair_integrated _ _ (relative_second_tame i) (relative_first_tame i),
    relative_A_actual i,relative_G_actual i]
  ring

end
end AdS4CFT3.M2AllRankProtectedStressBounds
