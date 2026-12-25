import AdS4CFT3.M2AllRankOrderedStressBox
import AdS4CFT3.M2AllRankQuarticMeasureControl
/-! # Thermal four-site color response in the original finite-rank FI integral
The quartic trace of 1d Wick cycles is not the square of an integrated
two-point function. Both independent tensor structures are determined
by the second and fourth derivatives of a single *unnormalized*
determinantal partition with an independently chosen fixed FI source.
Only after the integration is the physical vacuum partition divided out. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankOrdered
open Finset Oscillatory MassGas M2FIRankTwo.Ordered
variable {N:ℕ}

def massH2 (N:ℕ)(ζ:ℝ):ℂ:=deriv (deriv (shiftedPartition N ζ)) 0
def massH4 (N:ℕ)(ζ:ℝ):ℂ:=deriv (deriv (deriv (deriv (shiftedPartition N ζ)))) 0

theorem unnormalized_linear_pair (ζ:ℝ)(a b:ℂ){F G:Vec N→ℂ}(f:Tame F)(g:Tame G):
    unnormalized ζ (fun x=>a*F x+b*G x)=a*unnormalized ζ F+b*unnormalized ζ G:=by
  rw [integrated_addition ζ (fun x=>a*F x) (fun x=>b*G x) ((tame_const a).mul f) ((tame_const b).mul g),
    unnormalized_weighted,unnormalized_weighted]

theorem two_point_four_point_inputs (ζ:ℝ):massH2 N ζ=unnormalized ζ (fun x:Vec N=>(maskSecond 0 x:ℂ)) ∧
    massH4 N ζ=unnormalized ζ (fun x:Vec N=>(maskFourth 0 x:ℂ)):=by
  exact ⟨(second_shift_response ζ 0).deriv,(fourth_shift_response ζ 0).deriv⟩

theorem fourth_response_unnormalized (ζ:ℝ)(y:Fin 4→Spinor):
    unnormalized ζ (fun x:Vec N=>fourPointSewings x y)=
      (massH4 N ζ-4*massH2 N ζ)/12*traceFlavor y-2*massH2 N ζ*crossA y*crossC y:=by
  let a:=traceFlavor y/12
  let b:= -(traceFlavor y/3)-2*crossA y*crossC y
  have eq(x:Vec N):fourPointSewings x y=a*(maskFourth 0 x:ℂ)+b*(maskSecond 0 x:ℂ):=by
    rw [box_from_microscopic_source];unfold a b;ring
  rw [funext eq,unnormalized_linear_pair ζ a b (clock_fourth.toTame 0) (clock_second.toTame 0),
    ←(two_point_four_point_inputs ζ).2,←(two_point_four_point_inputs ζ).1]
  unfold a b;ring

theorem fourth_response_normalized (ζ:ℝ)(y:Fin 4→Spinor):
    normalized ζ (fun x:Vec N=>fourPointSewings x y)=
      ((massH4 N ζ-4*massH2 N ζ)/(12*partition 1 N (2*ζ)))*traceFlavor y-
      2*massH2 N ζ/(partition 1 N (2*ζ))*crossA y*crossC y:=by
  rw [normalized,fourth_response_unnormalized];simp only [div_eq_mul_inv,mul_inv_rev];ring

/-- Slicing onto the grouped extremal flavor channel kills the second
tensor structure and measures the genuinely new fourth-order response. -/
def separatedDoublet:Fin 4→Spinor:=![(1,0),(1,0),(0,1),(0,1)]
theorem extremal_order_four (ζ:ℝ):
    unnormalized ζ (fun x:Vec N=>fourPointSewings x separatedDoublet)=
      (massH4 N ζ-4*massH2 N ζ)/6:=by
  rw [fourth_response_unnormalized]
  norm_num [separatedDoublet,traceFlavor,crossA,crossB,crossC,eps,flavor] <;>ring

/-- Crossing the two middle ordered sites preserves the symmetric tensor
and changes only the protected second-response channel in these units. -/
def alternatingDoublet:Fin 4→Spinor:=![(1,0),(0,1),(1,0),(0,1)]
theorem crossed_order_four (ζ:ℝ):
    unnormalized ζ (fun x:Vec N=>fourPointSewings x alternatingDoublet)-
      unnormalized ζ (fun x:Vec N=>fourPointSewings x separatedDoublet)=2*massH2 N ζ:=by
  rw [fourth_response_unnormalized,extremal_order_four]
  norm_num [alternatingDoublet,traceFlavor,crossA,crossB,crossC,eps,flavor] <;>ring

#print axioms fourth_response_normalized
#print axioms crossed_order_four
end AdS4CFT3.M2AllRankOrdered
