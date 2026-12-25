import AdS4CFT3.M2AllRankPhysicalQuadratic
import AdS4CFT3.M2AllRankLocalizedOrdered
/-! # Genuine finite-rank nonextremal three-site stress sewing
A two-slot trace at every one of three sites has one edge to each
other site and eight labeled choices of the clockwise slot. Following
each reversed matrix edge forces the same ordered pair of colors all
the way round the triangle. Its final (backward-time) edge carries the
opposite hyperbolic slope. Summing both color orientations cancels the
odd term and leaves exactly the two-point sech² weight. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankOrdered
open Finset Oscillatory M2FIRankTwo.Ordered
open M2FIRankTwo (sech)
variable {N:ℕ}
abbrev TriangleColor (N:ℕ):=Prod (Fin N) (Fin N)
abbrev TriangleChoice:=Fin 3→Bool

def chooseOrientation (b:Bool):TriangleColor N≃TriangleColor N:=
  if b then Equiv.prodComm _ _ else Equiv.refl _

/-- p,q label outgoing slots at adjacent vertices. The incoming slot
there is q.swap, hence reversing matrix indices means p=q. -/
def stitch (x:Vec N)(y:Fin 3→Spinor)(s t:Fin 3)(p q:TriangleColor N):ℂ:=
  if p=q then kernel x y s t p.1 p.2 else 0

def triangleTerm (x:Vec N)(y:Fin 3→Spinor)(p q r:TriangleColor N):ℂ:=
  stitch x y 0 1 p q*stitch x y 1 2 q r*stitch x y 2 0 r p

def triangleFor (x:Vec N)(y:Fin 3→Spinor)(w:TriangleChoice):ℂ:=
  ∑p:TriangleColor N,∑q:TriangleColor N,∑r:TriangleColor N,
    triangleTerm x y (chooseOrientation (w 0) p) (chooseOrientation (w 1) q) (chooseOrientation (w 2) r)
def trueTriangle (x:Vec N)(y:Fin 3→Spinor):ℂ:=∑w:TriangleChoice,triangleFor x y w

theorem individual_cycle (x:Vec N)(y:Fin 3→Spinor)(w:TriangleChoice):
    triangleFor x y w=∑p:TriangleColor N,
      kernel x y 0 1 p.1 p.2*kernel x y 1 2 p.1 p.2*kernel x y 2 0 p.1 p.2:=by
  unfold triangleFor
  have inner(p q:TriangleColor N):(∑r:TriangleColor N,triangleTerm x y p q (chooseOrientation (w 2) r))=
      ∑r:TriangleColor N,triangleTerm x y p q r:=Equiv.sum_comp _ _
  simp only [inner]
  rw [Equiv.sum_comp (chooseOrientation (w 0)) (fun p=>∑q:TriangleColor N,∑r:TriangleColor N,
    triangleTerm x y p (chooseOrientation (w 1) q) r)]
  apply sum_congr rfl;intro p _
  rw [Equiv.sum_comp (chooseOrientation (w 1)) (fun q=>∑r:TriangleColor N,triangleTerm x y p q r)]
  rw [sum_eq_single p]
  · rw [sum_eq_single p]
    · simp [triangleTerm,stitch]
    · intro r _ ne;simp [triangleTerm,stitch,ne]
    · simp
  · intro q _ ne;apply sum_eq_zero;intro r _;simp [triangleTerm,stitch,Ne.symm ne]
  · simp

def triangleFlavor (y:Fin 3→Spinor):ℂ:=
  flavor (y 0) (y 1)*flavor (y 1) (y 2)*flavor (y 0) (y 2)

theorem clockwise_density (x:Vec N)(y:Fin 3→Spinor)(p:TriangleColor N):
    kernel x y 0 1 p.1 p.2*kernel x y 1 2 p.1 p.2*kernel x y 2 0 p.1 p.2=
    (triangleFlavor y/8)*((sech (pairGap x p)^2*forward x p.1 p.2:ℝ):ℂ):=by
  have e:sech (pairGap x p)^2=forward x p.1 p.2*forward x p.2 p.1:=(balanced_contact x p.1 p.2).symm
  rw [e];push_cast
  norm_num [kernel,triangleFlavor,show (0:Fin 3) < 1 from by decide,show (1:Fin 3) < 2 from by decide,
    show (0:Fin 3) < 2 from by decide] <;>ring

theorem odd_thermal_row_cancels (x:Vec N):
    ∑p:TriangleColor N,sech (pairGap x p)^2*Real.tanh (pairGap x p)=0:=by
  let h(p:TriangleColor N):ℝ:=sech (pairGap x p)^2*Real.tanh (pairGap x p)
  have rev(p:TriangleColor N):h p.swap= -h p:=by
    dsimp only [h];rw [reverse_gap];simp [M2FIRankTwo.sech]
  have e:=Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) h
  change (∑p:TriangleColor N,h p.swap)=∑p:TriangleColor N,h p at e
  simp only [rev,sum_neg_distrib] at e
  change (∑p:TriangleColor N,h p)=0;linarith

theorem three_point_matches_norm (x:Vec N)(y:Fin 3→Spinor):
    trueTriangle x y=2*triangleFlavor y*(quadraticWick x:ℂ):=by
  have f(p:TriangleColor N):sech (pairGap x p)^2*forward x p.1 p.2=
      sech (pairGap x p)^2+sech (pairGap x p)^2*Real.tanh (pairGap x p):=by
    unfold forward pairGap;ring
  have e:(∑p:TriangleColor N,sech (pairGap x p)^2*forward x p.1 p.2)=
      ∑p:TriangleColor N,sech (pairGap x p)^2:=by simp_rw [f,sum_add_distrib,odd_thermal_row_cancels,add_zero]
  unfold trueTriangle;simp only [individual_cycle,clockwise_density,←Finset.mul_sum,←Complex.ofReal_sum,e,
    Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,
    quadratic_integrand,Complex.ofReal_div,Complex.ofReal_ofNat]
  norm_num;ring

theorem actual_stress_triangle (ζ:ℝ)(y:Fin 3→Spinor):
    normalized ζ (fun x:Vec N=>trueTriangle x y)=2*triangleFlavor y*
      normalized ζ (fun x:Vec N=>(quadraticWick x:ℂ)):=by
  rw [show (fun x:Vec N=>trueTriangle x y)=(fun x:Vec N=>2*triangleFlavor y*(quadraticWick x:ℂ)) from
    funext (fun x=>three_point_matches_norm x y)]
  exact factored_readout ζ _ _

#print axioms individual_cycle
#print axioms actual_stress_triangle
end AdS4CFT3.M2AllRankOrdered
