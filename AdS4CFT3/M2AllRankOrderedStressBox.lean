import AdS4CFT3.M2AllRankMirrorQuarticJet
import AdS4CFT3.M2AllRankLocalizedOrdered
/-! # The finite-rank four-point color box with arbitrary ordered polarizations
There are three unoriented four-cycles. One goes forward three times,
the other two go forward twice. The Kronecker deltas along the cycle
force a common ordered pair of colors; reverse that pair to remove odd
thermal moments. The Pluecker relation then reduces all three flavor
tensors to the second and fourth genuine mass-displacement jets.
No step assumes a planar trace or factorizes a square of a pair sum
after integration. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankOrdered
open Finset Real Oscillatory M2FIRankTwo.Ordered
open M2FIRankTwo (sech hyperbolic_unit)
variable {N:ℕ}
abbrev BoxColor (N:ℕ):=Prod (Fin N) (Fin N)
def eps (y:Fin 4→Spinor)(i j:Fin 4):ℂ:=flavor (y i) (y j)
def crossA (y:Fin 4→Spinor):ℂ:=eps y 0 1*eps y 2 3
def crossB (y:Fin 4→Spinor):ℂ:=eps y 0 2*eps y 1 3
def crossC (y:Fin 4→Spinor):ℂ:=eps y 0 3*eps y 1 2
def traceFlavor (y:Fin 4→Spinor):ℂ:=crossA y^2+crossB y^2+crossC y^2

theorem flavor_pluecker (y:Fin 4→Spinor):crossA y+crossC y=crossB y:=by
  unfold crossA crossB crossC eps flavor;ring

def orderA:Fin 4→Fin 4:=![0,1,2,3]
def orderB:Fin 4→Fin 4:=![0,1,3,2]
def orderC:Fin 4→Fin 4:=![0,2,1,3]

def boxEdges (x:Vec N)(y:Fin 4→Spinor)(o:Fin 4→Fin 4)(p:BoxColor N):ℂ:=
  kernel x y (o 0) (o 1) p.1 p.2*kernel x y (o 1) (o 2) p.1 p.2*
  kernel x y (o 2) (o 3) p.1 p.2*kernel x y (o 3) (o 0) p.1 p.2

def sAt (x:Vec N)(p:BoxColor N):ℝ:=sech (pairGap x p)^2

theorem individual_rings (x:Vec N)(y:Fin 4→Spinor)(p:BoxColor N):
    16*boxEdges x y orderA p=(crossA y*crossC y)*((sAt x p*forward x p.1 p.2^2:ℝ):ℂ) ∧
    16*boxEdges x y orderB p=(crossA y*crossB y)*((sAt x p^2:ℝ):ℂ) ∧
    16*boxEdges x y orderC p=(crossB y*crossC y)*((sAt x p^2:ℝ):ℂ):=by
  have e:sAt x p=forward x p.1 p.2*forward x p.2 p.1:=(balanced_contact x p.1 p.2).symm
  rw [e];push_cast
  constructor
  · norm_num [boxEdges,orderA,orderB,orderC,kernel,crossA,crossB,crossC,eps,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;>ring
  constructor <;>norm_num [boxEdges,orderA,orderB,orderC,kernel,crossA,crossB,crossC,eps,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;>ring

theorem local_box_reversal (x:Vec N)(p:BoxColor N):
    sAt x p*forward x p.1 p.2^2+sAt x p.swap*forward x p.2 p.1^2=
      4*sAt x p-2*sAt x p^2:=by
  have e:=hyperbolic_unit (pairGap x p)
  have rev:sAt x p.swap=sAt x p:=by simp only [sAt,reverse_gap,M2FIRankTwo.sech,Real.cosh_neg]
  have pf:forward x p.1 p.2=1+tanh (pairGap x p):=rfl
  have pb:forward x p.2 p.1=1-tanh (pairGap x p):=by
    change 1+tanh (pairGap x p.swap)=_;rw [reverse_gap,tanh_neg];ring
  rw [rev,pf,pb];unfold sAt;linear_combination 2*sech (pairGap x p)^2*e

theorem slow_ring (x:Vec N):(∑p:BoxColor N,sAt x p*forward x p.1 p.2^2)=
    2*sechSum 0 x-quarticContact 0 x:=by
  let f(p:BoxColor N):ℝ:=sAt x p*forward x p.1 p.2^2
  have e:=Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) f
  change (∑p:BoxColor N,f p.swap)=∑p:BoxColor N,f p at e
  have term(p:BoxColor N):f p+f p.swap=4*sAt x p-2*sAt x p^2:=local_box_reversal x p
  have eq:(∑p:BoxColor N,(f p+f p.swap))=4*sechSum 0 x-2*quarticContact 0 x:=by
    simp only [term,Finset.sum_sub_distrib,←Finset.mul_sum,sechSum,
      quarticContact,sAt,add_zero,←pow_mul] <;>norm_num
  rw [Finset.sum_add_distrib,e] at eq;change (∑p:BoxColor N,f p)=_;linarith

theorem fast_ring (x:Vec N):(∑p:BoxColor N,sAt x p^2)=quarticContact 0 x:=by
  simp only [sAt,←pow_mul,quarticContact,add_zero] <;>norm_num

/-- Each connected cycle admits two choices of outgoing slot at each of
four vertices, giving 16. Both parallel-edge pairings are retained in
each disconnected two-point factor quadraticWick. -/
def connectedBoxes (x:Vec N)(y:Fin 4→Spinor):ℂ:=
  ∑p:BoxColor N,(16*boxEdges x y orderA p+16*boxEdges x y orderB p+16*boxEdges x y orderC p)
def disconnectedBoxes (x:Vec N)(y:Fin 4→Spinor):ℂ:=(quadraticWick x:ℂ)^2*traceFlavor y
def fourPointSewings (x:Vec N)(y:Fin 4→Spinor):ℂ:=disconnectedBoxes x y+connectedBoxes x y

theorem connected_rows (x:Vec N)(y:Fin 4→Spinor):connectedBoxes x y=
    crossA y*crossC y*((2*sechSum 0 x-quarticContact 0 x:ℝ):ℂ)+
    (crossA y*crossB y+crossB y*crossC y)*(quarticContact 0 x:ℂ):=by
  unfold connectedBoxes
  simp only [fun p:BoxColor N=>(individual_rings x y p).1,
    fun p:BoxColor N=>(individual_rings x y p).2.1,fun p:BoxColor N=>(individual_rings x y p).2.2,
    sum_add_distrib,←Finset.mul_sum,←Complex.ofReal_sum,slow_ring,fast_ring]
  ring

theorem norm_from_rows (x:Vec N):2*quadraticWick x=sechSum 0 x:=by
  simp only [quadratic_integrand,sechSum,add_zero];ring

theorem full_box_modes (x:Vec N)(y:Fin 4→Spinor):fourPointSewings x y=
    ((sechSum 0 x:ℂ)^2/4+(quarticContact 0 x:ℂ)/2)*traceFlavor y+
      2*(sechSum 0 x:ℂ)*crossA y*crossC y:=by
  rw [fourPointSewings,disconnectedBoxes,connected_rows]
  rw [←flavor_pluecker,traceFlavor,←flavor_pluecker]
  have e:2*(quadraticWick x:ℂ)=(sechSum 0 x:ℂ):=by exact_mod_cast norm_from_rows x
  push_cast;rw [←e];ring

theorem box_from_microscopic_source (x:Vec N)(y:Fin 4→Spinor):fourPointSewings x y=
    (((maskFourth 0 x:ℂ)-4*(maskSecond 0 x:ℂ))/12)*traceFlavor y-
    2*(maskSecond 0 x:ℂ)*crossA y*crossC y:=by
  rw [full_box_modes,(centered_fourth_mass_jet x).2,(genuine_Hessian_equals_Wick x).2]
  push_cast
  have e:2*(quadraticWick x:ℂ)=(sechSum 0 x:ℂ):=by exact_mod_cast norm_from_rows x
  rw [←e];ring

#print axioms individual_rings
#print axioms box_from_microscopic_source
end AdS4CFT3.M2AllRankOrdered
