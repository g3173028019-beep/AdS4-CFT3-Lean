import AdS4CFT3.TwistedFlavorPhysical
/-! # Exact two-shape representation of the genus-three handle
At zero baryonic mass the two independent splitting directions enter
the real finite chiral factors, BAE and logarithmic Jacobian through
A=cosh(a)-1 and B=cosh(b)-1. The unrestricted matrix is not silently
substituted for the ordinary matrix off shell; the equality below uses
the actual Bethe equation. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
open Complex Finset Filter Abelian
open scoped Topology Matrix
def splitY (a b:ℂ):Four:=fug (raw 0 a b)
def gap (a:ℂ):ℂ:=Complex.cosh a-1
theorem split_components (a b:ℂ):
    splitY a b 0=I*Complex.exp a ∧ splitY a b 1=I*Complex.exp (-a) ∧ splitY a b 2=I*Complex.exp b ∧ splitY a b 3=I*Complex.exp (-b):=by
  simp [splitY,fug,raw,fourth]
theorem split_invariants (a b:ℂ):
    splitY a b 0+splitY a b 1=2*I*(1+gap a) ∧ splitY a b 2+splitY a b 3=2*I*(1+gap b) ∧
    splitY a b 0*splitY a b 1= -1 ∧ splitY a b 2*splitY a b 3= -1:=by
  obtain ⟨x,y,z,w⟩:=split_components a b
  have p(q:ℂ):(I*Complex.exp q)*(I*Complex.exp (-q))= -1:=by
    rw [show (I*Complex.exp q)*(I*Complex.exp (-q))=I^2*(Complex.exp q*Complex.exp (-q)) by ring,←Complex.exp_add];simp [Complex.I_sq]
  rw [x,y,z,w,p,p];unfold gap Complex.cosh;exact ⟨by ring,by ring,rfl,rfl⟩
def sD (A r:ℂ):ℂ:= (I-r)^2-2*I*r*A
def sN (B r:ℂ):ℂ:= (1-I*r)^2-2*I*r*B
def sDp (A r:ℂ):ℂ:= -2*(I-r)-2*I*A
def sNp (B r:ℂ):ℂ:= -2*I*(1-I*r)-2*I*B
def sScore (A B r:ℂ):ℂ:=r*(sNp B r/sN B r-sDp A r/sD A r)
def sMatter (A B x y:ℂ):ℂ:=((y-I*x)^2-2*I*x*y*A)*((x-I*y)^2-2*I*x*y*B)
def sG {N:ℕ}(A B:ℂ)(z:Point N)(i j:Fin N):ℂ:=sScore A B (z (high j)/z (low i))
def sHandle {N:ℕ}(k:ℕ)(A B:ℂ)(z:Point N):ℂ:=(-1:ℂ)^(N^2)*(jMatrix k (sG A B z)).det^2*
  (∏i,∏j,sMatter A B (z (low i)) (z (high j)))/(denominator z)^2
private theorem quadratic (x y v h:ℂ):(x-v*y)*(x-h*y)=x^2-(v+h)*x*y+(v*h)*y^2:=by ring
theorem shape_den_num (a b r:ℂ):denom (splitY a b) r=sD (gap a) r ∧ numer (splitY a b) r=sN (gap b) r:=by
  obtain ⟨u,v,h,k⟩:=split_invariants a b
  constructor
  · unfold denom sD
    rw [show (splitY a b 0-r)*(splitY a b 1-r)=r^2-(splitY a b 0+splitY a b 1)*r+splitY a b 0*splitY a b 1 by ring,u,h]
    linear_combination -Complex.I_sq
  · unfold numer sN;rw [quadratic,v,k];linear_combination -(r^2)*Complex.I_sq
theorem shape_matter {N:ℕ}(a b:ℂ)(z:Point N)(i j:Fin N):
    fourMatter (splitY a b) z i j=sMatter (gap a) (gap b) (z (low i)) (z (high j)):=by
  let x:=z (low i);let y:=z (high j)
  obtain ⟨u,v,h,k⟩:=split_invariants a b
  change (y-splitY a b 0*x)*(y-splitY a b 1*x)*(x-splitY a b 2*y)*(x-splitY a b 3*y)=_
  rw [mul_assoc ((y-_)*(y-_)),quadratic,quadratic,u,h,v,k];unfold sMatter
  change _=((y-I*x)^2-2*I*x*y*gap a)*((x-I*y)^2-2*I*x*y*gap b)
  congr 1 <;>first | linear_combination -(x^2)*Complex.I_sq | linear_combination -(y^2)*Complex.I_sq
private theorem prime_groups {Y:Four}{r:ℂ}(R:reg Y r):
    logPrime Y r=(-(Y 2+Y 3)+2*(Y 2*Y 3)*r)/numer Y r-(-(Y 0+Y 1)+2*r)/denom Y r:=by
  have n₂:=left_ne_zero_of_mul R.1;have n₃:=right_ne_zero_of_mul R.1
  have n₀:=left_ne_zero_of_mul R.2;have n₁:=right_ne_zero_of_mul R.2
  unfold logPrime numer denom
  rw [add_assoc,div_sub_div _ _ n₂ n₃,div_add_div _ _ n₀ n₁]
  rw [show ∀a b:ℂ,a-b=a+(-b) by intros;ring]
  congr 1
  · congr 1;ring
theorem shape_score {a b r:ℂ}(R:reg (splitY a b) r):score (splitY a b) r=sScore (gap a) (gap b) r:=by
  obtain ⟨u,v,h,k⟩:=split_invariants a b
  obtain ⟨d,n⟩:=shape_den_num a b r
  unfold score sScore;rw [prime_groups R,u,v,k,d,n]
  have x:-(2*I*(1+gap b))+2*(-1)*r=sNp (gap b) r:=by unfold sNp;linear_combination -(2*r)*Complex.I_sq
  have y:-(2*I*(1+gap a))+2*r=sDp (gap a) r:=by unfold sDp;ring
  rw [x,y]
theorem true_shape_handle {N k:ℕ}{a b:ℂ}{z:Point N}(R:regularFour (splitY a b) z)(sol:∀u,rows k (raw 0 a b) z u=1):
    fourHandle k 1 (splitY a b) z=sHandle k (gap a) (gap b) z:=by
  have F:fourRows k 1 (splitY a b) z=(fun _=>1):=(fourRows_chart k _ _).trans (funext sol)
  have G:pairScore (splitY a b) z=sG (gap a) (gap b) z:=by funext i j;exact shape_score (R i j)
  have J:ordinaryFour k 1 (splitY a b) z=jMatrix k (sG (gap a) (gap b) z):=by unfold ordinaryFour;rw [F,Matrix.diagonal_one,Matrix.one_mul,G]
  unfold fourHandle sHandle;rw [J];simp_rw [shape_matter]
#print axioms true_shape_handle
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
