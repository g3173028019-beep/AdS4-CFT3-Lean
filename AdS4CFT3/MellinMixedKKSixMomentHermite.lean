import AdS4CFT3.MellinMixedKKPositiveEdgeData
/-!
# Six angular edge coefficients and the two Hermite resolvent certificates

The mixed eleven-dimensional cut is a Stieltjes transform with angular
coordinate u in [1/2,1]. This constructs a three-node Gaussian lower
candidate and an endpoint-constrained four-node Lobatto upper candidate
from the moments through order five. Their pointwise remainder
polynomials have opposite signs on the physical angular interval.
No moment of order six is substituted. The finite CFT fifth datum is
separate from this algebra and must be proven independently.
-/
namespace AdS4CFT3.MellinMixedKKSixMomentHermite
open Finset Real
noncomputable section

inductive Side where | gauss | lobatto deriving DecidableEq
def moments:ℕ→ℝ|0=>1|1=>2/3|2=>7/15|3=>12/35|4=>83/315|5=>146/693|_=>0
def w : Side→ℕ→ℝ
  | .gauss,0=> 6724
  | .gauss,1=> -58548
  | .gauss,2=> 210105
  | .gauss,3=> -397740
  | .gauss,4=> 418950
  | .gauss,5=> -232848
  | .gauss,6=> 53361
  | .lobatto,0=> 289
  | .lobatto,1=> -2499
  | .lobatto,2=> 8900
  | .lobatto,3=> -16710
  | .lobatto,4=> 17445
  | .lobatto,5=> -9603
  | .lobatto,6=> 2178
  | _,_=>0

def poly (s:Side) (u:ℝ):ℝ:=∑k∈range 7,w s k*u^k
def reverse (s:Side) (z:ℝ):ℝ:=∑k∈range 7,w s k*z^(6-k)
def cut (s:Side) (z u:ℝ):ℝ:=∑k∈range 7,w s k*z^(6-k)*∑j∈range k,z^j*u^j
def response (s:Side) (z:ℝ):ℝ:=∑k∈range 7,w s k*z^(6-k)*∑j∈range k,z^j*moments j

def gauss (u:ℝ):ℝ:=231*u^3-504*u^2+357*u-82
def lobatto (u:ℝ):ℝ:=33*u^2-48*u+17

theorem signed_gauss (u:ℝ):poly .gauss u=gauss u^2 :=by norm_num [poly,w,gauss,sum_range_succ];ring
theorem signed_lobatto (u:ℝ):poly .lobatto u=(2*u-1)*(u-1)*lobatto u^2 :=by
  norm_num [poly,w,lobatto,sum_range_succ];ring

theorem gauss_positive (u:ℝ):0≤poly .gauss u:=by rw [signed_gauss];positivity
theorem lobatto_negative {u:ℝ} (lo:1/2≤u) (hi:u≤1):poly .lobatto u≤0:=by
  rw [signed_lobatto];exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hi)) (sq_nonneg _)

/-- The full denominator times the resolvent, minus its observable
polynomial part, has precisely this signed remainder. -/
theorem hermite (s:Side) (z u:ℝ):
    cut s z u*(1-z*u)=reverse s z-z^6*poly s u := by
  unfold cut reverse poly
  rw [sum_mul,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro k hk
  have hk':k≤6:=by have:=mem_range.mp hk;omega
  have P:z^(6-k)*z^k=z^6:=by rw [←pow_add,Nat.sub_add_cancel hk']
  have G:(∑j∈range k,z^j*u^j)*(1-z*u)=1-(z*u)^k:=by
    simp only [←mul_pow]
    linear_combination -geom_sum_mul (z*u) k
  rw [mul_assoc,G,mul_pow]
  linear_combination -w s k*u^k*P

def gDen (x:ℝ):ℝ:=82*x^3+111*x^2+36*x+2
def gNum (x:ℝ):ℝ:=7*(92*x^2+66*x+7)
def lDen (x:ℝ):ℝ:=17*x^2+14*x+2
def lNum (x:ℝ):ℝ:=2804*x^3+3327*x^2+789*x+10

def lower (x:ℝ):ℝ:=gNum x/(5*gDen x)
def upper (x:ℝ):ℝ:=lNum x/(105*x*(x+1)*lDen x)
def gap (x:ℝ):ℝ:=4*(1-x)^6/(21*x*(x+1)*lDen x*gDen x)

theorem gden_pos {x:ℝ} (hx:0≤x):0<gDen x:=by unfold gDen;positivity
theorem lden_pos {x:ℝ} (hx:0≤x):0<lDen x:=by unfold lDen;positivity

theorem reverse_gauss (x:ℝ):reverse .gauss (1-x)=gDen x^2 :=by
  norm_num [reverse,gDen,w,sum_range_succ];ring

theorem reverse_lobatto (x:ℝ):reverse .lobatto (1-x)=x*(x+1)*lDen x^2 :=by
  norm_num [reverse,lDen,w,sum_range_succ];ring

theorem rule_gauss (x:ℝ):response .gauss (1-x)=gNum x*gDen x/5 :=by
  norm_num [response,gDen,gNum,w,moments,sum_range_succ];ring

theorem rule_lobatto (x:ℝ):response .lobatto (1-x)=lNum x*lDen x/105 :=by
  norm_num [response,lDen,lNum,w,moments,sum_range_succ];ring

theorem lower_recovered {x:ℝ} (hx:0≤x):
    response .gauss (1-x)/reverse .gauss (1-x)=lower x :=by
  rw [rule_gauss,reverse_gauss];unfold lower
  field_simp [(gden_pos hx).ne']

theorem upper_recovered {x:ℝ} (hx:0<x):
    response .lobatto (1-x)/reverse .lobatto (1-x)=upper x :=by
  rw [rule_lobatto,reverse_lobatto];unfold upper
  field_simp [(lden_pos hx.le).ne',hx.ne',show x+1≠0 by positivity]

theorem exact_gap {x:ℝ} (hx:0<x):upper x-lower x=gap x :=by
  unfold upper lower gap
  field_simp [(lden_pos hx.le).ne',(gden_pos hx.le).ne',hx.ne',show x+1≠0 by positivity]
  unfold lNum gNum lDen gDen;ring

#print axioms hermite
#print axioms exact_gap
end
end AdS4CFT3.MellinMixedKKSixMomentHermite
