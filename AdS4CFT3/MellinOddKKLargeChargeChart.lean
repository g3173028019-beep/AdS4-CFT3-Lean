import AdS4CFT3.MellinOddKKFourthTriangle
import Mathlib.Analysis.Calculus.Deriv.Slope
/-!
# Large external-charge germ of the mixed 22pp primary table

For radial level q and even physical spin J=2l, divide by the leading
p^q (16^l / binom(4l,2l))/q!. The fifteen explicit formulas through
q+l=4 then have unit constant term in u=1/p. The radically different
Mack/descendant expressions share one first slope:
q(q−1)/2 − 2l − q/[2(4l+3)]. The last summand couples the radial
excitation to the physical angular momentum. These are fixed-label
large-KK-charge statements, not an expansion uniform in level or spin.
-/
namespace AdS4CFT3.MellinOddKKLargeChargeChart
open Real Filter
open scoped Topology
noncomputable section

structure Row where
  up:List ℚ
  down:List ℚ
  tail:List ℚ

/-- Monic factors 1+a u, numerator then denominator, followed by the
coefficients of the nontrivial factor 1+c₁u+c₂u²+… . -/
def row:ℕ→ℕ→Row
  | 0,l=>⟨(List.range (2*l)).map (fun i=>2*(i:ℚ)),
      (List.range (2*l)).map (fun i=>2*(i:ℚ)+1),[]⟩
  | 1,0=>⟨[-1,2,10/3],[1,7/2],[]⟩
  | 1,1=>⟨[-1,2,2,4,38/7],[1,3,5,11/2],[]⟩
  | 1,2=>⟨[-1,2,2,4,6,8,82/11],[1,3,5,7,9,15/2],[]⟩
  | 1,3=>⟨[-1,2,2,4,6,8,10,12,142/15],[1,3,5,7,9,11,13,19/2],[]⟩
  | 2,0=>⟨[-1,2,14/3],[3,9/2,11/2],[8,72/5]⟩
  | 2,1=>⟨[-1,2,4,6],[3,5,7,13/2,15/2],[118/7,624/7,992/7]⟩
  | 2,2=>⟨[-1,2,4,6,8,10],[3,5,7,9,11,17/2,19/2],[2990/143,19096/143,34096/143]⟩
  | 3,0=>⟨[-1,2,4],[5,11/2,13/2,15/2],[770/35,6132/35,20680/35,24352/35]⟩
  | 3,1=>⟨[-1,2,4,6,8],[5,7,9,15/2,17/2,19/2],[2178/77,22132/77,93688/77,132960/77]⟩
  | 4,0=>⟨[-1,2,4,22/3],[7,13/2,15/2,17/2,19/2],
        [1120/35,13804/35,81264/35,226112/35,234240/35]⟩
  | _,_=>⟨[],[],[]⟩

def lin:List ℚ→ℝ→ℝ
  | [],_=>1
  | a::t,u=>(1+(a:ℝ)*u)*lin t u

def polynomial:List ℚ→ℝ→ℝ
  | [],_=>0
  | a::t,u=>(a:ℝ)+u*polynomial t u

def profile (R:Row) (u:ℝ):ℝ:=lin R.up u*(1+u*polynomial R.tail u)/lin R.down u
def slope₁ (R:Row):ℚ:=R.up.sum-R.down.sum+R.tail.headD 0
def weight (q l:ℕ):ℝ:=16^l/((4*l).choose (2*l):ℝ)/(q.factorial:ℝ)
def B (q l:ℕ):ℝ:=(q:ℝ)*(q-1)/2-2*l-q/(2*(4*(l:ℝ)+3))

@[simp] theorem lin_zero (s:List ℚ):lin s 0=1:=by induction s <;> simp_all [lin]
@[simp] theorem poly_zero (s:List ℚ):polynomial s 0=(s.headD 0:ℝ):=by cases s <;> simp [polynomial]
@[simp] theorem value_zero (R:Row):profile R 0=1:=by simp [profile]

theorem lin_jet (s:List ℚ):HasDerivAt (lin s) (s.sum:ℝ) 0 := by
  induction s with
  | nil=>simpa only [lin,List.sum_nil,Rat.cast_zero] using hasDerivAt_const (0:ℝ) (1:ℝ)
  | cons a s ih=>
    have p:HasDerivAt (fun u:ℝ=>1+(a:ℝ)*u) (a:ℝ) 0:=by
      simpa using (((hasDerivAt_id (0:ℝ)).const_mul (a:ℝ)).const_add 1)
    convert p.mul ih using 1 <;> first | (funext u;rfl) | simp [lin,List.sum_cons]

theorem differentiable_poly (s:List ℚ):Differentiable ℝ (polynomial s) := by
  induction s with
  | nil=>exact differentiable_const _
  | cons a s ih=>exact (differentiable_const (a:ℝ)).add (differentiable_id.mul ih)

theorem actual_derivative (R:Row):HasDerivAt (profile R) (slope₁ R:ℝ) 0 := by
  have h:=((hasDerivAt_id (0:ℝ)).mul ((differentiable_poly R.tail 0).hasDerivAt)).const_add 1
  have g:=((lin_jet R.up).mul h).div (lin_jet R.down) (by simp)
  unfold profile slope₁
  convert g using 1 <;> first | (funext u;rfl) | (simp [Pi.mul_apply,Pi.div_apply];ring)

/-- The factored, charge-dependent angular denominator enters B through
4l+3 (equivalently 2J+3), not through the source's maximal spin. -/
theorem table_slope {q l:ℕ} (range:q+l≤4):(slope₁ (row q l):ℝ)=B q l := by
  rcases q with _|_|_|_|_|q <;> rcases l with _|_|_|_|_|l
  all_goals first | omega | norm_num [slope₁,row,B,List.sum_cons,List.range_succ]

theorem first_order {q l:ℕ} (range:q+l≤4):HasDerivAt (profile (row q l)) (B q l) 0 := by
  rw [←table_slope range];exact actual_derivative _

theorem weight_pos (q l:ℕ):0<weight q l := by
  unfold weight
  have h:0<(4*l).choose (2*l):=Nat.choose_pos (by omega)
  positivity

#print axioms first_order
end
end AdS4CFT3.MellinOddKKLargeChargeChart
