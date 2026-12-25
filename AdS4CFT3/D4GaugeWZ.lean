import AdS4CFT3.D4GaugeDBI
import AdS4CFT3.D4WZ
/-! Coordinate exterior calculus for the local RR term C₁∧F∧F/2.
The first variation retains the derivative of the RR gauge potential.
The final force depends only on RR flux, so does not require a global C₁
on CP². The exterior product is expanded using ordered unshuffles in
the oriented orthonormal frame (time,x₁,y₁,x₂,y₂). -/
noncomputable section
namespace AdS4CFT3.D4GaugeWZ
open D4GaugeDBI
abbrev One:=Fin 5→ℝ
abbrev Two:=Fin 5→Fin 5→ℝ
abbrev Three:=Fin 5→Two
def d1 (h:Fin 5→One):Two:=fun i j=>h i j-h j i
def d2 (h:Fin 5→Two):Three:=fun i j k=>h i j k-h j i k+h k i j
def top (c:One) (b f:Two):ℝ:=
  c 0*b 1 2*f 3 4
  -c 0*b 1 3*f 2 4
  +c 0*b 1 4*f 2 3
  +c 0*b 2 3*f 1 4
  -c 0*b 2 4*f 1 3
  +c 0*b 3 4*f 1 2
  -c 1*b 0 2*f 3 4
  +c 1*b 0 3*f 2 4
  -c 1*b 0 4*f 2 3
  -c 1*b 2 3*f 0 4
  +c 1*b 2 4*f 0 3
  -c 1*b 3 4*f 0 2
  +c 2*b 0 1*f 3 4
  -c 2*b 0 3*f 1 4
  +c 2*b 0 4*f 1 3
  +c 2*b 1 3*f 0 4
  -c 2*b 1 4*f 0 3
  +c 2*b 3 4*f 0 1
  -c 3*b 0 1*f 2 4
  +c 3*b 0 2*f 1 4
  -c 3*b 0 4*f 1 2
  -c 3*b 1 2*f 0 4
  +c 3*b 1 4*f 0 2
  -c 3*b 2 4*f 0 1
  +c 4*b 0 1*f 2 3
  -c 4*b 0 2*f 1 3
  +c 4*b 0 3*f 1 2
  +c 4*b 1 2*f 0 3
  -c 4*b 1 3*f 0 2
  +c 4*b 2 3*f 0 1
def four (c a:One) (f:Two) (i j k l:Fin 5):ℝ:=
  c i*a j*f k l
  -c i*a k*f j l
  +c i*a l*f j k
  -c j*a i*f k l
  +c j*a k*f i l
  -c j*a l*f i k
  +c k*a i*f j l
  -c k*a j*f i l
  +c k*a l*f i j
  -c l*a i*f j k
  +c l*a j*f i k
  -c l*a k*f i j
def closedTerm (c a:One) (g:Three):ℝ:=
  c 0*a 1*g 2 3 4
  -c 0*a 2*g 1 3 4
  +c 0*a 3*g 1 2 4
  -c 0*a 4*g 1 2 3
  -c 1*a 0*g 2 3 4
  +c 1*a 2*g 0 3 4
  -c 1*a 3*g 0 2 4
  +c 1*a 4*g 0 2 3
  +c 2*a 0*g 1 3 4
  -c 2*a 1*g 0 3 4
  +c 2*a 3*g 0 1 4
  -c 2*a 4*g 0 1 3
  -c 3*a 0*g 1 2 4
  +c 3*a 1*g 0 2 4
  -c 3*a 2*g 0 1 4
  +c 3*a 4*g 0 1 2
  +c 4*a 0*g 1 2 3
  -c 4*a 1*g 0 2 3
  +c 4*a 2*g 0 1 3
  -c 4*a 3*g 0 1 2
/-- Exterior derivative of C₁∧δa∧F, expanded by the product rule. -/
def boundary (c a:One) (f:Two) (dc da:Fin 5→One) (df:Fin 5→Two):ℝ:=
  (four (dc 0) a f 1 2 3 4+four c (da 0) f 1 2 3 4+four c a (df 0) 1 2 3 4)
  -(four (dc 1) a f 0 2 3 4+four c (da 1) f 0 2 3 4+four c a (df 1) 0 2 3 4)
  +(four (dc 2) a f 0 1 3 4+four c (da 2) f 0 1 3 4+four c a (df 2) 0 1 3 4)
  -(four (dc 3) a f 0 1 2 4+four c (da 3) f 0 1 2 4+four c a (df 3) 0 1 2 4)
  +(four (dc 4) a f 0 1 2 3+four c (da 4) f 0 1 2 3+four c a (df 4) 0 1 2 3)
theorem leibniz (c a:One) (f:Two) (dc da:Fin 5→One) (df:Fin 5→Two):
  boundary c a f dc da df=top a (d1 dc) f-top c (d1 da) f+closedTerm c a (d2 df):=by
  dsimp [boundary,four,top,d1,d2,closedTerm];ring
theorem bianchi (H:Fin 5→Fin 5→One) (Hsym:∀i j k,H i j k=H j i k):
 d2 (fun p=>d1 (H p))=0:=by
  funext i j k;change H i j k-H i k j-(H j i k-H j k i)+(H k i j-H k j i)=0
  rw [Hsym i j k,Hsym i k j,Hsym j k i];ring
theorem variation_mod_boundary (c a:One) (f:Two) (dc da:Fin 5→One) (df:Fin 5→Two)
 (closed:d2 df=0):top c (d1 da) f+boundary c a f dc da df=top a (d1 dc) f:=by
  rw [leibniz,closed];simp [closedTerm]
set_option backward.isDefEq.respectTransparency.types false in
theorem actual_variation (c:One) (f u:Two):HasDerivAt (fun s:ℝ=>
  top c (f+s • u) (f+s • u)/2) (top c u f) 0:=by
  have h:(fun s:ℝ=>top c (f+s • u) (f+s • u)/2)=(fun s:ℝ=>top c f f/2+s*top c u f+s^2*(top c u u/2)):=by
    funext s;dsimp [top];ring
  rw [h]
  convert (((hasDerivAt_id (0:ℝ)).mul_const (top c u f)).const_add (top c f f/2)).add
    (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (top c u u/2)) using 1
  · rfl
  · simp
def J:Two:=curv 0 ![1,0,0,0,0,1]
def rot (e:E):E:=![ -e 1,e 0,-e 3,e 2]
def dot {n:ℕ} (x y:Fin n→ℝ):ℝ:=∑i,x i*y i
def traceB (b:B):ℝ:=b 0+b 5
theorem complex_structure (e:E):rot (rot e)= -e:=by funext i;fin_cases i <;> simp [rot]
theorem contraction (a:One) (e:E) (b:B):top a J (curv e b)=
 a 0*traceB b+dot (fun i=>a i.succ) (rot e):=by
  simp [J,curv,top,traceB,dot,rot,Fin.sum_univ_succ,Matrix.cons_val,Matrix.vecHead,Matrix.vecTail];ring
/-- Ratio μ₄ R⁴ ℓs/(μ₄ R⁵/(2g_s)), times F₂=2kJ.
Every 2πℓs² factor is in the rescaled field a. -/
theorem source_strength {k N:ℕ} [NeZero k] (v:TypeIIAScales.Data k N):
 (2*v.gs*v.ls/v.R)*(2*k)=4:=by
  have hk:(k:ℝ)≠0:=by exact_mod_cast NeZero.ne k
  have H: v.R=v.gs*v.ls*k:=(div_eq_iff hk).mp v.kk
  field_simp [v.R_pos.ne'];linear_combination -4*H
theorem rr_force {k N:ℕ} [NeZero k] (v:TypeIIAScales.Data k N) (a:One) (e:E) (b:B):
 (2*v.gs*v.ls/v.R)*top a (((2*k:ℝ)) • J) (curv e b)=4*(a 0*traceB b+dot (fun i=>a i.succ) (rot e)):=by
  have H:top a ((2*k:ℝ) • J) (curv e b)=(2*k:ℝ)*top a J (curv e b):=by dsimp [top];ring
  rw [H,←mul_assoc,source_strength v,contraction]
end AdS4CFT3.D4GaugeWZ
#print axioms AdS4CFT3.D4GaugeWZ.variation_mod_boundary
#print axioms AdS4CFT3.D4GaugeWZ.rr_force
