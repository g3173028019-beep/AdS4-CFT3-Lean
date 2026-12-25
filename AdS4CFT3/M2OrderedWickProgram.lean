import AdS4CFT3.M2OrderedGapMoments
/-! # Exact color-ordered MPW Wick expansion over an arbitrary polarization ring
No assumed trace or symmetry reduction: the order of the input list is retained. -/
namespace AdS4CFT3.M2OrderedWickProgram
open Real MeasureTheory GaussianWickQuadratic M2MatrixWard M2RankThreeMeasure M2OrderedGapMoments
noncomputable section
inductive Axis where | x | y | z deriving DecidableEq
structure Basis where
  a:Mode
  b:Mode
  c:Mode
deriving DecidableEq
abbrev W (R:Type*):=List (R×Basis)
variable {R:Type*} [CommRing R]
def sph (b:Mode) (u:ℝ):ℝ:=(if b.1 then tanh u else 1)*(M2RankThreeMeasure.S u)^b.2
def basis (b:Basis) (u v:ℝ):ℝ:=sph b.a u*sph b.b v*sph b.c (u+v)
def atGap:Axis→ℝ→ℝ→ℝ
| .x,u,_=>u | .y,_,v=>v | .z,u,v=>u+v
def atMode:Axis→Basis→Mode
| .x,b=>b.a | .y,b=>b.b | .z,b=>b.c
def replace:Axis→Basis→Mode→Basis
| .x,b,d=>{b with a:=d} | .y,b,d=>{b with b:=d} | .z,b,d=>{b with c:=d}
def unitB:Basis:=⟨(false,0),(false,0),(false,0)⟩
def evalW (φ:R→+*ℝ) :W R→ℝ→ℝ→ℝ
| [],_,_=>0
| t::ts,u,v=>φ t.1*basis t.2 u v+evalW φ ts u v
lemma appendW (φ:R→+*ℝ) (a b:W R) (u v:ℝ):evalW φ (a++b) u v=evalW φ a u v+evalW φ b u v:=by
  induction a with | nil=>simp [evalW] | cons t ts ih=>simp only [List.cons_append,evalW,ih];ring
def scaleW (r:R) (l:W R):W R:=l.map fun t=>(r*t.1,t.2)
lemma scaled (φ:R→+*ℝ) (r:R) (l:W R) (u v:ℝ):evalW φ (scaleW r l) u v=φ r*evalW φ l u v:=by
  induction l with | nil=>simp [evalW,scaleW] | cons t ts ih=>change φ (r*t.1)*basis t.2 u v+evalW φ (scaleW r ts) u v=_;rw [ih,map_mul,evalW];ring
lemma flatten (φ:R→+*ℝ) {ι:Type*} (l:List ι) (f:ι→W R) (u v:ℝ):evalW φ (l.flatMap f) u v=(l.map fun i=>evalW φ (f i) u v).sum:=by
  induction l with | nil=>simp [evalW] | cons t ts ih=>simp [appendW,ih]
def tanhStep (q:Axis) (t:R×Basis):W R:=
  let m:=atMode q t.2
  if m.1 then [(t.1,replace q t.2 (false,m.2)),(-t.1,replace q t.2 (false,m.2+2))]
  else [(t.1,replace q t.2 (true,m.2))]
lemma sech_sq (x:ℝ):tanh x^2=1-(M2RankThreeMeasure.S x)^2:=by
  rw [tanh_eq_sinh_div_cosh];unfold M2RankThreeMeasure.S;field_simp [(cosh_pos x).ne'];linear_combination -(cosh_sq_sub_sinh_sq x)
lemma toggle (b:Bool) (n:ℕ) (x:ℝ):tanh x*sph (b,n) x=
    if b then sph (false,n) x-sph (false,n+2) x else sph (true,n) x:=by
  cases b <;>simp [sph,pow_add]
  rw [show tanh x*(tanh x*M2RankThreeMeasure.S x^n)=tanh x^2*M2RankThreeMeasure.S x^n by ring,sech_sq];ring
lemma step_ok (φ:R→+*ℝ) (q:Axis) (t:R×Basis) (u v:ℝ):
    evalW φ (tanhStep q t) u v=φ t.1*tanh (atGap q u v)*basis t.2 u v:=by
  rcases t with ⟨s,⟨⟨b,i⟩,⟨c,j⟩,⟨d,k⟩⟩⟩
  cases q
  · cases b <;>simp only [atGap,atMode,replace,tanhStep,evalW,if_false,if_true,Bool.false_eq_true,map_neg,basis]
    · have h:=toggle false i u;simp only [Bool.false_eq_true,if_false,if_true] at h;linear_combination -φ s*sph (c,j) v*sph (d,k) (u+v)*h
    · have h:=toggle true i u;simp only [Bool.false_eq_true,if_false,if_true] at h;linear_combination -φ s*sph (c,j) v*sph (d,k) (u+v)*h
  · cases c <;>simp only [atGap,atMode,replace,tanhStep,evalW,if_false,if_true,Bool.false_eq_true,map_neg,basis]
    · have h:=toggle false j v;simp only [Bool.false_eq_true,if_false,if_true] at h;linear_combination -φ s*sph (b,i) u*sph (d,k) (u+v)*h
    · have h:=toggle true j v;simp only [Bool.false_eq_true,if_false,if_true] at h;linear_combination -φ s*sph (b,i) u*sph (d,k) (u+v)*h
  · cases d <;>simp only [atGap,atMode,replace,tanhStep,evalW,if_false,if_true,Bool.false_eq_true,map_neg,basis]
    · have h:=toggle false k (u+v);simp only [Bool.false_eq_true,if_false,if_true] at h;linear_combination -φ s*sph (b,i) u*sph (c,j) v*h
    · have h:=toggle true k (u+v);simp only [Bool.false_eq_true,if_false,if_true] at h;linear_combination -φ s*sph (b,i) u*sph (c,j) v*h
def raiseW (q:Axis) (l:W R):W R:=l.flatMap (tanhStep q)
lemma raised (φ:R→+*ℝ) (q:Axis) (l:W R) (u v:ℝ):evalW φ (raiseW q l) u v=tanh (atGap q u v)*evalW φ l u v:=by
  induction l with
  | nil=>simp [raiseW,evalW]
  | cons t ts ih=>change evalW φ (tanhStep q t++raiseW q ts) u v=_;rw [appendW,ih,step_ok,evalW];ring
def direction (i j:Fin 3):Option (Axis×Bool):=
  if i=j then none else
  some ((if i=2 ∨ j=2 then if i=0 ∨ j=0 then Axis.z else Axis.y else Axis.x),decide (j < i))
def signR (b:Bool):R:=if b then 1 else -1
def directionValue (i j:Fin 3) (u v:ℝ):ℝ:=match direction i j with
  | none=>0 | some (q,b)=>signR b*tanh (atGap q u v)
def Kprog (i j:Fin 3) (l:W R):W R:=match direction i j with
  | none=>l | some (q,b)=>l++scaleW (signR b) (raiseW q l)
lemma K_ok (φ:R→+*ℝ) (i j:Fin 3) (l:W R) (u v:ℝ):evalW φ (Kprog i j l) u v=(1+directionValue i j u v)*evalW φ l u v:=by
  unfold Kprog directionValue;cases he:direction i j with
  | none=>simp
  | some ab=>rcases ab with ⟨q,b⟩;cases b <;>simp [signR,appendW,scaled,raised] <;>ring
lemma gap_chart (i j:Fin 3) (u v s:ℝ):M2RankTwoMoments.H (coord (xyz u v s) i-coord (xyz u v s) j)=directionValue i j u v:=by
  have h:π*(coord (xyz u v s) i-coord (xyz u v s) j)=(xyz u v s i-xyz u v s j)/2:=by unfold coord;field_simp [pi_ne_zero] <;>ring
  rw [M2RankTwoMoments.H,h]
  fin_cases i <;>fin_cases j <;>norm_num [directionValue,direction,xyz,atGap,signR] <;>
    congr 1 <;> ring_nf <;> first | rw [tanh_neg] | rw [show -u-v= -(u+v) by ring,tanh_neg] | rfl
structure ColorSpin (R:Type*) where
  row:Fin 3
  col:Fin 3
  spin:R×R
def fieldOf (φ:R→+*ℝ) (t:ColorSpin R):Field 3:=⟨t.row,t.col,(φ t.spin.1,φ t.spin.2)⟩
def edgeW (f g:ColorSpin R) (l:W R):W R:=if (g.row,g.col)=(f.col,f.row) then
  scaleW (f.spin.1*g.spin.2-f.spin.2*g.spin.1) (Kprog f.row f.col l) else []
lemma edge_ok (φ:R→+*ℝ) (f g:ColorSpin R) (l:W R) (u v s:ℝ):
    evalW φ (edgeW f g l) u v=edge (coord (xyz u v s)) (fieldOf φ f) (fieldOf φ g)*evalW φ l u v:=by
  by_cases h:(g.row,g.col)=(f.col,f.row)
  · simp only [edgeW,edge,fieldOf,h,if_true,scaled,K_ok,K,MesonPolarization.skew,gap_chart,map_sub,map_mul];ring
  · simp only [edgeW,edge,fieldOf,h,if_false,evalW,zero_mul]
def momentW:ℕ→List (ColorSpin R)→W R
| 0,[]=>[(1,unitB)] | 0,_::_=>[] | _+1,[]=>[]
| n+1,t::ts=>(removeOne ts).flatMap fun b=>edgeW t b.1 (momentW n b.2)
lemma remove_map {ι κ:Type*} (f:ι→κ) (l:List ι):removeOne (l.map f)=(removeOne l).map (fun b=>(f b.1,b.2.map f)):=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [removeOne,ih,List.map_map,Function.comp_def]
theorem color_ordered (φ:R→+*ℝ) (n:ℕ) (w:List (ColorSpin R)) (u v s:ℝ):
    evalW φ (momentW n w) u v=labeledMoment (forward (coord (xyz u v s))) n (w.map (fieldOf φ)):=by
  induction n generalizing w with
  | zero=>cases w <;>simp [momentW,labeledMoment,evalW,basis,unitB,sph]
  | succ n ih=>
    cases w with
    | nil=>rfl
    | cons a l=>
      rw [momentW,flatten,List.map_cons,labeledMoment,remove_map,List.map_map]
      apply congrArg List.sum;apply List.map_congr_left;intro r _
      rw [edge_ok,ih];rfl
def orderedW (w:List (ColorSpin R)):W R:=if w.length%2=0 then momentW (w.length/2) w else []
theorem microscopic (φ:R→+*ℝ) (w:List (ColorSpin R)) (u v s:ℝ):
    evalW φ (orderedW w) u v=micro (coord (xyz u v s)) (w.map (fieldOf φ)):=by
  unfold orderedW micro;simp only [List.length_map];split_ifs
  · exact color_ordered _ _ _ _ _ _
  · rfl
#print axioms color_ordered
#print axioms microscopic
end
end AdS4CFT3.M2OrderedWickProgram
