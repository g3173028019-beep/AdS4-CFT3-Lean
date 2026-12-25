import AdS4CFT3.M2RankTwoWick
import AdS4CFT3.ProtectedOPE
/-! # Independent rank-two full and interacting stress-OPE projections
The mirror Wick route keeps all six flavor determinants of four null-polarized stress
bottoms. The normalized superblock polynomials correspond to Chester–Lee–Pufu–Yacoby
(arXiv:1412.0334, eq. 3.31). Comparing with the mass-derivative route is a corollary,
not an input to the four-point computation. -/
namespace AdS4CFT3.M2RankTwoStress
open M2RankTwoWick M2RankTwoMoments M2PlanarGraph Real MeasureTheory
open scoped BigOperators

def full : List Profile := [(1,[0,0]),(1,[3,3]),(2,[1,2])]
def stripped : List Profile := [(1,[0,0]),(2,[1,2])]
/-- The diagonal center and relative field are an orthogonal change of two common-covariance
one-dimensional Gaussian components. The relative field (a−d)/√2 has covariance one, not two. -/
theorem center_relative (a d b c:ℝ) :
    a^2+d^2+2*b*c = ((a+d)/sqrt 2)^2 + (((a-d)/sqrt 2)^2+2*b*c) ∧
    (1/sqrt 2:ℝ)^2+(-1/sqrt 2:ℝ)^2=1 ∧
    (1/sqrt 2:ℝ)^2+(1/sqrt 2:ℝ)*(-1/sqrt 2)=0 := by
  have h:sqrt 2≠0:=by positivity
  have hh:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  refine ⟨?_,?_,?_⟩ <;> field_simp [h] <;> nlinarith [congrArg (fun r:ℝ=>r*(a^2+d^2+2*b*c)) hh]
theorem stress_trace {R:Type*} [CommRing R] (A:Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (A^2)=(full.map (fun e=>(e.1:R)*(e.2.map (entryValue A)).prod)).sum := by
  simp [full,entryValue,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,pow_two];ring
abbrev Mark := Degree × List ℕ
def step (d:Degree) (i:ℕ) (m:Mark) : Mark := (bump d m.1,i::m.2)
def edgeId (a b:Slot) := 4*a.1+b.1
def flagged : ℕ → List Slot → List Mark
  | _,[]=>[((0,0),[])]
  | 0,_::_=>[]
  | n+1,a::l=>(picks l).flatMap (fun r=>match colorProp a r.1 with
    | none=>[] | some d=>(flagged n r.2).map (step d (edgeId a r.1)))
noncomputable def evalMark (h:ℝ) (F:ℕ→ℝ) (m:Mark) : ℝ := val h m.1 * (m.2.map F).prod
noncomputable def polarizedWick (h:ℝ) (F:ℕ→ℝ) : ℕ → List Slot → ℝ
  | _,[]=>1
  | 0,_::_=>0
  | n+1,a::l=>((picks l).map (fun r=>match colorProp a r.1 with
    | none=>0 | some d=>(val h d*F (edgeId a r.1))*polarizedWick h F n r.2)).sum
lemma eval_step (h:ℝ) (F:ℕ→ℝ) (d:Degree) (i:ℕ) (m:Mark) :
    evalMark h F (step d i m)=(val h d*F i)*evalMark h F m := by
  simp [evalMark,step,val_bump];ring
lemma flagged_correct (h:ℝ) (F:ℕ→ℝ) (n:ℕ) (l:List Slot) :
    ((flagged n l).map (evalMark h F)).sum=polarizedWick h F n l := by
  induction n generalizing l with
  | zero => cases l <;> simp [flagged,polarizedWick,evalMark,val]
  | succ n ih =>
    cases l with
    | nil => simp [flagged,polarizedWick,evalMark,val]
    | cons a l =>
      simp only [flagged,polarizedWick,List.map_flatMap,sum_flat]
      congr 1;apply List.map_congr_left;intro r _
      cases hr:colorProp a r.1 with
      | none => simp [hr]
      | some d => simp [hr,List.map_map,Function.comp_def,eval_step,sum_map_scale,ih]
def sortMark (x:Mark) : Mark := (x.1,x.2.insertionSort (·≤·))
lemma eval_sort (h:ℝ) (F:ℕ→ℝ) (x:Mark) : evalMark h F (sortMark x)=evalMark h F x := by
  unfold evalMark sortMark;congr 1;exact ((List.perm_insertionSort _ _).map F).prod_eq
abbrev Record := Mark × ℕ
def addRecord (k:Mark) (n:ℕ) : List Record → List Record
  | []=>[(k,n)]
  | a::l=>if a.1=k then (k,a.2+n)::l else a::addRecord k n l
def book (p:List Profile) := ((words p [0,1,2,3]).flatMap (fun w=>(flagged 4 w.2).map (fun m=>(sortMark m,w.1)))).foldr
    (fun r l=>addRecord r.1 r.2 l) []
noncomputable def score (h:ℝ) (F:ℕ→ℝ) (l:List Record) := (l.map (fun t=>(t.2:ℝ)*evalMark h F t.1)).sum
lemma add_score (h:ℝ) (F:ℕ→ℝ) (k:Mark) (n:ℕ) (l:List Record) :
    score h F (addRecord k n l)=(n:ℝ)*evalMark h F k+score h F l := by
  induction l with
  | nil=>simp [addRecord,score]
  | cons a l ih =>
    by_cases ha:a.1=k
    · simp [addRecord,ha,score,add_mul];ring
    · simp only [addRecord,if_neg ha,score,List.map_cons,List.sum_cons] at ih ⊢;rw [ih];ring
lemma gather_score (h:ℝ) (F:ℕ→ℝ) (l:List Record) :
    score h F (l.foldr (fun r t=>addRecord r.1 r.2 t) [])=score h F l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp only [List.foldr_cons,add_score,ih];rfl
/-- Actual four separate insertions with all flavor determinants. -/
noncomputable def four (p:List Profile) (h:ℝ) (F:ℕ→ℝ) :=
  ((words p [0,1,2,3]).map (fun w=>(w.1:ℝ)*polarizedWick h F 4 w.2)).sum
lemma book_correct (p:List Profile) (h:ℝ) (F:ℕ→ℝ) : score h F (book p)=four p h F := by
  unfold book;rw [gather_score]
  simp only [score,four,List.map_flatMap,sum_flat];congr 1;apply List.map_congr_left;intro w _
  simp [List.map_map,Function.comp_def,sum_map_scale,eval_sort,flagged_correct]
/-- Opposite edges (01,23), (02,13), (03,12) define the three flavor invariants A,B,C. -/
def AA:List ℕ := [1,1,11,11]
def BB:List ℕ := [2,2,7,7]
def CC:List ℕ := [3,3,6,6]
def AB:List ℕ := [1,2,7,11]
def BC:List ℕ := [2,3,6,7]
def AC:List ℕ := [1,3,6,11]
def census (n:ℕ) : List Record :=
  [AA,BB,CC].flatMap (fun x=>[(((0,0),x),4*n^2),(((1,1),x),16*n),(((2,2),x),16)]) ++
  [AB,BC].flatMap (fun x=>[(((0,0),x),16*n),(((2,2),x),32)]) ++
  [(((0,0),AC),16*n),(((3,1),AC),16),(((1,3),AC),16)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem full_census : (book full).Perm (census 2) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stripped_census : (book stripped).Perm (census 1) := by decide +kernel
def A (F:ℕ→ℝ) := F 1*F 11
def B (F:ℕ→ℝ) := F 2*F 7
def C (F:ℕ→ℝ) := F 3*F 6
def diag (n s:ℝ) := 4*n^2+16*n*s+16*s^2
def loopU (n s:ℝ) := 16*n+32*s^2
def loopV (n s:ℝ) := 16*n+64*s-32*s^2
theorem fixed_four {p:List Profile} {n:ℕ} (hp:(book p).Perm (census n)) (h:ℝ) (F:ℕ→ℝ) :
    four p h F=diag n (1-h^2)*(A F^2+B F^2+C F^2)+
      loopU n (1-h^2)*(A F*B F+B F*C F)+loopV n (1-h^2)*(A F*C F) := by
  rw [←book_correct,show score h F (book p)=score h F (census n) from (hp.map _).sum_eq]
  simp [score,census,AA,BB,CC,AB,AC,BC,evalMark,val,diag,loopU,loopV,A,B,C];ring


noncomputable def D (n:ℝ) := 4*n^2+8*n/3+6/5
noncomputable def U (n:ℝ) := 16*n+12/5
noncomputable def V (n:ℝ) := 16*n+124/15
theorem integrated_four {p:List Profile} {n:ℕ} (hp:(book p).Perm (census n)) (F:ℕ→ℝ) :
    average (fun h=>four p h F)=D n*(A F^2+B F^2+C F^2)+U n*(A F*B F+B F*C F)+V n*(A F*C F) := by
  let S:=A F^2+B F^2+C F^2
  let T:=A F*B F+B F*C F
  let W:=A F*C F
  have h:=average_cubic (fun h=>four p h F) (4*(n:ℝ)^2*S+16*n*T+16*n*W)
      (16*n*S+64*W) (16*S+32*T-32*W) 0 (fun h=>by rw [fixed_four hp]; dsimp [S,T,W,diag,loopU,loopV];ring)
  rw [h];unfold D U V;dsimp [S,T,W];ring
lemma full_two_table : (collect (terms full 2)).Perm [((0,0),4),((1,1),4)] := by decide +kernel
lemma rel_two_table : (collect (terms stripped 2)).Perm [((0,0),2),((1,1),4)] := by decide +kernel
lemma norm_from_table {p:List Profile} {n:ℕ} (hp:(collect (terms p 2)).Perm [((0,0),n),((1,1),4)]) :
    average (spec p 2)=(n:ℝ)+2/3 := by
  rw [average_cubic _ n 4 0 0]
  · ring
  · intro h;rw [←terms_correct,←collect_correct]
    rw [show evalTerms h (collect (terms p 2))=evalTerms h [((0,0),n),((1,1),4)] from (hp.map _).sum_eq]
    simp [evalTerms,val];ring
theorem stress_norms : average (spec full 2)=14/3 ∧ average (spec stripped 2)=8/3 := by
  rw [norm_from_table full_two_table,norm_from_table rel_two_table];norm_num
abbrev Spinor := ℝ×ℝ
def det (u v:Spinor) := u.1*v.2-u.2*v.1
def flavor (y:ℕ→Spinor) (e:ℕ) := det (y (e/4)) (y (e%4))
lemma pluecker (y:ℕ→Spinor) : C (flavor y)=B (flavor y)-A (flavor y) := by
  norm_num [A,B,C,flavor,det];ring
noncomputable def normalizedFour (p:List Profile) (y:ℕ→Spinor) :=
  average (fun h=>four p h (flavor y))/(average (spec p 2))^2
/-- Homogeneous, denominator-free version of CLPY (3.31). Normalized blocks are a
kinematical input, never the finite-rank values of the coefficients. The identity, stress,
(B,+), (B,2) pieces are all kept even when a given polarization kills some. -/
noncomputable def block (s b c:ℝ) (y:ℕ→Spinor) :=
  (1+c/16)*A (flavor y)^2+s/4*(2*B (flavor y)-A (flavor y))*A (flavor y)+
    b/16*(6*B (flavor y)^2-6*B (flavor y)*A (flavor y)+A (flavor y)^2)
def Fits (p:List Profile) (s b c:ℝ) := ∀y,normalizedFour p y=block s b c y
theorem full_fit : Fits full (48/7) (2384/245) (256/49) := by
  intro y;unfold normalizedFour block;rw [integrated_four full_census,stress_norms.1,pluecker]
  norm_num [D,U,V];ring
theorem stripped_fit : Fits stripped 12 (64/5) 0 := by
  intro y;unfold normalizedFour block;rw [integrated_four stripped_census,stress_norms.2,pluecker]
  norm_num [D,U,V];ring
/-- Actual spinors with A=1 and B=t. Full, generic kinematics are retained in the fit above;
this one-parameter family is only used to certify uniqueness. -/
def frame (t:ℝ) : ℕ→Spinor | 0=>(1,0) | 1=>(0,1) | 2=>(1,1) | _=>(-t,1-t)
lemma frame_block (s b c t:ℝ) : block s b c (frame t) = 1+c/16+s/4*(2*t-1)+b/16*(6*t^2-6*t+1) := by
  norm_num [block,A,B,flavor,frame,det] <;> ring
theorem fit_unique {p:List Profile} {s b c s' b' c':ℝ} (H:Fits p s b c) (H':Fits p s' b' c') :
    s=s' ∧ b=b' ∧ c=c' := by
  have atx (t:ℝ) := (H (frame t)).symm.trans (H' (frame t))
  have h0:=atx 0;have h1:=atx 1;have h2:=atx 2
  norm_num [frame_block] at h0 h1 h2
  exact ⟨by linarith,by linarith,by linarith⟩
theorem full_direct {s b c:ℝ} : Fits full s b c ↔ s=48/7 ∧ b=2384/245 ∧ c=256/49 := by
  constructor
  · exact fun h=>fit_unique h full_fit
  · rintro ⟨rfl,rfl,rfl⟩;exact full_fit
theorem stripped_direct {s b c:ℝ} : Fits stripped s b c ↔ s=12 ∧ b=64/5 ∧ c=0 := by
  constructor
  · exact fun h=>fit_unique h stripped_fit
  · rintro ⟨rfl,rfl,rfl⟩;exact stripped_fit
/-- Identical polarizations in the first pair and in the second pair project onto genuine
highest flavor spin. The 8/3 conversion is obtained by this projection, not fitted to jets. -/
def aligned : ℕ→Spinor | 0 | 1=>(1,0) | _=>(0,1)
theorem highest_projection (s b c:ℝ) : block s b c aligned=3/8*b := by norm_num [block,A,B,flavor,aligned,det];ring
theorem absent {s b ell:ℝ} (h:Fits stripped s b (ell^2)) : ell=0 := by
  have e:=(stripped_direct.mp h).2.2;nlinarith
/-- Genuinely independent routes: full-flavor separated Wick insertions vs mass derivatives
and their Ward bridge. Neither is used in deriving the other endpoint. -/
theorem independent_routes (s b c:ℝ) :
    (Fits full s b c ↔ MassGas.Protected.Bridge (MassGas.normPartition 1 2) s b c) ∧
    (Fits stripped s b c ↔ MassGas.Protected.Bridge MassGas.Two.stripped s b c) := by
  rw [full_direct,stripped_direct,MassGas.Protected.full_k1_ope,MassGas.Protected.stripped_k1_ope];simp
#print axioms full_direct
#print axioms stripped_direct
#print axioms independent_routes

end AdS4CFT3.M2RankTwoStress
