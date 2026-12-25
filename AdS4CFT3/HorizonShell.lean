import AdS4CFT3.HorizonDifferential
/-! # Exact cut-and-paste shell across a planar Kruskal horizon
Embeddings (0,V,x,y) and (0,V+H(x,y),x,y) in
ds²=2 A(UV)dUdV+B(UV)(dx²+dy²). No assumed shockwave field equation:
we contract the transverse extrinsic curvatures of the two embeddings.
The conventional null-shell density −[tr C]/(8πG) is a separate junction-law interface. -/
noncomputable section
namespace AdS4CFT3.Planar.Hor.Shell
open AdS4CFT3.Planar.Hor
abbrev S2:=Fin 2
def sp(a:S2):Idx:=if a=0 then 2 else 3
def cov(A B:ℝ)(i k:Idx):ℝ:=if (i=0 ∧ k=1) ∨ (i=1 ∧ k=0) then A
  else if i=k ∧ (i=2 ∨ i=3) then B else 0
/-- Actual first derivatives of A(UV),B(UV) at U=0. -/
def frame(A B Ap Bp V:ℝ):Frame ℝ:=
  ⟨cov A B, cov A⁻¹ B⁻¹, fun a i k=> if a=0 then V*cov Ap Bp i k else 0,
  fun _ _ _=>0,fun _ _ _ _=>0⟩
lemma coordinate {A B:ℝ→ℝ}{Ap Bp:ℝ}(ha:HasDerivAt A Ap 0)(hb:HasDerivAt B Bp 0)
    (V:ℝ)(a i k:Idx):
  HasDerivAt (fun z:ℝ=>cov (A ((if a=0 then z else 0)*(V+(if a=1 then z else 0))))
    (B ((if a=0 then z else 0)*(V+(if a=1 then z else 0)))) i k)
    ((frame (A 0) (B 0) Ap Bp V).dg a i k) 0:=by
  by_cases e:a=0
  · subst a
    have p:HasDerivAt (fun z:ℝ=>z*V) V 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const V
    have ha':HasDerivAt A Ap ((0:ℝ)*V):=by simpa using ha
    have hb':HasDerivAt B Bp ((0:ℝ)*V):=by simpa using hb
    have fa:HasDerivAt (fun z:ℝ=>A (z*V)) (Ap*V) 0:=ha'.comp (h:=fun z:ℝ=>z*V) (0:ℝ) p
    have fb:HasDerivAt (fun z:ℝ=>B (z*V)) (Bp*V) 0:=hb'.comp (h:=fun z:ℝ=>z*V) (0:ℝ) p
    by_cases x:(i=0 ∧ k=1) ∨ (i=1 ∧ k=0)
    · simpa [frame,cov,x,mul_comm Ap V] using fa
    · by_cases y:i=k ∧ (i=2 ∨ i=3)
      · simp only [frame,cov,if_neg x,if_pos y];norm_num;simpa [mul_comm Bp V] using fb
      · simpa [frame,cov,x,y] using hasDerivAt_const (0:ℝ) (0:ℝ)
  · simp [frame,e];exact hasDerivAt_const _ _
def tangent(g:S2→ℝ)(i:S2)(k:Idx):ℝ:=if k=1 then g i else if k=sp i then 1 else 0
def normal(A B:ℝ)(g:S2→ℝ)(k:Idx):ℝ:=
  if k=0 then A*(g 0^2+g 1^2)/(2*B) else if k=1 then -1 else if k=2 then g 0 else g 1
theorem first_form(A B:ℝ)(g:S2→ℝ)(i j:S2):
 (S fun a=>S fun b=>cov A B a b*tangent g i a*tangent g j b)=if i=j then B else 0:=by
  fin_cases i <;> fin_cases j <;> norm_num[S,cov,tangent,sp]
theorem null_transverse{A B:ℝ}(a:A≠0)(b:B≠0)(g:S2→ℝ):
 normal A B g 1= -1 ∧ (∀i,S (fun k=>normal A B g k*tangent g i k)=0) ∧
 (S fun i=>S fun k=>cov A⁻¹ B⁻¹ i k*normal A B g i*normal A B g k)=0:=by
  refine ⟨by norm_num[normal],?_,?_⟩
  · intro i;fin_cases i <;> norm_num[S,sp,tangent,normal]
  · norm_num[S,cov,normal];field_simp[a,b] <;> ring
def acceleration(A B Ap Bp V:ℝ)(g:S2→ℝ)(h:S2→S2→ℝ)(i j:S2)(k:Idx):ℝ:=
  (if k=1 then h i j else 0)+(S fun a=>S fun b=>gamma (frame A B Ap Bp V) k a b*tangent g i a*tangent g j b)/2
set_option maxHeartbeats 2500000 in
lemma embedding_accel(A B Ap Bp V:ℝ)(g:S2→ℝ)(h:S2→S2→ℝ)(i j:S2)(k:Idx):
 acceleration A B Ap Bp V g h i j k=
   if k=1 then h i j-(if i=j then V*Bp/(2*A) else 0) else 0:=by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [acceleration,gamma,lo,frame,S,cov,tangent,sp,div_eq_mul_inv] <;> ring
def transverse(A B Ap Bp V:ℝ)(g:S2→ℝ)(h:S2→S2→ℝ)(i j:S2):ℝ:=
  -S (fun k=>normal A B g k*acceleration A B Ap Bp V g h i j k)
lemma curvature(A B Ap Bp V:ℝ)(g:S2→ℝ)(h:S2→S2→ℝ)(i j:S2):transverse A B Ap Bp V g h i j=
  h i j-(if i=j then V*Bp/(2*A) else 0):=by
  norm_num [transverse,S,embedding_accel,normal]
def trace(A B Ap Bp V:ℝ)(g:S2→ℝ)(h:S2→S2→ℝ):=
  (transverse A B Ap Bp V g h 0 0+transverse A B Ap Bp V g h 1 1)/B
/-- The shell screening mass² is B′(0)/A(0), **derived** from the expansion
jump. All slope and lapse-derivative terms have cancelled. -/
theorem expansion_jump (A B Ap Bp V H:ℝ)(g:S2→ℝ)(h:S2→S2→ℝ):
 trace A B Ap Bp (V+H) g h-trace A B Ap Bp V (fun _=>0) (fun _ _=>0)=
 (h 0 0+h 1 1-(Bp/A)*H)/B:=by simp [trace,curvature,div_eq_mul_inv];ring
end AdS4CFT3.Planar.Hor.Shell
