import AdS4CFT3.M2CubicSymbol
import AdS4CFT3.M2OrderedWickProgram
import AdS4CFT3.M2RankThreeMomentField
/-! # Direct interacting expectation of the squared adjoint color moment at N=3 -/
namespace AdS4CFT3.M2AdjointMoment
noncomputable section
open M2MatrixWard M2FiniteCenter MesonPolarization M2RankThreeMeasure M2RankThreeMixed GaussianWickQuadratic
open M2RankThreeCubic M2RankThreeIntegral M2RankThreeMomentField Real MeasureTheory Finset
open scoped BigOperators
abbrev C3:=Color 3
def O (z:Config 3) (a b:C3):Op 3:=M z e0 a*M z e1 b
def mu (z:Config 3):M2MatrixWard.Mat 3:=fun i j=>∑k:Fin 3,(O z (i,k) (k,j)-O z (k,j) (i,k))
def cas (z:Config 3):Op 3:=((mu z)^2).trace
def exactK (z:Config 3) (a:C3):ℝ:=1+M2RankTwoMoments.H (z a.1-z a.2)
def orientedK (u:C3→ℝ) (a b:C3):ℝ:=if b=a.swap then u a else 0
def wick4 (u:C3→ℝ) (a b c d:C3):ℝ:=
    orientedK u a b*orientedK u c d-orientedK u a d*orientedK u b c
lemma noXX (z:Config 3) (a b:C3):edge z (field e0 a) (field e0 b)=0:=by simp [edge,field,e0,skew]
lemma noYY (z:Config 3) (a b:C3):edge z (field e1 a) (field e1 b)=0:=by simp [edge,field,e1,skew]
lemma XY (z:Config 3) (a b:C3):edge z (field e0 a) (field e1 b)=orientedK (exactK z) a b:=by
  simp [edge,field,e0,e1,skew,orientedK,K,exactK,Prod.swap]
lemma YX (z:Config 3) (a b:C3):edge z (field e1 a) (field e0 b)= -orientedK (exactK z) a b:=by
  by_cases h:b=(a.2,a.1) <;>simp [edge,field,e0,e1,skew,orientedK,K,exactK,Prod.swap,h]
theorem four (z:Config 3) (a b c d:C3):vacuum (O z a b*O z c d)=wick4 (exactK z) a b c d:=by
  let w:List (Field 3):=[field e0 a,field e1 b,field e0 c,field e1 d]
  have hh:O z a b*O z c d=wop z w:=by simp [O,M2MatrixWard.M,w,wop,mul_assoc]
  rw [hh,vac_word];dsimp only [w]
  simp only [micro,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,if_true,
    labeledMoment,removeOne,List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,forward,noXX,noYY,XY,YX]
  unfold wick4;ring
def localCensus (u:C3→ℝ):ℝ:=∑i:Fin 3,∑j:Fin 3,∑k:Fin 3,∑l:Fin 3,(
    (wick4 u (i,k) (k,j) (j,l) (l,i)-wick4 u (i,k) (k,j) (l,i) (j,l))-
    (wick4 u (k,j) (i,k) (j,l) (l,i)-wick4 u (k,j) (i,k) (l,i) (j,l)))
theorem census_identity (z:Config 3):vacuum (cas z)=localCensus (exactK z):=by
  simp only [cas,sq,Matrix.trace,Matrix.diag,Matrix.mul_apply,mu,Finset.sum_mul,Finset.mul_sum,map_sum,localCensus]
  simp only [sub_mul,mul_sub,map_sub,four]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw [Finset.sum_comm]
  apply sum_congr rfl;intro k _;apply sum_congr rfl;intro l _;ring
def edgeTable (a b c:ℝ) (i:C3):ℝ:=(![![1,1-a,1-c],![1+a,1,1-b],![1+c,1+b,1]]:Fin 3→Fin 3→ℝ) i.1 i.2
set_option maxHeartbeats 650000 in
lemma census_value (a b c:ℝ):localCensus (edgeTable a b c)= -48+12*(a^2+b^2+c^2+a*c+b*c-a*b):=by
  norm_num [localCensus,Fin.sum_univ_three,wick4,orientedK,edgeTable,Prod.swap] <;>ring
def A (z:Config 3):ℝ:=arg z 1 0
def B (z:Config 3):ℝ:=arg z 2 1
lemma directed (z:Config 3):exactK z=edgeTable (tanh (A z)) (tanh (B z)) (tanh (A z+B z)):=by
  have hd:∀i j:Fin 3,arg z i j= -(arg z j i):=by intro i j;unfold arg;ring
  have hC:arg z 2 0=A z+B z:=by unfold A B arg;ring
  funext c;rcases c with ⟨i,j⟩
  change 1+tanh (arg z i j)=_
  have hdg (t:Fin 3):arg z t t=0:=by simp [arg]
  fin_cases i <;>fin_cases j <;>norm_num [edgeTable,hdg,hd 0 1,hd 1 2,hd 0 2,hC,A,B] <;>ring_nf
  rw [show -arg z 2 1-arg z 1 0= -(arg z 2 1+arg z 1 0) by ring,tanh_neg];ring
lemma addition (u v:ℝ):
    tanh u*tanh (u+v)+tanh v*tanh (u+v)-tanh u*tanh v=1-M2RankThreeMeasure.S u*M2RankThreeMeasure.S v*M2RankThreeMeasure.S (u+v):=by
  simp only [tanh_eq_sinh_div_cosh,M2RankThreeMeasure.S]
  field_simp [(cosh_pos u).ne',(cosh_pos v).ne',(cosh_pos (u+v)).ne']
  linear_combination (cosh (u+v))*(cosh_add u v)-(sinh (u+v))*(sinh_add u v)-(cosh_sq_sub_sinh_sq (u+v))
theorem radial_value (z:Config 3):vacuum (cas z)= -12*
    ((M2RankThreeMeasure.S (A z))^2+(M2RankThreeMeasure.S (B z))^2+(M2RankThreeMeasure.S (A z+B z))^2+
    M2RankThreeMeasure.S (A z)*M2RankThreeMeasure.S (B z)*M2RankThreeMeasure.S (A z+B z)):=by
  rw [census_identity,directed,census_value]
  rw [M2OrderedWickProgram.sech_sq,M2OrderedWickProgram.sech_sq,M2OrderedWickProgram.sech_sq]
  linear_combination 12*addition (A z) (B z)
def combo:BC 3:=(-12:ℝ) • (mode 2 0 0+mode 0 2 0+mode 0 0 2+mode 1 1 1)
lemma bounded_value (z:Config 3):vacuum (cas z)=ev z combo:=by
  have h₁:M2RankThreeMeasure.S (A z)=sechG z 0 1:=by change sechG z 1 0=sechG z 0 1;rw [sech_swap]
  have h₂:M2RankThreeMeasure.S (B z)=sechG z 1 2:=by change sechG z 2 1=sechG z 1 2;rw [sech_swap]
  have h₃:M2RankThreeMeasure.S (A z+B z)=sechG z 0 2:=by
    rw [show A z+B z=arg z 2 0 by unfold A B arg;ring];change sechG z 2 0=sechG z 0 2;rw [sech_swap]
  rw [radial_value,h₁,h₂,h₃];simp only [combo,map_add,map_smul,smul_eq_mul,mode_at,pow_zero,pow_one,mul_one,one_mul] <;>ring
def physicalCasimir:ℝ:=(∫x:Config 3,QuantumGas.minor 1 x*vacuum (cas (coord x)))/den 3
theorem microscopic_casimir:physicalCasimir= -6:=by
  have hm (i j k:ℕ):avg (mode i j k)=Tri (leg i) (leg j) (leg k)/(12*π*(π-3)):=by
    rw [mean_mode,M2ThreeGapMoments.all_moments]
  have base:physicalCasimir=avg combo:=by
    unfold physicalCasimir;simp_rw [bounded_value];rfl
  have h0:leg 0=M2RankThreeMeasure.g:=by funext x;simp [leg]
  have h1:leg 1=M2RankThreeMeasure.h:=by funext x;simp [leg,h]
  have h2:leg 2=M2RankThreeMeasure.j:=rfl
  rw [base,combo,map_smul,map_add,map_add,map_add];simp only [smul_eq_mul,hm,h0,h1,h2,tri_permute.1,tri_permute.2,integral_jgg,integral_hhh]
  have hp:π-3≠0:=by linarith [pi_gt_three]
  field_simp [pi_ne_zero,hp];ring
#print axioms census_identity
#print axioms microscopic_casimir
end
end AdS4CFT3.M2AdjointMoment
