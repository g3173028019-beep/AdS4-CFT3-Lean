import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic
/-! # Exact finite Wick heat functional and quadratic-source equations
Purely algebraic; no positive-definiteness or analytic Gaussian moment generating
function is assumed. This matters for the topological chamber's indefinite covariances. -/
namespace AdS4CFT3.GaussianWickQuadratic
noncomputable section
open MvPolynomial Finset
open scoped BigOperators
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
abbrev P (ι:Type*) := MvPolynomial ι ℝ

def dir (V:Matrix ι ι ℝ) (i:ι) : P ι→ₗ[ℝ]P ι := ∑j,V i j • (pderiv j).toLinearMap
def lap (V:Matrix ι ι ℝ) : P ι→ₗ[ℝ]P ι := ∑ i,(pderiv i).toLinearMap.comp (dir V i)
lemma dir_apply (V:Matrix ι ι ℝ) (i:ι) (p:P ι) : dir V i p=∑j,C (V i j)*pderiv j p := by
  simp [dir,LinearMap.sum_apply,Algebra.smul_def,algebraMap_eq]
lemma lap_apply (V:Matrix ι ι ℝ) (p:P ι) : lap V p=∑i,pderiv i (dir V i p) := by simp [lap,LinearMap.sum_apply]
lemma dir_mul (V:Matrix ι ι ℝ) (i:ι) (p q:P ι) : dir V i (p*q)=dir V i p*q+p*dir V i q := by
  simp only [dir_apply,Derivation.leibniz,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,←sum_add_distrib]
  apply sum_congr rfl;intro j _;ring
lemma dir_X (V:Matrix ι ι ℝ) (i j:ι) : dir V i (X j)=C (V i j) := by
  rw [dir_apply,sum_eq_single j];simp
  · intro b _ hb;simp [pderiv_X_of_ne (Ne.symm hb)]
  · simp
lemma partial_dir (V:Matrix ι ι ℝ) (i j:ι) (p:P ι) : pderiv i (dir V j p)=dir V j (pderiv i p) := by
  simp only [dir_apply,map_sum,Derivation.leibniz,pderiv_C,smul_zero,add_zero,smul_eq_mul]
  apply sum_congr rfl;intro k _;rw [MvPolynomial.pderiv_comm];ring
lemma lap_partial (V:Matrix ι ι ℝ) (i:ι) (p:P ι) : lap V (pderiv i p)=pderiv i (lap V p) := by
  simp only [lap_apply,map_sum,←partial_dir V i];apply sum_congr rfl;intro j _;rw [MvPolynomial.pderiv_comm]
lemma lap_dir (V:Matrix ι ι ℝ) (i:ι) (p:P ι) : lap V (dir V i p)=dir V i (lap V p) := by
  unfold dir;simp [LinearMap.sum_apply,map_sum,map_smul,lap_partial]
lemma lap_X (V:Matrix ι ι ℝ) (hV:V.IsSymm) (i:ι) (p:P ι) :
    lap V (X i*p)=X i*lap V p+(2:ℝ) • dir V i p := by
  have key (a:ι):pderiv a (dir V a (X i*p)) =
      C (V a i)*pderiv a p + X i*pderiv a (dir V a p) + (if a=i then dir V a p else 0) := by
    rw [dir_mul,dir_X,map_add,Derivation.leibniz,Derivation.leibniz]
    by_cases h:a=i
    · subst a;simp [smul_eq_mul];ring
    · simp [smul_eq_mul,pderiv_X_of_ne (Ne.symm h),h] <;> ring
  rw [lap_apply];simp_rw [key];simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,←mul_sum,←lap_apply]
  have vv (a:ι):V a i=V i a:=congrFun (congrFun hV i) a
  simp_rw [vv,←dir_apply];simp [two_smul];ring
def heat (V:Matrix ι ι ℝ) (n:ℕ) (p:P ι) := (lap V^n) p
lemma heat_succ (V:Matrix ι ι ℝ) (n:ℕ) (p:P ι) : heat V (n+1) p=lap V (heat V n p) := by rw [heat,pow_succ',Module.End.mul_apply];rfl
lemma heat_dir (V:Matrix ι ι ℝ) (i:ι) (n:ℕ) (p:P ι) : heat V n (dir V i p)=dir V i (heat V n p) := by
  induction n with
  | zero => simp [heat]
  | succ n ih=>rw [heat_succ,heat_succ,ih,lap_dir]
lemma heat_X (V:Matrix ι ι ℝ) (hV:V.IsSymm) (i:ι) (n:ℕ) (p:P ι) :
    heat V (n+1) (X i*p)=X i*heat V (n+1) p+(2*((n:ℝ)+1)) • dir V i (heat V n p) := by
  induction n with
  | zero => simpa [heat] using lap_X V hV i p
  | succ n ih =>
    rw [heat_succ V (n+1),ih,map_add,map_smul,lap_X V hV,lap_dir,←heat_succ,←heat_succ,add_assoc,←add_smul]
    push_cast;ring_nf


def wick (V:Matrix ι ι ℝ) (n:ℕ) : P ι→ₗ[ℝ]ℝ :=
  ((2:ℝ)^n*(n.factorial:ℝ))⁻¹ • (aeval (fun _:ι=>(0:ℝ))).toLinearMap.comp (lap V^n)
lemma wick_apply (V:Matrix ι ι ℝ) (n:ℕ) (p:P ι) :
    wick V n p=(aeval (fun _:ι=>(0:ℝ)) (heat V n p))/(2^n*(n.factorial:ℝ)) := by
  unfold wick heat;simp [div_eq_inv_mul]
lemma wick_Cmul (V:Matrix ι ι ℝ) (n:ℕ) (c:ℝ) (p:P ι) : wick V n (C c*p)=c*wick V n p := by
  rw [show C c*p=c • p by simp [Algebra.smul_def,algebraMap_eq],map_smul];rfl
lemma ibp (V:Matrix ι ι ℝ) (hV:V.IsSymm) (n:ℕ) (i:ι) (p:P ι) :
    wick V (n+1) (X i*p)=wick V n (dir V i p) := by
  rw [wick_apply,wick_apply,heat_X V hV,heat_dir,map_add,map_mul,map_smul,aeval_X,zero_mul,zero_add,smul_eq_mul,Nat.factorial_succ,pow_succ]
  push_cast;field_simp <;> ring
@[simp] lemma wick0 (V:Matrix ι ι ℝ) (p:P ι) : wick V 0 p=aeval (fun _:ι=>(0:ℝ)) p := by simp [wick_apply,heat]
@[simp] lemma wick_one_succ (V:Matrix ι ι ℝ) (n:ℕ) : wick V (n+1) 1=0 := by
  rw [wick_apply,heat,pow_succ,Module.End.mul_apply,lap_apply];simp [dir_apply]
def word (l:List ι):P ι := (l.map X).prod
def removeOne {α:Type*} : List α→List (α×List α)
  | []=>[]
  | a::l=>(a,l)::(removeOne l).map (fun r=>(r.1,a::r.2))
lemma list_left {R:Type*} [Semiring R] {α:Type*} (l:List α) (c:R) (f:α→R) :
    c*(l.map f).sum=(l.map (fun x=>c*f x)).sum := by induction l <;> simp [*,mul_add]
lemma dir_word (V:Matrix ι ι ℝ) (i:ι) (l:List ι) : dir V i (word l) =
    ((removeOne l).map (fun r=>C (V i r.1)*word r.2)).sum := by
  induction l with
  | nil=>simp [word,removeOne,dir_apply]
  | cons x l ih =>
    rw [show word (x::l)=X x*word l from rfl,dir_mul,dir_X,ih,list_left]
    simp [word,removeOne,List.map_map,Function.comp_def,mul_left_comm]
def labeledMoment (V:Matrix ι ι ℝ) : ℕ→List ι→ℝ
  | 0,[]=>1
  | 0,_::_=>0
  | _+1,[]=>0
  | n+1,a::l=>((removeOne l).map (fun r=>V a r.1*labeledMoment V n r.2)).sum
/-- Equality to the standard labeled Wick recursion, without any axiom about Gaussian functionals. -/
theorem wick_is_pairings (V:Matrix ι ι ℝ) (hV:V.IsSymm) (n:ℕ) (l:List ι) :
    wick V n (word l)=labeledMoment V n l := by
  induction n generalizing l with
  | zero => cases l <;> simp [word,labeledMoment]
  | succ n ih=>
    cases l with
    | nil => simp [word,labeledMoment]
    | cons a l =>
      rw [show word (a::l)=X a*word l from rfl,ibp V hV,dir_word,map_list_sum]
      simp [labeledMoment,List.map_map,Function.comp_def,wick_Cmul,ih]


def quad (M:Matrix ι ι ℝ) : P ι := ∑i,∑j,C (M i j)*(X i*X j)
lemma dir_quad (V M:Matrix ι ι ℝ) (hM:M.IsSymm) (i:ι) :
    dir V i (quad M)=2 • (∑j,C ((V*M) i j)*X j) := by
  have cMul (a:ℝ) (p:P ι):dir V i (C a*p)=C a*dir V i p := by
    rw [dir_mul];simp [dir_apply]
  have hh (a b:ι):M a b=M b a:=congrFun (congrFun hM b) a
  unfold quad;simp only [map_sum,cMul,dir_mul,dir_X,mul_add,sum_add_distrib,Matrix.mul_apply,map_mul,sum_mul]
  rw [sum_comm (f:=fun a b=>C (M a b)*(C (V i a)*X b))]
  rw [show (∑ a,∑b,C (M a b)*(X a*C (V i b)))=∑a,∑b,C (V i b)*C (M b a)*X a from by
    apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;rw [hh a b];ring]
  have eq (a b:ι):C (M b a)*(C (V i b)*X a)=C (V i b)*C (M b a)*X a :=by ring
  simp_rw [eq];simp [two_smul]
lemma dir_pow (V:Matrix ι ι ℝ) (i:ι) (n:ℕ) (p:P ι) :
    dir V i (p^(n+1))=C ((n:ℝ)+1)*(p^n*dir V i p) := by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ p (n+1),dir_mul,ih,pow_succ p n];push_cast;simp only [map_add,map_one];ring
def genCoeff (V M:Matrix ι ι ℝ) (n:ℕ) := wick V n (quad M^n)/(n.factorial:ℝ)
def openCoeff (V M:Matrix ι ι ℝ) (n:ℕ) (i j:ι) := wick V (n+1) ((X i*X j)*quad M^n)/(n.factorial:ℝ)
@[simp] lemma gen_zero (V M:Matrix ι ι ℝ) : genCoeff V M 0=1 := by simp [genCoeff]
lemma open_zero (V M:Matrix ι ι ℝ) (hV:V.IsSymm) (i j:ι) : openCoeff V M 0 i j=V i j := by
  simp only [openCoeff,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [ibp V hV 0,dir_X,wick0];simp
lemma next_gen (V M:Matrix ι ι ℝ) (n:ℕ) :
    ((n:ℝ)+1)*genCoeff V M (n+1)=∑i,∑j,M i j*openCoeff V M n i j := by
  unfold genCoeff;rw [pow_succ' (quad M) n]
  have e (p:P ι) : quad M*p = ∑i,∑j,C (M i j)*((X i*X j)*p) := by
    unfold quad;simp only [sum_mul,mul_assoc]
  rw [e,map_sum];simp_rw [map_sum,wick_Cmul]
  rw [Nat.factorial_succ];push_cast;unfold openCoeff
  simp only [←mul_div_assoc,←sum_div];field_simp
lemma next_open (V M:Matrix ι ι ℝ) (hV:V.IsSymm) (hM:M.IsSymm) (n:ℕ) (i j:ι) :
    openCoeff V M (n+1) i j=V i j*genCoeff V M (n+1)+
      2*∑k,(V*M) i k*openCoeff V M n k j := by
  have key : dir V i (X j*quad M^(n+1))=C (V i j)*quad M^(n+1)+
      C (2*((n:ℝ)+1))*∑k,C ((V*M) i k)*((X k*X j)*quad M^n) := by
    rw [dir_mul,dir_X,dir_pow,dir_quad V M hM];congr 1
    simp only [two_smul,mul_add,mul_sum,C.map_mul,C.map_add]
    simp only [←sum_add_distrib];apply sum_congr rfl;intro k _;push_cast;simp only [map_ofNat,map_one];ring
  rw [openCoeff,mul_assoc (X i),ibp V hV,key,map_add,wick_Cmul,wick_Cmul,map_sum]
  simp_rw [wick_Cmul];unfold genCoeff openCoeff
  rw [add_div];congr 1
  · ring
  · rw [Nat.factorial_succ];push_cast
    simp only [←mul_div_assoc,←sum_div];field_simp


def opens (V M:Matrix ι ι ℝ) (n:ℕ) : Matrix ι ι ℝ := openCoeff V M n
def transfer (V M:Matrix ι ι ℝ) : Matrix ι ι ℝ := (2:ℝ) • (V*M)
lemma opens_symm (V M:Matrix ι ι ℝ) (n:ℕ) (i j:ι) : opens V M n i j=opens V M n j i := by
  unfold opens openCoeff;rw [mul_comm (X i) (X j)]
lemma opens_matrix (V M:Matrix ι ι ℝ) (hV:V.IsSymm) (hM:M.IsSymm) (n:ℕ) :
    opens V M (n+1)=genCoeff V M (n+1) • V+transfer V M*opens V M n := by
  ext i j;rw [Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,transfer]
  simp only [opens,Matrix.smul_apply,smul_eq_mul];rw [next_open V M hV hM];simp only [mul_assoc,mul_sum];ring
lemma opens_all (V M:Matrix ι ι ℝ) (hV:V.IsSymm) (hM:M.IsSymm) (n:ℕ) :
    opens V M n=∑r∈range (n+1),genCoeff V M (n-r) • (transfer V M^r *V) := by
  induction n with
  | zero =>
    simp only [zero_add,range_one,sum_singleton,tsub_self,gen_zero,pow_zero,Matrix.one_mul,one_smul]
    ext i j;exact open_zero V M hV i j
  | succ n ih =>
    rw [opens_matrix V M hV hM,ih,mul_sum,sum_range_succ' (f:=fun r=>genCoeff V M (n+1-r) • (transfer V M^r*V))]
    simp only [Nat.sub_zero,pow_zero,Matrix.one_mul,Nat.add_sub_add_right]
    rw [add_comm];congr 1;apply sum_congr rfl;intro i _
    rw [Matrix.mul_smul,pow_succ',Matrix.mul_assoc]
lemma next_trace (V M:Matrix ι ι ℝ) (n:ℕ) :
    ((n:ℝ)+1)*genCoeff V M (n+1)=(M*opens V M n).trace := by
  rw [next_gen];unfold Matrix.trace;apply sum_congr rfl;intro i _
  change _=∑j,M i j*opens V M n j i
  apply sum_congr rfl;intro j _;rw [opens_symm V M n j i];rfl
lemma trace_cycle (V M:Matrix ι ι ℝ) (r:ℕ) :
    2*(M*(transfer V M^r*V)).trace=(transfer V M^(r+1)).trace := by
  rw [pow_succ'];nth_rw 2 [transfer];rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  congr 1;rw [Matrix.trace_mul_cycle];exact Matrix.trace_mul_comm _ _
lemma trace_rec (V M:Matrix ι ι ℝ) (hV:V.IsSymm) (hM:M.IsSymm) (n:ℕ) :
    2*(((n:ℝ)+1)*genCoeff V M (n+1))=∑r∈range (n+1),
      (transfer V M^(r+1)).trace*genCoeff V M (n-r) := by
  rw [next_trace,opens_all V M hV hM,mul_sum,Matrix.trace_sum,mul_sum]
  apply sum_congr rfl;intro r _
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,←trace_cycle];ring
def gaussianSeries (V M:Matrix ι ι ℝ) : PowerSeries ℝ := PowerSeries.mk (genCoeff V M)
def traceSeries (V M:Matrix ι ι ℝ) : PowerSeries ℝ := PowerSeries.mk (fun n=>(transfer V M^(n+1)).trace)
open PowerSeries
/-- The full labeled Wick series for an arbitrary finite symmetric real covariance and
quadratic source, including indefinite covariances, obeys the Gaussian determinant ODE. -/
theorem wick_quadratic_ode (V M:Matrix ι ι ℝ) (hV:V.IsSymm) (hM:M.IsSymm) :
    2*PowerSeries.derivative (gaussianSeries V M)=traceSeries V M*gaussianSeries V M := by
  ext n
  rw [coeff_ofNat_mul,coeff_derivative,PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b=>PowerSeries.coeff a (traceSeries V M)*PowerSeries.coeff b (gaussianSeries V M))]
  simp only [gaussianSeries,traceSeries,coeff_mk]
  rw [mul_comm (genCoeff ..)];exact trace_rec V M hV hM n
#print axioms wick_is_pairings
#print axioms wick_quadratic_ode

end
end AdS4CFT3.GaussianWickQuadratic
