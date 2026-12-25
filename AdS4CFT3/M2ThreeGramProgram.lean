import AdS4CFT3.M2ExecutableMoment
/-! # Certified computable finite trace/Gram arithmetic for the interacting three-brane measure -/
namespace AdS4CFT3.M2ThreeGramProgram
open M2MatrixWard M2CubicPrimitive M2RankThreeMixed M2ThreeGapMoments M2RationalJets M2ExecutableMoment M2RankThreeMomentField MvPolynomial Finset
open scoped BigOperators
universe u
/-- Evaluation of a sparse rational linear combination. -/
def combo {A V:Type*} [AddCommMonoid V] [Module ℚ V] (f:A→V):List (A×ℚ)→V
| []=>0
| t::l=>t.2 • f t.1+combo f l
def put {A:Type*} [DecidableEq A] (e:A) (c:ℚ):List (A×ℚ)→List (A×ℚ)
| []=>[(e,c)]
| t::l=>if e=t.1 then (e,c+t.2)::l else t::put e c l
def collapse {A:Type*} [DecidableEq A]:List (A×ℚ)→List (A×ℚ)
| []=>[]
| t::l=>put t.1 t.2 (collapse l)
lemma put_ok {A V:Type*} [DecidableEq A] [AddCommMonoid V] [Module ℚ V] (f:A→V) (e:A) (a:ℚ) (l:List (A×ℚ)):
    combo f (put e a l)=a • f e+combo f l:=by
  induction l with
  | nil=>simp [put,combo]
  | cons t l ih=>by_cases h:e=t.1
                 · simp [put,h,combo,add_smul,add_assoc]
                 · simp [put,h,combo,ih,add_left_comm]
lemma collapse_ok {A V:Type*} [DecidableEq A] [AddCommMonoid V] [Module ℚ V] (f:A→V) (l:List (A×ℚ)):
    combo f (collapse l)=combo f l:=by induction l with | nil=>rfl | cons t l ih=>rw [collapse,put_ok,ih,combo]
lemma combo_map {A V W:Type*} [AddCommMonoid V] [Module ℚ V] [AddCommMonoid W] [Module ℚ W]
    (L:V→ₗ[ℚ]W) (f:A→V) (l:List (A×ℚ)):L (combo f l)=combo (fun x=>L (f x)) l:=by
  induction l with | nil=>simp [combo] | cons t l ih=>rw [combo,map_add,map_smul,ih,combo]
lemma combo_join {A V:Type*} [AddCommMonoid V] [Module ℚ V] (f:A→V)(a b:List (A×ℚ)):combo f (a++b)=combo f a+combo f b:=by
  induction a with | nil=>simp [combo] | cons x xs ih=>simp [combo,ih,add_assoc]
abbrev Key:=Color 3→ℕ
abbrev Rows:=List (Key×ℚ)
noncomputable def idx (e:Key):Index 3:=Finsupp.equivFunOnFinite.symm e
lemma idx_at (e:Key) (c:Color 3):idx e c=e c:=congrFun (Finsupp.equivFunOnFinite.apply_symm_apply e) c
lemma idx_add (e d:Key):idx (e+d)=idx e+idx d:=by ext c;simp only [idx_at,Finsupp.add_apply,Pi.add_apply]
lemma idx_inj {e d:Key}:idx e=idx d ↔ e=d:=Finsupp.equivFunOnFinite.symm.injective.eq_iff
noncomputable def symbol (e:Key):QP:=monomial (idx e) 1
noncomputable def interpret:Rows→QP:=combo symbol
def lookup (e:Key):Rows→ℚ
| []=>0
| t::l=>(if e=t.1 then t.2 else 0)+lookup e l
lemma read_key(e:Key)(l:Rows):(interpret l).coeff (idx e)=lookup e l:=by
  induction l with
  | nil=>simp [interpret,combo,lookup]
  | cons t l ih=>
    change (t.2 • symbol t.1+interpret l).coeff (idx e)=_
    rw [symbol,smul_monomial];simp [lookup,AddMonoidAlgebra.coeff_add,coeff_monomial,idx_inj,ih]
def fact (e:Key):ℕ:=∏i:Fin 3,∏j:Fin 3,(e (i,j)).factorial
lemma fact_eq (e:Key):factorialW (idx e)=fact e:=by simp [factorialW,fact,Fintype.prod_prod_type,idx_at]
abbrev Shape:=ℕ×ℕ×ℕ
def shape (e:Key):Shape:=(e (0,1)+e (1,0),e (1,2)+e (2,1),e (0,2)+e (2,0))
def terms (a b:Rows):List (Shape×ℚ):=a.map fun t=>(shape t.1,t.2*lookup t.1 b*fact t.1)
def raw (u:Shape):Triple:=run u.1 u.2.1 u.2.2
/-- Both collation stages are exact; each distinct radial shape is integrated only once. -/
def solve (a b:Rows):Triple:=combo raw (collapse (terms (collapse a) (collapse b)))
noncomputable def weigh (g:QP):QP→ₗ[ℚ]Triple:=
  (Finsupp.linearCombination ℚ (fun e:Index 3=> (g.coeff e*(factorialW e:ℚ)) •
    certificate (e01 e) (e12 e) (e02 e))).comp (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
lemma weigh_eq (f g:QP):gramCertificate f g=weigh g f:=by
  unfold gramCertificate weigh;simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,Finsupp.linearCombination_apply,Finsupp.sum,smul_smul]
  apply sum_congr rfl;intro e _;unfold factor;congr 1
  change f.coeff e*g.coeff e*(factorialW e:ℚ)=f.coeff e*(g.coeff e*(factorialW e:ℚ));ring
lemma weigh_symbol (g:QP) (e:Key):weigh g (symbol e)=
    (g.coeff (idx e)*(fact e:ℚ)) • certificate (shape e).1 (shape e).2.1 (shape e).2.2:=by
  change Finsupp.linearCombination ℚ _ (Finsupp.single (idx e) 1)=_
  simp only [Finsupp.linearCombination_single,one_smul,fact_eq,e01,e12,e02,idx_at,shape]
lemma reduce_real (a b:Rows):realize (gramCertificate (interpret a) (interpret b))=realize (combo raw (terms a b)):=by
  rw [weigh_eq]
  induction a with
  | nil=>simp [interpret,combo,terms]
  | cons t l ih=>
    change realize (weigh _ (t.2 • symbol t.1+interpret l))=
      realize ((t.2*lookup t.1 b*fact t.1) • raw (shape t.1)+combo raw (terms l b))
    rw [map_add,map_smul,weigh_symbol,read_key,map_add,map_smul,map_smul,map_add,map_smul,ih]
    rw [←all_moments,raw,←exact_run]
    simp [Algebra.smul_def];ring
/-- This computes the exact physical norm/overlap of the pair of microscopic matrix polynomials. -/
theorem solve_correct (a b:Rows) (ha:Neutral (interpret a)):
    paired (realify (interpret a)) (realify (interpret b))=realize (solve a b)/(12*Real.pi*(Real.pi-3)):=by
  rw [all_neutral _ _ ha,solve,collapse_ok,←reduce_real]
  simp [interpret,collapse_ok]
#print axioms solve_correct

def timesRow (a:Key×ℚ) (b:Rows):Rows:=b.map fun t=>(a.1+t.1,a.2*t.2)
def multiply (a b:Rows):Rows:=collapse (a.flatMap fun t=>timesRow t b)
lemma symbol_add (e d:Key):symbol (e+d)=symbol e*symbol d:=by
  rw [symbol,symbol,symbol,monomial_mul_monomial,idx_add,mul_one]
lemma trow (a:Key×ℚ) (b:Rows):interpret (timesRow a b)=(a.2 • symbol a.1)*interpret b:=by
  induction b with
  | nil=>simp [timesRow,interpret,combo]
  | cons x xs ih=>
    change (a.2*x.2) • symbol (a.1+x.1)+interpret (timesRow a xs)=(a.2 • symbol a.1)*(x.2 • symbol x.1+interpret xs)
    rw [ih,symbol_add,mul_add];simp only [smul_mul_assoc,mul_smul_comm,smul_smul];rw [mul_comm a.2 x.2]
lemma mul_ok (a b:Rows):interpret (multiply a b)=interpret a*interpret b:=by
  rw [multiply,interpret,collapse_ok]
  change interpret _=_
  induction a with
  | nil=>simp [interpret,combo]
  | cons t l ih=>
    change combo symbol (timesRow t b++l.flatMap (fun a=>timesRow a b))=(t.2 • symbol t.1+interpret l)*interpret b
    rw [combo_join,show combo symbol (timesRow t b)=_ from trow t b]
    change _+interpret (l.flatMap (fun a=>timesRow a b))=_;rw [ih,add_mul];rfl
def unitKey (c:Color 3):Key:=fun i=>if i=c then 1 else 0
def xrow (i j:Fin 3):Rows:=[(unitKey (i,j),1)]
lemma symbol_unit (c:Color 3):symbol (unitKey c)=X c:=by
  have he:idx (unitKey c)=Finsupp.single c 1:=by ext d;simp [idx_at,unitKey,Finsupp.single_apply,eq_comm]
  rw [symbol,he];rfl
lemma xrow_ok (i j:Fin 3):interpret (xrow i j)=X (i,j):=by simp [interpret,xrow,combo,symbol_unit]
def scalarI (e:Key) (c:ℚ):Rows:=[(e,c)]
def fmat (i j:Fin 3):Rows:=xrow i j++(if i=j then [(unitKey (0,0),-1/3),(unitKey (1,1),-1/3),(unitKey (2,2),-1/3)] else [])
lemma field_ok (i j:Fin 3):interpret (fmat i j)=tracelessQ i j:=by
  simp only [fmat,interpret,combo_join,show combo symbol (xrow i j)=X (i,j) from xrow_ok i j]
  by_cases he:i=j
  · subst j;rw [tracelessQ,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    simp [genericQ,Matrix.trace_fin_three,combo,symbol_unit,Algebra.smul_def,algebraMap_eq,neg_div] <;>ring
  · simp [he,combo,tracelessQ,genericQ,Matrix.one_apply]
def identity (i j:Fin 3):Rows:=if i=j then [(0,1)] else []
lemma identity_ok (i j:Fin 3):interpret (identity i j)=(1:Mat 3 QP) i j:=by
  have hz:idx 0=0:=by ext c;simp [idx_at]
  by_cases he:i=j <;>simp [he,identity,interpret,combo,symbol,hz,Matrix.one_apply]
def powerRows:(d:ℕ)→Fin 3→Fin 3→Rows
| 0,i,j=>identity i j
| d+1,i,j=>collapse (multiply (powerRows d i 0) (fmat 0 j)++multiply (powerRows d i 1) (fmat 1 j)++
    multiply (powerRows d i 2) (fmat 2 j))
lemma power_ok (d:ℕ) (i j:Fin 3):interpret (powerRows d i j)=(tracelessQ^d) i j:=by
  induction d generalizing i j with
  | zero=>rw [powerRows,pow_zero,identity_ok]
  | succ d ih=>
    rw [powerRows];simp only [interpret,collapse_ok,combo_join]
    change interpret (multiply _ _)+interpret (multiply _ _)+interpret (multiply _ _)=_
    rw [mul_ok,mul_ok,mul_ok,ih,ih,ih,field_ok,field_ok,field_ok,pow_succ,Matrix.mul_apply]
    simp [Fin.sum_univ_succ];ring
def traceRows (d:ℕ):Rows:=collapse (powerRows d 0 0++powerRows d 1 1++powerRows d 2 2)
theorem trace_ok (d:ℕ):interpret (traceRows d)=tau d:=by
  simp only [traceRows,interpret,collapse_ok,combo_join]
  change interpret (powerRows d 0 0)+interpret (powerRows d 1 1)+interpret (powerRows d 2 2)=_
  rw [power_ok,power_ok,power_ok,tau,Matrix.trace_fin_three] <;>ring
def one:Rows:=[(0,1)]
lemma one_ok:interpret one=1:=by
  have hz:idx 0=0:=by ext c;simp [idx_at]
  simp [one,interpret,combo,symbol,hz]
def traceProduct:List ℕ→Rows
| []=>one
| d::l=>multiply (traceRows d) (traceProduct l)
theorem product_ok (l:List ℕ):interpret (traceProduct l)=(l.map tau).prod:=by
  induction l with | nil=>simp [traceProduct,one_ok] | cons d l ih=>rw [traceProduct,mul_ok,trace_ok,ih];rfl
lemma product_neutral (l:List ℕ):Neutral (interpret (traceProduct l)):=by
  rw [product_ok]
  induction l with
  | nil=>simp only [List.map_nil,List.prod_nil];exact isWeightedHomogeneous_one _ _
  | cons d l ih=>simp only [List.map_cons,List.prod_cons];change IsWeightedHomogeneous charge _ 0;simpa only [add_zero] using (tau_neutral d).mul ih
def tracePair (l r:List ℕ):Triple:=solve (traceProduct l) (traceProduct r)
theorem trace_pair_correct (l r:List ℕ):
    paired ((l.map (M2FiniteCenter.rel 3)).prod) ((r.map (M2FiniteCenter.rel 3)).prod)=
    realize (tracePair l r)/(12*Real.pi*(Real.pi-3)):=by
  have h(s:List ℕ):realify (interpret (traceProduct s))=(s.map (M2FiniteCenter.rel 3)).prod:=by
    rw [product_ok,map_list_prod,List.map_map];simp [Function.comp_def,tau_real]
  rw [←h,←h];exact solve_correct _ _ (product_neutral _)
#print axioms trace_pair_correct

end AdS4CFT3.M2ThreeGramProgram

