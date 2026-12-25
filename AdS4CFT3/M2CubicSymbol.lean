import AdS4CFT3.M2CubicContact
import AdS4CFT3.M2RankThreeCoupling
/-! # Classical symbol of the rank-three cubic–cubic protected commutator -/
namespace AdS4CFT3.M2CubicSymbol
noncomputable section
open M2MatrixWard M2CubicPrimitive M2CubicContact M2TraceExclusion MeasureTheory
abbrev Mat3:=Matrix (Fin 3) (Fin 3) ℝ
def raw (A:Mat3) (l:List (Color 3)):ℝ:=(l.map (fun c=>A c.1 c.2)).sum
lemma symbol_eval (A:Mat3) (l:List (Color 3)):atMat A (linearSymbol l)=raw A l:=by
  rw [linearSymbol,map_list_sum,List.map_map,raw];apply congrArg List.sum;apply List.map_congr_left;intro c _;simp [atMat]
lemma scalar_cubes (A:Mat3):trPower A 3=book rows (fun r=>(raw A r.2)^3):=by
  have h:=congrArg (atMat A) primitive_cubes
  change atMat A (trPower (generic 3) 3)=_ at h
  have hh:(generic 3).map (atMat A)=A:=by ext i j;simp [generic,atMat,Matrix.map_apply]
  rw [map_trPower,hh] at h
  rw [h,symbol,map_list_sum,book,List.map_map];apply congrArg List.sum;apply List.map_congr_left;intro r _;simp [Function.comp_def,symbol_eval]
lemma raw_add (A B:Mat3) (l:List (Color 3)):raw (A+B) l=raw A l+raw B l:=by
  induction l with
  | nil=>simp [raw]
  | cons x xs ih=>change _+raw (A+B) xs=(_+raw A xs)+(_+raw B xs);rw [ih];simp only [Matrix.add_apply];ring
lemma raw_neg (A:Mat3) (l:List (Color 3)):raw (-A) l= -raw A l:=by
  induction l with
  | nil=>simp [raw]
  | cons x xs ih=>change _+raw (-A) xs= -(_+raw A xs);rw [ih];simp only [Matrix.neg_apply];ring
lemma strip_add (A B:Mat3):strip (A+B)=strip A+strip B:=by
  simp only [strip,Matrix.trace_add,mul_add,add_smul];abel
lemma strip_neg (A:Mat3):strip (-A)= -strip A:=by
  simp only [strip,Matrix.trace_neg,mul_neg,neg_smul];abel
lemma trace_mixed (X Y:Mat3):((X+Y)^3).trace-((X-Y)^3).trace-2*(Y^3).trace=6*(X^2*Y).trace:=by
  have he:((X+Y)^3-(X-Y)^3)-((Y^3)+(Y^3))=X*X*Y+X*X*Y+X*Y*X+X*Y*X+Y*X*X+Y*X*X:=by noncomm_ring
  have tr:=congrArg Matrix.trace he
  simp only [Matrix.trace_add,Matrix.trace_sub] at tr
  have u:(X*Y*X).trace=(X*X*Y).trace:=Matrix.trace_mul_cycle _ _ _
  have v:(Y*X*X).trace=(X*Y*X).trace:=Matrix.trace_mul_cycle _ _ _
  rw [v,u] at tr;rw [sq];linarith
lemma polar_matrix (A B:Mat3):trPower (A+B) 3-trPower (A-B) 3-2*trPower B 3=6*((strip A)^2*strip B).trace:=by
  simpa only [trPower,sub_eq_add_neg,strip_add,strip_neg] using trace_mixed (strip A) (strip B)
lemma book_subreal (l:List Row) (f g:Row→ℝ):book l (fun r=>f r-g r)=book l f-book l g:=by
  have h:=book_add l f (fun r=>(-1:ℝ) • g r)
  rw [book_smul] at h;simpa only [neg_one_smul,sub_eq_add_neg] using h
theorem first_variation (A B:Mat3):book rows (fun r=>raw A r.2^2*raw B r.2)=((strip A)^2*strip B).trace:=by
  have t:=polar_matrix A B
  rw [show A-B=A+ -B by rw [sub_eq_add_neg]] at t;simp only [scalar_cubes,raw_add,raw_neg] at t
  have w (a b:ℝ):(a+b)^3-(a+-b)^3-2*b^3=6*(a^2*b):=by ring
  have h:book rows (fun r=>(raw A r.2+raw B r.2)^3-(raw A r.2+-raw B r.2)^3-(2:ℝ) • (raw B r.2)^3)=
      (6:ℝ) • book rows (fun r=>raw A r.2^2*raw B r.2):=by rw [←book_smul];apply congrArg _;funext r;exact w _ _
  rw [book_subreal,book_subreal,book_smul] at h
  simp only [smul_eq_mul] at h;linarith
def pulse (l:List (Color 3)):Mat3:=(l.map (fun c=>Matrix.single c.2 c.1 (1:ℝ))).sum
lemma pulse_at (l:List (Color 3)) (i j:Fin 3):pulse l i j=(l.count (j,i):ℕ):=by
  induction l with
  | nil=>simp [pulse]
  | cons a l ih=>
    change (Matrix.single a.2 a.1 (1:ℝ)+pulse l) i j=_
    rw [Matrix.add_apply,ih,List.count_cons]
    rcases a with ⟨a,b⟩;rw [Matrix.single_apply];by_cases ha:a=j <;>by_cases hb:b=i
    · subst a;subst b;simp;ring
    · subst a;simp [hb,Ne.symm hb]
    · subst b;simp [ha,Ne.symm ha]
    · simp [ha,hb,Ne.symm ha,Ne.symm hb]
lemma overlap_eval (l k:List (Color 3)):raw (pulse k) l=(overlaps l k:ℝ):=by
  induction l with
  | nil=>simp [raw,overlaps]
  | cons a l ih=>change pulse k _ _+raw (pulse k) l=↑((k.count a.swap:ℤ)+overlaps l k);rw [pulse_at,ih];push_cast;rfl
lemma pulse_pair (U:Mat3) (l:List (Color 3)):(U*pulse l).trace=raw U l:=by
  induction l with
  | nil=>simp [pulse,raw]
  | cons a l ih=>change (U*(Matrix.single a.2 a.1 (1:ℝ)+pulse l)).trace=_+raw U l;rw [mul_add,Matrix.trace_add,ih,Matrix.trace_mul_single];simp
lemma self_pair (U V:Mat3):(U*strip V).trace=(strip U*V).trace:=by
  simp [strip,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul];ring
lemma strip_twice (U:Mat3):strip (strip U)=strip U:=by
  change strip U-((algebraMap ℝ ℝ ((3:ℝ)⁻¹))*(strip U).trace) • 1=strip U
  rw [strip_tr _ (by decide)];simp
lemma book_zero (l:List Row):book l (fun _=>(0:ℝ))=0:=by induction l with | nil=>rfl | cons t l ih=>rw [book_cons,ih,smul_zero,zero_add]
lemma transpose_sum (l k:List Row) (f:Row→Row→ℝ):book l (fun a=>book k (f a))=book k (fun b=>book l (fun a=>f a b)):=by
  induction l with
  | nil=>simp only [book_nil,book_zero]
  | cons x l ih=>simp only [book_cons,book_add,book_smul,ih]
lemma book_mul (l:List Row) (c:ℝ) (f:Row→ℝ):book l (fun a=>c*f a)=c*book l f:=book_smul _ _ _
lemma classical_order (x y:ℝ):quartic x y=x^2*y^2:=by unfold quartic;simp only [smul_eq_mul];ring
/-- The ordinary commuting-matrix specialization of the exact Weyl-ordered expression
uses the trace-free color projector, not just tr(X²Y²). -/
theorem projected_symbol (A B:Mat3):
    quarticForm (raw A) (raw B)=
    ((strip A)^2*(strip B)^2).trace-(1/3:ℝ)*((strip A)^2).trace*((strip B)^2).trace:=by
  let U:Mat3:=(strip A)^2
  let V:Mat3:=(strip B)^2
  have w (a b:Row):(overlaps a.2 b.2:ℝ) • quartic (raw A a.2) (raw B b.2)=
      (raw B b.2)^2*((raw A a.2)^2*raw (pulse b.2) a.2):=by rw [classical_order,overlap_eval,smul_eq_mul];ring
  unfold quarticForm doubleBook;rw [transpose_sum];simp_rw [w,book_mul,first_variation A,self_pair,pulse_pair]
  rw [first_variation B];change (V*strip (strip U)).trace=_
  rw [strip_twice,strip,mul_sub,Matrix.trace_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,Matrix.trace_mul_comm V U]
  change (U*V).trace-_=(U*V).trace-_;simp;ring
lemma traceless_four (U:Mat3) (ht:U.trace=0):2*(U^4).trace=(U^2).trace^2:=by
  have a:=real_newton U 0;have b:=real_newton U 1;have d:=real_newton U 3
  have h4:minor U 4=0:=minor_large _ (by decide)
  norm_num [Finset.sum_range_succ,ht,h4] at a b d
  rw [a] at d;simp only [mul_zero,add_zero,zero_add] at d;rw [d,b];ring
lemma fourth_mixed (X Y:Mat3):
    ((X+Y)^4).trace+((X-Y)^4).trace-2*(X^4).trace-2*(Y^4).trace=
    8*(X^2*Y^2).trace+4*(X*Y*X*Y).trace:=by
  have h:(X+Y)^4+(X-Y)^4-(X^4+X^4)-(Y^4+Y^4)=
    (X*X*Y*Y+X*Y*Y*X+Y*Y*X*X+Y*X*X*Y+X*Y*X*Y+Y*X*Y*X)+
    (X*X*Y*Y+X*Y*Y*X+Y*Y*X*X+Y*X*X*Y+X*Y*X*Y+Y*X*Y*X):=by noncomm_ring
  have t:=congrArg Matrix.trace h
  have rot (a b c d:Mat3):(a*b*c*d).trace=(d*a*b*c).trace:=by rw [Matrix.trace_mul_comm (a*b*c) d];simp only [Matrix.mul_assoc]
  have h₁:=rot X Y Y X;have h₂:=rot Y Y X X;have h₃:=rot Y X X Y;have h₄:=rot Y X Y X
  simp only [Matrix.trace_add,Matrix.trace_sub,h₁,h₂,h₃,h₄] at t
  rw [sq,sq,←Matrix.mul_assoc];linarith
lemma square_mixed (X Y:Mat3):((X+Y)^2).trace=(X^2).trace+2*(X*Y).trace+(Y^2).trace:=by
  simp only [sq,add_mul,mul_add,Matrix.trace_add,Matrix.trace_mul_comm Y X];ring
lemma commutator_square (X Y:Mat3):
    ((X*Y-Y*X)^2).trace=2*((X*Y*X*Y).trace-(X^2*Y^2).trace):=by
  have h:(X*Y-Y*X)^2=X*Y*X*Y+Y*X*Y*X-X*Y*Y*X-Y*X*X*Y:=by noncomm_ring
  rw [h,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_add]
  have rot (a b c d:Mat3):(a*b*c*d).trace=(d*a*b*c).trace:=by rw [Matrix.trace_mul_comm (a*b*c) d];simp only [Matrix.mul_assoc]
  rw [rot Y X Y X,rot X Y Y X,rot Y X X Y,rot Y Y X X,rot X Y Y X,sq X,sq Y,←Matrix.mul_assoc];ring
/-- Rank-three trace identities isolate the actual classical moment-map obstruction.
No diagonalization, commutativity of the physical oscillators, or quantum reduction is assumed. -/
theorem moment_map_obstruction (X Y:Mat3) (hx:X.trace=0) (hy:Y.trace=0):
  (X^2*Y^2).trace-(1/3:ℝ)*(X^2).trace*(Y^2).trace=
  (2*(X*Y).trace^2-(X^2).trace*(Y^2).trace-((X*Y-Y*X)^2).trace)/6:=by
  have p:=traceless_four (X+Y) (by simp [hx,hy])
  have m:=traceless_four (X-Y) (by simp [hx,hy])
  have x:=traceless_four X hx;have y:=traceless_four Y hy
  have cross:=fourth_mixed X Y
  rw [square_mixed] at p
  rw [show ((X-Y)^2).trace=(X^2).trace-2*(X*Y).trace+(Y^2).trace by
    rw [sub_eq_add_neg,square_mixed];simp [Matrix.mul_neg];ring] at m
  rw [commutator_square];linear_combination (p+m-2*x-2*y-2*cross)/24
theorem commuting_branch (A B:Mat3) (h:Commute (strip A) (strip B)):
  quarticForm (raw A) (raw B)=(2*(strip A*strip B).trace^2-((strip A)^2).trace*((strip B)^2).trace)/6:=by
  rw [projected_symbol,moment_map_obstruction _ _ (strip_tr _ (by decide)) (strip_tr _ (by decide)),h.eq];simp
#print axioms moment_map_obstruction
#print axioms commuting_branch
/-- The one-flavor classical ADHM moment constraint need not force commutation.
Nevertheless its rank-one commutator is square-zero because its trace vanishes. -/
theorem framed_square_zero (X Y:Mat3) (i j:Fin 3→ℝ) (h:X*Y-Y*X=Matrix.vecMulVec i j):
    (X*Y-Y*X)^2=0:=by
  have htr:=congrArg Matrix.trace h
  rw [Matrix.trace_sub,Matrix.trace_mul_comm X Y,sub_self,Matrix.trace_vecMulVec] at htr
  have hv:j ⬝ᵥ i=0:=(dotProduct_comm _ _).trans htr.symm
  rw [h,sq,Matrix.vecMulVec_mul_vecMulVec,hv,zero_smul,Matrix.vecMulVec_zero]
theorem framed_branch (A B:Mat3) (i j:Fin 3→ℝ) (h:strip A*strip B-strip B*strip A=Matrix.vecMulVec i j):
  quarticForm (raw A) (raw B)=(2*(strip A*strip B).trace^2-((strip A)^2).trace*((strip B)^2).trace)/6:=by
  rw [projected_symbol,moment_map_obstruction _ _ (strip_tr _ (by decide)) (strip_tr _ (by decide)),framed_square_zero _ _ i j h]
  simp
#print axioms framed_branch
open M2GaugeKMS M2FlavorRotation M2FiniteCenter M2MatrixWard MesonPolarization
open M2RankThreeIntegral (exact_cubic_pairing)
lemma traceLift (z:Config 3) (p:Spinor):quant z p (generic 3).trace=(mat z p).trace:=by
  unfold Matrix.trace Matrix.diag;simp [generic,mat,quant_X]
lemma centered_traceR (z:Config 3) (p:Spinor):centered z p=trR z p 3:=by
  change quant z p (trPower (generic 3) 3)=_
  unfold trPower trR;rw [AddMonoidHom.map_trace]
  change (((strip (generic 3))^3).map (quant z p).toRingHom).trace=_
  rw [Matrix.map_pow];congr 2;apply Matrix.ext;intro i j
  unfold rmat
  rw [Matrix.map_apply,strip,Matrix.sub_apply,map_sub,Matrix.smul_apply,smul_eq_mul,map_mul,map_mul]
  simp only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
  rw [AlgHom.commutes,traceLift,relative_mask]
  by_cases h:i=j <;>simp [generic,quant_X,M,field,h,Matrix.one_apply,Algebra.algebraMap_eq_smul_one]
/-- Independently normalized KMS/Ward check on the primitive contact. -/
theorem fixed_quartic (z:Config 3):vacuum (quarticCurrent z e0 e1)=
    (ev z (pairedBC (primitive 3) (primitive 3))-40)/9:=by
  have small (A B C:Op 3) (h:A*B-B*A=(18:ℝ) • C+(80:ℝ) • (1:Op 3))
      (r:vacuum (B*A)= -vacuum (A*B)):vacuum C=(vacuum (A*B)-40)/9:=by
    have k:=congrArg vacuum h;rw [map_sub,map_add,map_smul,map_smul,r] at k
    have v:vacuum (1:Op 3)=1:=by simp [vacuum,atOne]
    rw [v] at k;simp only [smul_eq_mul] at k;linarith
  have hm:trR z e0 3∈LA z:=(closed_trace (rmat z e0) (rel_entry z e0) 3).1
  have order:=gauge_cycle (B:=trR z e0 3) z e1 3 hm
  rw [show (rmat z e1^3).trace=trR z e1 3 from rfl] at order
  have hc:=primitive_contact z e0 e1
  rw [centered_traceR z e0,centered_traceR z e1,show skew e0 e1=1 by norm_num [skew,e0,e1]] at hc
  simp only [one_pow,mul_one] at hc
  rw [←gram_trace];apply small _ _ _ hc;simpa only [show (-1:ℝ)^3= -1 by norm_num,neg_one_mul] using order
def quarticMean:ℝ:=(∫x:Config 3,QuantumGas.minor 1 x*vacuum (quarticCurrent (coord x) e0 e1))/den 3
theorem integrated_quartic:quarticMean=(77-25*Real.pi)/(3*(Real.pi-3)):=by
  let B:BC 3:=pairedBC (primitive 3) (primitive 3)
  have h:quarticMean=(paired (primitive 3) (primitive 3)-40)/9:=by
    have cong (x:Config 3):QuantumGas.minor 1 x*vacuum (quarticCurrent (coord x) e0 e1)=
        (1/9:ℝ)*(QuantumGas.minor 1 x*B (coord x))-(40/9:ℝ)*QuantumGas.minor 1 x:=by
      rw [fixed_quartic];change QuantumGas.minor 1 x*((B (coord x)-40)/9)=_;ring
    unfold quarticMean;simp_rw [cong]
    rw [integral_sub ((gap_integrable B).const_mul _) ((QuantumGas.minor_integrable (n:=3) (k:=1) (by decide)).const_mul _),integral_const_mul,integral_const_mul]
    change ((1/9)*(∫x:Config 3,QuantumGas.minor 1 x*B (coord x))-(40/9)*den 3)/den 3=
      ((∫x:Config 3,QuantumGas.minor 1 x*B (coord x))/den 3-40)/9
    field_simp [(den_pos 3).ne'] <;>ring
  rw [h,exact_cubic_pairing];have t:Real.pi-3≠0:=by linarith [Real.pi_gt_three]
  field_simp [t];ring
#print axioms fixed_quartic
#print axioms integrated_quartic
#print axioms first_variation
#print axioms projected_symbol
end
end AdS4CFT3.M2CubicSymbol
