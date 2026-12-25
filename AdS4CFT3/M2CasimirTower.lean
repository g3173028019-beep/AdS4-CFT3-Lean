import AdS4CFT3.M2GaugeReduction
/-! # Normal ordering of the reverse one-framing cap and all-power adjoint color traces -/
namespace AdS4CFT3.M2CasimirTower
noncomputable section
open Finset MvPolynomial M2GasLoopIBP M2FramingWick M2ColorTestAlgebra M2NonabelianWard M2GaugeCovariants M2GaugeReduction
open M2FramingWick.Letter
open scoped BigOperators
variable {n:ℕ}
abbrev Mat (n:ℕ):=Matrix (Fin n) (Fin n) (E n)
def AM (n:ℕ):Mat n:=fun i j=>∑k:Fin n,(gen (adj i k false)*gen (adj k j true)-gen (adj k j false)*gen (adj i k true))
def FM (n:ℕ):Mat n:=frame
lemma mu_decomp (i j:Fin n):mu i j=AM n i j+FM n i j:=rfl
lemma cov_AM (n:ℕ):Cov (AM n):=by
  apply cov_same (B:=addT mu (sc (-1) frame)) _ (cov_add cov_mu (cov_scale cov_frame _))
  intro i j;simp [mu_decomp,FM,addT,sc]
lemma cov_pow (B:Mat n)(b:Cov B)(m:ℕ):Cov (B^m):=by
  induction m with
  | zero=>rw [pow_zero];exact cov_unit
  | succ m ih=>rw [pow_succ];exact cov_mul ih b
def traceInv (B:Mat n)(b:Cov B):gauge n:=⟨tr B,(gauge_iff _).mpr (commute_trace b)⟩
def T (n m:ℕ):gauge n:=traceInv ((AM n)^m) (cov_pow _ (cov_AM _) _)
def S (n m:ℕ):gauge n:=traceInv ((AM n)^m*FM n) (cov_mul (cov_pow _ (cov_AM _) _) cov_frame)
def num (n:ℕ):gauge n:=traceInv (FM n) cov_frame
lemma trace_adj (n:ℕ):tr (AM n)=0:=by
  simp only [tr,AM,sum_sub_distrib];rw [Finset.sum_comm];simp
lemma body_eq (n:ℕ):(rel (cov_unit (n:=n)) :gauge n)=num n+(n:gauge n):=by
  apply Subtype.ext;change constraint (sing 1)=tr (FM n)+(n:E n)
  simp [constraint_parts,sing,mul_ite,mu_decomp,tr,FM,sum_add_distrib,←show (∑i:Fin n,AM n i i)=tr (AM n) from rfl,trace_adj]
  exact trace_adj n
lemma projected_number (n:ℕ):proj n (num n)=-(n:M2GaugeReduction.Quot n):=by
  have h:=proj_rel (cov_unit (n:=n));rw [body_eq,map_add,map_natCast] at h;exact eq_neg_of_add_eq_zero_left h
lemma Tzero (n:ℕ):T n 0=n:=by
  apply Subtype.ext;change (∑i:Fin n,((AM n)^0:Mat n) i i)=(n:E n);simp [Matrix.one_apply]
lemma Szero (n:ℕ):S n 0=num n:=by
  apply Subtype.ext;change (∑i:Fin n,(((AM n)^0*FM n):Mat n) i i)=(∑i:Fin n,FM n i i);rw [pow_zero,Matrix.one_mul]
abbrev F (i j:Fin n):End n:=rep (FM n i j)
lemma Fop (i j:Fin n):F i j=op (I j)*op (J i):=by change rep (gen (I j)*gen (J i))=_;rw [map_mul,rep_gen,rep_gen]
lemma commute_single (i j a b:Fin n)(q:Bool):Commute (F i j) (op (adj a b q)):=by
  rw [Fop];apply Commute.mul_left <;>apply sub_eq_zero.mp <;>change br _ _=0 <;>simp [elementary,mate]
lemma commute_adj (i j k l:Fin n):Commute (F i j) (rep (AM n k l)):=by
  simp only [AM,map_sum,map_sub,map_mul,rep_gen];apply Commute.sum_right;intro v _
  exact ((commute_single ..).mul_right (commute_single ..)).sub_right ((commute_single ..).mul_right (commute_single ..))
lemma commute_power (i j:Fin n)(m:ℕ)(k l:Fin n):Commute (F i j) (rep ((AM n^m) k l)):=by
  induction m generalizing k l with
  | zero=>rw [pow_zero,Matrix.one_apply];split_ifs <;>simp
  | succ m ih=>
    rw [pow_succ,Matrix.mul_apply,map_sum];apply Commute.sum_right;intro a _
    rw [map_mul];exact (ih _ _).mul_right (commute_adj ..)
def Jsum (n:ℕ):End n:=∑i:Fin n,F i i
lemma jcomm (i k:Fin n):op (J i)*op (I k)=op (I k)*op (J i)+(if i=k then 2 else 0):=by
  have h:=elementary (J i) (I k);simp only [br,mate,Letter.I.injEq,sign] at h
  have hh:(2:ℝ) • (1:End n)=2:=by rw [show (2:ℝ)=1+1 by norm_num,add_smul,one_smul,one_add_one_eq_two]
  by_cases e:i=k <;>simp [e,eq_comm,hh] at h ⊢ <;>linear_combination (norm:=abel) h
lemma jj (i j:Fin n):Commute (op (J i)) (op (J j)):=by apply sub_eq_zero.mp;exact (elementary _ _).trans (by simp [mate])
lemma num_j (n:ℕ)(k:Fin n):Jsum n*op (J k)=op (J k)*Jsum n-2*op (J k):=by
  have h(i:Fin n):op (J k)*(op (I i)*op (J i))=op (I i)*op (J i)*op (J k)+(if k=i then 2*op (J i) else 0):=by
    rw [←mul_assoc,jcomm,add_mul,ite_mul,zero_mul,mul_assoc,mul_assoc,(jj k i).eq]
  have p:op (J k)*Jsum n=Jsum n*op (J k)+2*op (J k):=by simp [Jsum,Finset.mul_sum,Finset.sum_mul,Fop,h,sum_add_distrib]
  linear_combination (norm:=abel) -p
lemma order_ji_sum (n:ℕ):(∑i:Fin n,op (J i)*op (I i))=Jsum n+2*(n:End n):=by
  simp [jcomm,Jsum,Fop,sum_add_distrib,two_mul,mul_two]
lemma reverse_cap (j k:Fin n):(∑i:Fin n,F i j*F k i)=F k j*Jsum n+(2*((n:End n)-1))*F k j:=by
  have e(i:Fin n):F i j*F k i=op (I j)*(op (J i)*op (I i))*op (J k):=by simp [Fop,mul_assoc]
  simp only [e,←Finset.sum_mul,←Finset.mul_sum,order_ji_sum]
  rw [mul_add,add_mul,mul_assoc (op (I j)) (Jsum n),num_j];rw [Fop]
  have natc:Commute (op (I j)) (n:End n):=Nat.cast_commute _ _ |>.symm
  have c:op (I j)*((n:End n)*op (J k))=(n:End n)*(op (I j)*op (J k)):=by rw [←mul_assoc,natc.eq,mul_assoc]
  simp only [two_mul,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_assoc,c];abel
#print axioms reverse_cap
def U (n m:ℕ):Mat n:=AM n^m
def V (n m:ℕ):Mat n:=U n m*FM n
lemma cu (n m:ℕ):Cov (U n m):=cov_pow _ (cov_AM _) _
lemma cv (n m:ℕ):Cov (V n m):=cov_mul (cu n m) cov_frame
def cross (B:Mat n):E n:=∑i:Fin n,∑j:Fin n,FM n i j*B j i
lemma parts (B:Mat n):constraint B=tr (AM n*B:Mat n)+cross B+tr B:=by
  rw [constraint_parts B];simp only [mu_decomp,add_mul,sum_add_distrib,tr,Matrix.mul_apply,cross]
lemma first_cross (n m:ℕ):rep (cross (U n m))=rep (tr (V n m)):=by
  simp only [cross,tr,V,Matrix.mul_apply,map_sum,map_mul]
  rw [sum_comm];apply sum_congr rfl;intro j _;apply sum_congr rfl;intro i _
  exact (commute_power i j m j i).eq
def kap (n:ℕ):ℤ:=2*((n:ℤ)-1)
lemma kcast (n:ℕ):(kap n:End n)=2*((n:End n)-1):=by simp [kap]
lemma jnum (n:ℕ):Jsum n=rep ((num n:gauge n):E n):=by change (∑i:Fin n,rep (FM n i i))=rep (∑i:Fin n,FM n i i);rw [map_sum]
lemma second_cross (n m:ℕ):rep (cross (V n m))=
    rep (tr (V n m))*Jsum n+(kap n:End n)*rep (tr (V n m)):=by
  let B:=U n m
  have e(i j k:Fin n):F i j*(rep (B j k)*F k i)=rep (B j k)*(F i j*F k i):=by
    have cm:Commute (F i j) (rep (B j k)):=commute_power i j m j k
    rw [←mul_assoc,cm.eq,mul_assoc]
  have c(j k:Fin n):rep (B j k)*((kap n:End n)*F k j)=(kap n:End n)*(rep (B j k)*F k j):=by
    rw [←mul_assoc,(Int.cast_commute (kap n) (rep (B j k))).eq.symm,mul_assoc]
  change rep (∑i:Fin n,∑j:Fin n,FM n i j*(∑k:Fin n,B j k*FM n k i))=_
  simp only [map_sum,map_mul,Finset.mul_sum]
  change (∑i:Fin n,∑j:Fin n,∑k:Fin n,F i j*(rep (B j k)*F k i))=_
  simp only [e];rw [sum_comm]
  have reorder(j:Fin n):(∑i:Fin n,∑k:Fin n,rep (B j k)*(F i j*F k i))=
      ∑k:Fin n,rep (B j k)*(∑i:Fin n,F i j*F k i):=by rw [sum_comm];simp [Finset.mul_sum]
  simp only [reorder,reverse_cap,←kcast,mul_add,c,←mul_assoc (rep (B _ _)) (F _ _) (Jsum n)]
  simp only [sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum];congr 2 <;>simp [tr,V,Matrix.mul_apply,map_sum,map_mul,F,B]
lemma T_relation (n m:ℕ):proj n (T n (m+1))+proj n (S n m)+proj n (T n m)=0:=by
  have h:rep ((rel (cu n m):gauge n):E n)=rep (((T n (m+1)+S n m+T n m):gauge n):E n):=by
    change rep (constraint (U n m))=rep (tr (U n (m+1))+tr (V n m)+tr (U n m))
    have eq:AM n*U n m=U n (m+1):=(pow_succ' (AM n) m).symm
    rw [parts,eq,map_add,map_add,first_cross];simp [map_add]
  have hh:=proj_of_rep _ _ h
  simpa only [map_add] using hh.symm.trans (proj_rel (cu n m))
lemma S_relation (n m:ℕ):proj n (S n (m+1))+proj n (S n m)*proj n (num n)+
    (kap n:M2GaugeReduction.Quot n)*proj n (S n m)+proj n (S n m)=0:=by
  let t:gauge n:=S n (m+1)+S n m*num n+(kap n:gauge n)*S n m+S n m
  have h:rep ((rel (cv n m):gauge n):E n)=rep (t:E n):=by
    change rep (constraint (V n m))=rep (tr (V n (m+1))+tr (V n m)*(num n:E n)+(kap n:E n)*tr (V n m)+tr (V n m))
    have eq:AM n*V n m=V n (m+1):=by change AM n*(AM n^m*FM n)=(AM n^(m+1))*FM n;rw [←Matrix.mul_assoc,←pow_succ']
    rw [parts,eq];simp only [map_add,map_mul,map_intCast,second_cross,jnum];abel
  have hh:=proj_of_rep _ _ h
  simpa [t,map_add,map_mul] using hh.symm.trans (proj_rel (cv n m))
#print axioms T_relation
#print axioms S_relation
def mixedZ (n m:ℕ):ℤ:= -(n:ℤ)*(1-(n:ℤ))^m
def valueZ (n:ℕ):ℕ→ℤ | 0=>n | m+1=> -mixedZ n m-valueZ n m
lemma zstep (n m:ℕ):mixedZ n (m+1)+mixedZ n m*(-(n:ℤ))+kap n*mixedZ n m+mixedZ n m=0:=by
  simp [mixedZ,kap,pow_succ];ring
/-- The entire ordered Casimir tower, as actual invariant-quotient operator classes.
The identity is stronger than an equality of vacuum numbers. -/
theorem classes (n m:ℕ):proj n (T n m)=(valueZ n m:M2GaugeReduction.Quot n)∧
    proj n (S n m)=(mixedZ n m:M2GaugeReduction.Quot n):=by
  induction m with
  | zero=>rw [Tzero,Szero,projected_number];simp [valueZ,mixedZ]
  | succ m ih=>
    have ht:=T_relation n m;rw [ih.1,ih.2] at ht
    have hs:=S_relation n m;rw [ih.2,projected_number] at hs
    have g:=congrArg (fun z:ℤ=>(z:M2GaugeReduction.Quot n)) (zstep n m)
    push_cast at g
    constructor
    · simp only [valueZ,Int.cast_sub,Int.cast_neg];linear_combination (norm:=abel) ht
    · linear_combination (norm:=abel) hs-g
theorem measured (n m:ℕ):state n ((T n m):E n)=(valueZ n m:ℝ):=by
  have h:=congrArg (expectation n) (classes n m).1;rw [descends,quotient_intCast] at h;exact h
/-- A division-free closed formula, including the resonant rank N=2. -/
theorem closed (n m:ℕ):valueZ n m=(n:ℤ)*(-1:ℤ)^m+
    (n:ℤ)*(∑q∈range m,(-1:ℤ)^(m-1-q)*(1-(n:ℤ))^q):=by
  induction m with
  | zero=>simp [valueZ]
  | succ m ih=>
    have h(q:ℕ)(hq:q∈range m):(-1:ℤ)^(m+1-1-q)= -((-1:ℤ)^(m-1-q)):=by
      have hq':q<m:=mem_range.mp hq
      rw [show m+1-1-q=(m-1-q)+1 by omega,pow_succ];ring
    rw [valueZ,ih,sum_range_succ]
    have step:(∑q∈range m,(-1:ℤ)^(m+1-1-q)*(1-(n:ℤ))^q)= -(∑q∈range m,(-1:ℤ)^(m-1-q)*(1-(n:ℤ))^q):=by
      rw [←sum_neg_distrib];apply sum_congr rfl;intro q hq;rw [h q hq,neg_mul]
    rw [step];simp [mixedZ,pow_succ];ring
theorem quadratic (n:ℕ):valueZ n 2= -(n:ℤ)*((n:ℤ)-1):=by norm_num [valueZ,mixedZ];ring
theorem cubic (n:ℕ):valueZ n 3=(n:ℤ)^2*((n:ℤ)-1):=by norm_num [valueZ,mixedZ];ring
#print axioms classes
#print axioms measured
#print axioms closed
theorem geometric_formula (n m:ℕ):((n:ℤ)-2)*valueZ n m=(n:ℤ)*(((n:ℤ)-1)*(-1:ℤ)^m-(1-(n:ℤ))^m):=by
  induction m with
  | zero=>simp [valueZ];ring
  | succ m ih=>rw [valueZ];simp only [pow_succ,mixedZ];linear_combination -ih
theorem resonant_two (m:ℕ):valueZ 2 m=2*(1-(m:ℤ))*(-1:ℤ)^m:=by
  induction m with
  | zero=>simp [valueZ]
  | succ m ih=>rw [valueZ,ih];simp [mixedZ,pow_succ];ring

end
end AdS4CFT3.M2CasimirTower
