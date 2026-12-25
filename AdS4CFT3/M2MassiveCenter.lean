import AdS4CFT3.M2MassiveWick
/-! # Decoupled massive center hypermultiplet with any relative or framed spectator
All normal-ordered moments at finite rank and two independent sources. -/
namespace AdS4CFT3.M2MassiveCenter
noncomputable section
open Finset MeasureTheory Real M2GasLoopAlgebra M2FramingWick M2GaugeDiagonal M2ColorTestAlgebra M2GaugeCovariants M2GaugeReduction M2MassiveWick
open M2FramingWick.Letter
open scoped BigOperators
variable {n:ℕ}
def Ctr (q:Bool)(n:ℕ):E n:=tr (adjoint q)
def cInvariant (q:Bool)(n:ℕ):gauge n:=⟨Ctr q n,(gauge_iff _).mpr (commute_trace (cov_adjoint q))⟩
def sg (q:Bool):ℝ:=if q then -1 else 1
def eps (q:Bool)(n:ℕ):ℝ:=2*sg q*n
def h (u:ℝ)(q:Bool):ℝ:=exp (2*u*sg q)
lemma hpos (u:ℝ)(q:Bool):0<h u q:=exp_pos _
def wick (u:ℝ)(z:Cfg n):E n→ₗ[ℝ]ℝ:=(ev u z).toLinearMap.comp val
lemma wick_rep (u:ℝ)(z:Cfg n){a b:E n}(e:rep a=rep b):wick u z a=wick u z b:=by
  change ev u z (readout (rep a))=ev u z (readout (rep b));rw [e]
lemma rotation_gen (u:ℝ)(a:Letter n):rotation u (gen a)=weightM u a • gen a:=by
  change M2TwistedTrace.chars (weightM u) (mon [a])=_;rw [M2TwistedTrace.chars_mon];simp [gen]
lemma rotation_center (u:ℝ)(q:Bool)(n:ℕ):rotation u (Ctr q n)= -(h u q) • Ctr q n:=by
  simp only [Ctr,tr,adjoint,map_sum,rotation_gen,Finset.smul_sum]
  cases q <;>rfl
lemma kms_center (u:ℝ)(z:Cfg n)(q:Bool)(a:E n):wick u z (Ctr q n*a)= -(h u q)*wick u z (a*Ctr q n):=by
  have e:=(mass_fixed u z (cInvariant q n) a).symm
  change wick u z (Ctr q n*a)=wick u z (a*rotation u (Ctr q n)) at e
  simpa only [rotation_center,mul_smul_comm,map_smul,smul_eq_mul] using e
lemma br_center (q:Bool)(n:ℕ):br (rep (Ctr q n)) (rep (Ctr (!q) n))=eps q n • (1:End n):=by
  simp only [Ctr,tr,adjoint,map_sum,rep_gen,br_sum,br_rsum,elementary]
  have e:(n:End n)=(n:ℝ) • (1:End n):=by rw [Nat.cast_smul_eq_nsmul,nsmul_one]
  cases q <;>simp [mate,sign,eps,sg] <;>rw [e] <;>simp [smul_smul] <;>module
lemma br_pow (q:Bool)(n b:ℕ):br (rep (Ctr q n)) ((rep (Ctr (!q) n))^(b+1))=
    (eps q n*(b+1:ℝ)) • ((rep (Ctr (!q) n))^b):=by
  induction b with
  | zero=>simp [br_center]
  | succ b ih=>
    rw [pow_succ _ (b+1),br_rmul,ih,br_center,smul_mul_assoc,mul_smul_comm,mul_one,←pow_succ]
    push_cast;module
/-- This condition is an operator commutator, independent of the trace. -/
def Relative (a:E n):Prop:=∀q:Bool,Commute (rep a) (rep (Ctr q n))
lemma relative_one (n:ℕ):Relative (1:E n):=by intro q;simp
def ordered (q:Bool)(a b:ℕ)(v:E n):E n:=(Ctr q n)^a*(Ctr (!q) n)^b*v
lemma swap_last (q:Bool)(a b:ℕ)(v:E n)(hv:Relative v):
    rep (ordered q a (b+1) v*Ctr q n)=rep (ordered q (a+1) (b+1) v)-
      (eps q n*(b+1:ℝ)) • rep (ordered q a b v):=by
  let X:=rep (Ctr q n);let Y:=rep (Ctr (!q) n);let V:=rep v
  have cm:V*X=X*V:=(hv q).eq
  have cb:Y^(b+1)*X=X*Y^(b+1)-(eps q n*(b+1:ℝ)) • Y^b:=by
    have k:=br_pow q n b;change X*Y^(b+1)-Y^(b+1)*X=_ at k;linear_combination (norm:=abel) -k
  simp only [ordered,map_mul,map_pow];change X^a*Y^(b+1)*V*X=X^(a+1)*Y^(b+1)*V-(eps q n*(b+1:ℝ)) • (X^a*Y^b*V)
  rw [mul_assoc _ V X,cm,←mul_assoc _ X V,mul_assoc (X^a) _ X,cb,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,←mul_assoc,←pow_succ]
lemma order_succ (q:Bool)(a b:ℕ)(v:E n):ordered q (a+1) b v=Ctr q n*ordered q a b v:=by simp [ordered,pow_succ',mul_assoc]
def covar (u:ℝ)(q:Bool)(n:ℕ):ℝ:=eps q n*h u q/(1+h u q)
lemma recursive (u:ℝ)(z:Cfg n)(q:Bool)(a b:ℕ)(v:E n)(hv:Relative v):
    wick u z (ordered q (a+1) (b+1) v)=((b+1:ℝ)*covar u q n)*wick u z (ordered q a b v):=by
  have qrep:rep (ordered q a (b+1) v*Ctr q n)=rep (ordered q (a+1) (b+1) v-(eps q n*(b+1:ℝ)) • ordered q a b v):=by
    rw [map_sub,map_smul];exact swap_last q a b v hv
  have he:=wick_rep u z qrep;rw [map_sub,map_smul,smul_eq_mul] at he
  have k:=kms_center u z q (ordered q a (b+1) v)
  rw [←order_succ,he] at k
  unfold covar;field_simp [ne_of_gt (by linarith [hpos u q]:0<1+h u q)]
  linear_combination k
lemma edge (u:ℝ)(z:Cfg n)(q:Bool)(a:ℕ)(v:E n)(hv:Relative v):wick u z (ordered q (a+1) 0 v)=0:=by
  have k:=kms_center u z q (ordered q a 0 v)
  have eq:rep (ordered q a 0 v*Ctr q n)=rep (ordered q (a+1) 0 v):=by
    simp only [ordered,pow_zero,mul_one,map_mul,map_pow,pow_succ]
    rw [mul_assoc,(hv q).eq,←mul_assoc]
  rw [←order_succ,wick_rep u z eq] at k
  have e:(1+h u q)*wick u z (ordered q (a+1) 0 v)=0:=by linear_combination k
  exact (mul_eq_zero.mp e).resolve_left (by linarith [hpos u q])
lemma edgeR (u:ℝ)(z:Cfg n)(q:Bool)(b:ℕ)(v:E n)(hv:Relative v):wick u z (ordered q 0 (b+1) v)=0:=by
  simpa [ordered] using edge u z (!q) b v hv
def value (u:ℝ)(q:Bool)(n a b:ℕ):ℝ:=if a=b then a.factorial*(covar u q n)^a else 0
theorem conditional (u:ℝ)(z:Cfg n)(q:Bool)(a b:ℕ)(v:E n)(hv:Relative v):
    wick u z (ordered q a b v)=value u q n a b*wick u z v:=by
  induction a generalizing b with
  | zero=>cases b with
    | zero=>simp [ordered,value]
    | succ b=>rw [edgeR u z q b v hv];simp [value]
  | succ a ih=>cases b with
    | zero=>rw [edge u z q a v hv];simp [value]
    | succ b=>
      rw [recursive u z q a b v hv,ih]
      by_cases e:a=b
      · subst b;simp [value,pow_succ,Nat.factorial_succ];ring
      · simp [value,e]
lemma thermal (v:ℝ):(1+exp (2*v))*(1+tanh v)=2*exp (2*v):=by
  have h:=M2FramedKMS.ebal v;rw [exp_neg] at h;field_simp [exp_ne_zero] at h;linear_combination h
theorem coefficient (u:ℝ)(q:Bool)(n:ℕ):covar u q n=n*(if q then tanh u-1 else 1+tanh u):=by
  have hq:=thermal (u*sg q)
  rw [show 2*(u*sg q)=2*u*sg q by ring] at hq
  change (1+h u q)*(1+tanh (u*sg q))=2*h u q at hq
  unfold covar;apply (div_eq_iff (ne_of_gt (by linarith [hpos u q]:0<1+h u q))).mpr
  cases q <;>simp [eps,sg,tanh_neg] at hq ⊢
  · linear_combination -(n:ℝ)*hq
  · linear_combination (n:ℝ)*hq
theorem integrated (d:ℝ)(t:ℂ)(q:Bool)(a b:ℕ)(v:E n)(hv:Relative v):
    raw d t (ordered q a b v)=(value (d/2) q n a b:ℂ)*raw d t v:=by
  have point(x:Cfg n):integrand d t (val (ordered q a b v)) x=(value (d/2) q n a b:ℂ)*integrand d t (val v) x:=by
    have k:=conditional (d/2) (M2AllRankMomentMap.half x) q a b v hv
    change ev _ _ (val _) = _*ev _ _ (val _) at k
    simp only [integrand,k,Complex.ofReal_mul];ring
  unfold raw;simp_rw [point];rw [integral_const_mul];ring
theorem correlator (d:ℝ)(t:ℂ)(hz:MassGas.Mixed.fredholm 1 n d t≠0)(q:Bool)(a b:ℕ)(v:E n)(hv:Relative v):
    correlation d t hz (ordered q a b v)=(value (d/2) q n a b:ℂ)*correlation d t hz v:=by
  simp only [correlation,integrated d t q a b v hv];ring
#print axioms conditional
#print axioms coefficient
#print axioms integrated
def relatives (n:ℕ):Subalgebra ℝ (E n):=Subalgebra.comap rep (Subalgebra.centralizer ℝ (Set.range fun q:Bool=>rep (Ctr q n)))
lemma mem_relative (a:E n):a∈relatives n ↔ Relative a:=by
  rw [relatives,Subalgebra.mem_comap,Subalgebra.mem_centralizer_iff];constructor
  · intro h q;exact (h _ ⟨q,rfl⟩).symm
  · rintro h _ ⟨q,rfl⟩;exact (h q).symm
lemma frameI (i:Fin n):gen (I i)∈relatives n:=by
  rw [mem_relative];intro q;apply sub_eq_zero.mp
  change br (rep (gen (I i))) (rep (Ctr q n))=0
  simp [Ctr,tr,adjoint,map_sum,rep_gen,br_rsum,elementary,mate]
lemma frameJ (i:Fin n):gen (J i)∈relatives n:=by
  rw [mem_relative];intro q;apply sub_eq_zero.mp
  change br (rep (gen (J i))) (rep (Ctr q n))=0
  simp [Ctr,tr,adjoint,map_sum,rep_gen,br_rsum,elementary,mate]
lemma single (i j:Fin n)(q b:Bool):br (op (adj i j q)) (rep (Ctr b n))=
    if i=j∧q≠b then (2*sg q) • (1:End n) else 0:=by
  simp only [Ctr,tr,adjoint,map_sum,rep_gen,br_rsum,elementary,mate]
  by_cases e:i=j
  · subst j;cases q <;>cases b <;>simp [eq_comm,sg,sign]
  · cases q <;>cases b <;>simp [e,eq_comm,sg,sign] <;>symm <;>apply sum_eq_zero <;>intro k _ <;>split_ifs <;>simp_all
lemma centers (q b:Bool)(n:ℕ):br (rep (Ctr q n)) (rep (Ctr b n))=if q=b then 0 else eps q n • (1:End n):=by
  by_cases e:q=b
  · subst b;simp [br]
  · have h:b=(!q):=by cases q <;>cases b <;>simp_all
    rw [if_neg e,h];exact br_center q n
def traceless (i j:Fin n)(q:Bool):E n:=gen (adj i j q)-(if i=j then (n:ℝ)⁻¹ • Ctr q n else 0)
theorem centered_relative (i j:Fin n)(q:Bool):traceless i j q∈relatives n:=by
  rw [mem_relative];intro b;apply sub_eq_zero.mp
  change br (rep (traceless i j q)) (rep (Ctr b n))=0
  have hn:(n:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
  have cancel:(n:ℝ)⁻¹*(2*sg q*n)=2*sg q:=by field_simp
  have bz(R:End n):br 0 R=0:=by simp [br]
  by_cases e:i=j <;>by_cases v:q=b <;>simp only [traceless,e,if_true,if_false,map_sub,map_zero,map_smul,rep_gen,br_sub,M2TwistedTrace.br_smulL,bz,single,centers,v,eps,smul_smul] <;>simp [e,v,hn,cancel]
#print axioms centered_relative
def normalOp (n a b:ℕ):End n:=rep (Ctr false n)^a*rep (Ctr true n)^b
def spanW (n:ℕ):Submodule ℝ (End n):=Submodule.span ℝ (Set.range fun p:ℕ×ℕ=>normalOp n p.1 p.2)
lemma nbasis (n a b:ℕ):normalOp n a b∈spanW n:=Submodule.subset_span ⟨(a,b),rfl⟩
lemma left_basis (q:Bool)(n a b:ℕ):rep (Ctr q n)*normalOp n a b∈spanW n:=by
  cases q with
  | false=>simpa [normalOp,pow_succ',mul_assoc] using nbasis n (a+1) b
  | true=>
    cases a with
    | zero=>simpa [normalOp,pow_succ'] using nbasis n 0 (b+1)
    | succ a=>
      let X:=rep (Ctr false n);let Y:=rep (Ctr true n)
      have e:Y*X^(a+1)=X^(a+1)*Y+(eps true n*(a+1:ℝ)) • X^a:=by
        have h:=br_pow true n a;change Y*X^(a+1)-X^(a+1)*Y=(eps true n*(a+1:ℝ)) • X^a at h;linear_combination (norm:=abel) h
      have eq:rep (Ctr true n)*normalOp n (a+1) b=normalOp n (a+1) (b+1)+(eps true n*(a+1:ℝ)) • normalOp n a b:=by
        change Y*(X^(a+1)*Y^b)=X^(a+1)*Y^(b+1)+_ • (X^a*Y^b)
        rw [←mul_assoc,e,add_mul,smul_mul_assoc,mul_assoc,←pow_succ']
      rw [eq];exact (spanW n).add_mem (nbasis n (a+1) (b+1)) ((spanW n).smul_mem (eps true n*(a+1:ℝ)) (nbasis n a b))
lemma left_span (q:Bool)(v:End n)(h:v∈spanW n):rep (Ctr q n)*v∈spanW n:=by
  induction h using Submodule.span_induction with
  | mem a h=>obtain ⟨⟨p,r⟩,rfl⟩:=h;exact left_basis q n p r
  | zero=>simp
  | add x y hx hy h k=>rw [mul_add];exact (spanW n).add_mem h k
  | smul c x hx h=>rw [mul_smul_comm];exact (spanW n).smul_mem c h
def centerAlgebra (n:ℕ):Subalgebra ℝ (E n):=Algebra.adjoin ℝ (Set.range (fun q=>Ctr q n))
lemma joins (x:E n)(hx:x∈centerAlgebra n):rep x∈spanW n:=by
  have h:∀v∈spanW n,rep x*v∈spanW n:=by
    induction hx using Algebra.adjoin_induction with
    | mem a h=>obtain ⟨q,rfl⟩:=h;exact left_span q
    | algebraMap r=>intro v hv;rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul];exact (spanW n).smul_mem _ hv
    | add a b ha hb h k=>intro v hv;rw [map_add,add_mul];exact (spanW n).add_mem (h v hv) (k v hv)
    | mul a b ha hb h k=>intro v hv;rw [map_mul,mul_assoc];exact h _ (k _ hv)
  simpa using h _ (by simpa [normalOp] using nbasis n 0 0: (1:End n)∈spanW n)
def read (u:ℝ)(z:Cfg n):End n→ₗ[ℝ]ℝ:=(ev u z).toLinearMap.comp readout
lemma read_rep (u:ℝ)(z:Cfg n)(x:E n):read u z (rep x)=wick u z x:=rfl
lemma wick_unit (u:ℝ)(z:Cfg n):wick u z 1=1:=by change ev u z (val 1)=_;rw [val_one,map_one]
theorem split (u:ℝ)(z:Cfg n)(v:E n)(hv:Relative v)(x:End n)(hx:x∈spanW n):
    read u z (x*rep v)=read u (0:Cfg n) x*wick u z v:=by
  induction hx using Submodule.span_induction with
  | mem A h=>
    obtain ⟨⟨a,b⟩,rfl⟩:=h
    have p:normalOp n a b*rep v=rep (ordered false a b v):=by simp [normalOp,ordered,map_mul,map_pow]
    have o:normalOp n a b=rep (ordered false a b (1:E n)):=by simp [normalOp,ordered,map_mul,map_pow]
    change read u z (normalOp n a b*rep v)=read u 0 (normalOp n a b)*wick u z v
    rw [p,o,read_rep,read_rep,conditional u z false a b v hv,conditional u 0 false a b 1 (relative_one n),wick_unit,mul_one]
  | zero=>simp
  | add a b ha hb h k=>simp only [add_mul,map_add,h,k]
  | smul r a ha h=>simp only [smul_mul_assoc,map_smul,smul_eq_mul,h,mul_assoc]
/-- Every noncommutative center polynomial factors from every operator commuting with both center fields. -/
theorem full_factorization (d:ℝ)(t:ℂ){x v:E n}(hx:x∈centerAlgebra n)(hv:Relative v):
    raw d t (x*v)=(wick (d/2) (0:Cfg n) x:ℂ)*raw d t v:=by
  have point(z:Cfg n):integrand d t (val (x*v)) z=(wick (d/2) (0:Cfg n) x:ℂ)*integrand d t (val v) z:=by
    have e:=split (d/2) (M2AllRankMomentMap.half z) v hv (rep x) (joins x hx)
    rw [←map_mul,read_rep,read_rep] at e
    change ev _ _ (val _) = _*ev _ _ (val _) at e
    simp only [integrand,e,Complex.ofReal_mul];ring
  unfold raw;simp_rw [point];rw [integral_const_mul];ring
#print axioms joins
#print axioms full_factorization

end
end AdS4CFT3.M2MassiveCenter
