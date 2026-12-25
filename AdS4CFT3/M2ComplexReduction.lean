import AdS4CFT3.M2TwoSourceWard
import AdS4CFT3.M2CasimirTower
import Mathlib.RingTheory.TensorProduct.Basic
/-! # Complex quantum Hamiltonian-reduction family and the physical two-source trace
The quotient is defined before selecting a mass, normalized state or partition function. -/
namespace AdS4CFT3.M2ComplexReduction
noncomputable section
open Finset M2GasLoopIBP M2ColorTestAlgebra M2NonabelianWard M2GaugeCovariants M2GaugeReduction M2CasimirTower M2MassiveWick M2TwoSourceWard
open scoped BigOperators TensorProduct
variable {n:ℕ}
abbrev R (n:ℕ):=ℂ ⊗[ℝ] (gauge n)
def inc (n:ℕ):gauge n→ₐ[ℝ] R n:=Algebra.TensorProduct.includeRight
lemma pure (a:ℂ)(x:gauge n):a ⊗ₜ[ℝ] x=a • inc n x:=by change _=a • ((1:ℂ) ⊗ₜ[ℝ] x);rw [TensorProduct.smul_tmul' (R:=ℝ) a (1:ℂ) x];simp
def level (t:ℂ):ℂ:= -1-Complex.I*t
def generator (c:ℂ){B:Test n}(b:Cov B):R n:=inc n (rel b)-(c+1) • inc n (traceInv B b)
def generators (c:ℂ)(n:ℕ):Set (R n):={x|(∃a:gauge n,rep (a:E n)=0∧x=inc n a)∨∃(B:Test n)(b:Cov B),x=generator c b}
def relations (c:ℂ)(n:ℕ):TwoSidedIdeal (R n):=TwoSidedIdeal.span (generators c n)
abbrev QR (c:ℂ)(n:ℕ):=(relations c n).ringCon.Quotient
def proj (c:ℂ)(n:ℕ):R n→+*QR c n:=(relations c n).ringCon.mk'
def emb (c:ℂ)(n:ℕ):gauge n→+*QR c n:=(proj c n).comp (inc n).toRingHom
def sca (c:ℂ)(n:ℕ):ℂ→+*QR c n:=(proj c n).comp (algebraMap ℂ (R n))
lemma psmul (c:ℂ)(z:ℂ)(x:R n):proj c n (z • x)=sca c n z*proj c n x:=by rw [Algebra.smul_def z x,map_mul (proj c n)];rfl
lemma central (c:ℂ)(z:ℂ)(x:QR c n):Commute (sca c n z) x:=by
  refine Quotient.inductionOn x ?_;intro x;exact (show Commute ((algebraMap ℂ (R n)) z) x from Algebra.commutes z x).map (proj c n)
lemma pzero (c:ℂ){x:R n}(h:x∈relations c n):proj c n x=0:=by
  rw [←(proj c n).map_zero];apply Quotient.sound;apply ((relations c n).rel_iff _ _).mpr;simpa using h
theorem imposed (c:ℂ){B:Test n}(b:Cov B):emb c n (rel b)=sca c n (c+1)*emb c n (traceInv B b):=by
  have h:generator c b∈relations c n:=TwoSidedIdeal.subset_span (.inr ⟨B,b,rfl⟩)
  calc emb c n (rel b)=proj c n ((c+1) • inc n (traceInv B b)):=Quotient.sound (((relations c n).rel_iff _ _).mpr h)
       _=_:=psmul c (c+1) _
theorem kinematic (c:ℂ){a b:gauge n}(h:rep (a:E n)=rep (b:E n)):emb c n a=emb c n b:=by
  have h0:rep ((a-b:gauge n):E n)=0:=by change rep ((a:E n)-(b:E n))=0;rw [map_sub,h,sub_self]
  have e:inc n (a-b)∈relations c n:=TwoSidedIdeal.subset_span (.inl ⟨a-b,h0,rfl⟩)
  apply Quotient.sound;apply ((relations c n).rel_iff (inc n a) (inc n b)).mpr
  exact (congrArg (fun x:R n=>x∈relations c n) (TensorProduct.tmul_sub (R:=ℝ) (1:ℂ) a b)).mp e
def rawL (d:ℝ)(t:ℂ)(ht:|t.im|<1)(n:ℕ):E n→ₗ[ℝ]ℂ:=jac n • ((localObs (d/2) t ht).comp val)
lemma rawL_apply (d:ℝ)(t:ℂ)(ht:|t.im|<1)(x:E n):rawL d t ht n x=raw d t x:=(raw_scale d t ht x).symm
def state (d:ℝ)(t:ℂ)(ht:|t.im|<1)(n:ℕ):R n→ₗ[ℂ]ℂ:=((rawL d t ht n).comp (gauge n).val.toLinearMap).liftBaseChange ℂ
lemma state_inc (d:ℝ)(t:ℂ)(ht:|t.im|<1)(x:gauge n):state d t ht n (inc n x)=raw d t (x:E n):=by
  change (LinearMap.liftBaseChange ℂ _) ((1:ℂ) ⊗ₜ[ℝ] x)=_
  rw [LinearMap.liftBaseChange_tmul,one_smul];exact rawL_apply d t ht _
lemma raw_equiv (d:ℝ)(t:ℂ){a b:E n}(h:rep a=rep b):raw d t a=raw d t b:=by
  change (∫x:M2GasLoopAlgebra.Cfg n,integrand d t (readout (rep a)) x)/_=(∫x:M2GasLoopAlgebra.Cfg n,integrand d t (readout (rep b)) x)/_;rw [h]
lemma pure_ward (d:ℝ)(t:ℂ)(ht:|t.im|<1){B:Test n}(b:Cov B):raw d t (constraint B)=(level t+1)*raw d t (tr B):=by
  rw [←rawL_apply d t ht (constraint B),constraint_parts,map_add];simp only [map_sum,rawL_apply,tr]
  rw [M2TwoSourceWard.actual d t ht b,←rawL_apply d t ht (∑i:Fin n,B i i),map_sum];simp only [rawL_apply,level];ring
lemma real_spectator (d:ℝ)(t:ℂ)(ht:|t.im|<1){B:Test n}(b:Cov B)(s v:gauge n):
    raw d t ((s:E n)*constraint B*(v:E n))=(level t+1)*raw d t ((s:E n)*tr B*(v:E n)):=by
  rw [raw_equiv d t (surround_rep s v B),pure_ward d t ht (surround_cov s v b)]
  simp only [surround,tr,Finset.mul_sum,Finset.sum_mul]
def radical (F:R n→ₗ[ℂ]ℂ):TwoSidedIdeal (R n):=TwoSidedIdeal.mk'
  {x|∀s v:R n,F (s*x*v)=0} (by simp)
  (by intro x y hx hy s v;simp only [mul_add,add_mul,map_add,hx s v,hy s v,add_zero])
  (by intro x hx s v;change F (s*(-x)*v)=0;rw [mul_neg s x,neg_mul (s*x) v,map_neg,hx s v,neg_zero])
  (by intro x y hy s v;simpa [mul_assoc] using hy (s*x) v)
  (by intro x y hx s v;simpa [mul_assoc] using hx s (y*v))
lemma rad_iff (F:R n→ₗ[ℂ]ℂ)(x:R n):x∈radical F↔∀s v:R n,F (s*x*v)=0:=by simp [radical]
theorem test_pure (F:R n→ₗ[ℂ]ℂ)(x:R n)(h:∀s v:gauge n,F (inc n s*x*inc n v)=0):x∈radical F:=by
  rw [rad_iff];intro s
  induction s using TensorProduct.induction_on with
  | zero=>simp
  | tmul c s=>
    intro v;induction v using TensorProduct.induction_on with
    | zero=>simp
    | tmul e v=>rw [pure,pure,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,h,smul_zero,smul_zero]
    | add a b ha hb=>simp [mul_add,ha,hb]
  | add a b ha hb=>intro v;simp [add_mul,ha v,hb v]
theorem descends_ideal (d:ℝ)(t:ℂ)(ht:|t.im|<1)(n:ℕ):relations (level t) n≤radical (state d t ht n):=by
  apply TwoSidedIdeal.span_le.mpr;intro x hx;apply test_pure;intro s v
  rcases hx with ⟨a,k,rfl⟩|⟨B,b,rfl⟩
  · rw [←map_mul,←map_mul,state_inc]
    have h:rep (((s*a*v:gauge n):E n))=rep (0:E n):=by simp only [Subalgebra.coe_mul,map_mul,k,mul_zero,zero_mul,map_zero]
    rw [raw_equiv d t h,←rawL_apply d t ht,map_zero]
  · simp only [generator,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,map_sub,map_smul,←map_mul (inc n),state_inc,smul_eq_mul,sub_eq_zero]
    exact real_spectator d t ht b s v
#print axioms imposed
#print axioms descends_ideal
lemma respects (d:ℝ)(t:ℂ)(ht:|t.im|<1)(a b:R n)(h:(relations (level t) n).ringCon a b):
    state d t ht n a=state d t ht n b:=by
  have r:=descends_ideal d t ht n (((relations (level t) n).rel_iff a b).mp h)
  have e:=(rad_iff _ _).mp r 1 1
  simpa using (sub_eq_zero.mp (by simpa using e:state d t ht n a-state d t ht n b=0))
def observe (d:ℝ)(t:ℂ)(ht:|t.im|<1)(n:ℕ):QR (level t) n→ℂ:=Quotient.lift (state d t ht n) (respects d t ht)
theorem descends (d:ℝ)(t:ℂ)(ht:|t.im|<1)(a:R n):observe d t ht n (proj (level t) n a)=state d t ht n a:=rfl
theorem original (d:ℝ)(t:ℂ)(ht:|t.im|<1)(a:gauge n):observe d t ht n (emb (level t) n a)=raw d t (a:E n):=state_inc d t ht a
lemma at_one (d:ℝ)(t:ℂ)(ht:|t.im|<1)(n:ℕ):observe d t ht n 1=MassGas.Mixed.fredholm 1 n d t:=by
  rw [←(emb (level t) n).map_one,original];exact raw_unit d t n
lemma at_zero (d:ℝ)(t:ℂ)(ht:|t.im|<1)(n:ℕ):observe d t ht n 0=0:=by rw [←(proj (level t) n).map_zero,descends,map_zero]
theorem proper (d:ℝ)(t:ℂ)(ht:|t.im|<1)(n:ℕ)(hz:MassGas.Mixed.fredholm 1 n d t≠0):Nontrivial (QR (level t) n):=by
  refine ⟨⟨1,0,?_⟩⟩;intro e
  have h:=congrArg (observe d t ht n) e;rw [at_one,at_zero] at h;exact hz h
lemma scalar_test (d:ℝ)(t:ℂ)(ht:|t.im|<1)(z:ℂ)(x:QR (level t) n):
    observe d t ht n (sca (level t) n z*x)=z*observe d t ht n x:=by
  refine Quotient.inductionOn x ?_;intro a
  change observe d t ht n (sca (level t) n z*proj (level t) n a)=z*observe d t ht n (proj (level t) n a)
  rw [←psmul,descends,descends,map_smul];rfl
#print axioms original
#print axioms proper
#print axioms scalar_test

end
end AdS4CFT3.M2ComplexReduction
