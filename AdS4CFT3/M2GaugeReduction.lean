import AdS4CFT3.M2GaugeCovariants
import Mathlib.RingTheory.TwoSidedIdeal.Operations
/-! # Descent of the actual massless mirror functional to the invariant quantum
moment-map quotient, including arbitrary gauge-invariant left and right spectators
This only proves descent. It does not assume, or conclude, completeness of the ideal,
faithfulness of the resulting trace, or a derivation of the entire 3d QFT. -/
namespace AdS4CFT3.M2GaugeReduction
noncomputable section
open Finset MvPolynomial M2GasLoopIBP M2GasLoopIntegral M2GasCenterShift M2FramingWick M2GaugeDiagonal M2ColorTestAlgebra M2NonabelianWard M2GaugeCovariants
open M2FramingWick.Letter
open scoped BigOperators
variable {n:ℕ}
lemma cov_same {B C:Test n}(h:∀i j,rep (B i j)=rep (C i j))(b:Cov B):Cov C:=by
  rw [cov_iff] at b ⊢;intro i j k l;simpa only [←h] using b i j k l
lemma cov_unit:Cov (sing (1:E n)):=by apply cov_sing;intro i j;simp [br]
def normal (n:ℕ):Test n:=addT (addT (mulT (adjoint false) (adjoint true)) (sc (-1) (mulT (adjoint true) (adjoint false))))
    (addT frame (sc (-2*(n:ℝ)) (sing 1)))
lemma normal_cov (n:ℕ):Cov (normal n):=cov_add (cov_add (cov_mul (cov_adjoint _) (cov_adjoint _))
    (cov_scale (cov_mul (cov_adjoint _) (cov_adjoint _)) _)) (cov_add cov_frame (cov_scale cov_unit _))
lemma reorder (i j k:Fin n):op (adj k j false)*op (adj i k true)=
    op (adj i k true)*op (adj k j false)+(if i=j then (2:ℝ) • (1:End n) else 0):=by
  have h:=elementary (adj k j false) (adj i k true)
  simp only [br,mate,Bool.not_false,Letter.adj.injEq,and_true,and_self,sign] at h
  by_cases g:i=j <;>simp [g] at h ⊢ <;>linear_combination (norm:=abel) h
lemma mu_normal (i j:Fin n):rep (mu i j)=rep (normal n i j):=by
  simp only [mu,normal,addT,mulT,sc,sing,adjoint,frame,map_add,map_sum,map_mul,map_smul,map_sub,rep_gen,reorder,Finset.sum_sub_distrib]
  have cn:(n:End n)=(n:ℝ) • (1:End n):=by rw [Nat.cast_smul_eq_nsmul,nsmul_one]
  by_cases h:i=j <;>simp [h,sum_add_distrib,smul_smul,Nat.cast_smul_eq_nsmul] <;>try rw [cn]
  all_goals module
lemma cov_mu:Cov (mu (n:=n)):=cov_same (fun i j=>(mu_normal i j).symm) (normal_cov _)
def shifted (i j:Fin n):E n:=mu i j+sing 1 i j
lemma shifted_cov:Cov (shifted (n:=n)):=cov_add cov_mu cov_unit
def constraint (B:Test n):E n:=tr (mulT shifted B)
def state (n:ℕ):E n→ₗ[ℝ]ℝ:=(avgP n).comp val
lemma constraint_parts (B:Test n):constraint B=(∑i:Fin n,∑j:Fin n,mu i j*B j i)+(∑i:Fin n,B i i):=by
  simp [constraint,tr,mulT,shifted,sing,ite_mul,add_mul,sum_add_distrib]
theorem moment_null {B:Test n}(b:Cov B):state n (constraint B)=0:=by
  rw [constraint_parts,map_add,map_sum];simp only [map_sum];change (∑i:Fin n,∑j:Fin n,eval (mu i j*B j i))+(∑i:Fin n,eval (B i i))=_
  rw [nonabelian b];ring
def gauge (n:ℕ):Subalgebra ℝ (E n):=Subalgebra.comap rep (Subalgebra.centralizer ℝ (Set.range (fun ij:Fin n×Fin n=>rep (mu ij.1 ij.2))))
lemma gauge_iff (x:E n):x∈gauge n ↔ ∀i j,br (rep (mu i j)) (rep x)=0:=by
  rw [gauge,Subalgebra.mem_comap,Subalgebra.mem_centralizer_iff]
  constructor
  · intro h i j;exact sub_eq_zero.mpr (h _ ⟨(i,j),rfl⟩)
  · rintro h _ ⟨⟨i,j⟩,rfl⟩;exact sub_eq_zero.mp (h i j)
lemma constraint_gauge {B:Test n}(b:Cov B):constraint B∈gauge n:=by
  rw [gauge_iff];exact commute_trace (cov_mul shifted_cov b)
/-- The gauge-invariant quantum observable that is killed. -/
def rel {B:Test n}(b:Cov B):gauge n:=⟨constraint B,constraint_gauge b⟩
def surround (s t:E n)(B:Test n):Test n:=fun i j=>s*B i j*t
lemma sing_left (a:E n)(B:Test n)(k l:Fin n):mulT (sing a) B k l=a*B k l:=by simp [mulT,sing,ite_mul]
lemma sing_right (a:E n)(B:Test n)(k l:Fin n):mulT B (sing a) k l=B k l*a:=by simp [mulT,sing,mul_ite]
lemma surround_cov (s t:gauge n){B:Test n}(b:Cov B):Cov (surround (s:E n) (t:E n) B):=by
  have h:=cov_mul (cov_mul (cov_sing ((gauge_iff s.val).mp s.property)) b) (cov_sing ((gauge_iff t.val).mp t.property))
  simpa only [show mulT (mulT (sing (s:E n)) B) (sing (t:E n))=surround (s:E n) t B by funext i j;rw [sing_right,sing_left];rfl] using h
lemma shift_comm (s:gauge n)(i j:Fin n):rep (s:E n)*rep (shifted i j)=rep (shifted i j)*rep (s:E n):=by
  have k:=sub_eq_zero.mp ((gauge_iff _).mp s.property i j)
  by_cases h:i=j <;>simp only [shifted,sing,map_add,mul_add,add_mul,k] <;>simp [h]
lemma surround_rep (s t:gauge n)(B:Test n):rep ((s:E n)*constraint B*(t:E n))=rep (constraint (surround (s:E n) t B)):=by
  simp only [constraint,tr,mulT,surround,map_sum,map_mul,mul_sum,sum_mul]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  rw [←mul_assoc (rep (s:E n)) (rep (shifted i j)),shift_comm];simp [mul_assoc]
theorem spectator_null {B:Test n}(b:Cov B)(s t:gauge n):state n ((s:E n)*constraint B*(t:E n))=0:=by
  have h:=moment_null (surround_cov s t b)
  exact (congrArg (fun T:End n=>avgP n (readout T)) (surround_rep s t B)).trans h
/-- All nulls tested on both sides by every actual invariant spectator, not just the identity. -/
def radical (n:ℕ):TwoSidedIdeal (gauge n):=TwoSidedIdeal.mk'
  {x|∀s t:gauge n,state n ((s:E n)*(x:E n)*(t:E n))=0}
  (by intro s t;simp)
  (by intro x y hx hy s t;change state n ((s:E n)*((x:E n)+(y:E n))*(t:E n))=0
      rw [mul_add,add_mul,map_add,hx s t,hy s t,zero_add])
  (by intro x hx s t;change state n ((s:E n)*(-(x:E n))*(t:E n))=0
      rw [mul_neg,neg_mul,map_neg,hx s t,neg_zero])
  (by intro x y hy s t;simpa [mul_assoc] using hy (s*x) t)
  (by intro x y hx s t;simpa [mul_assoc] using hx s (y*t))
lemma radical_iff (v:gauge n):v∈radical n ↔∀s t:gauge n,state n ((s:E n)*(v:E n)*(t:E n))=0:=by simp [radical]
def relations (n:ℕ):Set (gauge n):={x|rep (x:E n)=0∨∃(B:Test n)(b:Cov B),x=rel b}
def ideal (n:ℕ):TwoSidedIdeal (gauge n):=TwoSidedIdeal.span (relations n)
/-- All CCR representation nulls, and every invariant moment-map contraction,
generate a genuine two-sided ideal annihilated with arbitrary physical spectators. -/
theorem ideal_le_radical (n:ℕ):ideal n≤radical n:=by
  apply TwoSidedIdeal.span_le.mpr;intro x h;change x∈radical n;rw [radical_iff]
  rcases h with k|⟨B,b,rfl⟩
  · intro s t;change avgP n (readout (rep _))=0
    have kz:rep ((s:E n)*(x:E n)*(t:E n))=0:=by rw [map_mul,map_mul,k,mul_zero,zero_mul]
    rw [kz];simp
  · exact spectator_null b
abbrev Quot (n:ℕ):=(ideal n).ringCon.Quotient
def proj (n:ℕ):gauge n→+*Quot n:=(ideal n).ringCon.mk'
lemma respects (a b:gauge n)(h:(ideal n).ringCon a b):state n (a:E n)=state n (b:E n):=by
  have hr:=ideal_le_radical n (((ideal n).rel_iff a b).mp h)
  have ht:=(radical_iff (a-b)).mp hr 1 1
  simpa using (sub_eq_zero.mp (by simpa using ht : state n (a:E n)-state n (b:E n)=0))
def expectation (n:ℕ):Quot n→ℝ:=Quotient.lift (fun a:gauge n=>state n (a:E n)) (respects (n:=n))
theorem descends (a:gauge n):expectation n (proj n a)=state n (a:E n):=rfl
lemma state_unit (n:ℕ):state n 1=1:=by
  have e:val (1:E n)=1:=by change down (rep (1:E n) 1)=_;have e₁:rep (1:E n)=(1:End n):=map_one rep;rw [e₁];change down (1:A n)=1;exact map_one down
  change avgP n (val 1)=_;rw [e];change (∫x:M2GasLoopAlgebra.Cfg n,QuantumGas.minor 1 x*atPoint (M2AllRankMomentMap.half x) 1)/M2MatrixWard.den n=1
  simp only [map_one,mul_one];exact div_self (M2MatrixWard.den_pos n).ne'
theorem quotient_unit (n:ℕ):expectation n 1=1:=by rw [←(proj n).map_one,descends];exact state_unit n
lemma quotient_zero (n:ℕ):expectation n 0=0:=by rw [←(proj n).map_zero,descends];exact (state n).map_zero
theorem proper (n:ℕ):Nontrivial (Quot n):=⟨⟨0,1,fun h=>by have e:=congrArg (expectation n) h;rw [quotient_zero,quotient_unit] at e;norm_num at e⟩⟩
#print axioms spectator_null
#print axioms ideal_le_radical
#print axioms descends
#print axioms proper
lemma proj_eq_iff (a b:gauge n):proj n a=proj n b ↔ a-b∈ideal n:=by
  constructor
  · intro h;exact ((ideal n).rel_iff a b).mp (Quotient.exact h)
  · intro h;exact Quotient.sound (((ideal n).rel_iff a b).mpr h)
lemma proj_of_rep (a b:gauge n)(h:rep (a:E n)=rep (b:E n)):proj n a=proj n b:=by
  apply (proj_eq_iff _ _).mpr;apply TwoSidedIdeal.subset_span;left
  change rep ((a:E n)-(b:E n))=0;rw [map_sub,h,sub_self]
lemma proj_rel {B:Test n}(b:Cov B):proj n (rel b)=0:=by
  rw [←(proj n).map_zero,proj_eq_iff,sub_zero];apply TwoSidedIdeal.subset_span;exact .inr ⟨B,b,rfl⟩
lemma quotient_add (x y:Quot n):expectation n (x+y)=expectation n x+expectation n y:=by
  refine Quotient.inductionOn₂ x y ?_;intro a b
  change expectation n (proj n a+proj n b)=expectation n (proj n a)+expectation n (proj n b)
  rw [←map_add,descends,descends,descends];exact map_add _ _ _
lemma quotient_intCast (m:ℤ):expectation n (m:Quot n)=(m:ℝ):=by
  rw [←map_intCast (proj n) m,descends]
  have h:(((m:gauge n):E n))=m • (1:E n):=by simp
  rw [h,map_zsmul,state_unit];simp

end
end AdS4CFT3.M2GaugeReduction
