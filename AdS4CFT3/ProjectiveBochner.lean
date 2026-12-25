import AdS4CFT3.ProjectiveBiform
import AdS4CFT3.ProjectiveLandauJets
/-! Magnetic Bochner calculation for CPⁿ in its genuine toric metric.
The n=2 specialization acts on the physical D4 normal line bundle. -/
noncomputable section
namespace AdS4CFT3.ProjectiveBochner
open ProjectiveBiform ToricGram ToricLift ProjectiveKKMetric ProjectiveLandauWaves ProjectiveLandauOperator ProjectiveLandauMonomials ProjectiveLandauJets MvPolynomial Complex
open scoped ComplexConjugate BigOperators
set_option maxHeartbeats 730000
variable (n:ℕ)
def mixedEval (x:Fin (n+1)→ℂ) (p:MixedPolynomial n):ℂ:=MvPolynomial.eval (Sum.elim x (fun i=>star (x i))) p
abbrev Ex:=(MixedIndex n)→₀ℕ
def exL (e:(Ex n)) (i:Fin (n+1)):ℕ:=e (.inl i)
def exR (e:(Ex n)) (i:Fin (n+1)):ℕ:=e (.inr i)
def evaluate (P:(MixedPolynomial n)):Fun n:=fun t p=>(mixedEval n) (z t p).ofLp P
theorem add_eval (P Q:(MixedPolynomial n)):(evaluate n) (P+Q)=(evaluate n) P+(evaluate n) Q:=by funext t p;exact (eval _).map_add _ _
theorem zero_eval:(evaluate n) 0=0:=by funext t p;exact (eval _).map_zero
theorem mon_eval (e:(Ex n)) (c:ℂ):(evaluate n) (monomial e c)=c • mon ((exL n) e) ((exR n) e):=by
  funext t p
  change aeval (Sum.elim (z t p).ofLp (fun i=>star (z t p i))) (monomial e c)=_
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_sum_type]
  simp only [Pi.smul_apply,smul_eq_mul,mon,Finset.prod_mul_distrib,exL,exR,Sum.elim_inl,Sum.elim_inr];rfl
theorem step_pair (e:(Ex n)) (c:ℂ) (i:Fin (n+1)):
    X (.inl i)*X (.inr i)*(pderiv (.inl i) (pderiv (.inr i) (monomial e c)))=
      (e (.inr i)) • ((e (.inl i)) • monomial e c):=by
  let f:(MixedPolynomial n):=monomial e c
  let iL:(MixedIndex n):=.inl i
  let iR:(MixedIndex n):=.inr i
  have ne:iR≠iL:=by simp [iR,iL]
  have F:X iR*pderiv iR f=e iR • f:=X_mul_pderiv_monomial
  have G:X iL*pderiv iL f=e iL • f:=X_mul_pderiv_monomial
  have J:pderiv iL (X iR*pderiv iR f)=X iR*pderiv iL (pderiv iR f):=by rw [pderiv_mul,pderiv_X_of_ne ne,zero_mul,zero_add]
  change X iL*X iR*pderiv iL (pderiv iR f)=e iR • (e iL • f)
  rw [mul_assoc,←J,F,map_nsmul,mul_smul_comm,G]
theorem unit_norm (t p:Vec n) (H:Regular t) (i:Fin (n+1)):
    z t p i*conj (z t p i)=(normsq t i:ℂ) ∧ 0<normsq t i:=by
  have cell (x θ:ℝ) (hx:0<x):W x θ*conj (W x θ)=(x:ℂ):=by rw [Complex.mul_conj'];exact_mod_cast norm_W hx.le θ
  exact Fin.cases (⟨cell _ 0 H.2,H.2⟩) (fun j=>⟨cell _ _ (H.1 j),H.1 j⟩) i
theorem pair_value (e:(Ex n)) (c:ℂ) (i:Fin (n+1)) (x:(MixedIndex n)→ℂ):
    (x (.inl i)*x (.inr i))*(eval x (pderiv (.inl i) (pderiv (.inr i) (monomial e c))))=
      (e (.inr i):ℂ)*((e (.inl i):ℂ)*eval x (monomial e c)):=by
  have h:=congrArg (eval x) ((step_pair n) e c i)
  simpa only [map_mul,eval_X,map_nsmul,nsmul_eq_mul,map_natCast] using h
theorem trace_term (e:(Ex n)) (c:ℂ) (i:Fin (n+1)) (t p:Vec n) (H:Regular t):
    (evaluate n) (pderiv (.inl i) (pderiv (.inr i) (monomial e c))) t p=
      ((((exL n) e i:ℝ)*((exR n) e i:ℝ)/normsq t i:ℝ):ℂ)*(evaluate n) (monomial e c) t p:=by
  let x:(MixedIndex n)→ℂ:=Sum.elim (z t p).ofLp (fun j=>conj (z t p j))
  let v:=(evaluate n) (monomial e c) t p
  let w:=(evaluate n) (pderiv (.inl i) (pderiv (.inr i) (monomial e c))) t p
  have h:(z t p i*conj (z t p i))*w=((exR n) e i:ℂ)*(((exL n) e i:ℂ)*v):=(pair_value n) e c i x
  rw [((unit_norm n) t p H i).1] at h
  have nz:(normsq t i:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ((unit_norm n) t p H i).2.ne'
  change w=_*v
  calc w=(normsq t i:ℂ)⁻¹*((normsq t i:ℂ)*w):=(inv_mul_cancel_left₀ nz w).symm
       _=_:=by rw [h];push_cast;ring
theorem trace (e:(Ex n)) (c:ℂ) (t p:Vec n) (H:Regular t):
    (evaluate n) ((mixedTrace n) (monomial e c)) t p=
      ((∑i,((exL n) e i:ℝ)*((exR n) e i:ℝ)/normsq t i:ℝ):ℂ)*(evaluate n) (monomial e c) t p:=by
  have sum_eval (F:Fin (n+1)→(MixedPolynomial n)):(evaluate n) (∑i,F i) t p=∑i,(evaluate n) (F i) t p:=map_sum (eval _) F Finset.univ
  rw [mixedTrace_apply,sum_eval,Complex.ofReal_sum,Finset.sum_mul];exact Finset.sum_congr rfl (fun i _=>(trace_term n) e c i t p H)
def lambda (a b:ℕ):ℝ:=((a:ℝ)+b)*((a:ℝ)+b+2*n)-((a:ℝ)-b)^2
theorem grades {a b:ℕ} {e:(Ex n)} (h:Finsupp.weight (biWeight n) e=(a,b)):
    total ((exL n) e)=a ∧ total ((exR n) e)=b:=by
  rw [(biWeight_eq n)] at h
  have l:=congrArg Prod.fst h;have r:=congrArg Prod.snd h
  change ((splitExponent n) e).1.degree=a at l;change ((splitExponent n) e).2.degree=b at r
  rw [Finsupp.degree_eq_sum] at l r
  constructor
  · unfold total exL;change (∑i:Fin (n+1),e (.inl i))=a at l;exact_mod_cast l
  · unfold total exR;change (∑i:Fin (n+1),e (.inr i))=b at r;exact_mod_cast r
theorem compute {a b:ℕ} {P:(MixedPolynomial n)} (hb:P∈(biSpace n) a b):
    Smooth ((a:ℝ)-b) ((evaluate n) P) ∧ ∀t p,Regular t→
      lap ((a:ℝ)-b) ((evaluate n) P) t p=4*(evaluate n) ((mixedTrace n) P) t p-((lambda n) a b:ℂ)*(evaluate n) P t p:=by
  change IsWeightedHomogeneous (biWeight n) P (a,b) at hb
  induction hb using IsWeightedHomogeneous.induction_on with
  | zero =>
    have S:=sm_smooth (0:ℂ) (mon_smooth ((a:ℝ)-b) (0:Fin (n+1)→ℕ) 0)
    simp only [zero_smul] at S;rw [(zero_eval n)];refine ⟨S,?_⟩
    intro t p H;simp [map_zero,(zero_eval n),lap,radial,angular,current,dt,cov,dp]
  | add P Q hp hq ip iq =>
    rw [(add_eval n)];refine ⟨add_smooth ip.1 iq.1,?_⟩
    intro t p H;rw [lap_add ip.1 iq.1 _ _ H,map_add,(add_eval n)];simp only [Pi.add_apply,ip.2 _ _ H,iq.2 _ _ H];ring
  | monomial e c hr =>
    have G:=(grades n) hr;let q:ℝ:=(a:ℝ)-b
    have S:=mon_smooth q ((exL n) e) ((exR n) e)
    rw [(mon_eval n)];refine ⟨sm_smooth c S,?_⟩;intro t p H
    rw [lap_smul c S _ _ H,(trace n) _ _ _ _ H,(mon_eval n)]
    have E:=monomial_operator ((exL n) e) ((exR n) e) t p H
    simp only [G.1,G.2] at E;simp only [q,Pi.smul_apply,smul_eq_mul,E,lambda];push_cast;ring
theorem eigen {a b:ℕ} (v:(harmonicBiforms n) a b) (t p:Vec n) (H:Regular t):
    lap ((a:ℝ)-b) ((evaluate n) v.val.val) t p= -((lambda n) a b:ℂ)*(evaluate n) v.val.val t p:=by
  rw [((compute n) v.val.property).2 _ _ H,show (mixedTrace n) v.val.val=0 from v.property,(zero_eval n)];simp

theorem levels (N j:ℕ):lambda n (N+j) j=2*n*N+4*j*(j+N+n):=by unfold lambda;push_cast;ring
theorem normal (j:ℕ) (P:harmonicBiforms 2 (j+1) j) (t p:Vec 2) (ht:Regular t):
    lap 1 (evaluate 2 P.val.val) t p= -(4+4*(j:ℂ)*(j+3))*evaluate 2 P.val.val t p:=by
  have h:=eigen 2 P t p ht
  have e:lambda 2 (j+1) j=4+4*(j:ℝ)*(j+3):=by unfold lambda;push_cast;ring
  rw [e,show ((j+1:ℕ):ℝ)-j=1 by push_cast;ring] at h;push_cast at h;exact h
end AdS4CFT3.ProjectiveBochner
#print axioms AdS4CFT3.ProjectiveBochner.compute
#print axioms AdS4CFT3.ProjectiveBochner.normal
