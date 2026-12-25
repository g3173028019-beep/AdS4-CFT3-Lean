import AdS4CFT3.ProjectiveLandauJets
/-! Exact magnetic Laplacian on ALL global (a,b) biforms on CP³,
not only axisymmetric trial functions. The centrifugal terms assemble
into the same mixed trace that cuts out traceless SU(4) multiplets.
Each such multiplet is therefore a true local differential eigenspace. -/
noncomputable section
namespace AdS4CFT3.ProjectiveMagneticModes
open ABJM ToricGram ToricLift ProjectiveKKMetric ProjectiveLandauWaves ProjectiveLandauOperator ProjectiveLandauMonomials ProjectiveLandauJets MvPolynomial Complex
open scoped ComplexConjugate BigOperators
set_option maxHeartbeats 650000
abbrev Ex:=MixedIndex→₀ℕ
def exL (e:Ex) (i:Fin 4):ℕ:=e (.inl i)
def exR (e:Ex) (i:Fin 4):ℕ:=e (.inr i)
def evaluate (P:MixedPolynomial):Fun 3:=fun t p=>mixedEval (z t p).ofLp P
theorem add_eval (P Q:MixedPolynomial):evaluate (P+Q)=evaluate P+evaluate Q:=by funext t p;exact (eval _).map_add _ _
theorem zero_eval:evaluate 0=0:=by funext t p;exact (eval _).map_zero
theorem mon_eval (e:Ex) (c:ℂ):evaluate (monomial e c)=c • mon (exL e) (exR e):=by
  funext t p
  change aeval (Sum.elim (z t p).ofLp (fun i=>star (z t p i))) (monomial e c)=_
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_sum_type]
  simp only [Pi.smul_apply,smul_eq_mul,mon,Finset.prod_mul_distrib,exL,exR,Sum.elim_inl,Sum.elim_inr];rfl
theorem step_pair (e:Ex) (c:ℂ) (i:Fin 4):
    X (.inl i)*X (.inr i)*(pderiv (.inl i) (pderiv (.inr i) (monomial e c)))=
      (e (.inr i)) • ((e (.inl i)) • monomial e c):=by
  let f:MixedPolynomial:=monomial e c
  let iL:MixedIndex:=.inl i
  let iR:MixedIndex:=.inr i
  have ne:iR≠iL:=by simp [iR,iL]
  have F:X iR*pderiv iR f=e iR • f:=X_mul_pderiv_monomial
  have G:X iL*pderiv iL f=e iL • f:=X_mul_pderiv_monomial
  have J:pderiv iL (X iR*pderiv iR f)=X iR*pderiv iL (pderiv iR f):=by rw [pderiv_mul,pderiv_X_of_ne ne,zero_mul,zero_add]
  change X iL*X iR*pderiv iL (pderiv iR f)=e iR • (e iL • f)
  rw [mul_assoc,←J,F,map_nsmul,mul_smul_comm,G]
theorem unit_norm (t p:Vec 3) (H:Regular t) (i:Fin 4):
    z t p i*conj (z t p i)=(normsq t i:ℂ) ∧ 0<normsq t i:=by
  have cell (x θ:ℝ) (hx:0<x):W x θ*conj (W x θ)=(x:ℂ):=by rw [Complex.mul_conj'];exact_mod_cast norm_W hx.le θ
  exact Fin.cases (⟨cell _ 0 H.2,H.2⟩) (fun j=>⟨cell _ _ (H.1 j),H.1 j⟩) i
theorem pair_value (e:Ex) (c:ℂ) (i:Fin 4) (x:MixedIndex→ℂ):
    (x (.inl i)*x (.inr i))*(eval x (pderiv (.inl i) (pderiv (.inr i) (monomial e c))))=
      (e (.inr i):ℂ)*((e (.inl i):ℂ)*eval x (monomial e c)):=by
  have h:=congrArg (eval x) (step_pair e c i)
  simpa only [map_mul,eval_X,map_nsmul,nsmul_eq_mul,map_natCast] using h
theorem trace_term (e:Ex) (c:ℂ) (i:Fin 4) (t p:Vec 3) (H:Regular t):
    evaluate (pderiv (.inl i) (pderiv (.inr i) (monomial e c))) t p=
      (((exL e i:ℝ)*(exR e i:ℝ)/normsq t i:ℝ):ℂ)*evaluate (monomial e c) t p:=by
  let x:MixedIndex→ℂ:=Sum.elim (z t p).ofLp (fun j=>conj (z t p j))
  let v:=evaluate (monomial e c) t p
  let w:=evaluate (pderiv (.inl i) (pderiv (.inr i) (monomial e c))) t p
  have h:(z t p i*conj (z t p i))*w=(exR e i:ℂ)*((exL e i:ℂ)*v):=pair_value e c i x
  rw [(unit_norm t p H i).1] at h
  have nz:(normsq t i:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (unit_norm t p H i).2.ne'
  change w=_*v
  calc w=(normsq t i:ℂ)⁻¹*((normsq t i:ℂ)*w):=(inv_mul_cancel_left₀ nz w).symm
       _=_:=by rw [h];push_cast;ring
theorem trace (e:Ex) (c:ℂ) (t p:Vec 3) (H:Regular t):
    evaluate (mixedTrace (monomial e c)) t p=
      ((∑i,(exL e i:ℝ)*(exR e i:ℝ)/normsq t i:ℝ):ℂ)*evaluate (monomial e c) t p:=by
  have sum_eval (F:Fin 4→MixedPolynomial):evaluate (∑i,F i) t p=∑i,evaluate (F i) t p:=map_sum (eval _) F Finset.univ
  rw [mixedTrace_apply,sum_eval,Complex.ofReal_sum,Finset.sum_mul];exact Finset.sum_congr rfl (fun i _=>trace_term e c i t p H)
def lambda (a b:ℕ):ℝ:=((a:ℝ)+b)*((a:ℝ)+b+6)-((a:ℝ)-b)^2
theorem grades {a b:ℕ} {e:Ex} (h:Finsupp.weight biWeight e=(a,b)):
    total (exL e)=a ∧ total (exR e)=b:=by
  rw [biWeight_eq] at h
  have l:=congrArg Prod.fst h;have r:=congrArg Prod.snd h
  change (splitExponent e).1.degree=a at l;change (splitExponent e).2.degree=b at r
  rw [Finsupp.degree_eq_sum] at l r
  constructor
  · unfold total exL;change (∑i:Fin 4,e (.inl i))=a at l;exact_mod_cast l
  · unfold total exR;change (∑i:Fin 4,e (.inr i))=b at r;exact_mod_cast r
theorem compute {a b:ℕ} {P:MixedPolynomial} (hb:P∈biSpace a b):
    Smooth ((a:ℝ)-b) (evaluate P) ∧ ∀t p,Regular t→
      lap ((a:ℝ)-b) (evaluate P) t p=4*evaluate (mixedTrace P) t p-(lambda a b:ℂ)*evaluate P t p:=by
  change IsWeightedHomogeneous biWeight P (a,b) at hb
  induction hb using IsWeightedHomogeneous.induction_on with
  | zero =>
    have S:=sm_smooth (0:ℂ) (mon_smooth ((a:ℝ)-b) (0:Fin 4→ℕ) 0)
    simp only [zero_smul] at S;rw [zero_eval];refine ⟨S,?_⟩
    intro t p H;simp [map_zero,zero_eval,lap,radial,angular,current,dt,cov,dp]
  | add P Q hp hq ip iq =>
    rw [add_eval];refine ⟨add_smooth ip.1 iq.1,?_⟩
    intro t p H;rw [lap_add ip.1 iq.1 _ _ H,map_add,add_eval];simp only [Pi.add_apply,ip.2 _ _ H,iq.2 _ _ H];ring
  | monomial e c hr =>
    have G:=grades hr;let q:ℝ:=(a:ℝ)-b
    have S:=mon_smooth q (exL e) (exR e)
    rw [mon_eval];refine ⟨sm_smooth c S,?_⟩;intro t p H
    rw [lap_smul c S _ _ H,trace _ _ _ _ H,mon_eval]
    have E:=monomial_operator (exL e) (exR e) t p H
    simp only [G.1,G.2] at E;simp only [q,Pi.smul_apply,smul_eq_mul,E,lambda];push_cast;ring
theorem eigen {a b:ℕ} (v:harmonicBiforms a b) (t p:Vec 3) (H:Regular t):
    lap ((a:ℝ)-b) (evaluate v.val.val) t p= -(lambda a b:ℂ)*evaluate v.val.val t p:=by
  rw [(compute v.val.property).2 _ _ H,show mixedTrace v.val.val=0 from v.property,zero_eval];simp
theorem levels (N n:ℕ):lambda (N+n) n=6*N+4*n*(n+N+3):=by unfold lambda;push_cast;ring
theorem gap (N:ℕ):lambda (N+1) 1-lambda N 0=4*(N+4):=by unfold lambda;push_cast;ring
end AdS4CFT3.ProjectiveMagneticModes
#print axioms AdS4CFT3.ProjectiveMagneticModes.compute
#print axioms AdS4CFT3.ProjectiveMagneticModes.eigen
#print axioms AdS4CFT3.ProjectiveMagneticModes.gap
