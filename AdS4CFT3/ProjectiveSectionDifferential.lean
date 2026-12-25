import AdS4CFT3.ProjectiveSphere
/-! Gauge-covariant differential on actual projective polynomial sections
in arbitrary dimension. Formula uses Euler derivatives and the real trace,
not spectral labels, and agrees with toric covariant divergence. -/
noncomputable section
namespace AdS4CFT3.ProjectiveSectionDifferential
open ProjectiveBiform ProjectiveBochner ProjectiveSphere ToricGram ToricLift ProjectiveLandauWaves MvPolynomial
open scoped BigOperators
variable (n:ℕ)
def eu (s:Fin (n+1)→(MixedIndex n)) (P:(MixedPolynomial n)):(MixedPolynomial n):=∑i,X (s i)*pderiv (s i) P
theorem eu_add (s:Fin (n+1)→(MixedIndex n)) (P Q:(MixedPolynomial n)):(eu n) s (P+Q)=(eu n) s P+(eu n) s Q:=by simp [eu,map_add,mul_add,Finset.sum_add_distrib]
theorem eu_nsmul (s:Fin (n+1)→(MixedIndex n)) (k:ℕ) (P:(MixedPolynomial n)):(eu n) s (k • P)=k • (eu n) s P:=by
  simp [eu,map_nsmul,mul_smul_comm,Finset.smul_sum];apply Finset.sum_congr rfl;intro i _;ring
theorem eu_monomial (s:Fin (n+1)→(MixedIndex n)) (e:(Ex n)) (c:ℂ):
    (eu n) s (monomial e c)=(∑i,e (s i)) • monomial e c:=by simp only [eu,X_mul_pderiv_monomial,Finset.sum_smul]
theorem eulers {a b:ℕ} {P:(MixedPolynomial n)} (h:P∈(biSpace n) a b):
    (eu n) Sum.inl P=a • P ∧ (eu n) Sum.inr P=b • P:=by
  change IsWeightedHomogeneous (biWeight n) P (a,b) at h
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp [eu]
  | add p q _ _ hp hq => simp [(eu_add n),hp,hq,smul_add]
  | monomial e c he =>
    rw [(biWeight_eq n)] at he
    have l:=congrArg Prod.fst he;have r:=congrArg Prod.snd he
    change ((splitExponent n) e).1.degree=a at l;change ((splitExponent n) e).2.degree=b at r
    rw [Finsupp.degree_eq_sum] at l r
    exact ⟨((eu_monomial n) _ _ _).trans (congrArg (fun m:ℕ=>m • monomial e c) l),
      ((eu_monomial n) _ _ _).trans (congrArg (fun m:ℕ=>m • monomial e c) r)⟩
def diff (P:(MixedPolynomial n)):(MixedPolynomial n):=
  4 • (eu n) Sum.inl ((eu n) Sum.inr P)+(2*n) • ((eu n) Sum.inl P+(eu n) Sum.inr P)-4 • ((mixedRadius n)*(mixedTrace n) P)
theorem global_formula {a b:ℕ} {P:(MixedPolynomial n)} (h:P∈(biSpace n) a b):
    (diff n) P=((lambda n) a b:ℂ) • P-4 • ((mixedRadius n)*(mixedTrace n) P):=by
  have E:=(eulers n) h
  have C:((lambda n) a b:ℂ)=((4*a*b+2*n*(a+b):ℕ):ℂ):=by unfold lambda;push_cast;ring
  rw [diff,E.2,(eu_nsmul n),E.1,C]
  simp only [nsmul_eq_mul, MvPolynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    map_add,map_mul,map_ofNat,MvPolynomial.C_eq_natCast];ring
theorem geometric {a b:ℕ} {P:(MixedPolynomial n)} (h:P∈(biSpace n) a b) (t p:ToricGram.Vec n) (ht:Regular t):
    (evaluate n) ((diff n) P) t p = -ProjectiveLandauOperator.lap ((a:ℝ)-b) ((evaluate n) P) t p:=by
  let u:(Sphere n):=⟨z t p,by rw [mem_sphere_zero_iff_norm];exact sphere _ _ (fun i=>(ht.1 i).le) ht.2.le⟩
  have R:(mixedEval n) (z t p).ofLp (mixedRadius n)=1:=by change (mixedEval n) (fun i=>u.val i) (mixedRadius n)=1;rw [←(spherePoly_apply n),(sphere_radius_one n)];rfl
  rw [(global_formula n) h,((compute n) h).2 _ _ ht]
  change (mixedEval n) (z t p).ofLp (((lambda n) a b:ℂ) • P-4 • ((mixedRadius n)*(mixedTrace n) P))=_
  unfold mixedEval at R; simp only [evaluate,mixedEval,MvPolynomial.smul_eq_C_mul,map_sub,map_mul,eval_C,map_nsmul,R,one_mul];simp only [nsmul_eq_mul,Nat.cast_ofNat];ring
end AdS4CFT3.ProjectiveSectionDifferential
#print axioms AdS4CFT3.ProjectiveSectionDifferential.geometric
