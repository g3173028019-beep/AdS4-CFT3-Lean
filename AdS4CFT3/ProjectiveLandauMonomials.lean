import AdS4CFT3.ProjectiveLandauOperator
/-! Identification of the separated toric solutions with honest globally
defined homogeneous and bihomogeneous monomials on the Hopf cover.
The Fourier exponents and square-root amplitudes are derived from the
actual normalized homogeneous lift. -/
noncomputable section
namespace AdS4CFT3.ProjectiveLandauMonomials
open ToricGram ToricLift HopfMetric ProjectiveKKMetric ProjectiveLandauWaves ProjectiveLandauOperator Complex Filter
open scoped ComplexConjugate BigOperators Topology
theorem eadd (a b:ℝ):expz (a+b)=expz a*expz b:=by simp [expz,Circle.exp_add]
theorem eneg (a:ℝ):expz (-a)=conj (expz a):=by rw [expz,expz,Circle.exp_neg,Circle.coe_inv_eq_conj]
theorem enat (a:ℝ) (n:ℕ):expz ((n:ℝ)*a)=(expz a)^n:=by
  change ((Circle.exp ((n:ℝ)*a)):ℂ)=_;rw [←nsmul_eq_mul,Circle.exp_nsmul,Circle.coe_pow];rfl
theorem esum {ι:Type*} (s:Finset ι) (a:ι→ℝ):expz (∑i∈s,a i)=∏i∈s,expz (a i):=by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expz]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,eadd,ih]
theorem root_exp {x:ℝ} (hx:0<x):Real.exp (Real.log x/2)=Real.sqrt x:=by
  apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
  rw [←Real.exp_nat_mul,Nat.cast_ofNat,show (2:ℝ)*(Real.log x/2)=Real.log x by ring,Real.exp_log hx,Real.sq_sqrt hx.le]
theorem single {x:ℝ} (hx:0<x) (p:ℝ) (a b:ℕ):
    W x p^a*conj (W x p)^b=(Real.exp ((((a:ℝ)+b)/2)*Real.log x):ℂ)*expz (((a:ℝ)-b)*p):=by
  have A:Real.exp ((((a:ℝ)+b)/2)*Real.log x)=(Real.sqrt x)^(a+b):=by
    rw [←root_exp hx,←Real.exp_nat_mul];congr 1;push_cast;ring
  rw [A,sub_mul,sub_eq_add_neg,eadd,eneg,enat,enat,W,map_mul,Complex.conj_ofReal,Complex.ofReal_pow]
  simp only [mul_pow,map_pow,pow_add];ring
def total {n:ℕ} (a:Fin (n+1)→ℕ):ℝ:=∑i,(a i:ℝ)
def half {n:ℕ} (a b:Fin (n+1)→ℕ) (i:Fin (n+1)):ℝ:=((a i:ℝ)+b i)/2
def weight {n:ℕ} (a b:Fin (n+1)→ℕ) (i:Fin (n+1)):ℝ:=(a i:ℝ)-b i
def mon {n:ℕ} (a b:Fin (n+1)→ℕ):Fun n:=fun t p=>∏i,(z t p i)^a i*conj (z t p i)^b i
def solution {n:ℕ} (a b:Fin (n+1)→ℕ):Fun n:=wave (half a b 0) (fun i=>half a b i.succ) (fun i=>weight a b i.succ)
theorem lift_eq {n:ℕ} (a b:Fin (n+1)→ℕ) (t p:Vec n) (H:Regular t):mon a b t p=solution a b t p:=by
  rw [mon,Fin.prod_univ_succ]
  change W (head t) 0^(a 0)*conj (W (head t) 0)^(b 0)*∏i:Fin n,(W (t i) (p i))^(a i.succ)*conj (W (t i) (p i))^(b i.succ)=_
  simp_rw [single H.2,fun i=>single (H.1 i) (p i) (a i.succ) (b i.succ)]
  simp only [solution,wave,phase,logAmp,half,weight,mul_zero,expz,Circle.exp_zero,Circle.coe_one,mul_one,Finset.prod_mul_distrib,Real.exp_add,Real.exp_sum,Complex.ofReal_mul,Complex.ofReal_prod]
  rw [←mul_assoc];congr 1
  change (∏i,expz (((a i.succ:ℝ)-b i.succ)*p i))=expz (∑i,((a i.succ:ℝ)-b i.succ)*p i)
  exact (esum _ _).symm
theorem deps {n:ℕ} (a b:Fin (n+1)→ℕ):
    D (half a b 0) (fun i=>half a b i.succ)=(total a+total b)/2 ∧
    weight a b 0+(∑i:Fin n,weight a b i.succ)=total a-total b:=by
  simp only [D,half,weight,total,Fin.sum_univ_succ,Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_add_distrib];constructor <;> ring
theorem congrR {n:ℕ} {f g:Fun n} (h:∀t p,Regular t→f t p=g t p) (q:ℝ) {t:Vec n} (H:Regular t) (p:Vec n):
    lap q f t p=lap q g t p:=by
  have r (t p:Vec n) (H:Regular t) (i:Fin n):dt f i t p=dt g i t p:=
    Filter.EventuallyEq.deriv_eq (f₁:=fun s=>f (move t i s) p) (f:=fun s=>g (move t i s) p) ((regular_near H i).mono (fun s hs=>h _ p hs))
  have c (t p:Vec n) (H:Regular t) (i:Fin n):current f i t p=current g i t p:=by simp only [current,fun j=>r t p H j]
  have a (t p:Vec n) (H:Regular t) (i:Fin n):cov q f i t p=cov q g i t p:=by simp only [cov,dp,fun s=>h t (move p i s) H,h t p H]
  have a2 (i j):cov q (cov q f j) i t p=cov q (cov q g j) i t p:=by simp only [cov,dp,fun z=>h t z H]
  have r2 (i):dt (current f i) i t p=dt (current g i) i t p:=Filter.EventuallyEq.deriv_eq (f₁:=fun s=>current f i (move t i s) p) (f:=fun s=>current g i (move t i s) p) ((regular_near H i).mono (fun s hs=>c _ p hs i))
  simp only [lap,radial,angular,r2,a2]
def normsq {n:ℕ} (t:Vec n):Fin (n+1)→ℝ:=Fin.cons (head t) t
theorem exponent {n:ℕ} (a b:Fin (n+1)→ℕ) (t:Vec n):
    let L:=total a+total b;let q:=total a-total b
    4*rVal (half a b 0) (fun i=>half a b i.succ) t-aVal q (fun i=>weight a b i.succ) t=
      4*(∑i,(a i:ℝ)*(b i:ℝ)/normsq t i)-(L*(L+2*n)-q^2):=by
  dsimp only;rw [rVal,aVal,(deps a b).1,show total a-total b-(∑i:Fin n,weight a b i.succ)=weight a b 0 by linarith [(deps a b).2]]
  have E (j) (w:ℝ): 4*(half a b j)^2/w-(weight a b j)^2/w=4*((a j:ℝ)*b j/w):=by unfold half weight;ring
  have X:4*(∑i:Fin n,(half a b i.succ)^2/t i)-(∑i:Fin n,(weight a b i.succ)^2/t i)=4*∑i:Fin n,(a i.succ:ℝ)*b i.succ/t i:=by
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro i _;linear_combination E i.succ (t i)
  rw [Fin.sum_univ_succ (fun i=>(a i:ℝ)*(b i:ℝ)/normsq t i)]
  simp only [normsq,Fin.cons_zero,Fin.cons_succ];linear_combination X+E 0 (head t)
theorem monomial_operator {n:ℕ} (a b:Fin (n+1)→ℕ) (t p:Vec n) (H:Regular t):
    let L:=total a+total b;let q:=total a-total b
    lap q (mon a b) t p=((4*(∑i,(a i:ℝ)*(b i:ℝ)/normsq t i)-(L*(L+2*n)-q^2):ℝ):ℂ)*mon a b t p:=by
  dsimp only;rw [congrR (lift_eq a b) _ H p,solution,magnetic_wave _ _ _ _ _ _ H,exponent,lift_eq a b t p H];rfl
end AdS4CFT3.ProjectiveLandauMonomials
#print axioms AdS4CFT3.ProjectiveLandauMonomials.lift_eq
#print axioms AdS4CFT3.ProjectiveLandauMonomials.monomial_operator
