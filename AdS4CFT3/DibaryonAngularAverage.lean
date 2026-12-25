import AdS4CFT3.RankOneBFHaar
import AdS4CFT3.ToricVolume
/-! Orthogonality of the three homogeneous coordinates on an actual
projective CP² fiber in its moment/primitive-angle parametrization.
The two angular averages are genuine normalized Haar integrals. -/
noncomputable section
namespace AdS4CFT3.DibaryonAngularAverage
open RankOneBF ToricGram ToricLift HopfMetric MeasureTheory Complex
open scoped BigOperators ComplexConjugate
def a:Fin 3→ℤ:=![0,1,0]
def b:Fin 3→ℤ:=![0,0,1]
def char (i:Fin 3) (x y:T):ℂ:=ch (a i) x*ch (b i) y
def sampled (r:Fin 3→ℝ) (x y:T):E 2:=WithLp.toLp 2 (fun i=>(r i:ℂ)*char i x y)
def moments (t:Vec 2):Fin 3→ℝ:=![head t,t 0,t 1]
def roots (t:Vec 2):Fin 3→ℝ:=fun i=>Real.sqrt (moments t i)
theorem phase (u:ℝ):ch 1 (u:T)=expz (2*Real.pi*u):=by
  rw [AddCircle.fourier_coe_apply];change _=Complex.exp (((2*Real.pi*u:ℝ):ℂ)*I);push_cast;congr 1;ring
theorem honest (t:Vec 2) (x y:ℝ):sampled (roots t) (x:T) (y:T)=z t ![2*Real.pi*x,2*Real.pi*y]:=by
  have zero (t:T):ch 0 t=1:=AddCircle.fourier_zero
  apply PiLp.ext;intro i;fin_cases i
  · change (Real.sqrt (head t):ℂ)*(ch 0 _*ch 0 _)=W (head t) 0;rw [zero,zero,W];simp [expz]
  · change (Real.sqrt (t 0):ℂ)*(ch 1 _*ch 0 _)=W (t 0) (2*Real.pi*x);rw [zero,mul_one,phase];rfl
  · change (Real.sqrt (t 1):ℂ)*(ch 0 _*ch 1 _)=W (t 1) (2*Real.pi*y);rw [zero,one_mul,phase];rfl
theorem cmean (n m:ℤ) (x:T):conj (ch n x)*ch m x=ch (m-n) x:=by
  rw [←AddCircle.fourier_neg,sub_eq_add_neg,AddCircle.fourier_add,mul_comm]
theorem gram (i j:Fin 3) (x y:T):conj (char i x y)*char j x y=ch (a j-a i) x*ch (b j-b i) y:=by
  rw [char,char,map_mul,←cmean,←cmean];ring
def test (u:Fin 3→ℂ) (v:E 2):ℂ:=∑i,u i*v i
def coeff (u v:Fin 3→ℂ) (r:Fin 3→ℝ) (i j:Fin 3):ℂ:=conj (u i)*v j*(r i:ℂ)*(r j:ℂ)
theorem expansion (u v:Fin 3→ℂ) (r:Fin 3→ℝ) (x y:T):
    conj (test u (sampled r x y))*test v (sampled r x y)=
      ∑i,∑j,coeff u v r i j*ch (a j-a i) x*ch (b j-b i) y:=by
  simp only [test,map_sum,Finset.sum_mul,Finset.mul_sum];rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  change conj (u i*((r i:ℂ)*char i x y))*(v j*((r j:ℂ)*char j x y))=_
  simp only [map_mul,Complex.conj_ofReal];rw [show coeff u v r i j*ch (a j-a i) x*ch (b j-b i) y=coeff u v r i j*(ch (a j-a i) x*ch (b j-b i) y) by ring,←gram,coeff];ring
def avg (f:T→T→ℂ):ℂ:=∫x:T,∫y:T,f x y ∂μ ∂μ
theorem character_average (c:Fin 3→Fin 3→ℂ):
    avg (fun x y=>∑i,∑j,c i j*ch (a j-a i) x*ch (b j-b i) y)=∑i,c i i:=by
  have sumI (F:Fin 3→T→ℂ) (h:∀i,Continuous (F i)):
      (∫s:T,∑i,F i s ∂μ)=∑i,∫s:T,F i s ∂μ:=by apply integral_finsetSum;intro i _;exact (h i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ci (n:ℤ):Continuous (fun x:T=>ch n x):=(ch n).continuous
  have mean (x:T):
      (∫y:T,∑i,∑j,c i j*ch (a j-a i) x*ch (b j-b i) y ∂μ)=∑i,∑j,c i j*ch (a j-a i) x*(if b j=b i then 1 else 0):=by
    rw [sumI _ (by intro i;fun_prop (disch:=exact ci _))];apply Finset.sum_congr rfl;intro i _
    rw [sumI _ (by intro j;fun_prop (disch:=exact ci _))];apply Finset.sum_congr rfl;intro j _
    rw [integral_const_mul,ch_mean];simp only [sub_eq_zero]
  unfold avg;simp_rw [mean]
  rw [sumI _ (by intro i;fun_prop (disch:=exact ci _))];apply Finset.sum_congr rfl;intro i _
  rw [sumI _ (by intro j;fun_prop (disch:=exact ci _))]
  simp_rw [integral_mul_const,integral_const_mul,ch_mean,sub_eq_zero]
  fin_cases i <;> norm_num [a,b,Fin.sum_univ_three]
theorem pairing (u v:Fin 3→ℂ) (r:Fin 3→ℝ):
    avg (fun x y=>conj (test u (sampled r x y))*test v (sampled r x y))=
      ∑i,conj (u i)*v i*(r i:ℂ)^2:=by
  simp_rw [expansion];rw [character_average];apply Finset.sum_congr rfl;intro i _;unfold coeff;ring
end AdS4CFT3.DibaryonAngularAverage
#print axioms AdS4CFT3.DibaryonAngularAverage.honest
#print axioms AdS4CFT3.DibaryonAngularAverage.pairing
