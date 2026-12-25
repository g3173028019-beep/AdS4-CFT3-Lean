import AdS4CFT3.MirrorDeterminant
import AdS4CFT3.MassGasFourJet
import AdS4CFT3.MassGasFourMoments
import AdS4CFT3.CompactParameter

/-! # Exact centered variance as a short-range pair observable of the same gas
The Fourier-dual positive integrand is even in the source at every configuration.
Twice differentiating the genuine finite-dimensional integral leaves one diagonal
and one sum over unordered pairs, with no assumed fluctuation law. -/
noncomputable section
namespace AdS4CFT3.MassGas.Mirror
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Two Set
open scoped Topology ContDiff

def J (f:ℝ→ℝ) (a:ℝ):Prop := ∃b,EvenJet4 f a b
lemma Jone : J (fun _=>1) 0 := by
  refine ⟨0,contDiff_const,?_⟩;intro j hj;interval_cases j <;> norm_num [coeff4,iteratedDeriv_const]
lemma Jmul {f g:ℝ→ℝ} {a b:ℝ} (hf:J f a) (hg:J g b) : J (fun x=>f x*g x) (a+b) := by
  obtain ⟨_,h⟩:=hf;obtain ⟨_,h'⟩:=hg;exact ⟨_,h.mul h'⟩
lemma Jprod {ι:Type*} (t:Finset ι) (f:ι→ℝ→ℝ) (a:ι→ℝ) (hh:∀i∈t,J (f i) (a i)) :
    J (fun x=>∏i∈t,f i x) (∑i∈t,a i) := by
  classical
  induction t using Finset.induction_on with
  | empty=>simpa using Jone
  | @insert i t hi ih=>simp only [Finset.prod_insert hi,Finset.sum_insert hi]
                       exact Jmul (hh i (Finset.mem_insert_self ..)) (ih (fun j hj=>hh j (Finset.mem_insert_of_mem hj)))

lemma Jpow {f:ℝ→ℝ} {a:ℝ} (hf:J f a) (n:ℕ) : J (fun x=>f x^n) ((n:ℝ)*a) := by
  induction n with
  | zero=>simpa using Jone
  | succ n ih=>simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using Jmul ih hf

lemma single_den (w:ℝ) :
    EvenJet4 (fun t:ℝ=>1+sinh t^2*w^2) (2*w^2) (8*w^2) := by
  let A:=w^2/2
  have he : (fun t:ℝ=>1+sinh t^2*w^2)=(fun t:ℝ=>(1-A)+A*cosh (2*t)) := by
    funext t;rw [cosh_two_mul];unfold A;linear_combination -(w^2/2)*(cosh_sq_sub_sinh_sq t)
  refine ⟨by fun_prop,?_⟩;intro n hn;rw [he]
  by_cases h0:n=0
  · subst n;simp [A,coeff4]
  · rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero h0),iteratedDeriv_const_mul_field,
      (cosh_jet.scale 2).ev n hn]
    interval_cases n <;> norm_num [A,coeff4] at * <;> ring

abbrev V (n:ℕ) := Fin n→Fin n→ℝ
def shape {n:ℕ} (z:ℝ×V n) :=
  ((cosh z.1)⁻¹)^n * pairProd (fun i j=>(1+sinh z.1^2*(z.2 i j)^2)⁻¹)
lemma shape_smooth (n:ℕ) : ContDiff ℝ ∞ (@shape n) := by
  unfold shape pairProd;fun_prop (disch:=intros;positivity)
lemma shape_jet {n:ℕ} (u:V n) : J (fun s=>shape (s,u)) (-(n:ℝ)-2*pairSum (fun i j=>u i j^2)) := by
  have hd : J (fun t:ℝ=>(cosh t)⁻¹) (-1) := ⟨_,cosh_jet.inv (fun t=>(cosh_pos t).ne')⟩
  have hi (i j:Fin n): J (fun t:ℝ=>(1+sinh t^2*(u i j)^2)⁻¹) (-(2*(u i j)^2)) :=
    ⟨_,(single_den _).inv (fun t=>by positivity)⟩
  have hp:=Jprod Finset.univ (fun i:Fin n=>fun t:ℝ=>∏j∈Finset.univ.filter (i<·),(1+sinh t^2*(u i j)^2)⁻¹)
     (fun i=>∑j∈Finset.univ.filter (i<·),-(2*(u i j)^2))
     (fun i _=>Jprod _ _ _ (fun j _=>hi i j))
  have H:=Jmul (Jpow hd n) hp
  simpa only [shape,pairProd,pairSum,Finset.sum_neg_distrib,←Finset.mul_sum,mul_neg,one_mul,mul_one,sub_eq_add_neg] using H

def point {n:ℕ} (k:ℕ) (x:Vec n) : V n := fun i j=>(cosh ((scaled k x i-scaled k x j)/2))⁻¹
lemma point_cont (n k:ℕ) : Continuous (@point n k) := by unfold point scaled;fun_prop (disch:=intros;positivity)
lemma point_mem {n:ℕ} (k:ℕ) (x:Vec n) : point k x∈Icc (0:V n) 1 :=
  ⟨fun i j=>(inv_pos.mpr (cosh_pos _)).le,fun i j=>inv_le_one_of_one_le₀ (one_le_cosh _)⟩
lemma shape_mask {n:ℕ} (k:ℕ) (x:Vec n) (d:ℝ) : shape (d/2,point k x)=mask (scaled k x) d := by
  simp [shape,point,mask,pairWeight,h,inv_pow]

def pairObs {n:ℕ} (k:ℕ) (x:Vec n) := pairSum (fun i j=>h (scaled k x i-scaled k x j))
def pairMean (k n:ℕ) := ∫x:Vec n,pairObs k x ∂ensemble k n

lemma normalized {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) :
    normPartition k n m=∫x:Vec n,shape ((-π/2)*m,point k x) ∂ensemble k n := by
  have hz (x:Vec n) : mask (scaled k x) 0=1 := by simp [mask,pairWeight,pairProd]
  have h0:(partition k n 0).re=mass k n/(n.factorial:ℝ) := by
    rw [positive_representation hk,mul_zero,Complex.ofReal_re];simp only [hz,mul_one];rfl
  have hm (x:Vec n):shape ((-π/2)*m,point k x)=mask (scaled k x) (-π*m) := by
    rw [show (-π/2)*m=(-π*m)/2 by ring,shape_mask]
  rw [normPartition,h0,positive_representation hk,Complex.ofReal_re]
  simp_rw [hm,ensemble_integral hk,smul_eq_mul,show ∀x:Vec n,minor k x/mass k n*mask (scaled k x) (-π*m)=(minor k x*mask (scaled k x) (-π*m))/mass k n by intro x;ring,integral_div]
  have hf:(n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [(mass_pos hk n).ne']

lemma pair_bound {k n:ℕ} (x:Vec n) : 0≤pairObs k x ∧ pairObs k x≤(n:ℝ)^2 := by
  unfold pairObs pairSum;constructor
  · exact Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>(h_bounds _).1.le
  · calc _ ≤ ∑i:Fin n,∑_j∈Finset.univ.filter (i<·),(1:ℝ) := Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>(h_bounds _).2))
         _ ≤ ∑_i:Fin n,∑_j:Fin n,(1:ℝ) := Finset.sum_le_sum (fun i _=>Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>by norm_num))
         _ = _ := by simp [sq]
lemma pair_int {k n:ℕ} (hk:0<k) : Integrable (@pairObs n k) (ensemble k n) := by
  have := probability hk n
  have hc:Continuous (@pairObs n k) := by unfold pairObs pairSum h scaled;fun_prop (disch:=intros;positivity)
  exact (integrable_const (μ:=ensemble k n) ((n:ℝ)^2)).mono' hc.aestronglyMeasurable (.of_forall fun x=>by rw [Real.norm_of_nonneg (pair_bound x).1];exact (pair_bound x).2)

theorem centered_pair_identity {k:ℕ} (hk:0<k) (n:ℕ) :
    moment k n 2/4=(π/2)^2*((n:ℝ)+2*pairMean k n) := by
  let := probability hk n
  let b:ℝ:= -π/2
  let f (z:ℝ×V n):ℝ:=shape (b*z.1,z.2)
  have hs:ContDiff ℝ ∞ f := (shape_smooth n).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  have H:=CompactParameter.second (μ:=ensemble k n) (f:=f) (q:=point k) (isCompact_Icc (a:=(0:V n)) (b:=1)) (point_cont n k).measurable (point_mem k) hs 0
  have hh:normPartition k n=(fun t=>∫x:Vec n,f (t,point k x) ∂ensemble k n) := funext (normalized hk n)
  rw [←hh,second_moment hk] at H
  have hbase (x:Vec n) : pairSum (fun i j=>point k x i j^2)=pairObs k x := by simp [pairObs,point,h,inv_pow]
  have hj (x:Vec n):iteratedDeriv 2 (fun t=>f (t,point k x)) 0=b^2*(-(n:ℝ)-2*pairObs k x) := by
    obtain ⟨_,h⟩:=shape_jet (point k x)
    simpa [f,coeff4,hbase] using (h.scale b).ev 2 (by decide)
  simp_rw [hj,integral_const_mul,integral_sub (integrable_const _) ((pair_int hk).const_mul 2),integral_const,integral_const_mul] at H
  unfold pairMean;simp [b] at H;linear_combination -H

end AdS4CFT3.MassGas.Mirror
