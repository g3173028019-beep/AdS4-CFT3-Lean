import AdS4CFT3.MirrorJet

/-! # Exact finite-rank fourth mass derivative in the mirror integral
The cumulants of a product of normalized even factors add. The true fourth
derivative also keeps the square of the fluctuating second derivative. -/
noncomputable section
namespace AdS4CFT3.MassGas.Mirror
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Two Set
open scoped Topology ContDiff

def Kjet (f:ℝ→ℝ) (a b:ℝ) := EvenJet4 f a (3*a^2+b)
lemma Kmul {f g:ℝ→ℝ} {a b c d:ℝ} (h:Kjet f a b) (h':Kjet g c d) : Kjet (fun x=>f x*g x) (a+c) (b+d) := by
  unfold Kjet at *;convert h.mul h' using 1 <;> ring
lemma Kone:Kjet (fun _=>1) 0 0 := by
  refine ⟨contDiff_const,?_⟩;intro n hn;interval_cases n <;> norm_num [coeff4,iteratedDeriv_const]
lemma Kprod {ι:Type*} (t:Finset ι) (f:ι→ℝ→ℝ) (a b:ι→ℝ) (h:∀i∈t,Kjet (f i) (a i) (b i)) :
    Kjet (fun x=>∏i∈t,f i x) (∑i∈t,a i) (∑i∈t,b i) := by
  classical
  induction t using Finset.induction_on with
  | empty=>simpa using Kone
  | @insert i t hi ih=>simp only [Finset.prod_insert hi,Finset.sum_insert hi]
                       exact Kmul (h i (Finset.mem_insert_self ..)) (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))
lemma Kpow {f:ℝ→ℝ} {a b:ℝ} (h:Kjet f a b) (n:ℕ) : Kjet (fun x=>f x^n) ((n:ℝ)*a) ((n:ℝ)*b) := by
  induction n with
  | zero=>simpa using Kone
  | succ n ih=>simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using Kmul ih h

def noise4 {n:ℕ} (u:V n) := 2*(n:ℝ)+pairSum (fun i j=>12*(u i j)^4-8*(u i j)^2)
lemma shape_K {n:ℕ} (u:V n) : Kjet (fun t=>shape (t,u)) (-(n:ℝ)-2*pairSum (fun i j=>u i j^2)) (noise4 u) := by
  have hd:Kjet (fun x=>(cosh x)⁻¹) (-1) 2 := by unfold Kjet;convert cosh_jet.inv (fun x=>(cosh_pos x).ne') using 1 <;> ring
  have hp (i j:Fin n): Kjet (fun x=>(1+sinh x^2*(u i j)^2)⁻¹) (-(2*(u i j)^2)) (12*(u i j)^4-8*(u i j)^2) := by
    unfold Kjet;convert (single_den _).inv (fun t=>by positivity) using 1 <;> ring
  have H:=Kprod Finset.univ (fun i:Fin n=>fun t:ℝ=>∏j∈Finset.univ.filter (i<·),(1+sinh t^2*(u i j)^2)⁻¹)
     (fun i=>∑j∈Finset.univ.filter (i<·),-(2*(u i j)^2))
     (fun i=>∑j∈Finset.univ.filter (i<·),(12*(u i j)^4-8*(u i j)^2))
     (fun i _=>Kprod _ _ _ _ (fun j _=>hp i j))
  simpa only [shape,pairProd,pairSum,noise4,Finset.sum_neg_distrib,←Finset.mul_sum,mul_neg,one_mul,mul_one,sub_eq_add_neg,mul_comm (n:ℝ) 2] using Kmul (Kpow hd n) H

lemma entire_deriv {U:Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {W:Type*} [MeasurableSpace W] {μ:Measure W} [IsFiniteMeasure μ]
    {K:Set U} (hK:IsCompact K) {q:W→U} (hq:Measurable q) (hqK:∀x,q x∈K) (r:ℕ)
    {f:ℝ×U→ℝ} (hf:ContDiff ℝ ∞ f) (s:ℝ) :
    iteratedDeriv r (fun t=>∫x,f (t,q x) ∂μ) s=∫x,iteratedDeriv r (fun t=>f (t,q x)) s ∂μ := by
  induction r generalizing f with
  | zero=>simp
  | succ r ih=>
    have hleft : deriv (fun t=>∫x,f (t,q x) ∂μ)=fun t=>∫x,CompactParameter.D f (t,q x) ∂μ :=
      funext fun t=>(CompactParameter.deriv_under hK hq hqK hf t).deriv
    have hright (u:U):deriv (fun t=>f (t,u))=fun t=>CompactParameter.D f (t,u) := funext fun t=>(CompactParameter.slice hf u t).deriv
    simp only [iteratedDeriv_succ',hleft,hright];apply ih (CompactParameter.D_smooth hf)

def jet4Obs {n:ℕ} (k:ℕ) (x:Vec n) := 3*((n:ℝ)+2*pairObs k x)^2+noise4 (point k x)

theorem fourth_pair_identity {k:ℕ} (hk:0<k) (n:ℕ) :
    moment k n 4/16=(π/2)^4*(∫x:Vec n,jet4Obs k x ∂ensemble k n) := by
  let := probability hk n
  let b:ℝ:= -π/2
  let f (z:ℝ×V n):ℝ:=shape (b*z.1,z.2)
  have hs:ContDiff ℝ ∞ f := (shape_smooth n).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  have H:=entire_deriv (μ:=ensemble k n) (f:=f) (q:=point k) (isCompact_Icc (a:=(0:V n)) (b:=1)) (point_cont n k).measurable (point_mem k) 4 hs 0
  have hh:normPartition k n=(fun t=>∫x:Vec n,f (t,point k x) ∂ensemble k n) := funext (normalized hk n)
  rw [←hh,fourth_moment hk] at H
  have hbase (x:Vec n) : pairSum (fun i j=>point k x i j^2)=pairObs k x := by simp [pairObs,point,h,inv_pow]
  have hj (x:Vec n):iteratedDeriv 4 (fun t=>f (t,point k x)) 0=b^4*jet4Obs k x := by
    have h:=(shape_K (point k x)).scale b
    have H4:=h.ev 4 (by decide)
    change iteratedDeriv 4 (fun t=>f (t,point k x)) 0=b^4*(3*(-(n:ℝ)-2*pairSum (fun i j=>point k x i j^2))^2+noise4 (point k x)) at H4
    rw [H4,hbase];unfold jet4Obs;ring
  simp_rw [hj,integral_const_mul] at H;rw [show b^4=(π/2)^4 by dsimp [b];ring] at H;exact H

end AdS4CFT3.MassGas.Mirror
