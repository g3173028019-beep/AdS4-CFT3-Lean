import AdS4CFT3.TiltedPressure

/-! # Positive-mode perturbations of the canonical matrix gas
Vary the coefficient of any one odd exponential on an open interval
containing zero. All coefficients that enter the finite Gram inequality
remain positive. -/
noncomputable section
namespace AdS4CFT3.MassGas.Spectral
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology

def coeff (l:ℕ) (θ:ℝ) (j:ℕ) := strength j + if j=l then θ else 0
def profile (k:ℝ) (j:ℕ) (t:ℝ) := exp (-(modeRate k j)*|t|)
def y {n:ℕ} (k:ℝ) (j:ℕ) (x:Vec n) := pairSum (fun i b=>profile k j (x i-x b))
def M (k:ℝ) (l:ℕ) (θ:ℝ) (m:ℕ) := ∑j∈Finset.range m,2*coeff l θ j/modeRate k j
def B (k:ℝ) (l:ℕ) (θ:ℝ) (m:ℕ) := ∑j∈Finset.range m,coeff l θ j/(modeRate k j)^3
def S (l:ℕ) (θ:ℝ) (m:ℕ) := ∑j∈Finset.range m,coeff l θ j
def good (l:ℕ) (θ:ℝ) := -strength l<θ

lemma rate_pos {k:ℝ} (hk:0<k) (j:ℕ) : 0<modeRate k j := div_pos (oddFreq_pos _) hk
lemma coeff_pos {l:ℕ} {θ:ℝ} (ht:good l θ) (j:ℕ) : 0<coeff l θ j := by
  by_cases he:j=l
  · subst j;simpa [coeff,good,neg_lt_iff_pos_add'] using ht
  · simp only [coeff,if_neg he,add_zero];exact div_pos (by norm_num) (oddFreq_pos _)
lemma M_pos {k:ℝ} (hk:0<k) {l:ℕ} {θ:ℝ} (ht:good l θ) {m:ℕ} (hm:0<m) : 0<M k l θ m :=
  Finset.sum_pos (fun j _=>div_pos (mul_pos (by norm_num) (coeff_pos ht j)) (rate_pos hk j)) ⟨0,Finset.mem_range.mpr hm⟩
lemma M_eq {k:ℝ} {l m:ℕ} (hl:l<m) (θ:ℝ) : M k l θ m=partialMass k m+2*θ/modeRate k l := by
  have hh (j:ℕ) : 2*coeff l θ j/modeRate k j=2*strength j/modeRate k j+if j=l then 2*θ/modeRate k l else 0 := by
    by_cases h:j=l <;> simp [coeff,h] <;> ring
  simp only [M,hh,Finset.sum_add_distrib,partialMass,Finset.sum_ite_eq',Finset.mem_range,if_pos hl]
lemma M_tendsto {k:ℝ} (hk:0<k) (l:ℕ) (θ:ℝ) :
    Tendsto (M k l θ) atTop (𝓝 (π^2*k+2*θ/modeRate k l)) :=
  ((partialMass_tendsto hk).add_const _).congr' (by filter_upwards [eventually_gt_atTop l] with m hm;exact (M_eq hm θ).symm)

lemma single {k A β:ℝ} (hk:0<k) (hA:0≤A) (hβ:0<β) {n:ℕ} (x:Vec n) (v:ℝ) (j:ℕ) :
    v*(2*β/modeRate k j)/2*(∑i,tent A (x i))-v^2*A/2*(β/modeRate k j^3)-
     v^2*A^3/12*(2*β/modeRate k j)-(n:ℝ)/2*β≤pairSum (fun i b=>β*profile k j (x i-x b)) := by
  let c:=modeRate k j
  have hc:0<c:=rate_pos hk j
  let K (i b:Fin n) := exp (-c*|x i-x b|)
  have hS (i b:Fin n) : K i b=K b i := by unfold K;rw [abs_sub_comm]
  have hZ:(∑i,∑b,K i b)=(n:ℝ)+2*pairSum K := by rw [diagonal_pair_decomposition K hS];simp [K]
  have H:=mul_le_mul_of_nonneg_left (exponential_tent_bound hc hA x (v/c)) hβ.le
  change β*(_-_)≤β*((∑i,∑b,K i b)/2) at H
  rw [hZ] at H
  have hp : pairSum (fun i b=>β*profile k j (x i-x b))=β*pairSum K := by simp only [pairSum,profile,K,c,Finset.mul_sum]
  rw [hp]
  change v*(2*β/c)/2*_-v^2*A/2*(β/c^3)-v^2*A^3/12*(2*β/c)-(n:ℝ)/2*β≤β*pairSum K
  field_simp at H ⊢;nlinarith only [H]

lemma trunc {k t:ℝ} (hk:0<k) (ht:t≠0) {l m:ℕ} (hl:l<m) (θ:ℝ) :
    (∑j∈Finset.range m,coeff l θ j*profile k j t) ≤ interaction k t+θ*profile k l t := by
  have HH (j:ℕ) : coeff l θ j*profile k j t=mode k j t+if j=l then θ*profile k l t else 0 := by
    by_cases h:j=l <;> simp [coeff,h,profile,mode,modeRate,strength] <;> ring
  simp only [HH,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_range,if_pos hl]
  gcongr;exact finite_modes_le hk ht m

lemma interaction_bound {k A θ:ℝ} (hk:0<k) (hA:0≤A) {l m:ℕ} (ht:good l θ) (hl:l<m)
    {n:ℕ} (x:Vec n) (hx:Function.Injective x) (v:ℝ) :
    v*M k l θ m/2*(∑i,tent A (x i))-v^2*A/2*B k l θ m-v^2*A^3/12*M k l θ m-(n:ℝ)/2*S l θ m ≤
    pairSum (fun i b=>interaction k (x i-x b)+θ*profile k l (x i-x b)) := by
  have hb:=Finset.sum_le_sum (s:=Finset.range m) (fun j _=>single hk hA (coeff_pos ht j) x v j)
  have hle : (∑j∈Finset.range m,pairSum (fun i b=>coeff l θ j*profile k j (x i-x b))) ≤ pairSum (fun i b=>interaction k (x i-x b)+θ*profile k l (x i-x b)) := by
    unfold pairSum;rw [Finset.sum_comm];apply Finset.sum_le_sum;intro i _
    rw [Finset.sum_comm];apply Finset.sum_le_sum;intro b hb
    exact trunc hk (sub_ne_zero.mpr (fun h=>(Finset.mem_filter.mp hb).2.ne (hx h))) hl θ
  apply le_trans _ (hb.trans hle)
  unfold M B S
  simp only [Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_div,Finset.sum_mul,mul_div_assoc]
  apply le_of_eq;ring_nf;rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.range m)];ring

def cert (k:ℝ) (l:ℕ) (θ:ℝ) (m n:ℕ) (s A:ℝ) :=
  s*(n:ℝ)*A/2-(s/M k l θ m)^2*A/2*B k l θ m-(s/M k l θ m)^2*A^3/12*M k l θ m-(n:ℝ)/2*S l θ m

lemma trap_bound {k A θ:ℝ} (hk:0<k) (hA:0≤A) {l m:ℕ} (ht:good l θ) (hl:l<m)
    {n:ℕ} (x:Vec n) (hx:Function.Injective x) (s:ℝ) (hs:0≤s) :
    cert k l θ m n s A≤s/2*(∑i,|x i|)+pairSum (fun i b=>interaction k (x i-x b))+θ*y k l x := by
  have H:=interaction_bound hk hA ht hl x hx (s/M k l θ m)
  rw [div_mul_cancel₀ _ (M_pos hk ht (Nat.zero_lt_of_lt hl)).ne'] at H
  have ht' : (n:ℝ)*A≤(∑i,|x i|)+∑i,tent A (x i) := by
    rw [←Finset.sum_add_distrib]
    calc (n:ℝ)*A = ∑_i:Fin n,A := by simp
         _≤_ := Finset.sum_le_sum (fun i _=>by unfold tent;linarith [le_max_left (A-|x i|) 0])
  have hY : pairSum (fun i b=>interaction k (x i-x b)+θ*profile k l (x i-x b))=pairSum (fun i b=>interaction k (x i-x b))+θ*y k l x := by simp [y,pairSum,Finset.sum_add_distrib,Finset.mul_sum]
  rw [hY] at H;unfold cert
  nlinarith only [H,mul_le_mul_of_nonneg_left ht' hs]

end AdS4CFT3.MassGas.Spectral
