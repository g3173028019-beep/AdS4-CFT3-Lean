import AdS4CFT3.RealMassPressure
/-! # The true finite-mass condensate insertion in mirror variables
The mass coordinate q=sinh²(πm/2) has a globally concave configuration action.
Its tangent field is a bounded observable at every finite rank. -/
noncomputable section
namespace AdS4CFT3.MassGas.Condensate
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology
def coord (m:ℝ) := sinh ((π/2)*m)^2
def pairH {n:ℕ} (k:ℝ) (x:Vec n) (i j:Fin n) := Mirror.h ((x i-x j)/k)
def V {n:ℕ} (q k:ℝ) (x:Vec n) := (n:ℝ)/2*log (1+q)+pairSum (fun i j=>log (1+q*pairH k x i j))
def B {n:ℕ} (q k:ℝ) (x:Vec n) := (n:ℝ)/2/(1+q)+pairSum (fun i j=>pairH k x i j/(1+q*pairH k x i j))
def W {n:ℕ} (q k:ℝ) (x:Vec n) := exp (-V q k x)
def massQ (k n:ℕ) (q:ℝ) := ∫x:Vec n,W q k x ∂ensemble k n
def chargeQ (k n:ℕ) (q:ℝ) := (∫x:Vec n,W q k x*B q k x ∂ensemble k n)/massQ k n q
lemma log_tangent {s t h:ℝ} (hs:0≤s) (ht:0≤t) (hh:0≤h) :
    log (1+t*h)-log (1+s*h)≤(t-s)*(h/(1+s*h)) := by
  have H:0<1+s*h:=by positivity
  have J:0<1+t*h:=by positivity
  rw [←log_div J.ne' H.ne'];apply (log_le_sub_one_of_pos (div_pos J H)).trans_eq;field_simp;ring
lemma V_support {s t:ℝ} (hs:0≤s) (ht:0≤t) (k:ℝ) {n:ℕ} (x:Vec n) :
    V t k x-V s k x≤(t-s)*B s k x := by
  have hdiag:=mul_le_mul_of_nonneg_left (log_tangent hs ht (h:=1) (by norm_num)) (show 0≤(n:ℝ)/2 by positivity)
  simp only [mul_one] at hdiag
  have hp: (∑i,∑j∈Finset.univ.filter (i<·), (log (1+t*pairH k x i j)-log (1+s*pairH k x i j)))≤
      (∑i,∑j∈Finset.univ.filter (i<·),(t-s)*(pairH k x i j/(1+s*pairH k x i j))) :=
    Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>log_tangent hs ht (Mirror.h_bounds _).1.le
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at hp
  unfold V B pairSum;ring_nf at hdiag hp ⊢;linarith only [hp,hdiag]
lemma V_pos {q:ℝ} (hq:0≤q) (k:ℝ) {n:ℕ} (x:Vec n) : 0≤V q k x := by
  unfold V pairSum;exact add_nonneg (mul_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_right hq))) (Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>log_nonneg (le_add_of_nonneg_right (mul_nonneg hq (Mirror.h_bounds _).1.le)))
lemma HH (k:ℝ) {n:ℕ} (x:Vec n) (i j:Fin n) : 0<pairH k x i j ∧ pairH k x i j≤1 := Mirror.h_bounds _
@[fun_prop] lemma hcont (k:ℝ) {n:ℕ} (i j:Fin n) : Continuous (fun x:Vec n=>pairH k x i j) := by unfold pairH Mirror.h;fun_prop (disch:=intros;positivity)
lemma Bbounds {q:ℝ} (hq:0≤q) (k:ℝ) {n:ℕ} (x:Vec n) : 0≤B q k x ∧ B q k x≤(n:ℝ)+(n:ℝ)^2 := by
  have hm (i j:Fin n):0≤pairH k x i j/(1+q*pairH k x i j) ∧ pairH k x i j/(1+q*pairH k x i j)≤1 := by
    have h:=HH k x i j;refine ⟨div_nonneg h.1.le (add_nonneg zero_le_one (mul_nonneg hq h.1.le)),?_⟩
    exact (div_le_self h.1.le (le_add_of_nonneg_right (mul_nonneg hq h.1.le))).trans h.2
  have hn:0≤(n:ℝ)/2/(1+q):=by positivity
  have hd: (n:ℝ)/2/(1+q)≤n := (div_le_self (by positivity) (le_add_of_nonneg_right hq)).trans (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  unfold B pairSum;refine ⟨add_nonneg hn (Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>(hm i j).1),add_le_add hd ?_⟩
  calc _ ≤ ∑i:Fin n,∑_j∈Finset.univ.filter (i<·),(1:ℝ) := Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>(hm i j).2
       _ ≤ ∑_i:Fin n,∑_j:Fin n,(1:ℝ) := Finset.sum_le_sum (fun i _=>Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>by norm_num))
       _ = _ := by simp [sq]
lemma Wint {k:ℕ} (hk:0<k) (n:ℕ) {q:ℝ} (hq:0≤q) : Integrable (@W n q k) (ensemble k n) := by
  let := probability hk n
  have h:Continuous (@W n q k) := by unfold W V pairSum;fun_prop (disch:=intros;unfold pairH Mirror.h; positivity)
  exact (integrable_const (μ:=ensemble k n) (1:ℝ)).mono' h.aestronglyMeasurable (.of_forall fun x=>by unfold W;rw [Real.norm_of_nonneg (exp_pos _).le];exact exp_le_one_iff.mpr (neg_nonpos.mpr (V_pos hq _ _)))
lemma WBint {k:ℕ} (hk:0<k) (n:ℕ) {q:ℝ} (hq:0≤q) : Integrable (fun x:Vec n=>W q k x*B q k x) (ensemble k n) := by
  have h:Continuous (@B n q k) := by unfold B pairSum;fun_prop (disch:=intros;unfold pairH Mirror.h; positivity)
  apply ((Wint hk n hq).mul_const ((n:ℝ)+(n:ℝ)^2)).mono' ((Wint hk n hq).aestronglyMeasurable.mul h.aestronglyMeasurable)
  exact .of_forall fun x=>by change ‖W q k x*B q k x‖≤_;have hW:0≤W q k x:=(exp_pos _).le;rw [Real.norm_of_nonneg (mul_nonneg hW (Bbounds hq _ _).1)];exact mul_le_mul_of_nonneg_left (Bbounds hq _ _).2 (exp_pos _).le
lemma mass_posQ {k:ℕ} (hk:0<k) (n:ℕ) {q:ℝ} (hq:0≤q) : 0<massQ k n q := by
  let := probability hk n;exact integral_exp_pos (Wint hk n hq)
lemma value_delta {n:ℕ} (a k:ℝ) (x:Vec n) : V (sinh a^2) k x=RealMass.delta a k x := by
  unfold V RealMass.delta RealMass.corr pairH
  rw [show 1+sinh a^2=cosh a^2 by linarith only [cosh_sq_sub_sinh_sq a],log_pow];ring
lemma mass_relation {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) :
    (partition k n m).re=fredholmCoefficient k n*massQ k n (coord m) := by
  rw [RealMass.physical_partition hk,Complex.ofReal_re]
  unfold RealMass.Z RealMass.masked massQ W coord
  simp_rw [RealMass.delta_a_abs,show (-π*m)/2= -((π/2)*m) by ring,←value_delta,sinh_neg,even_two.neg_pow]
  rw [ensemble_integral hk]
  simp only [smul_eq_mul,show ∀x:Vec n,(minor k x/mass k n)*exp (-V (sinh (π/2*m)^2) k x)=(minor k x*exp (-V (sinh (π/2*m)^2) k x))/mass k n by intro x;ring,integral_div]
  change _=(mass k n/(n.factorial:ℝ))*_;field_simp [(mass_pos hk n).ne']
end AdS4CFT3.MassGas.Condensate
