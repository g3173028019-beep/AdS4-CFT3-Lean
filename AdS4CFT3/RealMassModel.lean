import AdS4CFT3.RealMassGram
/-! # Positive configuration energy representing the actual real-mass integral -/
noncomputable section
namespace AdS4CFT3.MassGas.RealMass
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology
def delta {n:ℕ} (a k:ℝ) (x:Vec n) := (n:ℝ)*log (cosh a)+pairSum (fun i j=>corr a ((x i-x j)/k))
def masked {n:ℕ} (a:ℝ) (k:ℕ) (x:Vec n) := minor k x*exp (-delta a k x)
def Z (a:ℝ) (k n:ℕ) := (∫x:Vec n,masked a k x)/(n.factorial:ℝ)
def free (a:ℝ) (k n:ℕ) := -log (Z a k n)
lemma delta_nonneg {n:ℕ} (a k:ℝ) (x:Vec n) : 0≤delta a k x := by
  unfold delta pairSum
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (one_le_cosh _))) (Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>corr_nonneg _ _)
@[fun_prop] lemma corr_cont (a:ℝ) : Continuous (corr a) := by unfold corr Mirror.h;fun_prop (disch:=intros;positivity)
lemma delta_cont {n:ℕ} (a k:ℝ) : Continuous (@delta n a k) := by unfold delta pairSum;fun_prop (disch:=intros;apply corr_cont)
lemma masked_cont {k:ℕ} (hk:0<k) (a:ℝ) (n:ℕ) : Continuous (@masked n a k) := (continuous_minor hk).mul (continuous_exp.comp (delta_cont a k).neg)
lemma masked_nonneg {k:ℕ} (hk:0<k) {n:ℕ} (a:ℝ) (x:Vec n) : 0≤masked a k x := mul_nonneg (minor_bounds hk x).1 (exp_pos _).le
lemma masked_int {k:ℕ} (hk:0<k) (a:ℝ) (n:ℕ) : Integrable (@masked n a k) := by
  apply (minor_integrable hk).mono' (masked_cont hk a n).aestronglyMeasurable
  exact .of_forall fun x=>by rw [Real.norm_of_nonneg (masked_nonneg hk a x)];exact mul_le_of_le_one_right (minor_bounds hk x).1 (exp_le_one_iff.mpr (neg_nonpos.mpr (delta_nonneg a k x)))
lemma masked_boltz {k n:ℕ} (hk:0<k) {x:Vec n} (hx:Function.Injective x) (a:ℝ) :
    masked a k x=(4*π*(k:ℝ))⁻¹^n*exp (-(matrixEnergy k x+delta a k x)) := by
  rw [masked,minor_eq_boltzmann hk hx,mul_assoc,←exp_add];congr 2;ring
lemma Zpos {k:ℕ} (hk:0<k) (a:ℝ) (n:ℕ) : 0<Z a k n := by
  let x (i:Fin n):ℝ:=i.val
  have hx:Function.Injective x := by intro i j h;apply Fin.ext;dsimp [x] at h;exact_mod_cast h
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  have hp:0<masked a k x := by rw [masked_boltz hk hx];positivity
  exact div_pos (integral_pos_of_integrable_nonneg_ne_zero (masked_cont hk a n) (masked_int hk a n) (masked_nonneg hk a) hp.ne') (by positivity)
lemma mask_eq {n:ℕ} (k:ℕ) (x:Vec n) (d:ℝ) : Mirror.mask (Mirror.scaled k x) d=exp (-delta (d/2) k x) := by
  let a:=d/2
  have hf (t:ℝ):exp (-corr a t)=(1+sinh a^2*Mirror.h t)⁻¹ := by
    unfold corr;rw [exp_neg,exp_log (show 0<1+sinh a^2*Mirror.h t by have h:0<Mirror.h t:=(Mirror.h_bounds t).1;positivity)]
  have hdiag:exp (-((n:ℝ)*log (cosh a)))=(cosh a)⁻¹^n := by rw [exp_neg,exp_nat_mul,exp_log (cosh_pos a),inv_pow]
  unfold Mirror.mask Mirror.pairWeight Mirror.scaled delta
  change (cosh a)⁻¹^n*_=exp (-((n:ℝ)*log (cosh a)+_))
  rw [neg_add,exp_add,hdiag];congr 1
  unfold pairSum pairProd;dsimp [a] at hf;simp only [←Finset.sum_neg_distrib,exp_sum,hf,sub_div]
lemma delta_a_abs {n:ℕ} (a k:ℝ) (x:Vec n) : delta |a| k x=delta a k x := by rcases abs_choice a with h|h <;> rw [h] <;> simp [delta,corr_a_neg]
theorem physical_partition {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) :
    partition k n m=((Z |(-π*m)/2| k n:ℝ):ℂ) := by
  rw [Mirror.positive_representation hk];unfold Z masked
  simp_rw [delta_a_abs,mask_eq]
end AdS4CFT3.MassGas.RealMass
