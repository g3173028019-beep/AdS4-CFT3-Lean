import AdS4CFT3.MirrorDeterminant
import AdS4CFT3.SpectralSqueeze
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Odd-profile approximation of the sech-squared contact kernel
A uniform polynomial approximant on [0,1] gives an *integrable* error
ε exp(−|u|/k), rather than a volume-independent constant per pair. -/
noncomputable section
namespace AdS4CFT3.MassGas.Spectral
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set Polynomial
open scoped Topology Interval

def z (t:ℝ) := exp (-|t|)
def wgt (s:ℝ) := 4/(1+s)^2
lemma z_range (t:ℝ) : z t∈Icc (0:ℝ) 1 := ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))⟩
lemma pair_profile (t:ℝ) : Mirror.h t=z t*wgt (z t) := by
  have he : exp (-|t|)=(exp (|t|/2))⁻¹^2 := by
    rw [exp_neg,show |t|=|t|/2+|t|/2 by ring,exp_add];ring
  unfold Mirror.h z wgt
  rw [show cosh (t/2)=cosh (|t|/2) by rw [←cosh_abs (x:=t/2),abs_div];norm_num,cosh_eq,exp_neg,he]
  have hp:=exp_pos (|t|/2);field_simp;ring

lemma mode_z {k:ℝ} (hk:0<k) (j:ℕ) (t:ℝ) : profile k j t=z (t/k)^(2*j+1) := by
  rw [profile,z,←Real.exp_nat_mul,abs_div,abs_of_pos hk];congr 1;unfold modeRate oddFreq;push_cast;ring
lemma z_mode {k:ℝ} (hk:0<k) (t:ℝ) : z (t/k)=profile k 0 t := by simpa using (mode_z hk 0 t).symm

def pr (p:ℝ[X]) (s:ℝ) := p.eval (s^2)
def aSum (p:ℝ[X]) := ∑j∈Finset.range (p.natDegree+1),p.coeff j/oddFreq j
lemma test_poly (p:ℝ[X]) (s:ℝ) :
    pr p s=∑j∈Finset.range (p.natDegree+1),p.coeff j*s^(2*j) := by
  unfold pr;rw [Polynomial.eval_eq_sum_range];simp only [pow_mul]
lemma mode_poly {k:ℝ} (hk:0<k) (p:ℝ[X]) (t:ℝ) :
    z (t/k)*pr p (z (t/k))=∑j∈Finset.range (p.natDegree+1),p.coeff j*profile k j t := by
  rw [test_poly,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _
  rw [mode_z hk,pow_succ];ring

lemma wgt_integral : (∫s in (0:ℝ)..1,wgt s)=2 := by
  have H:∀x∈uIcc (0:ℝ) 1,HasDerivAt (fun t:ℝ=> -4/(1+t)) (wgt x) x := by
    intro x hx;rw [uIcc_of_le (by norm_num)] at hx
    have he : 1+x≠0 := by linarith [hx.1]
    apply ((hasDerivAt_const x (-4:ℝ)).div ((hasDerivAt_id' x).const_add 1) he).congr_deriv
    unfold wgt;ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H]
  · norm_num
  · apply ContinuousOn.intervalIntegrable;unfold wgt;apply continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
    intro t ht;rw [uIcc_of_le (by norm_num)] at ht;change (1+t)^2≠0;exact pow_ne_zero _ (by linarith [ht.1])

lemma pr_integral (p:ℝ[X]) : (∫s in (0:ℝ)..1,pr p s)=aSum p := by
  simp_rw [test_poly,intervalIntegral.integral_finsetSum (fun j _=>(by fun_prop : Continuous (fun s:ℝ=>p.coeff j*s^(2*j))).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,integral_pow]
  unfold aSum;apply Finset.sum_congr rfl;intro j _;simp [oddFreq,div_eq_mul_inv]

theorem approximate {ε:ℝ} (he:0<ε) : ∃p:ℝ[X], (∀u∈Icc (0:ℝ) 1,|pr p u-wgt u|≤ε) ∧ |aSum p-2|≤ε := by
  have hc:Continuous (fun s:ℝ=>4/(1+sqrt s)^2) := by fun_prop (disch:=intros;positivity)
  obtain ⟨p,hp⟩:=exists_polynomial_near_of_continuousOn 0 1 _ hc.continuousOn ε he
  have hb (u:ℝ) (hu:u∈Icc (0:ℝ) 1) : |pr p u-wgt u|≤ε := by
    have h:=hp (u^2) ⟨sq_nonneg _,by nlinarith [hu.1,hu.2]⟩
    simpa [pr,wgt,Real.sqrt_sq hu.1] using h.le
  refine ⟨p,hb,?_⟩
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1) (C:=ε) (f:=fun s=>pr p s-wgt s) (fun s hs=>by
    rw [uIoc_of_le (by norm_num)] at hs;exact (hb s ⟨hs.1.le,hs.2⟩).trans_eq rfl)
  have hpi:Continuous (pr p) := p.continuous.comp (continuous_id.pow 2)
  have hwi:ContinuousOn wgt (uIcc (0:ℝ) 1) := by
    unfold wgt;apply continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2);intro t ht
    rw [uIcc_of_le (by norm_num)] at ht;change (1+t)^2≠0;exact pow_ne_zero _ (by linarith [ht.1])
  rw [intervalIntegral.integral_sub (hpi.intervalIntegrable ..) hwi.intervalIntegrable,pr_integral,wgt_integral] at h
  simpa [Real.norm_eq_abs] using h

end AdS4CFT3.MassGas.Spectral
