import AdS4CFT3.M2AllRankColor
import AdS4CFT3.M2GasLoopIntegral
import AdS4CFT3.M2FramedCasimir
/-! # All-rank zero-FI moment-map test in the physical mirror integral -/
namespace AdS4CFT3.M2AllRankMomentMap
noncomputable section
open Real Finset MeasureTheory MvPolynomial M2GasLoopAlgebra M2GasLoopIBP M2GasLoopIntegral M2AllRankColor M2RankThreeMeasure
open scoped BigOperators
variable {n:ℕ}
def half (x:Cfg n):Cfg n:=(1/2:ℝ) • x
lemma half_apply (x:Cfg n) (i:Fin n):half x i=x i/2:=by simp [half,div_eq_inv_mul]
lemma scale_coord (x:Cfg n):scale (M2MatrixWard.coord x)=half x:=by
  funext i;rw [half_apply];dsimp [scale,M2MatrixWard.coord];field_simp [pi_ne_zero]
lemma physical_weight (x:Cfg n):QuantumGas.minor 1 x=(8*π)⁻¹^n*(weight (half x)*atPoint (half x) (source n)):=by
  rw [QuantumGas.minor_eq_reduced (by decide:0<1),QuantumGas.reducedIntegrand,at_source]
  have h(i:Fin n):QuantumGas.weight 1 (x i)=(8*π)⁻¹*S (half x i):=by
    rw [half_apply];unfold QuantumGas.weight QuantumGas.boltz S;push_cast;field_simp [pi_ne_zero,(cosh_pos _).ne'] <;>ring
  have h₁:(∏i,QuantumGas.weight 1 (x i))=(8*π)⁻¹^n*weight (half x):=by simp only [h,Finset.prod_mul_distrib,weight,Finset.prod_const,card_univ,Fintype.card_fin]
  rw [h₁,mul_assoc];apply congrArg (fun q:ℝ=>(8*π)⁻¹^n*(weight (half x)*q))
  simp only [QuantumGas.pairProd,←Finset.prod_pow]
  apply prod_congr rfl;intro i _;apply prod_congr rfl;intro j _
  rw [tij,half_apply,half_apply];norm_num
  rw [show (x j-x i)/2= -(x i/2-x j/2) by ring,tanh_neg,neg_sq]
def contact (z:Cfg n) (P:Pol n):ℝ:=(cubic z-cst n)*atPoint z P+adv z P
/-- Full inserted equation in the canonical fixed-particle determinant, on the original
unscaled real integration coordinates. No global Ward condition is an input. -/
theorem physical_inserted (P:Pol n):(∫x:Cfg n,QuantumGas.minor 1 x*contact (half x) P)=0:=by
  let f (z:Cfg n):=weight z*atPoint z (source n)*contact z P
  have h0:(∫z:Cfg n,f z)=0:=inserted P
  have eq(x:Cfg n):QuantumGas.minor 1 x*contact (half x) P=(8*π)⁻¹^n*f ((1/2:ℝ) • x):=by rw [physical_weight];unfold f half;ring
  simp_rw [eq];rw [integral_const_mul,Measure.integral_comp_smul volume f,h0,smul_zero,mul_zero]
theorem physical_sumrule (n:ℕ):(∫x:Cfg n,QuantumGas.minor 1 x*(cubic (half x)-cst n))=0:=by
  simpa [contact,adv] using physical_inserted (n:=n) (1:Pol n)
def cubicP (n:ℕ):Pol n:=C ((n:ℝ)^3)-C (3:ℝ)*(∑i:Fin n,(∑j:Fin n,edgeP i j)^2)
lemma ev_cubicP (x:Cfg n):atPoint x (cubicP n)=cubic x:=by rw [triple_row];simp [cubicP,row,atPoint,edgeP,M2GasLoopIBP.vars,eb] <;>rfl
def cb (n:ℕ):Cb n:=(quant (cubicP n)).compContinuous ⟨scale,by unfold scale;fun_prop⟩
lemma cb_eq (x:Cfg n):cb n (M2MatrixWard.coord x)=cubic (half x):=by
  change (quant (cubicP n)) (scale (M2MatrixWard.coord x))=_;rw [point,ev_cubicP,scale_coord]
theorem spectral_mean (n:ℕ):
    (∫x:Cfg n,QuantumGas.minor 1 x*cubic (half x))/M2MatrixWard.den n=(n:ℝ)*((n:ℝ)+1)/2:=by
  have id:Integrable (fun x:Cfg n=>QuantumGas.minor 1 x*cubic (half x)):=by simpa only [cb_eq] using M2MatrixWard.gap_integrable (cb n)
  have ic:Integrable (fun x:Cfg n=>QuantumGas.minor 1 x*cst n):=(QuantumGas.minor_integrable (k:=1) (by decide)).mul_const _
  have h:=physical_sumrule n
  simp only [mul_sub] at h;rw [integral_sub id ic,integral_mul_const] at h
  apply (div_eq_iff (M2MatrixWard.den_pos n).ne').2;change _=cst n*_;unfold M2MatrixWard.den;linarith
def observable (n:ℕ):ℝ:=(∫x:Cfg n,QuantumGas.minor 1 x*M2MatrixWard.vacuum (C2 (M2MatrixWard.coord x)))/M2MatrixWard.den n
/-- Universal rank-N value of the *actual* ordered Wick current quadratic Casimir.
The global Ward quotient is tested, not assumed. -/
theorem microscopic (n:ℕ):observable n= -(n:ℝ)*((n:ℝ)-1):=by
  have id:Integrable (fun x:Cfg n=>QuantumGas.minor 1 x*cubic (half x)):=by simpa only [cb_eq] using M2MatrixWard.gap_integrable (cb n)
  have ic:Integrable (fun x:Cfg n=>QuantumGas.minor 1 x*(n:ℝ)):=(QuantumGas.minor_integrable (k:=1) (by decide)).mul_const _
  have h:=spectral_mean n;rw [div_eq_iff (M2MatrixWard.den_pos n).ne'] at h
  have eq(x:Cfg n):QuantumGas.minor 1 x*M2MatrixWard.vacuum (C2 (M2MatrixWard.coord x))=
      -2*(QuantumGas.minor 1 x*cubic (half x)-QuantumGas.minor 1 x*(n:ℝ)):=by rw [fixed_matrix,scale_coord];ring
  unfold observable;simp_rw [eq];rw [integral_const_mul,integral_sub id ic,integral_mul_const,div_eq_iff (M2MatrixWard.den_pos n).ne']
  unfold M2MatrixWard.den at *;linear_combination -2*h
/-- Equality of independent calculations in the physical massless convention ℏ=2,
λ=−1: actually integrated microscopic color current and one-framing left-ideal value. -/
theorem framed_match {A:Type*} [Ring A] [Algebra ℝ A] {o:M2FramedCasimir.Osc n A 2}
    (w:M2FramedCasimir.Ward o (-1)) (hw:w.trace 1=1):
    w.trace (M2FramedCasimir.cap w.adj)=observable n:=by
  rw [M2FramedCasimir.quantum_prediction,hw,microscopic];ring
#print axioms physical_inserted
#print axioms microscopic
#print axioms framed_match
end
end AdS4CFT3.M2AllRankMomentMap
