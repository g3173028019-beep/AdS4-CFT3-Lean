import AdS4CFT3.StressGlue
import AdS4CFT3.ProtectedFactorization

/-! # The radial superblock normalization and an independent large-N comparison
Conformal-block convention of Chester, arXiv:1803.01379, (7)–(9), (12)–(13):
the scalar stress bottom multiplies Y₁₁ G₁,₀ with coefficient 1 and
G₁,₀ starts as r. This is a convention, not the assertion that the whole
tree-level four-point function is its scalar primary. -/
namespace AdS4CFT3.StressRadialBridge
open Real Set Filter MeasureTheory ProtectedThreePoint StressGlue
open scoped Topology
noncomputable section

def U (r η:ℝ):=(4*r/(1+2*r*η+r^2))^2
def strippedCurrent (L G C:ℝ) (a b c d:V ℂ) :=
    ((c₃ L G C)^2/(c₂ L G C)^3:ℝ)*(glue (pol a) (pol b) (pol c) (pol d)/(dot a b*dot c d)^2)
def Y (a b c d:V ℂ) := Y₁₁ (dot a c*dot b d/(dot a b*dot c d)) (dot a d*dot b c/(dot a b*dot c d))

/-- Physical primary exchange: one inverse two-point normalization and four
unit-normalized external fields. Before changing to r this is 64/c_T, not 256/c_T. -/
theorem normalized {L G C:ℝ} (hL:L≠0) (hG:G≠0) (hC:C≠0) (a b c d:V ℂ) (hab:dot a b*dot c d≠0) :
    strippedCurrent L G C a b c d=(64/STUContact.bootstrapCT L G:ℝ)*Y a b c d := by
  rw [strippedCurrent,stripped a b c d hab,ward_ratio hL hG hC,Y];push_cast;ring

theorem jacobian (η:ℝ) (hη: -1≤η) :
    Tendsto (fun r=>sqrt (U r η)/r) (𝓝[>] (0:ℝ)) (𝓝 4) := by
  have hd : ContinuousAt (fun r:ℝ=>4/(1+2*r*η+r^2)) 0:=by fun_prop (disch:=norm_num)
  have H: Tendsto (fun r:ℝ=>4/(1+2*r*η+r^2)) (𝓝[>] 0) (𝓝 4):=by simpa using hd.continuousWithinAt.tendsto (s:=Ioi 0)
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with r hr
  have hp : 0<1+2*r*η+r^2 :=by nlinarith [sq_pos_of_pos (sub_pos.mpr hr.2),mul_nonneg hr.1.le (show 0≤η+1 by linarith)]
  rw [U,Real.sqrt_sq (div_nonneg (mul_nonneg (by norm_num) hr.1.le) hp.le)]
  field_simp [hp.ne',hr.1.ne']

/-- A directly extracted radial OPE limit, including the finite tight-frame
relative contraction for arbitrary (possibly null and complex) polarizations. -/
theorem radial_superblock {L G C:ℝ} (hL:L≠0) (hG:G≠0) (hC:C≠0) (η:ℝ) (hη: -1≤η)
    (a b c d:V ℂ) (hab:dot a b*dot c d≠0) :
    Tendsto (fun r:ℝ=>(sqrt (U r η)/r:ℝ)*strippedCurrent L G C a b c d)
      (𝓝[>] 0) (𝓝 ((256/STUContact.bootstrapCT L G:ℝ)*Y a b c d)) := by
  have H:=(Complex.continuous_ofReal.continuousAt.tendsto.comp (jacobian η hη)).mul_const (strippedCurrent L G C a b c d)
  rw [normalized hL hG hC a b c d hab] at H ⊢
  rw [show ((4:ℝ):ℂ)*((64/STUContact.bootstrapCT L G:ℝ)*Y a b c d)=((256/STUContact.bootstrapCT L G:ℝ)*Y a b c d) by push_cast;ring] at H
  exact H

def fluxLaw (k n:ℕ) :=12*π/sqrt (2*(k:ℝ)*(n:ℝ)^3)

/-- The actual flux-derived gravitational value of the stress superblock coefficient. -/
theorem m2 {k n:ℕ} {R ell:ℝ} (hk:0<k) (hR:0<R) (he:0<ell) (hn:0<n)
    (hf:(6/R)*(R^7*Gravity.unitLensVolume k)=(2*π*ell)^6*n) :
    256/STUContact.bootstrapCT (R/2) (Gravity.reducedNewton ell R k)=fluxLaw k n := by
  rw [STUContact.bootstrapCT,CFT.Stress.m2_stress_coefficient hk hR he hf,fluxLaw]
  field_simp [pi_pos.ne',show sqrt (2*(k:ℝ)*(n:ℝ)^3)≠0 by positivity] <;>ring

open MassGas MassGas.Protected
/-- This is a ratio of independent sides. Its only microscopic interpretation
assumption is the existing, explicit integrated Ward/topological crossing bridge.
The comparison is asymptotic (not an equality for all n). -/
theorem holographic_ratio {k:ℕ} (hk:0<k) {s b c:ℕ→ℝ}
    (h:∀n,0<n→Bridge (normPartition k n) (s n) (b n) (c n)) :
    Tendsto (fun n=>s n/fluxLaw k n) atTop (𝓝 1) := by
  have hpos : 0<sqrt (2*(k:ℝ)):=by positivity
  have H:=(stress_ope_leading hk h).mul_const (sqrt (2*(k:ℝ))/(12*π))
  rw [show 12*π/sqrt (2*(k:ℝ))*(sqrt (2*(k:ℝ))/(12*π))=1 by field_simp [pi_pos.ne',hpos.ne']] at H
  apply H.congr'
  filter_upwards with n
  have hn : (0:ℝ)≤n:=Nat.cast_nonneg _
  have hsq : sqrt (2*(k:ℝ)*(n:ℝ)^3)=sqrt (2*(k:ℝ))*((n:ℝ)*sqrt n) := by
    rw [Real.sqrt_mul (by positivity),show (n:ℝ)^3=(n:ℝ)^2*n by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn]
  rw [fluxLaw,hsq,Tilt.size,div_div_eq_mul_div];ring

#print axioms radial_superblock
#print axioms holographic_ratio
end
end AdS4CFT3.StressRadialBridge
