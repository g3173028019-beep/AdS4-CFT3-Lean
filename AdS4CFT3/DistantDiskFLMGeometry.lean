import AdS4CFT3.DistantDiskFLMBulkExchange
import AdS4CFT3.AnnularRTModulusDictionary

/-!
# The quantum tail beyond the disconnected classical disk phase

The two-circle conformal map identifies the exact invariant x=χ/4
with q/(1+q)² for the inner-to-outer annulus ratio q; rR/D² agrees
only to leading order at large separation. In the disconnected
classical phase all additive local surface terms, including the
geometric counterterms, cancel from mutual information; the leading
bulk scalar exchange need not vanish. This is an order-G⁰ statement,
not an all-orders smoothing theorem at the classical transition.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM
open AnnularRT

def smallInvariant (r R D : ℝ) := r*R/(D^2-(r-R)^2)

theorem physical_invariant {r R D u v : ℝ} (rp : 0<r) (Rp : 0<R) (C : Coaxial r R D u v) :
    let q:=(modulusRatio r R D u)⁻¹
    smallInvariant r R D=q/(1+q)^2 := by
  let m:=modulusRatio r R D u; have mp : 0<m := zero_lt_one.trans (modulusRatio_gt_one rp Rp C)
  have Q:=modulusRatio_invariant rp Rp C
  change (m+m⁻¹)/2=(D^2-r^2-R^2)/(2*r*R) at Q
  have F : (D^2-(r-R)^2)*m=r*R*(m+1)^2 := by
    field_simp [mp.ne',rp.ne',Rp.ne'] at Q; linarith only [Q]
  have d0 : D^2-(r-R)^2≠0 := by
    intro eq; rw [eq,zero_mul] at F
    exact (mul_pos (mul_pos rp Rp) (sq_pos_of_pos (by linarith only [mp]))).ne' F.symm
  change r*R/(D^2-(r-R)^2)=m⁻¹/(1+m⁻¹)^2
  have one : 1+m⁻¹≠0 := by positivity
  field_simp [mp.ne',d0,one]; linear_combination -F

theorem invariant_asymptotic {r R : ℝ} (rp : 0<r) (Rp : 0<R) :
    Tendsto (fun x=>smallInvariant r R x⁻¹/(r*R*x^2)) (𝓝[>] 0) (𝓝 1) := by
  let h:=fun x:ℝ=>1-(r-R)^2*x^2
  have C : Continuous h := by unfold h; fun_prop
  have H : h 0=1 := by simp [h]
  have Z : ContinuousAt (fun x:ℝ=>(h x)⁻¹) 0 := C.continuousAt.inv₀ (by rw [H]; norm_num)
  rw [←inv_one,←H]; apply Z.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with x (xp:0<x)
  unfold smallInvariant h; field_simp [rp.ne',Rp.ne',xp.ne'] <;> ring

def entropyParts (A G localTerm Sbulk : ℝ) := A/(4*G)+localTerm+Sbulk

theorem disconnected_FLM_cancellation (a b G ca cb sa sb sab : ℝ) :
    entropyParts a G ca sa+entropyParts b G cb sb-entropyParts (a+b) G (ca+cb) sab=sa+sb-sab := by
  unfold entropyParts; ring

theorem leading_positivity {d r R : ℝ} (D : 0≤d) (rp : 0<r) (Rp : 0<R) {N : ℕ} (nonempty : 0<N)
    {I : ℝ→ℝ} (resolved : Tendsto (fun x=>I x/x^(4*d)) (𝓝[>] 0) (𝓝 ((N:ℝ)*coefficient d*(r*R)^(2*d)))) :
    ∀ᶠ x in 𝓝[>] (0:ℝ),0<I x := by
  have P : 0<(N:ℝ)*coefficient d*(r*R)^(2*d) := mul_pos (mul_pos (by exact_mod_cast nonempty) (coefficient_positive D)) (rpow_pos_of_pos (mul_pos rp Rp) _)
  filter_upwards [self_mem_nhdsWithin,resolved.eventually (Ioi_mem_nhds P)] with x (xp:0<x) h
  exact (div_pos_iff_of_pos_right (rpow_pos_of_pos xp (4*d))).mp h

theorem alternate_ordinary_ratio {N : ℕ} (N0 : 0<N) {r R : ℝ} (rp : 0<r) (Rp : 0<R) (I1 I2 : ℝ→ℝ)
    (one : Tendsto (fun x=>I1 x/x^4) (𝓝[>] 0) (𝓝 ((N:ℝ)*coefficient 1*(r*R)^2)))
    (two : Tendsto (fun x=>I2 x/x^8) (𝓝[>] 0) (𝓝 ((N:ℝ)*coefficient 2*(r*R)^4))) :
    Tendsto (fun x=>I2 x/(I1 x*x^4)) (𝓝[>] 0) (𝓝 ((16/21)*(r*R)^2)) := by
  obtain ⟨A,B⟩:=m2_minus_two; rw [A] at one; rw [B] at two
  have p : (N:ℝ)≠0 := by exact_mod_cast N0.ne'
  have k : (N:ℝ)*(4/15)*(r*R)^2≠0 := by positivity
  have J:=two.div one k
  rw [show ((N:ℝ)*(64/315)*(r*R)^4)/((N:ℝ)*(4/15)*(r*R)^2)=(16/21)*(r*R)^2 by
    field_simp [p,rp.ne',Rp.ne']; ring] at J
  apply J.congr'; filter_upwards [self_mem_nhdsWithin] with x (xp:0<x)
  change (I2 x/x^8)/(I1 x/x^4)=I2 x/(I1 x*x^4)
  by_cases z:I1 x=0
  · simp [z]
  · field_simp [xp.ne',z] <;> ring

#print axioms physical_invariant
#print axioms alternate_ordinary_ratio
end AdS4CFT3.DistantDiskFLM
