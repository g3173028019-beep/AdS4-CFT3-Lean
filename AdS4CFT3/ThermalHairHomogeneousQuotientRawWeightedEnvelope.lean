import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Actual quotient compact radial envelope from normalized profile factors

The historical original quotient profiles have exact forms
φ=a qStatic H, φ_u=a qStatic_u A and

m=R(R²−1)/2+R³(1−u)a²(a² N−γ qRed² qLogSlope H²).

The physical weighted compact envelope therefore tends to zero
when a→0, R→1 and the actual normalized profile factors H,A,N
are uniformly bounded. The fixed radial reference weights are
the only required scalar background bounds. This next-to-bald
estimate uses the literal original mass cancellation, not a
uniform smallness premise on the physical mass itself.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set
open scoped Topology

def quotientRawHairEnvelope (γ R a KH KA KN KV KD KM:ℝ):ℝ:=
  |R*(R^2-1)/2|+R^3*a^2*(a^2*KN+γ*KM*KH^2)+|a| *KV*KH+|a| *KD*KA

theorem quotient_raw_weighted_hair_envelope
    {γ R a KH KA KN KV KD KM:ℝ}
    (gp:0≤γ) (rp:0<R) (h0:0≤KH) (a0:0≤KA) (n0:0≤KN) (v0:0≤KV) (d0:0≤KD) (m0:0≤KM)
    {H A N base baseD red slope φ m:ℝ→ℝ}
    (hv:∀u∈Ioc (0:ℝ) 1,|H u|≤KH)
    (ha:∀u∈Ioc (0:ℝ) 1,|A u|≤KA)
    (hn:∀u∈Ioc (0:ℝ) 1,|N u|≤KN)
    (bv:∀u∈Ioc (0:ℝ) 1,|base u/Real.sqrt u|≤KV)
    (bd:∀u∈Ioc (0:ℝ) 1,|Real.sqrt u*baseD u|≤KD)
    (bm:∀u∈Ioc (0:ℝ) 1,|Real.sqrt u*(red u)^2*slope u|≤KM)
    (f:∀u∈Ioc (0:ℝ) 1,φ u=a*base u*H u)
    (df:∀u∈Ioo (0:ℝ) 1,deriv φ u=a*baseD u*A u)
    (mass:∀u∈Ioc (0:ℝ) 1,m u=R*(R^2-1)/2+R^3*(1-u)*a^2*(a^2*N u-γ*(red u)^2*slope u*(H u)^2)):
    let δ:=quotientRawHairEnvelope γ R a KH KA KN KV KD KM
    0≤δ∧∀u∈Ioo (0:ℝ) 1,|Real.sqrt u*m u|≤δ∧
      |φ u/Real.sqrt u|≤δ∧|Real.sqrt u*deriv φ u|≤δ:=by
  let δ:=quotientRawHairEnvelope γ R a KH KA KN KV KD KM
  have cM:0≤|R*(R^2-1)/2|:=abs_nonneg _
  have cG:0≤R^3*a^2*(a^2*KN+γ*KM*KH^2):=by positivity
  have cV:0≤|a| *KV*KH:=by positivity
  have cD:0≤|a| *KD*KA:=by positivity
  refine ⟨by unfold quotientRawHairEnvelope;positivity,?_⟩
  intro u hu
  have U:u∈Ioc 0 1:=⟨hu.1,hu.2.le⟩
  have up:0<Real.sqrt u:=Real.sqrt_pos.mpr hu.1
  have u1:Real.sqrt u≤1:=by simpa using Real.sqrt_le_sqrt hu.2.le
  have um:0≤1-u:=sub_nonneg.mpr hu.2.le
  have um1:1-u≤1:=by linarith [hu.1]
  have F:|φ u/Real.sqrt u|≤|a| *KV*KH:=by
    rw [f u U,show a*base u*H u/Real.sqrt u=a*(base u/Real.sqrt u)*H u by ring,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (bv u U) (abs_nonneg _)) (hv u U) (abs_nonneg _) (mul_nonneg (abs_nonneg _) v0)
  have G:|Real.sqrt u*deriv φ u|≤|a| *KD*KA:=by
    rw [df u hu,show Real.sqrt u*(a*baseD u*A u)=a*(Real.sqrt u*baseD u)*A u by ring,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (bd u U) (abs_nonneg _)) (ha u U) (abs_nonneg _) (mul_nonneg (abs_nonneg _) d0)
  let Lv:=Real.sqrt u*(R*(R^2-1)/2)
  let Lm:=a^2*(Real.sqrt u*N u)-γ*(Real.sqrt u*(red u)^2*slope u)*(H u)^2
  have E:Real.sqrt u*m u=Lv+R^3*(1-u)*a^2*Lm:=by
    rw [mass u U];unfold Lv Lm;ring
  have Lb:|Lv|≤|R*(R^2-1)/2|:=by
    unfold Lv
    rw [abs_mul,abs_of_nonneg up.le]
    exact mul_le_of_le_one_left (abs_nonneg _) u1
  have hs:(H u)^2≤KH^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) h0).mpr (hv u U)
  have nB:|Real.sqrt u*N u|≤KN:=by
    rw [abs_mul,abs_of_nonneg up.le]
    exact (mul_le_of_le_one_left (abs_nonneg _) u1).trans (hn u U)
  have mb:|Lm|≤a^2*KN+γ*KM*KH^2:=by
    unfold Lm
    calc
      _≤|a^2*(Real.sqrt u*N u)|+|γ*(Real.sqrt u*(red u)^2*slope u)*(H u)^2|:=by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (a^2*(Real.sqrt u*N u)) (- (γ*(Real.sqrt u*(red u)^2*slope u)*(H u)^2))
      _=a^2* |Real.sqrt u*N u|+γ* |Real.sqrt u*(red u)^2*slope u| *(H u)^2:=by
        simp only [abs_mul,abs_of_nonneg (sq_nonneg a),abs_of_nonneg gp,abs_of_nonneg (sq_nonneg (H u))]
      _≤a^2*KN+γ*KM*KH^2:=add_le_add (mul_le_mul_of_nonneg_left nB (sq_nonneg _))
        (mul_le_mul (mul_le_mul_of_nonneg_left (bm u U) gp) hs (sq_nonneg _) (mul_nonneg gp m0))
  have M:|Real.sqrt u*m u|≤|R*(R^2-1)/2|+R^3*a^2*(a^2*KN+γ*KM*KH^2):=by
    rw [E]
    calc
      _≤|Lv|+|R^3*(1-u)*a^2*Lm|:=abs_add_le _ _
      _≤|R*(R^2-1)/2|+(R^3*(1-u)*a^2)*(a^2*KN+γ*KM*KH^2):=by
        have E0:|R^3*(1-u)*a^2*Lm|=(R^3*(1-u)*a^2)*|Lm|:=by
          rw [abs_mul,abs_of_nonneg (by positivity : 0≤R^3*(1-u)*a^2)]
        rw [E0]
        exact add_le_add Lb (mul_le_mul_of_nonneg_left mb (by positivity))
      _≤|R*(R^2-1)/2|+R^3*a^2*(a^2*KN+γ*KM*KH^2):=by
        apply add_le_add le_rfl
        have B: R^3*(1-u)*a^2≤R^3*a^2:=by
          have E:=mul_le_mul_of_nonneg_left um1 (show 0≤R^3 by positivity)
          simpa using mul_le_mul_of_nonneg_right E (sq_nonneg a)
        exact mul_le_mul_of_nonneg_right B (by positivity)
  unfold quotientRawHairEnvelope
  exact ⟨M.trans (by linarith),F.trans (by linarith),G.trans (by linarith)⟩

theorem quotient_raw_hair_envelope_tends_zero
    {P:Type*} {l:Filter P} {γ KH KA KN KV KD KM:ℝ} {R a:P→ℝ}
    (r1:Tendsto R l (𝓝 1)) (a0:Tendsto a l (𝓝 0)):
    Tendsto (fun s=>quotientRawHairEnvelope γ (R s) (a s) KH KA KN KV KD KM) l (𝓝 0):=by
  have C:Continuous (fun x:ℝ×ℝ=>quotientRawHairEnvelope γ x.1 x.2 KH KA KN KV KD KM):=by
    unfold quotientRawHairEnvelope;fun_prop
  have E:=C.continuousAt.tendsto.comp (r1.prodMk_nhds a0)
  simpa [Function.comp_def,quotientRawHairEnvelope] using E

#print axioms quotient_raw_weighted_hair_envelope
#print axioms quotient_raw_hair_envelope_tends_zero
end AdS4CFT3.Scalar.Thermal.Homogeneous
