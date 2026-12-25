import AdS4CFT3.ThermalHairJostCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Removing the artificial small-radius restriction

The ingoing kernel is Volterra, not an arbitrary bounded operator:
the cap in its first radial integral only probes earlier radii.
An exponential norm therefore makes its operator norm at most
M/(cL) on *any* fixed exterior slab, no matter how large its width.
L is a proof weight and does not alter the physical Laplace frequency.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter MeasureTheory Real
open scoped Topology Interval

variable {R b c M L : ℝ} {w V : ℝ→ℂ} {p : ℝ→ℝ}

def weight (L R r : ℝ) := Real.exp (L*(r-R))
lemma weight_pos (L R r : ℝ) : 0<weight L R r := Real.exp_pos _
lemma weight_cont (L R : ℝ) : Continuous (weight L R) := by unfold weight; fun_prop
lemma weight_mono (d : 0≤L) (R : ℝ) : Monotone (weight L R) := by
  intro x y h; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right h R) d)

lemma weight_integral (l : 0<L) (R r : ℝ) :
    (∫x in R..r,weight L R x)=(weight L R r-1)/L := by
  have j (x : ℝ) : HasDerivAt (fun y=>weight L R y/L) (weight L R x) x := by
    apply (((((hasDerivAt_id x).sub_const R).const_mul L).exp).div_const L).congr_deriv
    unfold weight; field_simp [l.ne'] <;> rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>j x) ((weight_cont L R).intervalIntegrable R r)]
  simp [weight,sub_div]

lemma Patch.weighted_flux (A : Patch R b c M w V p) {h : ℝ→ℂ} (l : 0<L)
    {B : ℝ} (B0 : 0≤B) (hB : ∀ x∈Ioc R b,‖h x‖≤B*weight L R x) {y : ℝ} (e : y∈Ioc R b) :
    ‖flux R b w V p h y‖≤(M*B/c)*weight L R y := by
  have F:=A.flux_le_at (h:=h) e (B:=B*weight L R y) (fun x i=>
    (hB x ⟨i.1,i.2.trans e.2⟩).trans (mul_le_mul_of_nonneg_left (weight_mono l.le R i.2) B0))
  calc _≤_:=F
       _=_:=by ring

lemma Patch.weighted_integral (A : Patch R b c M w V p) {h : ℝ→ℂ} (l : 0<L)
    {B : ℝ} (B0 : 0≤B) (hB : ∀ x∈Ioc R b,‖h x‖≤B*weight L R x) {r : ℝ} (e : r∈Icc R b) :
    ‖integral R b w V p h r‖≤(M*B/c)*((weight L R r-1)/L) := by
  have C:Continuous (fun x=>(M*B/c)*weight L R x):=(weight_cont L R).const_mul _
  have I:=intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (f:=flux R b w V p h) e.1 (ae_of_all _ (fun y t=>
    A.weighted_flux l B0 hB ⟨t.1,t.2.trans e.2⟩)) (C.intervalIntegrable R r)
  rw [intervalIntegral.integral_const_mul,weight_integral l] at I
  exact I

lemma Patch.conjugated_bound (A : Patch R b c M w V p) {h : ℝ→ℂ} (l : 0<L)
    {B : ℝ} (B0 : 0≤B) (hB : ∀ x∈Ioc R b,‖h x‖≤B*weight L R x) {r : ℝ} (e : r∈Icc R b) :
    ‖integral R b w V p h r/(weight L R r:ℂ)‖≤M/(c*L)*B := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)]
  apply (div_le_iff₀ (weight_pos ..)).mpr
  apply (A.weighted_integral l B0 hB e).trans
  have J:(weight L R r-1)/L≤weight L R r/L:=div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) l.le
  exact (mul_le_mul_of_nonneg_left J (div_nonneg (mul_nonneg A.cap B0) A.lower.le)).trans_eq (by ring)

#print axioms Patch.conjugated_bound
end AdS4CFT3.Scalar.Thermal.Jost
