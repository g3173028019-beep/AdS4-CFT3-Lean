import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-!
# Power envelopes for the asymptotic shear first-order system

The UV system links a decaying field and a normally growing momentum.
These exterior estimates integrate *actual derivative bounds*: no
Frobenius series, analytic boundary value, or finite moment is assumed.
All exponents refer to powers of the increasing holographic radius r.
-/
noncomputable section
open Filter Real Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV

def Envelope (F:ℝ→ℂ) (p:ℝ):Prop:=
  ∃M:ℝ,0<M ∧∀ᶠr:ℝ in atTop,‖F r‖≤M*r^p

lemma Envelope.weaken {F:ℝ→ℂ} {p q:ℝ} (h:Envelope F p) (le:p≤q):Envelope F q:=by
  obtain ⟨M,m,B⟩:=h;refine ⟨M,m,?_⟩
  filter_upwards [B,eventually_ge_atTop (1:ℝ)] with r R hr
  exact R.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr le) m.le)

lemma Envelope.of_zero {F:ℝ→ℂ} (L:Tendsto F atTop (𝓝 0)):Envelope F 0:=by
  refine ⟨1,zero_lt_one,?_⟩
  have l:Tendsto (fun r=>‖F r‖) atTop (𝓝 0):=by simpa only [norm_zero] using L.norm
  filter_upwards [l.eventually_lt_const zero_lt_one] with r hr
  simpa only [Real.rpow_zero,mul_one] using hr.le

lemma Envelope.weighted {F G:ℝ→ℂ} {q p:ℝ} (B:Envelope F p)
    {C:ℝ} (c:0<C) (rel:∀ᶠr:ℝ in atTop,‖G r‖≤C*r^q*‖F r‖):
    Envelope G (q+p):=by
  obtain ⟨M,m,A⟩:=B;refine ⟨C*M,mul_pos c m,?_⟩
  filter_upwards [rel,A,eventually_gt_atTop (0:ℝ)] with r h j hr
  calc ‖G r‖ ≤ C*r^q*‖F r‖ := h
       _ ≤ C*r^q*(M*r^p) := mul_le_mul_of_nonneg_left j (mul_nonneg c.le (Real.rpow_nonneg hr.le _))
       _ = (C*M)*r^(q+p) := by rw [Real.rpow_add hr]; ring

theorem integral_comparison {F d:ℝ→ℂ} {a b M e:ℝ} (ap:0<a) (ab:a≤b) (e0:e+1≠0)
    (hr:∀r∈Icc a b,HasDerivAt F (d r) r) (bound:∀r∈Icc a b,‖d r‖≤M*r^e):
    ‖F b-F a‖≤(M/(e+1))*(b^(e+1)-a^(e+1)):=by
  let B:=fun r:ℝ=>M/(e+1)*(r^(e+1)-a^(e+1))
  have B':∀r∈Icc a b,HasDerivAt B (M*r^e) r:=by
    intro r R;have pos:=ap.trans_le R.1
    apply (((Real.hasDerivAt_rpow_const (p:=e+1) (Or.inl pos.ne')).sub_const (a^(e+1))).const_mul (M/(e+1))).congr_deriv
    rw [show e+1-1=e by ring];field_simp [e0]
  have H:(ContinuousOn (fun r=>F r-F a) (Icc a b)):=fun r R=>
    ((hr r R).sub_const _).continuousAt.continuousWithinAt
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' H
    (fun r R=>((hr r ⟨R.1,R.2.le⟩).sub_const _).hasDerivWithinAt)
    (by simp [B]) (fun r R=>(B' r R).continuousAt.continuousWithinAt)
    (fun r R=>(B' r ⟨R.1,R.2.le⟩).hasDerivWithinAt) (fun r R=>bound r ⟨R.1,R.2.le⟩) ⟨ab,le_rfl⟩

theorem primitive_growth {F d:ℝ→ℂ} {e:ℝ} (der:∀ᶠr:ℝ in atTop,HasDerivAt F (d r) r)
    (h:Envelope d e) (positive:0<e+1):Envelope F (e+1):=by
  obtain ⟨M,m,B⟩:=h
  obtain ⟨a,ha⟩:=eventually_atTop.1 ((der.and B).and (eventually_ge_atTop (1:ℝ)))
  have a1:= (ha a le_rfl).2
  let C:=M/(e+1)
  have c:0<C:=div_pos m positive
  refine ⟨‖F a‖+C,add_pos_of_nonneg_of_pos (norm_nonneg _) c,?_⟩
  filter_upwards [eventually_ge_atTop a] with r ar
  have E:=integral_comparison (F:=F) (d:=d) (M:=M) (e:=e) (zero_lt_one.trans_le a1)
    ar positive.ne' (fun x X=>(ha x X.1).1.1) (fun x X=>(ha x X.1).1.2)
  have G:‖F r‖≤‖F r-F a‖+‖F a‖:=by simpa only [sub_add_cancel] using norm_add_le (F r-F a) (F a)
  have rg:1≤r^(e+1):=Real.one_le_rpow (a1.trans ar) positive.le
  have Ag:0≤a^(e+1):=Real.rpow_nonneg (zero_le_one.trans a1) _
  change ‖F r‖≤(‖F a‖+M/(e+1))*r^(e+1)
  nlinarith only [G,E,mul_nonneg c.le Ag,mul_nonneg (norm_nonneg (F a)) (sub_nonneg.mpr rg)]

theorem primitive_decay {F d:ℝ→ℂ} {e:ℝ} (der:∀ᶠr:ℝ in atTop,HasDerivAt F (d r) r)
    (h:Envelope d e) (negative:e+1<0) (UV:Tendsto F atTop (𝓝 0)):Envelope F (e+1):=by
  obtain ⟨M,m,B⟩:=h
  obtain ⟨a,ha⟩:=eventually_atTop.1 ((der.and B).and (eventually_gt_atTop (0:ℝ)))
  refine ⟨-(M/(e+1)),neg_pos.mpr (div_neg_of_pos_of_neg m negative),?_⟩
  filter_upwards [eventually_ge_atTop a] with r ar
  have E:∀ᶠs:ℝ in atTop,‖F s-F r‖≤(M/(e+1))*(s^(e+1)-r^(e+1)):=by
    filter_upwards [eventually_ge_atTop r] with s rs
    exact integral_comparison (ha r ar).2 rs negative.ne
      (fun x X=>(ha x (ar.trans X.1)).1.1) (fun x X=>(ha x (ar.trans X.1)).1.2)
  have L:Tendsto (fun s:ℝ=>s^(e+1)) atTop (𝓝 0):=by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr negative)
  have q:=le_of_tendsto_of_tendsto ((UV.sub_const (F r)).norm) ((L.sub_const (r^(e+1))).const_mul (M/(e+1))) E
  simpa only [zero_sub,norm_neg,mul_neg,neg_mul] using q

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
