import AdS4CFT3.HydroElectricRNDyonicTensorUVPowerBounds
/-!
# Control of the entire UV exterior with no prescribed Dirichlet value

If the tensor field drives its momentum by O(r H) while the momentum
drives the field back only by O(r⁻⁴ J), the feedback on [a,∞) is
O(1/a). On any [a,b] take the actual maximum of the field, integrate
both differential inequalities, and absorb the maximum uniformly in b.
No boundary norm, Frobenius data or radial normalizability is input.
This supplies the estimate needed to establish existence of the *source*
of an arbitrary strong dyonic shear wave, not just uniqueness given it.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV

lemma current_cap {P G:ℝ→ℂ} {a x C M:ℝ} (a1:1≤a) (ax:a≤x) (C0:0≤C) (M0:0≤M)
    (d:∀t∈Icc a x,HasDerivAt P (G t) t) (bound:∀t∈Icc a x,‖G t‖≤C*t*M):
    ‖P x‖≤(‖P a‖+C*M/2)*x^2:=by
  have cmp:=integral_comparison (M:=C*M) (e:=1) (zero_lt_one.trans_le a1) ax (by norm_num) d
    (fun t T=>by rw [Real.rpow_one];convert bound t T using 1 <;>ring)
  norm_num [Real.rpow_two] at cmp
  have tri:‖P x‖≤‖P x-P a‖+‖P a‖:=by simpa only [sub_add_cancel] using norm_add_le (P x-P a) (P a)
  have x1:1≤x:=a1.trans ax
  have sq:1≤x^2:=by nlinarith only [sq_nonneg (x-1),x1]
  nlinarith only [cmp,tri,mul_nonneg (norm_nonneg (P a)) (sub_nonneg.mpr sq),
    mul_nonneg (mul_nonneg C0 M0) (sq_nonneg a)]

lemma field_cap {H D:ℝ→ℂ} {a x K:ℝ} (ap:0<a) (ax:a≤x) (kp:0≤K)
    (d:∀t∈Icc a x,HasDerivAt H (D t) t) (bound:∀t∈Icc a x,‖D t‖≤K/t^2):
    ‖H x‖≤‖H a‖+K/a:=by
  have cmp:=integral_comparison (M:=K) (e:=(-2:ℝ)) ap ax (by norm_num) d
    (fun t T=>by rw [show (-2:ℝ)= -(2:ℝ) by norm_num,Real.rpow_neg (ap.trans_le T.1).le,Real.rpow_two,←div_eq_mul_inv];exact bound t T)
  have tri:‖H x‖≤‖H x-H a‖+‖H a‖:=by simpa only [sub_add_cancel] using norm_add_le (H x-H a) (H a)
  rw [show (-2:ℝ)+1= -1 by norm_num,Real.rpow_neg_one,Real.rpow_neg_one] at cmp
  simp only [div_neg,div_one] at cmp
  have pos:0≤K*x⁻¹:=mul_nonneg kp (inv_nonneg.mpr (ap.trans_le ax).le)
  rw [div_eq_mul_inv];nlinarith only [cmp,tri,pos]

theorem feedback_bound {H P D G:ℝ→ℂ} {C:ℝ} (cp:0<C)
    (tail:∀ᶠr:ℝ in atTop,HasDerivAt H (D r) r ∧HasDerivAt P (G r) r ∧
      ‖G r‖≤C*r*‖H r‖ ∧‖D r‖≤C/r^4*‖P r‖):Envelope H 0:=by
  obtain ⟨a,A⟩:=eventually_atTop.1 ((tail.and (eventually_ge_atTop (1:ℝ))).and (eventually_ge_atTop (C^2)))
  have a1:1≤a:=(A a le_rfl).1.2
  have ap:0<a:=zero_lt_one.trans_le a1
  have small:C^2≤a:=(A a le_rfl).2
  let base:=‖H a‖+C*‖P a‖/a
  have base0:0≤base:=add_nonneg (norm_nonneg _) (div_nonneg (mul_nonneg cp.le (norm_nonneg _)) ap.le)
  refine ⟨2*base+1,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop a] with b ab
  have cont:ContinuousOn (fun r=>‖H r‖) (Icc a b):=fun x hx=>(A x hx.1).1.1.1.continuousAt.norm.continuousWithinAt
  obtain ⟨y,hy,Y⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab) cont
  let M:=‖H y‖
  have m0:0≤M:=norm_nonneg _
  have Pcap:∀t∈Icc a y,‖P t‖≤(‖P a‖+C*M/2)*t^2:=by
    intro t T
    apply current_cap a1 T.1 cp.le m0 (fun x X=>(A x X.1).1.1.2.1)
    intro x X
    exact (A x X.1).1.1.2.2.1.trans (mul_le_mul_of_nonneg_left (Y ⟨X.1,X.2.trans (T.2.trans hy.2)⟩)
      (mul_nonneg cp.le (ap.trans_le X.1).le))
  let K:=C*(‖P a‖+C*M/2)
  have K0:0≤K:=mul_nonneg cp.le (add_nonneg (norm_nonneg _) (div_nonneg (mul_nonneg cp.le m0) (by norm_num)))
  have B:=field_cap (x:=y) ap hy.1 K0 (fun t T=>(A t T.1).1.1.1) (fun t T=>by
    have tp:=ap.trans_le T.1
    calc ‖D t‖ ≤ C/t^4*‖P t‖ :=(A t T.1).1.1.2.2.2
         _ ≤ C/t^4*((‖P a‖+C*M/2)*t^2) := mul_le_mul_of_nonneg_left (Pcap t T) (div_nonneg cp.le (by positivity))
         _ = K/t^2 := by dsimp [K];field_simp [tp.ne'] <;>ring)
  have s:C^2*M≤a*M:=mul_le_mul_of_nonneg_right small m0
  have ma:M*a≤‖H a‖*a+K:=by
    apply (le_div_iff₀ ap).mp
    calc M ≤ ‖H a‖+K/a := B
         _ = (‖H a‖*a+K)/a := by field_simp [ap.ne']
  have max:M≤2*base:=by
    have m:M*a≤(2*base)*a:=by
      have e:2*base*a=2*(‖H a‖*a+C*‖P a‖):=by dsimp [base];field_simp [ap.ne'] <;>ring
      rw [e];dsimp only [K] at ma;nlinarith only [ma,s]
    exact (le_of_mul_le_mul_right m ap)
  have last:‖H b‖≤M:=Y ⟨ab,le_rfl⟩
  simpa only [Real.rpow_zero,mul_one] using (show ‖H b‖≤2*base+1 by linarith)

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
