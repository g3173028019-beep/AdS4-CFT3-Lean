import AdS4CFT3.ThermalHairVolterraIngress

/-!
# Zero regular horizon data have a unique local Laplace profile

The incoming integral equation has a strictly contractive estimate
on a sufficiently short interval whenever the metric has a positive
one-sided normal slope. The inverse optical envelope cancels; no
analytic Frobenius expansion of the background or scalar is used.
We establish genuine singular-tip uniqueness, not existence of a
global AdS ingoing Jost solution.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

variable {R s κh Uh : ℝ} {D F U h : ℝ→ℝ}

lemma qIngress_tip_mvt (Q : QSchwRegularRadial R h) (Z : Tendsto h (𝓝[>]R) (𝓝 0))
    {b M : ℝ} (B : ∀ x∈Ioc R b,|deriv h x|≤M) {r : ℝ} (p : r∈Ioc R b) :
    |h r|≤M*(r-R) := by
  have T:Tendsto (fun x : ℝ=>x) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have lim:=(Z.const_sub (h r)).abs
  rw [sub_zero] at lim
  apply le_of_tendsto_of_tendsto lim ((T.const_sub r).const_mul M)
  filter_upwards [Ioo_mem_nhdsGT p.1] with x q
  have v:=Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ) (fun x (h : x∈Ioc R b)=>Q.diff x h.1)
    (fun x hx=>by simpa only [Real.norm_eq_abs] using B x hx) (convex_Ioc R b) (show x∈Ioc R b from ⟨q.1,q.2.le.trans p.2⟩) p
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr q.2.le)] using v

lemma qIngress_shrink_bound (N : QArealOpticalEnd R D F) (S : 0≤s) (Q : QIngressMode R s D F U h)
    (J : ContinuousOn U (Ioi R)) (Z : Tendsto h (𝓝[>]R) (𝓝 0)) {b M c C : ℝ} (co : 0<c) (M0 : 0≤M)
    (Cb : ∀ x∈Ioc R b,|U x-2*s*x|≤C) (pr : ∀ x∈Ioc R b,c*(x-R)≤qBFJacobiPrincipal D F x)
    (small : 2*C*(b-R)≤c) (hB : ∀ x∈Ioc R b,|h x|≤M) {r : ℝ} (rp : r∈Ioc R b) : |h r|≤M/2 := by
  have cp:0≤C:=(abs_nonneg _).trans (Cb r rp)
  have slope (x : ℝ) (p : x∈Ioc R b) : |deriv h x|≤C*M/c:=by
    have v:=qIngress_volterra_slope_bound N S Q J p.1 (M:=C*M) (by
      intro y q; have yy:y∈Ioc R b:=⟨q.1,q.2.trans p.2⟩
      rw [qIngressLoad,abs_mul]; exact mul_le_mul (Cb y yy) (hB y yy) (abs_nonneg _) cp)
    have d:=mul_le_mul_of_nonneg_right (pr x p) (abs_nonneg (deriv h x))
    apply (le_div_iff₀ co).mpr
    apply le_of_mul_le_mul_right (a:=x-R) _ (sub_pos.mpr p.1)
    nlinarith only [d,v]
  have k:=qIngress_tip_mvt Q.field Z slope rp
  apply k.trans
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right rp.2 R) (div_nonneg (mul_nonneg cp M0) co.le))
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ co).mpr
  nlinarith only [mul_le_mul_of_nonneg_right small M0]

theorem qIngress_local_kernel_zero (G : QCharNormalGeometry R κh Uh D F U) (pos : 0<κh) (S : 0≤s)
    (Q : QIngressMode R s D F U h) (J : ContinuousOn U (Ioi R)) (Z : Tendsto h (𝓝[>]R) (𝓝 0)) :
    ∃ b : ℝ,R<b ∧ ∀ r∈Ioc R b,h r=0 := by
  let c:=R^2*κh/2
  let K:=|Uh-2*s*R|+1
  have cp:0<c:=half_pos (mul_pos (sq_pos_of_pos G.optical.radius) pos)
  have kp:0<K:=by dsimp [K]; positivity
  have T:Tendsto (fun x : ℝ=>x) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have Ubound:=(G.potential.sub (T.const_mul (2*s))).abs.eventually (Iio_mem_nhds (show |Uh-2*s*R|<K by dsimp [K]; linarith))
  have pbound:=((T.pow 2).mul G.normal).eventually (Ioi_mem_nhds (show c<R^2*κh by dsimp [c] at cp ⊢; linarith))
  have small:=T.eventually (Iio_mem_nhds (show R<R+c/(2*K) by exact lt_add_of_pos_right _ (div_pos cp (mul_pos (by norm_num : (0:ℝ)<2) kp))))
  have hb:=Z.abs.eventually (Iio_mem_nhds (show |(0:ℝ)|<1 by norm_num))
  have whole:∀ᶠ r in 𝓝[>]R,|U r-2*s*r|≤K ∧ c*(r-R)≤qBFJacobiPrincipal D F r ∧ |h r|≤1 ∧ 2*K*(r-R)≤c:=by
    filter_upwards [Ubound,pbound,small,hb,self_mem_nhdsWithin] with r u p i v rp
    have dr:=sub_pos.mpr (show R<r from rp)
    have e:c≤(r^2*qArealSpeed D F r)/(r-R):=by simpa only [mul_div_assoc] using p.le
    have e' :=(le_div_iff₀ dr).mp e
    have z:r-R≤c/(2*K):=by linarith
    refine ⟨u.le,?_,v.le,?_⟩
    · unfold qBFJacobiPrincipal qArealSpeed at *; linarith only [e']
    · simpa [mul_comm] using (le_div_iff₀ (mul_pos (by norm_num) kp)).mp z
  obtain ⟨b,br,B⟩:=mem_nhdsGT_iff_exists_Ioc_subset.mp whole
  have small' := (B (show b∈Ioc R b from ⟨br,le_rfl⟩)).2.2.2
  have I (n : ℕ) : ∀ r∈Ioc R b,|h r|≤(1/2:ℝ)^n:=by
    induction n with
    | zero => intro r p; simpa using (B p).2.2.1
    | succ n IH =>
      intro r p; rw [pow_succ]
      simpa only [one_div,div_eq_mul_inv,one_mul] using qIngress_shrink_bound G.optical S Q J Z cp (show 0≤(1/2:ℝ)^n by positivity)
        (fun _ x=>(B x).1) (fun _ x=>(B x).2.1) small' IH p
  refine ⟨b,br,?_⟩
  intro r p
  have a:=ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num))
    (Eventually.of_forall (fun n=>I n r p))
  exact abs_nonpos_iff.mp a

#print axioms qIngress_local_kernel_zero
end
end AdS4CFT3.Scalar.Thermal
