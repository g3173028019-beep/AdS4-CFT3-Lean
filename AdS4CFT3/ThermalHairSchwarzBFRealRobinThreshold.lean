import AdS4CFT3.ThermalHairSchwarzBFPositiveIncomingBranch

/-!
# Strict ordering and uniqueness of the physical real Robin growth exponents

The BF strong normal trace fixes the finite Wronskian at infinity,
including the finite response coefficient. Taking its zero horizon
limit and strict radial increase gives β_z/α_z > β_t/α_t for z<t.
Consequently, whenever the normalized regular scalar branch and its
strong traces exist, varying a real mixed coupling selects at most
one real positive growth exponent in the pointwise-positive sector.
A specific root requires a range/existence result, not uniqueness
alone. The same comparison with a static normalized mode bounds
the growing couplings strictly below the threshold ratio.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealWeyl
open Set Filter Real
open scoped Topology

structure StrongBF (L Y P : ℝ→ℝ) (a b : ℝ) : Prop where
  finite : Tendsto (fun r=>Y r-L r*a) atTop (𝓝 b)
  normal : Tendsto (fun r=>L r*(P r-a)) atTop (𝓝 0)

structure LogLimit (L : ℝ→ℝ) : Prop where
  nonzero : ∀ᶠ r in atTop,L r≠0
  inverse : Tendsto (fun r=>(L r)⁻¹) atTop (𝓝 0)

theorem StrongBF.scaled {L Y P : ℝ→ℝ} {a b : ℝ} (S : LogLimit L) (A : StrongBF L Y P a b) :
    Tendsto (fun r=>Y r/L r) atTop (𝓝 a):=by
  have e:=((A.finite.mul S.inverse).add (tendsto_const_nhds (x:=a)))
  apply (show Tendsto (fun r=>(Y r-L r*a)*(L r)⁻¹+a) atTop (𝓝 a) by simpa using e).congr'
  filter_upwards [S.nonzero] with r n;field_simp [n] <;> ring

theorem StrongBF.momentum_limit {L Y P : ℝ→ℝ} {a b : ℝ} (S : LogLimit L) (A : StrongBF L Y P a b) :
    Tendsto P atTop (𝓝 a):=by
  have e:=((A.normal.mul S.inverse).add (tendsto_const_nhds (x:=a)))
  apply (show Tendsto (fun r=>L r*(P r-a)*(L r)⁻¹+a) atTop (𝓝 a) by simpa using e).congr'
  filter_upwards [S.nonzero] with r n;field_simp [n] <;> ring

theorem StrongBF.weyl_limit {L Y P U Q : ℝ→ℝ} {a b c d : ℝ} (S : LogLimit L)
    (A : StrongBF L Y P a b) (B : StrongBF L U Q c d) :
    Tendsto (wronskian Y P U Q) atTop (𝓝 (b*c-a*d)):=by
  have e:=((A.finite.mul_const c).sub (B.finite.const_mul a)).add
    (((A.scaled S).mul B.normal).sub (A.normal.mul (B.scaled S)))
  apply (show Tendsto (fun r=>(Y r-L r*a)*c-a*(U r-L r*c)+
    (Y r/L r*(L r*(Q r-c))-(L r*(P r-a))*(U r/L r))) atTop (𝓝 (b*c-a*d)) by simpa using e).congr'
  filter_upwards [S.nonzero] with r n;dsimp [wronskian];field_simp [n] <;> ring

theorem strict_endpoint_gap {R : ℝ} {F : ℝ→ℝ} (mono : StrictMonoOn F (Ioi R))
    {a b : ℝ} (A : Tendsto F (𝓝[>]R) (𝓝 a)) (B : Tendsto F atTop (𝓝 b)) :
    a<b:=by
  have h₁:R<R+1:=lt_add_one _
  have h₂:R<R+2:=by linarith
  have near : ∀ᶠ r in 𝓝[>]R,r∈Ioo R (R+1):=Ioo_mem_nhdsGT h₁
  have a₀:a≤F (R+1):=le_of_tendsto A (near.mono (fun r h=>(mono h.1 h₁ h.2).le))
  have b₀:F (R+2)≤b:=ge_of_tendsto B ((eventually_gt_atTop (R+2)).mono (fun r h=>(mono h₂ (h₂.trans h) h).le))
  exact a₀.trans_lt ((mono h₁ h₂ (show R+1<R+2 by linarith)).trans_le b₀)

theorem strict_robin_order {R lam z t : ℝ} {Y P U Q L : ℝ→ℝ}
    (rp : 0<R) (hot : 1<3*R^2) (zp : 0≤z) (zt : z<t)
    (A : Mode R lam z Y P) (B : Mode R lam t U Q) (Yp : ∀r>R,0<Y r) (Up : ∀r>R,0<U r)
    {a b c d : ℝ} (ap : 0<a) (cp : 0<c) (S : LogLimit L) (E : StrongBF L Y P a b) (F : StrongBF L U Q c d)
    (horizon : Tendsto (wronskian Y P U Q) (𝓝[>]R) (𝓝 0)) :
    d/c<b/a:=by
  have monotone:=strict_weyl_monotone rp hot zp zt A B Yp Up
  have gap:=strict_endpoint_gap monotone horizon (E.weyl_limit S F)
  apply (div_lt_div_iff₀ cp ap).mpr
  linarith

theorem unique_robin_positive_growth {R lam κ z t : ℝ} {Y P U Q L : ℝ→ℝ}
    (rp : 0<R) (hot : 1<3*R^2) (zp : 0<z) (tp : 0<t)
    (A : Mode R lam z Y P) (B : Mode R lam t U Q) (Yp : ∀r>R,0<Y r) (Up : ∀r>R,0<U r)
    {a b c d : ℝ} (ap : 0<a) (cp : 0<c) (S : LogLimit L) (E : StrongBF L Y P a b) (F : StrongBF L U Q c d)
    (horizon : Tendsto (wronskian Y P U Q) (𝓝[>]R) (𝓝 0))
    (robin₁ : b=κ*a) (robin₂ : d=κ*c) : z=t:=by
  rcases lt_trichotomy z t with h|h|h
  · have j:=strict_robin_order rp hot zp.le h A B Yp Up ap cp S E F horizon
    rw [robin₁,robin₂,mul_div_cancel_right₀ _ cp.ne',mul_div_cancel_right₀ _ ap.ne'] at j
    exact (lt_irrefl _ j).elim
  · exact h
  · have M:Tendsto (wronskian U Q Y P) (𝓝[>]R) (𝓝 0):=by
      apply (show Tendsto (fun r=>-wronskian Y P U Q r) (𝓝[>]R) (𝓝 0) by simpa only [neg_zero] using horizon.neg).congr'
      filter_upwards with r;dsimp [wronskian];ring
    have j:=strict_robin_order rp hot tp.le h B A Up Yp cp ap S F E M
    rw [robin₁,robin₂,mul_div_cancel_right₀ _ cp.ne',mul_div_cancel_right₀ _ ap.ne'] at j
    exact (lt_irrefl _ j).elim

#print axioms strict_robin_order
#print axioms unique_robin_positive_growth
end AdS4CFT3.Scalar.Thermal.BF.RealWeyl
