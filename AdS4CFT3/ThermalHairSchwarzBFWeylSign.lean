import AdS4CFT3.ThermalHairSchwarzBFWeylCurrent

/-!
# Weyl half-plane sign and exclusion of oscillatory growing mixed modes

On a real BF Robin line the anti-Hermitian source/response pairing
vanishes. For any strictly growing nonreal z the sign of Im(z²) and
the positivity of the scalar radial measure force the entire bulk
field to vanish. This does not require the Robin extension to be
semibounded, a positive Hardy potential, or positivity of the separate
finite BF counterterm. For an actually driven standard-quantization
wave the result gives the strict anti-Herglotz sign of β/α.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Weyl
open Set Filter Complex
open scoped Topology ComplexConjugate

theorem signed_balance {R lam : ℝ} (rp : 0<R) (temp : 1<3*R^2) {z : ℂ} {w : ℝ→Cell} {K : ℝ}
    (E : ScalarRows R lam (f R) z w) (i : Tendsto (raw w) (𝓝[>]R) (𝓝 0))
    (b : Tendsto (raw w) atTop (𝓝 K)) :
    0≤(z^2).im*K ∧ ((z^2).im≠0 → K=0 → ∀r : ℝ,R<r → w r 3=0 ∧ w r 4=0) :=by
  let v:=(z^2).im
  let J:=fun r=>v*raw w r
  let F:=fun r=>v*(v*weight R r*normSq (w r 3))
  have d (r : ℝ) (er : R<r) : HasDerivAt J (F r) r:=(raw_jet E er).const_mul v
  have nn (r : ℝ) (er : R<r) : 0≤F r:=by
    have k:0<weight R r:=div_pos (sq_pos_of_pos (rp.trans er)) (physical_speed rp temp er)
    calc 0≤v^2*weight R r*normSq (w r 3):=mul_nonneg (mul_nonneg (sq_nonneg _) k.le) (normSq_nonneg _)
         _=F r:=by dsimp [F];ring
  have ii:Tendsto J (𝓝[>]R) (𝓝 0):=by simpa only [mul_zero] using i.const_mul v
  have bb:Tendsto J atTop (𝓝 (v*K)):=b.const_mul v
  have mono:MonotoneOn J (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
    · exact fun r hr=>(d r hr).continuousAt.continuousWithinAt
    · exact fun r hr=>(d r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr;rw [(d r (interior_subset hr)).deriv];exact nn r (interior_subset hr)
  have lower (r : ℝ) (er : R<r) : 0≤J r:=by
    apply le_of_tendsto ii;filter_upwards [Ioo_mem_nhdsGT er] with t ht using mono ht.1 er ht.2.le
  refine ⟨ge_of_tendsto bb ((eventually_gt_atTop R).mono lower),?_⟩
  intro nz eq
  rw [eq,mul_zero] at bb
  have van:=Power.zero_ends d nn ii bb
  have zero (r : ℝ) (er : R<r):w r 3=0:=by
    have den:weight R r≠0:=(div_pos (sq_pos_of_pos (rp.trans er)) (physical_speed rp temp er)).ne'
    have tr:(v*(v*weight R r))*normSq (w r 3)=0:=by
      simpa only [F,mul_assoc] using (van r er).2
    exact normSq_eq_zero.mp ((mul_eq_zero.mp tr).resolve_left (mul_ne_zero nz (mul_ne_zero nz den)))
  intro r er
  have const:HasDerivAt (fun t=>w t 3) 0 r:=(hasDerivAt_const r (0:ℂ)).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds er] with s hs using zero s hs)
  have pr: w r 4/((r:ℂ)^2*(f R r:ℂ))=0:=(E.field r er).unique const
  exact ⟨zero r er,((div_eq_zero_iff).mp pr).resolve_right
    (mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr (rp.trans er).ne')) (ofReal_ne_zero.mpr (physical_speed rp temp er).ne'))⟩

theorem physical_sign {R lam μ : ℝ} (rp : 0<R) (temp : 1<3*R^2) (mp : 0<μ) {γ z α β : ℂ} (zp : 0<z.re)
    {w : ℝ→Cell} {a : ℝ→Advanced} {tip : Advanced}
    (E : Einstein R (f R) (drift R) (fun _=> -(9/4:ℂ)) γ lam z w)
    (A : Ingoing R (fun _=>1) (fun r=>(f R r:ℂ)) (fun r=>(drift R r:ℂ)) (fun _=>0) γ lam z w (clockFactor (optical R) z) a tip)
    (V : BFPacket (reField (fun r : ℝ=>Real.log (r/μ))) (reField (fun r : ℝ=>r^(3/2:ℝ))) (reField (f R)) w α β) :
    0≤(z^2).im*(α*conj β).im ∧
    (z.im≠0 → (α*conj β).im=0 → ∀r : ℝ,R<r → w r 3=0 ∧ w r 4=0) :=by
  obtain ⟨s,k⟩:=signed_balance rp temp (true_scalar_rows E)
    (raw_ir rp A (clock_vanishes rp temp (optical_jet rp temp) zp)) (raw_uv rp temp mp V)
  refine ⟨s,?_⟩;intro n
  have t:(z^2).im=2*z.re*z.im:=by rw [pow_two,mul_im];ring
  exact k (t ▸ mul_ne_zero (mul_ne_zero (by norm_num) zp.ne') n)

theorem strict_sign {R lam μ : ℝ} (rp : 0<R) (temp : 1<3*R^2) (mp : 0<μ) {γ z α β : ℂ} (zp : 0<z.re)
    {w : ℝ→Cell} {a : ℝ→Advanced} {tip : Advanced}
    (E : Einstein R (f R) (drift R) (fun _=> -(9/4:ℂ)) γ lam z w)
    (A : Ingoing R (fun _=>1) (fun r=>(f R r:ℂ)) (fun r=>(drift R r:ℂ)) (fun _=>0) γ lam z w (clockFactor (optical R) z) a tip)
    (V : BFPacket (reField (fun r : ℝ=>Real.log (r/μ))) (reField (fun r : ℝ=>r^(3/2:ℝ))) (reField (f R)) w α β)
    (off : z.im≠0) (source : α≠0) : 0 < -(z^2).im*(β/α).im :=by
  obtain ⟨p,K⟩:=physical_sign rp temp mp zp E A V
  have d:(α*conj β).im≠0:=by
    intro h
    have v:=K off h
    have b: Tendsto (fieldX (reField (fun r : ℝ=>r^(3/2:ℝ))) w) atTop (𝓝 0):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop R] with r er;simp [fieldX,(v r er).1]
    have u:=V.scaled (physical_scale mp)
    have e:α=0:=tendsto_nhds_unique u (by simpa only [div_eq_mul_inv,zero_mul] using b.mul (physical_scale mp).inverse)
    exact source e
  have t:(z^2).im=2*z.re*z.im:=by rw [pow_two,mul_im];ring
  have k:0<(z^2).im*(α*conj β).im:=lt_of_le_of_ne p (mul_ne_zero (t ▸ mul_ne_zero (mul_ne_zero (by norm_num) zp.ne') off) d).symm
  have r:normSq α>0:=normSq_pos.mpr source
  have h: -(β/α).im=(α*conj β).im/normSq α:=by
    rw [Complex.div_im];simp only [mul_im,conj_re,conj_im];ring
  calc 0 < ((z^2).im*(α*conj β).im)/normSq α:=div_pos k r
       _= -(z^2).im*(β/α).im:=by rw [div_eq_mul_inv] at h ⊢;linear_combination (norm:=ring) -(z^2).im*h

#print axioms physical_sign
#print axioms strict_sign
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Weyl
