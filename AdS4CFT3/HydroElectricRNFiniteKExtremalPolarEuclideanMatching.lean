import AdS4CFT3.HydroElectricRNFiniteKExtremalDynamicDarboux
import AdS4CFT3.HydroElectricRNFiniteKExtremalEuclideanAllRootUV
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticBVP
/-!
# Actual static-to-Euclidean polar Robin response at finite momentum

The dynamic Darboux intertwiner converts the actual
normalized axial fields into genuine polar EF fields.
The transformed Robin source converges to a nonzero
static source (strict polar static energy), so the
normalized dynamic polar branch is precisely that same
transformed field for sufficiently small positive r.
Thus both actual extremal longitudinal Robin Green
functions match the genuine decaying static outer class
on the positive Euclidean ray, including the sublinear
IR branch. No continuity through the real-time axis is
asserted.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ExtremalAxial

lemma actual_static_partner_regular {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {X E P:ℝ→ℂ} (A:AxialStaticRegular K c X E P):
    StaticOuterRegular K c (partnerY K c X P) (partnerD K c X E) (partnerP K c X P):=by
  have C:ContinuousOn (staticW K c) (Icc 0 1):=by
    intro u U
    have d:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt U
    exact (staticWD (d.1.trans_le d.2).ne').continuousAt.continuousWithinAt
  have X0:=axial_static_uv_cont A.fieldC
  refine ⟨extremal_static_partner K0 rt A.wave,((end_left C).mul X0).sub A.uvP,
    ((end_left C).mul A.uvP).sub ((((end_left C).pow 2).sub_const ((b K c:ℂ)^2)).mul X0),?_,?_⟩
  · unfold partnerY
    simpa only [mul_zero,sub_zero] using ((end_right C).mul A.irY).sub A.irP
  · unfold partnerP
    simpa only [mul_zero,sub_zero] using ((end_right C).mul A.irP).sub
      ((((end_right C).pow 2).sub_const ((b K c:ℂ)^2)).mul A.irY)

lemma actual_static_partner_UV_readout {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {X E P:ℝ→ℂ} (A:AxialStaticRegular K c X E P) (X0:X 0=1):
    partnerY K c X P 0=((b K c:ℂ)+(c/K:ℝ))-E 0∧
    partnerP K c X P 0+((c/K:ℝ):ℂ)*partnerY K c X P 0=
      (b K c:ℂ)*(E 0-(c/K:ℝ))∧
    (b K c:ℂ)*(E 0-(c/K:ℝ))≠0:=by
  have N:=partner_static_uv_nonzero K0 rt A.wave (axial_static_uv_cont A.fieldC) A.uvP A.irY A.irP
    (show X 0≠0 by rw [X0];norm_num)
  have R:=static_partner_robin K c K0.ne' X P
  rw [X0,axial_static_uvP_eq A,mul_one] at R
  refine ⟨?_,R,?_⟩
  · unfold partnerY staticW
    rw [uv_shift 3 K c K0.ne',X0,axial_static_uvP_eq A,mul_one]
    push_cast;rfl
  · exact R▸N

lemma actual_Euclidean_axial_UV_family_limit {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {X E P:ℝ→ℂ} (A:AxialStaticRegular K c X E P) (X0:X 0=1)
    {Y D:ℝ→ℝ→ℂ} (B:∀r:ℝ,0<r→RegularEF 3 K c (r:ℂ) (Y r) (D r)∧Y r 0=1):
    Tendsto (fun r=>D r 0) (𝓝[>](0:ℝ)) (𝓝 (E 0)):=by
  obtain ⟨C,C0,W⟩:=actual_all_root_Euclidean_complex_UV_match K0 rt A X0
  apply Metric.tendsto_nhds.2
  intro ε ε0
  have Cp:0<C+1:=by linarith
  filter_upwards [Ioo_mem_nhdsGT (show 0<ε/(C+1) by positivity)] with r U
  obtain ⟨H,src⟩:=B r U.1
  have h:=W r U.1 (Y r) (D r) H src
  rw [dist_eq_norm]
  have r1: r*(C+1)<ε:=(lt_div_iff₀ Cp).mp U.2
  nlinarith

theorem actual_Euclidean_polar_UV_limit {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {X E P:ℝ→ℂ} (A:AxialStaticRegular K c X E P) (X0:X 0=1)
    {Z S Q:ℝ→ℂ} (T:StaticOuterRegular K c Z S Q)
    (Z0:Q 0+((c/K:ℝ):ℂ)*Z 0=1)
    {Y D U J:ℝ→ℝ→ℂ}
    (B:∀r:ℝ,0<r→RegularEF 3 K c (r:ℂ) (Y r) (D r)∧Y r 0=1)
    (C:∀r:ℝ,0<r→Regular 3 K c (r:ℂ) (U r) (J r)∧robin K c (r:ℂ) (U r) (J r)=1):
    Tendsto (fun r=>U r 0) (𝓝[>](0:ℝ)) (𝓝 (Z 0)):=by
  let β:ℂ:=(b K c:ℂ)
  let α:ℂ:=(c/K:ℝ)
  let d:=E 0
  let R:=β*(d-α)
  let N:=β+α-d
  obtain ⟨eqY,eqP,R0⟩:=actual_static_partner_UV_readout K0 rt A X0
  have Rn:R≠0:=R0
  have H:=actual_static_partner_regular K0 rt A
  let g:ℂ:=1/R
  have src:g*partnerP K c X P 0+α*(g*partnerY K c X P 0)=1:=by
    have E:partnerP K c X P 0+α*partnerY K c X P 0=R:=eqP
    rw [show g*partnerP K c X P 0+α*(g*partnerY K c X P 0)=
      g*(partnerP K c X P 0+α*partnerY K c X P 0) by ring,E]
    dsimp [g];field_simp [Rn]
  have e0:Z 0=g*partnerY K c X P 0:=
    (static_outer_unique K0 rt T (H.scale g) (Z0.trans src.symm)).1 (by norm_num)
  have UVZ:Z 0=N/R:=by
    rw [e0,eqY]
    unfold g N β α d
    ring
  have DL:=actual_Euclidean_axial_UV_family_limit K0 rt A X0 B
  have rL:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have h:ContinuousAt (fun r:ℝ=>(r:ℂ)) 0:=Complex.continuous_ofReal.continuousAt
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  let num:=fun r:ℝ=>β+α+(r:ℂ)-D r 0
  let den:=fun r:ℝ=>β*(D r 0-(α+(r:ℂ)))-(r:ℂ)^2
  have NL:Tendsto num (𝓝[>](0:ℝ)) (𝓝 N):=by
    simpa [num,N,d] using ((tendsto_const_nhds.add rL).sub DL :
      Tendsto (fun r:ℝ=>β+α+(r:ℂ)-D r 0) (𝓝[>](0:ℝ)) (𝓝 (β+α+0-E 0)))
  have RL:Tendsto den (𝓝[>](0:ℝ)) (𝓝 R):=by
    simpa [den,R,d] using (((DL.sub (tendsto_const_nhds.add rL)).const_mul β).sub (rL.pow 2) :
      Tendsto (fun r:ℝ=>β*(D r 0-(α+(r:ℂ)))-(r:ℂ)^2) (𝓝[>](0:ℝ)) (𝓝 (β*(E 0-(α+0))-0^2)))
  rw [UVZ]
  apply (NL.div RL Rn).congr'
  filter_upwards [RL.eventually_ne Rn,self_mem_nhdsWithin] with r rn r0
  have q:0<r:=r0
  obtain ⟨B0,Y0⟩:=B r q
  obtain ⟨C0,U0⟩:=C r q
  have Sp0:0≤(r:ℂ).re:=by simpa using q.le
  have s0:(r:ℂ)≠0:=ofReal_ne_zero.mpr q.ne'
  let F:=EFPartnerY K c (r:ℂ) (Y r) (D r)
  let G:=EFPartnerD K c (r:ℂ) (Y r) (D r)
  have ZF:=actual_extremal_dynamic_partner K0 rt B0
  have E:=actual_EFPartner_UV K0 rt (r:ℂ) (Y r) (D r)
  rw [Y0,mul_one,mul_one] at E
  have Znum:F 0=num r:=E.1
  have Zden:robin K c (r:ℂ) F G=den r:=by simpa [den,β,α] using E.2
  have source:robin K c (r:ℂ) (fun u=>(1/den r)*F u) (fun u=>(1/den r)*G u)=1:=by
    rw [robin_scale,Zden]
    field_simp [rn]
  have H:=arbitrary_extremal_regular_unique K0 rt Sp0 s0 (ZF.scale (1/den r)) C0 (source.trans U0.symm)
    (show (0:ℝ)∈Icc 0 1 by norm_num)
  change (1/den r)*F 0=U r 0 at H
  rw [Znum] at H
  exact (show num r/den r=(1/den r)*num r by ring).trans H

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
