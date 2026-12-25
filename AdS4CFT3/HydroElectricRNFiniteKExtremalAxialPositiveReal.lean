import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialMixedEnergy
/-!
# Actual extremal transverse positive-real physical admittance

The unit electric source with fixed zero invariant metric
source has strict UV energy negativity throughout Re(s)>0,
and true nonzero absorbed real-axis spectral weight when
Re(s)=0. Together they prove the actual physical causal
transverse admittance, canonical G_AA/(-s), is strictly
positive-real at every nonzero closed causal frequency.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

theorem ext_mixed_uv_strict {K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (K0:0<K) (charge:m^2=4*3*K) (hs:0<s.re)
    (B:MixedEF 3 K m s Y DY A DA) (ys:Y 0=0) (as:A 0=1):
    dot s (canonical s A DA)<0:=by
  let F:=mixedEnergyFlux 3 s (fieldSch 3 s Y) (momSch 3 s Y DY)
    (fieldSch 3 s A) (momSch 3 s A DA)
  have W:=ext_mixedSchwarz B
  have mono:=ext_mixed_flux_monotone K0 charge W hs.le
  have UV:=ext_mixed_uv_energy B ys as
  have IR:=ext_mixed_tip_energy hs B
  have nn:∀u∈Ioo (0:ℝ) 1,dot s (canonical s A DA)≤F u:=by
    intro u U
    apply le_of_tendsto UV
    filter_upwards [Ioo_mem_nhdsGT U.1] with x X
    exact mono ⟨X.1,X.2.trans U.2⟩ U X.2.le
  have nonpos:∀u∈Ioo (0:ℝ) 1,F u≤0:=by
    intro u U
    apply ge_of_tendsto IR
    filter_upwards [Ioo_mem_nhdsLT U.2] with x X
    exact mono U ⟨U.1.trans X.1,X.2⟩ X.1.le
  have w:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  have n:dot s (canonical s A DA)≤0:=(nn _ w).trans (nonpos _ w)
  by_contra! h
  have eq:=le_antisymm n h
  have z:∀u∈Ioo (0:ℝ) 1,F u=0:=by
    intro u U
    have p:=nn u U;rw [eq] at p;exact le_antisymm (nonpos u U) p
  have fieldzero:∀u∈Ioo (0:ℝ) 1,A u=0:=by
    intro u U
    have d:HasDerivAt F 0 u:=by
      apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds U.1 U.2] with x X using z x X
    by_contra az
    have an:fieldSch 3 s A u≠0:=mul_ne_zero (Complex.exp_ne_zero _) az
    have E:=ext_mixed_energyD K0 charge W U
    have p:=mixedEnergy_strict (m:=m) (s:=s)
      (y:=fieldSch 3 s Y u) (p:=momSch 3 s Y DY u) (A:=fieldSch 3 s A u) (q:=momSch 3 s A DA u)
      (ext_f_pos ⟨U.1.le,U.2⟩) K0 (Or.inr an)
    exact (mul_pos hs p).ne' (E.unique d)
  have T:Tendsto A (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U using (fieldzero u U).symm
  exact one_ne_zero (as.symm.trans (tendsto_nhds_unique (end_left B.photonC) T))

theorem actual_extremal_transverse_positive_real {K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (K0:0<K) (charge:m^2=4*3*K) (S:0≤s.re) (s0:s≠0)
    (B:MixedEF 3 K m s Y DY A DA) (ys:Y 0=0) (as:A 0=1):
    0<(canonical s A DA/(-s)).re:=by
  let G:=canonical s A DA
  have D:0<normSq s:=lt_of_le_of_ne (normSq_nonneg _) (fun z=>s0 (normSq_eq_zero.mp z.symm))
  have e:(G/(-s)).re= -dot s G/normSq s:=by
    rw [Complex.div_re]
    simp only [Complex.neg_re,Complex.neg_im,Complex.normSq_neg,dot]
    ring
  change 0<(G/(-s)).re
  rw [e]
  apply div_pos _ D
  apply neg_pos.mpr
  rcases S.lt_or_eq with growing|axis
  · exact ext_mixed_uv_strict K0 charge growing B ys as
  · have ax:s.re=0:=axis.symm
    have E:=ext_mixed_axis_identity ax B
    rw [ys,as] at E
    have E':G.im= -s.im*(normSq (Y 1)+normSq (A 1)):=by simpa [cross,G] using E
    have H:0<normSq (Y 1)+normSq (A 1):=by
      rcases ext_mixed_tip_nontrivial K0 charge S s0 B (Or.inr (by rw [as];exact one_ne_zero)) with a|b
      · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (normSq_nonneg _) (fun n=>a (normSq_eq_zero.mp n.symm))) (normSq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (lt_of_le_of_ne (normSq_nonneg _) (fun n=>b (normSq_eq_zero.mp n.symm)))
    have si:s.im≠0:=by intro z;apply s0;apply Complex.ext <;> simp [ax,z]
    unfold dot
    rw [ax,zero_mul,zero_add,E']
    nlinarith only [mul_pos (sq_pos_of_ne_zero si) H]

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
