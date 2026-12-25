import AdS4CFT3.ThermalHairBaldRealGeneralStrictSlopeBound
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Strict derivative of the physical real response at positive growth

The quantitative unit-cut bracket estimate survives the
right-sided incremental quotient. Local continuity of the actual
finite-radius selected field and its positive BF source gives
χ′(z) ≤ −2z/C times the square of the source-normalized cut field.
In particular the strict derivative is negative for every z>0;
strict monotonicity alone would not prove simplicity of a pole.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

variable {R lam : ℝ} {rp : 0<R} {hot : 1<3*R^2}

def ResponseFamily.normalizedCut (F : ResponseFamily R lam rp hot) (d z : ℝ):ℝ:=
  d*sqrt d*(Jost.outgoingField (actual_background (lam:=lam) rp hot) 1 (z:ℂ) d).re/F.α z

theorem ResponseFamily.normalized_cut_matches (F : ResponseFamily R lam rp hot) (d : ℝ) {z : ℝ} (zp : 0≤z):
    F.normalizedCut d z=(selectedIncoming (lam:=lam) rp hot zp).Y d/F.α z:=by
  unfold ResponseFamily.normalizedCut Incoming.Y canonicalY
  rw [selected_field_def]
  rfl

theorem ResponseFamily.normalized_cut_continuous (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {d : ℝ} (hd : R<d):
    ContinuousOn (F.normalizedCut d) (Ici 0):=by
  have maps:MapsTo (fun z : ℝ=>(z:ℂ)) (Ici 0) Jost.retardedDomain:=by
    intro z h;simpa [Jost.retardedDomain] using h
  have T:= (Jost.static_selected_continuous_spectrum (actual_background (lam:=lam) rp hot) 1 hd).comp
    Complex.continuous_ofReal.continuousOn maps
  have C:=Complex.continuous_re.comp_continuousOn T
  exact (continuousOn_const.mul C).div F.α_continuous (fun _ h=>(F.real_source_positive lp warm h).ne')

theorem ResponseFamily.normalized_cut_positive (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {d z : ℝ} (hd : R<d) (zp : 0≤z):
    0<F.normalizedCut d z:=by
  rw [F.normalized_cut_matches d zp]
  exact div_pos ((selectedIncoming (lam:=lam) rp hot zp).globally_positive rp hot lp warm zp d hd).1
    (F.real_source_positive lp warm zp)

theorem ResponseFamily.cut_quotient_slope (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {μ z t d : ℝ} (mp : 0<μ)
    (zp : 0≤z) (zt : z<t) (hd : R<d):
    slope (F.ratio μ) z t≤ -(t+z)/cutDenom R d*F.normalizedCut d z*F.normalizedCut d t:=by
  have G:=F.cut_slope_gap lp warm mp zp zt hd
  change (t^2-z^2)/cutDenom R d*((selectedIncoming (lam:=lam) rp hot zp).Y d/F.α z)*
    ((selectedIncoming (lam:=lam) rp hot (zp.trans_lt zt).le).Y d/F.α t)≤F.ratio μ z-F.ratio μ t at G
  rw [←F.normalized_cut_matches d zp,←F.normalized_cut_matches d (zp.trans_lt zt).le] at G
  have e:-(t+z)/cutDenom R d*F.normalizedCut d z*F.normalizedCut d t*(t-z)=
      -((t^2-z^2)/cutDenom R d*F.normalizedCut d z*F.normalizedCut d t):=by ring
  have j:(F.ratio μ t-F.ratio μ z)/(t-z)≤ -(t+z)/cutDenom R d*F.normalizedCut d z*F.normalizedCut d t:=by
    apply (div_le_iff₀ (sub_pos.mpr zt)).mpr
    rw [e];linarith
  simpa [slope,smul_eq_mul,div_eq_mul_inv,mul_comm] using j

theorem ResponseFamily.strict_derivative_bound (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {μ z d D : ℝ}
    (mp : 0<μ) (zp : 0<z) (hd : R<d) (H : HasDerivAt (F.ratio μ) D z):
    D≤ -(2*z)/cutDenom R d*(F.normalizedCut d z)^2:=by
  have T: Tendsto (slope (F.ratio μ) z) (𝓝[>]z) (𝓝 D):=
    (hasDerivAt_iff_tendsto_slope_left_right.mp H).2
  have U: Tendsto (F.normalizedCut d) (𝓝[>]z) (𝓝 (F.normalizedCut d z)):=by
    have j:=F.normalized_cut_continuous lp warm hd z (show z∈Ici 0 from zp.le)
    exact j.mono_left (nhdsWithin_mono z (show Ioi z⊆Ici (0:ℝ) from fun _ h=>zp.le.trans h.le))
  have I:Tendsto (fun t : ℝ=>t) (𝓝[>]z) (𝓝 z):=tendsto_id.mono_left nhdsWithin_le_nhds
  have Q:=(((I.add_const z).neg.div_const (cutDenom R d)).mul_const (F.normalizedCut d z)).mul U
  have C:Tendsto (fun t=> -(t+z)/cutDenom R d*F.normalizedCut d z*F.normalizedCut d t)
      (𝓝[>]z) (𝓝 (-(2*z)/cutDenom R d*(F.normalizedCut d z)^2)):=by
    convert Q using 1 <;> ring
  apply le_of_tendsto_of_tendsto T C
  filter_upwards [self_mem_nhdsWithin (s:=Ioi z)] with t ht
  exact F.cut_quotient_slope lp warm mp zp.le ht hd

theorem ResponseFamily.strict_derivative_negative (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {μ z D : ℝ}
    (mp : 0<μ) (zp : 0<z) (H : HasDerivAt (F.ratio μ) D z):D<0:=by
  let d:=R+1
  have hd:R<d:=lt_add_one _
  have b:=F.strict_derivative_bound lp warm mp zp hd H
  have q:=F.normalized_cut_positive lp warm hd zp.le
  exact b.trans_lt (mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (by linarith) (cutDenom_pos (rp.trans hd))) (sq_pos_of_pos q))

#print axioms ResponseFamily.strict_derivative_bound
#print axioms ResponseFamily.strict_derivative_negative
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
