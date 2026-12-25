import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentSpecialRemoval
/-!
# True algebraically special physical frequency in the hydrodynamic window
The finite-momentum special frequency on the negative RN branch
is s_*(K)=−K²/(2c₋)>0. Its normalized ratio tends to B=c₀/(8a),
so it really traverses the point previously removed from the
diffusion limit. Analytic removal now controls the actual unit
Robin response evaluated exactly at s_*(K), without assigning
a value to the formal 0/0 Darboux quotient.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open Polar HotDarboux HotShearHydro

def negativeSpecialFrequency (a K:ℝ):ℂ:= -(b K (rootM a K):ℂ)

lemma negative_special_ratio {a K:ℝ} (ha:0<a) (K0:0<K):
    negativeSpecialFrequency a K/(K:ℂ)=(rootP a K:ℂ)/(8*(a:ℂ)):=by
  have E:((b K (rootM a K)/K:ℝ):ℂ)= -(rootP a K:ℂ)/(8*(a:ℂ)):=by
    exact_mod_cast minus_b_ratio ha K0
  push_cast at E
  unfold negativeSpecialFrequency
  rw [neg_div,E,neg_div,neg_neg]

lemma negative_special_causal {a K:ℝ} (ha:0<a) (K0:0<K):
    negativeSpecialFrequency a K∈closedRight:=by
  have E:negativeSpecialFrequency a K=((rootP a K:ℂ)/(8*(a:ℂ)))*(K:ℂ):=
    (div_eq_iff (ofReal_ne_zero.mpr K0.ne')).mp (negative_special_ratio ha K0)
  rw [E]
  have p:0<rootP a K:=lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha.le K0.le).2.1
  have H:0<rootP a K/(8*a)*K:=by positivity
  change 0≤(((rootP a K:ℂ)/(8*(a:ℂ)))*(K:ℂ)).re
  exact_mod_cast H.le

theorem actual_hot_negative_special_diffusive_limit {ι:Type*} {l:Filter ι}
    [l.IsCountablyGenerated] {a:ℝ} (ha:0<a) (hot:a<3) {K:ι→ℝ}
    (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)):
    Tendsto (fun i=>(K i:ℂ)*trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i)
      (negativeSpecialFrequency a (K i))) l
      (𝓝 (limitingIncoherentPolar a (specialScale a:ℂ))) :=by
  let s:=fun i=>negativeSpecialFrequency a (K i)
  have R:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    simpa only [Function.comp_def,rootP_zero ha.le] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp KL)
  have B:(c0 a:ℂ)/(8*(a:ℂ))=(specialScale a:ℂ):=by unfold specialScale;push_cast;rfl
  have U:=R.div_const (8*(a:ℂ))
  rw [B] at U
  have E:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 (specialScale a:ℂ)):=
    U.congr' (Eventually.of_forall (fun i=>(negative_special_ratio ha (Kpos i)).symm))
  have C:Tendsto (fun i=>(K i:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp KL
  have V:Tendsto s l (𝓝 0):=by
    have W:=E.mul C
    simp only [mul_zero] at W
    exact W.congr' (Eventually.of_forall (fun i=>div_mul_cancel₀ _ (ofReal_ne_zero.mpr (Kpos i).ne')))
  have T:=actual_hot_incoherent_diffusion_all_ratios ha hot Kpos KL V
    (Eventually.of_forall (fun i=>negative_special_causal ha (Kpos i))) E
    (show (specialScale a:ℂ)∈closedRight from by
      change 0≤(specialScale a:ℂ).re
      simpa only [ofReal_re] using (specialScale_pos ha).le)
  exact T

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
