import AdS4CFT3.TwistedFlavorSharpNeighborLaw
/-! # Signed test weights on physical microscopic shells
Finite-band force contains differences of chiral channels and cannot be
taken positive. The true sharp-ball result extends by linearity to these
signed tests with no assumed cancellation between colors.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def shellWeight {N:ℕ} (w:Point N) (f:ℝ→ℝ) (u v:ℝ) :=
  (∑i,∑j,if u < |rpart w i-rpart w j| ∧ |rpart w i-rpart w j|≤v then f (position w i) else 0)/sizeScale N

theorem shell_pair_form {N:ℕ} (w:Point N) (f:ℝ→ℝ) (u v:ℝ) :
    shellWeight w f u v=pairTest w f (fun s=>if u<s ∧ s≤v then 1 else 0) := by
  unfold shellWeight pairTest localPairForm sizeScale
  dsimp only [LinearMap.coe_mk,AddHom.coe_mk]
  congr 1;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  rw [negative_chart];split <;>simp

theorem shell_sub {N:ℕ} (w:Point N) (f g:ℝ→ℝ) (u v:ℝ) :
    shellWeight w (fun x=>f x-g x) u v=shellWeight w f u v-shellWeight w g u v := by
  unfold shellWeight;rw [←sub_div,←sum_sub_distrib]
  congr 1;apply sum_congr rfl;intro i _;rw [←sum_sub_distrib]
  apply sum_congr rfl;intro j _;split <;>simp

theorem actual_signed_shell {k:ℕ} (hk:0<k) {p:Region} {η u v:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (up:0<u) (uv:u≤v)
    (w:∀N,Point N) (S:∀N,Baryonic.State p (levelTime k hk) η (w N))
    {f:ℝ→ℝ} (fc:Continuous f) {B:ℝ} (fb:∀t,|f t|≤B) :
    Tendsto (fun N=>shellWeight (w N) f u v) atTop
      (𝓝 (2*(v-u)*weightedSquareProfile (sortedD p η) k f)) := by
  let D:=sortedD p η;let a:=fun t=>max (f t) 0;let b:=fun t=>max (-f t) 0
  have bp:0≤B:=(abs_nonneg _).trans (fb 0)
  have a0(t:ℝ):a t∈Set.Icc 0 B:=⟨le_max_right ..,max_le ((le_abs_self _).trans (fb t)) bp⟩
  have b0(t:ℝ):b t∈Set.Icc 0 B:=⟨le_max_right ..,max_le ((neg_le_abs _).trans (fb t)) bp⟩
  have ca:Continuous a:=fc.max continuous_const;have cb:Continuous b:=fc.neg.max continuous_const
  have la:=actual_physical_shell hk ha hb h up uv w S ca a0
  have lb:=actual_physical_shell hk ha hb h up uv w S cb b0
  simp_rw [←shell_pair_form] at la lb
  have id(x:ℝ):f x=a x-b x:=by
    dsimp [a,b];rcases le_total (f x) 0 with l|l
    · rw [max_eq_right l,max_eq_left (neg_nonneg.mpr l)];ring
    · rw [max_eq_left l,max_eq_right (neg_nonpos.mpr l)];ring
  have ei(N:ℕ):shellWeight (w N) a u v-shellWeight (w N) b u v=shellWeight (w N) f u v:=by
    rw [←shell_sub,←show (fun t=>f t)=(fun t=>a t-b t) from funext id]
  have H:=sorted_pos h;have ord:=sorted_order p η;have kp:0<(k:ℝ):=by exact_mod_cast hk
  have sig (F:ℝ→ℝ)(hb:∀x,F x∈Set.Icc 0 B)(cf:Continuous F):
      Integrable (fun t=>F t*rhoLevel D k t^2):=weighted_profile_integrable H ord kp cf
        (fun x=>by rw [abs_of_nonneg (hb x).1];exact (hb x).2)
  have data:weightedSquareProfile D k f=weightedSquareProfile D k a-weightedSquareProfile D k b:=by
    unfold weightedSquareProfile;rw [←integral_sub (sig a a0 ca) (sig b b0 cb)]
    apply integral_congr_ae;filter_upwards with x;rw [id x,sub_mul]
  have result := la.sub lb
  simp_rw [ei] at result
  change Tendsto _ atTop (𝓝 (2*(v-u)*weightedSquareProfile D k f))
  rw [data,mul_sub];exact result

#print axioms actual_signed_shell
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
