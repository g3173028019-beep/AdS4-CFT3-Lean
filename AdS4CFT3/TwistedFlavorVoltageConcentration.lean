import AdS4CFT3.TwistedFlavorNearProbes
import AdS4CFT3.TwistedFlavorMarkLocal
/-! # True voltage concentration across the entire three-piece radial profile
An arbitrary fixed deviation has vanishing number fraction in every fixed
radial compact interval. The strict Jensen gap includes the wall itself. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology
def voltage {N:ℕ}(η:ℝ)(w:Point N)(i:Fin N):ℝ:=η-2*apart w i
def offProfile {N:ℕ}(D:Charges)(k η a b e:ℝ)(w:Point N):Finset (Fin N):=
  univ.filter (fun i=>position w i∈Set.Icc a b ∧ e≤|voltage η w i-phaseLevel D k (position w i)|)
theorem off_subset {N:ℕ}{D:Charges}{k η a b e:ℝ}{w:Point N}{v:Fin N→ℝ}
    (near:∀i,|v i-phaseLevel D k (position w i)|≤e/2):offProfile D k η a b e w⊆badMarks a b (e/4) w v η:=by
  intro i hi;obtain ⟨hc,far⟩:=(mem_filter.mp hi).2;apply mem_filter.mpr;refine ⟨mem_univ _,hc,?_⟩
  have d:=abs_sub_le (voltage η w i) (v i) (phaseLevel D k (position w i))
  have eq:voltage η w i-v i= -2*(apart w i-testAng η v i):=by unfold voltage testAng;ring
  rw [eq,abs_mul,show |(-2:ℝ)|=2 by norm_num] at d;linarith only [d,far,near i]
theorem true_voltage_in_measure {k:ℕ}(hk:0<k){p:Region}{η:ℝ}(h:Independent.allowed p η)(w:∀N,Point N)
    (S:∀N,Baryonic.State p (levelTime k hk) η (w N)){a b:ℝ}(ab:a≤b){e:ℝ}(ep:0<e):
    Tendsto (fun N=>((offProfile (sortedD p η) k η a b e (w N)).card:ℝ)/(N:ℝ)) atTop (𝓝 0):=by
  let D:=sortedD p η
  obtain ⟨d,dp,U⟩:=uniform_jensen p (show 0<2*(e/4) by linarith)
  let C:=b-a+3;have cp:0<C:=by dsimp [C];linarith
  apply Metric.tendsto_nhds.mpr;intro τ tp
  let γ:=d*(τ/2)^2/C;have gp:0<γ:=div_pos (mul_pos dp (sq_pos_of_pos (by linarith))) cp
  have eq:C*γ=d*(τ/2)^2:=by unfold γ;field_simp
  filter_upwards [eventually_gt_atTop (0:ℕ),near_probes hk h (show 0<e/2 by linarith) gp] with N hn Z
  obtain ⟨v,B,near,loss⟩:=Z _ (S N)
  let bad:=((badMarks a b (e/4) (w N) v η).card:ℝ)/(N:ℝ)
  have raw:=mark_count_budget hk hn ab dp U (S N) B
  have ub:d*bad^2≤d*(τ/2)^2:=by apply raw.trans;change C*_≤_;rw [←eq];exact mul_le_mul_of_nonneg_left loss cp.le
  have sq:bad^2≤(τ/2)^2:=(mul_le_mul_iff_right₀ dp).mp ub
  have side:bad≤τ/2:=by have f:=sq_le_sq.mp sq;exact (le_abs_self _).trans (f.trans_eq (abs_of_nonneg (by linarith)))
  have card:((offProfile D k η a b e (w N)).card:ℝ)≤((badMarks a b (e/4) (w N) v η).card:ℝ):=by exact_mod_cast Finset.card_le_card (off_subset (η:=η) (a:=a) (b:=b) near)
  have z:=div_le_div_of_nonneg_right card (Nat.cast_nonneg N)
  change _≤bad at z
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  change ((offProfile D k η a b e (w N)).card:ℝ)/N<τ;linarith only [z,side,tp]
#print axioms true_voltage_in_measure
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
