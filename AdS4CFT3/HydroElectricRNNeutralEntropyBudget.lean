import AdS4CFT3.HydroElectricRNNeutralViscousFront

/-!
# Total neutral shock entropy from a finite, resolved physical profile

Positivity and finite flux limits establish ordinary integrability; it
is not introduced as a regularity assumption. Both tails are treated
separately, without incorrectly imposing reflection symmetry on a
finite-amplitude relativistic front in Cartesian coordinates.
-/
noncomputable section
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady

theorem full_entropy_budget {S G : ℝ→ℝ} {l r : ℝ} (der : ∀x,HasDerivAt S (G x) x)
    (nn : ∀x,0≤G x) (left : Tendsto S atBot (𝓝 l)) (right : Tendsto S atTop (𝓝 r)) :
    Integrable G ∧ (∫x:ℝ,G x)=r-l := by
  have pos:IntegrableOn G (Ioi (0:ℝ)) := integrableOn_Ioi_deriv_of_nonneg' (fun x _=>der x) (fun x _=>nn x) right
  have neg:IntegrableOn (fun x:ℝ=>G (-x)) (Ioi (0:ℝ)) := by
    apply integrableOn_Ioi_deriv_of_nonneg' (g:=fun x:ℝ=>-S (-x)) _ (fun x _=>nn (-x))
      ((left.comp tendsto_neg_atTop_atBot).neg)
    intro x _; apply (((der (-x)).comp x (hasDerivAt_neg' x)).neg).congr_deriv; ring
  have neg':IntegrableOn G (Iio (0:ℝ)) := by
    have j:=(MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg (volume:Measure ℝ))
      (Homeomorph.neg ℝ).measurableEmbedding (f:=fun x:ℝ=>G (-x))).2 neg
    simpa [Function.comp_def] using j
  have all:Integrable G := by
    rw [←integrableOn_univ,←Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
    exact ⟨(integrableOn_Iic_iff_integrableOn_Iio (f:=G)).mpr neg',pos⟩
  exact ⟨all,integral_of_hasDerivAt_of_tendsto der all left right⟩

namespace Neutral

def dissipated (A B : ℝ) (v : ℝ→ℝ) (x : ℝ) :=
  βOf (pressureAt A B (v x))*stressAt A B (v x)^2/ηOf (pressureAt A B (v x))

theorem entropy_continuous_at {A B z : ℝ} (zp : 0<z) (zl : z<1) (pp : 0<pressureAt A B z) :
    ContinuousAt (reservoirEntropy A B) z := by
  have c:= (pressure_slope (A:=A) (B:=B) zp.ne').continuousAt
  have s:ContinuousAt (σOf ∘ pressureAt A B) z := continuousAt_const.mul (c.rpow_const (Or.inl pp.ne'))
  exact s.mul (drift_deriv zp zl).continuousAt

/-- For nonzero-strength classical neutral brane shocks, the ordinary
integral is positive and equals the exact ideal entropy-flux jump of
the two reservoirs, even at finite amplitude. -/
theorem finite_jump_budget {A B L R : ℝ} {v : ℝ→ℝ} (ap : 0<A) (rp : 0<R) (rl : R<L) (lp : L<1)
    (l : stressAt A B L=0) (V : IsStressFront A B L R (ηOf ∘ pressureAt A B) v) :
    Integrable (dissipated A B v) ∧ (∫x:ℝ,dissipated A B v x)=reservoirEntropy A B R-reservoirEntropy A B L ∧
      0<reservoirEntropy A B R-reservoirEntropy A B L := by
  have p:=pressure_positive_closed ap rp rl lp l
  have pv (x:ℝ):0<pressureAt A B (v x) := p _ (Ioo_subset_Icc_self (V.interior x))
  have h (x:ℝ):0<dissipated A B v x := div_pos (mul_pos (beta_pos (pv x)) (sq_pos_of_ne_zero (V.compressive x).ne)) (eta_pos (pv x))
  have E:=full_entropy_budget (fun x=>neutral_entropy_derivative V rp lp pv x) (fun x=>(h x).le)
    ((entropy_continuous_at (rp.trans rl) lp (p L ⟨rl.le,le_rfl⟩)).tendsto.comp V.left)
    ((entropy_continuous_at rp (rl.trans lp) (p R ⟨le_rfl,rl.le⟩)).tendsto.comp V.right)
  refine ⟨E.1,E.2,?_⟩; rw [←E.2]
  exact (integral_pos_iff_support_of_nonneg (fun x=>(h x).le) E.1).mpr (by
    have : Function.support (dissipated A B v)=univ := Set.eq_univ_of_forall fun x=>(h x).ne'
    rw [this]; simp)

end Neutral
end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady
