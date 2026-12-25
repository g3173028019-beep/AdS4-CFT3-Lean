import AdS4CFT3.ContactFourthLimit
import AdS4CFT3.ProtectedOPE

/-! # Leading protected OPE data and actual localized four-point factorization
The Gaussian ratio is proved from finite-rank integrals. The translation to
microscopic OPEs uses precisely the explicit integrated Ward/crossing bridge. -/
noncomputable section
namespace AdS4CFT3.MassGas.Protected
open AdS4CFT3.MassGas Centered Spectral Real MeasureTheory Filter
open scoped Topology
lemma mass2_limit {k:ℕ} (hk:0<k) :
    Tendsto (fun n:ℕ=>moment k n 2/Tilt.size n) atTop (𝓝 (4*Tilt.rate k)) := by
  apply ((hessian_limit hk).const_mul 4).congr;intro n;rw [hessian_pair hk,←Mirror.centered_pair_identity hk];ring
lemma mass2_grows {k:ℕ} (hk:0<k) : Tendsto (fun n:ℕ=>moment k n 2) atTop atTop := by
  have hR:0<4*Tilt.rate k:=by unfold Tilt.rate;positivity
  apply (size_atTop.atTop_mul_pos hR (mass2_limit hk)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn;change Tilt.size n*(moment k n 2/Tilt.size n)=moment k n 2;field_simp [(size_pos hn).ne']

theorem disconnected_ope {k:ℕ} (hk:0<k) {s b c:ℕ→ℝ}
    (h:∀n,0<n→Bridge (normPartition k n) (s n) (b n) (c n)) :
    Tendsto s atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 (16/3)) ∧ Tendsto c atTop (𝓝 (32/3)) := by
  have hs : ∀ᶠ n:ℕ in atTop,s n=16*π^2/moment k n 2 ∧
    b n=16/9*(4*π^2/moment k n 2+moment k n 4/(moment k n 2)^2) ∧
    c n=16*(-1-16*π^2/(9*moment k n 2)+5/9*(moment k n 4/(moment k n 2)^2)) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn;exact (gas_moments hk hn ..).mp (h n hn)
  have A:=tendsto_const_nhds (x:=16*π^2) |>.div_atTop (mass2_grows hk)
  have B:=tendsto_const_nhds (x:=4*π^2) |>.div_atTop (mass2_grows hk)
  have C:=tendsto_const_nhds (x:=16*π^2) |>.div_atTop ((mass2_grows hk).const_mul_atTop (show (0:ℝ)<9 by norm_num))
  refine ⟨A.congr' (hs.mono fun n hn=>hn.1.symm),?_,?_⟩
  · have H:=(B.add (kurtosis hk)).const_mul (16/9)
    norm_num at H;exact H.congr' (hs.mono fun n hn=>hn.2.1.symm)
  · have H:=(((tendsto_const_nhds (x:=(-1:ℝ))).sub C).add ((kurtosis hk).const_mul (5/9))).const_mul 16
    norm_num at H;exact H.congr' (hs.mono fun n hn=>hn.2.2.symm)

/-- The contribution of the protected stress multiplet itself has the precise
nonzero 1/N^(3/2) coefficient. -/
theorem stress_ope_leading {k:ℕ} (hk:0<k) {s b c:ℕ→ℝ}
    (h:∀n,0<n→Bridge (normPartition k n) (s n) (b n) (c n)) :
    Tendsto (fun n=>Tilt.size n*s n) atTop (𝓝 (12*π/sqrt (2*(k:ℝ)))) := by
  have hr:0<Tilt.rate k := by unfold Tilt.rate;positivity
  have H:=(tendsto_const_nhds (x:=16*π^2)).div (mass2_limit hk) (by positivity)
  have he:16*π^2/(4*Tilt.rate k)=12*π/sqrt (2*(k:ℝ)) := by unfold Tilt.rate;field_simp [pi_pos.ne'];ring
  rw [he] at H;apply H.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change 16*π^2/(moment k n 2/Tilt.size n)=Tilt.size n*s n
  rw [((gas_moments hk hn ..).mp (h n hn)).1];field_simp [(size_pos hn).ne',(second_positive hk hn).ne']

end AdS4CFT3.MassGas.Protected
