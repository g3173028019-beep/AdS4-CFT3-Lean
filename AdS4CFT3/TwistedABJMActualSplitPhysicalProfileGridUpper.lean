import AdS4CFT3.TwistedABJMActualSplitPhysicalProfileGrid
import AdS4CFT3.TwistedABJMActualSplitPhysicalCoarseUniformity
/-! # Exact profile probability grid bounds all possible actual coarse marks

The genuine uncentered continuum profile supplies target cell
masses. For every possible strict physical coarse angle list,
the exact physical coarse recovery sum is bounded by the true
uncentered continuum minimax value plus width CS error and the
explicit guard shrink correction bounded using the continuum
density-square integral. No actual mark regularity assumption
enters the upper comparison.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset MeasureTheory
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges

theorem actual_split_physical_profile_grid_upper(k:ℕ)(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    {M:ℕ}(hm:0<M)(α:Fin M→ℝ)
    (OK:∀c,α c∈actualSplitAllowedAngles (actualSplitLowerAngle θ) (actualSplitUpperAngle θ))
    {γ:ℝ}(γ0:0≤γ)(γ1:γ<1):
    let D:=actualSplitOrderedCharges θ
    let w:=actualSplitRawGridStep D (k:ℝ) M
    (∑c:Fin M,actualSplitPhysicalCoarseCellValue k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ) ((1-γ)*w)
      (actualSplitRawGridMass D (k:ℝ) c) (actualSplitRawGridBase D (k:ℝ) c) (α c))≤
      Real.sqrt (2*(k:ℝ)*D.prod)/(3*Real.pi)+(k:ℝ)*w/2+
        (γ/(1-γ))*16*(∫t:ℝ,(actualSplitUncenteredRho D (k:ℝ) t)^2):=by
  dsimp only
  let D:=actualSplitOrderedCharges θ
  let w:=actualSplitRawGridStep D (k:ℝ) M
  let u(c:Fin M):ℝ:=actualSplitRawGridBase D (k:ℝ) c
  let p(c:Fin M):ℝ:=actualSplitRawGridMass D (k:ℝ) c
  let U(c:Fin M):Set ℝ:=actualSplitRawGridCell D (k:ℝ) c
  let r:=actualSplitUncenteredRho D (k:ℝ)
  let v:=actualSplitUncenteredVoltage D (k:ℝ)
  let A:=actualSplitLowerAngle θ
  let B:=actualSplitUpperAngle θ
  let d:=actualSplitAngleCenter θ
  have k0:0<(k:ℝ):=by exact_mod_cast hk
  obtain ⟨H,O,Sum⟩:=actual_split_ordered_charges θ P Bal
  have Params:=actual_split_centered_parameters θ P Bal
  have w0:0<w:=actual_split_raw_grid_step_pos H O k0 hm
  have Mass:∑c:Fin M,p c=1:=actual_split_raw_grid_mass_total H O k0 hm
  have Square:Integrable (fun t=>r t^2):=actual_split_uncentered_profile_rho_sq_integrable H O k0
  have RI:Integrable r:=actual_split_uncentered_rho_integrable H O k0
  have SI:Integrable (fun t=>actualSplitContinuumLocal D (k:ℝ) t (r t) (v t)):=
    actual_split_uncentered_profile_integrable H O Sum k0
  have SumLoss:(∑c:Fin M,∫t in U c,actualSplitContinuumLocal D (k:ℝ) t (r t) (v t))=
      Real.sqrt (2*(k:ℝ)*D.prod)/(3*Real.pi):=by
    rw [actual_split_raw_grid_integral_partition H O k0 hm _ SI
      (fun t T=>by change r t=0 at T;unfold actualSplitContinuumLocal;rw [T];ring)]
    exact actual_split_uncentered_profile_value H O Sum k0
  have SqSum:(∑c:Fin M,∫t in U c,(r t)^2)=∫t:ℝ,(r t)^2:=
    actual_split_raw_grid_integral_partition H O k0 hm _ Square (fun t T=>by change r t=0 at T;rw [T,zero_pow (by decide:2≠0)])
  have Cauch:(∑c:Fin M,(p c)^2/w)≤∫t:ℝ,(r t)^2:=by
    rw [←SqSum]
    exact Finset.sum_le_sum fun c _=>actual_split_physical_cauchy_interval (u:=u c) w0 RI Square
  have Q:∀c:Fin M,d+α c∈Set.Icc (-D.c) D.a:=by
    intro c
    obtain ⟨C1,C2,C3,C4⟩:=actual_split_physical_charge_center θ Bal
    change _≤_∧_≤_
    exact ⟨by linarith [(OK c).1,C3],by linarith [(OK c).2,C1]⟩
  have Vmax:max D.c D.a≤Real.pi:=by
    unfold D actualSplitOrderedCharges
    dsimp
    exact max_le (min_le_left _ _ |>.trans (P 2).2.le) (min_le_left _ _ |>.trans (P 0).2.le)
  have F(c:Fin M):actualSplitPhysicalCoarseCellValue k A B d w (p c) (u c) (α c)≤
      (∫t in U c,actualSplitContinuumLocal D (k:ℝ) t (r t) (v t))+(k:ℝ)*w/2*(p c):=by
    have E:=actual_split_physical_profile_cell_upper H O Sum k0 (u:=u c) w0 (Q c)
    change (p c)^2/w*(bethePoly D (d+α c)/(2*Real.pi))-
      (k:ℝ)/(2*Real.pi)*u c*p c*(d+α c)≤_ at E
    rw [show bethePoly D (d+α c)=bethePoly (actualSplitCenteredCharges A B) (α c) from
      actual_split_centered_bethe_polynomial θ Bal (α c)] at E
    have p0:0≤p c:=actual_split_raw_grid_mass_nonneg H k0 c
    have Y:(k:ℝ)*w*max D.c D.a/(2*Real.pi)*(p c)≤(k:ℝ)*w/2*(p c):=by
      have T:=mul_le_mul_of_nonneg_left Vmax (show 0≤(k:ℝ)*w/(2*Real.pi)*p c by positivity)
      convert T using 1 <;>field_simp [Real.pi_ne_zero] <;>ring
    exact E.trans (add_le_add le_rfl Y)
  have G(c:Fin M):actualSplitPhysicalCoarseCellValue k A B d ((1-γ)*w) (p c) (u c) (α c)≤
      (∫t in U c,actualSplitContinuumLocal D (k:ℝ) t (r t) (v t))+(k:ℝ)*w/2*(p c)+
      γ/(1-γ)*16*((p c)^2/w):=
    (actual_split_physical_guard_mass_cost k Params.1 (OK c) w0 γ0 γ1).trans (add_le_add (F c) le_rfl)
  have E:=Finset.sum_le_sum (s:=(univ:Finset (Fin M))) (fun c _=>G c)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,SumLoss,Mass,mul_one] at E
  have UZ:=mul_le_mul_of_nonneg_left Cauch (show 0≤γ/(1-γ)*16 by positivity)
  exact E.trans (add_le_add le_rfl UZ)

#print axioms actual_split_physical_profile_grid_upper
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
