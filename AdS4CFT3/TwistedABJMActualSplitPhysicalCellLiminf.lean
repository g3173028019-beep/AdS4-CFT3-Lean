import AdS4CFT3.TwistedABJMActualSplitPhysicalTriangleMass
/-! # Sharp microscopic local-energy liminf at the actual cubic mass

For any particles in a macroscopic physical cell [sqrt N*l,
sqrt N*u] and any fixed natural test angle alpha inside the
physical split strip, the true kernel pair energy divided by
N sqrt N is at least the square of the occupied fraction
times the finite physical slope mass divided by
(u-l+H/sqrt N). First N tends to infinity, then the finite
cutoff H tends to infinity. This yields the exact local
Bernoulli kernel coefficient for arbitrary microscopic lists
whose cell fraction converges, without assuming local spacing
or replacing the true kernel by a discretized continuum input.
-/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set Filter intervalIntegral MeasureTheory
open AdS4CFT3.Twisted
variable {a b α:ℝ}

theorem actual_split_physical_cell_scaled_lower{N:ℕ}(hN:0<N)
    (x:Fin N→ℝ)(J:Finset (Fin N))(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b){l u H:ℝ}(LU:l<u)(H0:0≤H)
    (X:∀i∈J,x i∈Set.Icc (Real.sqrt (N:ℝ)*l) (Real.sqrt (N:ℝ)*u)):
    ((J.card:ℝ)/(N:ℝ))^2*
      ((∫h in (0:ℝ)..H,h^2*actualSplitPhysicalSlopeWeight a b α h)/(u-l+H/Real.sqrt (N:ℝ)))≤
      (∑i∈J,∑j∈J,actualSplitPhysicalKernel a b α (x i-x j))/((N:ℝ)*Real.sqrt (N:ℝ)):=by
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have s0:=Real.sqrt_pos.mpr n0
  have s2:=Real.sq_sqrt n0.le
  let L:=Real.sqrt (N:ℝ)*u-Real.sqrt (N:ℝ)*l
  let w:=actualSplitPhysicalSlopeWeight a b α
  have L0:0<L:=sub_pos.mpr (mul_lt_mul_of_pos_left LU s0)
  have C:=actual_split_physical_slope_weight_cont P A
  have Q:=actual_split_physical_cell_lower J x P A (mul_lt_mul_of_pos_left LU s0) H0 X
  change (J.card:ℝ)^2*(∫h in (0:ℝ)..H,h^2/(L+h)*w h)≤_ at Q
  have c1:0<L+H:=by linarith
  have B:(∫h in (0:ℝ)..H,h^2*w h)/(L+H)≤∫h in (0:ℝ)..H,h^2/(L+h)*w h:=by
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_mono_on H0 (((continuous_id.pow 2).mul C).intervalIntegrable _ _ |>.div_const _)
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul _ C.continuousOn
      apply ContinuousOn.div (continuous_id.pow 2).continuousOn (continuous_const.add continuous_id).continuousOn
      intro h hh
      rw [Set.uIcc_of_le H0] at hh
      change L+h≠0
      exact ne_of_gt (by linarith [hh.1])
    · intro h hh
      have hw:0≤w h:=(actual_split_physical_slope_weight_pos P A h).le
      have Hh:0<L+h:=by linarith [hh.1]
      have E:=div_le_div_of_nonneg_left (sq_nonneg h) Hh (show L+h≤L+H by linarith [hh.2])
      change (h^2*w h)/(L+H)≤h^2/(L+h)*w h
      convert mul_le_mul_of_nonneg_right E hw using 1 <;> ring
  have E:= (mul_le_mul_of_nonneg_left B (sq_nonneg (J.card:ℝ))).trans Q
  have denom:0<u-l+H/Real.sqrt (N:ℝ):=add_pos_of_pos_of_nonneg (sub_pos.mpr LU) (div_nonneg H0 s0.le)
  rw [le_div_iff₀ (by positivity)]
  have N2:(N:ℝ)=Real.sqrt (N:ℝ)*Real.sqrt (N:ℝ):= by rw [←pow_two,s2]
  have ID:Real.sqrt (N:ℝ)*(u-l+H/Real.sqrt (N:ℝ))=L+H:=by
    unfold L
    field_simp [s0.ne'] <;> ring
  have R:((J.card:ℝ)/(N:ℝ))^2*((∫h in (0:ℝ)..H,h^2*w h)/(u-l+H/Real.sqrt (N:ℝ)))*
      ((N:ℝ)*Real.sqrt (N:ℝ))=(J.card:ℝ)^2*((∫h in (0:ℝ)..H,h^2*w h)/(L+H)):=by
    rw [←ID]
    field_simp [n0.ne',s0.ne',denom.ne']
    -- replace only the explicit square-root product by N
    ring_nf
    rw [s2]
    <;> ring
  change ((J.card:ℝ)/(N:ℝ))^2*((∫h in (0:ℝ)..H,h^2*w h)/(u-l+H/Real.sqrt (N:ℝ)))*
      ((N:ℝ)*Real.sqrt (N:ℝ))≤_
  rw [R]
  exact E

theorem actual_split_physical_local_liminf
    (r:ℕ→ℕ)(rpos:∀n,0<r n)(rt:Tendsto r atTop atTop)
    (x:(n:ℕ)→Fin (r n)→ℝ)(J:(n:ℕ)→Finset (Fin (r n)))
    (P:actualSplitNaturalParameters a b)(A:α∈actualSplitAllowedAngles a b)
    {l u p:ℝ}(LU:l<u)
    (X:∀n,∀i∈J n,x n i∈Set.Icc (Real.sqrt (r n:ℝ)*l) (Real.sqrt (r n:ℝ)*u))
    (F:Tendsto (fun n=>((J n).card:ℝ)/(r n:ℝ)) atTop (𝓝 p))
    {q:ℝ}(Q:q<p^2/(u-l)*(bethePoly (actualSplitCenteredCharges a b) α/(2*Real.pi))):
    ∀ᶠ n:ℕ in atTop,q≤
      (∑i∈J n,∑j∈J n,actualSplitPhysicalKernel a b α (x n i-x n j))/
        ((r n:ℝ)*Real.sqrt (r n:ℝ)):=by
  let M(H:ℝ):ℝ:=∫h in (0:ℝ)..H,h^2*actualSplitPhysicalSlopeWeight a b α h
  have L:Tendsto (fun H=>p^2/(u-l)*M H) atTop
      (𝓝 (p^2/(u-l)*(bethePoly (actualSplitCenteredCharges a b) α/(2*Real.pi)))):=
    (actual_split_physical_triangle_mass_limit P A).const_mul _
  obtain ⟨H,H0,Y⟩:=((eventually_ge_atTop (0:ℝ)).and (L.eventually (Ioi_mem_nhds Q))).exists
  have T:Tendsto (fun n=>Real.sqrt (r n:ℝ)) atTop atTop:=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp rt)
  have Z:Tendsto (fun n=>u-l+H/Real.sqrt (r n:ℝ)) atTop (𝓝 (u-l)):=by
    simpa only [add_zero] using (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop T))
  have D:Tendsto (fun n=>(((J n).card:ℝ)/(r n:ℝ))^2*
      (M H/(u-l+H/Real.sqrt (r n:ℝ)))) atTop (𝓝 (p^2*(M H/(u-l)))):=
    (F.pow 2).mul (tendsto_const_nhds.div Z (sub_ne_zero.mpr LU.ne'))
  have Y':q<p^2*(M H/(u-l)):=by
    convert Y using 1 <;>ring
  filter_upwards [D.eventually (Ioi_mem_nhds Y')] with n hn
  exact hn.le.trans (actual_split_physical_cell_scaled_lower (rpos n) (x n) (J n) P A LU H0 (X n))


#print axioms actual_split_physical_local_liminf
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
