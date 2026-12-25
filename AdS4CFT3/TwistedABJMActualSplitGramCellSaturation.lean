import AdS4CFT3.TwistedABJMActualSplitGramMicroscopicExcess
import AdS4CFT3.TwistedABJMActualSplitUniformCellLower
/-! # Uniform microscopic cell variance bound at arbitrary large rank

The actual continuum cell lower bound is sharpened by a positive
microscopic variance integral. A finite slope mass cutoff can
approach its exact physical cubic mass with arbitrarily small
error, uniformly in the actual occupancy fraction. Hence the
cell kernel slack controls the full compact-window Gram excess,
including when the grid population changes with N.
-/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set Filter MeasureTheory intervalIntegral
open AdS4CFT3.Twisted
variable {a b α:ℝ}

def actualSplitScaledGramExcess{N:ℕ}(J:Finset (Fin N))(x:Fin N→ℝ)(w R:ℝ):ℝ:=
  (∫h in (0:ℝ)..R,actualSplitCellOverlapExcess J x (Real.sqrt (N:ℝ)*w) h)/
    ((N:ℝ)*Real.sqrt (N:ℝ))

theorem actual_split_scaled_gram_excess_nonneg{N:ℕ}(hN:0<N)
    (J:Finset (Fin N))(x:Fin N→ℝ){l u R:ℝ}(LU:l<u)(R0:0≤R)
    (X:∀i∈J,x i∈Set.Icc (Real.sqrt (N:ℝ)*l) (Real.sqrt (N:ℝ)*u)):
    0≤actualSplitScaledGramExcess J x (u-l) R:=by
  have r:0<(N:ℝ):=by exact_mod_cast hN
  have r0:=Real.sqrt_pos.mpr r
  unfold actualSplitScaledGramExcess
  apply div_nonneg _ (by positivity)
  apply intervalIntegral.integral_nonneg R0
  intro h hh
  have L:=actual_split_cell_overlap_excess_nonneg J x (mul_lt_mul_of_pos_left LU r0) hh.1 X
  rw [←mul_sub] at L
  exact L

theorem actual_split_scaled_gram_cell_lower{N:ℕ}(hN:0<N)
    (x:Fin N→ℝ)(J:Finset (Fin N))(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b)(AS:a<Real.pi/2)(BS:b<Real.pi/2)
    {l u R T:ℝ}(LU:l<u)(R0:0≤R)(RT:R≤T)
    (X:∀i∈J,x i∈Set.Icc (Real.sqrt (N:ℝ)*l) (Real.sqrt (N:ℝ)*u)):
    actualSplitUniformSlopeFloor a b*Real.exp (-R)*
      actualSplitScaledGramExcess J x (u-l) R+
      ((J.card:ℝ)/(N:ℝ))^2*
        ((∫h in (0:ℝ)..T,h^2*actualSplitPhysicalSlopeWeight a b α h)/(u-l+T/Real.sqrt (N:ℝ)))≤
      (∑i∈J,∑j∈J,actualSplitPhysicalKernel a b α (x i-x j))/((N:ℝ)*Real.sqrt (N:ℝ)):=by
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have s0:=Real.sqrt_pos.mpr n0
  have s2:=Real.sq_sqrt n0.le
  let L:=Real.sqrt (N:ℝ)*u-Real.sqrt (N:ℝ)*l
  let w:=actualSplitPhysicalSlopeWeight a b α
  have L0:0<L:=sub_pos.mpr (mul_lt_mul_of_pos_left LU s0)
  have C:=actual_split_physical_slope_weight_cont P A
  have T0:=R0.trans RT
  have Q:=actual_split_physical_cell_triangle_excess J x P A AS BS
    (mul_lt_mul_of_pos_left LU s0) R0 RT X
  change actualSplitUniformSlopeFloor a b*Real.exp (-R)*
    (∫h in (0:ℝ)..R,actualSplitCellOverlapExcess J x L h)+
      (J.card:ℝ)^2*(∫h in (0:ℝ)..T,h^2/(L+h)*w h)≤_ at Q
  have c1:0<L+T:=by linarith
  have B:(∫h in (0:ℝ)..T,h^2*w h)/(L+T)≤∫h in (0:ℝ)..T,h^2/(L+h)*w h:=by
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_mono_on T0 (((continuous_id.pow 2).mul C).intervalIntegrable _ _ |>.div_const _)
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul _ C.continuousOn
      apply ContinuousOn.div (continuous_id.pow 2).continuousOn (continuous_const.add continuous_id).continuousOn
      intro h hh
      rw [Set.uIcc_of_le T0] at hh
      change L+h≠0
      exact ne_of_gt (by linarith [hh.1])
    · intro h hh
      have hw:0≤w h:=(actual_split_physical_slope_weight_pos P A h).le
      have Hh:0<L+h:=by linarith [hh.1]
      have E:=div_le_div_of_nonneg_left (sq_nonneg h) Hh (show L+h≤L+T by linarith [hh.2])
      change (h^2*w h)/(L+T)≤h^2/(L+h)*w h
      convert mul_le_mul_of_nonneg_right E hw using 1 <;> ring
  have E:=mul_le_mul_of_nonneg_left B (sq_nonneg (J.card:ℝ))
  have denom:0<u-l+T/Real.sqrt (N:ℝ):=add_pos_of_pos_of_nonneg (sub_pos.mpr LU) (div_nonneg T0 s0.le)
  rw [le_div_iff₀ (by positivity)]
  have ID:Real.sqrt (N:ℝ)*(u-l+T/Real.sqrt (N:ℝ))=L+T:=by
    unfold L
    field_simp [s0.ne'] <;> ring
  have Rb:((J.card:ℝ)/(N:ℝ))^2*((∫h in (0:ℝ)..T,h^2*w h)/(u-l+T/Real.sqrt (N:ℝ)))*
      ((N:ℝ)*Real.sqrt (N:ℝ))=(J.card:ℝ)^2*((∫h in (0:ℝ)..T,h^2*w h)/(L+T)):=by
    rw [←ID]
    field_simp [n0.ne',s0.ne',denom.ne']
    ring_nf
    rw [s2]
    <;> ring
  have Z:Real.sqrt (N:ℝ)*(u-l)=L:=by unfold L;ring
  unfold actualSplitScaledGramExcess
  rw [Z,add_mul,Rb]
  have Jb:actualSplitUniformSlopeFloor a b*Real.exp (-R)*
      ((∫h in (0:ℝ)..R,actualSplitCellOverlapExcess J x L h)/((N:ℝ)*Real.sqrt (N:ℝ)))*
      ((N:ℝ)*Real.sqrt (N:ℝ))=actualSplitUniformSlopeFloor a b*Real.exp (-R)*
      (∫h in (0:ℝ)..R,actualSplitCellOverlapExcess J x L h):=by
    field_simp [n0.ne',s0.ne']
  rw [Jb]
  linarith only [E,Q]

theorem actual_split_physical_cell_gram_uniform_lower(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b)(AS:a<Real.pi/2)(BS:b<Real.pi/2)
    {l u R η:ℝ}(LU:l<u)(R0:0≤R)(E:0<η):
    ∀ᶠ n:ℕ in atTop,∀(x:Fin (n+1)→ℝ)(J:Finset (Fin (n+1))),
      (∀i∈J,x i∈Set.Icc (Real.sqrt ((n+1:ℕ):ℝ)*l) (Real.sqrt ((n+1:ℕ):ℝ)*u))→
      actualSplitUniformSlopeFloor a b*Real.exp (-R)*actualSplitScaledGramExcess J x (u-l) R+
        ((J.card:ℝ)/((n+1:ℕ):ℝ))^2*(bethePoly (actualSplitCenteredCharges a b) α/(2*Real.pi))/(u-l)≤
      (∑i∈J,∑j∈J,actualSplitPhysicalKernel a b α (x i-x j))/
        (((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ))+η:=by
  let M(H:ℝ):ℝ:=∫h in (0:ℝ)..H,h^2*actualSplitPhysicalSlopeWeight a b α h
  let C:=bethePoly (actualSplitCenteredCharges a b) α/(2*Real.pi)/(u-l)
  have w0:0<u-l:=sub_pos.mpr LU
  have L:Tendsto (fun H=>M H/(u-l)) atTop (𝓝 C):=
    (actual_split_physical_triangle_mass_limit P A).div_const _
  obtain ⟨T,TR,Y⟩:=((eventually_ge_atTop R).and
    (L.eventually (Ioi_mem_nhds (show C-η<C by linarith)))).exists
  have N:Tendsto (fun n:ℕ=>((n+1:ℕ):ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have F:Tendsto (fun n:ℕ=>Real.sqrt ((n+1:ℕ):ℝ)) atTop atTop:=Real.tendsto_sqrt_atTop.comp N
  have Z:Tendsto (fun n:ℕ=>u-l+T/Real.sqrt ((n+1:ℕ):ℝ)) atTop (𝓝 (u-l)):=by
    simpa only [add_zero] using (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop F))
  have D:Tendsto (fun n:ℕ=>M T/(u-l+T/Real.sqrt ((n+1:ℕ):ℝ))) atTop (𝓝 (M T/(u-l))):=
    tendsto_const_nhds.div Z w0.ne'
  filter_upwards [D.eventually (Ioi_mem_nhds Y)] with n hn x J X
  let p:ℝ:=(J.card:ℝ)/((n+1:ℕ):ℝ)
  have n0:0<((n+1:ℕ):ℝ):=by positivity
  have p1:p≤1:=(div_le_one n0).mpr (by
    exact_mod_cast (show J.card≤n+1 by simpa using Finset.card_le_univ J))
  have p0:0≤p:=by unfold p;positivity
  have p2:p^2≤1:=by nlinarith
  have U:=actual_split_scaled_gram_cell_lower (Nat.succ_pos n) x J P A AS BS LU R0 TR X
  change actualSplitUniformSlopeFloor a b*Real.exp (-R)*actualSplitScaledGramExcess J x (u-l) R+
    p^2*(M T/(u-l+T/Real.sqrt ((n+1:ℕ):ℝ)))≤_ at U
  have hn':C-η≤M T/(u-l+T/Real.sqrt ((n+1:ℕ):ℝ)):=hn.le
  have Q:=mul_le_mul_of_nonneg_left hn' (sq_nonneg p)
  have Rb:=mul_le_mul_of_nonneg_right p2 E.le
  change _+p^2*(bethePoly (actualSplitCenteredCharges a b) α/(2*Real.pi))/(u-l)≤_
  have F':p^2*(bethePoly (actualSplitCenteredCharges a b) α/(2*Real.pi))/(u-l)=p^2*C:=by unfold C;ring
  rw [F']
  nlinarith only [Q,Rb,U]

#print axioms actual_split_physical_cell_gram_uniform_lower
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
