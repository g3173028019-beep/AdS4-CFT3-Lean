import AdS4CFT3.TwistedABJMActualSplitPhysicalCellLiminf
import AdS4CFT3.TwistedABJMActualSplitContinuumDualLower
/-! # Uniform cell dual lower ingredients

The sharp mass coefficient of the positive microscopic kernel
is uniform over the cell's population fraction in [0,1].
No weak convergence or given continuum density is required.
-/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Set Finset MeasureTheory
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.FlavorCertificate

theorem actual_split_physical_cell_uniform_lower
    {a b α:ℝ}(P:actualSplitNaturalParameters a b)(A:α∈actualSplitAllowedAngles a b)
    {l u η:ℝ}(LU:l<u)(E:0<η):
    ∀ᶠ n:ℕ in atTop,∀(x:Fin (n+1)→ℝ)(J:Finset (Fin (n+1))),
      (∀i∈J,x i∈Set.Icc (Real.sqrt ((n+1:ℕ):ℝ)*l) (Real.sqrt ((n+1:ℕ):ℝ)*u))→
      ((J.card:ℝ)/((n+1:ℕ):ℝ))^2*(bethePoly (actualSplitCenteredCharges a b) α/(2*Real.pi))/(u-l)≤
      (∑i∈J,∑j∈J,actualSplitPhysicalKernel a b α (x i-x j))/
        (((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ))+η:=by
  let M(H:ℝ):ℝ:=∫h in (0:ℝ)..H,h^2*actualSplitPhysicalSlopeWeight a b α h
  let C:=bethePoly (actualSplitCenteredCharges a b) α/(2*Real.pi)/(u-l)
  have w0:0<u-l:=sub_pos.mpr LU
  have L:Tendsto (fun H=>M H/(u-l)) atTop (𝓝 C):=
    (actual_split_physical_triangle_mass_limit P A).div_const _
  obtain ⟨H,H0,Y⟩:=((eventually_ge_atTop (0:ℝ)).and
    (L.eventually (Ioi_mem_nhds (show C-η<C by linarith)))).exists
  have N:Tendsto (fun n:ℕ=>((n+1:ℕ):ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have T:Tendsto (fun n:ℕ=>Real.sqrt ((n+1:ℕ):ℝ)) atTop atTop:=Real.tendsto_sqrt_atTop.comp N
  have Z:Tendsto (fun n:ℕ=>u-l+H/Real.sqrt ((n+1:ℕ):ℝ)) atTop (𝓝 (u-l)):=by
    simpa only [add_zero] using (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop T))
  have D:Tendsto (fun n:ℕ=>M H/(u-l+H/Real.sqrt ((n+1:ℕ):ℝ))) atTop (𝓝 (M H/(u-l))):=
    tendsto_const_nhds.div Z w0.ne'
  filter_upwards [D.eventually (Ioi_mem_nhds Y)] with n hn x J X
  let p:ℝ:=(J.card:ℝ)/((n+1:ℕ):ℝ)
  have n0:0<((n+1:ℕ):ℝ):=by positivity
  have p1:p≤1:=(div_le_one n0).mpr (by
    exact_mod_cast (show J.card≤n+1 by simpa using Finset.card_le_univ J))
  have p0:0≤p:=by unfold p;positivity
  have p2:p^2≤1:=by nlinarith
  have U:=actual_split_physical_cell_scaled_lower (Nat.succ_pos n) x J P A LU H0 X
  change p^2*(M H/(u-l+H/Real.sqrt ((n+1:ℕ):ℝ)))≤_ at U
  have hn':C-η≤M H/(u-l+H/Real.sqrt ((n+1:ℕ):ℝ)):=hn.le
  have Q:=mul_le_mul_of_nonneg_left hn' (sq_nonneg p)
  have R:=mul_le_mul_of_nonneg_right p2 E.le
  change p^2*(bethePoly (actualSplitCenteredCharges a b) α/(2*Real.pi))/(u-l)≤_
  have F:p^2*(bethePoly (actualSplitCenteredCharges a b) α/(2*Real.pi))/(u-l)=p^2*C:=by unfold C;ring
  rw [F]
  nlinarith [Q,R,U]

theorem actual_split_continuum_trim_exterior_price{D:Charges}(H:D.positive)(Bal:D.sum=2*Real.pi)
    {k:ℝ}(K:0<k){ε:ℝ}(E:ε∈Set.Icc 0 1){t:ℝ}(V:actualSplitUncenteredRho D k t=0):
    (1-ε)*actualSplitContinuumDualPrice D k≤
      -(k/(2*Real.pi))*t*((1-ε)*actualSplitUncenteredVoltage D k t):=by
  let κ:=Real.sqrt k
  let u:=-κ*t
  let r:=rho D (price D) u
  let v:=phase D (price D) u
  have K0:0<κ:=Real.sqrt_pos.mpr K
  have Q:κ^2=k:=Real.sq_sqrt K.le
  change κ*r=0 at V
  have R:r=0:=(mul_eq_zero.mp V).resolve_left K0.ne'
  have A:= (site_kkt H (price_pos H) u).price
  change price D≤u*v+2*P D v*r at A
  rw [R,mul_zero,add_zero] at A
  have F:=mul_le_mul_of_nonneg_left A (show 0≤(1-ε)*κ/(2*Real.pi) from div_nonneg (mul_nonneg (sub_nonneg.mpr E.2) K0.le) (by positivity))
  unfold actualSplitContinuumDualPrice actualSplitUncenteredVoltage
  change (1-ε)*(κ*price D/(2*Real.pi))≤-(k/(2*Real.pi))*t*((1-ε)*v)
  rw [←Q]
  have T:(1-ε)*(κ*price D/(2*Real.pi))=(1-ε)*κ/(2*Real.pi)*price D:=by ring
  rw [T]
  have Z: -(κ^2/(2*Real.pi))*t*((1-ε)*v)=(1-ε)*κ/(2*Real.pi)*(u*v):=by unfold u;ring
  rw [Z]
  exact F

theorem actual_split_continuum_dual_penalty_nonneg{D:Charges}(H:D.positive)(O:D.ordered)
    (Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k)(t:ℝ):0≤actualSplitContinuumDualPenalty D k t:=
  mul_nonneg (div_nonneg (actual_split_bethe_poly_nonneg H O Bal
    (actual_split_uncentered_profile_angle H K t).2) (by positivity)) (sq_nonneg _)

theorem actual_split_dual_cell_sample(f:ℝ→ℝ)(I:Integrable f){u w η:ℝ}
    (w0:0<w)(E:0<η):
    ∃t∈Set.Ico u (u+w),w*f t≤(∫s in Set.Ico u (u+w),f s)+η:=by
  let U:=Set.Ico u (u+w)
  let m:=∫s in U,f s
  by_contra! X
  let c:ℝ:=(m+η)/w
  have F:∀t∈U,c≤f t:=by
    intro t ht
    exact (div_le_iff₀ w0).mpr (by linarith [X t ht])
  have J:IntegrableOn (fun _:ℝ=>c) U:=integrableOn_const (hs:=measure_Ico_lt_top.ne)
  have Q: (∫t in U,c)≤∫t in U,f t:=setIntegral_mono_on J I.integrableOn measurableSet_Ico F
  rw [setIntegral_const,show volume.real U=max w 0 by simp [U,Real.volume_real_Ico],
    max_eq_left w0.le,smul_eq_mul] at Q
  change w*c≤m at Q
  have H:w*c=m+η:=by unfold c;field_simp [w0.ne']
  linarith

#print axioms actual_split_physical_cell_uniform_lower
#print axioms actual_split_continuum_trim_exterior_price
#print axioms actual_split_dual_cell_sample
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
