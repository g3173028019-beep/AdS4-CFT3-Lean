import AdS4CFT3.TwistedABJMActualTorusDeterminantArithmeticBound
import AdS4CFT3.TwistedABJMActualAllGenusSupportEntropy
/-! # Nonzero genuine torus Fourier channels have subleading log pressure

At genus one and zero magnetic twist the exact determinant moments
have integer-population coefficients in the level cyclotomic field.
The nonzero resultant lower bound and the original active population
upper bound control both signs of the logarithm by k log V. The
actual fixed-level spectrum entropy is O(N log N), so any eventually
nonzero determinant counting-torus Fourier channel has vanishing
log-modulus on the N^{3/2} scale. This arithmetic result is confined
to the counting torus; it does not bound the relative phase loss in
the physical higher-genus twisted index.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{τ a ζ:ℂ}{Y H:Flavors}

theorem actual_torus_det_arithmetic_log_bound(hk:0<k)(P:IsPrimitiveRoot ζ k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y){m d:ℕ}(hd:0<d)(R:IsPrimitiveRoot (ζ^m) d)
    (nonzero:actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
      actual_torus_zero_flux_balance ny B H a m≠0):
    |Real.log ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
      actual_torus_zero_flux_balance ny B H a m‖|≤
        (k:ℝ)*Real.log ((max 1 (actualActiveOrbitCard N k τ Y):ℕ):ℝ):=by
  let V:ℝ:=actualActiveOrbitCard N k τ Y
  let M:ℂ:=actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) 1 (fun _=>0)
    actual_torus_zero_flux_balance ny B H a m
  have mp:0<‖M‖:=norm_pos_iff.mpr nonzero
  have U:‖M‖≤V:=actual_torus_determinant_moment_norm_upper hk A ny B m
  have Vpos:0<V:=mp.trans_le U
  have Vnat:0<actualActiveOrbitCard N k τ Y:=by
    change (0:ℝ)<(actualActiveOrbitCard N k τ Y:ℝ) at Vpos
    exact_mod_cast Vpos
  have V1:1≤V:=by
    change (1:ℝ)≤(actualActiveOrbitCard N k τ Y:ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr Vnat.ne')
  have D:1≤‖M‖*V^k:=actual_torus_determinant_moment_arithmetic_lower hk P A ny B hd R nonzero
  have L:=Real.log_le_log (by norm_num:0<(1:ℝ)) D
  rw [Real.log_one,Real.log_mul mp.ne' (pow_ne_zero _ Vpos.ne'),Real.log_pow] at L
  have H1:=Real.log_le_log mp U
  have H2:Real.log V≤(k:ℝ)*Real.log V:=by
    have K:1≤(k:ℝ):=by exact_mod_cast hk
    nlinarith [Real.log_nonneg V1]
  rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr Vnat.ne')]
  change |Real.log ‖M‖|≤(k:ℝ)*Real.log V
  exact abs_le.mpr ⟨by linarith,H1.trans H2⟩

theorem actual_torus_nonzero_det_pressure_subleading
    {k:ℕ}(hk:0<k){ζ:ℂ}(P:IsPrimitiveRoot ζ k)
    (τ a:ℕ→ℂ)(Y H:ℕ→Flavors)(A:∀N,a N^k=τ N)
    (ny:∀N b,Y N b≠0)(B:∀N,balanced (Y N))
    {m d:ℕ}(hd:0<d)(R:IsPrimitiveRoot (ζ^m) d)
    (NZ:∀ᶠN:ℕ in atTop,actualDeterminantMoment (N:=N) (k:=k) (τ:=τ N) 1 (fun _=>0)
      actual_torus_zero_flux_balance (ny N) (B N) (H N) (a N) m≠0):
    Tendsto (fun N:ℕ=>Real.log ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ N)
      1 (fun _=>0) actual_torus_zero_flux_balance (ny N) (B N) (H N) (a N) m‖/
      ((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have L:=((actual_all_genus_active_entropy_subleading k τ Y ny B).const_mul (k:ℝ))
  simp only [mul_zero] at L
  apply squeeze_zero' (.of_forall (fun _=>abs_nonneg _)) _ L
  filter_upwards [NZ] with N nz
  rw [abs_div,abs_of_nonneg (by positivity :0≤(N:ℝ)*Real.sqrt N),←mul_div_assoc]
  exact div_le_div_of_nonneg_right (actual_torus_det_arithmetic_log_bound hk P (A N) (ny N) (B N) hd R nz)
    (by positivity)

#print axioms actual_torus_det_arithmetic_log_bound
#print axioms actual_torus_nonzero_det_pressure_subleading
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
