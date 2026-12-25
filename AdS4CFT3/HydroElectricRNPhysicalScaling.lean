import AdS4CFT3.HydroElectricRNMatrixExpansion

/-!
# Physical units and finite contrasts of fifth-order source matrices

The dimensionless radial expansion is evaluated at scrutably fixed
physical momentum K. In particular the radius used for scaling the
frequency is allowed to change between the two equilibria. Comparing
raw dimensionless momenta would not give an isothermal sum rule.
-/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Transfer

/-- The near-boundary normalization contributes one factor of rT and
a fifth-order error contributes five more factors of r. -/
theorem scaled_matrix_limit {ι : Type*} {l : Filter ι} {r : ℝ} (rp : r≠0) (Q T K U V : ℝ)
    {t Z : ι → ℂ} (nn : ∀ᶠ i in l,t i≠0)
    (base : Tendsto (fun i=>(Z i-matrixJet U V ((K/r)^2) (3*((K/r)^2)^2/8+Q^2) ((r:ℂ)*t i))/
      ((r:ℂ)*t i)^5) l (𝓝 0)) :
    Tendsto (fun i=>(((r*T:ℝ):ℂ)*Z i-matrixJet (r^2*T*U) (r^3*T*V) (K^2)
      (3*K^4/8+(2*Q*r^2)^2/4) (t i))/(t i)^5) l (𝓝 0) := by
  have c:=base.const_mul (((r*T:ℝ):ℂ)*(r:ℂ)^5)
  simp only [mul_zero] at c; apply c.congr'
  filter_upwards [nn] with i n
  rw [←dimensional_scaling rp Q T K U V]
  have rn:(r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr rp
  field_simp [rn,n]

/-- An exact conversion valid even at totalized zero, though asymptotic
statements use only nonzero frequencies. -/
theorem edge_scaled (r ω : ℝ) : (-Complex.I*((ω/r:ℝ):ℂ))⁻¹=(r:ℂ)*edge ω⁻¹ := by
  unfold edge; rw [Complex.ofReal_div,Complex.ofReal_inv,mul_inv_rev,inv_neg,Complex.inv_I]
  simp only [neg_neg,inv_div]; ring

theorem edge_inversion (ω : ℝ) : (-Complex.I*(ω:ℂ))⁻¹=edge ω⁻¹ := by
  simpa using edge_scaled 1 ω

/-- The neutral term and the 1/ω² correction cancel together. The
remaining isothermal difference has a nonzero UV coefficient even in
channels where the integrated first moment vanishes. -/
theorem isothermal_contrast {U V V' k e e' : ℝ} {Y Z : ℝ → ℂ}
    (y : Tendsto (fun ω=>(Y ω-matrixJet U V k e (edge ω⁻¹))/(edge ω⁻¹)^5) atTop (𝓝 0))
    (z : Tendsto (fun ω=>(Z ω-matrixJet U V' k e' (edge ω⁻¹))/(edge ω⁻¹)^5) atTop (𝓝 0)) :
    Tendsto (fun ω:ℝ=>ω^4*(ω*((Z ω).im-(Y ω).im))) atTop (𝓝 ((e'-e)*U)) := by
  have h:=(absorbed_limit z).sub (absorbed_limit y)
  rw [←sub_mul] at h; apply h.congr; intro ω; ring

/-- Nonzero positive UV contrast is genuinely positive on the entire
sufficiently high-frequency interval, rather than a subsequence. -/
theorem eventually_gain {H : ℝ → ℝ} {c : ℝ} (p : 0<c)
    (tail : Tendsto (fun ω:ℝ=>ω^4*H ω) atTop (𝓝 c)) :
    ∃Ω>0,∀ω:ℝ,Ω≤ω → 0<H ω := by
  obtain ⟨b,allb⟩:=eventually_atTop.mp ((tendsto_order.mp tail).1 0 p)
  refine ⟨max b 1,zero_lt_one.trans_le (le_max_right ..),?_⟩; intro ω h
  have pos:0<ω := zero_lt_one.trans_le ((le_max_right ..).trans h)
  exact (mul_pos_iff_of_pos_left (pow_pos pos 4)).mp (allb ω ((le_max_left ..).trans h))

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Transfer
