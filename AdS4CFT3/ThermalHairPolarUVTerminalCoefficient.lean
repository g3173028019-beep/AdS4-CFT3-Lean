import AdS4CFT3.ThermalHairPolarUVPowerTerminal

/-!
# Exact coefficient at the terminal end from the normal derivative

Radial gauge fixing produces different powers in its three gauge
generators. For a normalized primitive the exact coefficient is obtained
at any positive real normal order, including the orders two and three
required for removing the radial-time and radial-fibre components.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Real Set Filter
open scoped Topology

theorem terminal_coefficient {R δ : ℝ} (d : 0<δ) {P j : ℝ→ℂ} {L : ℂ}
    (J : ∀t,R<t → HasDerivAt P (j t) t) (Z : Tendsto P atTop (𝓝 0))
    (A : Tendsto (fun r : ℝ=>((r^(1+δ):ℝ):ℂ)*j r) atTop (𝓝 L)) :
    Tendsto (fun r : ℝ=>(r^δ:ℝ)*P r) atTop (𝓝 (-L/(δ:ℂ))) := by
  let c:ℂ:=L/(δ:ℂ)
  let E:=fun r : ℝ=>P r+c*(r^(-δ):ℝ)
  let f:=fun r : ℝ=>j r-L*(r^(-δ-1):ℝ)
  have dn:=Complex.ofReal_ne_zero.mpr d.ne'
  have EJ (r : ℝ) (rp : 0<r) (er : R<r) : HasDerivAt E (f r) r:=by
    have p:HasDerivAt (fun t : ℝ=>((t^(-δ):ℝ):ℂ)) (((-δ)*r^(-δ-1):ℝ):ℂ) r:=
      (Real.hasDerivAt_rpow_const (x:=r) (p:= -δ) (Or.inl rp.ne')).ofReal_comp
    apply ((J r er).fun_add (p.const_mul c)).congr_deriv
    dsimp [f,c];push_cast;field_simp [dn] <;> ring
  have Ez:Tendsto E atTop (𝓝 0):=by
    have a:=((Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_rpow_neg_atTop d)).const_mul c
    simpa only [E,Function.comp_def,Complex.ofReal_zero,mul_zero,add_zero] using Z.add a
  apply Metric.tendsto_nhds.mpr;intro ε ep
  let k:=ε*δ/2
  have kp:0<k:=by dsimp [k];positivity
  obtain ⟨a,h⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp A k kp)
  let b:=max a (max 1 (R+1))
  have ab:a≤b:=le_max_left ..
  have rb:R<b:=(lt_add_one _).trans_le ((le_max_right ..).trans (le_max_right ..))
  have bp:0<b:=zero_lt_one.trans_le ((le_max_left ..).trans (le_max_right ..))
  have rneg (r : ℝ) (rp : 0<r) : r^(-δ-1)=(r^(1+δ))⁻¹:=by
    rw [show -δ-1= -(1+δ) by ring,Real.rpow_neg rp.le]
  have B (r : ℝ) (hr : b≤r) : ‖f r‖≤k*r^(-1-δ):=by
    have p:=bp.trans_le hr
    have t:=h r (ab.trans hr)
    rw [dist_eq_norm] at t
    have q:0<r^(1+δ):=Real.rpow_pos_of_pos p _
    have v:((r^(1+δ):ℝ):ℂ)*f r=((r^(1+δ):ℝ):ℂ)*j r-L:=by
      dsimp [f];rw [rneg r p];push_cast;field_simp [Complex.ofReal_ne_zero.mpr q.ne'] <;> ring
    rw [←v,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q] at t
    rw [show -1-δ= -δ-1 by ring,rneg r p,←div_eq_mul_inv]
    apply (le_div_iff₀ q).mpr;simpa only [mul_comm] using t.le
  have Q:=terminal_power bp kp.le d (fun t h=>EJ t (bp.trans_le h) (rb.trans_le h)) B
  have eq:limUnder atTop E=0:=tendsto_nhds_unique Q.1 Ez
  filter_upwards [eventually_ge_atTop b] with r h
  have p:=bp.trans_le h;have q:=Real.rpow_pos_of_pos p δ
  have H:=Q.2.1 r h
  simp only [eq,sub_zero] at H
  have ident:((r^δ:ℝ):ℂ)*P r-(-L/(δ:ℂ))=((r^δ:ℝ):ℂ)*E r:=by
    dsimp [E,c];rw [Real.rpow_neg p.le];push_cast;field_simp [Complex.ofReal_ne_zero.mpr q.ne',dn] <;> ring
  rw [dist_eq_norm,ident,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q]
  calc
    _ ≤ r^δ*((k/δ)/r^δ):=mul_le_mul_of_nonneg_left H q.le
    _ = ε/2:=by dsimp [k];field_simp [q.ne',d.ne']
    _ < ε:=by linarith

#print axioms terminal_coefficient
end AdS4CFT3.Scalar.Thermal.Polar.UV
