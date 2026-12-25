import AdS4CFT3.HydroDensityCausalBenchmark

/-!
# Long-wavelength cuts of an explicit stable global response

The real parts of the two propagating poles are ±cq, with damping γq².
We take the full rational boundary values on the two blow-up charts:
off-resonant contributions vanish by continuity of the desingularized
denominators. Matching the poles alone would not establish these results.
-/
noncomputable section
open Real Complex Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.Benchmark

theorem parts (h b d γ c q ω : ℝ) :
    (realResponse h b d γ c q ω).im =
      h^2*q^2*(ω/((d*q^2)^2+ω^2)) +
      b*c*q*((γ*q^2)/Dispersive.den (c*q) (γ*q^2) ω-
        (γ*q^2)/Dispersive.den (-(c*q)) (γ*q^2) ω) := by
  simp only [realResponse,response,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,(relax_parts _ _).2,Dispersive.boundary_absorption]

/-- Exchanging the two poles is a change of coordinates, not a change
of the response. This identifies the signed acoustic charts. -/
theorem swap_c (h b d γ c q ω : ℝ) :
    (realResponse h b d γ (-c) q ω).im=(realResponse h b d γ c q ω).im := by
  rw [parts,parts,neg_mul,neg_neg]; ring

private theorem den_scale (δ η ω q : ℝ) :
    Dispersive.den (δ*q) (η*q) (q*ω)=q^2*Dispersive.den δ η ω := by
  unfold Dispersive.den; ring

private theorem den_ne (δ ω : ℝ) {γ q : ℝ} (gp : 0<γ) (qn : q≠0) :
    Dispersive.den δ (γ*q) ω≠0 := by
  unfold Dispersive.den
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero gp.ne' qn))).ne'

def coreHeat (h b d γ c u q : ℝ) : ℝ :=
  h^2*u/(d^2+u^2)+ b*c*q*(γ/Dispersive.den c (γ*q) (q*u)-
    γ/Dispersive.den (-c) (γ*q) (q*u))

theorem heat_chart {h b d γ c u q : ℝ} (dp : 0<d) (gp : 0<γ) (qn : q≠0) :
    (realResponse h b d γ c q (heatFreq u q)).im=coreHeat h b d γ c u q := by
  rw [parts]; unfold heatFreq coreHeat
  have ea : (d*q^2)^2+(q^2*u)^2=q^4*(d^2+u^2) := by ring
  have eb (v : ℝ) : Dispersive.den (v*q) (γ*q^2) (q^2*u)=
      q^2*Dispersive.den v (γ*q) (q*u) := by
    convert den_scale v (γ*q) (q*u) q using 2 <;> ring
  have d0 : d^2+u^2≠0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos dp) (sq_nonneg _)).ne'
  rw [ea,eb c,← neg_mul,eb (-c)]
  have heat : h^2*q^2*(q^2*u/(q^4*(d^2+u^2)))=h^2*u/(d^2+u^2) := by
    field_simp [qn,d0]
  have side (v : ℝ) : γ*q^2/(q^2*Dispersive.den v (γ*q) (q*u))=
      γ/Dispersive.den v (γ*q) (q*u) := by
    field_simp [qn,den_ne _ _ gp qn]
  rw [heat,side c,side (-c)]

theorem coreHeat_continuous {h b d γ c u : ℝ} (cn : c≠0) :
    ContinuousAt (coreHeat h b d γ c u) 0 := by
  unfold coreHeat Dispersive.den
  fun_prop (disch := simp [cn])

theorem heat_resonance {h b d γ c : ℝ} (dp : 0<d) (gp : 0<γ) (cn : c≠0) (u : ℝ) :
    Tendsto (fun q => (realResponse h b d γ c q (heatFreq u q)).im) realPunct
      (𝓝 (h^2*u/(d^2+u^2))) := by
  have t := (coreHeat_continuous (h:=h) (b:=b) (d:=d) (γ:=γ) (u:=u) cn).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=({0}ᶜ : Set ℝ)))
  rw [show coreHeat h b d γ c u 0=h^2*u/(d^2+u^2) by simp [coreHeat]] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin (s:=({0}ᶜ : Set ℝ))] with q n
  exact (heat_chart dp gp (show q≠0 from n)).symm

def coreAcoustic (h b d γ s u q : ℝ) : ℝ :=
  h^2*q^2*(s+q*u)/((d*q)^2+(s+q*u)^2) +
    b*s*γ/(γ^2+u^2)-b*s*γ*q^2/((2*s+q*u)^2+(γ*q)^2)

theorem acoustic_chart {h b d γ s u q : ℝ} (dp : 0<d) (gp : 0<γ) (qn : q≠0) :
    q*(realResponse h b d γ s q (soundFreq s u q)).im=coreAcoustic h b d γ s u q := by
  rw [parts]; unfold soundFreq coreAcoustic
  have ea : (d*q^2)^2+(q*(s+q*u))^2=q^2*((d*q)^2+(s+q*u)^2) := by ring
  have eb : Dispersive.den (s*q) (γ*q^2) (q*(s+q*u))=q^4*(γ^2+u^2) := by
    unfold Dispersive.den; ring
  have ec : Dispersive.den (-(s*q)) (γ*q^2) (q*(s+q*u))=
      q^2*((2*s+q*u)^2+(γ*q)^2) := by unfold Dispersive.den; ring
  have n₁ := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero dp.ne' qn))
    (sq_nonneg (s+q*u))).ne'
  have n₂ := (add_pos_of_pos_of_nonneg (sq_pos_of_pos gp) (sq_nonneg u)).ne'
  have n₃ := (add_pos_of_nonneg_of_pos (sq_nonneg (2*s+q*u))
    (sq_pos_of_ne_zero (mul_ne_zero gp.ne' qn))).ne'
  rw [ea,eb,ec,mul_add,mul_sub_left_distrib,mul_sub_left_distrib]
  have a : q*(h^2*q^2*(q*(s+q*u)/(q^2*((d*q)^2+(s+q*u)^2))))=
      h^2*q^2*(s+q*u)/((d*q)^2+(s+q*u)^2) := by
    field_simp [qn,n₁]
  have b₁ : q*(b*s*q*(γ*q^2/(q^4*(γ^2+u^2))))=b*s*γ/(γ^2+u^2) := by
    field_simp [qn,n₂]
  have b₂ : q*(b*s*q*(γ*q^2/(q^2*((2*s+q*u)^2+(γ*q)^2))))=
      b*s*γ*q^2/((2*s+q*u)^2+(γ*q)^2) := by
    field_simp [qn,n₃]
  rw [a,b₁,b₂]; ring

theorem coreAcoustic_continuous {h b d γ s u : ℝ} (sn : s≠0) :
    ContinuousAt (coreAcoustic h b d γ s u) 0 := by
  unfold coreAcoustic; fun_prop (disch := simp [sn])

theorem acoustic_resonance {h b d γ s : ℝ} (dp : 0<d) (gp : 0<γ) (sn : s≠0) (u : ℝ) :
    Tendsto (fun q => q*(realResponse h b d γ s q (soundFreq s u q)).im) realPunct
      (𝓝 (b*s*γ/(γ^2+u^2))) := by
  have t := (coreAcoustic_continuous (h:=h) (b:=b) (d:=d) (γ:=γ) (u:=u) sn).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=({0}ᶜ : Set ℝ)))
  rw [show coreAcoustic h b d γ s u 0=b*s*γ/(γ^2+u^2) by simp [coreAcoustic]] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin (s:=({0}ᶜ : Set ℝ))] with q n
  exact (acoustic_chart dp gp (show q≠0 from n)).symm

theorem rays {h b d γ c : ℝ} (dp : 0<d) (gp : 0<γ) (cs : c^2=1/2) :
    AbsorptiveRays (realResponse h b d γ c) h b d γ := by
  have cn : c≠0 := by intro en; subst c; norm_num at cs
  refine ⟨heat_resonance dp gp cn,?_⟩
  intro s ss u
  have e : s=c ∨ s= -c := sq_eq_sq_iff_eq_or_eq_neg.mp (ss.trans cs.symm)
  rcases e with rfl|rfl
  · exact acoustic_resonance dp gp cn u
  · simpa only [swap_c] using acoustic_resonance (h:=h) (b:=b) dp gp (neg_ne_zero.mpr cn) u

/-- The same explicitly analytic response supplies every local premise
of the measured hydrodynamic limit, for arbitrary positive qₙ→0. -/
theorem measured_run {β h b d γ c : ℝ} (hb : 0<β) (bn : 0≤b) (dp : 0<d)
    (gp : 0<γ) (cp : 0<c) (cs : c^2=1/2) {q : ℕ → ℝ} (qp : ∀ n, 0<q n)
    (qz : Tendsto q atTop (𝓝 0)) : Run β h b d γ c (realResponse h b d γ c)
      (forward β h b d γ c) (reverse β h b d γ c) q := by
  refine ⟨rays dp gp cs,hb,bn,dp,gp,cp,cs,Eventually.of_forall (fun p _ =>
    measured_pair hb h b d gp c p.1 p.2),qp,qz,?_⟩
  intro n ω
  exact div_nonneg (mul_nonneg (div_pos (by norm_num) hb).le
    (kernel_positive bn gp (qp n).ne' ω)) (Kubo.kernel_positive hb _).le

end AdS4CFT3.Planar.Hydro.Spectral.Benchmark
