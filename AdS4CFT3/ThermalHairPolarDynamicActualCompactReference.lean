import AdS4CFT3.ThermalHairPolarDynamicActualScalarPotentialScale
import AdS4CFT3.ThermalHairPolarDynamicFiniteHairGrowthBound
import AdS4CFT3.ThermalHairPolarDynamicZeroSpectralPotential

/-!
# Original named zero-spectral blocks equal the compactified reference

This final original-name reference equality combines the
verified compactified grav/mixed/scalar column velocities and
background Darboux derivatives with the archived extraction
of the original physical reference blocks. All entries, not
just their sign or the determinant, are preserved.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Complex

theorem real_blocks_equal_of_entries (a b:RealBlocks)
    (k11:a.k11=b.k11) (k12:a.k12=b.k12) (k22:a.k22=b.k22)
    (d11:a.d11=b.d11) (d12:a.d12=b.d12) (d21:a.d21=b.d21) (d22:a.d22=b.d22)
    (v11:a.v11=b.v11) (v12:a.v12=b.v12) (v22:a.v22=b.v22):a=b:=by
  cases a;cases b;simp_all

theorem actual_compact_weight_eq (d s Z p b M:ℝ→ℝ) (g l r:ℝ)
    (rn:r≠0) (sn:s r≠0) (ln:ellR r (d r) (s r) (Z r) l≠0):
    compactWeight (physicalPath d s Z p b M g l r) r=physicalSpectralWeight d s Z p g l r:=by
  unfold compactWeight physicalSpectralWeight physicalWeight11 physicalWeight12 physicalWeight22
  dsimp [weight11R,weight12R,weight22R,physicalPath,physicalData]
  congr 1 <;> field_simp [rn,sn,ln] <;> ring

theorem actual_compact_reference_eq {R:ℝ} {d s Z p b M:ℝ→ℝ} {g l:ℝ}
    (G:PhysicalJets (lam:=(l:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0)
    (dn:∀r>R,d r≠0) (en:∀r>R,ell r (d r) (s r) (Z r) l≠0)
    {r:ℝ} (hr:R<r):
    compactReference (physicalPath d s Z p b M g l r) r=
      physicalZeroSpectralBlocks d s Z p b M g l r:=by
  let q:=physicalPath d s Z p b M g l
  have rn:r≠0:=(G.background.radius.trans hr).ne'
  have sn (t:ℝ)(ht:R<t):s t≠0:=Complex.ofReal_ne_zero.mp (G.background.positiveSpeed t ht)
  have Tn(t:ℝ)(ht:R<t):T (q t)≠0:=by
    have j:=original_total t (q t) (G.background.radius.trans ht).ne'
    obtain ⟨s',z',p',b'⟩:=physical_readout t (d t) (s t) (Z t) (p t) (b t) (M t) g l
      (G.background.radius.trans ht).ne'
    rw [show originalS t (q t)=(s t:ℂ) from s',
      show originalZ t (q t)=(Z t:ℂ) from z',
      show originalP t (q t)=(p t:ℂ) from p'] at j
    exact Complex.ofReal_ne_zero.mp (j ▸ G.chartTotal t ht)
  have fn:(q r).F≠0:=div_ne_zero (sn r hr) (pow_ne_zero 2 rn)
  have er:ellR r (d r) (s r) (Z r) l≠0:=by
    have e:=en r hr
    have cast:ell r (d r) (s r) (Z r) l=(ellR r (d r) (s r) (Z r) l:ℂ):=by
      dsimp [ell,ellR];push_cast;rfl
    rw [cast] at e;exact Complex.ofReal_ne_zero.mp e
  obtain ⟨k1,k2,k3⟩:=reference_kinetic_entries (b:=b) (M:=M) r rn (dn r hr) (sn r hr)
    gn ln l2 (G.chartTotal r hr)
  obtain ⟨d1,d2,d3,d4,v1,v2,v3⟩:=actual_reference_entries G B S gn ln l2 hr (dn r hr) en
  obtain ⟨v1',v2',v3'⟩:=actual_zero_spectral_potential_entries G B S gn ln l2 hr (dn r hr) en
  have dr:=original_drifts_scaled r (q r) rn (dn r hr) fn gn ln l2 (Tn r hr) rfl
  have gr:=original_grav_potential_scaled r (q r) rn fn (Tn r hr) rfl
  have sc:=actual_scalar_potential_compact_scale B G.background.radius sn Tn hr
  obtain ⟨s',z',p',b'⟩:=physical_readout r (d r) (s r) (Z r) (p r) (b r) (M r) g l rn
  change originalS r (q r)=(s r:ℂ) at s'
  change originalZ r (q r)=(Z r:ℂ) at z'
  change originalP r (q r)=(p r:ℂ) at p'
  change originalB r (q r)=(b r:ℂ) at b'
  rw [s',z',p',b'] at dr gr
  dsimp only [q,physicalPath,physicalData] at dr gr
  have a:=congrArg Complex.re gr.1
  have b':=congrArg Complex.re gr.2
  have c:=congrArg Complex.re sc
  have d11:=congrArg Complex.re dr.1
  have d12:=congrArg Complex.re dr.2.1
  have d21:=congrArg Complex.re dr.2.2.1
  have d22:=congrArg Complex.re dr.2.2.2
  simp only [←Complex.ofReal_pow,←Complex.ofReal_div,←Complex.ofReal_mul,Complex.ofReal_re] at a b' c d11 d12 d21 d22
  apply real_blocks_equal_of_entries
  · change (K11 (q r)/r^2)=_
    change _=(referenceBlocks d s Z p b M g l r).k11
    rw [k1]
    dsimp [q,physicalPath,physicalData,K11,k11R]
    field_simp [rn,sn r hr,gn,ln,l2,dn r hr,er] <;> ring
  · change (K12 (q r)/r^4)=(referenceBlocks d s Z p b M g l r).k12
    rw [k2]
    dsimp [q,physicalPath,physicalData,K12,k12R]
    field_simp [rn,sn r hr,gn,ln,l2,dn r hr] <;> ring
  · change (K22 (q r)/r^4)=(referenceBlocks d s Z p b M g l r).k22
    rw [k3]
    dsimp [q,physicalPath,physicalData,K22,k22R]
    field_simp [rn,sn r hr,gn,ln,l2] <;> ring
  · change _=(referenceBlocks d s Z p b M g l r).d11
    rw [d1];exact d11.symm
  · change _=(referenceBlocks d s Z p b M g l r).d12
    rw [d2];exact d12.symm
  · change _=(referenceBlocks d s Z p b M g l r).d21
    rw [d3];exact d21.symm
  · change _=(referenceBlocks d s Z p b M g l r).d22
    rw [d4];exact d22.symm
  · rw [v1'];exact a.symm
  · rw [v2'];exact b'.symm
  · rw [v3'];exact c.symm

theorem spectral_velocity_zero_recenter (A:RealBlocks) (W:SpectralWeight) (z:ℂ)
    (u:Canonical):
    spectralVelocity (zeroSpectralBlocks A W) W (z^2) u=
      spectralVelocity A W (z^2-1) u:=by
  dsimp [spectralVelocity,canonicalVelocity,zeroSpectralBlocks,addSpectralWeight]
  push_cast
  congr 1 <;> ring

#print axioms actual_compact_reference_eq
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
