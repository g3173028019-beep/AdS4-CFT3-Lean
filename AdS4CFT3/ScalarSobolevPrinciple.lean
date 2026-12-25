import AdS4CFT3.ScalarSobolevTrace

/-! Sharp variational principle on the natural one-dimensional weighted
Sobolev representatives, without either endpoint condition as an input. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem RadialLocallyAC.continuousOn {u:ℝ→ℝ}(hu:RadialLocallyAC u):ContinuousOn u (Ioi (0:ℝ)) := by
  intro z hz;change 0<z at hz
  have H:=(hu (z/2) (z+1) (by linarith) (by linarith)).continuousOn
  apply (H.continuousAt ?_).continuousWithinAt
  rw[uIcc_of_le (by linarith)];exact Icc_mem_nhds (by linarith) (by linarith)

private theorem AC_on_positive {u:ℝ→ℝ}(hu:∀b:ℝ,0<b→AbsolutelyContinuousOnInterval u 0 b):RadialLocallyAC u := by
  intro a b ha hb
  have hm:0<max a b:=lt_of_lt_of_le ha (le_max_left _ _)
  apply (hu (max a b) hm).mono
  rw[uIcc_of_le hm.le]
  exact fun t ht=>⟨(lt_min ha hb).le.trans ht.1,ht.2⟩

private theorem AC_ae_deriv {u:ℝ→ℝ}(hu:∀b:ℝ,0<b→AbsolutelyContinuousOnInterval u 0 b):
    ∀ᵐz∂volume.restrict (Ioi (0:ℝ)),DifferentiableAt ℝ u z := by
  have H:∀ᵐ z:ℝ,∀n:ℕ,z∈uIcc (0:ℝ) (n+1)→DifferentiableAt ℝ u z :=
    ae_all_iff.mpr (fun n=>(hu (n+1) (by positivity)).ae_differentiableAt)
  filter_upwards [ae_restrict_of_ae H,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hd hz
  obtain ⟨n,hn⟩:=exists_nat_ge z
  apply hd n;rw[uIcc_of_le (by positivity)];exact ⟨le_of_lt hz,by linarith⟩

/-- At every positive order in the open window the true bulk solution
is absolutely continuous down to its UV value, even for s<1/2 where
its ordinary derivative can diverge there. -/
theorem regular_radial_ac {s w b:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(hb:0<b):
    AbsolutelyContinuousOnInterval (altProfile s w) 0 b := by
  let U:=altProfile s w
  have hden:radialEnergyFinite s w U:=(regular_radial_energy hs ht hw).1
  have hi(t:ℝ)(hp:0<t):IntervalIntegrable (deriv U) volume 0 t:=finiteEnergy_derivative_integrable hs hw.le hp hden
  have hp:AbsolutelyContinuousOnInterval (fun z:ℝ=>U 0+∫t in (0:ℝ)..z,deriv U t) 0 b :=
    ((LipschitzWith.const (U 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((hi b hb).absolutelyContinuousOnInterval_intervalIntegral (by simp))
  have hC:ContinuousOn U (Ici 0) := by
    intro z hz;rcases (show 0≤z from hz).eq_or_lt with rfl | hz
    · exact altProfile_rightContinuous hs hw
    · exact (altProfile_derivative hs ht hw hz).continuousAt.continuousWithinAt
  apply hp.congr;intro z hz;rw[uIcc_of_le hb.le] at hz
  rcases hz.1.eq_or_lt with rfl | hz
  · simp[U]
  · have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.le (hC.mono Icc_subset_Ici_self)
      (fun t ht'=>(altProfile_derivative hs ht hw ht'.1).differentiableAt.hasDerivAt) (hi z hz)
    change U 0+(∫t in (0:ℝ)..z,deriv U t)=U z;rw[H];ring

private theorem weak_Green {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w){u:ℝ→ℝ}
    (hu:∀b:ℝ,0<b→AbsolutelyContinuousOnInterval u 0 b)(hi:radialEnergyFinite s w u):
    ∫z in Ioi (0:ℝ),radialEnergyPair s w u z=dtnWeight s w*u 0 := by
  obtain ⟨R,hpos,hR,hb⟩:=finiteEnergy_bounded_cutoffs ht hw hi
  have hp:0<1-s:=by linarith
  have hFi:=radialEnergyPair_integrable hs ht hw (AC_on_positive hu).continuousOn hi
  have hEnd:Tendsto (fun n:ℕ=>radialFluxPair s w u (R n)) atTop (𝓝 0) := by
    have hlim:=(altProfile_IR hp hw).comp hR
    have hb':IsBoundedUnder (·≤·) atTop ((fun x:ℝ=>‖x‖) ∘ (fun n:ℕ=>u (R n))):=isBoundedUnder_of ⟨1,fun n:ℕ=>hb n⟩
    simpa only[radialFluxPair,Function.comp_apply,mul_zero,←mul_assoc] using (hlim.zero_mul_isBoundedUnder_le hb').const_mul (-dtnWeight s w)
  have hE(n:ℕ):(∫z in (0:ℝ)..R n,radialEnergyPair s w u z)=radialFluxPair s w u (R n)-radialFluxPair s w u 0 := by
    have hac:=hu (R n) (hpos n)
    have hF:AbsolutelyContinuousOnInterval (radialFluxPair s w u) 0 (R n):=
      ((regular_radial_ac hp (by linarith) hw (hpos n)).const_mul (-dtnWeight s w)).fun_mul hac
    rw[←hF.integral_deriv_eq_sub];apply intervalIntegral.integral_congr_ae
    filter_upwards [hac.ae_differentiableAt] with z hd hmem
    have hzu:=uIoc_subset_uIcc hmem
    rw[uIoc_of_le (hpos n).le] at hmem
    exact (radialFluxPair_derivative hs ht hw hmem.1 (hd hzu)).deriv.symm
  have H:=tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hFi hR)
    ((hEnd.sub_const (radialFluxPair s w u 0)).congr (fun n=>(hE n).symm))
  rw[H];unfold radialFluxPair;rw[altProfile_at_zero hp];ring

private theorem source_localEq {s w z:ℝ}(hs:0<s)(hw:0≤w)(hz:0<z){u:ℝ→ℝ}(hu:RadialLocallyAC u)(hi:radialEnergyFinite s w u):
    traceRepresentative u=ᶠ[𝓝 z] u := by
  filter_upwards [lt_mem_nhds hz] with t ht using traceRepresentative_eq hs hw ht hu hi

/-- Full Sobolev Green identity for the original interior representative.
No differentiability, data or trace is assumed at either endpoint. -/
theorem radial_Sobolev_Green {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w){u:ℝ→ℝ}
    (hu:RadialLocallyAC u)(hi:radialEnergyFinite s w u):
    (∀ᵐz∂volume.restrict (Ioi (0:ℝ)),DifferentiableAt ℝ u z) ∧
    (∫z in Ioi (0:ℝ),radialEnergyPair s w u z)=dtnWeight s w*radialUVTrace u := by
  let v:=traceRepresentative u
  have hloc(z:ℝ)(hz:0<z):v=ᶠ[𝓝 z] u:=source_localEq hs hw.le hz hu hi
  have hvac(b:ℝ)(hb:0<b):AbsolutelyContinuousOnInterval v 0 b:=traceRepresentative_ac hs hw.le hb hi
  have hvint:radialEnergyFinite s w v:=by
    apply hi.congr;filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    have H:=hloc t ht;unfold weightedDirichletDensity;rw[H.deriv_eq,H.eq_of_nhds]
  constructor
  · filter_upwards [AC_ae_deriv hvac,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t hv ht
    exact (hv.hasDerivAt.congr_of_eventuallyEq (hloc t ht).symm).differentiableAt
  · rw[←traceRepresentative_zero u,←weak_Green hs ht hw hvac hvint]
    apply integral_congr_ae;filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    have H:=hloc t ht;unfold radialEnergyPair;rw[H.deriv_eq,H.eq_of_nhds]

/-- Sharp half-line gap in the natural weighted Sobolev class. Both the UV
trace and the vanishing IR surface term have been derived from finiteness,
not imposed as boundary conditions. -/
theorem radial_Sobolev_gap {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w){u:ℝ→ℝ}
    (hu:RadialLocallyAC u)(hi:radialEnergyFinite s w u):
    radialEnergyFinite s w (radialRemainder s w (radialUVTrace u) u) ∧
    radialEnergy s w u=(radialUVTrace u)^2*dtnWeight s w/2+radialEnergy s w (radialRemainder s w (radialUVTrace u) u) := by
  obtain ⟨hd,hg⟩:=radial_Sobolev_Green hs ht hw hu hi
  exact radial_gap_of_Green hs ht hw hu.continuousOn hd hi hg

theorem radial_Sobolev_principle {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w){u:ℝ→ℝ}
    (hu:RadialLocallyAC u)(hi:radialEnergyFinite s w u):
    (radialUVTrace u)^2*dtnWeight s w/2≤radialEnergy s w u ∧
    (radialEnergy s w u=(radialUVTrace u)^2*dtnWeight s w/2 ↔
      ∀z,0<z→u z=radialUVTrace u*altProfile s w z) := by
  obtain ⟨hr,hg⟩:=radial_Sobolev_gap hs ht hw hu hi
  exact radial_minimum_of_gap hs ht hw hu.continuousOn hr hg

/-- Genuine attained minimum over *all* finite-energy locally AC radial
profiles of a prescribed trace; the boundary value u(0) is irrelevant. -/
theorem radial_Sobolev_attained {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(J:ℝ):
    IsLeast {A:ℝ|∃u:ℝ→ℝ,RadialLocallyAC u ∧ radialEnergyFinite s w u ∧ radialUVTrace u=J ∧ A=radialEnergy s w u}
      (J^2*dtnWeight s w/2) := by
  constructor
  · obtain ⟨u,h0,hc,hd,hi,hE,_⟩:=radial_minimizer_exists hs ht hw J
    have H:=(radial_Dirichlet_principle hs ht hw hd hc hi).2;rw[h0] at H
    have he:=H.mp hE
    have hA:RadialLocallyAC (fun z:ℝ=>J*altProfile s w z):=AC_on_positive (fun b hb=>(regular_radial_ac hs ht hw hb).const_mul J)
    have hu:RadialLocallyAC u:=by
      intro a b ha hb;apply (hA a b ha hb).congr
      intro z hz;exact (he z ((lt_min ha hb).trans_le hz.1)).symm
    have Ht:=tendsto_nhds_unique (finiteEnergy_UV_trace hs hw.le hu hi) (continuousWithinAt_Ioi_iff_Ici.mpr hc).tendsto
    exact ⟨u,hu,hi,Ht.trans h0,hE.symm⟩
  · rintro A ⟨u,hu,hi,hJ,rfl⟩
    simpa only[hJ] using (radial_Sobolev_principle hs ht hw hu hi).1

#print axioms radial_Sobolev_gap
#print axioms radial_Sobolev_attained
end
end AdS4CFT3.Scalar
