import AdS4CFT3.TwistedABJMActualNaturalArcSignedIndex
import AdS4CFT3.TwistedABJMActualSignedPressureRemainingConditions

/-! # Exact pressure competition between the two physical arc sums

The complete signed indices of the forward natural arc at
the original and at the complemented physical source determine
the two coherent arcs at one source, with equal-modulus exact
covariance. If these actual signed arc pressures have distinct
limits, the larger necessarily determines their combined
signed pressure: no additional inter-arc coherence hypothesis
is needed, since the smaller is exponentially negligible.
This does not assert either input arc pressure or the mixed
and wall complement is subleading. It is a reduction of the
actual large-rank phase problem, not the generic full-index
asymptotic by itself.
-/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Set

theorem physical_extensive_scale_atTop:Tendsto physicalExtensiveScale atTop atTop:=by
  have A:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  exact A.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp A)

theorem physical_extensive_scale_positive{n:ℕ}(H:0<n):0<physicalExtensiveScale n:=by
  unfold physicalExtensiveScale
  positivity

theorem actual_signed_two_pressure_strict_gap {x y:ℕ→ℂ}{α β:ℝ}(G:β<α)
    (X:∀ᶠn in atTop,x n≠0)(Y:∀ᶠn in atTop,y n≠0)
    (PX:Tendsto (fun n=>Real.log ‖x n‖/physicalExtensiveScale n) atTop (𝓝 α))
    (PY:Tendsto (fun n=>Real.log ‖y n‖/physicalExtensiveScale n) atTop (𝓝 β)):
    Tendsto (fun n=>‖y n‖/‖x n‖) atTop (𝓝 0)∧
      (∀ᶠn in atTop,x n+y n≠0)∧
      Tendsto (fun n=>Real.log ‖x n+y n‖/physicalExtensiveScale n) atTop (𝓝 α):=by
  let d:ℝ:=(α-β)/2
  have dp:0<d:=by dsimp [d];linarith
  have Q:∀ᶠn in atTop,‖y n‖/‖x n‖≤Real.exp (-d*physicalExtensiveScale n):=by
    have E:= (PY.sub PX).eventually (Iio_mem_nhds (show β-α< -d by dsimp [d];linarith))
    filter_upwards [E,X,Y,eventually_gt_atTop (0:ℕ)] with n N Xn Yn nn
    have xp:=norm_pos_iff.mpr Xn
    have yp:=norm_pos_iff.mpr Yn
    have sp:=physical_extensive_scale_positive nn
    have C:Real.log ‖y n‖/physicalExtensiveScale n-Real.log ‖x n‖/physicalExtensiveScale n< -d:=N
    rw [←sub_div] at C
    have L:Real.log (‖y n‖/‖x n‖)≤ -d*physicalExtensiveScale n:=by
      rw [Real.log_div yp.ne' xp.ne']
      exact ((div_lt_iff₀ sp).mp C).le
    rw [←Real.exp_log (div_pos yp xp)]
    exact Real.exp_le_exp.mpr L
  have exp0:Tendsto (fun n:ℕ=>Real.exp (-d*physicalExtensiveScale n)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp (physical_extensive_scale_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr dp))
  have ratio0:Tendsto (fun n=>‖y n‖/‖x n‖) atTop (𝓝 0):=
    squeeze_zero' (.of_forall (fun n=>div_nonneg (norm_nonneg _) (norm_nonneg _))) Q exp0
  have A:Tendsto (fun n=>1-‖y n‖/‖x n‖) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ratio0
  have B:Tendsto (fun n=>1+‖y n‖/‖x n‖) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add ratio0
  have sum1:Tendsto (fun n=>‖x n+y n‖/‖x n‖) atTop (𝓝 1):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' A B
    · filter_upwards [X] with n H
      have E:‖x n‖≤‖x n+y n‖+‖y n‖:=by
        have N:=norm_sub_le (x n+y n) (y n)
        simpa only [add_sub_cancel_right] using N
      rw [show 1-‖y n‖/‖x n‖=(‖x n‖-‖y n‖)/‖x n‖ by
        rw [sub_div,div_self (norm_ne_zero_iff.mpr H)]]
      exact div_le_div_of_nonneg_right (by linarith only [E]) (norm_nonneg _)
    · filter_upwards [X] with n H
      rw [show 1+‖y n‖/‖x n‖=(‖x n‖+‖y n‖)/‖x n‖ by
        rw [add_div,div_self (norm_ne_zero_iff.mpr H)]]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
  have nz:∀ᶠn in atTop,x n+y n≠0:=by
    filter_upwards [sum1.eventually (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with n E
    intro H
    change 0<‖x n+y n‖/‖x n‖ at E
    rw [H,norm_zero,zero_div] at E
    exact lt_irrefl _ E
  have log0:Tendsto (fun n=>Real.log (‖x n+y n‖/‖x n‖)) atTop (𝓝 0):=by
    simpa only [Real.log_one,Function.comp_def] using (Real.continuousAt_log (x:=(1:ℝ)) one_ne_zero).tendsto.comp sum1
  have scale0:Tendsto (fun n=>Real.log (‖x n+y n‖/‖x n‖)/physicalExtensiveScale n) atTop (𝓝 0):=
    log0.div_atTop physical_extensive_scale_atTop
  have E:=PX.add scale0
  rw [add_zero] at E
  refine ⟨ratio0,nz,?_⟩
  apply E.congr'
  filter_upwards [X,nz] with n H J
  change Real.log ‖x n‖/physicalExtensiveScale n+
    Real.log (‖x n+y n‖/‖x n‖)/physicalExtensiveScale n=
    Real.log ‖x n+y n‖/physicalExtensiveScale n
  rw [Real.log_div (norm_ne_zero_iff.mpr J) (norm_ne_zero_iff.mpr H)]
  ring

theorem actual_signed_two_pressure_max {x y:ℕ→ℂ}{α β:ℝ}(ne:α≠β)
    (X:∀ᶠn in atTop,x n≠0)(Y:∀ᶠn in atTop,y n≠0)
    (PX:Tendsto (fun n=>Real.log ‖x n‖/physicalExtensiveScale n) atTop (𝓝 α))
    (PY:Tendsto (fun n=>Real.log ‖y n‖/physicalExtensiveScale n) atTop (𝓝 β)):
    Tendsto (fun n=>Real.log ‖x n+y n‖/physicalExtensiveScale n) atTop (𝓝 (max α β)):=by
  rcases lt_or_gt_of_ne ne with G|G
  · rw [max_eq_right G.le]
    simpa only [add_comm (y _)] using (actual_signed_two_pressure_strict_gap G Y X PY PX).2.2
  · rw [max_eq_left G.le]
    exact (actual_signed_two_pressure_strict_gap G X Y PX PY).2.2

theorem actual_reverse_flux_sign_norm (N:ℕ)(n:Fin 4→ℤ):‖reverseCoherentFluxSign N n‖=1:=by
  unfold reverseCoherentFluxSign
  simp only [norm_zpow,norm_pow,norm_neg,norm_one,one_pow,one_zpow]

theorem actual_signed_natural_arc_reverse_norm {N k:ℕ}{τ:ℂ}{Y H:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))){δ a b:ℝ}
    (A:a≤Real.pi/2)(D:b≤Real.pi/2)(i0:Fin N):
    ‖actualNaturalArcIndex g n Bn N k (reverseCoherentTau k τ) (reverse_coherent_flavor_nonzero ny)
      (reverse_coherent_flavor_balanced B) (reverseCoherentHalfLift H) (-δ) a b 0‖=
    ‖actualNaturalArcIndex g n Bn N k τ ny B H δ a b 1‖:=by
  rw [show (0:Fin 3)=actualArcReverseLabel 1 from rfl,
    actual_natural_arc_index_reverse_covariance ny B g n Bn A D i0 1,norm_mul,actual_reverse_flux_sign_norm,norm_conj,one_mul]

theorem actual_signed_coherent_arc_pressure_max {k:ℕ}{τ:ℂ}{Y H:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))){δ a b:ℝ}
    (A:a≤Real.pi/2)(D:b≤Real.pi/2){α β:ℝ}(ne:α≠β)
    (X:∀ᶠN in atTop,actualNaturalArcIndex g n Bn N k τ ny B H δ a b 0≠0)
    (Y':∀ᶠN in atTop,actualNaturalArcIndex g n Bn N k (reverseCoherentTau k τ)
      (reverse_coherent_flavor_nonzero ny) (reverse_coherent_flavor_balanced B) (reverseCoherentHalfLift H) (-δ) a b 0≠0)
    (PX:Tendsto (fun N=>Real.log ‖actualNaturalArcIndex g n Bn N k τ ny B H δ a b 0‖/physicalExtensiveScale N) atTop (𝓝 α))
    (PY:Tendsto (fun N=>Real.log ‖actualNaturalArcIndex g n Bn N k (reverseCoherentTau k τ)
      (reverse_coherent_flavor_nonzero ny) (reverse_coherent_flavor_balanced B) (reverseCoherentHalfLift H) (-δ) a b 0‖/
      physicalExtensiveScale N) atTop (𝓝 β)):
    Tendsto (fun N=>Real.log ‖actualNaturalArcIndex g n Bn N k τ ny B H δ a b 0+
      actualNaturalArcIndex g n Bn N k τ ny B H δ a b 1‖/physicalExtensiveScale N) atTop (𝓝 (max α β)):=by
  let x N:=actualNaturalArcIndex g n Bn N k τ ny B H δ a b 0
  let y N:=actualNaturalArcIndex g n Bn N k τ ny B H δ a b 1
  let z N:=actualNaturalArcIndex g n Bn N k (reverseCoherentTau k τ)
      (reverse_coherent_flavor_nonzero ny) (reverse_coherent_flavor_balanced B) (reverseCoherentHalfLift H) (-δ) a b 0
  have E:∀ᶠN in atTop,‖z N‖=‖y N‖:=by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N h
    exact actual_signed_natural_arc_reverse_norm ny B g n Bn A D ⟨0,h⟩
  have Y:∀ᶠN in atTop,y N≠0:=by
    filter_upwards [E,Y'] with N J H
    have U:norm (z N)≠0:=norm_ne_zero_iff.mpr H
    exact norm_ne_zero_iff.mp (J ▸ U)
  have PY':Tendsto (fun N=>Real.log ‖y N‖/physicalExtensiveScale N) atTop (𝓝 β):=by
    apply PY.congr'
    filter_upwards [E] with N H
    change Real.log ‖z N‖/physicalExtensiveScale N=_
    rw [H]
  exact actual_signed_two_pressure_max ne X Y PX PY'

#print axioms actual_signed_coherent_arc_pressure_max
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
