import AdS4CFT3.ThermalRobinCurrent

/-! The dissipative sign throughout the frequency upper half-plane, not
just its real boundary. This is deduced from the complex-frequency bulk KG
current and rules out oscillatory growing modes for every real Robin coupling. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology ComplexConjugate
noncomputable section

lemma flux_endpoint_gap {J:ℝ→ℝ}{A:ℝ}(M:AntitoneOn J (Ioo 0 1))(L:Tendsto J (𝓝[>]0) (𝓝 A))(R:Tendsto J (𝓝[<]1) (𝓝 0))
    (D:∃u∈Ioo (0:ℝ) 1,deriv J u<0):0<A:=by
  have B {u:ℝ}(H:u∈Ioo 0 1):J u≤A:=by
    apply ge_of_tendsto L;filter_upwards [Ioo_mem_nhdsGT H.1] with v V using M ⟨V.1,V.2.trans H.2⟩ H V.2.le
  have E {u:ℝ}(H:u∈Ioo 0 1):0≤J u:=by
    apply le_of_tendsto R;filter_upwards [Ioo_mem_nhdsLT H.2] with v V using M H ⟨H.1.trans V.1,V.2⟩ V.1.le
  by_contra! Z;obtain ⟨u,H,P⟩:=D
  have C:J =ᶠ[𝓝 u] fun _=>0:=by filter_upwards [isOpen_Ioo.mem_nhds H] with v V using le_antisymm ((B V).trans Z) (E V)
  rw[C.deriv_eq,deriv_const] at P;exact lt_irrefl _ P

lemma ingoing_not_zero {s xi:ℝ}{ω:ℂ}(S:0<s)(U:s<1)(W:0<ω.im):∃u∈Ioo (0:ℝ) 1,thermalField s xi ω u≠0:=by
  obtain ⟨A,B⟩:=upper_real_parts s xi ω
  have H:=incoming_horizon (a:=aMode s xi ω) (b:=bMode s xi ω) (by linarith) (by linarith) S (horizonExp ω) (betaMinus s)
  have E:∀ᶠ u in 𝓝[<](1:ℝ),thermalField s xi ω u/posPower (horizonExp ω) (1-u)≠0:=H.1.eventually_ne H.2
  have M:∀ᶠ u:ℝ in 𝓝[<]1,u∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨u,H0,H1⟩:=(M.and E).exists
  exact ⟨u,H0,fun C=>by rw[C,zero_div] at H1;exact H1 rfl⟩

theorem retarded_quadrant {s xi:ℝ}{ω:ℂ}(S:0<s)(U:s<1)(W:0<ω.im)(R:0<ω.re):0<(green s xi ω).im:=by
  let a:=aMode s xi ω;let b:=bMode s xi ω;let F:=thermalField s xi ω
  have X:0<a.re:=by unfold a;rw[(upper_real_parts _ _ _).1];linarith
  have Y:0<b.re:=by unfold b;rw[(upper_real_parts _ _ _).2];linarith
  have D(u:ℝ)(H:u∈Ioo 0 1):HasDerivAt (inwardFlux F) (-(ω.re*ω.im)*radialDensity F u) u:=by
    have V:=weighted_regular (horizonExp ω) (betaMinus s) (eulerMode a b s) (fun t ht=>(euler_jets X.le Y S ht.1).1.differentiableAt) H (euler_jets X.le Y S H.1).2.differentiableAt
    exact complex_current_deriv H V.1 V.2 (thermal_compact_solution S U W H)
  have M:AntitoneOn (inwardFlux F) (Ioo 0 1):=antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 1)
    (fun u H=>(D u H).continuousAt.continuousWithinAt) (fun u H=>(D u (interior_subset H)).hasDerivWithinAt)
    (fun u H=>mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos R W).le) (radialDensity_nonneg F (interior_subset H)))
  have K:∃u∈Ioo (0:ℝ) 1,deriv (inwardFlux F) u<0:=by
    obtain ⟨u,H,P⟩:=ingoing_not_zero (xi:=xi) S U W
    exact ⟨u,H,(D u H).deriv ▸ mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos R W)) (radialDensity_pos F H P)⟩
  have J:=flux_endpoint_gap M (boundary_current (horizonExp ω) X.le Y S U) (UHP_horizon_zero W (betaMinus s) X.le Y S) K
  rw[area_division _ _ (sourceDatum_ne Y S)] at J;change 0<2*s*(Complex.normSq (sourceDatum a b s)*(responseDatum a b s/sourceDatum a b s).im) at J
  have E:responseDatum a b s/sourceDatum a b s=green s xi ω:=upper_response_ratio S U W
  rw[E] at J;exact pos_of_mul_pos_right (pos_of_mul_pos_right J (by positivity)) (Complex.normSq_nonneg _)

lemma retarded_conjugate (s xi:ℝ)(ω:ℂ):green s xi (-conj ω)=conj (green s xi ω):=by
  have A:aMode s xi (-conj ω)=conj (bMode s xi ω):=by unfold aMode bMode gaussA gaussB horizonExp;simp only[map_add,map_sub,map_div₀,map_ofNat,map_mul,map_neg,map_one,Complex.conj_I,Complex.conj_ofReal];ring
  have B:bMode s xi (-conj ω)=conj (aMode s xi ω):=by unfold aMode bMode gaussA gaussB horizonExp;simp only[map_add,map_sub,map_div₀,map_ofNat,map_mul,map_neg,map_one,Complex.conj_I,Complex.conj_ofReal];ring
  rw[green_product,green_product,A,B,ratioC_conj,ratioC_conj,map_mul,map_mul,Complex.conj_ofReal];ring

theorem real_robin_pure_imaginary {s xi κ:ℝ}{ω:ℂ}(S:0<s)(U:s<1)(W:0<ω.im)(H:robinDen s κ xi ω=0):ω.re=0:=by
  have E:green s xi ω=(κ:ℂ):=(robinDen_zero_iff S U W).mp H
  rcases lt_trichotomy ω.re 0 with N|N|N
  · have X:0<(-conj ω).im:=by simpa using W
    have Z:0<(-conj ω).re:=by simpa using N
    have R:=retarded_quadrant (xi:=xi) S U X Z;rw[retarded_conjugate,E,Complex.conj_ofReal,Complex.ofReal_im] at R;exact False.elim (lt_irrefl _ R)
  · exact N
  · have R:=retarded_quadrant (xi:=xi) S U W N;rw[E,Complex.ofReal_im] at R;exact False.elim (lt_irrefl _ R)

#print axioms retarded_quadrant
#print axioms real_robin_pure_imaginary
end
end AdS4CFT3.Scalar.Thermal
