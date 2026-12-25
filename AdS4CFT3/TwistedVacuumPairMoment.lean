import AdS4CFT3.TwistedVacuumForceMoment
/-! # Exact angular dependence of the genuine pair-potential mass
The zeroth spatial moment of H is π/2 ((π/2)^2−α^2). Its additive
constant is fixed by a dominated limit at the angular wall; it is not
calibrated against the trial action or gravity coefficient. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real MeasureTheory Set Filter
open scoped Topology
theorem potential_cont {a:ℝ}(ha:angle a):Continuous (fun s=>potential s a):=continuous_iff_continuousAt.mpr (fun s=>(potential_s s ha).continuousAt)
theorem potential_int {a:ℝ}(ha:angle a)(s:ℝ):IntegrableOn (fun t=>potential t a) (Ioi s):=by
  apply ((integrableOn_exp_neg_Ioi s).const_mul maj).mono' (potential_cont ha).aestronglyMeasurable
  exact Eventually.of_forall (fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (potential_bounds t ha).1];exact (potential_bounds t ha).2)
def pairMass (a:ℝ):ℝ:=∫s:ℝ in Ioi 0,potential s a
theorem pairMass_deriv {a:ℝ}(ha:angle a):HasDerivAt pairMass (-(Real.pi*a)) a:=by
  let m:=Real.cos a/2;have m0:0<m:=by dsimp [m];linarith [Real.cos_pos_of_mem_Ioo ha]
  let U:=Ioo (-(Real.pi/2)) (Real.pi/2) ∩ {x:ℝ|m<Real.cos x}
  have hU:U∈𝓝 a:=inter_mem (isOpen_Ioo.mem_nhds ha) (isOpen_lt continuous_const Real.continuous_cos |>.mem_nhds (by dsimp [m];linarith [Real.cos_pos_of_mem_Ioo ha]))
  let μ:=volume.restrict (Ioi (0:ℝ))
  have d:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun u t=>potential t u) (F':=fun u t=> -A t u) (bound:=fun t=>4/m^2*Real.exp (-t)) (μ:=μ) hU
    (by filter_upwards [hU] with u hu;exact (potential_cont hu.1).aestronglyMeasurable) (potential_int ha 0) (A_cont ha).neg.aestronglyMeasurable
    (Eventually.of_forall fun t u hu=>by simpa only [norm_neg,Real.norm_eq_abs] using A_bound m0 hu.2.le hu.1 t)
    ((integrableOn_exp_neg_Ioi 0).const_mul (4/m^2)) (Eventually.of_forall fun t u hu=>potential_a t hu.1)
  apply d.2.congr_deriv;rw [integral_neg];exact congrArg Neg.neg (force_mass_exact ha)
theorem angle_near_wall:∀ᶠ a in 𝓝[<] (Real.pi/2),angle a:=by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show -(Real.pi/2)<Real.pi/2 by linarith [Real.pi_pos])),self_mem_nhdsWithin] with a lo hi
  exact ⟨lo,hi⟩
theorem ell_wall {s:ℝ}(hp:0<s):Tendsto (ell s) (𝓝[<] (Real.pi/2)) (𝓝 0):=by
  have sh:0<Real.sinh s:=Real.sinh_pos_iff.mpr hp
  have Cnt:Continuous (fun a=>2*Real.arctan (Real.cos a/Real.sinh s)):=by fun_prop
  have q:=Cnt.continuousAt (x:=Real.pi/2) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (Real.pi/2)))
  have eq:ell s=ᶠ[𝓝[<] (Real.pi/2)] (fun a=>2*Real.arctan (Real.cos a/Real.sinh s)):=by
    filter_upwards [angle_near_wall] with a ha
    have E:=Real.arctan_inv_of_pos (div_pos sh (Real.cos_pos_of_mem_Ioo ha));rw [inv_div] at E;unfold ell;linarith
  simpa only [Real.cos_pi_div_two,zero_div,Real.arctan_zero,mul_zero] using q.congr' eq.symm
theorem potential_wall {s:ℝ}(hs:0≤s):Tendsto (potential s) (𝓝[<] (Real.pi/2)) (𝓝 0):=by
  let μ:=volume.restrict (Ioi s)
  have D:=tendsto_integral_filter_of_dominated_convergence (F:=fun a t=>ell t a) (f:=fun _=>(0:ℝ)) (μ:=μ) (fun t=>maj*Real.exp (-t))
    (Eventually.of_forall fun a=>(ell_cont a).aestronglyMeasurable)
    (angle_near_wall.mono fun a ha=>Eventually.of_forall fun t=>by rw [Real.norm_eq_abs,abs_of_pos (ell_pos t ha)];exact ell_exp_bound t ha)
    ((integrableOn_exp_neg_Ioi s).const_mul maj)
    (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht;exact ell_wall (hs.trans_lt ht))
  have f:(fun n=>∫t,ell t n ∂μ)=potential s:=rfl
  rw [f] at D;simpa only [integral_zero] using D
theorem pairMass_wall:Tendsto pairMass (𝓝[<] (Real.pi/2)) (𝓝 0):=by
  let μ:=volume.restrict (Ioi (0:ℝ))
  have D:=tendsto_integral_filter_of_dominated_convergence (F:=fun a t=>potential t a) (f:=fun _=>(0:ℝ)) (μ:=μ) (fun t=>maj*Real.exp (-t))
    (angle_near_wall.mono fun _ ha=>(potential_cont ha).aestronglyMeasurable)
    (angle_near_wall.mono fun _ ha=>Eventually.of_forall fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (potential_bounds t ha).1];exact (potential_bounds t ha).2)
    ((integrableOn_exp_neg_Ioi 0).const_mul maj)
    (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht;exact potential_wall ht.le)
  have f:(fun n=>∫t,potential t n ∂μ)=pairMass:=rfl
  rw [f] at D;simpa only [integral_zero] using D
theorem pair_mass_exact {a:ℝ}(ha:angle a):pairMass a=Real.pi/2*((Real.pi/2)^2-a^2):=by
  have d(u:ℝ)(hu:angle u):HasDerivAt (fun x=>pairMass x+Real.pi/2*x^2) 0 u:=by
    apply ((pairMass_deriv hu).add (((hasDerivAt_id' u).pow 2).const_mul (Real.pi/2))).congr_deriv;ring
  have eq(u:ℝ)(hu:angle u):pairMass u+Real.pi/2*u^2=pairMass 0:=by simpa only [zero_pow (by decide:2≠0),mul_zero,add_zero] using eq_on_angle_of_zero d hu angle_zero
  have l:Tendsto (fun u:ℝ=>u) (𝓝[<] (Real.pi/2)) (𝓝 (Real.pi/2)):=tendsto_id.mono_left nhdsWithin_le_nhds
  have H:=pairMass_wall.add ((l.pow 2).const_mul (Real.pi/2))
  have Q:Tendsto (fun u:ℝ=>pairMass u+Real.pi/2*u^2) (𝓝[<] (Real.pi/2)) (𝓝 (pairMass 0)):=
    tendsto_const_nhds.congr' (angle_near_wall.mono fun u hu=>(eq u hu).symm)
  have z:=tendsto_nhds_unique H Q;linarith [eq a ha]
#print axioms pair_mass_exact
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

