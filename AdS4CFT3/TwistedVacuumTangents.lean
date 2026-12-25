import AdS4CFT3.TwistedVacuumPotential
/-! # Genuine saddle inequalities for the exact pair interaction
The angular derivative interchanges with the improper tail integral by
a uniform local exponential majorant. The radial FTC and the spherical
Maxwell relation recover exactly the two original Bethe forces. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Set Filter MeasureTheory
open scoped Topology
theorem potential_s (s:ℝ){a:ℝ}(ha:angle a):HasDerivAt (fun t=>potential t a) (-ell s a) s:=by
  have c:=ell_cont a
  have e(t:ℝ):potential t a=potential 0 a-(∫x in (0:ℝ)..t,ell x a):=by
    have H:=intervalIntegral.integral_Ioi_sub_Ioi' (ell_int 0 ha) (ell_int t ha)
    change potential 0 a-potential t a=_ at H;linarith
  have d:=intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (0:ℝ) s) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  exact (d.const_sub (potential 0 a)).congr_of_eventuallyEq (Eventually.of_forall e)
theorem potential_a (s:ℝ){a:ℝ}(ha:angle a):HasDerivAt (potential s) (-A s a) a:=by
  let m:=Real.cos a/2
  have m0:0<m:=by dsimp [m];linarith [Real.cos_pos_of_mem_Ioo ha]
  let U:=Ioo (-(Real.pi/2)) (Real.pi/2) ∩ {x:ℝ|m<Real.cos x}
  have hU:U∈𝓝 a:=inter_mem (isOpen_Ioo.mem_nhds ha) (isOpen_lt continuous_const Real.continuous_cos |>.mem_nhds (by dsimp [m];linarith [Real.cos_pos_of_mem_Ioo ha]))
  let μ:=volume.restrict (Ioi s)
  have cm(u:ℝ)(hu:angle u):Continuous (fun t=>crossK t u):=by
    unfold crossK;apply Continuous.div (by fun_prop) (by unfold delta;fun_prop) (fun t=>(delta_pos t hu).ne')
  have D:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun u t=>ell t u) (F':=fun u t=>crossK t u) (bound:=fun t=>4/m^2*Real.exp (-t)) (μ:=μ) hU
    (Eventually.of_forall fun u=>(ell_cont u).aestronglyMeasurable) (ell_int s ha) (cm a ha).aestronglyMeasurable
    (Eventually.of_forall fun t u hu=>by rw [Real.norm_eq_abs];exact cross_bound m0 hu.2.le hu.1 t)
    ((integrableOn_exp_neg_Ioi s).const_mul (4/m^2))
    (Eventually.of_forall fun t u hu=>deriv_ell_a t hu.1)
  have E:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=s) (fun t _=>deriv_A_s t ha) D.1 (A_infty ha)
  exact D.2.congr_deriv (by simpa only [μ,zero_sub] using E)
private theorem support {f g:ℝ→ℝ}{U:Set ℝ}(c:OrdConnected U)(d:∀x∈U,HasDerivAt f (g x) x)(m:MonotoneOn g U)
    {x y:ℝ}(hx:x∈U)(hy:y∈U):f x+g x*(y-x)≤f y:=by
  have core {a b:ℝ}(ha:a∈U)(hb:b∈U)(h:a<b):g a*(b-a)≤f b-f a ∧ f b-f a≤g b*(b-a):=by
    have ic:Icc a b⊆U:=c.out ha hb
    obtain ⟨z,hz,E⟩:=exists_hasDerivAt_eq_slope f g h (fun t ht=>(d t (ic ht)).continuousAt.continuousWithinAt)
      (fun t ht=>d t (ic ⟨ht.1.le,ht.2.le⟩))
    have e:= (eq_div_iff (sub_ne_zero.mpr h.ne')).mp E
    rw [←e];have zu:=ic ⟨hz.1.le,hz.2.le⟩
    exact ⟨mul_le_mul_of_nonneg_right (m ha zu hz.1.le) (sub_nonneg.mpr h.le),mul_le_mul_of_nonneg_right (m zu hb hz.2.le) (sub_nonneg.mpr h.le)⟩
  rcases lt_trichotomy x y with lt|eq|gt
  · linarith [(core hx hy lt).1]
  · subst y;simp
  · linarith [(core hy hx gt).2]
theorem support_r (s t:ℝ){a:ℝ}(ha:angle a):potential s a-ell s a*(t-s)≤potential t a:=by
  have m:MonotoneOn (fun s=> -ell s a) Set.univ:=fun _ _ _ _ st=>neg_le_neg (ell_decreasing ha st)
  have h:=support (f:=fun s=>potential s a) (g:=fun s=> -ell s a) (U:=Set.univ) (inferInstance:OrdConnected (Set.univ:Set ℝ)) (fun s _=>potential_s s ha)
    m (mem_univ s) (mem_univ t)
  linarith
theorem support_a (s:ℝ){a b:ℝ}(ha:angle a)(hb:angle b):potential s b≤potential s a-A s a*(b-a):=by
  have h:=support (f:=fun u=> -potential s u) (g:=A s) (U:=Ioo (-(Real.pi/2)) (Real.pi/2)) inferInstance
    (fun u hu=>by simpa only [Pi.neg_def,neg_neg] using (potential_a s hu).neg)
    (A_increasing s).monotoneOn ha hb
  linarith
theorem ordered_tangent_support {f g:ℝ→ℝ}{U:Set ℝ}(c:OrdConnected U)(d:∀x∈U,HasDerivAt f (g x) x)(m:MonotoneOn g U)
    {x y:ℝ}(hx:x∈U)(hy:y∈U):f x+g x*(y-x)≤f y:=support c d m hx hy
#print axioms support_a
#print axioms support_r
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
