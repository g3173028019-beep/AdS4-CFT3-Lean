import AdS4CFT3.HydroElectricRNFiniteKMixedInteriorEnergy
import AdS4CFT3.HydroElectricRNFiniteKResponseMatrix
/-!
# Actual finite-momentum Maxwell admittance is positive-real

With invariant metric source exactly zero and unit Maxwell
potential, the true coupled transverse solution has UV energy
Re(conj s G_AA), because the metric boundary flux vanishes.
The strictly positive mixed bulk energy and vanishing causal
tip flux imply Re(G_AA/(-s))>0 in the open right Laplace domain.
This does not presume positive-real behaviour of either axial
eigenresponse separately, which would use the wrong UV energy.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

lemma mixed_flux_monotone {a K m:ℝ} {s:ℂ} {Y P A Q:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (charge:m^2=4*a*K) (B:MixedSch a K m s Y P A Q)
    (causal:0≤s.re):MonotoneOn (mixedEnergyFlux a s Y P A Q) (Ioo 0 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro u U;exact (mixed_energyD ha hot K0 charge B U).continuousAt.continuousWithinAt
  · intro u U;exact (mixed_energyD ha hot K0 charge B (interior_subset U)).differentiableAt.differentiableWithinAt
  · intro u U;rw [interior_Ioo] at U
    rw [(mixed_energyD ha hot K0 charge B U).deriv]
    exact mul_nonneg causal (mixedEnergy_nonneg (exterior_positive ha hot ⟨U.1.le,U.2⟩) K0)

lemma mixed_uv_shear_ratio {a K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (B:MixedEF a K m s Y DY A DA) (src:Y 0=0):
    Tendsto (quotient Y) (𝓝[>](0:ℝ)) (𝓝 (DY 0)):=by
  have der:Tendsto (deriv Y) (𝓝[>](0:ℝ)) (𝓝 (DY 0)):=by
    apply (end_left B.shearC).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    obtain ⟨_,_,d,_,_,_,_,_⟩:=B.equation u U
    exact d.deriv.symm
  have b:HasDerivWithinAt Y (DY 0) (Ici 0) 0:=
    hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun u U=>(B.equation u U).choose_spec.choose_spec.1.differentiableAt.differentiableWithinAt)
      ((B.fieldC 0 (by norm_num)).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) der
  have e:Tendsto (slope Y 0) (𝓝[>](0:ℝ)) (𝓝 (DY 0)):=
    (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0:ℝ)∉Ioi 0)).mp (b.mono Ioi_subset_Ici_self)
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with u U
  simp [slope,quotient,src,Complex.real_smul]

theorem mixed_uv_energy {a K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (B:MixedEF a K m s Y DY A DA)
    (ys:Y 0=0) (as:A 0=1):
    Tendsto (mixedEnergyFlux a s (fieldSch a s Y) (momSch a s Y DY)
      (fieldSch a s A) (momSch a s A DA)) (𝓝[>](0:ℝ)) (𝓝 (dot s (canonical s A DA))) :=by
  have E:=phase_boundary ha hot s
  have y:=end_left B.fieldC
  rw [ys] at y
  have FY:Tendsto (fieldSch a s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
    change Tendsto (fun x=>phase a s x*Y x) _ _
    simpa only [mul_zero] using E.mul y
  have FA:Tendsto (fieldSch a s A) (𝓝[>](0:ℝ)) (𝓝 1):=by
    change Tendsto (fun x=>phase a s x*A x) _ _
    simpa only [one_mul,as] using E.mul (end_left B.photonC)
  have F:Tendsto (fun u:ℝ=>(f a u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    have f0:(f a 0:ℂ)=1:=by simp [f]
    simpa only [f0] using (fp_is_deriv a 0).ofReal_comp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have S:=E.mul ((boundary_preMomentum (a:=a) (s:=s) B.fieldC B.shearC ys).sub
    (F.mul (mixed_uv_shear_ratio B ys)))
  have PY:Tendsto (fun u=>momSch a s Y DY u-(d a u:ℂ)*fieldSch a s Y u)
      (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [shiftedSch,one_mul,sub_self,mul_zero] using S
  have PA:=boundary_mom_limit (s:=s) ha hot B.photonC B.electricC
  have H: Tendsto (fun u=>dot (s*fieldSch a s Y u) (momSch a s Y DY u-(d a u:ℂ)*fieldSch a s Y u))
      (𝓝[>](0:ℝ)) (𝓝 0):=by simpa [dot] using dot_limit (FY.const_mul s) PY
  have Q:=dot_limit (FA.const_mul s) PA
  simp only [mul_one] at Q
  change Tendsto (fun u=>dot (s*fieldSch a s Y u) (momSch a s Y DY u-(d a u:ℂ)*fieldSch a s Y u)+
    dot (s*fieldSch a s A u) (momSch a s A DA u)) _ _
  simpa only [zero_add] using H.add Q

theorem mixed_tip_energy {a K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hs:0<s.re) (B:MixedEF a K m s Y DY A DA):
    Tendsto (mixedEnergyFlux a s (fieldSch a s Y) (momSch a s Y DY)
      (fieldSch a s A) (momSch a s A DA)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have E:=phase_decay ha hot hs
  have FY:Tendsto (fieldSch a s Y) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (fun x=>phase a s x*Y x) _ _
    simpa only [zero_mul] using E.mul (end_right B.fieldC)
  have FA:Tendsto (fieldSch a s A) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (fun x=>phase a s x*A x) _ _
    simpa only [zero_mul] using E.mul (end_right B.photonC)
  have PY:Tendsto (fun u=>momSch a s Y DY u-(d a u:ℂ)*fieldSch a s Y u)
      (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa only [shiftedSch,zero_mul] using E.mul (shift_tip (a:=a) (s:=s) B.fieldC B.shearC)
  have PA:Tendsto (momSch a s A DA) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (fun x=>phase a s x*preMomentum a s A DA x) _ _
    simpa only [zero_mul] using E.mul (tip_preMomentum (a:=a) (s:=s) B.photonC B.electricC)
  have H:=dot_limit (FY.const_mul s) PY
  have Q:=dot_limit (FA.const_mul s) PA
  change Tendsto (fun u=>dot (s*fieldSch a s Y u) (momSch a s Y DY u-(d a u:ℂ)*fieldSch a s Y u)+
    dot (s*fieldSch a s A u) (momSch a s A DA u)) _ _
  simpa [dot] using H.add Q

theorem mixed_uv_strict {a K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (charge:m^2=4*a*K) (hs:0<s.re)
    (B:MixedEF a K m s Y DY A DA) (ys:Y 0=0) (as:A 0=1):
    dot s (canonical s A DA)<0:=by
  let F:=mixedEnergyFlux a s (fieldSch a s Y) (momSch a s Y DY)
    (fieldSch a s A) (momSch a s A DA)
  have W:=mixedSchwarz ha hot B
  have mono:=mixed_flux_monotone ha hot K0 charge W hs.le
  have UV:=mixed_uv_energy ha hot B ys as
  have IR:=mixed_tip_energy ha hot hs B
  have nn:∀u∈Ioo (0:ℝ) 1,dot s (canonical s A DA)≤F u:=by
    intro u U
    apply le_of_tendsto UV
    filter_upwards [Ioo_mem_nhdsGT U.1] with x X
    exact mono ⟨X.1,X.2.trans U.2⟩ U X.2.le
  have nonpos:∀u∈Ioo (0:ℝ) 1,F u≤0:=by
    intro u U
    apply ge_of_tendsto IR
    filter_upwards [Ioo_mem_nhdsLT U.2] with x X
    exact mono U ⟨U.1.trans X.1,X.2⟩ X.1.le
  have w:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  have n:dot s (canonical s A DA)≤0:=(nn _ w).trans (nonpos _ w)
  by_contra! h
  have eq:=le_antisymm n h
  have z:∀u∈Ioo (0:ℝ) 1,F u=0:=by
    intro u U
    have p:=nn u U;rw [eq] at p;exact le_antisymm (nonpos u U) p
  have fieldzero:∀u∈Ioo (0:ℝ) 1,A u=0:=by
    intro u U
    have d:HasDerivAt F 0 u:=by
      apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds U.1 U.2] with x X using z x X
    by_contra az
    have an:fieldSch a s A u≠0:=mul_ne_zero (Complex.exp_ne_zero _) az
    have E:=mixed_energyD ha hot K0 charge W U
    have p:=mixedEnergy_strict (m:=m) (s:=s)
      (y:=fieldSch a s Y u) (p:=momSch a s Y DY u) (A:=fieldSch a s A u) (q:=momSch a s A DA u)
      (exterior_positive ha hot ⟨U.1.le,U.2⟩) K0 (Or.inr an)
    exact (mul_pos hs p).ne' (E.unique d)
  have T:Tendsto A (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U using (fieldzero u U).symm
  exact one_ne_zero (as.symm.trans (tendsto_nhds_unique (end_left B.photonC) T))

theorem transverse_positive_real {a K:ℝ} {s:ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (hs:0<s.re):
    0<(AA a K (plusResponse (K:=K) ha hot hs.le) (minusResponse (K:=K) ha hot hs.le)/(-s)).re:=by
  let m:=Real.sqrt (4*a*K)
  have ch:m^2=4*a*K:=Real.sq_sqrt (by positivity)
  obtain ⟨Y,DY,A,DA,B,ys,as,_⟩:=complete_mixed_dirichlet ha hot K0 ch hs.le 0 1
  have E:=mixed_uv_strict ha hot K0 ch hs B ys as
  have R:canonical s A DA=AA a K (plusResponse (K:=K) ha hot hs.le) (minusResponse (K:=K) ha hot hs.le):=by
    have t:=(actual_response_matrix ha hot K0 ch hs.le B).2
    simpa [ys,as] using t
  rw [R] at E
  let G:=AA a K (plusResponse (K:=K) ha hot hs.le) (minusResponse (K:=K) ha hot hs.le)
  have sn:s≠0:=fun z=>by rw [z,Complex.zero_re] at hs;exact (lt_irrefl _ hs)
  have D:0<normSq s:=lt_of_le_of_ne (normSq_nonneg _) (fun z=>sn (normSq_eq_zero.mp z.symm))
  have e:(G/(-s)).re= -dot s G/normSq s:=by
    rw [Complex.div_re]
    simp only [Complex.neg_re,Complex.neg_im,Complex.normSq_neg,dot]
    ring
  change 0<(G/(-s)).re
  rw [e]
  exact div_pos (neg_pos.mpr E) D

end AdS4CFT3.Planar.Hydro.FiniteKStability
