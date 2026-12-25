import AdS4CFT3.HydroElectricRNFiniteKMixedPositiveReal
import AdS4CFT3.HydroElectricRNFiniteKSchwarzReality
/-!
# Exact static fixed-metric transverse Maxwell response

At s=0 the unweighted energy identity for the mixed axial
solution has the same positive deformation as the causal
s-weighted identity. At unit transverse gauge source and
zero invariant metric source the UV flux is Re G_AA.
It is strictly negative and real by the actual static Ward
normalization. This is the sign relevant to the static
magnetic source chart, not a dynamic conductivity at ω=0.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def mixedStaticFlux (a:ℝ) (Y P A Q:ℝ→ℂ) (u:ℝ):ℝ:=
  dot (Y u) (P u-(d a u:ℂ)*Y u)+dot (A u) (Q u)

theorem mixed_static_energyD {a K m u:ℝ} {Y P A Q:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (charge:m^2=4*a*K)
    (B:MixedSch a K m 0 Y P A Q) (U:u∈Ioo 0 1):
    HasDerivAt (mixedStaticFlux a Y P A Q)
      (mixedEnergyDensity a K m u 0 (Y u) (P u) (A u) (Q u)) u:=by
  have F:=exterior_positive ha hot ⟨U.1.le,U.2⟩
  have dY:=B.fieldY u U
  have dA:=B.fieldA u U
  have D:= (B.momY u U).fun_sub ((dD (a:=a) U.1.ne').ofReal_comp.fun_mul dY)
  apply ((dotD dY D).fun_add (dotD dA (B.momA u U))).congr_deriv
  unfold mixedEnergyDensity dot d dd mixY mixA V c0
  simp only [Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_div,pow_two]
  norm_num
  push_cast
  field_simp [F.ne',U.1.ne',K0.ne']
  unfold fp
  linear_combination (norm:=ring) -(f a u)*u^4*((A u).re^2+(A u).im^2)*charge

lemma mixed_static_monotone {a K m:ℝ} {Y P A Q:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (charge:m^2=4*a*K) (B:MixedSch a K m 0 Y P A Q):
    MonotoneOn (mixedStaticFlux a Y P A Q) (Ioo 0 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro u U;exact (mixed_static_energyD ha hot K0 charge B U).continuousAt.continuousWithinAt
  · intro u U;exact (mixed_static_energyD ha hot K0 charge B (interior_subset U)).differentiableAt.differentiableWithinAt
  · intro u U;rw [interior_Ioo] at U
    rw [(mixed_static_energyD ha hot K0 charge B U).deriv]
    exact mixedEnergy_nonneg (exterior_positive ha hot ⟨U.1.le,U.2⟩) K0

theorem mixed_static_uv {a K m:ℝ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (B:MixedEF a K m 0 Y DY A DA)
    (ys:Y 0=0) (as:A 0=1):
    Tendsto (mixedStaticFlux a (fieldSch a 0 Y) (momSch a 0 Y DY)
      (fieldSch a 0 A) (momSch a 0 A DA)) (𝓝[>](0:ℝ)) (𝓝 (canonical 0 A DA).re):=by
  have E:=phase_boundary ha hot (0:ℂ)
  have y:=end_left B.fieldC
  rw [ys] at y
  have FY:Tendsto (fieldSch a 0 Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
    change Tendsto (fun x=>phase a 0 x*Y x) _ _
    simpa only [mul_zero] using E.mul y
  have FA:Tendsto (fieldSch a 0 A) (𝓝[>](0:ℝ)) (𝓝 1):=by
    change Tendsto (fun x=>phase a 0 x*A x) _ _
    simpa only [one_mul,as] using E.mul (end_left B.photonC)
  have F:Tendsto (fun u:ℝ=>(f a u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    have f0:(f a 0:ℂ)=1:=by simp [f]
    simpa only [f0] using (fp_is_deriv a 0).ofReal_comp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have S:=E.mul ((boundary_preMomentum (a:=a) (s:=0) B.fieldC B.shearC ys).sub
    (F.mul (mixed_uv_shear_ratio B ys)))
  have PY:Tendsto (fun u=>momSch a 0 Y DY u-(d a u:ℂ)*fieldSch a 0 Y u)
      (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [shiftedSch,one_mul,sub_self,mul_zero] using S
  have PA:=boundary_mom_limit (s:=0) ha hot B.photonC B.electricC
  have H:=dot_limit FY PY
  have Q:=dot_limit FA PA
  change Tendsto (fun u=>dot (fieldSch a 0 Y u) (momSch a 0 Y DY u-(d a u:ℂ)*fieldSch a 0 Y u)+
    dot (fieldSch a 0 A u) (momSch a 0 A DA u)) _ _
  simpa [dot] using H.add Q

theorem mixed_static_tip {a K m:ℝ} {Y DY A DA:ℝ→ℂ}
    (B:MixedEF a K m 0 Y DY A DA):
    Tendsto (mixedStaticFlux a (fieldSch a 0 Y) (momSch a 0 Y DY)
      (fieldSch a 0 A) (momSch a 0 A DA)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have E:(phase a 0)=fun _=>1:=by funext u;simp [phase]
  have FY:Tendsto (fieldSch a 0 Y) (𝓝[<](1:ℝ)) (𝓝 (Y 1)):=by
    change Tendsto (fun x=>phase a 0 x*Y x) _ _
    simpa [E] using end_right B.fieldC
  have FA:Tendsto (fieldSch a 0 A) (𝓝[<](1:ℝ)) (𝓝 (A 1)):=by
    change Tendsto (fun x=>phase a 0 x*A x) _ _
    simpa [E] using end_right B.photonC
  have PY:Tendsto (fun u=>momSch a 0 Y DY u-(d a u:ℂ)*fieldSch a 0 Y u)
      (𝓝[<](1:ℝ)) (𝓝 0):=by
    simp only [shiftedSch,E,one_mul]
    simpa only [neg_zero,zero_mul] using shift_tip (a:=a) (s:=0) B.fieldC B.shearC
  have PA:Tendsto (momSch a 0 A DA) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (fun x=>phase a 0 x*preMomentum a 0 A DA x) _ _
    simpa only [E,one_mul,neg_zero,zero_mul] using tip_preMomentum (a:=a) (s:=0) B.photonC B.electricC
  change Tendsto (fun u=>dot (fieldSch a 0 Y u) (momSch a 0 Y DY u-(d a u:ℂ)*fieldSch a 0 Y u)+
    dot (fieldSch a 0 A u) (momSch a 0 A DA u)) _ _
  simpa [dot] using (dot_limit FY PY).add (dot_limit FA PA)

theorem mixed_static_strict {a K m:ℝ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (charge:m^2=4*a*K)
    (B:MixedEF a K m 0 Y DY A DA) (ys:Y 0=0) (as:A 0=1):
    (canonical 0 A DA).re<0:=by
  let F:=mixedStaticFlux a (fieldSch a 0 Y) (momSch a 0 Y DY)
    (fieldSch a 0 A) (momSch a 0 A DA)
  have W:=mixedSchwarz ha hot B
  have mono:=mixed_static_monotone ha hot K0 charge W
  have UV:=mixed_static_uv ha hot B ys as
  have IR:=mixed_static_tip B
  have nn:∀u∈Ioo (0:ℝ) 1,(canonical 0 A DA).re≤F u:=by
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
  have n:(canonical 0 A DA).re≤0:=(nn _ w).trans (nonpos _ w)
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
    have an:fieldSch a 0 A u≠0:=mul_ne_zero (Complex.exp_ne_zero _) az
    have E:=mixed_static_energyD ha hot K0 charge W U
    have p:=mixedEnergy_strict (m:=m) (s:=0)
      (y:=fieldSch a 0 Y u) (p:=momSch a 0 Y DY u) (A:=fieldSch a 0 A u) (q:=momSch a 0 A DA u)
      (exterior_positive ha hot ⟨U.1.le,U.2⟩) K0 (Or.inr an)
    exact p.ne' (E.unique d)
  have T:Tendsto A (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U using (fieldzero u U).symm
  exact one_ne_zero (as.symm.trans (tendsto_nhds_unique (end_left B.photonC) T))

theorem transverse_static_negative {a K:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K):
    (AA a K (plusResponse (K:=K) (s:=0) ha hot (by simp))
      (minusResponse (K:=K) (s:=0) ha hot (by simp))).re<0:=by
  let m:=Real.sqrt (4*a*K)
  have ch:m^2=4*a*K:=Real.sq_sqrt (by positivity)
  obtain ⟨Y,DY,A,DA,B,ys,as,_⟩:=complete_mixed_dirichlet ha hot K0 ch (s:=0) (by simp) 0 1
  have E:=mixed_static_strict ha hot K0 ch B ys as
  have R:canonical 0 A DA=AA a K (plusResponse (K:=K) (s:=0) ha hot (by simp))
      (minusResponse (K:=K) (s:=0) ha hot (by simp)):=by
    have t:=(actual_response_matrix ha hot K0 ch (by simp) B).2
    simpa [ys,as] using t
  rw [R] at E;exact E

theorem transverse_static_real {a K:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K):
    (AA a K (plusResponse (K:=K) (s:=0) ha hot (by simp))
      (minusResponse (K:=K) (s:=0) ha hot (by simp))).im=0:=by
  have p:=euclidean_green_real ha hot K0 (roots ha K0.le).1 (show (0:ℝ)≤0 by rfl)
  have m:=euclidean_green_real ha hot K0 (roots ha K0.le).2 (show (0:ℝ)≤0 by rfl)
  have P: (plusResponse (K:=K) (s:=0) ha hot (by simp)).im=0:=by
     simp only [Complex.ofReal_zero] at p
     rw [actual_green ha hot K0 (roots ha K0.le).1 (show (0:ℂ)∈closedRight by simp [closedRight])] at p
     exact p
  have M: (minusResponse (K:=K) (s:=0) ha hot (by simp)).im=0:=by
     simp only [Complex.ofReal_zero] at m
     rw [actual_green ha hot K0 (roots ha K0.le).2 (show (0:ℂ)∈closedRight by simp [closedRight])] at m
     exact m
  unfold AA
  rw [Complex.div_ofReal_im]
  simp [Complex.sub_im,Complex.mul_im,P,M]

end AdS4CFT3.Planar.Hydro.FiniteKStability
