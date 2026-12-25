import AdS4CFT3.HydroElectricRNFiniteKPolarPositiveReal
/-!
# The true static polar Robin response has a definite sign

The static energy, not the frequency-weighted growing-mode
energy, controls the actual unit-Robin field at s=0. Its
UV flux equals Re Y(0), polarity is fixed by the strictly
positive bulk density and zero horizon flux. Reality follows
from true boundary uniqueness under complex conjugation.
This is needed for static magnetic source rotations, which
cannot be represented by division of dynamic E by ω.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

theorem static_response_pos {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c):
    0<(response ha hot K0 rt (s:=0) (by simp)).re:=by
  let C:0≤(0:ℂ).re:=by simp
  obtain ⟨A,src,H⟩:=unit_spec ha hot K0 rt C
  let Y:=unitY ha hot K0 rt C
  let D:=unitD ha hot K0 rt C
  let F:=staticFlux a K c (fieldSch a 0 Y) (momSch a 0 Y D)
  have W:=physical_wave ha hot A
  have mono:=static_monotone ha hot K0 rt W
  have B:=boundary_shift_limit ha hot K0 rt A
  rw [src] at B
  have F0:=boundary_field_limit ha hot A
  have UV:Tendsto F (𝓝[>](0:ℝ)) (𝓝 (Y 0).re):=by
    change Tendsto (fun u=>dot (fieldSch a 0 Y u)
      (shiftMomentum a K c u (fieldSch a 0 Y u) (momSch a 0 Y D u))) _ _
    simpa [dot,Y] using dot_limit F0 B
  have IR:=static_tip ha hot K0 rt A
  have nn:∀u∈Ioo (0:ℝ) 1,(Y 0).re≤F u:=by
    intro u U
    apply le_of_tendsto UV
    filter_upwards [Ioo_mem_nhdsGT U.1] with x X
    exact mono ⟨X.1,X.2.trans U.2⟩ U X.2.le
  have nonpos:∀u∈Ioo (0:ℝ) 1,F u≤0:=by
    intro u U
    apply ge_of_tendsto IR
    filter_upwards [Ioo_mem_nhdsLT U.2] with x X
    exact mono U ⟨U.1.trans X.1,X.2⟩ X.1.le
  have w:(1/2:ℝ)∈Ioo (0:ℝ) 1:=by norm_num
  have n:(Y 0).re≤0:=(nn _ w).trans (nonpos _ w)
  have strict:(Y 0).re<0:=by
    by_contra! h
    have eq:(Y 0).re=0:=le_antisymm n h
    have z:∀u∈Ioo (0:ℝ) 1,F u=0:=by
      intro u U
      have p:=nn u U;rw [eq] at p;exact le_antisymm (nonpos u U) p
    have fieldzero:∀u∈Ioo (0:ℝ) 1,Y u=0:=by
      intro u U
      have d:HasDerivAt F 0 u:=by
        apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds U.1 U.2] with x X using z x X
      by_contra y
      have yn:fieldSch a 0 Y u≠0:=mul_ne_zero (Complex.exp_ne_zero _) y
      have E:=static_derivative ha hot K0 rt W U
      exact (density_pos (s:=0) ha hot K0 rt U yn).ne' (E.unique d)
    have T:Tendsto Y (𝓝[<](1:ℝ)) (𝓝 0):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U using (fieldzero u U).symm
    exact H (tendsto_nhds_unique (end_right A.fieldC) T)
  unfold response
  rw [Complex.neg_re]
  exact neg_pos.mpr strict

lemma conjugate_jet {Y:ℝ→ℂ} {v:ℂ} {u:ℝ} (D:HasDerivAt Y v u):
    HasDerivAt (fun x=>conj (Y x)) (conj v) u:=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u D

lemma regular_static_conj {a K c:ℝ} {Y D:ℝ→ℂ} (A:Regular a K c 0 Y D):
    Regular a K c 0 (fun u=>conj (Y u)) (fun u=>conj (D u)):=by
  refine ⟨Complex.continuous_conj.comp_continuousOn A.fieldC,
    Complex.continuous_conj.comp_continuousOn A.slopeC,?_⟩
  intro u U;obtain ⟨p,y,d,e⟩:=A.equation u U
  refine ⟨conj p,conjugate_jet y,conjugate_jet d,?_⟩
  have H:=congrArg (fun x:ℂ=>conj x) e
  simpa only [map_zero,map_mul,map_add,map_sub,map_ofNat,Complex.conj_ofReal] using H

theorem static_response_real {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c):
    (response ha hot K0 rt (s:=0) (by simp)).im=0:=by
  let C:0≤(0:ℂ).re:=by simp
  obtain ⟨A,src,_⟩:=unit_spec ha hot K0 rt C
  let Y:=unitY ha hot K0 rt C
  let D:=unitD ha hot K0 rt C
  have B:=regular_static_conj A
  have e:robin K c 0 (fun u=>conj (Y u)) (fun u=>conj (D u))=1:=by
    have p:=congrArg (fun z:ℂ=>conj z) src
    simpa [robin,Y,D,map_add,map_sub,map_mul] using p
  have H:=response_actual ha hot K0 rt C B
  rw [e,one_mul] at H
  unfold response at H ⊢
  have j:=congrArg Complex.im H
  simp only [Complex.neg_im,Complex.conj_im] at j ⊢
  linarith

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
