import AdS4CFT3.HydroElectricRNFiniteKDyonicPotentialContinuation
import AdS4CFT3.HydroElectricRNFiniteKPolarLongitudinalAnalytic
/-!
# Actual laboratory retarded density/current/energy response, including static limit

The frequency-regular gauge-potential chart uses the true
pure-electric Robin density response and coupled axial
Maxwell response curves. The magnetic laboratory determinant
is never zero on Re s≥0, including s=0 by the independent
static energy proof. Therefore the entire lab response in
this chart is holomorphic on Re s>0 and has actual undamped
boundary values, including the static fixed-potential limit.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
open Polar

structure LabFamily where
  a : ℝ
  k : ℝ
  μ : ℝ
  ha : 0<a
  hot : a<3
  hk : k≠0
  C : ℝ
  S : ℝ
  angle : C^2+S^2=1

def LabFamily.l (F:LabFamily) (s:ℂ):ℂ:=
  (densityCurve F.ha.le F.hot (sq_pos_of_ne_zero F.hk) F.μ s).densityElectric
def LabFamily.u (F:LabFamily) (s:ℂ):ℂ:=
  AA F.a (F.k^2) (greenCurve F.a (F.k^2) (rootP F.a (F.k^2)) F.ha.le F.hot s)
    (greenCurve F.a (F.k^2) (rootM F.a (F.k^2)) F.ha.le F.hot s)
def LabFamily.v (F:LabFamily) (s:ℂ):ℂ:=
  -(densityCurve F.ha.le F.hot (sq_pos_of_ne_zero F.hk) F.μ s).densityMetric+
      (F.μ/(2*F.k^2):ℝ)
def LabFamily.w (F:LabFamily) (s:ℂ):ℂ:=
  (F.k^2:ℝ)*(densityCurve F.ha.le F.hot (sq_pos_of_ne_zero F.hk) F.μ s).energyElectric
def LabFamily.t (F:LabFamily) (s:ℂ):ℂ:=
  (densityCurve F.ha.le F.hot (sq_pos_of_ne_zero F.hk) F.μ s).energyMetric
def LabFamily.det (F:LabFamily) (s:ℂ):ℂ:=den (F.l s) (F.u s) F.C F.S
def LabFamily.J0 (F:LabFamily) (atLab ayLab h s:ℂ):ℂ:=
  staticLabDensity F.k (F.l s) (F.u s) (F.v s) F.C F.S atLab ayLab h
def LabFamily.Jy (F:LabFamily) (atLab ayLab h s:ℂ):ℂ:=
  staticLabCurrent F.k (F.l s) (F.u s) (F.v s) F.C F.S atLab ayLab h
def LabFamily.energy (F:LabFamily) (atLab ayLab h s:ℂ):ℂ:=
  staticLabEnergy F.k (F.l s) (F.u s) (F.v s) (F.w s) (F.t s) F.C F.S atLab ayLab h

theorem LabFamily.actual_coefficients (F:LabFamily) {s:ℂ} (H:s∈closedRight):
    F.l s=potentialL F.ha F.hot F.hk H F.μ ∧
    F.u s=potentialU F.ha F.hot F.hk H ∧
    F.v s=potentialV F.ha F.hot F.hk H F.μ ∧
    F.w s=potentialW F.ha F.hot F.hk H F.μ ∧
    F.t s=potentialT F.ha F.hot F.hk H F.μ:=by
  have e:=actual_density_curve F.ha.le F.hot (sq_pos_of_ne_zero F.hk) F.μ H
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold LabFamily.l potentialL;rw [e]
  · unfold LabFamily.u potentialU plusResponse minusResponse
    rw [actual_green F.ha.le F.hot (sq_pos_of_ne_zero F.hk) (roots F.ha.le (sq_nonneg F.k)).1 H,
      actual_green F.ha.le F.hot (sq_pos_of_ne_zero F.hk) (roots F.ha.le (sq_nonneg F.k)).2 H]
  · unfold LabFamily.v potentialV;rw [e]
  · unfold LabFamily.w potentialW;rw [e]
  · unfold LabFamily.t potentialT;rw [e]

theorem LabFamily.det_ne (F:LabFamily) {s:ℂ} (H:s∈closedRight):F.det s≠0:=by
  obtain ⟨l,u,_,_,_⟩:=F.actual_coefficients H
  unfold LabFamily.det;rw [l,u]
  exact potential_den_ne F.ha F.hot F.hk H F.angle

theorem LabFamily.coeff_hol (F:LabFamily):
    DifferentiableOn ℂ F.l openRight ∧ DifferentiableOn ℂ F.u openRight ∧
    DifferentiableOn ℂ F.v openRight ∧ DifferentiableOn ℂ F.w openRight ∧
    DifferentiableOn ℂ F.t openRight:=by
  obtain ⟨t,w,v,l⟩:=density_entries_hol F.ha.le F.hot (sq_pos_of_ne_zero F.hk) F.μ
  have A:=true_green_holomorphic F.ha.le F.hot (sq_pos_of_ne_zero F.hk) (roots F.ha.le (sq_nonneg F.k)).1
  have B:=true_green_holomorphic F.ha.le F.hot (sq_pos_of_ne_zero F.hk) (roots F.ha.le (sq_nonneg F.k)).2
  refine ⟨l,?_,v.neg.add_const _,w.const_mul _,t⟩
  unfold LabFamily.u AA
  exact ((B.const_mul _).sub (A.const_mul _)).div_const _

theorem LabFamily.coeff_closed (F:LabFamily):
    ContinuousOn F.l closedRight ∧ ContinuousOn F.u closedRight ∧ ContinuousOn F.v closedRight ∧
    ContinuousOn F.w closedRight ∧ ContinuousOn F.t closedRight:=by
  obtain ⟨t,w,v,l⟩:=density_entries_closed F.ha.le F.hot (sq_pos_of_ne_zero F.hk) F.μ
  have A:=true_green_closed F.ha.le F.hot (sq_pos_of_ne_zero F.hk) (roots F.ha.le (sq_nonneg F.k)).1
  have B:=true_green_closed F.ha.le F.hot (sq_pos_of_ne_zero F.hk) (roots F.ha.le (sq_nonneg F.k)).2
  refine ⟨l,?_,v.neg.add_const _,w.const_mul _,t⟩
  unfold LabFamily.u AA
  exact ((B.const_mul _).sub (A.const_mul _)).div_const _

/-! Analytic parameter calculus at a fixed k. Abstract coefficients
keep this proof independent of the chosen physical radial solution. -/
theorem lab_hol_core {l u v w t d:ℂ→ℂ} {k C S:ℝ} (hk:k≠0)
    (deq:∀s,d s=den (l s) (u s) C S)
    (L:DifferentiableOn ℂ l openRight) (U:DifferentiableOn ℂ u openRight)
    (V:DifferentiableOn ℂ v openRight) (W:DifferentiableOn ℂ w openRight)
    (T:DifferentiableOn ℂ t openRight) (Det:DifferentiableOn ℂ d openRight)
    (D:∀s∈openRight,d s≠0) (atLab ayLab h:ℂ):
    DifferentiableOn ℂ (fun s=>staticLabDensity k (l s) (u s) (v s) C S atLab ayLab h) openRight ∧
    DifferentiableOn ℂ (fun s=>staticLabCurrent k (l s) (u s) (v s) C S atLab ayLab h) openRight ∧
    DifferentiableOn ℂ (fun s=>staticLabEnergy k (l s) (u s) (v s) (w s) (t s) C S atLab ayLab h) openRight:=by
  have Hall:DifferentiableOn ℂ (fun s=>(C:ℂ)*(S:ℂ)*I*k*(1-l s*u s)/d s) openRight:=
    (((L.mul U).neg.const_add 1).const_mul _).div Det D
  have c1:∀s∈openRight,I*(k:ℂ)*d s≠0:=fun s S=>mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hk)) (D s S)
  have c2:∀s∈openRight,(k^2:ℝ)*d s≠0:=fun s S=>mul_ne_zero (ofReal_ne_zero.mpr (pow_ne_zero 2 hk)) (D s S)
  have d1:DifferentiableOn ℂ (fun s=>I*(k:ℂ)*d s) openRight:=Det.const_mul _
  have d2:DifferentiableOn ℂ (fun s=>(k^2:ℝ)*d s) openRight:=Det.const_mul _
  unfold staticLabDensity staticLabCurrent staticLabEnergy staticHall
  simp_rw [←deq]
  exact ⟨((((L.const_mul _).div Det D).mul_const atLab).add (Hall.mul_const ayLab)).add (((V.const_mul _).div Det D).mul_const h),
    (((U.div Det D).mul_const ayLab).sub (Hall.mul_const atLab)).add ((((U.const_mul (S:ℂ)).mul V).div d1 c1).mul_const h),
    ((((W.const_mul _).div Det D).mul_const atLab).sub ((((U.const_mul (S:ℂ)).mul W).div d1 c1).mul_const ayLab)).add
      ((T.add ((((U.const_mul ((S:ℂ)^2)).mul V).mul W).div d2 c2)).mul_const h)⟩

theorem lab_closed_core {l u v w t d:ℂ→ℂ} {k C S:ℝ} (hk:k≠0)
    (deq:∀s,d s=den (l s) (u s) C S)
    (L:ContinuousOn l closedRight) (U:ContinuousOn u closedRight)
    (V:ContinuousOn v closedRight) (W:ContinuousOn w closedRight)
    (T:ContinuousOn t closedRight) (Det:ContinuousOn d closedRight)
    (D:∀s∈closedRight,d s≠0) (atLab ayLab h:ℂ):
    ContinuousOn (fun s=>staticLabDensity k (l s) (u s) (v s) C S atLab ayLab h) closedRight ∧
    ContinuousOn (fun s=>staticLabCurrent k (l s) (u s) (v s) C S atLab ayLab h) closedRight ∧
    ContinuousOn (fun s=>staticLabEnergy k (l s) (u s) (v s) (w s) (t s) C S atLab ayLab h) closedRight:=by
  have Hall:ContinuousOn (fun s=>(C:ℂ)*(S:ℂ)*I*k*(1-l s*u s)/d s) closedRight:=
    (((L.mul U).neg.const_add 1).const_mul _).div Det D
  have c1:∀s∈closedRight,I*(k:ℂ)*d s≠0:=fun s S=>mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hk)) (D s S)
  have c2:∀s∈closedRight,(k^2:ℝ)*d s≠0:=fun s S=>mul_ne_zero (ofReal_ne_zero.mpr (pow_ne_zero 2 hk)) (D s S)
  have d1:ContinuousOn (fun s=>I*(k:ℂ)*d s) closedRight:=Det.const_mul _
  have d2:ContinuousOn (fun s=>(k^2:ℝ)*d s) closedRight:=Det.const_mul _
  unfold staticLabDensity staticLabCurrent staticLabEnergy staticHall
  simp_rw [←deq]
  exact ⟨((((L.const_mul _).div Det D).mul_const atLab).add (Hall.mul_const ayLab)).add (((V.const_mul _).div Det D).mul_const h),
    (((U.div Det D).mul_const ayLab).sub (Hall.mul_const atLab)).add ((((U.const_mul (S:ℂ)).mul V).div d1 c1).mul_const h),
    ((((W.const_mul _).div Det D).mul_const atLab).sub ((((U.const_mul (S:ℂ)).mul W).div d1 c1).mul_const ayLab)).add
      ((T.add ((((U.const_mul ((S:ℂ)^2)).mul V).mul W).div d2 c2)).mul_const h)⟩

attribute [local irreducible] LabFamily.l LabFamily.u LabFamily.v LabFamily.w LabFamily.t
set_option maxHeartbeats 400000 in
theorem LabFamily.lab_hol (F:LabFamily) (atLab ayLab h:ℂ):
    DifferentiableOn ℂ (F.J0 atLab ayLab h) openRight ∧
    DifferentiableOn ℂ (F.Jy atLab ayLab h) openRight ∧
    DifferentiableOn ℂ (F.energy atLab ayLab h) openRight:=by
  obtain ⟨L,U,V,W,T⟩:=F.coeff_hol
  have Det:DifferentiableOn ℂ F.det openRight:=by
    unfold LabFamily.det den
    exact ((L.const_mul ((F.S:ℂ)^2)).mul U).const_add ((F.C:ℂ)^2)
  have deq:∀u:ℂ,F.det u=den (F.l u) (F.u u) F.C F.S:=fun _=>rfl
  have D:∀u∈openRight,F.det u≠0:=fun u H=>F.det_ne (open_closed H)
  have Q:=lab_hol_core (l:=F.l) (u:=F.u) (v:=F.v) (w:=F.w)
    (t:=F.t) (d:=F.det) (k:=F.k) (C:=F.C) (S:=F.S)
    F.hk deq L U V W T Det D atLab ayLab h
  exact ⟨Q.1,Q.2.1,Q.2.2⟩

set_option maxHeartbeats 400000 in
theorem LabFamily.lab_closed (F:LabFamily) (atLab ayLab h:ℂ):
    ContinuousOn (F.J0 atLab ayLab h) closedRight ∧
    ContinuousOn (F.Jy atLab ayLab h) closedRight ∧
    ContinuousOn (F.energy atLab ayLab h) closedRight:=by
  obtain ⟨L,U,V,W,T⟩:=F.coeff_closed
  have Det:ContinuousOn F.det closedRight:=by
    unfold LabFamily.det den
    exact ((L.const_mul ((F.S:ℂ)^2)).mul U).const_add ((F.C:ℂ)^2)
  have deq:∀u:ℂ,F.det u=den (F.l u) (F.u u) F.C F.S:=fun _=>rfl
  have D:∀u∈closedRight,F.det u≠0:=fun u H=>F.det_ne H
  have Q:=lab_closed_core (l:=F.l) (u:=F.u) (v:=F.v) (w:=F.w)
    (t:=F.t) (d:=F.det) (k:=F.k) (C:=F.C) (S:=F.S)
    F.hk deq L U V W T Det D atLab ayLab h
  exact ⟨Q.1,Q.2.1,Q.2.2⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
