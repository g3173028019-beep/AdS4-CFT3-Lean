import AdS4CFT3.HydroElectricRNChargedEntropyLocal
import AdS4CFT3.HydroElectricRNNeutralEntropyBudget

/-! # Regular heat-force limits of the two charged reservoirs
The physical composition and temperature are continuous on the subextremal
slab. Strict canonical entropy production gives an ordinary positive
boundary flux jump when both end limits are known. -/
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

theorem entropy_at_reservoir {A B j v q:ℝ} (vp:0<v) (vl:v<1) (pp:0<pressureAt A B v)
    (hot:q^2<3) : ContinuousAt (fun z:ℝ×ℝ=>localEntropy A B j z.1 z.2) (v,q) := by
  let x:ℝ×ℝ:= (v,q)
  let fst:ℝ×ℝ→ℝ:=Prod.fst;let snd:ℝ×ℝ→ℝ:=Prod.snd
  have X:ContinuousAt fst x := continuous_fst.continuousAt
  have Y:ContinuousAt snd x := continuous_snd.continuousAt
  have pc:ContinuousAt (pressureAt A B) (fst x) := (pressure_slope (A:=A) (B:=B) vp.ne').continuousAt
  have p:ContinuousAt ((pressureAt A B) ∘ fst) x := ContinuousAt.comp (g:=pressureAt A B) (f:=fst) pc X
  have dp:ContinuousAt (deformation ∘ snd) x := ContinuousAt.comp (g:=deformation) (f:=snd) deform_cont.continuousAt Y
  have dr:ContinuousAt (drift ∘ fst) x := ContinuousAt.comp (g:=drift) (f:=fst) (drift_deriv vp vl).continuousAt X
  have al:ContinuousAt (forceOfQ ∘ snd) x := ContinuousAt.comp (g:=forceOfQ) (f:=snd) (force_deriv hot).continuousAt Y
  have rad:ContinuousAt (fun z=>localRadius (pressureAt A B (fst z)) (snd z)) x :=
    (p.rpow_const (Or.inl pp.ne')).mul dp
  have d:ContinuousAt (fun z=>3-(snd z)^2) x := continuousAt_const.sub (Y.pow 2)
  have β:ContinuousAt (fun z=>inverseTemperature (snd z) (localRadius (pressureAt A B (fst z)) (snd z))) x :=
    continuousAt_const.div (rad.mul d) (mul_ne_zero (radius_units pp q).1.ne' (sub_pos.mpr hot).ne')
  exact (((continuousAt_const.mul β).mul p).mul dr).sub (al.mul continuousAt_const)

theorem nonnegative_terms {A B V Q d:ℝ} (vp:0<V) (vl:V<1) (pp:0<pressureAt A B V)
    (hot:Q^2<3) (neq:stressAt A B V<0) :
    let p:=pressureAt A B V;let r:=localRadius p Q
    0 < inverseTemperature Q r*(stressAt A B V)^2/r^2 ∧ 0≤heatMobility p V Q*d^2 := by
  have rr:= (radius_units pp Q).1
  exact ⟨div_pos (mul_pos (temp_inverse rr hot).2 (sq_pos_of_ne_zero neq.ne)) (sq_pos_of_pos rr),
    mul_nonneg (heat_positive pp vp vl hot).le (sq_nonneg _)⟩

theorem positive_entropy_budget {S G:ℝ→ℝ} {L R:ℝ} (D:∀x,HasDerivAt S (G x) x)
    (p:∀x,0<G x) (l:Tendsto S atBot (𝓝 L)) (r:Tendsto S atTop (𝓝 R)) :
    Integrable G ∧ (∫x:ℝ,G x)=R-L ∧ 0<R-L := by
  have H:=full_entropy_budget D (fun x=>(p x).le) l r
  refine ⟨H.1,H.2,?_⟩;rw [←H.2]
  apply (integral_pos_iff_support_of_nonneg (f:=G) (fun x=>(p x).le) H.1).mpr
  rw [show Function.support G=univ from Set.eq_univ_of_forall fun x=>(p x).ne'];simp

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
