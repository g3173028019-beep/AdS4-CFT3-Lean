import AdS4CFT3.ThermofieldHRTLateClock

/-!
# Removing the UV regulator on the two-sided HRT surface

The finite cutoff defining coordinate costs 1/ε on each asymptotic
half. Subtract its radial derivative, *after* resolving the turning
root. The remaining area minus Killing charge times EF time is an
ordinary integral on the whole closed unit interval, including both
the turning circle and the AdS asymptotic boundary.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ThermofieldHRT

def UVNumerator (α r s : ℝ) := (1+α)*depth r s-(α+turnEnergy α r^2)*depth r s^2-
  turnEnergy α r*(1+s*PRoot α r s)
def UVFinite (α r s : ℝ) := 2*r*s*UVNumerator α r s/((1+s*PRoot α r s)*outgoingDen α r s)
def bareCounter (r s : ℝ) := 1/depth r s
def physicalTime (α r : ℝ) := rightV α r 1
def physicalArea (α r : ℝ) := turnEnergy α r*delay α r 1+(∫s in (0:ℝ)..1,UVFinite α r s)-1/r

theorem counter_d {r s : ℝ} (Z : 0<depth r s) : HasDerivAt (bareCounter r) (2*r*s/depth r s^2) s := by
  apply ((hasDerivAt_const s (1:ℝ)).fun_div (depth_d r s) Z.ne').congr_deriv; ring

theorem boundary_tip_values {α r : ℝ} (R : 0<r) :
    depth r 1=0 ∧ PRoot α r 1=1 ∧ outgoingDen α r 1=1 ∧ timeElement α r 1=2*r := by
  simp [depth,PRoot,tipP,outgoingDen,timeElement]

theorem closed_tip_den {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α)) (U : s∈Icc (0:ℝ) 1) :
    0<PRoot α r s ∧ 0<outgoingDen α r s := by
  rcases U.2.lt_or_eq with lo|rfl
  · obtain ⟨_,V,B⟩:=tip_quantities A S R U.1 lo; exact ⟨V,B⟩
  · obtain ⟨_,P,B,_⟩:=boundary_tip_values (α:=α) (zero_lt_one.trans R.1); rw [P,B]; simp

theorem closed_integrands {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α)) (U : s∈Icc (0:ℝ) 1) :
    ContinuousAt (timeElement α r) s ∧ ContinuousAt (UVFinite α r) s := by
  obtain ⟨P,B⟩:= closed_tip_den A S R U
  have D : Continuous (depth r) := by unfold depth; fun_prop
  have W : Continuous (PRoot α r) := by unfold PRoot tipP; fun_prop
  have J : Continuous (outgoingDen α r) := (continuous_id.mul W).add (continuous_const.mul (D.pow 2))
  have K : Continuous (fun s:ℝ=>1+s*PRoot α r s) := continuous_const.add (continuous_id.mul W)
  have N : Continuous (UVNumerator α r) := ((continuous_const.mul D).sub (continuous_const.mul (D.pow 2))).sub (continuous_const.mul K)
  have k : 0<1+s*PRoot α r s := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg U.1 P.le)
  exact ⟨continuousAt_const.div (W.mul J).continuousAt (mul_pos P B).ne',
    ((continuous_const.mul continuous_id).mul N).continuousAt.div (K.mul J).continuousAt (mul_pos k B).ne'⟩

private theorem rational_subtract (C Z B K N : ℝ) (z : Z≠0) (b : B≠0) (k : K≠0) (E : (1-B)*K=Z*N) :
    C/(Z*B)-C/Z=C*N/(K*B) := by
  calc _ = C*((1-B)*K)/(Z*(K*B)) := by field_simp [z,b,k] <;> ring
       _ = _ := by rw [E]; field_simp [z,b,k] <;> ring

theorem UV_cancel {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α)) (sp : 0≤s) (hi : s<1) :
    finiteElement α r s-2*r*s/depth r s^2=UVFinite α r s := by
  obtain ⟨Z,P,B⟩:=tip_quantities A S R sp hi
  let z:=depth r s
  let e:=turnEnergy α r
  let h:=s*PRoot α r s
  have k : 0<1+h := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg sp P.le)
  have F:=resolved_lapse A S R ⟨sp,hi.le⟩
  change AdS4CFT3.VaidyaMembrane.Charged.f α z=h^2-(e*z^2)^2 at F
  unfold AdS4CFT3.VaidyaMembrane.Charged.f at F
  have ratio : (1-(h+e*z^2))*(1+h)=z^2*((1+α)*z-(α+e^2)*z^2-e*(1+h)) := by
    linear_combination (norm:=ring_nf) F
  have BE : outgoingDen α r s=h+e*z^2 := rfl
  change 2*r*s/(z^2*outgoingDen α r s)-2*r*s/z^2=
    2*r*s*((1+α)*z-(α+e^2)*z^2-e*(1+h))/((1+h)*outgoingDen α r s)
  apply rational_subtract _ _ _ _ _ (pow_ne_zero _ (show z≠0 from Z.ne')) B.ne' k.ne'
  rw [BE]; exact ratio

theorem finite_Rest_subtracted {α ε r : ℝ} (A : 0≤α) (S : α<3) (E : ε∈Ioo (0:ℝ) 1) (R : r∈Ioo (1:ℝ) (maxDepth α)) :
    finiteRest α ε r-1/ε=(∫s in (0:ℝ)..cutoffS ε r,UVFinite α r s)-1/r := by
  obtain ⟨sp,hi,Z⟩ := actual_cut E R.1
  have N := (regular_integrals A S R sp.le hi).2.2
  have W (s : ℝ) (U : s∈uIcc (0:ℝ) (cutoffS ε r)) : 0<depth r s := by
    rw [uIcc_of_le sp.le] at U; exact E.1.trans_le (cutoff_depth_floor E R.1 U)
  have B : IntervalIntegrable (fun s=>2*r*s/depth r s^2) volume 0 (cutoffS ε r) := by
    have D : Continuous (depth r) := by unfold depth; fun_prop
    exact ((continuous_const.mul continuous_id).continuousOn.div (D.pow 2).continuousOn (fun s U=>pow_ne_zero _ (W s U).ne')).intervalIntegrable
  have K := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s U=>counter_d (W s U)) B
  have e : (∫s in (0:ℝ)..cutoffS ε r,UVFinite α r s)=finiteRest α ε r-(∫s in (0:ℝ)..cutoffS ε r,2*r*s/depth r s^2) := by
    rw [finiteRest,←intervalIntegral.integral_sub N B]; apply intervalIntegral.integral_congr
    intro s U; rw [uIcc_of_le sp.le] at U
    exact (UV_cancel A S R U.1 (U.2.trans_lt hi)).symm
  rw [e,K]; unfold bareCounter; rw [Z]; simp [depth]; ring

#print axioms UV_cancel
#print axioms finite_Rest_subtracted
end AdS4CFT3.ThermofieldHRT
