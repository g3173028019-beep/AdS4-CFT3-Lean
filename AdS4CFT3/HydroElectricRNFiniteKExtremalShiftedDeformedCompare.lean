import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalMaximumPrinciple
import AdS4CFT3.HydroElectricRNFiniteKExtremalDeformedEnergy
/-!
# Positive Euclidean comparison for both actual RN axial roots

The raw plus-root potential is not everywhere positive.
Dividing a comparison field by u+ε, rather than by u,
retains the true Dirichlet endpoint and removes the
artificial UV singularity of the usual S-deformation.
For fixed K>0, choose ε small compared with the exact
strict root gap. The resulting zeroth-order load is
strictly positive on the entire closed exterior, even
for the plus branch. This also applies to static fields
with noninteger IR powers, whose horizon value rather
than ordinary tip derivative is specified.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open ExtremeOuter

def shiftedGap (K c:ℝ):ℝ:=min K (K+c0 3-c)
def shiftedEpsilon (K c:ℝ):ℝ:=shiftedGap K c/24
def shiftedLoad (K c r ε u:ℝ):ℝ:=V 3 K c u-(fp 3 u-2*r)/(u+ε)

lemma shifted_gap_positive {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c):0<shiftedGap K c:=
  lt_min K0 (exact_gap (by norm_num) le_rfl K0 rt)

lemma shifted_epsilon_positive {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c):0<shiftedEpsilon K c:=by
  unfold shiftedEpsilon;positivity [shifted_gap_positive K0 rt]

lemma shifted_load_positive {K c r u:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    (r0:0≤r) (U:u∈Icc 0 1):
    0<shiftedLoad K c r (shiftedEpsilon K c) u:=by
  let q:=shiftedGap K c
  let ε:=shiftedEpsilon K c
  have q0:0<q:=shifted_gap_positive K0 rt
  have e0:0<ε:=shifted_epsilon_positive K0 rt
  have h:0<u+ε:=by linarith [U.1]
  have B:q≤Vdef 3 K c u:=(robust_deformed_bound (by norm_num) le_rfl K0 rt U).2
  have F:V 3 K c u-(fp 3 u-2*r)/(u+ε)=
      Vdef 3 K c u-12*u*(1-u)*ε/(u+ε)+2*r/(u+ε):=by
    unfold V Vdef fp c0
    field_simp [h.ne'] <;>ring
  have N:0≤12*u*(1-u)*ε/(u+ε):=by positivity [U.1,sub_nonneg.mpr U.2]
  have N':12*u*(1-u)*ε/(u+ε)≤12*ε:=by
    apply (div_le_iff₀ h).mpr
    nlinarith [mul_nonneg e0.le (sq_nonneg u)]
  have T:0≤2*r/(u+ε):=by positivity
  have Q:12*ε=q/2:=by dsimp [ε,q,shiftedEpsilon];ring
  change 0<V 3 K c u-(fp 3 u-2*r)/(u+ε)
  rw [F]
  linarith

def deformedField (ε:ℝ) (H:ℝ→ℝ) (u:ℝ):ℝ:=H u/(u+ε)
def deformedSlope (ε:ℝ) (H D:ℝ→ℝ) (u:ℝ):ℝ:=
  D u/(u+ε)-H u/(u+ε)^2
def deformedSecond (ε:ℝ) (H D Z:ℝ→ℝ) (u:ℝ):ℝ:=
  Z u/(u+ε)-2*D u/(u+ε)^2+2*H u/(u+ε)^3
def RNRealOp (K c r:ℝ) (H D Z:ℝ→ℝ) (u:ℝ):ℝ:=
  f 3 u*Z u+(fp 3 u-2*r)*D u-V 3 K c u*H u

lemma deformed_field_deriv {ε u:ℝ} {H D:ℝ→ℝ} (h:u+ε≠0)
    (A:HasDerivAt H (D u) u):HasDerivAt (deformedField ε H) (deformedSlope ε H D u) u:=by
  have X:HasDerivAt (fun v:ℝ=>v+ε) 1 u:=(hasDerivAt_id' u).add_const ε
  apply (A.fun_div X h).congr_deriv
  unfold deformedSlope
  field_simp [h] <;>ring

lemma deformed_slope_deriv {ε u:ℝ} {H D Z:ℝ→ℝ} (h:u+ε≠0)
    (A:HasDerivAt H (D u) u) (B:HasDerivAt D (Z u) u):
    HasDerivAt (deformedSlope ε H D) (deformedSecond ε H D Z u) u:=by
  have X:HasDerivAt (fun v:ℝ=>v+ε) 1 u:=(hasDerivAt_id' u).add_const ε
  apply ((B.fun_div X h).fun_sub (A.fun_div (X.fun_pow 2) (pow_ne_zero 2 h))).congr_deriv
  unfold deformedSecond
  field_simp [h] <;>ring

lemma deformed_field_tip {ε:ℝ} (ε0:0<ε) {H D:ℝ→ℝ}
    (A:HasDerivWithinAt H (D 1) (Iic 1) 1):
    HasDerivWithinAt (deformedField ε H) (deformedSlope ε H D 1) (Iic 1) 1:=by
  have h:(1:ℝ)+ε≠0:=by positivity
  have X:HasDerivAt (fun v:ℝ=>v+ε) 1 1:=(hasDerivAt_id' (1:ℝ)).add_const ε
  apply (A.fun_div X.hasDerivWithinAt h).congr_deriv
  unfold deformedSlope
  field_simp [h] <;>ring

lemma shifted_deformed_identity (K c r ε u:ℝ) (h:u+ε≠0) (H D Z:ℝ→ℝ):
    (u+ε)*(f 3 u*deformedSecond ε H D Z u+
      (fp 3 u-2*r+2*f 3 u/(u+ε))*deformedSlope ε H D u-
        shiftedLoad K c r ε u*deformedField ε H u)=RNRealOp K c r H D Z u:=by
  unfold deformedSecond deformedSlope shiftedLoad deformedField RNRealOp
  field_simp [h] <;>ring

lemma shifted_tip_identity (c K r ε:ℝ) (h:1+ε≠0) (H D:ℝ→ℝ):
    (1+ε)*(2*r*deformedSlope ε H D 1+shiftedLoad K c r ε 1*deformedField ε H 1)=
      2*r*D 1+V 3 K c 1*H 1:=by
  unfold deformedSlope shiftedLoad deformedField fp
  field_simp [h] <;>ring

/-- Rigorous global signed comparison; the second alternative
at the horizon is the genuine nonstatic Robin derivative. -/
theorem extremal_shifted_comparison {K c r:ℝ} (K0:0<K) (rt:rootEq 3 K c) (r0:0≤r)
    {H D Z:ℝ→ℝ} (C:ContinuousOn H (Icc 0 1))
    (P:∀u∈Ioo (0:ℝ) 1,HasDerivAt H (D u) u)
    (Q:∀u∈Ioo (0:ℝ) 1,HasDerivAt D (Z u) u)
    (UV:H 0≤0)
    (IR:H 1≤0∨(HasDerivWithinAt H (D 1) (Iic 1) 1∧2*r*D 1+V 3 K c 1*H 1≤0))
    (E:∀u∈Ioo (0:ℝ) 1,0≤RNRealOp K c r H D Z u):
    ∀u∈Icc (0:ℝ) 1,H u≤0:=by
  let ε:=shiftedEpsilon K c
  have ε0:0<ε:=shifted_epsilon_positive K0 rt
  let F:=deformedField ε H
  let G:=deformedSlope ε H D
  let W:=deformedSecond ε H D Z
  have C0:ContinuousOn F (Icc 0 1):=C.div (continuous_id.add_const ε).continuousOn
    (fun u U=>ne_of_gt (by linarith [U.1]))
  have P0:∀u∈Ioo (0:ℝ) 1,HasDerivAt F (G u) u:=fun u U=>
    deformed_field_deriv (ne_of_gt (by linarith [U.1])) (P u U)
  have Q0:∀u∈Ioo (0:ℝ) 1,HasDerivAt G (W u) u:=fun u U=>
    deformed_slope_deriv (ne_of_gt (by linarith [U.1])) (P u U) (Q u U)
  obtain ⟨m,M,A⟩:=isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) C0
  have fmax:F m≤0:=by
    by_contra h
    have pos:0<F m:=lt_of_not_ge h
    rcases M.1.eq_or_lt with h0|h0
    · subst m
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg UV (by linarith))) pos
    rcases M.2.eq_or_lt with h1|h1
    · subst m
      rcases IR with I0|⟨T,I0⟩
      · exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg I0 (by linarith))) pos
      · have d:=actual_left_deriv_at_max_nonneg A (deformed_field_tip ε0 T)
        have load:=shifted_load_positive K0 rt r0 (show (1:ℝ)∈Icc 0 1 by norm_num)
        have e:=shifted_tip_identity c K r ε (by positivity) H D
        change (1+ε)*(2*r*G 1+shiftedLoad K c r ε 1*F 1)=_ at e
        have neg:2*r*G 1+shiftedLoad K c r ε 1*F 1≤0:=(nonpos_of_mul_nonpos_right
          (e.trans_le I0) (by positivity:0<1+ε))
        nlinarith [mul_nonneg (show 0≤2*r by positivity) d,mul_pos load pos]
    · have U:m∈Ioo 0 1:=⟨h0,h1⟩
      have d0:G m=0:=(A.isLocalMax (Icc_mem_nhds h0 h1)).hasDerivAt_eq_zero (P0 m U)
      have w0:=actual_second_nonpos_at_max U A C0 P0 (Q0 m U)
      have fp0:=ExtremeOuter.extreme_f_pos ⟨h0.le,h1⟩
      have lp:=shifted_load_positive K0 rt r0 M
      have E0:=shifted_deformed_identity K c r ε m (by positivity) H D Z
      change (m+ε)*(f 3 m*W m+(fp 3 m-2*r+2*f 3 m/(m+ε))*G m-
        shiftedLoad K c r ε m*F m)=_ at E0
      rw [d0,mul_zero,add_zero] at E0
      have N:0≤f 3 m*W m-shiftedLoad K c r ε m*F m:=
        nonneg_of_mul_nonneg_right (E0.symm ▸ E m U) (by linarith)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos fp0.le w0,mul_pos lp pos]
  intro u U
  have L:deformedField ε H u≤0:=(A U).trans fmax
  simpa using (div_le_iff₀ (show 0<u+ε by linarith [U.1])).mp L

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
