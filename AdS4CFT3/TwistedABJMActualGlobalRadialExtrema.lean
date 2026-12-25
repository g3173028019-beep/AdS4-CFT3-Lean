import AdS4CFT3.TwistedABJMActualGlobalRadialRows
/-! Every actual regular root, even a mixed-angle or wall-near one,
satisfies a radial extreme constraint. An isolated lower or upper
node outside the nearby opposite-node radii has an exponentially small
true radial force, hence cannot have a large absolute log radius. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}{z:CoeffPoint N}

theorem actual_global_far_radial_force (U:∀a,‖Y a‖=1)(V:OriginalRegularVacuum k τ Y z)
    (i j:Fin N){D:ℝ}(D0:0<D)(H:D≤|actualGlobalUpperLogRadius z j-actualGlobalLowerLogRadius z i|):
    |actualGlobalMatterForce Y z i j|≤4/(Real.exp D-1):=by
  have G:=actual_global_radial_gap V i j
  have R:Real.log ‖upperTuple z j/lowerTuple z i‖≠0:=by
    rw [G];exact abs_pos.mp (D0.trans_le H)
  have E:=actual_global_radial_edge_real_bound Y (upperTuple z j/lowerTuple z i) U
    (div_ne_zero (V.2.2.1.2.1 j) (V.2.2.1.1 i)) (V.2.2.1.2.2 i j) R
  rw [G] at E
  exact E.trans (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr D0))
    (sub_le_sub_right (Real.exp_le_exp.mpr H) 1))

theorem actual_global_lower_isolated_radial_bound (T:‖τ‖=1)(U:∀a,‖Y a‖=1)
    (V:OriginalRegularVacuum k τ Y z)(i:Fin N){D:ℝ}(D0:0<D)
    (H:∀j:Fin N,D≤|actualGlobalUpperLogRadius z j-actualGlobalLowerLogRadius z i|):
    (k:ℝ)*|actualGlobalLowerLogRadius z i|≤4*(N:ℝ)/(Real.exp D-1):=by
  have Q:((k:ℝ)*actualGlobalLowerLogRadius z i)= -(∑j:Fin N,actualGlobalMatterForce Y z i j):=by
    linarith [(actual_global_real_rows T U V).1 i]
  rw [←abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k),←abs_mul,Q,abs_neg]
  calc
    _≤∑j:Fin N,|actualGlobalMatterForce Y z i j|:=abs_sum_le_sum_abs _ _
    _≤∑_j:Fin N,4/(Real.exp D-1):=sum_le_sum fun j _=>actual_global_far_radial_force U V i j D0 (H j)
    _=_:=by simp;ring

theorem actual_global_upper_isolated_radial_bound (T:‖τ‖=1)(U:∀a,‖Y a‖=1)
    (V:OriginalRegularVacuum k τ Y z)(j:Fin N){D:ℝ}(D0:0<D)
    (H:∀i:Fin N,D≤|actualGlobalUpperLogRadius z j-actualGlobalLowerLogRadius z i|):
    (k:ℝ)*|actualGlobalUpperLogRadius z j|≤4*(N:ℝ)/(Real.exp D-1):=by
  have Q:((k:ℝ)*actualGlobalUpperLogRadius z j)= -(∑i:Fin N,actualGlobalMatterForce Y z i j):=by
    linarith [(actual_global_real_rows T U V).2 j]
  rw [←abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k),←abs_mul,Q,abs_neg]
  calc
    _≤∑i:Fin N,|actualGlobalMatterForce Y z i j|:=abs_sum_le_sum_abs _ _
    _≤∑_i:Fin N,4/(Real.exp D-1):=sum_le_sum fun i _=>actual_global_far_radial_force U V i j D0 (H i)
    _=_:=by simp;ring

def actualOppositeNodeLogBand(N:ℕ):ℝ:=Real.log (1+4*(N:ℝ))
lemma opposite_node_log_band_pos {N:ℕ}(h:0<N):0<actualOppositeNodeLogBand N:=by
  unfold actualOppositeNodeLogBand
  have H:(0:ℝ)<N:=by exact_mod_cast h
  exact Real.log_pos (by linarith)
lemma opposite_node_log_band_force {N:ℕ}(h:0<N):4*(N:ℝ)/(Real.exp (actualOppositeNodeLogBand N)-1)=1:=by
  unfold actualOppositeNodeLogBand
  rw [Real.exp_log (by positivity)]
  have H:(0:ℝ)<N:=by exact_mod_cast h
  field_simp [H.ne'] <;>ring

theorem actual_global_lower_extreme_has_opposite_neighbor (T:‖τ‖=1)(U:∀a,‖Y a‖=1)
    (V:OriginalRegularVacuum k τ Y z)(h:0<N)(i:Fin N)(H:1<(k:ℝ)*|actualGlobalLowerLogRadius z i|):
    ∃j:Fin N,|actualGlobalUpperLogRadius z j-actualGlobalLowerLogRadius z i|<actualOppositeNodeLogBand N:=by
  by_contra! C
  have E:=actual_global_lower_isolated_radial_bound T U V i (opposite_node_log_band_pos h) C
  rw [opposite_node_log_band_force h] at E
  exact (not_lt_of_ge E) H

theorem actual_global_upper_extreme_has_opposite_neighbor (T:‖τ‖=1)(U:∀a,‖Y a‖=1)
    (V:OriginalRegularVacuum k τ Y z)(h:0<N)(j:Fin N)(H:1<(k:ℝ)*|actualGlobalUpperLogRadius z j|):
    ∃i:Fin N,|actualGlobalUpperLogRadius z j-actualGlobalLowerLogRadius z i|<actualOppositeNodeLogBand N:=by
  by_contra! C
  have E:=actual_global_upper_isolated_radial_bound T U V j (opposite_node_log_band_pos h) C
  rw [opposite_node_log_band_force h] at E
  exact (not_lt_of_ge E) H

#print axioms actual_global_lower_extreme_has_opposite_neighbor
#print axioms actual_global_upper_extreme_has_opposite_neighbor
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
