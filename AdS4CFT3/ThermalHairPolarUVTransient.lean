import AdS4CFT3.ThermalHairPolarUVEvolutionBound
import AdS4CFT3.ThermalHairPolarUVDampedMode

/-!
# Uniform decay of every nonsource coordinate for true longitudinal solutions

A common power 3/4 lies below the least positive metric exponent 1 and
both BF exponents 3/2. The triangular source in the scalar Jordan
equation is controlled by bounding its generalized momentum first.
Neither normalizability nor vanishing boundary sources are imposed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton
open scoped Topology

def rateExponent : ℝ := 3/4

structure Transient (R : ℝ) (y : ℝ→Vec) : Prop where
  bound : ∃ c : ℝ,1<c ∧ R<c ∧ ∃ K : ℝ,0≤K ∧ ∀ r,c≤r → ∀ i : Fin 5,i≠2 → ‖y r i‖≤K/r^rateExponent

theorem all_transients {R : ℝ} {y f : ℝ→Vec} (B : BoundedEvolution R y f) : Transient R y := by
  obtain ⟨c,c1,rc,L,M,l,m,H⟩:=B.tail
  have cp:=zero_lt_one.trans c1
  have F (i : Fin 5) (r : ℝ) (e : c≤r) : ‖f r i‖≤M/r^rateExponent:=by
    have p:=cp.trans_le e
    have b:r^rateExponent≤r:=by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (c1.le.trans e) (by norm_num [rateExponent] : rateExponent≤1)
    exact ((norm_le_pi_norm _ i).trans (H r e).2).trans (div_le_div_of_nonneg_left m (Real.rpow_pos_of_pos p _) b)
  have coord (i : Fin 5) (r a : ℝ) (e : c≤r) (v : ℂ) (eq : damp (y r) i+f r i= -(a:ℂ)*y r i+v) :
      HasDerivAt (fun t=>y t i) ((-(a:ℂ)*y r i+v)/(r:ℂ)) r:=by
    apply (hasDerivAt_pi.mp (B.velocity r (rc.trans_le e)) i).congr_deriv
    change (r:ℂ)⁻¹*(damp (y r) i+f r i)=_;rw [eq];ring
  let K (a : ℝ) (j : Fin 5) (M : ℝ) := c^rateExponent*‖y c j‖+M/(a-rateExponent)
  have posK (a : ℝ) (j : Fin 5) (h : rateExponent<a) (m' : ℝ) (p : 0≤m') : 0≤K a j m':=
    add_nonneg (mul_nonneg (Real.rpow_nonneg cp.le _) (norm_nonneg _)) (div_nonneg p (sub_pos.mpr h).le)
  have gain (j : Fin 5) (a m' : ℝ) (ha : rateExponent<a) (hm : 0≤m') (ff : ℝ→ℂ)
      (J : ∀ r,c≤r → HasDerivAt (fun t=>y t j) ((-(a:ℂ)*y r j+ff r)/(r:ℂ)) r)
      (D : ∀ r,c≤r → ‖ff r‖≤m'/r^rateExponent) (t : ℝ) (h : c≤t) :
      ‖y t j‖≤K a j m'/t^rateExponent:=by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (cp.trans_le h) _)).mpr
    rw [mul_comm];exact damped_gain cp ha hm J D h
  have k1:rateExponent<1:=by norm_num [rateExponent]
  have k2:rateExponent<2:=by norm_num [rateExponent]
  have k3:rateExponent<3/2:=by norm_num [rateExponent]
  have H0:=gain 0 1 M k1 m (fun r=>f r 0) (fun r h=>coord 0 r 1 h _ (by simp [damp])) (F 0)
  have H1:=gain 1 2 M k2 m (fun r=>f r 1) (fun r h=>coord 1 r 2 h _ (by simp [damp])) (F 1)
  have H4:=gain 4 (3/2) M k3 m (fun r=>f r 4) (fun r h=>coord 4 r (3/2) h _ (by simp [damp])) (F 4)
  let M3:=K (3/2) 4 M+M
  have m4:=posK (3/2) 4 k3 M m
  have m3:0≤M3:=add_nonneg m4 m
  have F3 (r : ℝ) (h : c≤r) : ‖y r 4+f r 3‖≤M3/r^rateExponent:=by
    exact (norm_add_le ..).trans ((add_le_add (H4 r h) (F 3 r h)).trans_eq (add_div ..).symm)
  have H3:=gain 3 (3/2) M3 k3 m3 (fun r=>y r 4+f r 3) (fun r h=>coord 3 r (3/2) h _ (by simp [damp];ring)) F3
  let T:=K 1 0 M+K 2 1 M+K (3/2) 3 M3+K (3/2) 4 M
  have t0:=posK 1 0 k1 M m;have t1:=posK 2 1 k2 M m;have t3:=posK (3/2) 3 k3 M3 m3
  refine ⟨c,c1,rc,T,by dsimp [T];linarith,?_⟩
  intro r h j ne
  have plus {a : ℝ} (q : a≤T):a/r^rateExponent≤T/r^rateExponent:=div_le_div_of_nonneg_right q (Real.rpow_nonneg (cp.trans_le h).le _)
  fin_cases j
  · exact (H0 r h).trans (plus (by dsimp [T];linarith))
  · exact (H1 r h).trans (plus (by dsimp [T];linarith))
  · exact (ne rfl).elim
  · exact (H3 r h).trans (plus (by dsimp [T];linarith))
  · exact (H4 r h).trans (plus (by dsimp [T];linarith))

theorem Transient.vanish {R : ℝ} {y : ℝ→Vec} (T : Transient R y) {i : Fin 5} (n : i≠2) :
    Tendsto (fun r=>y r i) atTop (𝓝 0) := by
  obtain ⟨c,_,_,K,k,H⟩:=T.bound
  have q:=tendsto_rpow_atTop (by norm_num [rateExponent] : 0<rateExponent)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
    ((eventually_ge_atTop c).mono (fun r h=>H r h i n))
  simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp q).const_mul K

#print axioms all_transients
end AdS4CFT3.Scalar.Thermal.Polar.UV
