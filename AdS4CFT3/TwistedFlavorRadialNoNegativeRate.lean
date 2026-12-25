import AdS4CFT3.TwistedFlavorRadialLowerBudget
import AdS4CFT3.TwistedRadialLowerRate
/-!
# No negative N^(3/2) rate from the true radial Schur determinant

For fixed positive level and strictly split four-flavor potentials in
the open baryonic chamber, the **actual** finite-rank vacua obey
liminf log det(S_N)/(N sqrt N) ≥ 0. The statement is expressed as an
eventual epsilon inequality, so it remains meaningful if the upper
rates are unbounded. No microscopic spacing, phase-density limit, or
uniform bulk-site-clearance assumption is used. This does not assert
the matching upper bound without further control of collisions.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Matrix Finset Filter Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning
open scoped Matrix Topology

def rowBudgetFactor (p : Region) : ℝ := (3/cosFloor p^2+1)*4/(a p+b p)

theorem rowBudgetFactor_pos (p : Region) : 0<rowBudgetFactor p := by
  have part : 0≤3/cosFloor p^2 := div_nonneg (by norm_num) (sq_nonneg _)
  unfold rowBudgetFactor
  exact div_pos (mul_pos (by linarith) (by norm_num)) (sumpos p)

theorem rowPrefactor_linear (p : Region) (n : ℕ) :
    rowPrefactor p n ≤ rowBudgetFactor p*((n:ℝ)+1) := by
  have part : 0≤3/cosFloor p^2 := div_nonneg (by norm_num) (sq_nonneg _)
  have row : (n:ℝ)*(3/cosFloor p^2)+1 ≤ (3/cosFloor p^2+1)*((n:ℝ)+1) := by
    nlinarith only [Nat.cast_nonneg n (α:=ℝ),part]
  calc
    _ ≤ ((3/cosFloor p^2+1)*((n:ℝ)+1))*4/(a p+b p) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right row (by norm_num)) (sumpos p).le
    _ = _ := by unfold rowBudgetFactor;ring

theorem fit_tree_envelope {n : ℕ} {c P k A M R span F : ℝ}
    (hc : 0<c) (hP : 0<P) (hk : k≠0) (hA : 0<A)
    (cap : A≤P*(((n+1:ℕ):ℝ)+1)*Real.exp M) (diam : span≤2*R)
    (tree : k^2/A*c^n*Real.exp (-span)≤F) :
    c^(n+1)*Real.exp (-(2*R+M))/((c*P/k^2)*(((n+1:ℕ):ℝ)+1)) ≤ F := by
  let N := ((n+1:ℕ):ℝ)+1
  have hN : 0<N := by dsimp [N];positivity
  have nzE := (Real.exp_pos M).ne'
  calc
    _ = (k^2/(P*N*Real.exp M))*c^n*Real.exp (-(2*R)) := by
      simp only [N,pow_succ,neg_add_rev,Real.exp_add,Real.exp_neg]
      field_simp
    _ ≤ k^2/A*c^n*Real.exp (-span) := by
      apply mul_le_mul _ (Real.exp_le_exp.mpr (neg_le_neg diam)) (Real.exp_pos _).le
        (mul_nonneg (div_nonneg (sq_nonneg _) hA.le) (pow_nonneg hc.le _))
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg k) hA cap)
        (pow_nonneg hc.le _)
    _ ≤ _ := tree

theorem genuine_radial_no_negative_rate {k : ℕ} (hk : 0<k) {p : Region} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hη : Independent.allowed p η)
    (w : (N:ℕ)→Point N) (S : ∀ N,State p (levelTime k hk) η (w N)) :
    noNegativeRate (fun N => (radialSchur (k:ℝ) (fun i j => coeff p (dif (w N) i j))).det) := by
  obtain ⟨C,m,C0,hm,rad⟩ := genuine_no_escape_cost hη
  obtain ⟨D,D0,up,lo⟩ := Baryonic.bandCaps hη.1 hη.2 le_rfl
  let R := fun N => escapeRadius N C m
  let t : ℝ := levelTime k hk
  let M := fun N : ℕ => R N/t+(N:ℝ)*D+D
  let c := physicalEdgeFloor p/2
  let P := rowBudgetFactor p
  have kc : 0<(k:ℝ) := by exact_mod_cast hk
  have ht : 0<t := inv_pos.mpr kc
  have hc : 0<c := div_pos (edge_floor_pos p ha hb) (by norm_num)
  have hP : 0<P := rowBudgetFactor_pos p
  have R0 (n : ℕ) : 0≤R n := escapeRadius_nonnegative n C0 hm
  have cap (n : ℕ) := rad (levelTime k hk).property (S n)
  have M0 (n : ℕ) : 0≤M n :=
    add_nonneg (add_nonneg (div_nonneg (R0 n) ht.le) (mul_nonneg (Nat.cast_nonneg _) D0)) D0
  have budgets (n : ℕ) (i : Fin n) :
      angularBlock (fun a b => coeff p (dif (w n) a b)) i i ≤ P*((n:ℝ)+1)*Real.exp (M n) := by
    have force := genuine_diag_force_from_radius hη ht (S n) (R0 n) (cap n) D0 up lo i
    exact (angular_diagonal_budget ha hb (S n) i (M0 n) force).trans
      (mul_le_mul_of_nonneg_right (rowPrefactor_linear p n) (Real.exp_pos _).le)
  have poly : 0<c*P/(k:ℝ)^2 := div_pos (mul_pos hc hP) (sq_pos_of_pos kc)
  apply no_negative_of_tree _ (fun n => 2*R n+M n) hc poly
  · filter_upwards [eventually_gt_atTop 0] with N hN
    cases N with
    | zero => omega
    | succ n =>
      let G := fun i j => coeff p (dif (w (n+1)) i j)
      have Y (i j : Fin (n+1)) : 0<pairDiss G i j := dissipative ((S _).1 i j)
      have aPos : 0<angularBlock G 0 0 := (angular_posDef G (genuine_pair_symmetry (S _)) Y).diag_pos
      have diam : rpart (w (n+1)) 0-rpart (w (n+1)) (Fin.last n)≤2*R (n+1) := by
        linarith only [(abs_le.mp (cap (n+1) 0)).2,(abs_le.mp (cap (n+1) (Fin.last n))).1]
      exact fit_tree_envelope hc hP kc.ne' aPos (budgets (n+1) 0) diam
        (genuine_span_bound ha hb hk (S (n+1)) 0)
  · have r : Tendsto (fun n => R n/sizeScale n) atTop (𝓝 0) := radius_subleading C0 hm
    have d := affine_size_decay D D
    have e : Tendsto (fun n : ℕ => (2+t⁻¹)*(R n/sizeScale n)+
        (D*(n:ℝ)+D)/sizeScale n) atTop (𝓝 0) := by
      simpa using (r.const_mul (2+t⁻¹)).add d
    apply e.congr
    intro n
    dsimp only [M]
    ring

#print axioms genuine_radial_no_negative_rate
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
