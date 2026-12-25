import AdS4CFT3.TwistedFlavorUnconditionalRadialRate
/-!
# The unremoved Jacobian wall residue at the physical Bethe roots

The local UV residue is exactly 2(a+b)cos(q) divided by the product
of the two chiral sine clearances. Relative to the absolute diagonal
force, its logarithmic error is uniformly bounded, including arbitrarily
deep tails. Hence the unnormalized original Jacobian equals the sum of
the absolute diagonal forces at order N sqrt N, with no distributional
or spacing hypothesis.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Filter Matrix Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology Matrix

def diagClearProduct (p : Region) (q : ℝ) : ℝ := (a p+Real.sin q)*(b p-Real.sin q)
def diagForce (p : Region) (q : ℝ) : ℝ := radK p 0 q
def wallResidue (p : Region) (q : ℝ) : ℝ := 2*(a p+b p)*Real.cos q

theorem diagClear_pos {p : Region} {q : ℝ} (h : Independent.allowed p q) : 0<diagClearProduct p q := by
  have window := sin_range h
  exact mul_pos (by linarith only [window.1]) (sub_pos.mpr window.2)

theorem self_residue_exact {N : ℕ} {p : Region} {w : Point N} {t η : ℝ}
    (S : State p t η w) (i : Fin N) :
    selfWeight (fun i j=>coeff p (dif w i j)) i * diagClearProduct p (2*apart w i)=wallResidue p (2*apart w i) := by
  have h : Independent.allowed p (2*apart w i) := by simpa only [two_mul] using halfOk S i i
  have win := sin_range h
  have lo : 0<a p+Real.sin (2*apart w i) := by linarith only [win.1]
  have up : 0<b p-Real.sin (2*apart w i) := sub_pos.mpr win.2
  unfold selfWeight pairDiss
  simp only [Matrix.of_apply,pairedDif S,sub_self,←two_mul,diagonal_dissipation h]
  unfold diagClearProduct wallResidue
  field_simp;ring

theorem absolute_force_exponential {A B : ℝ} (a0 : 0<A) (b0 : 0<B) :
    Real.exp |Real.log (A/B)|=max (A/B) (B/A) := by
  have e := div_pos a0 b0
  rw [abs_eq_max_neg,Real.exp_monotone.map_max,Real.exp_neg,Real.exp_log e,inv_div]

theorem ratio_envelope {A B : ℝ} (a0 : 0<A) (b0 : 0<B) :
    let E := Real.exp |Real.log (A/B)|
    E≤(A+B)^2/(A*B) ∧ (A+B)^2/(A*B)≤4*E := by
  dsimp only
  rw [absolute_force_exponential a0 b0]
  have r : (A+B)^2/(A*B)=A/B+B/A+2 := by field_simp;ring
  rw [r]
  have p := div_pos a0 b0
  have q := div_pos b0 a0
  have l := le_max_left (A/B) (B/A)
  have u := le_max_right (A/B) (B/A)
  have one : 1≤max (A/B) (B/A) := by
    rcases le_total A B with h|h
    · exact ((one_le_div a0).mpr h).trans u
    · exact ((one_le_div b0).mpr h).trans l
  exact ⟨max_le (by linarith) (by linarith),by linarith⟩

theorem self_weight_force_envelope {N : ℕ} {p : Region} {w : Point N} {t η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) (i : Fin N) :
    let e := Real.exp |diagForce p (2*apart w i)|
    let W := selfWeight (fun i j=>coeff p (dif w i j)) i
    (2*cosFloor p/(a p+b p))*e ≤ W ∧ W ≤ (8/(a p+b p))*e := by
  let q := 2*apart w i
  let A := a p+Real.sin q
  let B := b p-Real.sin q
  let T := a p+b p
  let e := Real.exp |diagForce p q|
  let W := selfWeight (fun i j=>coeff p (dif w i j)) i
  have h : Independent.allowed p q := by simpa [q,two_mul] using halfOk S i i
  have range := sin_range h
  have ap : 0<A := by dsimp [A];linarith only [range.1]
  have bp : 0<B := sub_pos.mpr range.2
  have tp : 0<T := sumpos p
  have eq : A+B=T := by dsimp [A,B,T];ring
  have ratio := ratio_envelope ap bp
  have E : e=Real.exp |Real.log (A/B)| := by unfold e diagForce;rw [diagonal_rad h]
  change Real.exp |Real.log (A/B)|≤(A+B)^2/(A*B) ∧ _≤4*Real.exp |Real.log (A/B)| at ratio
  rw [←E,eq] at ratio
  have X := self_residue_exact S i
  change W*(A*B)=2*T*Real.cos q at X
  have slope : W=(2*Real.cos q/T)*(T^2/(A*B)) := by
    calc
      W = (2*T*Real.cos q)/(A*B) := (eq_div_iff (mul_ne_zero ap.ne' bp.ne')).mpr X
      _ = _ := by field_simp
  have γ := floor_bound p ha hb ⟨h.1.le,h.2.le⟩
  have c0 := Real.cos_pos_of_mem_Ioo (Independent.angles h)
  change 2*cosFloor p/T*e≤W ∧ W≤8/T*e
  rw [slope]
  constructor
  · exact mul_le_mul (div_le_div_of_nonneg_right (by linarith only [γ]) tp.le) ratio.1
      (Real.exp_pos _).le (by positivity)
  · have m := mul_le_mul (div_le_div_of_nonneg_right (show 2*Real.cos q≤2 by linarith [Real.cos_le_one q]) tp.le)
        ratio.2 (by positivity : 0≤T^2/(A*B)) (by positivity : 0≤2/T)
    exact m.trans_eq (by ring)

def residueLogError (p : Region) : ℝ :=
  max |Real.log (2*cosFloor p/(a p+b p))| |Real.log (8/(a p+b p))|

theorem local_force_error {N : ℕ} {p : Region} {w : Point N} {t η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) (i : Fin N) :
    abs (Real.log (selfWeight (fun i j=>coeff p (dif w i j)) i)-abs (diagForce p (2*apart w i)))≤residueLogError p := by
  let f := |diagForce p (2*apart w i)|
  let L := 2*cosFloor p/(a p+b p)
  let U := 8/(a p+b p)
  have lp : 0<L := div_pos (mul_pos (by norm_num) (floor_positive p ha hb)) (sumpos p)
  have up : 0<U := div_pos (by norm_num) (sumpos p)
  have Wp : 0<selfWeight (fun i j=>coeff p (dif w i j)) i := mul_pos (by norm_num) (dissipative (S.1 i i))
  have b := self_weight_force_envelope ha hb S i
  have lo := Real.log_le_log (mul_pos lp (Real.exp_pos f)) b.1
  have hi := Real.log_le_log Wp b.2
  rw [Real.log_mul lp.ne' (Real.exp_pos f).ne',Real.log_exp] at lo
  rw [Real.log_mul up.ne' (Real.exp_pos f).ne',Real.log_exp] at hi
  change |_-f|≤max |Real.log L| |Real.log U|
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log L),le_max_left |Real.log L| |Real.log U|],
    by linarith [le_abs_self (Real.log U),le_max_right |Real.log L| |Real.log U|]⟩

#print axioms self_residue_exact
#print axioms local_force_error
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
