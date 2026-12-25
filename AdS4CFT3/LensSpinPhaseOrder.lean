import AdS4CFT3.LensParityPhase
import AdS4CFT3.GlobalKillingSpinors
/-! Spin-lift sensitivity of the one-fermion bulk phase, including
its exact congruence modulus and the exceptional supersymmetric
alternative lift at k=4. -/
noncomputable section
namespace AdS4CFT3.LensSpinPhaseOrder
open LensParityPhase
def relativePhase (m:ℕ) [NeZero m] (R:ℝ):ℂ:=phase (2*m) (m:ℤ) R/phase (2*m) 0 R
def cubic (m:ℕ):ℕ:=m*(m^2+2)

private theorem angleTest (n:ℤ):Complex.exp (-(Real.pi:ℂ)*Complex.I*(n:ℂ)/48)=1↔(96:ℤ)∣n:=by
  rw [Complex.exp_eq_one_iff];constructor
  · rintro ⟨l,h⟩
    have z:((n:ℂ)+96*(l:ℂ))*((Real.pi:ℂ)*Complex.I)=0:=by linear_combination -48*h
    have hpi:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have e:=(mul_eq_zero.mp z).resolve_right (mul_ne_zero hpi Complex.I_ne_zero)
    refine ⟨-l,?_⟩;have h':(n:ℂ)=96*(-(l:ℂ)):=by linear_combination e
    exact_mod_cast h'
  · rintro ⟨l,rfl⟩;refine ⟨-l,?_⟩;push_cast;ring

/-- Complete root-of-unity criterion for any number j of identical
complex probes, retaining the common regulator convention. -/
theorem power_test (j m:ℕ) [NeZero m] (R:ℝ):(relativePhase m R)^j=1↔96∣j*cubic m:=by
  rw [relativePhase,relative,←Complex.exp_natCast_mul]
  have e:(j:ℂ)*(-(Real.pi:ℂ)*Complex.I*(m:ℂ)*((m:ℂ)^2+2)/48)=
      -(Real.pi:ℂ)*Complex.I*((j*cubic m:ℕ):ℂ)/48:=by unfold cubic;push_cast;ring
  rw [e];have h:=angleTest ((j*cubic m:ℕ):ℤ);exact_mod_cast h

private theorem mod_cubic (m:ℕ):cubic (m%96) ≡ cubic m [MOD 96]:=
  (Nat.mod_modEq m 96).mul (((Nat.mod_modEq m 96).pow 2).add (Nat.ModEq.refl 2))

set_option maxRecDepth 6000 in
private theorem congruence (m:ℕ):96∣cubic m↔16∣m:=by
  have table:∀r:Fin 96,96∣cubic r.val↔16∣r.val:=by decide
  exact ((mod_cubic m).dvd_iff (dvd_refl _)).symm.trans ((table ⟨m%96,Nat.mod_lt _ (by decide)⟩).trans ((Nat.mod_modEq m 96).dvd_iff (by decide)))
theorem invisible (m:ℕ) [NeZero m] (R:ℝ):relativePhase m R=1↔16∣m:=by
  simpa only [pow_one,one_mul] using (power_test 1 m R).trans (by simpa only [one_mul] using congruence m)

theorem thirty_two (m:ℕ) [NeZero m] (R:ℝ):(relativePhase m R)^32=1:=by
  apply (power_test 32 m R).mpr
  have table:∀r:Fin 3,3∣r.val*(r.val^2+2):=by decide
  have h:=Nat.mod_modEq m 3
  have e:=h.mul ((h.pow 2).add (Nat.ModEq.refl 2))
  obtain ⟨j,hj⟩:3∣cubic m:=(e.dvd_iff (dvd_refl _)).mp (table ⟨m%3,Nat.mod_lt _ (by decide)⟩)
  exact ⟨j,by rw [hj];ring⟩

theorem k4 (L R:ℝ):Module.finrank ℝ (GlobalKillingSpinors.solutions L 4 0)=24 ∧
    Module.finrank ℝ (GlobalKillingSpinors.solutions L 4 2)=8 ∧
    relativePhase 2 R=Complex.exp (-(Real.pi:ℂ)*Complex.I/4):=by
  refine ⟨by simpa using GlobalKillingSpinors.standard_supercharges L 4,by simpa using GlobalKillingSpinors.alternate_supercharges L 2,?_⟩
  rw [relativePhase,relative];congr 1;norm_num;ring

end AdS4CFT3.LensSpinPhaseOrder
#print axioms AdS4CFT3.LensSpinPhaseOrder.invisible
#print axioms AdS4CFT3.LensSpinPhaseOrder.k4
