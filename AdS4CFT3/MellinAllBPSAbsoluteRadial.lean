import AdS4CFT3.MellinAllBPSRadialMajorant
/-! Absolute summability including the finite signed initial segment of each allowed exchange. -/
namespace AdS4CFT3.MellinAllBPSPhysicalTower
open Real Filter
open scoped Topology
open MellinAllBPSExchangeSupport (Weights gap transmits)
open MellinAllBPSExchangeResidue (total radial)
noncomputable section
def envelope (k:Weights) (p:ℕ):ℝ:=|radial k p (total k)| *((total k:ℕ)+1:ℝ)^2

private theorem cascade (C x:ℝ) (hx:0≤x):
    C/(x+1)^2*((x+1)/(x+2))^2=C/(x+2)^2:=by
  field_simp [show x+1≠0 by linarith,show x+2≠0 by linarith] <;> ring

theorem tail {k:Weights} {p:ℕ} (hp:transmits k p) {m:ℕ} (hm:total k≤m):
    |radial k p m|≤envelope k p/((m:ℝ)+1)^2:=by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le hm
  clear hm
  induction r with
  | zero=>
    simp only [Nat.add_zero];unfold envelope
    rw [mul_div_cancel_right₀ _ (by positivity)]
  | succ r ih=>
    have U:=tail_ratio hp (m:=total k+r) (by omega)
    rw [Nat.add_succ,step,abs_mul,abs_of_nonneg U.1]
    calc _≤envelope k p/(((total k+r:ℕ):ℝ)+1)^2*
              ((((total k+r:ℕ):ℝ)+1)/(((total k+r:ℕ):ℝ)+2))^2:=by
             exact mul_le_mul ih U.2 U.1 (by unfold envelope;positivity)
         _=_:=by
           rw [cascade _ _ (by positivity)]
           congr 2;push_cast;ring

theorem absolute_radial {k:Weights} {p:ℕ} (hp:transmits k p):Summable (fun m=>|radial k p m|):=by
  have S:Summable (fun n:ℕ=>1/((n:ℝ)+1)^2):=by
    simpa using (summable_nat_add_iff (f:=fun n:ℕ=>1/(n:ℝ)^2) 1).2
      (Real.summable_one_div_nat_pow.2 (by decide:1<2))
  apply Summable.of_norm_bounded_eventually_nat (S.mul_left (envelope k p))
  filter_upwards [eventually_ge_atTop (total k)] with n hn
  simpa only [Real.norm_eq_abs,abs_abs,mul_one_div,Pi.mul_apply] using tail hp hn

#print axioms absolute_radial
end
end AdS4CFT3.MellinAllBPSPhysicalTower
