import AdS4CFT3.MellinAllBPSAbsoluteRadial
/-! The actual infinite exchange sum exists for every complex channel energy (poles are treated as germs downstream). -/
namespace AdS4CFT3.MellinAllBPSPhysicalTower
open Real Filter
open scoped Topology
open MellinAllBPSExchangeSupport (Weights gap transmits)
open MellinAllBPSExchangeResidue (total radial)
noncomputable section
def pole (p m:ℕ):ℂ:=(p:ℂ)/2+2*m
def term (k:Weights) (p m:ℕ) (s:ℂ):ℂ:=(radial k p m:ℂ)/(s-pole p m)
def tower (k:Weights) (p:ℕ) (s:ℂ):ℂ:=∑'m,term k p m s

/-- Absolute in the full complex s-plane with the standard Lean
totalization at poles. Meromorphic germ statements use punctured
neighborhoods rather than interpreting this assigned point value. -/
theorem complex_absolute {k:Weights} {p:ℕ} (hp:transmits k p) (s:ℂ):
    Summable (fun m=>‖term k p m s‖):=by
  apply Summable.of_norm_bounded_eventually_nat (absolute_radial hp)
  obtain ⟨n,hn⟩:=exists_nat_gt (‖s‖+1)
  filter_upwards [eventually_ge_atTop n] with m hm
  have L:1≤‖s-pole p m‖:=by
    rw [norm_sub_rev]
    have P:((pole p m)-s).re≤‖(pole p m)-s‖:=Complex.re_le_norm _
    have S:s.re≤‖s‖:=Complex.re_le_norm _
    have M:(n:ℝ)≤m:=by exact_mod_cast hm
    simp [pole,Complex.sub_re] at P ⊢
    linarith [Nat.cast_nonneg (α:=ℝ) p,Nat.cast_nonneg (α:=ℝ) m]
  simp only [Real.norm_eq_abs,abs_norm,term,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_abs]
  exact div_le_self (abs_nonneg _) L

theorem convergent {k:Weights} {p:ℕ} (hp:transmits k p) (s:ℂ):
    HasSum (fun m=>term k p m s) (tower k p s):=
  (complex_absolute hp s).of_norm.hasSum

#print axioms convergent
end
end AdS4CFT3.MellinAllBPSPhysicalTower
