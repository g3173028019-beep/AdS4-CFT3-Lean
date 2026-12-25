import AdS4CFT3.MellinOddKKChargeCircuit
/-!
# Constructive large-charge power of each finite Mack row

The output is either exactly zero as a rational germ, or a pair (d,c).
In the latter case the primary is equivalent to c p^d on physical odd
charges. Both d and c are data, not witnesses obtained from choice.
The scale is the external charge p itself. Cancellation of the putative
highest coefficient, including complete vanishing of the row, is allowed.
-/
namespace AdS4CFT3.MellinOddKKChargeValuation
open Polynomial Asymptotics Filter
open MellinChargePolynomialKernel MellinChargeGermCertificate
open scoped Topology

/-- Find the last nonzero coefficient of a low-to-high coefficient list.
No representation invariant (trailing zeroes etc.) is needed. -/
def headTerm : P → Option (ℕ × ℚ)
  | [] => none
  | a::p =>
    match headTerm p with
    | some (d,c) => some (d+1,c)
    | none => if a=0 then none else some (0,a)

theorem headTerm_spec (p:P) :
    match headTerm p with
    | none => poly p=0
    | some (d,c) => poly p≠0 ∧ (poly p).natDegree=d ∧ (poly p).leadingCoeff=c := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases h:headTerm p with
    | none =>
      simp only [h] at ih
      simp only [headTerm,h]
      split_ifs with hv
      · simp [poly,ih,hv]
      · simp [poly,ih,hv]
    | some T =>
      obtain ⟨d,c⟩:=T
      simp only [h] at ih
      simp only [headTerm,h,poly]
      have M:X*poly p≠0:=mul_ne_zero X_ne_zero ih.1
      have nd := natDegree_X_mul ih.1
      have deg:(C a).degree < (X*poly p).degree := by
        apply lt_of_le_of_lt degree_C_le
        rw [degree_eq_natDegree M,nd]
        exact_mod_cast Nat.zero_lt_succ _
      have lower:(C a).natDegree < (X*poly p).natDegree:=by
        simp [nd]
      refine ⟨fun h0=>?_,?_,?_⟩
      · have l:=leadingCoeff_add_of_degree_lt deg
        rw [h0,leadingCoeff_zero,leadingCoeff_mul,leadingCoeff_X,one_mul] at l
        exact leadingCoeff_ne_zero.mpr ih.1 l.symm
      · rw [natDegree_add_eq_right_of_natDegree_lt lower,nd,ih.2.1]
      · rw [leadingCoeff_add_of_degree_lt deg,leadingCoeff_mul,leadingCoeff_X,one_mul,ih.2.2]

/-- If the term collector found nothing, the expression vanishes
identically as an ordinary polynomial, including at exceptional charges. -/
theorem headTerm_none {p:P} (h:headTerm p=none) (x:ℚ) : eval x p=0 := by
  have eq:=headTerm_spec p
  rw [h] at eq
  rw [←eval_poly,eq,eval_zero]

theorem headTerm_nonzero {p:P} {d:ℕ} {c:ℚ}
    (h:headTerm p=some (d,c)) : c≠0 := by
  have eq:=headTerm_spec p
  rw [h] at eq
  rw [←eq.2.2]
  exact leadingCoeff_ne_zero.mpr eq.1

/-- Net order at infinity and its normalization. A denominator which
is the zero polynomial is rejected; certified fractions exclude it. -/
def valuation (r:RF) : Option (ℤ × ℚ) :=
  match headTerm r.num, headTerm r.den with
  | some (dn,cn), some (dd,cd) => some ((dn:ℤ)-dd,cn/cd)
  | _,_ => none

/-- Uniform correctness contract for every symbolic arithmetic circuit
with rational input. In particular it is legal to apply cancellations
discovered by polynomial division before computing the valuation. -/
theorem classify (e:Entry) :
    match valuation e.rf with
    | none => ∀ᶠ x:ℚ in atTop, e.phys x=0
    | some (d,c) => c≠0 ∧ e.phys ~[atTop] (fun x=>c*x^d) := by
  have cert:=e.sound.2.symm
  cases hp:headTerm e.rf.num with
  | none =>
    simp only [valuation,hp]
    filter_upwards [cert] with x hx
    rw [hx,RF.at,headTerm_none hp x,zero_div]
  | some n =>
    obtain ⟨dn,cn⟩:=n
    cases hq:headTerm e.rf.den with
    | none =>
      have z:=headTerm_spec e.rf.den
      rw [hq] at z
      exact (e.sound.1 ((trim_zero _).2 z)).elim
    | some t =>
      obtain ⟨dt,ct⟩:=t
      simp only [valuation,hp,hq]
      have en:=headTerm_spec e.rf.num
      have ed:=headTerm_spec e.rf.den
      rw [hp] at en;rw [hq] at ed
      refine ⟨div_ne_zero (headTerm_nonzero hp) (headTerm_nonzero hq),?_⟩
      have phys : e.phys =ᶠ[atTop] fun x=>(poly e.rf.num).eval x/(poly e.rf.den).eval x := by
        filter_upwards [cert] with x hx
        rw [hx,RF.at,eval_poly,eval_poly]
      have lim := (poly e.rf.num).isEquivalent_atTop_div (poly e.rf.den)
      rw [en.2.2,ed.2.2,en.2.1,ed.2.1] at lim
      exact phys.isEquivalent.trans lim

/-- The physical contour takes p=2b+3. Pulling the result to this
cofinal lattice loses neither the exponent nor the leading coefficient. -/
def oddCharge (b:ℕ) : ℚ := 2*(b:ℚ)+3

theorem oddCharge_atTop : Tendsto oddCharge atTop atTop :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℚ)<2)).atTop_add
    (tendsto_const_nhds (x:=(3:ℚ)))

def row (q l:ℕ) := MellinOddKKChargeCircuit.primary Entry.charge q l

def radialAngularPower (q l:ℕ) := valuation (row q l).rf

theorem physical_power (q l:ℕ) :
    match radialAngularPower q l with
    | none => ∀ᶠ b:ℕ in atTop,(row q l).phys (oddCharge b)=0
    | some (d,c) => c≠0 ∧ (fun b=>(row q l).phys (oddCharge b)) ~[atTop]
      (fun b=>c*oddCharge b^d) := by
  have h:=classify (row q l)
  change (match valuation (row q l).rf with | none => _ | some (d,c) => _) at h
  unfold radialAngularPower
  cases eq:valuation (row q l).rf with
  | none =>
    rw [eq] at h
    exact oddCharge_atTop.eventually h
  | some t =>
    obtain ⟨d,c⟩:=t
    rw [eq] at h
    exact ⟨h.1,h.2.comp_tendsto oddCharge_atTop⟩

#print axioms physical_power
end AdS4CFT3.MellinOddKKChargeValuation
