import AdS4CFT3.TwistedFlavorHandleCoefficientCriterion
/-!
# The nonlinear physical diagonal row has a smooth wall selector

For a true color, exp(F) is the ratio A/B of its two sine clearances.
The bounded smooth selector -(A-B)/(A+B) realizes the absolute value of
the force with error at most 2 per color, uniformly even on exponentially
thin chemical tails. The same selector is *exact* on the complementary
continuum KKT equations. Thus the leading handle requires only signed
one- and two-particle weak statistics, not a nonlinear rowwise L¹ law.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent Baryonic FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def wallSelector (p:Region) (q:ℝ) : ℝ := (b p-a p-2*sin q)/(a p+b p)

theorem wall_selector_cont (p:Region) : Continuous (wallSelector p) := by
  unfold wallSelector; fun_prop

theorem wall_selector_ends (p:Region) : wallSelector p (lower p)=1 ∧ wallSelector p (upper p)= -1 := by
  have l:sin (lower p)= -a p:=by unfold lower a;rw [neg_add_eq_sub,Real.sin_sub_pi_div_two]
  have u:sin (upper p)=b p:=by unfold upper b;rw [Real.sin_pi_div_two_sub]
  unfold wallSelector;rw [l,u];constructor <;>field_simp [(sumpos p).ne'] <;>ring

private theorem positive_log_slack {A B:ℝ} (ap:0<A) (bp:0<B) (ba:B≤A) :
    0≤log (A/B)-(A-B)/(A+B)*log (A/B) ∧
    log (A/B)-(A-B)/(A+B)*log (A/B)≤2 := by
  have ab:0<A+B:=add_pos ap bp
  have lg:0≤log (A/B):=Real.log_nonneg ((one_le_div bp).mpr ba)
  have id:log (A/B)-(A-B)/(A+B)*log (A/B)=(2*B/(A+B))*log (A/B) := by field_simp;ring
  rw [id]
  have pos:0≤2*B/(A+B):=by positivity
  have hi:=mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ap bp)) pos
  refine ⟨mul_nonneg pos lg,hi.trans ?_⟩
  have eq:(2*B/(A+B))*(A/B-1)=2*(A-B)/(A+B):=by field_simp
  rw [eq,div_le_iff₀ ab];linarith

theorem two_clearance_log_slack {A B:ℝ} (ap:0<A) (bp:0<B) :
    |log (A/B)|-(A-B)/(A+B)*log (A/B)∈Set.Icc 0 2 := by
  rcases le_total B A with h|h
  · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div bp).mpr h))]
    exact positive_log_slack ap bp h
  · have e:=positive_log_slack bp ap h
    have rev:log (B/A)= -log (A/B):=by rw [←inv_div,Real.log_inv]
    rw [rev] at e
    rw [abs_of_nonpos (Real.log_nonpos (div_nonneg ap.le bp.le) ((div_le_one bp).mpr h))]
    have id:(B-A)/(B+A)= -((A-B)/(A+B)):=by rw [add_comm B A];ring
    rw [id,neg_mul_neg] at e;exact e

theorem original_selected_self_slack {p:Region} {q:ℝ} (h:Independent.allowed p q) :
    |diagForce p q|+wallSelector p q*diagForce p q∈Set.Icc 0 2 := by
  let A:=a p+sin q;let B:=b p-sin q
  have rng:=sin_range h
  have ap:0<A:=by dsimp [A];linarith only [rng.1]
  have bp:0<B:=sub_pos.mpr rng.2
  have selector:wallSelector p q= -((A-B)/(A+B)):=by
    have z:A+B=a p+b p:=by dsimp [A,B];ring
    rw [z];unfold wallSelector;dsimp [A,B];ring
  rw [selector,diagForce,diagonal_rad h]
  simpa only [A,B,neg_mul,←sub_eq_add_neg] using two_clearance_log_slack ap bp

def linearizedRow {n:ℕ} (p:Region) (k:ℕ) (w:Point n) (i:Fin n) :=
  diskPressureRow p w i/sqrt n+
    wallSelector p (2*apart w i)*((k:ℝ)*position w i+diskForceRow p w i/sqrt n)

theorem true_linearized_row {n k:ℕ} (hk:0<k) (hn:0<n) {p:Region} {η:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) (i:Fin n) :
    observedDiskRow p k w i-linearizedRow p k w i∈Set.Icc 0 (2/sqrt n) := by
  let q:=2*apart w i
  let x:ℝ:=(k:ℝ)*position w i+diskForceRow p w i/sqrt n
  have dn:=sqrt_pos.mpr (show 0<(n:ℝ) by exact_mod_cast hn)
  have sign : x= -(diagForce p q/sqrt n) := by
    dsimp [q,x]; rw [original_self_row hk S i];unfold position;ring
  have L:=original_selected_self_slack (p:=p) (q:=q) (by simpa [q,two_mul] using halfOk S i i)
  have eq:observedDiskRow p k w i-linearizedRow p k w i=
      (|diagForce p q|+wallSelector p q*diagForce p q)/sqrt n := by
    change _+|x|-(_+wallSelector p q*x)=_
    rw [sign,abs_neg,abs_div,abs_of_nonneg dn.le];ring
  rw [eq];exact ⟨div_nonneg L.1 dn.le,div_le_div_of_nonneg_right L.2 dn.le⟩

theorem true_selector_mean_budget {n k:ℕ} (hk:0<k) (hn:0<n) {p:Region} {η:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) :
    ((∑i,observedDiskRow p k w i)-(∑i,linearizedRow p k w i))/(n:ℝ)∈Set.Icc 0 (2/sqrt n) := by
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have bounds:=fun i=>true_linearized_row hk hn S i
  rw [←sum_sub_distrib]
  refine ⟨div_nonneg (sum_nonneg (fun i _=>(bounds i).1)) np.le,?_⟩
  rw [div_le_iff₀ np]
  have e:=sum_le_sum (s:=univ) (fun i _=>(bounds i).2)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℝ)] using e

theorem complementary_selector {p:Region} {η t r v μ:ℝ}
    (h:Independent.allowed p η) (K:KKT (sortedD p η) μ t r v) :
    r*|FlavorCertificate.J (sortedD p η) t r v|=
    r*wallSelector p (η-v)*FlavorCertificate.J (sortedD p η) t r v := by
  let D:=sortedD p η;let x:=FlavorCertificate.J D t r v
  have H:=sorted_pos h
  have ends:(-D.c)≤D.a:=by linarith only [H.1,H.2.2.1]
  have lo:=K.contact (-D.c) (show volt D (-D.c) from ⟨le_rfl,ends⟩)
  have hi:=K.contact D.a (show volt D D.a from ⟨ends,le_rfl⟩)
  have leq:η-D.a=lower p:=by unfold D sortedD lower;dsimp;ring
  have req:η-(-D.c)=upper p:=by unfold D sortedD upper;dsimp;ring
  change r*|x|=r*wallSelector p (η-v)*x
  by_cases r0:r=0
  · simp [r0]
  have rp:=lt_of_le_of_ne K.density (Ne.symm r0)
  rcases lt_trichotomy x 0 with neg|zero|pos
  · have eq:v= -D.c:=by
      apply le_antisymm _ K.angle.1
      by_contra! bad
      exact (not_lt_of_ge lo) (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg rp neg) (sub_pos.mpr bad))
    rw [eq,req,(wall_selector_ends p).2,abs_of_neg neg];ring
  · simp [zero]
  · have eq:v=D.a:=by
      apply le_antisymm K.angle.2
      by_contra! bad
      exact (not_lt_of_ge hi) (mul_neg_of_pos_of_neg (mul_pos rp pos) (sub_neg.mpr bad))
    rw [eq,leq,(wall_selector_ends p).1,abs_of_pos pos,mul_one]
#print axioms true_selector_mean_budget
#print axioms complementary_selector
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
