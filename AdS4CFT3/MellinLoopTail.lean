import AdS4CFT3.MellinPureMoment
import AdS4CFT3.MellinLoopAsymptotic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! # Endpoint dominance of the R|R⁴ Lorentzian inversion
The constant term of the positive crossed cut survives in the leading
large-spin tail. Higher pure and angular terms are bounded using the exact
factorial moments, not by interchanging a divergent expansion. -/
namespace AdS4CFT3.MellinLoopTail
open Real MeasureTheory Set Filter Finset MellinInversionZeta MellinInversionResolvent
open MellinInversionSequence (P Q W u v up vp ui vi)
open MellinInversionFamily (st physicalEuler)
open MellinCrossedChannels (a₃ b₃)
open scoped Topology
noncomputable section
theorem rising (m k:ℕ):P (m+k+1) m=(m.factorial:ℚ)^2/((k+1).ascFactorial (2*m+2):ℚ):=by
  rw [MellinPureMoment.exact_moment,show 2*m+k+2=k+(2*m+2) by omega,←Nat.factorial_mul_ascFactorial];push_cast;field_simp [Nat.factorial_ne_zero]
theorem bounded (j m:ℕ)(lo:1≤m)(hi:m≤7):
    0≤(P (j+8) m:ℝ) ∧ (P (j+8) m:ℝ)≤(m.factorial:ℝ)^2/((j:ℝ)+1)^4:=by
  let k:=j+7-m
  have e:m+k+1=j+8:=by dsimp [k];omega
  have H:=rising m k;rw [e] at H;rw [H];push_cast
  have b:(j+1)^4≤(k+1).ascFactorial (2*m+2):=calc
    (j+1)^4≤(k+1)^4:=Nat.pow_le_pow_left (by dsimp [k];omega) 4
    _≤(k+1)^(2*m+2):=Nat.pow_le_pow_right (by omega) (by omega)
    _≤_:=Nat.pow_succ_le_ascFactorial _ _
  constructor
  · positivity
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity);exact_mod_cast b
def h (j:ℕ):ℝ:=1/((j:ℝ)+1)
def weight (j:ℕ):ℝ:=((j:ℝ)+6)^2
theorem h_zero:Tendsto h atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
theorem high (m:ℕ)(lo:1≤m)(hi:m≤7):
    Tendsto (fun j=>weight j*(P (j+8) m:ℝ)) atTop (𝓝 0):=by
  have lim:Tendsto (fun j=>(m.factorial:ℝ)^2*(1+5*h j)^2*(h j)^2) atTop (𝓝 0):=by
    have c:ContinuousAt (fun t:ℝ=>(m.factorial:ℝ)^2*(1+5*t)^2*t^2) 0:=by fun_prop
    simpa [Function.comp_def] using c.tendsto.comp h_zero
  apply squeeze_zero (fun j=>mul_nonneg (sq_nonneg _) (bounded j m lo hi).1) _ lim
  intro j;calc
    _≤weight j*((m.factorial:ℝ)^2/((j:ℝ)+1)^4):=mul_le_mul_of_nonneg_left (bounded j m lo hi).2 (sq_nonneg _)
    _=_:=by unfold weight h;field_simp <;>ring
theorem leading:Tendsto (fun j=>weight j*(P (j+8) 0:ℝ)) atTop (𝓝 1):=by
  have e (j:ℕ):weight j*(P (j+8) 0:ℝ)=(1+5*h j)^2/((1+7*h j)*(1+8*h j)):=by
    have h0:=rising 0 (j+7);simp [Nat.ascFactorial] at h0
    rw [h0];unfold weight h;push_cast;field_simp <;>ring
  simp_rw [e]
  have c:ContinuousAt (fun t:ℝ=>(1+5*t)^2/((1+7*t)*(1+8*t))) 0:=by fun_prop (disch:=norm_num)
  simpa [Function.comp_def] using c.tendsto.comp h_zero
def ang (n m:ℕ):ℝ:=(Q n m:ℝ)+(W n m:ℝ)*π^2
theorem compare (n m:ℕ)(hm:m<n):0≤ang n m ∧ ang n m≤(P n m:ℝ):=by
  have h0:∀ᵐ x ∂nu,0≤u n m x ∧ v n m x≤u n m x ∧ 0≤v n m x:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h:0<x:=hx;have sp:=sqrt_pos.mpr h
    have zz:0<MellinInversionFubini.theta x:=by unfold MellinInversionFubini.theta;exact div_pos (arctan_pos.mpr sp) sp
    have bound:MellinInversionFubini.theta x≤1:=by unfold MellinInversionFubini.theta;exact (div_le_one sp).2 (arctan_le_self sp.le)
    have pos:0≤u n m x:=by unfold u;rw [←physicalEuler n h];exact mul_nonneg (pow_nonneg h.le _) (MellinLoopRegge.E_pos _ h).le
    change 0≤u n m x ∧ u n m x*MellinInversionFubini.theta x≤u n m x ∧ 0≤u n m x*MellinInversionFubini.theta x
    exact ⟨pos,mul_le_of_le_one_right pos bound,mul_nonneg pos zz.le⟩
  unfold ang;rw [←vp _ _ hm,←up _ _ hm]
  exact ⟨integral_nonneg_of_ae (h0.mono fun _ h=>h.2.2),integral_mono_ae (vi _ _ hm) (ui _ _ hm) (h0.mono fun _ h=>h.2.1)⟩
theorem higherAngular (m:ℕ)(lo:1≤m)(hi:m≤7):
    Tendsto (fun j=>weight j*ang (j+8) m) atTop (𝓝 0):=by
  exact squeeze_zero (fun j=>mul_nonneg (sq_nonneg _) (compare _ _ (by omega)).1)
    (fun j=>mul_le_mul_of_nonneg_left (compare _ _ (by omega)).2 (sq_nonneg _)) (high m lo hi)
theorem crossed (j:ℕ):MellinLoopAsymptotic.M (j+8)=∑i:Fin 7,((a₃ i:ℝ)*(P (j+8) i.val:ℝ)+9*(b₃ i:ℝ)*ang (j+8) (i.val+1)):=by
  unfold MellinLoopAsymptotic.M MellinLoopAsymptotic.f MellinLoopAsymptotic.shape
  rw [MellinInversionTower.moments a₃ b₃ (by omega)]
  simp only [MellinInversionTower.aa,MellinInversionTower.bb,Rat.cast_sum,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,ang,sum_mul,←sum_add_distrib]
  apply sum_congr rfl;intro i _;ring
theorem constant:Tendsto (fun j=>weight j*MellinLoopAsymptotic.M (j+8)) atTop (𝓝 4480):=by
  have lim (i:Fin 7):Tendsto (fun j=>(a₃ i:ℝ)*(weight j*(P (j+8) i.val:ℝ))+9*(b₃ i:ℝ)*(weight j*ang (j+8) (i.val+1)))
      atTop (𝓝 (if i=0 then (a₃ i:ℝ) else 0)):=by
    have l:=higherAngular (i.val+1) (by omega) (by omega)
    by_cases e:i=0
    · subst i;simpa using (leading.const_mul (a₃ 0:ℝ)).add (l.const_mul (9*(b₃ 0:ℝ)))
    · have hi : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr (fun z=>e (Fin.ext z))
      simpa [e] using ((high i.val hi (by omega)).const_mul (a₃ i:ℝ)).add (l.const_mul (9*(b₃ i:ℝ)))
  have l:=tendsto_finsetSum univ (fun i _=>lim i)
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at l
  convert! l using 1
  · funext j;rw [crossed,mul_sum];apply sum_congr rfl;intro i _;ring
theorem magnitude:Tendsto (fun j=>(MellinLoopRegge.mag (j+6):ℝ)) atTop (𝓝 196608):=by
  let g (t:ℝ):=12288*(2+13*t)*(2+15*t)^2*(2+17*t)/((1+6*t)*(1+7*t)*(1+8*t)*(1+9*t))
  have e (j:ℕ):(MellinLoopRegge.mag (j+6):ℝ)=g (h j):=by unfold MellinLoopRegge.mag g h;push_cast;field_simp <;>ring
  have c:ContinuousAt g 0:=by unfold g;fun_prop (disch:=norm_num)
  simp_rw [e];have l:=c.tendsto.comp h_zero;convert! l using 1;norm_num [g]
theorem physical:Tendsto (fun j:ℕ=>((j:ℝ)+6)^2*MellinLongLoop.shift (j+6)) atTop
    (𝓝 (-880803840*MellinProtectedLoop.scale/π^2)):=by
  have l:=(magnitude.mul constant).const_mul (-MellinLoopAsymptotic.C)
  convert! l using 1
  · funext j;rw [MellinLoopAsymptotic.physical _ (by omega)];unfold weight;ring
  · unfold MellinLoopAsymptotic.C;ring
#print axioms physical
end
end AdS4CFT3.MellinLoopTail
