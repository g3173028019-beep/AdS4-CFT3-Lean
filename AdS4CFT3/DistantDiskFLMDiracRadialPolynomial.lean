import AdS4CFT3.DistantDiskFLMDiracRadialLadder

/-!
# Positive exact integer-mass Dirac transfer and its infrared branch

The decaying radial solution is an exponential times finite
polynomial Laurent factors in v=1/(pz), with opposite signs of its
two chiral amplitudes. The growing branch is the same factors at
−v, multiplied by (−1)^m. Both limits are derived from these exact
polynomials rather than asserted asymptotics of special functions.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracRadial

def polyn : ℕ→ℝ→ℝ×ℝ
  | 0 => fun _=> (1,1)
  | n+1=>fun v=>((polyn n v).2,(polyn n v).1+(2*(n:ℝ)+1)*v*(polyn n v).2)

def decaying (p : ℝ) (m : ℕ) := branch p (-1) m
def growing (p : ℝ) (m : ℕ) := branch p 1 m

theorem decaying_exact (p z : ℝ) (m : ℕ) :
    (decaying p m).f z=exp (-p*z)*(polyn m (1/(p*z))).1 ∧
    (decaying p m).g z= -exp (-p*z)*(polyn m (1/(p*z))).2 := by
  induction m with
  | zero => simp [decaying,branch,seed,polyn]
  | succ m IH =>
    change -(decaying p m).g z=exp (-p*z)*(polyn m (1/(p*z))).2 ∧
      -(decaying p m).f z+factor p m z*(decaying p m).g z=
        -exp (-p*z)*((polyn m (1/(p*z))).1+(2*(m:ℝ)+1)*(1/(p*z))*(polyn m (1/(p*z))).2)
    rw [IH.1,IH.2]; unfold factor; constructor <;> ring

theorem growing_exact (p z : ℝ) (m : ℕ) :
    (growing p m).f z=(-1:ℝ)^m*exp (p*z)*(polyn m (-(1/(p*z)))).1 ∧
    (growing p m).g z=(-1:ℝ)^m*exp (p*z)*(polyn m (-(1/(p*z)))).2 := by
  induction m with
  | zero => simp [growing,branch,seed,polyn]
  | succ m IH =>
    change -(growing p m).g z=(-1:ℝ)^(m+1)*exp (p*z)*(polyn m (-(1/(p*z)))).2 ∧
      -(growing p m).f z+factor p m z*(growing p m).g z=
        (-1:ℝ)^(m+1)*exp (p*z)*((polyn m (-(1/(p*z)))).1+(2*(m:ℝ)+1)*(-(1/(p*z)))*(polyn m (-(1/(p*z)))).2)
    rw [IH.1,IH.2,pow_succ]; unfold factor; constructor <;> ring

theorem poly_zero (m : ℕ) : polyn m 0=(1,1) := by
  induction m with
  | zero => rfl
  | succ n IH => simp [polyn,IH]

theorem poly_cont (m : ℕ) : Continuous (polyn m) := by
  induction m with
  | zero => exact continuous_const
  | succ n IH =>
    change Continuous (fun v:ℝ=>((polyn n v).2,(polyn n v).1+(2*(n:ℝ)+1)*v*(polyn n v).2))
    exact IH.snd.prodMk (IH.fst.add (((continuous_id.const_mul (2*(n:ℝ)+1))).mul IH.snd))

theorem positive_poly (m : ℕ) {v : ℝ} (V : 0≤v) : 0<(polyn m v).1 ∧ 0<(polyn m v).2 := by
  induction m with
  | zero => simp [polyn]
  | succ m IH =>
    exact ⟨IH.2,add_pos_of_pos_of_nonneg IH.1 (mul_nonneg (mul_nonneg (by positivity) V) IH.2.le)⟩

theorem decaying_sign {p z : ℝ} (P : 0<p) (Z : 0<z) (m : ℕ) :
    0<(decaying p m).f z ∧ (decaying p m).g z<0 := by
  rw [(decaying_exact p z m).1,(decaying_exact p z m).2]
  obtain ⟨F,G⟩:=positive_poly m (show 0≤1/(p*z) by positivity)
  exact ⟨mul_pos (exp_pos _) F,mul_neg_of_neg_of_pos (neg_lt_zero.mpr (exp_pos _)) G⟩

theorem v_tends_zero {p : ℝ} (P : 0<p) : Tendsto (fun z:ℝ=>1/(p*z)) atTop (𝓝 0) := by
  have H:=tendsto_inv_atTop_zero.const_mul p⁻¹
  rw [mul_zero] at H; apply H.congr; intro z; simp [div_eq_mul_inv,mul_inv_rev]; ring

theorem polynomial_IR {p : ℝ} (P : 0<p) (m : ℕ) :
    Tendsto (fun z=>polyn m (1/(p*z))) atTop (𝓝 (1,1)) := by
  have H:=((poly_cont m).continuousAt (x:=(0:ℝ))).tendsto.comp (v_tends_zero P)
  rwa [poly_zero] at H

theorem decay_at_infinity {p : ℝ} (P : 0<p) (m : ℕ) :
    Tendsto (decaying p m).f atTop (𝓝 0) ∧ Tendsto (decaying p m).g atTop (𝓝 0) := by
  have T : Tendsto (fun z:ℝ=> -p*z) atTop atBot := (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr P)).2 tendsto_id
  have E:=tendsto_exp_atBot.comp T
  have H:=polynomial_IR P m
  rw [nhds_prod_eq] at H
  constructor
  · have J:=E.mul H.fst; simp only [zero_mul] at J; exact J.congr fun z=>(decaying_exact p z m).1.symm
  · have J:=E.neg.mul H.snd; simp only [neg_zero,zero_mul] at J; exact J.congr fun z=>(decaying_exact p z m).2.symm

theorem growing_normalized {p : ℝ} (P : 0<p) (m : ℕ) :
    Tendsto (fun z:ℝ=>(growing p m).f z/exp (p*z)) atTop (𝓝 ((-1:ℝ)^m)) := by
  have U:=(v_tends_zero P).neg; rw [neg_zero] at U
  have H:=((poly_cont m).continuousAt (x:=(0:ℝ))).tendsto.comp U
  rw [poly_zero,nhds_prod_eq] at H
  have D:=H.fst.const_mul ((-1:ℝ)^m); rw [mul_one] at D
  apply D.congr; intro z; rw [(growing_exact p z m).1]; simp only [Function.comp_apply]; field_simp [(exp_pos _).ne'] <;> ring

#print axioms decaying_exact
#print axioms growing_exact
#print axioms decay_at_infinity
#print axioms growing_normalized
end AdS4CFT3.DistantDiskFLM.DiracRadial
