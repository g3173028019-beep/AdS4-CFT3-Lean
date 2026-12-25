import AdS4CFT3.TwistedFlavorPotentialLimit
/-!
# Quantitative recovery on a growing radial mesh
The coarse cells in the finite original Bethe trial were separated by
a microscopic gap of order √N/M². Polynomial bounds suffice for
an explicit recovery rate; no optimal exponent is needed here.
-/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Finset Real Set

def gridWidth (D : Charges) (k : ℝ) := stop D k - start D k

def gridSensitivityCap (D : Charges) (k : ℝ) :=
  k*(|start D k|+gridWidth D k)*max D.c D.a+2*pcap D/gridWidth D k

theorem true_mesh_sensitivity_bound {D : Charges} (H:D.positive) (o:D.ordered)
    {k:ℝ} (kp : 0<k) {M:ℕ} (hm : 0<M) :
    meshSensitivity D k M ≤ (M:ℝ)^2*gridSensitivityCap D k := by
  let W:=gridWidth D k; let cap:=max D.c D.a; let m:ℝ:=M
  have wp : 0<W := sub_pos.mpr (start_lt_stop H o kp)
  have mp : 0<m := by change 0<(M:ℝ); exact_mod_cast hm
  have m1 : 1≤m := by change 1≤(M:ℝ); exact_mod_cast hm
  have cap0 : 0≤cap := H.1.le.trans (le_max_right ..)
  have b : 0≤k*(|start D k|+W)*cap := by positivity
  let δ:=step D k M
  have hδ : δ=W/m := rfl
  have δp : 0≤δ := (step_pos H o kp hm).le
  have exactWidth : m*δ=W := by rw [hδ]; field_simp
  have each (j:Fin M) : sensitivity D k (base (start D k) δ j) δ ≤
      m*gridSensitivityCap D k := by
    have jm : (j:ℝ)≤m := by change (j.val:ℝ)≤(M:ℝ); exact_mod_cast j.isLt.le
    have ju : (j:ℝ)*δ ≤ W := exactWidth ▸ mul_le_mul_of_nonneg_right jm δp
    have jn : 0≤(j:ℝ)*δ := mul_nonneg (by positivity) δp
    have u : |base (start D k) δ j|≤|start D k|+W := by
      unfold base; apply (abs_add_le ..).trans
      rw [abs_of_nonneg jn]
      exact add_le_add_right ju _
    have main := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u kp.le) cap0).trans
      (le_mul_of_one_le_left b m1)
    have E : 2*pcap D/δ=m*(2*pcap D/W) := by rw [hδ]; field_simp
    unfold sensitivity; rw [E]
    change _ ≤ m*(k*(|start D k|+W)*cap+2*pcap D/W)
    linarith only [main]
  have h:=sum_le_sum (s:=univ) (fun j _=>each j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold meshSensitivity; change _≤m^2*gridSensitivityCap D k
  exact h.trans_eq (by dsimp [m];ring)

theorem grid_cap_nonneg {D : Charges} (H:D.positive) (o:D.ordered) {k:ℝ} (kp:0<k) :
    0≤gridSensitivityCap D k := by
  have wp : 0<gridWidth D k := sub_pos.mpr (start_lt_stop H o kp)
  have cp : 0≤max D.c D.a := H.1.le.trans (le_max_right ..)
  have pp : 0≤pcap D := by unfold pcap; positivity
  unfold gridSensitivityCap; positivity
end AdS4CFT3.Twisted.FlavorCertificate
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate

private theorem exp_moment_le {x:ℝ} (hx:0≤x) (n:ℕ) :
    x^n*exp (-x) ≤ (n.factorial:ℝ) := by
  have fac : 0<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have e:= (div_le_iff₀ fac).mp (Real.pow_div_factorial_le_exp x hx n)
  rw [exp_neg]
  simpa only [div_eq_mul_inv] using (div_le_iff₀ (exp_pos x)).mpr (e.trans_eq (mul_comm ..))

/-- The gap suppression is a polynomially uniform bound in N and M;
taking N→∞ at fixed M is insufficient for logarithmic Weyl costs. -/
theorem recovery_cross_rate {d m W:ℝ} (m1:1≤m) (wp:0<W) (dom:m^5≤d) :
    m*d*exp (-(d*((W/m)/(m+1)))) ≤ 8/W^2 := by
  have mp:0<m:=zero_lt_one.trans_le m1
  have dp:0<d:=(pow_pos mp 5).trans_le dom
  have up:0<m+1:=by positivity
  let t:=d*((W/m)/(m+1))
  have tp:0<t:=by dsimp [t];positivity
  have e:=exp_moment_le tp.le 2
  norm_num [Nat.factorial] at e
  have m2 : (m+1)^2≤4*m^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr m1) (show 0≤3*m+1 by positivity)]
  have rat : m*d/t^2 ≤ 4/W^2 := by
    have id : m*d/t^2=m^3*(m+1)^2/(d*W^2) := by dsimp [t];field_simp [mp.ne',up.ne',wp.ne',dp.ne'] <;>ring
    rw [id,div_le_div_iff₀ (mul_pos dp (sq_pos_of_pos wp)) (sq_pos_of_pos wp)]
    have b:=mul_le_mul_of_nonneg_left m2 (pow_nonneg mp.le 3)
    have c:=mul_le_mul_of_nonneg_right (show m^3*(m+1)^2≤4*d by nlinarith only [b,dom]) (sq_nonneg W)
    nlinarith only [c]
  have m0 : 0≤m*d/t^2 := by positivity
  calc
    _=(m*d/t^2)*(t^2*exp (-t)) := by change m*d*exp (-t)=_;field_simp [tp.ne']
    _≤(m*d/t^2)*2 := mul_le_mul_of_nonneg_left e m0
    _≤(4/W^2)*2 := mul_le_mul_of_nonneg_right rat (by norm_num)
    _=_ := by ring

/-- Even the M separate truncation tails divided by a shrinking mesh
are O(1/M); T=M is already a valid growing cutoff. -/
theorem recovery_stencil_rate {m W:ℝ} (m1:1≤m) (wp:0<W) :
    m*(m*(err m/(W/m))) ≤ 120*Vbound*(exp 1+4)/W := by
  have mp:=zero_lt_one.trans_le m1
  have m2:=one_le_pow₀ m1 (n:=2)
  have m3:=pow_nonneg mp.le 3
  have m5:=exp_moment_le mp.le 5
  norm_num [Nat.factorial] at m5
  have xy : exp 1*m^2+2*m+2 ≤ (exp 1+4)*m^2 := by
    nlinarith only [m2,mul_nonneg mp.le (sub_nonneg.mpr m1)]
  have xyle:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right xy m3) (exp_pos (-m)).le
  have ee:=mul_le_mul_of_nonneg_left m5 (show 0≤exp 1+4 by positivity)
  have v:=mul_le_mul_of_nonneg_left (show (exp 1*m^2+2*m+2)*m^3*exp (-m)≤(exp 1+4)*120 by
    nlinarith only [xyle,ee]) Vbound_nonneg
  rw [le_div_iff₀ wp]
  unfold err
  have id : m*(m*((Vbound*(exp 1*m^2+2*m+2)*exp (-m))/(W/m)))*W=
      Vbound*((exp 1*m^2+2*m+2)*m^3*exp (-m)) := by field_simp [mp.ne',wp.ne'] <;>ring
  rw [id];linarith only [v]

#print axioms recovery_cross_rate
#print axioms recovery_stencil_rate
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
