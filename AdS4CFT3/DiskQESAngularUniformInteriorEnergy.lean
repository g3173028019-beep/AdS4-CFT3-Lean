import AdS4CFT3.DiskQESAngularModeInteriorC2Estimate

/-!
# Frequency-uniform true interior weighted energy

The explicit closed physical subchart estimates imply
uniform quadratic energy on each b≤t≤c<1. Both derivative
and angular height terms decay at least n⁻² after squaring;
we retain a uniform bound to combine it with the true
physical endpoint estimates.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT Renyi.Disk

def interiorModeEnergyEnvelope (a b c d : ℝ) :=
  (modeRadialConst b c d a)^2/b^2+1/(a^2*b^2*(1-d^2))

theorem interior_mode_energy_envelope_nonneg {a b c d : ℝ} (A : 0<a) (B : 0<b) (BC : b≤c) (CD : c<d) (D : d<1):
    0 ≤ interiorModeEnergyEnvelope a b c d := by
  have G:=Renyi.Disk.gap (B.le.trans (BC.trans CD.le)) D
  unfold interiorModeEnergyEnvelope;positivity

theorem actual_mode_interior_uniform_energy {n : ℕ} (N : 0<n) {j : ℝ→ℝ} (J : InteriorSource j)
    {a b c d C : ℝ} (A : 0<a) (B : 0<b) (BC : b≤c) (CD : c<d) (D : d<1) (C0 : 0≤C)
    (U : ∀t∈Icc (0:ℝ) 1,|j t|≤C) (Z : ∀t∈Ioo (0:ℝ) a,j t=0)
    {t : ℝ} (T : t∈Icc b c):
    modeWeakPair n (positiveLeadingResponse n j) (positiveLeadingResponse n j) t≤C^2*interiorModeEnergyEnvelope a b c d := by
  let u:=positiveLeadingResponse n j
  let K:=modeRadialConst b c d a
  have N0:0<(n:ℝ):=by exact_mod_cast N
  have N1:1≤(n:ℝ):=by exact_mod_cast N
  have N2:1≤(n:ℝ)^2:=by nlinarith only [N1,sq_nonneg ((n:ℝ)-1)]
  have X:t∈Ioo (0:ℝ) 1:=⟨B.trans_le T.1,T.2.trans_lt (CD.trans D)⟩
  have ⟨G,_,Pr,Wa⟩:=interior_weight_bounds B D (show t∈Icc b d from ⟨T.1,T.2.trans CD.le⟩)
  have P:0≤radialWeight t:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).le
  have W:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
  have K0:=mode_radial_const_nonneg B BC CD D A
  have Ur:=actual_mode_radial_deriv_uniform_decay N J A C0 B BC CD D U Z T
  have Ur0:|deriv u t|≤C*K:=Ur.trans (div_le_self (mul_nonneg C0 K0) N1)
  have Ur2:(deriv u t)^2≤(C*K)^2:=by
    have E:|deriv u t|^2≤(C*K)^2:=(sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr Ur0
    simpa only [sq_abs] using E
  have R:radialWeight t*(deriv u t)^2≤C^2*K^2/b^2:=
    (mul_le_mul Pr Ur2 (sq_nonneg _) (one_div_nonneg.mpr (sq_nonneg _))).trans_eq (by ring)
  have Ua:=actual_mode_uniform_height_bound N J A C0 U Z t (Ioo_subset_Icc_self X)
  have Ua2:(u t)^2≤((C/a)/(n:ℝ)^2)^2:=by
    have E:|u t|^2≤((C/a)/(n:ℝ)^2)^2:=(sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr Ua
    simpa only [sq_abs] using E
  have V: (n:ℝ)^2*(u t)^2≤C^2/a^2:=by
    have E:=mul_le_mul_of_nonneg_left Ua2 (sq_nonneg (n:ℝ))
    have M:(n:ℝ)^2*((C/a)/(n:ℝ)^2)^2=(C^2/a^2)/(n:ℝ)^2:=by field_simp [A.ne',N0.ne'] <;> ring
    rw [M] at E
    exact E.trans (div_le_self (by positivity) N2)
  have Q:(n:ℝ)^2*angularWeight t*(u t)^2≤C^2/(a^2*b^2*(1-d^2)):=by
    have E:=mul_le_mul Wa V (mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg (u t))) (one_div_nonneg.mpr (mul_nonneg (sq_nonneg _) G.le))
    convert E using 1 <;>field_simp [A.ne',B.ne',G.ne'] <;>ring
  unfold modeWeakPair
  calc
    _=radialWeight t*(deriv u t)^2+(n:ℝ)^2*angularWeight t*(u t)^2:=by ring
    _≤_ :=(add_le_add R Q).trans_eq (by unfold interiorModeEnergyEnvelope K;ring)

#print axioms actual_mode_interior_uniform_energy
end AdS4CFT3.DiskQES.Angular
