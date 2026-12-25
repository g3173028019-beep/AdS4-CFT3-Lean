import AdS4CFT3.DiskBlackBraneVacuumTube

/-!
# Uniform small-mass contraction window on the whole disk

The large radial-to-height coupling at a generic background is absent
at the vacuum. In the scaled momentum W the remaining coefficient is
t²/8 at m=0. All terms in the reversed momentum derivative carry an
explicit mass. These structural facts, not an assumed bound on the
Euler operator, give a common contraction constant 1/2 on a state ball.
-/
noncomputable section
open Real Set Metric
open scoped NNReal
namespace AdS4CFT3.DiskThermal.BlackBrane

structure FieldWindow (m b : ℝ) : Prop where
  positive : 0<b
  unitBound : b≤1
  mass : m∈Icc (0:ℝ) tubeMass
  continuous : ContinuousOn (fun s:Phase=>diskField m s.1 s.2) ((Icc (0:ℝ) 1) ×ˢ closedBall 0 b)
  center : ∀ t∈Icc (0:ℝ) 1, ‖diskField m t 0‖≤b/2
  lip : ∀ t∈Icc (0:ℝ) 1, ∀ z y : ℝ×ℝ, ‖z‖≤b → ‖y‖≤b →
    dist (diskField m t z) (diskField m t y)≤(1/2)*dist z y

theorem FieldWindow.map_ball {m b : ℝ} (W : FieldWindow m b) {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    {z : ℝ×ℝ} (h : ‖z‖≤b) : ‖diskField m t z‖≤b := by
  have l := W.lip t ht z 0 h (by simpa using W.positive.le)
  rw [dist_zero_right] at l
  have d := dist_triangle (diskField m t z) (diskField m t 0) 0
  rw [dist_zero_right,dist_zero_right] at d
  linarith [W.center t ht]

theorem tube_field_cont {s : Joint} (h : s∈vacuumTube) :
    ContinuousAt (fun x:Joint=>diskField x.2.1 x.1 x.2.2) s := by
  have C := (tube_coeff_smooth h).continuousAt
  have m : ContinuousAt (fun x:Joint=>x.2.1) s := by fun_prop
  have w : ContinuousAt (fun x:Joint=>x.2.2.2) s := by fun_prop
  exact ((C.fst.mul w).add (m.mul C.snd.fst)).prodMk (m.mul C.snd.snd)

private theorem triple_dist {x y : Joint} {B : ℝ} (a : dist (jetCoeffs x) (jetCoeffs y)≤B) :
    |jetA x-jetA y|≤B ∧ |jetB x-jetB y|≤B ∧ |jetC x-jetC y|≤B := by
  change max |jetA x-jetA y| (max |jetB x-jetB y| |jetC x-jetC y|)≤B at a
  exact ⟨(max_le_iff.mp a).1,(max_le_iff.mp (max_le_iff.mp a).2).1,(max_le_iff.mp (max_le_iff.mp a).2).2⟩

private theorem tube_of_norm {t m b : ℝ} {z : ℝ×ℝ} (t0 : t∈Icc (0:ℝ) 1) (m0 : m∈Icc (0:ℝ) tubeMass)
    (z0 : ‖z‖≤b) (b1 : b≤1) : (t,m,z)∈vacuumTube :=
  ⟨t0,m0,by simpa only [mem_closedBall,dist_zero_right] using z0.trans b1⟩

theorem small_mass_window : ∃ b>0, ∃ ε>0, ∀ m∈Icc (0:ℝ) ε, FieldWindow m b := by
  obtain ⟨K,hK⟩ := uniform_coefficient_lipschitz
  let b := 1/(16*(1+K:ℝ))
  have kn := K.coe_nonneg
  have den : 0<16*(1+K:ℝ) := by positivity
  have bp : 0<b := one_div_pos.mpr den
  have b1 : b≤1 := (div_le_iff₀ den).mpr (by linarith)
  have kb : (K:ℝ)*b ≤ 1/16 := by unfold b; rw [←mul_div_assoc]; apply (div_le_iff₀ den).mpr; linarith
  let ε := min tubeMass (b/32)
  have ep : 0<ε := lt_min tubeMass_pos (by linarith)
  refine ⟨b,bp,ε,ep,?_⟩
  intro m hm
  have m0 : m∈Icc (0:ℝ) tubeMass := ⟨hm.1,hm.2.trans (min_le_left _ _)⟩
  have mb32 := hm.2.trans (min_le_right tubeMass (b/32))
  have mb : m≤b := by linarith
  have bounds {t : ℝ} (ht : t∈Icc (0:ℝ) 1) {z : ℝ×ℝ} (hz : ‖z‖≤b) :
      |jetA (t,m,z)|≤1/4 ∧ |jetB (t,m,z)|≤2 ∧ |jetC (t,m,z)|≤13 := by
    have T := tube_of_norm ht m0 hz b1
    have V : (t,0,(0,0))∈vacuumTube := tube_of_norm ht ⟨le_rfl,tubeMass_pos.le⟩
      (show ‖(0 : ℝ×ℝ)‖≤1 by norm_num [Prod.norm_def]) le_rfl
    have distB : dist (t,m,z) (t,0,(0,0))≤b := by
      rw [dist_prod_same_left,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg m0.1]
      exact max_le mb (by simpa only [show ((0:ℝ),0)=(0:ℝ×ℝ) from rfl,dist_zero_right] using hz)
    have L := (hK.dist_le_mul _ T _ V).trans ((mul_le_mul_of_nonneg_left distB kn).trans kb)
    rw [vacuum_coefficients] at L
    change max |jetA (t,m,z)-t^2/8| (max |jetB (t,m,z)- -t^4| |jetC (t,m,z)- -12*t|)≤1/16 at L
    have A := (max_le_iff.mp L).1
    obtain ⟨B,C⟩ := max_le_iff.mp (max_le_iff.mp L).2
    rw [abs_le] at A B C ⊢
    have t2 := pow_le_one₀ (n:=2) ht.1 ht.2
    have t4 := pow_le_one₀ (n:=4) ht.1 ht.2
    constructor
    · constructor <;> linarith [sq_nonneg t]
    · rw [abs_le,abs_le]
      constructor <;> constructor <;> linarith [ht.1,ht.2,pow_nonneg ht.1 4]
  refine ⟨bp,b1,m0,?_,?_,?_⟩
  · intro s hs
    have hz : ‖s.2‖≤b := by simpa only [mem_closedBall,dist_zero_right] using hs.2
    have C := tube_field_cont (tube_of_norm hs.1 m0 hz b1)
    have D : ContinuousAt (fun q:Phase=>(q.1,m,q.2)) s := by fun_prop
    have E : ContinuousAt ((fun x:Joint=>diskField x.2.1 x.1 x.2.2) ∘ (fun q:Phase=>(q.1,m,q.2))) s := ContinuousAt.comp (f:=fun q:Phase=>(q.1,m,q.2)) (x:=s) C D
    exact E.continuousWithinAt
  · intro t ht
    have B := bounds ht (z:=0) (by simpa using bp.le)
    change max |jetA (t,m,0)*(0:ℝ)+m*jetB (t,m,0)| |m*jetC (t,m,0)|≤b/2
    rw [mul_zero,zero_add,abs_mul,abs_mul,abs_of_nonneg m0.1]
    exact max_le ((mul_le_mul_of_nonneg_left B.2.1 m0.1).trans (by linarith))
      ((mul_le_mul_of_nonneg_left B.2.2 m0.1).trans (by linarith))
  · intro t ht z y hz hy
    let Z : Joint := (t,m,z)
    let Y : Joint := (t,m,y)
    have H := hK.dist_le_mul _ (tube_of_norm ht m0 hz b1) _ (tube_of_norm ht m0 hy b1)
    rw [dist_prod_same_left,dist_prod_same_left] at H
    obtain ⟨A,B,C⟩ := triple_dist H
    let D := dist z y
    have Dz : |z.2-y.2|≤D := le_max_right _ _
    have wy : |y.2|≤b := (norm_snd_le y).trans hy
    have aZ := (bounds ht hz).1
    have D0 : 0≤D := dist_nonneg
    have KM : (K:ℝ)*m ≤ 1/16 := (mul_le_mul_of_nonneg_left mb kn).trans kb
    change max |jetA Z*z.2+m*jetB Z-(jetA Y*y.2+m*jetB Y)| |m*jetC Z-m*jetC Y|≤(1/2)*D
    apply max_le
    · have aq : |jetA Z*(z.2-y.2)| ≤ 1/4*D := by rw [abs_mul]; exact mul_le_mul aZ Dz (abs_nonneg _) (by norm_num)
      have da : |(jetA Z-jetA Y)*y.2| ≤ ((K:ℝ)*D)*b := by rw [abs_mul]; exact mul_le_mul A wy (abs_nonneg _) (mul_nonneg kn D0)
      have db : |m*(jetB Z-jetB Y)| ≤ m*((K:ℝ)*D) := by rw [abs_mul,abs_of_nonneg m0.1]; exact mul_le_mul_of_nonneg_left B m0.1
      rw [show jetA Z*z.2+m*jetB Z-(jetA Y*y.2+m*jetB Y)=jetA Z*(z.2-y.2)+(jetA Z-jetA Y)*y.2+m*(jetB Z-jetB Y) by ring]
      apply (abs_add_le _ _).trans
      have L := abs_add_le (jetA Z*(z.2-y.2)) ((jetA Z-jetA Y)*y.2)
      nlinarith [mul_le_mul_of_nonneg_right kb D0,mul_le_mul_of_nonneg_right KM D0]
    · rw [←mul_sub,abs_mul,abs_of_nonneg m0.1]
      apply (mul_le_mul_of_nonneg_left C m0.1).trans
      nlinarith [mul_le_mul_of_nonneg_right KM D0]

#print axioms small_mass_window
end AdS4CFT3.DiskThermal.BlackBrane
