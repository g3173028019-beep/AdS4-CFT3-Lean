import AdS4CFT3.TwistedFlavorHandleCoefficientCriterion
/-!
# Pair pressure left after paying the absolute signed chiral force

The two flavor doublets have distinct nonzero splittings. Interlacing
forces the first harmonic of each vector-subtracted doublet, separately,
to be positive. Both signs of the chiral interaction are therefore
dominated with a strict exponential margin. In a physical many-color
configuration this margin is *additional* to the CS work; it is not a
second estimate of the same pressure.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Complex Set Finset Filter FlavorCertificate Independent Baryonic RadialBethe Chamber Chamber.Homotopy
open scoped Topology

def residualPressure (p:Region) : ℝ :=
  Real.sin ((p.α+p.β)/2)*(1-max |Real.cos p.α| |Real.cos p.β|)

theorem residual_pressure_pos {p:Region} (ha:0<p.α) (hb:0<p.β) : 0<residualPressure p := by
  have unit {z:ℝ} (a:0<z) (b:z<Real.pi):|Real.cos z|<1:=by
    have s:=Real.sin_pos_of_pos_of_lt_pi a b
    apply (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs];nlinarith only [Real.sin_sq_add_cos_sq z,sq_pos_of_pos s]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [p.total,Real.pi_pos]))
    (sub_pos.mpr (max_lt (unit ha p.απ) (unit hb p.βπ)))

theorem common_gauge_harmonic {p:Region} {x y:ℝ}
    (hx:x∈Icc (lower p/2) (upper p/2)) (hy:y∈Icc (lower p/2) (upper p/2)) :
    Real.sin ((p.α+p.β)/2)≤Real.cos (y-x) ∧ |Real.sin (x+y)|≤Real.cos (y-x) := by
  let d:=|y-x|;let q:=x+y;let T:=(p.α+p.β)/2
  obtain ⟨_,cap,lo,hi⟩:=marks_window hx hy
  unfold upper at lo;unfold lower at hi
  change d≤Real.pi/2-p.β-q at lo;change d≤q-(-(Real.pi/2)+p.α) at hi
  have t0:0≤T:=by dsimp [T];linarith [p.α0,p.β0]
  have sz:d≤Real.pi/2-T:=by dsimp [T];linarith only [lo,hi]
  have g:=Real.strictAntiOn_cos.antitoneOn
    (show d∈Icc 0 Real.pi from ⟨abs_nonneg _,by linarith [Real.pi_pos,cap]⟩)
    (show Real.pi/2-T∈Icc 0 Real.pi from ⟨(abs_nonneg _).trans sz,by linarith [Real.pi_pos]⟩) sz
  dsimp only [d] at g;rw [Real.cos_abs,Real.cos_pi_div_two_sub] at g
  refine ⟨g,?_⟩
  have one:Real.pi/2-q∈Icc d (2*Real.pi-d):=⟨by linarith [p.β0],by linarith [p.α0,Real.pi_pos]⟩
  have two:Real.pi+(Real.pi/2-q)∈Icc d (2*Real.pi-d):=⟨by linarith [p.β0,Real.pi_pos],by linarith [p.α0]⟩
  have m:=cosine_chord_order (abs_nonneg (y-x)) one
  have n:=cosine_chord_order (abs_nonneg (y-x)) two
  rw [Real.cos_pi_div_two_sub,Real.cos_abs] at m
  rw [add_comm Real.pi,Real.cos_add_pi,Real.cos_pi_div_two_sub,Real.cos_abs] at n
  exact abs_le.mpr ⟨by linarith only [n],m⟩

theorem doublet_harmonics {p:Region} {x y:ℝ}
    (hx:x∈Icc (lower p/2) (upper p/2)) (hy:y∈Icc (lower p/2) (upper p/2)) :
    let d:=y-x;let q:=x+y
    residualPressure p≤Real.cos d-(Real.cos (aMinus p q)+Real.cos (aPlus p q))/2 ∧
    residualPressure p≤Real.cos d-(Real.cos (cPlus p q)+Real.cos (cMinus p q))/2 := by
  intro d q
  let m:=max |Real.cos p.α| |Real.cos p.β|
  have T:=common_gauge_harmonic hx hy
  have cd:0≤Real.cos d:=(abs_nonneg _).trans T.2
  have mp:0≤m:=(abs_nonneg _).trans (le_max_left ..)
  have m1:m≤1:=max_le (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
  have lead:=mul_le_mul_of_nonneg_right T.1 (sub_nonneg.mpr m1)
  change residualPressure p≤Real.cos d*(1-m) at lead
  have ab:|Real.sin q*Real.cos p.α|≤Real.cos d*m:=by
    rw [abs_mul];exact mul_le_mul T.2 (le_max_left ..) (abs_nonneg _) cd
  have cb:|Real.sin q*Real.cos p.β|≤Real.cos d*m:=by
    rw [abs_mul];exact mul_le_mul T.2 (le_max_right ..) (abs_nonneg _) cd
  have A:Real.cos (aMinus p q)+Real.cos (aPlus p q)= -2*Real.sin q*Real.cos p.α:=by
    simp [aMinus,aPlus,show 3*Real.pi/2=Real.pi+Real.pi/2 by ring,Real.cos_add,Real.cos_sub,Real.sin_add,Real.sin_sub];ring
  have C:Real.cos (cPlus p q)+Real.cos (cMinus p q)=2*Real.sin q*Real.cos p.β:=by
    simp [cPlus,cMinus,Real.cos_add,Real.cos_sub,Real.sin_sub];ring
  rw [A,C];constructor
  · linarith only [lead,(abs_le.mp ab).1]
  · linarith only [lead,(abs_le.mp cb).2]

theorem pressure_with_signed_slack {p:Region} {x y s:ℝ}
    (hx:x∈Icc (lower p/2) (upper p/2)) (hy:y∈Icc (lower p/2) (upper p/2))
    (s0:0≤s) (nz:node (y-x) (-s)≠0) :
    |signedDisk p (x+y) s|+residualPressure p*Real.exp (-s)≤pairDiskKernel p (x+y) (y-x) s := by
  obtain ⟨a,b,c,d⟩:=physical_phase_interlacing hx hy
  have l {θ:ℝ} (T:θ∈Icc |y-x| (2*Real.pi-|y-x|)) :
      2*Real.exp (-s)*(Real.cos (y-x)-Real.cos θ)/8≤
        Real.log ‖node θ (-s)‖-Real.log ‖node (y-x) (-s)‖:=by
    rw [←disk_square_delta];exact log_square_floor (norm_pos_iff.mpr nz) (disk_node_order T s) (node_max_two _ s0)
  obtain ⟨A,C⟩:=doublet_harmonics hx hy
  have u:=mul_le_mul_of_nonneg_right A (Real.exp_pos (-s)).le
  have v:=mul_le_mul_of_nonneg_right C (Real.exp_pos (-s)).le
  apply (le_sub_iff_add_le).mp
  unfold signedDisk channels realLog pairDiskKernel chiralLog
  apply abs_le.mpr;constructor <;>linarith only [u,v,l a,l b,l c,l d]

theorem original_strict_force_pressure {n k:ℕ} (hk:0<k) {p:Region} {η:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) {i j:Fin n} (ij:i≠j) :
    abs (signedDisk p (apart w i+apart w j) |rpart w i-rpart w j|)+
      residualPressure p*Real.exp (-|rpart w j-rpart w i|)≤genuineDiskPair p w i j := by
  rw [abs_sub_comm (rpart w i) (rpart w j)]
  exact pressure_with_signed_slack ⟨(Baryonic.angles S i).1.le,(Baryonic.angles S i).2.le⟩
    ⟨(Baryonic.angles S j).1.le,(Baryonic.angles S j).2.le⟩ (abs_nonneg _) (short_vector_nz hk S ij)

#print axioms original_strict_force_pressure
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
