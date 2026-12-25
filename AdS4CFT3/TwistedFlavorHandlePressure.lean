import AdS4CFT3.TwistedFlavorShortHandlePositivity
/-!
# A strictly positive pair pressure at physically split chemical potentials

Pointwise interlacing is strengthened to a quantitative, uniform lower
bound. The first angular harmonic cannot vanish anywhere in the
admissible square of gauge marks. Logarithmic concavity applied to the
squared disk norms then bounds the genuine pair weight from below by a
strictly positive chemical constant times exp(−|Δr|), at every rank.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Complex Set Finset Chamber Chamber.Homotopy Independent Baryonic RadialBethe

def chemicalPressure (p:Region) : ℝ :=
  Real.sin ((p.α+p.β)/2)*(1-|Real.sin ((p.α-p.β)/2)|)

theorem chemical_pressure_pos {p:Region} (hp:0<p.α+p.β) : 0<chemicalPressure p := by
  have A : -(Real.pi/2)<(p.α-p.β)/2 := by linarith [p.α0,p.βπ]
  have B : (p.α-p.β)/2<Real.pi/2 := by linarith [p.β0,p.απ]
  have C := Real.cos_pos_of_mem_Ioo ⟨A,B⟩
  have tr := Real.sin_sq_add_cos_sq ((p.α-p.β)/2)
  have s : |Real.sin ((p.α-p.β)/2)|<1 :=
    (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs];nlinarith [sq_pos_of_pos C])
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [p.total,Real.pi_pos])) (sub_pos.mpr s)

theorem first_harmonic (p:Region) (q d:ℝ) :
    handleMode p q d 1=4*Real.cos d+2*Real.sin q*(Real.cos p.α-Real.cos p.β) := by
  simp [handleMode,aMinus,aPlus,cMinus,cPlus,show 3*Real.pi/2=Real.pi+Real.pi/2 by ring,
    Real.cos_add,Real.cos_sub,Real.sin_add,Real.sin_sub]
  ring

theorem first_harmonic_floor {p:Region} {x y:ℝ}
    (hx:x∈Icc (lower p/2) (upper p/2)) (hy:y∈Icc (lower p/2) (upper p/2)) :
    4*chemicalPressure p≤handleMode p (x+y) (y-x) 1 := by
  let T:=(p.α+p.β)/2
  let D:=(p.α-p.β)/2
  have T0 : 0≤T := by dsimp [T];linarith [p.α0,p.β0]
  have T1 : T<Real.pi/2 := by dsimp [T];linarith [p.total]
  have s0:0≤Real.sin T := Real.sin_nonneg_of_nonneg_of_le_pi T0 (by linarith [Real.pi_pos])
  obtain ⟨lx,ux⟩:=hx;obtain ⟨ly,uy⟩:=hy
  unfold lower at lx ly;unfold upper at ux uy
  have g : |y-x|≤Real.pi/2-T := by dsimp [T];apply abs_le.mpr;constructor <;>linarith
  have c:=Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _,g.trans (by linarith [Real.pi_pos])⟩
    ⟨by linarith,by linarith [Real.pi_pos]⟩ g
  rw [Real.cos_pi_div_two_sub,Real.cos_abs] at c
  have Δ : |Real.cos p.α-Real.cos p.β|=2*Real.sin T*|Real.sin D| := by
    rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2), abs_of_nonneg s0]
  have b := neg_abs_le (Real.sin (x+y)*(Real.cos p.α-Real.cos p.β))
  have a := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (x+y)) (abs_nonneg (Real.cos p.α-Real.cos p.β))
  rw [abs_mul] at b
  rw [one_mul,Δ] at a
  rw [Δ] at b
  change 4*(Real.sin T*(1-|Real.sin D|))≤_
  rw [first_harmonic]
  nlinarith only [a,b,c]

theorem log_square_floor {X Y:ℝ} (xp:0<X) (xy:X≤Y) (ub:Y≤2) :
    (Y^2-X^2)/8≤Real.log Y-Real.log X := by
  have yp:=xp.trans_le xy
  have sqy:=sq_pos_of_pos yp
  have sqx:=sq_pos_of_pos xp
  have q:=Real.log_le_sub_one_of_pos (div_pos sqx sqy)
  rw [Real.log_div sqx.ne' sqy.ne',Real.log_pow,Real.log_pow] at q
  have d:=sub_nonneg.mpr ((sq_le_sq₀ xp.le yp.le).mpr xy)
  have y4:Y^2≤4 := by nlinarith [mul_nonneg (sub_nonneg.mpr ub) (show 0≤2+Y by linarith)]
  have t:=div_le_div_of_nonneg_left d sqy y4
  have E:(Y^2-X^2)/Y^2=1-X^2/Y^2 := by field_simp
  rw [E] at t;push_cast at q;linarith

theorem disk_square_delta (θ d s:ℝ) :
    ‖node θ (-s)‖^2-‖node d (-s)‖^2=2*Real.exp (-s)*(Real.cos d-Real.cos θ) := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply,node_re,node_re,node_im,node_im]
  nlinarith only [congrArg (fun a:ℝ=>(Real.exp (-s))^2*a) (Real.sin_sq_add_cos_sq θ),
    congrArg (fun a:ℝ=>(Real.exp (-s))^2*a) (Real.sin_sq_add_cos_sq d)]

theorem node_max_two (θ:ℝ) {s:ℝ} (s0:0≤s) : ‖node θ (-s)‖≤2 := by
  unfold node;apply (norm_sub_le _ _).trans
  rw [norm_one,norm_mul,Complex.norm_real,norm_phase,mul_one,Real.norm_of_nonneg (Real.exp_pos _).le]
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr s0)]

theorem physical_pair_pressure {p:Region} {x y s:ℝ}
    (hx:x∈Icc (lower p/2) (upper p/2)) (hy:y∈Icc (lower p/2) (upper p/2))
    (s0:0≤s) (hz:node (y-x) (-s)≠0) :
    chemicalPressure p*Real.exp (-s)≤pairDiskKernel p (x+y) (y-x) s := by
  obtain ⟨a,b,c,d⟩:=physical_phase_interlacing hx hy
  have l {θ:ℝ} (T:θ∈Icc |y-x| (2*Real.pi-|y-x|)) :
      2*Real.exp (-s)*(Real.cos (y-x)-Real.cos θ)/8≤
        Real.log ‖node θ (-s)‖-Real.log ‖node (y-x) (-s)‖ := by
    rw [←disk_square_delta];exact log_square_floor (norm_pos_iff.mpr hz) (disk_node_order T s) (node_max_two _ s0)
  have e:=mul_le_mul_of_nonneg_right (first_harmonic_floor hx hy) (Real.exp_pos (-s)).le
  simp only [handleMode,Nat.cast_one,one_mul] at e
  unfold pairDiskKernel chiralLog
  linarith only [e,l a,l b,l c,l d]

theorem genuine_pair_pressure {N k:ℕ} {p:Region} {η:ℝ} {w:Point N}
    (hk:0<k) (S:State p (levelTime k hk) η w) {i j:Fin N} (ij:i≠j) :
    chemicalPressure p*Real.exp (-|rpart w j-rpart w i|)≤genuineDiskPair p w i j :=
  physical_pair_pressure ⟨(Baryonic.angles S i).1.le,(Baryonic.angles S i).2.le⟩
    ⟨(Baryonic.angles S j).1.le,(Baryonic.angles S j).2.le⟩ (abs_nonneg _) (short_vector_nz hk S ij)

#print axioms genuine_pair_pressure
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
