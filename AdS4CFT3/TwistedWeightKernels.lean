import AdS4CFT3.TwistedWeightPairs
/-! # Genus-three finite handle factors at the universal ABJM twist
Products here use the unexpanded holonomies from the finite Bethe equations.
The exact cancellation of the long-range linear terms is proved pair by pair.
This statement is off shell: the finite family is regular, not asserted to be
a family of exact vacua. Conventions: BHR, arXiv:2203.14981, (9)–(11). -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Complex Finset Set
def matterFac (N i j:ℕ):ℂ:=
  ((openX false N j-I*openX true N i)*(openX true N i-I*openX false N j))/
    (openX true N i*openX false N i)
def vectorFac (N i j:ℕ):ℂ:=if i=j then 1 else
  (1-openX true N j/openX true N i)*(1-openX false N j/openX false N i)
def wtAngle (N i j:ℕ):ℝ:=2*pairAngle (N+1) (i+1) (j+1)
def wtDelta (N i j:ℕ):ℝ:=Real.pi/2*(openQuantile N j-openQuantile N i)
def wtT (N i j:ℕ):ℝ:=signedRadius (N+1) (i+1) (j+1)
theorem wtAngle_mem {N i j:ℕ}(hi:i<N)(hj:j<N):wtAngle N i j∈Ioo 0 (2*Real.pi):=by
  have A:=angle_open (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_pos i)
  unfold wtAngle;exact ⟨by linarith [A.1],by linarith [A.2]⟩
theorem wtT_eq (N i j:ℕ):wtT N i j= -symSpacing*Real.sqrt (N+1:ℕ)*(openQuantile N j-openQuantile N i):=by
  unfold wtT symSpacing signedRadius symX openQuantile;ring
theorem wtT_neg {N i j:ℕ}(h:i<j):wtT N i j<0:=by
  have hp:0<((N+1:ℕ):ℝ):=by positivity
  have qlt:openQuantile N i<openQuantile N j:=by
    unfold openQuantile origin;apply (div_lt_div_iff_of_pos_right hp).mpr;exact_mod_cast Nat.succ_lt_succ h
  rw [wtT_eq];apply mul_neg_of_neg_of_pos _ (sub_pos.mpr qlt)
  apply mul_neg_of_neg_of_pos _ (by positivity);unfold symSpacing;exact neg_lt_zero.mpr (by positivity)
theorem node_nonzero_radial (a:ℝ){t:ℝ}(h:t≠0):node a t≠0:=by
  intro z
  have e:=congrArg norm (sub_eq_zero.mp z).symm
  rw [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,norm_one] at e
  apply h;apply Real.exp_injective;simpa only [Real.exp_zero] using e
theorem node_double (a t:ℝ):node (2*a) (2*t)=1-((Real.exp t:ℂ)*phase a)^2:=by
  unfold node;rw [show 2*t=t+t by ring,Real.exp_add,Complex.ofReal_mul,mul_pow,unit_cis,unit_cis,←Complex.exp_nat_mul]
  push_cast;congr 2 <;>ring
private theorem eq_radii (N i:ℕ):‖openX true N i‖=‖openX false N i‖:=by
  unfold openX trialX trialU holonomy;rw [Complex.norm_exp,Complex.norm_exp];simp [Complex.mul_re]
theorem matter_norm (N i j:ℕ):‖matterFac N i j‖=‖node (wtAngle N i j) (2*wtT N i j)‖:=by
  let x:=openX true N i;let y:=openX false N i;let z:=openX false N j
  have hx:x≠0:=open_nonzero _ _ _;have hy:y≠0:=open_nonzero _ _ _
  have fact:(z-I*x)*(x-I*z)/(x*y)= -I*(x/y)*(1-(I*(z/x))^2):=by
    rw [show (z-I*x)*(x-I*z)= -I*(x^2+z^2) by linear_combination (x*z)*Complex.I_sq,mul_pow,Complex.I_sq,neg_one_mul]
    field_simp [hx,hy] <;>ring
  have F:=fugacity_pair true (N+1) (i+1) (j+1)
  change I*(z/x)=(Real.exp (wtT N i j):ℂ)*phase (pairAngle (N+1) (i+1) (j+1)) at F
  change ‖(z-I*x)*(x-I*z)/(x*y)‖=_
  rw [fact,F,←node_double,norm_mul,norm_mul,norm_neg,Complex.norm_I,norm_div,show ‖x‖=‖y‖ from eq_radii N i,div_self (norm_ne_zero_iff.mpr hy),one_mul,one_mul];rfl
theorem same_ratio (s:Bool)(N i j:ℕ):
    openX s N j/openX s N i=(Real.exp (wtT N i j):ℂ)*phase (if s then -wtDelta N i j else wtDelta N i j):=by
  unfold openX trialX;rw [←Complex.exp_sub,unit_cis,Complex.ofReal_exp,←Complex.exp_add];congr 1
  cases s <;>apply Complex.ext <;>simp [wtT,wtDelta,openQuantile,trialU,holonomy,cartanPhase,symU,symV,signedRadius,
    Complex.mul_re,Complex.mul_im] <;>ring
theorem node_neg_norm (a t:ℝ):‖node (-a) t‖=‖node a t‖:=by
  have ph:phase (-a)=starRingEnd ℂ (phase a):=by
    unfold phase;rw [map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,Real.cos_neg,Real.sin_neg];push_cast;ring
  have e:node (-a) t=starRingEnd ℂ (node a t):=by unfold node;rw [map_sub,map_one,map_mul,Complex.conj_ofReal,ph]
  rw [e,Complex.norm_conj]
theorem vector_norm {N i j:ℕ}(h:i≠j):‖vectorFac N i j‖=‖node (wtDelta N i j) (wtT N i j)‖^2:=by
  rw [vectorFac,if_neg h,same_ratio true,same_ratio false]
  change ‖node (-(wtDelta N i j)) (wtT N i j)*node (wtDelta N i j) (wtT N i j)‖=_
  rw [norm_mul,node_neg_norm,pow_two]
def logFac (N i j:ℕ):ℝ:=Real.log ‖matterFac N i j‖-Real.log ‖vectorFac N i j‖
theorem factors_nonzero {N i j:ℕ}(hi:i<N)(hj:j<N):matterFac N i j≠0 ∧ vectorFac N i j≠0:=by
  constructor
  · apply norm_ne_zero_iff.mp;rw [matter_norm];exact norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero (nSlit_public (wtAngle_mem hi hj) _))
  · by_cases h:i=j
    · simp [vectorFac,h]
    · unfold vectorFac;rw [if_neg h]
      apply mul_ne_zero <;>intro e <;>
        have e':=_root_.div_eq_one_iff_eq (open_nonzero _ N i) |>.mp (sub_eq_zero.mp e).symm
      · exact h ((open_injective true N e').symm)
      · exact h ((open_injective false N e').symm)
theorem log_pair {N i j:ℕ}(hi:i<N)(hj:j<N)(h:i<j):
    logFac N i j+logFac N j i=
       4*linLog symSpacing (-(Real.pi/2)) (Real.pi/2) (N+1) (i+1) (j+1)
       -2*linLog (2*symSpacing) Real.pi Real.pi (N+1) (i+1) (j+1):=by
  have T:wtT N j i= -wtT N i j:=by unfold wtT signedRadius;ring
  have A:wtAngle N j i=wtAngle N i j:=by unfold wtAngle pairAngle;ring
  have D:wtDelta N j i= -wtDelta N i j:=by unfold wtDelta;ring
  have vm:=real_log_reflection (θ:=wtDelta N i j) (t:= -wtT N i j) (by rw [neg_neg];exact node_nonzero_radial _ (wtT_neg h).ne)
  have mm:=real_log_reflection (θ:=wtAngle N i j) (t:= -(2*wtT N i j)) (by rw [neg_neg];exact Complex.slitPlane_ne_zero (nSlit_public (wtAngle_mem hi hj) _))
  simp only [neg_neg] at vm mm
  have v:linLog symSpacing (-(Real.pi/2)) (Real.pi/2) (N+1) (i+1) (j+1)=realLog (wtDelta N i j) (wtT N i j):=by
    unfold linLog wtDelta openQuantile;rw [wtT_eq];unfold openQuantile;congr 1;ring
  have m:linLog (2*symSpacing) Real.pi Real.pi (N+1) (i+1) (j+1)=realLog (wtAngle N i j) (2*wtT N i j):=by
    unfold linLog wtAngle pairAngle;rw [wtT_eq];unfold openQuantile;congr 1 <;>ring
  unfold logFac;rw [matter_norm,matter_norm,vector_norm h.ne,vector_norm h.ne',A,T,D,node_neg_norm]
  rw [show 2*-wtT N i j= -(2*wtT N i j) by ring,Real.log_pow,Real.log_pow,v,m]
  unfold realLog at vm mm ⊢;norm_num only [Nat.cast_ofNat] at *;linarith
#print axioms log_pair
end AdS4CFT3.Twisted.RadialBethe
