import AdS4CFT3.TwistedFlavorPhysicalLimit
/-! # Exact finite baryonic supergradient of the physical Bethe value
At fixed mesonic splittings the baryonic shift enters the half-normalized
original potential linearly. Comparing the two real finite saddles gives
a genuine supergradient. No interchange of limits and derivatives is used. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
def centerMoment {N:ℕ}(k:ℕ)(w:Point N):ℝ:=(k:ℝ)*(∑i,position w i)/(N:ℝ)
theorem tilt {N k:ℕ}(p:Region)(η ξ:ℝ)(r b:Fin N→ℝ):
    energy p k ξ r b=energy p k η r b+(k:ℝ)*((η-ξ)/2)*(∑i,r i):=by
  have E(i:Fin N):r i*(b i-ξ/2)=r i*(b i-η/2)+r i*((η-ξ)/2):=by ring
  unfold energy;simp_rw [E,sum_add_distrib,←sum_mul];ring
theorem box_state {N:ℕ}{p:Region}{t η:ℝ}{w:Point N}(S:Baryonic.State p t η w):phaseBox p (apart w):=by
  intro i;have z:=Baryonic.halfOk S i i;constructor <;>linarith [z.1,z.2]
theorem value_supergradient {N k:ℕ}{p:Region}{η ξ:ℝ}(hk:0<k)(hn:0<N){w y:Point N}
    (S:Baryonic.State p (levelTime k hk) η w)(T:Baryonic.State p (levelTime k hk) ξ y):
    vacuumValue k p ξ y≤vacuumValue k p η w+centerMoment k w*(ξ-η):=by
  let n:ℝ:=N;let d:=Real.sqrt N
  have np:0<n:=by change 0<(N:ℝ);exact_mod_cast hn
  have dp:0<d:=Real.sqrt_pos.mpr np
  have A:=saddle_min hk T (rpart w)
  rw [tilt (k:=k) p η ξ (rpart w) (apart y)] at A
  have B:=saddle_max hk S (box_state T)
  have C:=A.trans (add_le_add_left B ((k:ℝ)*((η-ξ)/2)*(∑i,rpart w i)))
  have eq:(∑i,rpart w i)= -d*(∑i,position w i):=by
    rw [mul_sum];apply sum_congr rfl;intro i _;linarith only [physical_scale hn w i]
  rw [eq] at C;unfold vacuumValue centerMoment;rw [true_bethe_potential hk S,true_bethe_potential hk T]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left C (by norm_num:0≤(2:ℝ))) (mul_nonneg np.le dp.le)).trans_eq
  change 2*(energy p k η (rpart w) (apart w)+_)/(n*d)=2*energy p k η (rpart w) (apart w)/(n*d)+(k:ℝ)*(∑i,position w i)/n*(ξ-η)
  field_simp [np.ne',dp.ne'] <;>ring
theorem moment_antitone {N k:ℕ}{p:Region}{η ξ:ℝ}(hk:0<k)(hn:0<N)(lt:η<ξ){w y:Point N}
    (S:Baryonic.State p (levelTime k hk) η w)(T:Baryonic.State p (levelTime k hk) ξ y):centerMoment k y≤centerMoment k w:=by
  have a:=value_supergradient hk hn S T;have b:=value_supergradient hk hn T S
  exact (le_of_mul_le_mul_right (a:=ξ-η) (by nlinarith only [a,b]) (sub_pos.mpr lt))
#print axioms value_supergradient
#print axioms moment_antitone
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
