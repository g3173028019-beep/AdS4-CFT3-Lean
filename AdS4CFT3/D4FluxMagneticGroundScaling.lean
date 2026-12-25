import AdS4CFT3.D4FluxCriticalGNOOscillators
import AdS4CFT3.D4FluxUnitChargeGroundHaar

/-! # Exact trade between flux magnitude and CS level at magnetic threshold

Multiplying both cocharacters by c>0 leaves their equal-value
blocks, signs and unbroken Weyl group unchanged. At the saturated
excitation degree the one-loop product only sees matched nonzero
color pairs and spectator roots, whose excitation costs are then
unchanged. The bare CS phases instead see kc. Consequently the
coefficient with larger magnetic charge equals the coefficient at
larger level *at this threshold*. It is not an identity of the
whole index: off-block masses and the absolute Casimir shift scale. -/
noncomputable section
namespace AdS4CFT3.D4FluxMagneticGroundScaling
open MeasureTheory
open D4FluxNonabelianOrdinaryIndexShell (Flux Modes entry cost singletPhase)
open D4FluxNonabelianHolonomyShell (stabilizer division projected)
open D4FluxNonabelianMagneticWindow (size)
open D4FluxSaturatedMagneticDeterminant (slack selected factors projected_selected)
open D4FluxCriticalGNOOscillators (active classification)
open D4FluxAnyRankResidualWeylIntegral (Color Root)
open D4FluxIndexHaarProjection (Holonomy)
open D4FluxFirstMagneticIndexWindow (up)
def scale {n:ℕ} (c:ℕ) (m:Flux n):Flux n:=fun i=>(c:ℤ)*m i
theorem blocks {n:ℕ} {c:ℕ} (C:0<c) (m:Flux n):stabilizer (scale c m)=stabilizer m := by
  let g:=fun x:ℤ=>(c:ℤ)*x
  have nz:(c:ℤ)≠0:=by exact_mod_cast C.ne'
  have inj:Function.Injective g:=fun _ _ h=>mul_left_cancel₀ nz h
  have I:Finset.univ.image (scale c m)=(Finset.univ.image m).image g:=by rw [Finset.image_image];rfl
  unfold stabilizer;rw [I,Finset.prod_image inj.injOn]
  apply Finset.prod_congr rfl;intro b _
  have E (i:Fin n):scale c m i=g b ↔ m i=b:=inj.eq_iff
  simp only [E]
theorem order {n:ℕ} (c:ℕ) (m:Flux n):size (scale c m)=(c:ℤ)*size m:=by
  simp [size,scale,abs_mul,←Finset.mul_sum]
theorem charge {n:ℕ} (k c:ℕ) (m t:Flux n):singletPhase k (scale c m) (scale c t)=singletPhase (k*c) m t := by
  funext u;rcases u with ⟨b,i⟩;cases b <;>simp [singletPhase,scale] <;>ring
theorem sign_tests (c:ℕ) (C:0<c) (a b:ℤ):
    ((c:ℤ)*a=(c:ℤ)*b ↔ a=b) ∧ (0<(c:ℤ)*a ↔0<a) ∧ ((c:ℤ)*a<0 ↔a<0) := by
  have P:(0:ℤ)<c:=by exact_mod_cast C
  have L:(c:ℤ)*a<0 ↔ a<0:=by simpa only [mul_neg,neg_pos] using (mul_pos_iff_of_pos_left P : 0<(c:ℤ)*(-a) ↔ 0< -a)
  exact ⟨mul_right_inj' P.ne',(mul_pos_iff_of_pos_left P),L⟩
theorem physical {n d:ℕ} (c:ℕ) (C:0<c) (m t:Flux n) (a:Modes n d):
    active (scale c m) (scale c t) a↔active m t a := by
  rcases a with ⟨i,j,o,f,b,u⟩|⟨⟨b,i,j⟩,ne⟩
  · simp only [active,scale,(sign_tests c C _ _).1,(sign_tests c C (m i) (t j)).2.1,(sign_tests c C (m i) (t j)).2.2]
  · cases b <;>simp only [active,scale,Bool.false_eq_true,ite_false,ite_true,(sign_tests c C _ _).1]
theorem active_energy {n d:ℕ} (c:ℕ) (m t:Flux n) (a:Modes n d) (H:active m t a):
    cost (scale c m) (scale c t) a=cost m t a := by
  rcases a with ⟨i,j,u⟩|⟨⟨b,i,j⟩,ne⟩
  · have E:m i=t j:=H.1;simp [cost,scale,E]
  · cases b <;>simp_all [active,cost,scale]
theorem selected_equal {n d:ℕ} (c:ℕ) (C:0<c) (m t:Flux n) (r s:ℂ) (x:Holonomy (Color n)):
    selected (d:=d) (scale c m) (scale c t) r s x=selected (d:=d) m t r s x := by
  classical
  simp only [selected,factors];apply Finset.prod_congr rfl;intro a _
  have Z:slack (scale c m) (scale c t) a=0 ↔ slack m t a=0:=(classification _ _ _).trans ((physical c C m t a).trans (classification _ _ _).symm)
  by_cases H:slack m t a=0
  · rw [if_pos (Z.mpr H),if_pos H];simp only [entry,active_energy c m t a ((classification _ _ _).1 H)]
  · rw [if_neg (H ∘ Z.mp),if_neg H]
theorem threshold {n:ℕ} (d k c:ℕ) (C:0<c) (m t:Flux n) (r s:ℂ)
    (G:((k*c:ℕ):ℤ)*(size m+size t)=2*d):
    projected d k (scale c m) (scale c t) r s=projected d (k*c) m t r s := by
  have H:(k:ℤ)*(size (scale c m)+size (scale c t))=2*d:=by rw [order,order,←G,Nat.cast_mul];ring
  rw [projected_selected d k _ _ r s H,projected_selected d (k*c) m t r s G]
  simp only [charge,division,blocks C,selected_equal _ C]
theorem single (n k c:ℕ) (C:0<c) (r s:ℂ):
    projected (k*c) k (scale c (up n)) (scale c (up n)) r s=D4FluxRankTwoGroundCharacter.chi (k*c) r := by
  rw [threshold _ k c C,D4FluxUnitChargeGroundHaar.ground]
  rw [(D4FluxCriticalGNOOscillators.unit_sizes n).1];ring
end AdS4CFT3.D4FluxMagneticGroundScaling
#print axioms AdS4CFT3.D4FluxMagneticGroundScaling.threshold
#print axioms AdS4CFT3.D4FluxMagneticGroundScaling.single
