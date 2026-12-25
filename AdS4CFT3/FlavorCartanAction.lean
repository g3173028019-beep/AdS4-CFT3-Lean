import AdS4CFT3.FlavorCartans
/-! Simultaneous normalizations of all three R-charges. -/
noncomputable section
namespace AdS4CFT3.FlavorCartanAction
open HopfClifford HopfSpinCover HopfMajorana BivectorLift TrialityTable SphereSpinConnection
open FockSpinMetric KillingSuperalgebra LensUnitary SpinTriality InternalKillingBracket
open Orthosymplectic BPSSquares Matrix FlavorCartans LensTraceSplit ABJM ProtectedHarmonic Gravity
open scoped ComplexConjugate

private theorem plane_matrix (k : ℕ) (a : A) :
    planeCharge (basis k a)=wedge (coords k 0 (first k a)) (coords k 0 (second k a)) := by
  ext i j;rw [planeCharge,Matrix.mul_apply];simp only [Fin.sum_univ_two,Matrix.mul_apply,Matrix.transpose_apply]
  simp [basis,plane,planeZ,asR,wedge,Matrix.vecMulVec_apply];ring

private theorem action_wedge (k : ℕ) (a : A) (w : RealSpin k 0) :
    lift (orbital a) w.val=h (second k a).val w.val • (first k a).val-h (first k a).val w.val • (second k a).val := by
  let c:=SpinCartan.c
  let z:=w.val (lo a)
  have l : -Complex.I*z=((2*c*z.im:ℝ):ℂ)*((c:ℂ)*1)-((2*c*z.re:ℝ):ℂ)*((c:ℂ)*Complex.I) := by
    apply Complex.ext <;> simp only [Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,mul_zero,zero_mul,mul_one,one_mul,sub_zero,add_zero,zero_add,neg_zero,neg_neg]
    · linear_combination -z.im*SpinCartan.c_square
    · linear_combination z.re*SpinCartan.c_square
  obtain ⟨he₁,he₂⟩:=pair_coords k a w;obtain ⟨hχ,hJ⟩:=fixed_realWeyl w
  funext s;rw [FlavorCartans.action a w.val hχ,he₁,he₂]
  change _=((2*c*z.im:ℝ):ℂ)*((c:ℂ)*pair a 1 s)-((2*c*z.re:ℝ):ℂ)*((c:ℂ)*pair a Complex.I s)
  by_cases hl:s=lo a
  · subst s;simpa [pair] using l
  · by_cases hh:s=hi a
    · subst s;rw [if_neg hl,if_pos rfl,high_coord a w.val hJ]
      change Complex.I*(ε a*conj z)=_
      rw [show Complex.I*(ε a*conj z)=ε a*conj (-Complex.I*z) by simp;ring,l]
      simp [pair,hl,map_sub,map_mul];ring_nf;rw [Complex.conj_ofNat];ring
    · simp [pair,hl,hh]

theorem physical_plane (k : ℕ) (a : A) (w : RealSpin k 0) :
    lift (orbital a) w.val=((coords k 0).symm (planeCharge (basis k a)*ᵥ coords k 0 w)).val := by
  rw [action_wedge,plane_matrix,←coord_wedge,LinearEquiv.symm_apply_apply];rfl

theorem orbit_velocity (a:A) (x : Vec) (j : Slot) : HasDerivAt (fun t=>flow (rate a) t (toC x) j)
    (toC (orbital a x) j) 0 := by
  have ra (l : Slot) : TrialityTable.a (SpinCartan.planeId l)=(l,false) := by revert l;decide
  have rb (l : Slot) : TrialityTable.b (SpinCartan.planeId l)=(l,true) := by revert l;decide
  have comp: orbital a x (j,false)= -rate a j*x (j,true) ∧ orbital a x (j,true)=rate a j*x (j,false) := by
    simp only [orbital,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,BivectorLift.generator,LinearMap.coe_mk,AddHom.coe_mk,ra,rb,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,unit,Pi.single_apply,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,and_false,
      and_true,if_false,if_true,mul_ite,mul_one,mul_zero,sub_zero,zero_sub,mul_neg,
      ←Finset.sum_neg_distrib,Finset.sum_ite_eq,Finset.mem_univ,neg_mul]
    simp [Finset.sum_neg_distrib]
  have he:toC (orbital a x) j=Complex.I*(rate a j:ℂ)*toC x j := by
    apply Complex.ext <;> simp [toC,comp.1,comp.2,Complex.mul_re,Complex.mul_im] <;> ring
  rw [he];exact ProtectedCartan.phase_derivative _ _

def measured (a:A) (p q : ℕ) : ℝ := if a=2 then ((p:ℝ)-q)/2 else ((p:ℝ)+q)/2

theorem three_weights (a:A) (p q : ℕ) : ProtectedHarmonic.weight (rate a) p q=measured a p q := by
  fin_cases a <;> norm_num [ProtectedHarmonic.weight,rate,zsign,lo,measured] <;> ring

theorem lens_charge (k p q : ℕ) [NeZero k] (hk : (k:ℤ)∣((p:ℤ)-q)) (x : Lens k) (a : A) :
    HasDerivAt (fun t=>mixedLensRestriction k p q (descended k p q hk) (ProtectedCartan.lensFlow k (rate a) t x))
      (Complex.I*(measured a p q:ℂ)*mixedLensRestriction k p q (descended k p q hk) x) 0 := by
  simp_rw [ProtectedCartan.lens_character,three_weights];exact ProtectedCartan.phase_derivative _ _

end AdS4CFT3.FlavorCartanAction
#print axioms AdS4CFT3.FlavorCartanAction.physical_plane
#print axioms AdS4CFT3.FlavorCartanAction.lens_charge
