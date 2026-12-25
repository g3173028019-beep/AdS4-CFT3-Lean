import AdS4CFT3.InternalKillingBracket

/-! For the standard lens spin structure at k>2, the geometrical Hopf
circle is not an odd-bracket-generated R-symmetry: it fixes all actual
Killing spinors, commutes with the currents, and its nonzero Killing
generator is separated from their entire real linear span. -/
noncomputable section
namespace AdS4CFT3.HopfFlavor
open HopfClifford HopfSpinCover HopfMajorana SphereSpinConnection SphereKillingCurrent
open FockSpinMetric BivectorLift KillingSuperalgebra InternalKillingBracket Orthosymplectic

def hopf : Vec→ₗ[ℝ]Vec where
  toFun x a:=if a.2 then x (a.1,false) else -(x (a.1,true))
  map_add' x y := by funext ⟨j,b⟩;cases b <;> simp [Pi.add_apply,add_comm]
  map_smul' t x := by funext ⟨j,b⟩;cases b <;> simp [Pi.smul_apply]

theorem orbit_velocity (x : Vec) : HasDerivAt (fun t : ℝ=>rotate (Circle.exp t) x) (hopf x) 0 := by
  apply hasDerivAt_pi.mpr;rintro ⟨j,b⟩
  cases b
  · simpa [hopf,rotate,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Pi.sub_def,Pi.add_def] using
      ((Real.hasDerivAt_cos 0).mul_const (x (j,false))).sub ((Real.hasDerivAt_sin 0).mul_const (x (j,true)))
  · simpa [hopf,rotate,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Pi.sub_def,Pi.add_def] using
      ((Real.hasDerivAt_sin 0).mul_const (x (j,false))).add ((Real.hasDerivAt_cos 0).mul_const (x (j,true)))

theorem unit_norm (x : Vec) : dot (hopf x) (hopf x)=dot x x := by
  simp only [dot,Fintype.sum_prod_type,Fintype.sum_bool,hopf,LinearMap.coe_mk,AddHom.coe_mk,Bool.false_eq_true,if_false,if_true,
    neg_mul_neg];apply Finset.sum_congr rfl;intro j _;ring

theorem never_zero (x : Vec) (hx : dot x x=1) : hopf x≠0 := by
  intro he;have hn:=unit_norm x;rw [he,hx] at hn;simpa [dot] using hn

theorem equivariant (g : Circle) (x : Vec) : hopf (rotate g x)=rotate g (hopf x) := by
  funext ⟨j,b⟩;cases b <;> simp [hopf,rotate] <;> ring

private theorem vanish {k : ℕ} (hk : 2<k) (v : RealSpin k 0) (s : State) (hs : s.card≠2) : v.val s=0 := by
  letI : NeZero k:=⟨by omega⟩
  have hh:=((majorana_iff _ _).mp v.property).1
  apply (support_iff k 0 v.val).mp hh s
  rw [standard_weights,ABJM.spin_weight_criterion hk];exact hs

/-- Not just the finite deck subgroup: the *whole* four-plane Hopf
rotation fixes every actual supersymmetry parameter. -/
theorem fixes {k : ℕ} (hk : 2<k) (g : Circle) (v : RealSpin k 0) : spinLift g v.val=v.val := by
  funext s;change (g:ℂ)^weight s*v.val s=v.val s
  by_cases he:s.card=2
  · simp [weight,he]
  · simp [vanish hk v s he]

private def rotation (g : Circle) : Vec→ₗ[ℝ]Vec where
  toFun := rotate g
  map_add' x y := by funext ⟨j,b⟩;cases b <;> simp [rotate,Pi.add_apply] <;> ring
  map_smul' t x := by funext ⟨j,b⟩;cases b <;> simp [rotate,Pi.smul_apply] <;> ring

theorem commutes {k : ℕ} (hk : 2<k) (g : Circle) (Q P : Odd (Label k 0)) (x : Vec) :
    physical Q P (rotate g x)=rotate g (physical Q P x) := by
  change _=rotation g _
  simp only [physical,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  congr 1
  have ht:=transported 0 g (rowSpin Q i).val (rowSpin P j).val x
  simpa only [twisted,zpow_zero,one_smul,fixes hk,field,LinearMap.coe_mk,AddHom.coe_mk,rotation] using ht

/-- The trace pairing with the common rotation generator. -/
def traceHopf : (Vec→ₗ[ℝ]Vec)→ₗ[ℝ]ℝ where
  toFun A := ∑ j : Slot,A (unit (j,false)) (j,true)
  map_add' A B := by simp only [LinearMap.add_apply,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' c A := by simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]

theorem detects : traceHopf hopf=4 := by simp [traceHopf,hopf,unit]

private theorem sum_occupancy : ∀ s : State, (∑ j:Slot,occupancy j s)=2*weight s := by decide

private theorem weight_action {k : ℕ} (hk : 2<k) (v : RealSpin k 0) :
    (∑ j:Slot,gamma (j,false) (gamma (j,true) v.val))=0 := by
  have hb j : gamma (j,false) (gamma (j,true) v.val) = -bivector j v.val :=
    gamma_anticommute _ _ (by simp) _
  funext s;simp only [hb,Finset.sum_apply,Pi.neg_apply,bivector_action,Finset.sum_neg_distrib,
    ←Finset.sum_mul,←Finset.mul_sum,←Int.cast_sum,sum_occupancy]
  by_cases he:s.card=2
  · simp [weight,he]
  · simp [vanish hk v s he]

theorem kills_pair {k : ℕ} (hk : 2<k) (u v : RealSpin k 0) : traceHopf (field u.val v.val)=0 := by
  have hh (j : Slot) : field u.val v.val (unit (j,false)) (j,true)=h u.val (gamma (j,false) (gamma (j,true) v.val)) := by
    have ht : dot (unit (j,false)) (unit (j,true))=0 := by rw [dot_unit];simp [unit,Pi.single_apply]
    have e:=geometric_current u.val v.val (unit (j,false)) (unit (j,true)) ht
    rw [dot_unit] at e;change raw u.val v.val (unit (j,false)) (j,true)=h u.val ((gamma (j,false)*gamma (j,true)) v.val)
    simpa only [intrinsic,slash_unit] using e
  change (∑ j:Slot,field u.val v.val (unit (j,false)) (j,true))=0
  simp_rw [hh];rw [←hsum,weight_action hk];simp [h]

theorem kills_all {k : ℕ} (hk : 2<k) (Q P : Odd (Label k 0)) : traceHopf (physical Q P)=0 := by
  simp only [physical,map_sum,map_smul,kills_pair hk,smul_zero,Finset.sum_const_zero]

/-- The independent U(1) Killing generator is not even in the real
linear span of the internal vector fields produced by odd brackets. -/
theorem independent {k : ℕ} (hk : 2<k) :
    hopf∉Submodule.span ℝ (Set.range fun t : Odd (Label k 0) × Odd (Label k 0)=>physical t.1 t.2) := by
  have hle : Submodule.span ℝ (Set.range fun t : Odd (Label k 0) × Odd (Label k 0)=>physical t.1 t.2) ≤
      LinearMap.ker traceHopf := by
    apply Submodule.span_le.mpr;rintro _ ⟨⟨Q,P⟩,rfl⟩;exact kills_all hk Q P
  intro h;have e:=hle h;change traceHopf hopf=0 at e;rw [detects] at e;norm_num at e
end AdS4CFT3.HopfFlavor
#print axioms AdS4CFT3.HopfFlavor.independent
#print axioms AdS4CFT3.HopfFlavor.orbit_velocity
