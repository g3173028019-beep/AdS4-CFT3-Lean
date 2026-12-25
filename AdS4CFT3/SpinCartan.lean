import AdS4CFT3.UnitaryBPS
/-! The traceless four-flavor rotation with speeds (+½,+½,−½,−½)
acts on the positive Spin(8) Weyl weights as a single *unit* R-plane
rotation, not as a twice-normalized Hopf charge. -/
noncomputable section
namespace AdS4CFT3.SpinCartan
open HopfClifford HopfSpinCover HopfMajorana BivectorLift TrialityTable SphereSpinConnection
open FockSpinMetric KillingSuperalgebra LensUnitary Matrix
open scoped ComplexConjugate

def low : State := {0,1}
def high : State := {2,3}
private theorem lh : low≠high := by decide
private theorem cards : low.card=2 ∧ high.card=2 := by decide
private theorem cmp : ∀ s : State, (sᶜ=low ↔ s=high) ∧ (sᶜ=high ↔ s=low) := by decide
private theorem complement : lowᶜ=high ∧ highᶜ=low := by decide
private theorem duals : dualSign low= -1 ∧ dualSign high= -1 := by decide
def pair (z : ℂ) (s : State) : ℂ := if s=low then z else if s=high then -conj z else 0

theorem pair_mem (k : ℕ) (z : ℂ) : pair z∈majorana (fixedChiral k 0) := by
  rw [majorana_iff,mem_fixed];refine ⟨⟨?_,?_⟩,?_⟩
  · funext s;rw [chirality_action];by_cases hl:s=low
    · subst s;simp [cards.1]
    · by_cases hh:s=high
      · subst s;simp [cards.2]
      · simp [pair,hl,hh]
  · intro g;funext s;change (g.val:ℂ)^0*((g.val:ℂ)^weight s*pair z s)=_
    by_cases hl:s=low
    · subst s;simp [weight,cards.1]
    · by_cases hh:s=high
      · subst s;simp [weight,cards.2]
      · simp [pair,hl,hh]
  · funext s;change (dualSign s:ℂ)*conj (pair z sᶜ)=pair z s
    by_cases hl:s=low
    · subst s;simp [pair,complement.1,duals.1,lh,Ne.symm lh]
    · by_cases hh:s=high
      · subst s;simp [pair,complement.2,duals.2,lh,Ne.symm lh]
      · simp [pair,(cmp s).1,(cmp s).2,hl,hh]

theorem high_coord (v : Spinor) (hv : charge v=v) : v high= -conj (v low) := by
  have he:=congrFun hv high
  change (dualSign high:ℂ)*conj (v highᶜ)=v high at he
  simpa [complement.2,duals.2] using he.symm

private theorem pair_metric (z : ℂ) (v : Spinor) (hv : charge v=v) :
    h (pair z) v=2*(conj z*v low).re := by
  rw [h_eq]
  have ht : hc (pair z) v=conj z*v low+z*conj (v low) := by
    unfold hc
    have re (s:State) : conj (pair z s)*v s=(if s=low then conj z*v s else 0)+(if s=high then -z*v s else 0) := by
      by_cases hl:s=low
      · subst s;simp [pair,lh]
      · by_cases hh:s=high <;> simp [pair,hh,hl,Ne.symm lh]
    simp only [re,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,high_coord v hv,neg_mul_neg]
  rw [ht];simp [Complex.mul_re];ring

def coordsign (j : Slot) : ℤ := if j<2 then 1 else -1
def speed (j : Slot) : ℝ := (coordsign j:ℝ)/2
def planeId : Slot→Plane := ![0,13,22,27]
private theorem axes : ∀ j, a (planeId j)=(j,false) ∧ b (planeId j)=(j,true) := by decide
private theorem delta : ∀ p q,cell p (a q) (b q)=(if p=q then 1 else 0) := by decide
def cartan : Map := ∑ j,speed j • BivectorLift.generator (planeId j)

theorem basicLift (j : Slot) : lift (BivectorLift.generator (planeId j))=(1/2:ℂ) • bivector j := by
  unfold lift;rw [Finset.sum_eq_single (planeId j)]
  · rw [generator_cell,delta,if_pos rfl,Int.cast_one]
    apply LinearMap.ext;intro w;funext s
    have he:=congrFun (gamma_anticommute (j,false) (j,true) (by simp) w) s
    change (-1/2:ℂ)*((gamma (a (planeId j))) (gamma (b (planeId j)) w) s)=(1/2:ℂ)*((gamma (j,true)) (gamma (j,false) w) s)
    rw [(axes j).1,(axes j).2,he];simp only [Pi.neg_apply];ring
  · intro p _ hp;simp [generator_cell,delta,Ne.symm hp]
  · simp

private theorem signed_weights : ∀ s : State, Even s.card → (∑ j,coordsign j*occupancy j s)=
    if s=low then (-4:ℤ) else if s=high then 4 else 0 := by decide

theorem action_even (v : Spinor) (s : State) (hs : Even s.card) :
    lift cartan v s=(if s=low then -Complex.I else if s=high then Complex.I else 0)*v s := by
  have e:(∑ j,(coordsign j:ℂ)*(occupancy j s:ℂ))=
      (if s=low then (-4:ℂ) else if s=high then 4 else 0) := by
    have hh:=congrArg (fun z:ℤ=>(z:ℂ)) (signed_weights s hs)
    push_cast at hh;simpa only [Int.cast_ite,Int.cast_neg,Int.cast_ofNat,Int.cast_zero] using hh
  change liftMap (∑ j,speed j • BivectorLift.generator (planeId j)) v s=_
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
    show ∀ j,liftMap (BivectorLift.generator (planeId j))=(1/2:ℂ) • bivector j from basicLift,
    LinearMap.smul_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul,bivector_action]
  calc _= (Complex.I/4*v s)*∑ j,(coordsign j:ℂ)*(occupancy j s:ℂ) := by
         rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;simp only [speed,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_intCast];ring
       _=_ := by rw [e];split_ifs <;> ring

private theorem diagonal (v : Spinor) (s : State) (hz : v s=0) : lift cartan v s=0 := by
  change liftMap (∑ j,speed j • BivectorLift.generator (planeId j)) v s=_
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
    show ∀ j,liftMap (BivectorLift.generator (planeId j))=(1/2:ℂ) • bivector j from basicLift,
    LinearMap.smul_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul,bivector_action,hz,mul_zero,Finset.sum_const_zero]

theorem action (v : Spinor) (hv : chirality v=v) (s:State) :
    lift cartan v s=(if s=low then -Complex.I else if s=high then Complex.I else 0)*v s := by
  by_cases hs:Even s.card
  · exact action_even v s hs
  · have h:=congrFun hv s;rw [chirality_action,if_neg hs,neg_one_mul] at h
    have hz : v s=0 := by linear_combination -(1/2:ℂ)*h
    rw [diagonal v s hz,hz,mul_zero]

def c : ℝ := (Real.sqrt 2)⁻¹
theorem c_square : 2*c*c=1 := by
  have hn : Real.sqrt 2≠0:=by positivity
  have h:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  unfold c;field_simp [hn];nlinarith

def first (k : ℕ) : RealSpin k 0 := c • (⟨pair 1,pair_mem k 1⟩:RealSpin k 0)
def second (k : ℕ) : RealSpin k 0 := c • (⟨pair Complex.I,pair_mem k Complex.I⟩:RealSpin k 0)

theorem pair_coords (k : ℕ) (w : RealSpin k 0) :
    h (first k).val w.val=2*c*(w.val low).re ∧ h (second k).val w.val=2*c*(w.val low).im := by
  have hr:=((majorana_iff _ _).mp w.property).2
  have e (z : ℂ) : h (c • pair z) w.val=c*(2*(conj z*w.val low).re) := by
    rw [h_comm,hsmul,h_comm,pair_metric z _ hr]
  constructor
  · change h (c • pair 1) w.val=_
    rw [e];simp;ring
  · change h (c • pair Complex.I) w.val=_
    rw [e];simp [Complex.mul_re];ring
end AdS4CFT3.SpinCartan
#print axioms AdS4CFT3.SpinCartan.action
