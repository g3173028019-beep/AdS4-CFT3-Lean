import AdS4CFT3.FierzTensor
import AdS4CFT3.TrialityKernel
import AdS4CFT3.SphereKillingCurrent

/-! The Spin(8) positive-real-Weyl Fierz identity in the original
four-oscillator Fock realization. The closed integer coefficient identity
lifts to *arbitrary* spinors by multilinearity and the true spin pairing. -/
noncomputable section
namespace AdS4CFT3.SpinTriality
open HopfClifford HopfSpinCover HopfMajorana FockSpinMetric TrialityTable
open scoped ComplexConjugate
def K (p : Plane) : EndSpin := (gamma (a p)).comp (gamma (b p))
def phasePair (p : Plane) : ℂ := phase (a p)*phase (b p)
def e (p : Plane) (r c : I8) : ℂ := (entry p r c:ℤ)
def d (r : I8) : ℂ := (dual r:ℤ)
def coord (v : Spinor) (r : I8) : ℂ := v (state r)

def RealWeyl (v : Spinor) : Prop := chirality v=v ∧ charge v=v

theorem fixed_realWeyl {k : ℕ} {q : ℤ} (u : majorana (fixedChiral k q)) : RealWeyl u.val :=
  ⟨((mem_fixed k q _).mp ((majorana_iff _ _).mp u.property).1).1,((majorana_iff _ _).mp u.property).2⟩

private theorem odd_vanish (u : Spinor) (hu : chirality u=u) (s : State) (hs : ¬Even s.card) : u s=0 := by
  have h:=congrFun hu s;rw [chirality_action,if_neg hs,neg_one_mul] at h
  linear_combination -(1/2:ℂ)*h

private theorem parity_K : ∀ (p : Plane) (s : State),
    Even (toggle (b p).1 (toggle (a p).1 s)).card ↔ Even s.card := by decide

theorem realWeyl_K (p : Plane) (v : Spinor) (hv : RealWeyl v) : RealWeyl (K p v) := by
  constructor
  · funext s;rw [chirality_action];by_cases he : Even s.card
    · rw [if_pos he,one_mul]
    · have hz:=odd_vanish v hv.1 _ (fun h => he ((parity_K p s).mp h))
      change _*_=(gamma (a p) (gamma (b p) v)) s
      simp only [K,LinearMap.comp_apply,gamma_product,hz,mul_zero]
  · change charge (gamma _ (gamma _ v))=gamma _ (gamma _ v)
    rw [charge_gamma,charge_gamma,hv.2]

theorem coord_K (p : Plane) (v : Spinor) : coord (K p v)=FierzTensor.action phasePair e p (coord v) := by
  funext r;obtain ⟨j,hj⟩:=target_even p r
  unfold FierzTensor.action;rw [Finset.sum_eq_single j]
  · simp only [coord,K,LinearMap.comp_apply,gamma_product,hj,e,entries_correct,if_true,phasePair]
  · intro c _ hc
    have hn : toggle (b p).1 (toggle (a p).1 (state r))≠state c := by
      rw [hj];exact fun a => hc (state_injective a).symm
    simp [e,entries_correct,hn]
  · simp

private theorem phase_sq (p : Plane) : phasePair p^2=(sqphase p:ℂ) := by
  rw [parity_correct];unfold phasePair phase
  cases h₁:(a p).2 <;> cases h₂:(b p).2 <;> norm_num [Complex.I_sq]

private theorem coefficient_kernel (i j k r : I8) :
    (∑ p,d (comp i)*phasePair p^2*e p (comp i) j*e p r k)=
      4*((if r=i ∧ k=comp j then d (comp j) else 0)-(if r=j ∧ k=comp i then d (comp i) else 0)) := by
  have z := congrArg (fun z:ℤ => (z:ℂ)) (kernel_eq i j k r)
  simp only [kernel,expected,Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Int.cast_ite,Int.cast_zero] at z
  simpa only [phase_sq,d,e] using z

private def complement : State ≃ State where
  toFun := fun s => sᶜ
  invFun := fun s => sᶜ
  left_inv := compl_compl
  right_inv := compl_compl
private theorem dual_sq : ∀ s : State, dualSign s*dualSign s=1 := by decide

theorem charge_antiunitary (u v : Spinor) : hc (charge u) (charge v)=conj (hc u v) := by
  unfold hc;rw [map_sum,←complement.sum_comp (fun s => conj (conj (u s)*v s))]
  apply Finset.sum_congr rfl;intro s _
  change conj ((dualSign s:ℂ)*conj (u sᶜ))*((dualSign s:ℂ)*conj (v sᶜ))=conj (conj (u sᶜ)*v sᶜ)
  simp only [map_mul,map_intCast,Complex.conj_conj]
  have hs : (dualSign s:ℂ)*(dualSign s:ℂ)=1 := by exact_mod_cast dual_sq s
  linear_combination (u sᶜ*conj (v sᶜ))*hs

theorem complex_metric (u v : Spinor) (hu : charge u=u) (hv : charge v=v) : (h u v:ℂ)=hc u v := by
  have he:=charge_antiunitary u v;rw [hu,hv] at he
  have hi:=congrArg Complex.im he;simp only [Complex.conj_im] at hi
  apply Complex.ext <;> simp only [Complex.ofReal_re,Complex.ofReal_im,h_eq] <;> linarith

private theorem hc_restrict (u v : Spinor) (hu : chirality u=u) : hc u v=∑ i,conj (coord u i)*coord v i := by
  classical
  let f (s : State) := conj (u s)*v s
  change (∑ s,f s)=∑ i,f (state i)
  rw [←Finset.sum_image (fun _ _ _ _ h => state_injective h)]
  symm;apply Finset.sum_subset (Finset.subset_univ _);intro s _ hs
  have hn : ¬Even s.card := by
    intro hh;obtain ⟨r,hr⟩:=state_exhaust s hh
    exact hs (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,hr⟩)
  simp [f,odd_vanish u hu s hn]

private def cmp : I8 ≃ I8 where
  toFun := comp
  invFun := comp
  left_inv := comp_comp
  right_inv := comp_comp

theorem weyl_pairing (u v : Spinor) (hu : RealWeyl u) (hv : charge v=v) :
    (h u v:ℂ)=FierzTensor.pairing comp d (coord u) (coord v) := by
  rw [complex_metric u v hu.2 hv,hc_restrict u v hu.1,
    ←cmp.sum_comp (fun i=>conj (coord u i)*coord v i)]
  unfold FierzTensor.pairing;apply Finset.sum_congr rfl;intro i _
  have he:=congrArg (fun z:ℂ => conj z) (congrFun hu.2 (state (comp i)))
  change conj ((dualSign (state (comp i)):ℂ)*conj (u (state (comp i))ᶜ))=conj (u (state (comp i))) at he
  simp only [map_mul,map_intCast,Complex.conj_conj,←state_compl,comp_comp] at he
  change conj (u (state (comp i)))*_=_
  rw [←he];simp only [d,dual_correct,coord];rfl

/-- Completeness of the 28 transverse Clifford bivectors on the real
positive Weyl module. It is an equality of full 16-component complex
Fock vectors under the explicitly tested Majorana and chirality conditions. -/
theorem fierz (u v w : Spinor) (hu : RealWeyl u) (hv : RealWeyl v) (hw : RealWeyl w) :
    (∑ p : Plane,h u (K p v) • K p w)=
       (4:ℝ) • (h v w • u-h u w • v) := by
  funext s;simp only [Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,Complex.real_smul]
  by_cases hs : Even s.card
  · obtain ⟨r,rfl⟩:=state_exhaust s hs
    have e' p : K p w (state r)=FierzTensor.action phasePair e p (coord w) r := congrFun (coord_K p w) r
    simp_rw [e',weyl_pairing u (K _ v) hu (realWeyl_K _ v hv).2,coord_K,
      weyl_pairing v w hv hw.2,weyl_pairing u w hu hw.2]
    exact_mod_cast FierzTensor.contraction comp d phasePair e 4 coefficient_kernel (coord u) (coord v) (coord w) r
  · have e' p := odd_vanish (K p w) (realWeyl_K p w hw).1 s hs
    simp only [e',odd_vanish u hu.1 s hs,odd_vanish v hv.1 s hs,mul_zero,sub_zero,Finset.sum_const_zero]

end AdS4CFT3.SpinTriality
#print axioms AdS4CFT3.SpinTriality.fierz
