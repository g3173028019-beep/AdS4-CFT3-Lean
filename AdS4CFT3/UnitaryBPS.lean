import AdS4CFT3.BPSSquares
/-! Positive-energy and shortening consequences of the computed osp
odd squares on a unitary invariant domain. No completeness, bounded
operators, microscopic state construction, or BPS inequality is used
as a representation assumption. A complex Hilbert domain may be
regarded as a real inner-product domain; even observables use the
self-adjoint physics convention with the customary i absorbed. -/
noncomputable section
namespace AdS4CFT3.UnitaryBPS
open GravitinoClifford Orthosymplectic BPSSquares Matrix
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Only the part of a unitary superalgebra representation needed here:
linear even observables, real supercharges symmetric on a common
invariant domain, and represented odd self-anticommutators. -/
structure Core (ι V : Type*) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  even : (Internal ι × RMat)→ₗ[ℝ]Module.End ℝ V
  odd : Odd ι→ₗ[ℝ]Module.End ℝ V
  symmetric : ∀ Q u v,inner ℝ (odd Q u) v=inner ℝ u (odd Q v)
  square : ∀ Q,even (ri Q Q,ad Q Q)=(2:ℝ) • (odd Q*odd Q)

def expectation (π : Core ι V) (v : V) : (Internal ι × RMat)→ₗ[ℝ]ℝ where
  toFun X := inner ℝ v (π.even X v)
  map_add' X Y := by simp [inner_add_right]
  map_smul' t X := by simp [real_inner_smul_right]

theorem norm_square (π : Core ι V) (F : Frame ι) (hF : F*F.transpose=1) (b s : Bool) (v : V) :
    expectation π v H +sig b*expectation π v J+sig s*expectation π v (R F)=‖π.odd (charge F b s) v‖^2 := by
  let Q:=charge F b s
  have h₁:=congrArg (fun A=>expectation π v A) (four_squares F hF b s)
  simp only [map_smul,map_add,smul_eq_mul] at h₁
  have h₂ : expectation π v (ri Q Q,ad Q Q)=2*‖π.odd Q v‖^2 := by
    change inner ℝ v (π.even _ v)=_
    rw [π.square,LinearMap.smul_apply,real_inner_smul_right]
    change 2*inner ℝ v (π.odd Q (π.odd Q v))=_
    rw [←π.symmetric,real_inner_self_eq_norm_sq]
  change _=‖π.odd Q v‖^2
  change expectation π v (ri Q Q,ad Q Q)=_ at h₁
  linarith

private theorem minimizing (x : ℝ) : ∃ b : Bool,sig b*x= -|x| := by
  by_cases hx : 0≤x
  · exact ⟨true,by simp [sig,signZ,abs_of_nonneg hx]⟩
  · exact ⟨false,by simp [sig,signZ,abs_of_neg (lt_of_not_ge hx)]⟩

/-- Necessary inequality for arbitrary states (normalized or not). -/
theorem bound (π : Core ι V) (F : Frame ι) (hF : F*F.transpose=1) (v : V) :
    |expectation π v J|+|expectation π v (R F)|≤expectation π v H := by
  obtain ⟨b,hb⟩:=minimizing (expectation π v J)
  obtain ⟨s,hs⟩:=minimizing (expectation π v (R F))
  have h:=norm_square π F hF b s v;rw [hb,hs] at h
  linarith only [h,sq_nonneg ‖π.odd (charge F b s) v‖]

def Weight (π : Core ι V) (F : Frame ι) (v : V) (Δ j r : ℝ) : Prop :=
  π.even H v=Δ • v ∧ π.even J v=j • v ∧ π.even (R F) v=r • v

private theorem exp_eigen (π : Core ι V) (v : V) (A : Internal ι × RMat) (x : ℝ) (he : π.even A v=x • v) :
    expectation π v A=x*‖v‖^2 := by
  change inner ℝ v (π.even A v)=_;rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq]

theorem weight_norm (π : Core ι V) (F : Frame ι) (hF : F*F.transpose=1) (b s : Bool)
    (v : V) (Δ j r : ℝ) (hw : Weight π F v Δ j r) :
    (Δ+sig b*j+sig s*r)*‖v‖^2=‖π.odd (charge F b s) v‖^2 := by
  obtain ⟨hd,hj,hr⟩:=hw
  have h:=norm_square π F hF b s v
  rw [exp_eigen π v _ _ hd,exp_eigen π v _ _ hj,exp_eigen π v _ _ hr] at h
  linarith only [h]

/-- On joint weight vectors Δ≥|J₃|+|R|. This is a necessary Cartan
bound, not the stronger long-multiplet unitarity classification. -/
theorem weight_bound (π : Core ι V) (F : Frame ι) (hF : F*F.transpose=1) (v : V) (hv : v≠0)
    (Δ j r : ℝ) (h : Weight π F v Δ j r) : |j|+|r|≤Δ := by
  obtain ⟨b,hb⟩:=minimizing j;obtain ⟨s,hs⟩:=minimizing r
  have hh:=weight_norm π F hF b s v Δ j r h
  rw [hb,hs] at hh
  have hz : (0:ℝ)≤(Δ+-|j|+-|r|)*‖v‖^2 := hh ▸ sq_nonneg _
  have hp : 0<‖v‖^2:=sq_pos_of_pos (norm_pos_iff.mpr hv)
  have he:=nonneg_of_mul_nonneg_left hz hp;linarith

theorem shortening_iff (π : Core ι V) (F : Frame ι) (hF : F*F.transpose=1) (b s : Bool)
    (v : V) (hv : v≠0) (Δ j r : ℝ) (hw : Weight π F v Δ j r) :
    π.odd (charge F b s) v=0 ↔ Δ+sig b*j+sig s*r=0 := by
  have h:=weight_norm π F hF b s v Δ j r hw
  constructor
  · intro he;rw [he,norm_zero,zero_pow (by decide : 2≠0)] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))
  · intro he;rw [he,zero_mul] at h
    exact norm_eq_zero.mp ((sq_eq_zero_iff.mp h.symm))

theorem scalar_shortening (π : Core ι V) (F : Frame ι) (hF : F*F.transpose=1) (v : V) (hv : v≠0)
    (r : ℝ) (hw : Weight π F v r 0 r) (b : Bool) : π.odd (charge F b true) v=0 := by
  apply (shortening_iff π F hF b true v hv r 0 r hw).mpr
  simp [sig,signZ]
end AdS4CFT3.UnitaryBPS
#print axioms AdS4CFT3.UnitaryBPS.weight_bound
#print axioms AdS4CFT3.UnitaryBPS.shortening_iff
