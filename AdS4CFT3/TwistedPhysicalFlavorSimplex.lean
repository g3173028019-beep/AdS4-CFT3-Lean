import AdS4CFT3.TwistedBaryonicFamily
/-! # Finite-rank theorem directly on the physical chemical-potential domain
No sorted inputs or hand-constructed Bethe root are required. At any rank
and positive integral k, every strictly positive quadruple Δ_a>0 with ∑Δ_a=2π has
k inequivalent, isolated, ordinary-Jacobian regular Bethe orbits with the
same strictly positive ORIGINAL genus-three handle at τ=1. The full sum
can still exhibit interference from other vacua. The boundary faces,
higher large-N coefficients and a derivation of localization itself are
not claimed. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
open Complex Set Chamber Chamber.Homotopy Independent Physical Abelian
def physicalY (D:Fin 4→ℝ):Four:=fun i=>Strip.phaseM (D i)
theorem shift_phase (c:ℝ):I*Complex.exp (Strip.imShift c)=Strip.phaseM (Real.pi/2+c):=by
  unfold Strip.phaseM Strip.imShift;push_cast
  rw [add_mul,Complex.exp_add,Complex.exp_pi_div_two_mul_I]
theorem chargeEntries (p:Region)(η:ℝ):let Y:=fug (fullMass p η)
    Y 0=Strip.phaseM (Real.pi/2+η+p.α) ∧ Y 1=Strip.phaseM (Real.pi/2+η-p.α) ∧
    Y 2=Strip.phaseM (Real.pi/2-η+p.β) ∧ Y 3=Strip.phaseM (Real.pi/2-η-p.β):=by
  intro Y
  have h(x y:ℝ):Strip.imShift x+Strip.imShift y=Strip.imShift (x+y):=by unfold Strip.imShift;push_cast;ring
  have d(x y:ℝ):Strip.imShift x-Strip.imShift y=Strip.imShift (x-y):=by unfold Strip.imShift;push_cast;ring
  have n(x:ℝ): -Strip.imShift x=Strip.imShift (-x):=by unfold Strip.imShift;push_cast;ring
  have fourthE:fourth (fullMass p η)= -Strip.imShift η-Strip.imShift p.β:=by simp [fullMass,raw,fourth];ring
  have A:Y 0=I*Complex.exp (Strip.imShift η+Strip.imShift p.α):=rfl
  have B:Y 1=I*Complex.exp (Strip.imShift η-Strip.imShift p.α):=rfl
  have C:Y 2=I*Complex.exp (-Strip.imShift η+Strip.imShift p.β):=rfl
  have D:Y 3=I*Complex.exp (-Strip.imShift η-Strip.imShift p.β):=by change I*Complex.exp (fourth (fullMass p η))=_;rw [fourthE]
  rw [A,B,C,D,n,h,h,d,d,shift_phase,shift_phase,shift_phase,shift_phase]
  constructor
  · congr 1;ring
  constructor
  · congr 1;ring
  constructor <;>congr 1 <;>ring
def physicalMean (D:Fin 4→ℝ):ℝ:=(D 0+D 1-Real.pi)/2
def physicalRegion (D:Fin 4→ℝ)(H:∀i,0<D i)(total:(∑i,D i)=2*Real.pi):Region where
  α:=|D 0-D 1|/2
  β:=|D 2-D 3|/2
  α0:=by positivity
  β0:=by positivity
  total:=by
    have S:D 0+D 1+D 2+D 3=2*Real.pi:=by simpa only [Fin.sum_univ_four] using total
    have L:|D 0-D 1|<D 0+D 1:=abs_lt.mpr ⟨by linarith [H 0],by linarith [H 1]⟩
    have U:|D 2-D 3|<D 2+D 3:=abs_lt.mpr ⟨by linarith [H 2],by linarith [H 3]⟩
    linarith
theorem physical_relabel (D:Fin 4→ℝ)(H:∀i,0<D i)(total:(∑i,D i)=2*Real.pi):
    let p:=physicalRegion D H total;let η:=physicalMean D
    allowed p η ∧ PairPerm (fug (fullMass p η)) (physicalY D):=by
  intro p η
  have sum:D 0+D 1+D 2+D 3=2*Real.pi:=by simpa only [Fin.sum_univ_four] using total
  have hL:|D 0-D 1|<D 0+D 1:=abs_lt.mpr ⟨by linarith [H 0],by linarith [H 1]⟩
  have hU:|D 2-D 3|<D 2+D 3:=abs_lt.mpr ⟨by linarith [H 2],by linarith [H 3]⟩
  have he:allowed p η:=by unfold allowed lower upper;change -(Real.pi/2)+|D 0-D 1|/2<(D 0+D 1-Real.pi)/2 ∧ (D 0+D 1-Real.pi)/2<Real.pi/2-|D 2-D 3|/2;constructor <;>linarith
  have P:PairPerm (fug (fullMass p η)) (physicalY D):=by
    obtain ⟨A,B,C,E⟩:=chargeEntries p η
    unfold PairPerm;rw [A,B,C,E];unfold physicalY
    change ((Strip.phaseM (Real.pi/2+η+|D 0-D 1|/2)=_ ∧ Strip.phaseM (Real.pi/2+η-|D 0-D 1|/2)=_) ∨
      (Strip.phaseM (Real.pi/2+η+|D 0-D 1|/2)=_ ∧ Strip.phaseM (Real.pi/2+η-|D 0-D 1|/2)=_)) ∧
      ((Strip.phaseM (Real.pi/2-η+|D 2-D 3|/2)=_ ∧ Strip.phaseM (Real.pi/2-η-|D 2-D 3|/2)=_) ∨
      (Strip.phaseM (Real.pi/2-η+|D 2-D 3|/2)=_ ∧ Strip.phaseM (Real.pi/2-η-|D 2-D 3|/2)=_))
    dsimp only [η,physicalMean];constructor
    · rcases le_total (D 1) (D 0) with v|v
      · left;rw [abs_of_nonneg (sub_nonneg.mpr v)];constructor <;>congr 1 <;>ring
      · right;rw [abs_of_nonpos (sub_nonpos.mpr v)];constructor <;>congr 1 <;>ring
    · rcases le_total (D 3) (D 2) with v|v
      · left;rw [abs_of_nonneg (sub_nonneg.mpr v)];constructor <;>congr 1 <;>linarith
      · right;rw [abs_of_nonpos (sub_nonpos.mpr v)];constructor <;>congr 1 <;>linarith
  exact ⟨he,P⟩
/-- No artificial Δ<π or within-pair ordering restriction. -/
theorem positive_simplex (N k:ℕ)(hn:0<N)(hk:0<k)(D:Fin 4→ℝ)(H:∀i,0<D i)
    (total:(∑i,D i)=2*Real.pi):CertFamily N k (physicalY D):=by
  obtain ⟨he,P⟩:=physical_relabel D H total
  exact transportFamily P (fun i=>Strip.phase_nz _) (fullFamily N k hn hk (physicalRegion D H total) he)
theorem physical_simplex (N k:ℕ)(hn:0<N)(hk:0<k)(D:Fin 4→ℝ)(H:∀i,D i∈Ioo 0 Real.pi)
    (total:(∑i,D i)=2*Real.pi):CertFamily N k (physicalY D):=positive_simplex N k hn hk D (fun i=>(H i).1) total
#print axioms positive_simplex
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic

