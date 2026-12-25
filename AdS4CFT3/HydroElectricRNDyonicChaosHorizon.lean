import AdS4CFT3.HorizonEinstein
import AdS4CFT3.HydroElectricRNDyonicEnergyDiffusivity
import AdS4CFT3.HydroElectricRNDyonicRadialBudget
/-!
# Dyonic finite-momentum vv Einstein constraint at the regular horizon

Charges are in horizon units until the last section: external magnetic
induction is the actual F_xy, not an electric-density substitution in
the two-form. The entire linearized Maxwell perturbation may be arbitrary.
The rank-loss point below concerns the local ingoing Einstein constraint;
by itself it does not prove that the coupled boundary energy correlator
has a pole and a zero through that point.
-/
noncomputable section
set_option maxHeartbeats 700000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChaosHorizon
open AdS4CFT3.Planar.Hor

def magnetic (b:ℂ) (i k:Idx):ℂ:=if i=2 ∧ k=3 then b else if i=3 ∧ k=2 then -b else 0
def F (n b:ℂ) (da:Idx→Idx→ℂ) (i k:Idx):D:=
  j (electric n i k+magnetic b i k) (da i k-da k i)
def raisedF (g:Frame D) (n b:ℂ) (da:Idx→Idx→ℂ) (i k:Idx):D:=S fun l=>F n b da i l*g.gi l k
def normF (g:Frame D) (n b:ℂ) (da:Idx→Idx→ℂ):D:=S fun i=>S fun k=>raisedF g n b da i k*raisedF g n b da k i
def vvF (g:Frame D) (n b:ℂ) (da:Idx→Idx→ℂ):D:=S fun i=>F n b da 0 i*raisedF g n b da 0 i
def matter (g:Frame D) (n b:ℂ) (da:Idx→Idx→ℂ):D:=j 4 0*vvF g n b da+g.g 0 0*normF g n b da
def einstein (g:Frame D) (n b:ℂ) (da:Idx→Idx→ℂ):D:=j 2 0*fourRic g 0 0+j 24 0*g.g 0 0-matter g n b da

theorem invariant (A:Sound) (n b:ℂ) (da:Idx→Idx→ℂ):
    (normF (tensor A) n b da).fst=2*(n^2-b^2):=by
  norm_num [normF,raisedF,F,S,electric,magnetic,tensor,iback,zeroJ];ring

theorem vv_charge (A:Sound) (n b:ℂ) (da:Idx→Idx→ℂ):
    (vvF (tensor A) n b da).snd= -A.h.v*n^2:=by
  norm_num [vvF,raisedF,F,S,electric,magnetic,tensor,iback,iamp,jmul,zeroJ] <;>ring

theorem dyonic_matter (A:Sound) (n b:ℂ) (da:Idx→Idx→ℂ):
    (matter (tensor A) n b da).snd= -2*A.h.v*(n^2+b^2):=by
  simp only [matter,TrivSqZeroExt.snd_add,jmul,jfst,jsnd,zero_mul,add_zero,vv_charge,invariant]
  change 4*(-A.h.v*n^2)+(0*_+A.h.v*(2*(n^2-b^2)))=_
  ring

theorem actual_constraint (A:Sound) (n b a:ℂ) (hp:A.p=3-a) (hb:A.b=4*a) (norm:n^2+b^2=4*a)
    (da:Idx→Idx→ℂ):
    (einstein (tensor A) n b da).snd=4*row ((3-a)/2) A.s A.q A.h.v A.x.v A.t.v A.u.v:=by
  simp only [einstein,TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_add,jmul,jfst,jsnd,zero_mul,add_zero,
    fourRic,div_calc,prod_calc,dyonic_matter]
  change _+(24:ℂ)*A.h.v-_=_
  rw [hp,hb,norm];unfold row;ring

/-- Vanishing for every horizon datum, not merely for a specially chosen perturbation. -/
theorem rank_loss (p s q:ℂ):
    (∀H X t u:ℂ,row p s q H X t u=0) ↔
      (s=0 ∧ q=0) ∨ (s=p ∧ q^2=2*p):=by
  constructor
  · intro h
    have A:2*s-q^2=0:=by simpa [row] using h 1 0 0 0
    have B:(s-p)*(2*q)=0:=by simpa [row] using h 0 1 0 0
    have C:(s-p)*(-s)=0:=by simpa [row] using h 0 0 1 0
    by_cases eq:s=p
    · right;exact ⟨eq,by rw [eq] at A;linear_combination (norm:=ring) -A⟩
    · have o:=sub_ne_zero.mpr eq
      left;exact ⟨neg_eq_zero.mp ((mul_eq_zero.mp C).resolve_left o),
        (mul_eq_zero.mp ((mul_eq_zero.mp B).resolve_left o)).resolve_left (by norm_num)⟩
  · intro H V X t u;rcases H with ⟨s0,q0⟩|⟨e,q0⟩
    · simp [row,s0,q0]
    · simp [row,e,q0]

theorem physical_geometry {h:ℝ} (hp:0<h) (n b:ℝ):
    Flow.U1 h n b h/h=3-Caloric.a h n b ∧
    Flow.U2 h n b h=4*Caloric.a h n b ∧
    (n/h^2)^2+(b/h^2)^2=4*Caloric.a h n b:=by
  unfold Flow.U1 Flow.U2 mass Caloric.a
  refine ⟨?_,?_,?_⟩ <;>field_simp [hp.ne'] <;>ring

def rate (h n b:ℝ):ℝ:=h*(3-Caloric.a h n b)/2
def inverseLengthSq (h n b:ℝ):ℝ:=h^2*(3-Caloric.a h n b)
theorem measured_scales {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):
    let T:=temperature h n b
    0 < inverseLengthSq h n b ∧ rate h n b=2*Real.pi*T ∧
    (rate h n b)^2/inverseLengthSq h n b=Caloric.butterflySq h T ∧
    rate h n b/inverseLengthSq h n b=Caloric.chaosTimeLength h T:=by
  have gap:0<3-Caloric.a h n b:=sub_pos.mpr ((Caloric.hot_interval hp).mp hot)
  have κ:=Caloric.temperature_factor hp n b
  dsimp only;refine ⟨mul_pos (sq_pos_of_pos hp) gap,?_,?_,?_⟩
  · rw [κ];unfold rate;field_simp [Real.pi_ne_zero] <;>ring
  · unfold rate inverseLengthSq Caloric.butterflySq;rw [κ]
    field_simp [hp.ne',gap.ne',Real.pi_ne_zero] <;>ring
  · rw [Caloric.chaos_scale hp hot];unfold rate inverseLengthSq
    field_simp [hp.ne',gap.ne'] <;>ring

/-- In exp(−iω v+ikx), s=−iω/h and q=ik/h in the radius-one horizon
chart. The zero of this *local* row away from the static Ward point
has the positive-imaginary frequency and the negative momentum square
reported in the CFT convention. -/
theorem frequency_momentum {h n b:ℝ} (hp:0<h) (ω k:ℂ) (nz:ω≠0):
    (∀H X t u:ℂ,row (((3-Caloric.a h n b)/2:ℝ):ℂ) (-Complex.I*ω/h) (Complex.I*k/h) H X t u=0) ↔
      ω=Complex.I*rate h n b ∧ k^2= -(inverseLengthSq h n b:ℂ):=by
  have hc:=Complex.ofReal_ne_zero.mpr hp.ne'
  have S: -Complex.I*ω/(h:ℂ)≠0:=div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) nz) hc
  rw [rank_loss];simp only [S,false_and,false_or]
  unfold rate inverseLengthSq;push_cast
  constructor
  · rintro ⟨s,q⟩;constructor
    · field_simp [hc] at s ⊢
      linear_combination (norm:=ring) Complex.I*s+2*ω*Complex.I_sq
    · field_simp [hc] at q ⊢
      linear_combination (norm:=ring) -q+k^2*Complex.I_sq
  · rintro ⟨s,q⟩;constructor
    · rw [s]
      have ii: -Complex.I*Complex.I=1:=by linear_combination (norm:=ring) -Complex.I_sq
      calc _=(-Complex.I*Complex.I)*((3-(Caloric.a h n b:ℂ))/2):=by field_simp [hc] <;>ring
           _=_:=by rw [ii,one_mul]
    · field_simp [hc];linear_combination (norm:=ring) -q+k^2*Complex.I_sq

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChaosHorizon
