import AdS4CFT3.SingletonRealization
/-! Compute actual even observables on normalized occupation kets.
In particular the zero-point energy 1/2 of the singleton is not an
input. A pair of bosons carries the compact AdS energy and spin, and
the three fermions give the spinorial SU(4) weights. -/
noncomputable section
namespace AdS4CFT3.SingletonWeights
open SingletonKets SingletonBosons SingletonQuadratures SingletonFermions SingletonRealization
open OscillatorAction Orthosymplectic AdSSymplectic AdSSpinConnection GravitinoClifford
open BPSSquares Matrix Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
variable {ι T:Type*} [Fintype ι] [DecidableEq ι] [Ring T] [Algebra ℂ T]

private theorem energy_mat : energy*Ω=(1/2:ℝ) • (1:RMat) := by
  rw [BPSSquares.energy,Matrix.smul_mul,omega_square,smul_neg,←neg_smul];congr 1;ring

def sz (i:Fiber) : ℤ := if i=0∨i=3 then 1 else -1
private theorem angular_mat : angular*Ω=(1/2:ℝ) • Matrix.diagonal (fun i=>(sz i:ℝ)) := by
  have he:angularZ*omegaZ=Matrix.diagonal sz:=by decide
  change ((1/2:ℝ) • realMat angularZ)*realMat omegaZ=_
  rw [Matrix.smul_mul,←matmap_mul,he]
  congr 1;ext i j;by_cases h:i=j <;> simp [real_entries,Matrix.diagonal_apply,h]

private theorem weighted_diag (D:Data ι T) (f:Fiber→ℝ) :
    weighted (fun i j=>D.u i*D.u j) (Matrix.diagonal f)=∑ i,f i • (D.u i*D.u i) := by
  change (∑ i,∑ j,Matrix.diagonal f i j • (D.u i*D.u j))=_
  apply Finset.sum_congr rfl;intro i _;simp [Matrix.diagonal_apply,ite_smul,Finset.sum_ite_eq]

theorem H_eq (D:Data ι T) : even D H=(1/4:ℂ) • ∑ i,D.u i*D.u i := by
  change (-Complex.I/4) • weighted (fun a b=>D.g a*D.g b) (0:Internal ι)+(1/2:ℂ) • weighted (fun i j=>D.u i*D.u j) (energy*Ω)=_
  rw [map_zero,smul_zero,zero_add,energy_mat,map_smul,←Matrix.diagonal_one,weighted_diag]
  simp only [Pi.one_apply,one_smul,←Complex.coe_smul,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,smul_smul];congr 1;norm_num

theorem J_eq (D:Data ι T) : even D BPSSquares.J=(1/4:ℂ) •
    (D.u 0*D.u 0-D.u 1*D.u 1-D.u 2*D.u 2+D.u 3*D.u 3) := by
  change (-Complex.I/4) • weighted (fun a b=>D.g a*D.g b) (0:Internal ι)+(1/2:ℂ) • weighted (fun i j=>D.u i*D.u j) (angular*Ω)=_
  rw [map_zero,smul_zero,zero_add,angular_mat,map_smul,weighted_diag]
  simp only [←Complex.coe_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,smul_smul,
    Fin.sum_univ_four];norm_num [sz];module

private theorem oscillator_pair (T:Type*) [Ring T] [Algebra ℂ T] (x₀ p₀ x₁ p₁ N₀ N₁:T)
    (h₀:x₀*x₀+p₀*p₀=(2:ℂ) • N₀+1) (h₁:x₁*x₁+p₁*p₁=(2:ℂ) • N₁+1) :
    (1/4:ℂ) • (x₀*x₀+(x₁*x₁+(p₁*p₁+(-p₀)*(-p₀))))=(1/2:ℂ) • (N₀+N₁+1) ∧
    (1/4:ℂ) • (x₀*x₀-x₁*x₁-p₁*p₁+(-p₀)*(-p₀))=(1/2:ℂ) • (N₀-N₁) := by
  rw [neg_mul_neg]
  have e:x₀*x₀+(x₁*x₁+(p₁*p₁+p₀*p₀))=(x₀*x₀+p₀*p₀)+(x₁*x₁+p₁*p₁):=by abel
  have f:x₀*x₀-x₁*x₁-p₁*p₁+p₀*p₀=(x₀*x₀+p₀*p₀)-(x₁*x₁+p₁*p₁):=by abel
  rw [e,f,h₀,h₁];constructor <;> module

theorem compact_observables : even model H=(1/2:ℂ) • (num (F:=S) false+num true+1) ∧
    even model BPSSquares.J=(1/2:ℂ) • (num (F:=S) false-num true) := by
  rw [H_eq,J_eq,Fin.sum_univ_four]
  have e:=oscillator_pair Operator (X false) (P false) (X true) (P true) (num false) (num true) (oscillator (F:=S) false) (oscillator (F:=S) true)
  simpa only [add_assoc,show model.u 0=X false by rfl,show model.u 1=X true by rfl,
    show model.u 2=P true by rfl,show model.u 3= -(P false) by rfl] using e

theorem occupation_energies (n m:ℕ) (s:S) :
    even model H (ket (n,m,s))=(((n:ℂ)+m+1)/2) • ket (n,m,s) ∧
    even model BPSSquares.J (ket (n,m,s))=(((n:ℂ)-m)/2) • ket (n,m,s) := by
  rw [compact_observables.1,compact_observables.2]
  simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,num_apply,one_apply_eq_self,occ,
    Bool.false_eq_true,if_false,if_true];constructor <;> module

/-- Unit geometric R-plane in the three fermionic axes. -/
def axisR (a:Fin 3) : Internal Axis × RMat :=
  (Matrix.single (a,false) (a,true) 1-Matrix.single (a,true) (a,false) 1,0)

theorem axisR_observable (a:Fin 3) : even model (axisR a)=(-Complex.I/2) • (ferm (a,false)*ferm (a,true)) := by
  change (-Complex.I/4) • weighted (fun c d=>ferm c*ferm d) (_-_)+(1/2:ℂ) • weighted _ ((0:RMat)*Ω)=_
  rw [Matrix.zero_mul,map_zero,smul_zero,add_zero,map_sub,weighted_single,weighted_single]
  simp only [one_smul]
  rw [SingletonFermions.anti (a,true) (a,false) (by simp)]
  have mul2 (T:Type) [Ring T] [Algebra ℂ T] (x:T) : (-Complex.I/4) • (x- -x)=(-Complex.I/2) • x := by
    rw [sub_neg_eq_add,←two_smul ℂ,smul_smul];congr 1;ring
  exact mul2 Operator _

private theorem phaseSign : ∀ a:Fin 3,∀ s:S,edge (a,true) s*edge (a,false) (flip (a,true) s)=
    -HopfClifford.occupancy a.castSucc s.val := by decide
private theorem flipPair : ∀ a:Fin 3,∀ s:S,flip (a,false) (flip (a,true) s)=s := by decide

def chargeWeight (a:Fin 3) (s:S) : ℝ := if a.castSucc∈s.val then 1/2 else -1/2

theorem axisR_ket (a:Fin 3) (n m:ℕ) (s:S) : even model (axisR a) (ket (n,m,s))=
    (chargeWeight a s:ℂ) • ket (n,m,s) := by
  rw [axisR_observable];change (-Complex.I/2) • (ferm (a,false) (ferm (a,true) (ket (n,m,s))))=_
  simp only [ket_action,map_smul,smul_smul,flipPair]
  congr 1;unfold z;rw [mul_mul_mul_comm,←Int.cast_mul,phaseSign]
  simp [HopfClifford.phase,ax,HopfClifford.occupancy,chargeWeight]
  split_ifs <;> norm_num [←pow_two,Complex.I_sq] <;> ring_nf <;> simp <;> ring

end AdS4CFT3.SingletonWeights
#print axioms AdS4CFT3.SingletonWeights.occupation_energies
#print axioms AdS4CFT3.SingletonWeights.axisR_ket
