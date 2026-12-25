import AdS4CFT3.D4FermionCharacter
/-! The actual relative oscillator zero-point series, not just the
slope of a proposed character. At |q|<1 the boson and fermion energy
sums separately converge. Their difference has a zero radial/Abel limit
as q→1. The operation concerns the static leading probe oscillators only. -/
noncomputable section
namespace AdS4CFT3.D4FermionAbel
open D4FermionCharacter Filter
open scoped Topology
def weighted (q:ℂ) (m:ℕ):ℂ:=((m:ℂ)*(D4BosonicCharacter.positive m:ℂ)*(q^2)^m)/2-
    ((2*(m:ℂ)+1)*(count m:ℂ)*q*(q^2)^m)/4
def energy (q:ℂ):ℂ:= -(3/2)*q*(1-q)*(1+q^2)/(1+q)^5
theorem bdesc (m:ℕ):m*D4BosonicCharacter.positive m=
 8*m.descFactorial 4+48*m.descFactorial 3+66*m.descFactorial 2+18*m.descFactorial 1:=by
 cases m with
 | zero=>decide
 | succ m=>
  rw [D4BosonicCharacter.bosons];rcases m with _|m
  · decide
  rcases m with _|m
  · decide
  rcases m with _|m
  · decide
  simp [Nat.descFactorial];ring
theorem fdesc (m:ℕ):(2*m+1)*count m=
 16*m.descFactorial 4+128*m.descFactorial 3+252*m.descFactorial 2+120*m.descFactorial 1+6:=by
 rw [shell];rcases m with _|m
 · decide
 rcases m with _|m
 · decide
 rcases m with _|m
 · decide
 rcases m with _|m
 · decide
 simp [Nat.descFactorial];ring
theorem regulated {q:ℂ} (hq:‖q‖<1):HasSum (weighted q) (energy q):=by
 let x:=q^2
 have hx:‖x‖<1:=by dsimp [x];rw [norm_pow];nlinarith [norm_nonneg q]
 have D (j:ℕ):HasSum (fun m:ℕ=>(m.descFactorial j:ℂ)*x^m) ((j.factorial:ℂ)*x^j/(1-x)^(j+1)):=
   hasSum_descFactorial_mul_geometric_of_norm_lt_one j hx
 have B:=((((D 4).mul_left 8).add ((D 3).mul_left 48)).add ((D 2).mul_left 66)).add ((D 1).mul_left 18)
 have F:=(((((D 4).mul_left 16).add ((D 3).mul_left 128)).add ((D 2).mul_left 252)).add ((D 1).mul_left 120)).add ((D 0).mul_left 6)
 have l:1-q≠0:=by
  intro e;have z:q=1:=by linear_combination -e
  subst q;simpa using hq
 have r:1+q≠0:=by
  intro e;have z:q= -1:=by linear_combination e
  subst q;simpa using hq
 convert (B.mul_left (1/2:ℂ)).sub (F.mul_left (q/4)) using 1
 · funext m;have b:=congrArg (fun n:ℕ=>(n:ℂ)) (bdesc m);have f:=congrArg (fun n:ℕ=>(n:ℂ)) (fdesc m)
   push_cast at b f
   change weighted q m=(1/2:ℂ)*(8*(_*x^m)+48*(_*x^m)+66*(_*x^m)+18*(_*x^m))-
     q/4*(16*(_*x^m)+128*(_*x^m)+252*(_*x^m)+120*(_*x^m)+6*(1*x^m))
   unfold weighted;change _*x^m/2-_*q*x^m/4=_
   linear_combination (x^m/2)*b - (q*x^m/4)*f
 · unfold energy;dsimp [x];norm_num [Nat.factorial]
   rw [show 1-q^2=(1-q)*(1+q) by ring]
   field_simp [l,r];ring
theorem abel : Tendsto (fun q:ℂ=>∑'m,weighted q m) (𝓝[{q:ℂ | ‖q‖<1}] 1) (𝓝 0) := by
 have h:ContinuousAt energy 1:=by unfold energy;fun_prop (disch:=norm_num)
 have z:energy 1=0:=by norm_num [energy]
 apply (z ▸ h.continuousWithinAt.tendsto).congr'
 filter_upwards [self_mem_nhdsWithin] with q hq
 exact (regulated hq).tsum_eq.symm
end AdS4CFT3.D4FermionAbel
#print axioms AdS4CFT3.D4FermionAbel.abel
