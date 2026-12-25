import AdS4CFT3.TwistedABJMActualTripledComplementaryTwoPhaseGap

/-! # Uniform energy bound from the two genuine self edges at each color
For nonnegative actual pair slopes and self dissipation at least c,
the two unit phase differences control every physical color norm.
The result is entirely independent of the intercolor spacing and the
regular natural-strip distance from a near-pole wall. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.TwistedEnergy
open Complex Finset
variable {N:ℕ}

def pairStateNormSq(w:Vec N):ℝ:=∑i:Fin N,(‖w (.inl i)‖^2+‖w (.inr i)‖^2)

theorem self_phase_energy_gap(g:PairSlopes N)(p:Fin 2→ℂ)(U:∀a,‖p a‖=1)(w:Vec N)
    {c:ℝ}(C:0≤c)(D:∀i j a,0≤ -(g a i j).im)(S:∀i a,c≤ -(g a i i).im):
    c*‖p 0-p 1‖^2*pairStateNormSq w≤4*energy g p w:=by
  have T(i j:Fin N)(a:Fin 2):0≤(-(g a i j).im)*‖p a*w (.inr j)-w (.inl i)‖^2:=
    mul_nonneg (D i j a) (sq_nonneg _)
  have A(i:Fin N):
      c*‖p 0-p 1‖^2*(‖w (.inl i)‖^2+‖w (.inr i)‖^2)≤
      4*(∑a:Fin 2,(-(g a i i).im)*‖p a*w (.inr i)-w (.inl i)‖^2):=by
    have E:=mul_le_mul_of_nonneg_left (two_phase_gap (w (.inl i)) (w (.inr i)) (p 0) (p 1) (U 0) (U 1)) C
    have F0:=mul_le_mul_of_nonneg_right (S i 0) (sq_nonneg ‖p 0*w (.inr i)-w (.inl i)‖)
    have F1:=mul_le_mul_of_nonneg_right (S i 1) (sq_nonneg ‖p 1*w (.inr i)-w (.inl i)‖)
    rw [Fin.sum_univ_two]
    linarith
  have B(i:Fin N):
      (∑a:Fin 2,(-(g a i i).im)*‖p a*w (.inr i)-w (.inl i)‖^2)≤
       ∑j:Fin N,∑a:Fin 2,(-(g a i j).im)*‖p a*w (.inr j)-w (.inl i)‖^2:=
    single_le_sum (fun j _=>sum_nonneg fun a _=>T i j a) (mem_univ i)
  have H:=sum_le_sum (s:=univ) (fun i _=>(A i).trans (mul_le_mul_of_nonneg_left (B i) (by norm_num)))
  simpa only [←Finset.mul_sum,pairStateNormSq,energy] using H

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.TwistedEnergy
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.TwistedEnergy.self_phase_energy_gap
