import AdS4CFT3.TwistedABJMPrincipalNonresonance
/-! # No simultaneous chiral zero and pole at an interior physical angle
A zero divisor has phase exp(-2πiθ_a), a pole divisor has
phase exp(+2πiθ_b) from the other chiral doublet. Their equality
would require θ_a+θ_b an integer, impossible since the remaining
two physical chemical fractions are strictly positive. This
separation does not need the stronger irrationality hypothesis. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem phase_pair_not_inverse {θ:Angles}(P:principalAngles θ){a b:Fin 4}(H:a≠b):
    phaseFugacity θ a*phaseFugacity θ b≠1:=by
  intro E
  unfold phaseFugacity at E
  rw [←Complex.exp_add,←mul_add,←Complex.ofReal_add] at E
  obtain ⟨n,Q⟩:=Complex.exp_eq_one_iff.mp E
  have nz:2*(Real.pi:ℂ)*I≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have Z:((θ a+θ b:ℝ):ℂ)=(n:ℂ):=by
    apply mul_left_cancel₀ nz
    linear_combination Q
  have R:θ a+θ b=(n:ℝ):=by exact_mod_cast Z
  have lo:0<θ a+θ b:=add_pos (P.1 _) (P.1 _)
  have hi:θ a+θ b<1:=by
    rw [←P.2]
    have card:(univ\{a,b}:Finset (Fin 4)).card=2:=by
      rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,card_insert_of_notMem]
      · simp
      · simp [H]
    have nonempty:((univ\{a,b}:Finset (Fin 4))).Nonempty:=card_pos.mp (by rw [card];decide)
    have rem:0<∑i∈(univ\{a,b}:Finset (Fin 4)),θ i:=sum_pos (fun i _=>P.1 i) nonempty
    have T:=sum_sdiff (f:=θ) (subset_univ ({a,b}:Finset (Fin 4)))
    rw [sum_insert (by simp [H]),sum_singleton] at T
    linarith
  have A:0<n:=by exact_mod_cast (show 0<(n:ℝ) by linarith)
  have B:n<1:=by exact_mod_cast (show (n:ℝ)<1 by linarith)
  omega

theorem principal_zero_pole_separation {θ:Angles}(P:principalAngles θ){x y:ℂ}(nx:x≠0):
    ¬(edgeNum (phaseFugacity θ) x y=0∧edgeDen (phaseFugacity θ) x y=0):=by
  rintro ⟨N,D⟩
  let Y:=phaseFugacity θ
  have PN:∃a:Fin 4,2≤a.val∧x=Y a*y:=by
    rcases mul_eq_zero.mp N with N|N
    · exact ⟨2,by decide,sub_eq_zero.mp N⟩
    · exact ⟨3,by decide,sub_eq_zero.mp N⟩
  have PD:∃b:Fin 4,b.val<2∧y=Y b*x:=by
    rcases mul_eq_zero.mp D with D|D
    · exact ⟨0,by decide,(sub_eq_zero.mp D).symm⟩
    · exact ⟨1,by decide,(sub_eq_zero.mp D).symm⟩
  obtain ⟨a,A,E⟩:=PN
  obtain ⟨b,B,F⟩:=PD
  have ab:a≠b:=by intro h;rw [h] at A;omega
  have eq:Y a*Y b=1:=by
    apply mul_right_cancel₀ nx
    rw [one_mul]
    calc
      _=Y a*y:=by rw [mul_assoc,←F]
      _=x:=E.symm
  exact phase_pair_not_inverse P ab eq

#print axioms principal_zero_pole_separation
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
