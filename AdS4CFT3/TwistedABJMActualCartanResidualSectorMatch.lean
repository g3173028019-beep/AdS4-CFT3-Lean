import AdS4CFT3.TwistedABJMActualCartanWindingResidualBound
/-! # Residual-certified matching of an approximate and an actual winding sector

For candidates with true multiplicative row errors ≤ε≤1/2, the
global logarithmic winding has an error ≤3Nε from the exact integer
lattice. If the candidate's unwrapped relative logarithmic sum is
sufficiently close to that of an actual regular solution, namely
k times the absolute sum difference plus 3Nε <2π, both must have the
same winding integer. Consequently the actual normalized determinant
sector is the candidate's predicted residue modulo k. No existence
of an exact root near the candidate is asserted; that remains a
separate microscopic inverse-Jacobian/root reconstruction input.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ η:ℂ}{Y:Flavors}

theorem cartan_winding_lattice_separation {l m:ℤ}(ne:l≠m):
    2*Real.pi≤‖(l:ℂ)*(2*(Real.pi:ℂ)*I)-(m:ℂ)*(2*(Real.pi:ℂ)*I)‖:=by
  have H:0 < |l-m|:=abs_pos.mpr (sub_ne_zero.mpr ne)
  have L:1 ≤ |l-m|:=by omega
  have R:1≤|(l:ℝ)-(m:ℝ)|:=by exact_mod_cast L
  rw [←sub_mul,norm_mul,←Int.cast_sub,Complex.norm_intCast,norm_mul,norm_mul,
    Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,norm_ofNat,mul_one]
  rw [Int.cast_sub]
  nlinarith [Real.pi_pos]

theorem actual_cartan_candidate_winding_matches_true
    {z w:CoeffPoint N}{ε:ℝ}(εhalf:ε≤1/2)
    (L:∀i:Fin N,‖actualLowerCartanRow k Y z i-1‖≤ε)
    (U:∀j:Fin N,‖actualUpperCartanRow k τ Y z j-1‖≤ε)
    (u v u' v':Fin N→ℂ)
    (UL:∀i,Complex.exp (u i)=lowerTuple z i)(VL:∀j,Complex.exp (v j)=upperTuple z j)
    (UW:∀i,Complex.exp (u' i)=lowerTuple w i)(VW:∀j,Complex.exp (v' j)=upperTuple w j)
    (T:Complex.exp η=τ)
    (R:configurationRegular Y (lowerTuple w) (upperTuple w))
    (S:solutions k τ Y (lowerTuple w) (upperTuple w))
    (Prec:(k:ℝ)*‖actualRelativeUnwrappedLog u v-actualRelativeUnwrappedLog u' v'‖+
      3*(N:ℝ)*ε<2*Real.pi):
    ∃l:ℤ,(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u' v'=(l:ℂ)*(2*(Real.pi:ℂ)*I)∧
      ‖(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v-(l:ℂ)*(2*(Real.pi:ℂ)*I)‖≤3*(N:ℝ)*ε:=by
  obtain ⟨l,Ll⟩:=actual_cartan_approximate_winding_total_bound εhalf L U u v UL VL T
  obtain ⟨m,M⟩:=actual_relative_cartan_log_winding_exists R S u' v' UW VW T
  let W:ℂ:=(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v
  let W':ℂ:=(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u' v'
  let c:ℂ:=2*(Real.pi:ℂ)*I
  have M':W'=(m:ℂ)*c:=M
  have L':‖W-(l:ℂ)*c‖≤3*(N:ℝ)*ε:=Ll
  have D:l=m:=by
    by_contra ne
    have E:=cartan_winding_lattice_separation ne
    change 2*Real.pi≤‖(l:ℂ)*c-(m:ℂ)*c‖ at E
    have F:‖(l:ℂ)*c-(m:ℂ)*c‖≤‖(l:ℂ)*c-W‖+‖W-W'‖:=by
      rw [←M',show (l:ℂ)*c-W'=(l:ℂ)*c-W+(W-W') by ring]
      exact norm_add_le _ _
    have G:‖(l:ℂ)*c-W‖≤3*(N:ℝ)*ε:=by rw [norm_sub_rev];exact L'
    have H:‖W-W'‖=(k:ℝ)*‖actualRelativeUnwrappedLog u v-actualRelativeUnwrappedLog u' v'‖:=by
      rw [show W-W'=(k:ℂ)*(actualRelativeUnwrappedLog u v-actualRelativeUnwrappedLog u' v') by
        unfold W W';ring,norm_mul,Complex.norm_natCast]
    linarith
  refine ⟨m,M,?_⟩
  simpa only [D] using Ll

theorem actual_cartan_candidate_sector_certified(hk:0<k)
    {z w:CoeffPoint N}{ε:ℝ}(εhalf:ε≤1/2)
    (L:∀i:Fin N,‖actualLowerCartanRow k Y z i-1‖≤ε)
    (U:∀j:Fin N,‖actualUpperCartanRow k τ Y z j-1‖≤ε)
    (u v u' v':Fin N→ℂ)
    (UL:∀i,Complex.exp (u i)=lowerTuple z i)(VL:∀j,Complex.exp (v j)=upperTuple z j)
    (UW:∀i,Complex.exp (u' i)=lowerTuple w i)(VW:∀j,Complex.exp (v' j)=upperTuple w j)
    (T:Complex.exp η=τ)
    (R:configurationRegular Y (lowerTuple w) (upperTuple w))
    (S:solutions k τ Y (lowerTuple w) (upperTuple w))
    (Prec:(k:ℝ)*‖actualRelativeUnwrappedLog u v-actualRelativeUnwrappedLog u' v'‖+
      3*(N:ℝ)*ε<2*Real.pi):
    ∃l:ℤ,‖(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v-(l:ℂ)*(2*(Real.pi:ℂ)*I)‖≤3*(N:ℝ)*ε∧
      actualRootNormalizedDet (Complex.exp (η/k)) w=
        Complex.exp ((l:ℂ)*(2*(Real.pi:ℂ)*I)/(k:ℂ)):=by
  obtain ⟨l,W,E⟩:=actual_cartan_candidate_winding_matches_true εhalf L U u v u' v' UL VL UW VW T R S Prec
  exact ⟨l,E,actual_relative_cartan_log_winding_label hk u' v' UW VW W⟩

#print axioms actual_cartan_candidate_winding_matches_true
#print axioms actual_cartan_candidate_sector_certified
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
