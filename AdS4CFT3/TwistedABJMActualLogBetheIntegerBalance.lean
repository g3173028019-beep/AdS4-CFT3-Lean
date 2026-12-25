import AdS4CFT3.TwistedABJMActualCartanRowProductResidual
/-! # Actual determinant winding is the difference of the two node Bethe integer sums

Choose arbitrary unwrapped logarithms of all actual Cartan
holonomies and of every genuine rational matter edge. The
exponentials of the corresponding two node additive rows are
exactly the original multiplicative rows. For a genuine solution
each additive row is 2πi times an integer. Summing them and
subtracting cancels every matter logarithm (including all its
branch choices), so the determinant winding is the upper integer
sum minus the lower integer sum. The same identity for approximate
nonzero rows includes the exact principal logarithmic row residual.
This is an original microscopic logarithmic BAE normalization,
not a selection of special Bethe integers or of a dominant saddle.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ η:ℂ}{Y:Flavors}{z:CoeffPoint N}

def actualLowerUnwrappedBetheRow(k:ℕ)(u:Fin N→ℂ)(s:Fin N→Fin N→ℂ)(i:Fin N):ℂ:=
  (k:ℂ)*u i+∑j:Fin N,s i j

def actualUpperUnwrappedBetheRow(k:ℕ)(η:ℂ)(v:Fin N→ℂ)(s:Fin N→Fin N→ℂ)(j:Fin N):ℂ:=
  η+((k:ℂ)*v j+∑i:Fin N,s i j)

theorem actual_lower_unwrapped_bethe_row_exponential
    (u:Fin N→ℂ)(s:Fin N→Fin N→ℂ)
    (U:∀i,Complex.exp (u i)=lowerTuple z i)
    (E:∀i j,Complex.exp (s i j)=matter Y (upperTuple z j/lowerTuple z i))
    (i:Fin N):
    Complex.exp (actualLowerUnwrappedBetheRow k u s i)=actualLowerCartanRow k Y z i:=by
  unfold actualLowerUnwrappedBetheRow actualLowerCartanRow lowRow
  rw [Complex.exp_add,Complex.exp_natCast_mul,U i,Complex.exp_sum]
  simp_rw [E]

theorem actual_upper_unwrapped_bethe_row_exponential
    (v:Fin N→ℂ)(s:Fin N→Fin N→ℂ)
    (V:∀j,Complex.exp (v j)=upperTuple z j)
    (E:∀i j,Complex.exp (s i j)=matter Y (upperTuple z j/lowerTuple z i))
    (T:Complex.exp η=τ)(j:Fin N):
    Complex.exp (actualUpperUnwrappedBetheRow k η v s j)=actualUpperCartanRow k τ Y z j:=by
  unfold actualUpperUnwrappedBetheRow actualUpperCartanRow highRow
  rw [Complex.exp_add,Complex.exp_add,Complex.exp_natCast_mul,V j,T,Complex.exp_sum]
  simp_rw [E]

theorem actual_unwrapped_bethe_rows_global_difference(u v:Fin N→ℂ)(s:Fin N→Fin N→ℂ):
    (∑j,actualUpperUnwrappedBetheRow k η v s j)-(∑i,actualLowerUnwrappedBetheRow k u s i)=
      (N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v:=by
  unfold actualUpperUnwrappedBetheRow actualLowerUnwrappedBetheRow actualRelativeUnwrappedLog
  simp only [sum_add_distrib, sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←mul_sum,←mul_sum]
  have E:(∑j:Fin N,∑i:Fin N,s i j)=∑i:Fin N,∑j:Fin N,s i j:=sum_comm
  rw [E]
  ring

theorem actual_bethe_integer_node_difference
    (u v:Fin N→ℂ)(s:Fin N→Fin N→ℂ)
    (nLower nUpper:Fin N→ℤ)
    (L:∀i,actualLowerUnwrappedBetheRow k u s i=(nLower i:ℂ)*(2*(Real.pi:ℂ)*I))
    (U:∀j,actualUpperUnwrappedBetheRow k η v s j=(nUpper j:ℂ)*(2*(Real.pi:ℂ)*I)):
    (N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v=
      (((∑j:Fin N,nUpper j)-(∑i:Fin N,nLower i):ℤ):ℂ)*(2*(Real.pi:ℂ)*I):=by
  rw [←actual_unwrapped_bethe_rows_global_difference (k:=k) (η:=η) u v s]
  simp_rw [L,U,←sum_mul]
  push_cast
  ring

theorem actual_log_bethe_integers_exist
    (S:solutions k τ Y (lowerTuple z) (upperTuple z))
    (u v:Fin N→ℂ)(s:Fin N→Fin N→ℂ)
    (U:∀i,Complex.exp (u i)=lowerTuple z i)(V:∀j,Complex.exp (v j)=upperTuple z j)
    (E:∀i j,Complex.exp (s i j)=matter Y (upperTuple z j/lowerTuple z i))
    (T:Complex.exp η=τ):
    ∃nLower nUpper:Fin N→ℤ,
      (∀i,actualLowerUnwrappedBetheRow k u s i=(nLower i:ℂ)*(2*(Real.pi:ℂ)*I))∧
      (∀j,actualUpperUnwrappedBetheRow k η v s j=(nUpper j:ℂ)*(2*(Real.pi:ℂ)*I))∧
      (N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v=
        (((∑j:Fin N,nUpper j)-(∑i:Fin N,nLower i):ℤ):ℂ)*(2*(Real.pi:ℂ)*I):=by
  have A(i:Fin N):∃m:ℤ,actualLowerUnwrappedBetheRow k u s i=(m:ℂ)*(2*(Real.pi:ℂ)*I):=by
    apply Complex.exp_eq_one_iff.mp
    rw [actual_lower_unwrapped_bethe_row_exponential u s U E i]
    exact S.1 i
  have B(j:Fin N):∃m:ℤ,actualUpperUnwrappedBetheRow k η v s j=(m:ℂ)*(2*(Real.pi:ℂ)*I):=by
    apply Complex.exp_eq_one_iff.mp
    rw [actual_upper_unwrapped_bethe_row_exponential v s V E T j]
    exact S.2 j
  choose nLower NL using A
  choose nUpper NU using B
  exact ⟨nLower,nUpper,NL,NU,actual_bethe_integer_node_difference u v s nLower nUpper NL NU⟩

theorem actual_equal_node_bethe_integer_sums_det_neutral(hk:0<k)
    (u v:Fin N→ℂ)(s:Fin N→Fin N→ℂ)
    (U:∀i,Complex.exp (u i)=lowerTuple z i)(V:∀j,Complex.exp (v j)=upperTuple z j)
    (nLower nUpper:Fin N→ℤ)
    (L:∀i,actualLowerUnwrappedBetheRow k u s i=(nLower i:ℂ)*(2*(Real.pi:ℂ)*I))
    (H:∀j,actualUpperUnwrappedBetheRow k η v s j=(nUpper j:ℂ)*(2*(Real.pi:ℂ)*I))
    (E:∑j:Fin N,nUpper j=∑i:Fin N,nLower i):
    actualRootNormalizedDet (Complex.exp (η/k)) z=1:=by
  have W:=actual_bethe_integer_node_difference (k:=k) (η:=η) u v s nLower nUpper L H
  rw [E,sub_self] at W
  rw [actual_relative_cartan_log_winding_label hk u v U V W]
  simp

#print axioms actual_log_bethe_integers_exist
#print axioms actual_equal_node_bethe_integer_sums_det_neutral
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
