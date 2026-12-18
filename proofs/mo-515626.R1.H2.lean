import OMAReductions.R_mo_515626_R1

open PowerSeries

-- Step mo-515626.R1.H2: multiplication by the geometric series 1/(1-X) takes partial sums.
-- Credit: @mihaisolomon

theorem OMA.solution : OMA.R_mo_515626_R1.H2 := by
  intro F n
  simp only [PowerSeries.coeff_mul, invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
    Nat.choose_zero_right, Nat.cast_one, mul_one]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => PowerSeries.coeff i F) n
