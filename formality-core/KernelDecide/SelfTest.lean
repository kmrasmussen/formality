-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import KernelDecide
meta import KernelDecide

/-! `kernel_decide`'s self-test: it proves what is true, and a false
proposition is the kernel's error — pinned, so a change that reintroduced an
elaborator-side diagnosis (a different message) fails the build. -/

example : 2 + 2 = 4 := by kernel_decide

example : "abc".toList.length = 3 := by kernel_decide

/--
error: `kernel_decide`: the kernel did not reduce the proposition to `true`
  2 + 2 = 5
(it is false, or not decidable by reduction; no elaborator-side diagnosis is attempted)
  (kernel) application type mismatch
    id (Eq.refl true)
  argument has type
    true = true
  but function has type
    decide (2 + 2 = 5) = true → decide (2 + 2 = 5) = true
-/
#guard_msgs in
example : 2 + 2 = 5 := by kernel_decide

/--
error: `kernel_decide`: the goal must be closed
  n = n
-/
#guard_msgs in
example (n : Nat) : n = n := by kernel_decide
