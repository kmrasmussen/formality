-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Config
public import Spec
import KernelDecide
public meta import KernelDecide
import all Ndugueo.Config
import all Ndugueo.Diagnostics
import all Ndugueo.Error
import all Ndugueo.OpenApi
import all Ndugueo.Origin
import all Ndugueo.Reads
import all Ndugueo.Ready
import all Ndugueo.Route
import all Ndugueo.Schema
import all Ndugueo.SecurityHeaders
import all Ndugueo.Stream
import all Init.Prelude
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic
import all Init.Data.List.SplitOn.Basic
import all Init.Data.ToString.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString

public section
@[expose] section

/-!
# What is proved about the configuration layer, and what is NOT

The central claim of `Ndugueo.Config` is **made-unrepresentable**: `Setting` has
no constructor carrying a fallback value, so `getEnvOr KEY fallback` has no
counterpart on this API. There is no theorem for that, and there should not be —
a theorem would quantify over `Setting` values, and the guarantee is that a
certain `Setting` value *cannot be written*. The type is what makes the property
vacuity-proof, so the type is where the guarantee lives. `ReadyTheory` records
the same reasoning about `Ready` and it is the reasoning that decides which half
of this file is code and which half is prose.

What is left over is what this file proves: the properties where a plausible
implementation could get it wrong **while still typechecking**. Three survived
that question. One candidate did not, and is recorded in `§ The theorem not
written`, because a rejected theorem is as much a finding as an accepted one.
-/

namespace Ndugueo
namespace ConfigTheory

open Formality

/-! ## 1. A missing required setting yields no value

### Why this needs a `Spec` and not just a theorem

The mistake available here is not exotic. It is the one the module was built to
remove, written at the layer where it is still freely writable: *"it is missing,
so use this."* That implementation typechecks, passes any test that sets the
variable, and fails only in the deployment that does not — which is exactly the
history in `Config.lean`'s table.

The project's rule of thumb applies directly: *if you cannot write down an
implementation your property rejects, your property is not yet saying
anything.* Here it can be written in one line, so the `Spec`'s required
`counter` field is cheap and load-bearing. -/

/-- What a reader does with an absent setting: `none` means refuse, `some v`
means proceed with this value.

Stated over `Option String → Option String` rather than over `Validated`
because a counterexample must be **writable** to be a counterexample. Phrasing
the decision over the payload keeps it honest: this is exactly the function
someone reintroducing a default would write. -/
abbrev ReadDecision := Option String → Option String

/-- **The rule: an absent setting must not produce a value.**

Quantified over nothing, because there is only one way to be absent — but the
point is the `.none` case, and the rule states it rather than leaving it to be
read off an implementation. -/
def RefusesWhenAbsent (d : ReadDecision) : Prop :=
  d Option.none = Option.none

/-- The real decision, and what `Ndugueo.required` implements: a value only
when one was supplied. -/
def realRead : ReadDecision
  | some v => some v
  | Option.none => Option.none

theorem realRead_refuses : RefusesWhenAbsent realRead := rfl

/-- **The plausible wrong implementation, and it is the actual history.**

This is `getEnvOr "RL_BASE_URL" "http://localhost:8200"` with the fallback
partially applied. It is not a strawman — it is what three files in this tree
did, line for line, and what every mainstream configuration library offers as
its primary API.

The fallback chosen is the literal string one site used for its base URL,
so the counterexample names the defect rather than gesturing at its shape. -/
def defaultedRead (fallback : String) : ReadDecision
  | some v => some v
  | Option.none => some fallback

/-- **The negative half.** -/
theorem defaultedRead_violates :
    ¬ RefusesWhenAbsent (defaultedRead "http://localhost:8200") := by
  intro h
  simp [RefusesWhenAbsent, defaultedRead] at h

/-- **The spec, bundled.** `Formality.Spec` requires the rejected
implementation as a field, so this cannot be written without exhibiting one. -/
def readSpec : Spec ReadDecision :=
  { prop := RefusesWhenAbsent
  , impl := realRead
  , satisfies := realRead_refuses
  , counter := defaultedRead "http://localhost:8200"
  , rejects := defaultedRead_violates }

/-- The two decisions agree wherever the distinction does not arise, so
`readSpec` isolates the real difference rather than reflecting two functions
that differ everywhere. Without this, a `counter` of `fun _ => some "x"` would
satisfy the structure while saying nothing about the supplied path. -/
theorem read_agrees_when_supplied (v : String) :
    realRead (some v) = defaultedRead "http://localhost:8200" (some v) := rfl

/-! ## 2. An empty value is missing, not present

The rule that `RL_BASE_URL=""` counts as absent rather than as the empty string.
It has teeth for a specific reason: `""` is what an operator exports to "clear"
a variable, and the permissive reading produces `"" ++ "/callback"` — a
redirect URI of `/callback` with no origin, which fails at the provider rather
than at boot. -/

/-! ### The general rule, then the cases

The cases below were `native_decide` until 2026-11-15: each
evaluated `required` on a literal with the compiler, so it rested on
`Lean.ofReduceBool` and the independent kernel checkers (con-leche, con-ron)
declined it. They are now **corollaries of quantified theorems** read off
`required`'s definition — absent, blank, present. `absent_is_missing` rests on
the kernel alone; the blank and present cases still need one fact about core's
`trimAscii` on literals, isolated in `trimAscii_literals` with the reason. The quantified forms are the stronger
statements: they hold for every source, key and description, which is what a
reader of `required` actually relies on. -/

/-- **An absent key is missing**, for every source, key, description and remedy:
nothing about the rest of the call can turn `none` into a value. This is the
`RefusesWhenAbsent` rule of §1, stated of the real reader rather than of its
`ReadDecision` abstraction. -/
theorem required_of_absent (src : Source) (key what remedy : String)
    (h : src key = none) :
    required src key what remedy = .errors [.missing key what remedy] := by
  simp [required, h]

/-- **A blank value is missing**: any supplied value whose ASCII trim is empty
is refused exactly as an absent one is — the same error, so an operator cannot
tell `K=""` from an unset `K`, and neither can any code downstream. -/
theorem required_of_blank (src : Source) (key what remedy v : String)
    (h : src key = some v) (hb : v.trimAscii.toString.isEmpty = true) :
    required src key what remedy = .errors [.missing key what remedy] := by
  unfold required; rw [h]; simp only [hb, ↓reduceIte]

/-- **A non-blank value is read, trimmed.** The dual of the two above, so they
are not a reader that refuses everything. -/
theorem required_of_present (src : Source) (key what remedy v : String)
    (h : src key = some v) (hb : v.trimAscii.toString.isEmpty = false) :
    required src key what remedy = .ok v.trimAscii.toString := by
  unfold required; rw [h]; simp only [hb, Bool.false_eq_true, ↓reduceIte]

/-- `Source.ofList` finds the first binding of a key — the lookup the cases
below are stated over. -/
theorem Source.ofList_nil (k : String) : Source.ofList [] k = none := rfl

theorem Source.ofList_cons_self (k v : String) (kvs : List (String × String)) :
    Source.ofList ((k, v) :: kvs) k = some v := by
  simp [Source.ofList]

/-- **The one fact in this file that rests on the compiler**, and why.

`required` trims with core's `String.trimAscii`, which is well-founded
recursion over `String.Slice.Pos` (`Slice.Pos.skipWhile`, `termination_by
pos`). The kernel does not unfold that recursion, so neither `decide` nor
`kernel_decide` evaluates it on a literal (tried 2026-11-15: both stuck at
`utf8ByteSize.beq 0`), and the toolchain states **no lemma about
`trimAscii` at all** (grepped: no theorem in `Init/` or `Std/` mentions it),
so it cannot be computed by rewriting either. Unfolding `skipWhile` by its
equation lemma stalls one step later in `dropEndWhile`.

So the three literal facts are gathered into this one lemma — one
`Lean.ofReduceBool` instead of the four this section had — and every theorem
below is a corollary of a **quantified, kernel-checked** rule
(`required_of_blank`, `required_of_present`) applied to it. The obstacle is
upstream: a `trimAscii` specification in core (or a structurally recursive
`skipWhile`) would make this `kernel_decide`. -/
theorem trimAscii_literals :
    "".trimAscii.toString.isEmpty = true
    ∧ "   ".trimAscii.toString.isEmpty = true
    ∧ "http://example.com".trimAscii.toString = "http://example.com" := by
  native_decide

theorem empty_is_missing :
    required (Source.ofList [("K", "")]) "K" "the base URL" "an origin"
      = .errors [.missing "K" "the base URL" "an origin"] :=
  required_of_blank _ _ _ _ "" (Source.ofList_cons_self ..) trimAscii_literals.1

theorem whitespace_is_missing :
    required (Source.ofList [("K", "   ")]) "K" "the base URL" "an origin"
      = .errors [.missing "K" "the base URL" "an origin"] :=
  required_of_blank _ _ _ _ "   " (Source.ofList_cons_self ..) trimAscii_literals.2.1

theorem absent_is_missing :
    required (Source.ofList []) "K" "the base URL" "an origin"
      = .errors [.missing "K" "the base URL" "an origin"] :=
  required_of_absent _ _ _ _ (Source.ofList_nil _)

/-- And a real value survives, so the three above are not a reader that refuses
everything. A gate that cannot pass is as useless as one that cannot fail. -/
theorem supplied_value_is_read :
    required (Source.ofList [("K", "http://example.com")]) "K" "the base URL" ""
      = .ok "http://example.com" := by
  have ht := trimAscii_literals.2.2
  rw [required_of_present _ _ _ _ "http://example.com" (Source.ofList_cons_self ..)
    (by rw [ht]; kernel_decide), ht]

/-! ## 3. Errors accumulate — no problem is dropped

This is the property that turns three restarts into one, and it is the one a
`Monad` instance would silently break. -/

theorem seq_accumulates (e1 e2 : List ConfigError) (f : Validated (α → β))
    (a : Validated α) (hf : f = .errors e1) (ha : a = .errors e2) :
    Validated.seq f a = .errors (e1 ++ e2) := by
  subst hf; subst ha; rfl

/-- Success is only reachable when every part succeeded, so `.ok` genuinely
means "nothing was wrong" rather than "nothing was checked". -/
theorem seq_ok_iff_both_ok (f : Validated (α → β)) (a : Validated α) (v : β) :
    Validated.seq f a = .ok v → ∃ g w, f = .ok g ∧ a = .ok w := by
  cases f <;> cases a <;> intro h <;> simp_all [Validated.seq]

/-- **Two missing settings are reported together.** The concrete case behind
the accumulation rule: an operator who has supplied neither learns both in one
boot. Without this, `seq_accumulates` is a fact about a helper and this is the
fact about the reader. -/
theorem two_missing_reported_together :
    (Validated.seq
      (Validated.map (fun a b => (a, b)) (required (Source.ofList []) "A" "the first" ""))
      (required (Source.ofList []) "B" "the second" ""))
    = .errors [.missing "A" "the first" "", .missing "B" "the second" ""] := by
  rw [required_of_absent _ _ _ _ (Source.ofList_nil _),
    required_of_absent _ _ _ _ (Source.ofList_nil _)]
  rfl

/-! ## 4. The refusal says what to do

`StartupError.message` already carries the remedy — `ReadyTheory` pins that. What
this adds is that the *configuration* remedy names the rule, because an operator
meeting "required, but not set" for the first time needs to know that supplying
it is the only option and that no default is coming. -/

/-- The rendered error contains the key, so an operator can grep their
deployment for it. Stated over `render` rather than over the `IO` action,
because `IO` results are not terms a theorem can inspect — the same friction
`ReadyTheory §1` hit and resolved the same way. -/
theorem render_contains_key :
    (ConfigError.render (.missing "RL_BASE_URL" "this site's public origin" ""))
      = "  RL_BASE_URL: required, but not set\n      it is: this site's public origin" := by
  kernel_decide

/-- And the remedy appears when there is one. The `""` case above and this one
together say the field is used rather than carried. -/
theorem render_includes_remedy :
    (ConfigError.render (.missing "RL_BASE_URL" "this site's public origin"
        "the origin a browser reaches this server at"))
      = "  RL_BASE_URL: required, but not set\n      it is: this site's public origin\n      set it to: the origin a browser reaches this server at" := by
  kernel_decide

/-! ## § The theorem not written

**"No `Setting` carries a fallback."**

It was the obvious theorem to write and it cannot be written usefully. To state
it one would quantify over `Setting` and assert that no constructor has a
fallback field — but that is a statement about the *inductive declaration*, not
about any term, and Lean has no way to say it inside the logic. Anything
statable would be a tautology over the constructors that exist: `∀ s : Setting,
s = .required .. ∨ s = .derived ..` is true, `rfl`-adjacent, and would remain
true the moment someone added a third constructor **with** a fallback, because
the theorem would simply be updated along with the `cases`.

That is the vacuity trap the project warns about — a check that cannot fail.
The
honest treatment is that this guarantee is carried by the declaration itself and
by `ndugueo/test/ConfigNegative.lean`, which pins the **compile error** an author
meets when they try to write the defect. A compile error that has been observed
failing is worth more here than a theorem that cannot.

TheoDD-comment-required: made unrepresentable — `Setting` has no constructor
  with a fallback argument, so the defect has no inhabitant. Not covered by a
  theorem, deliberately: the property is about which constructors exist, which
  is not statable over terms, and the theorem one *can* state would survive the
  regression it is supposed to prevent. Covered instead by the declaration and
  by the pinned compile error in `test/ConfigNegative.lean`.

## What a plausible mistake would still get past

Stated plainly, because a module that reads as closing the class would be worse
than the code it replaced.

1. **A supplied value that is wrong.** `RL_BASE_URL=http://wrong-host:1234`
   passes every property here. Nothing in this process can check a claim about
   how a browser reaches it. This is the honest limit and the module docstring
   states it.
2. **A setting nobody declared.** The layer forces every *declared* setting to
   be supplied. It cannot know about one the author never wrote down — the same
   residue `Ready` has, where the gate is mandatory and its contents are not.
3. **`derived` used as a default.** The constructor exists, it takes a reason
   string, and nothing checks that the reason is honest. An author who writes
   `derived "RL_BASE_URL" ... "it is usually localhost"` has reintroduced the
   defect with extra steps. What stops it is that the reason is greppable and
   the claim is visible at review, which is a social control and is named as one
   rather than dressed up as a type-level guarantee.
-/

#print axioms realRead_refuses
#print axioms defaultedRead_violates
#print axioms read_agrees_when_supplied
#print axioms empty_is_missing
#print axioms whitespace_is_missing
#print axioms absent_is_missing
#print axioms supplied_value_is_read
#print axioms seq_accumulates
#print axioms seq_ok_iff_both_ok
#print axioms two_missing_reported_together
#print axioms render_contains_key
#print axioms render_includes_remedy

end ConfigTheory
end Ndugueo
