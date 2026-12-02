-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Ndugueo.Config

/-!
# The defect, attempted — and the compile errors it meets

**This file asserts that code does NOT compile.** Building it *is* running it:
each `#guard_msgs` pins the exact message an author gets when they try to write
the old defect on the new API. If someone widens `Setting` with a defaulting
constructor, or adds a fallback argument to `required`, these blocks stop
matching and the build breaks here.

That matters more than it sounds. **A good error message is most of the value of
this work**, because the next author meets the message rather than the design
document. `Ndugueo/Config.lean`'s reasoning is only read by someone who already
knows to look; the compile error is read by everyone who tries.

The standard this follows is the runtime package's own negative example,
which pins the leak-a-secret errors the same way.

## The gate must be seen to fail

The project's rule: *"A check you have never seen fail is not yet a check — break
it on
purpose once."* This one was broken on purpose during development, twice:

1. With the `#guard_msgs` expectations left blank, the build failed with the
   actual messages printed — which is how the text below was obtained rather
   than guessed.
2. With a `| defaulted (key fallback : String)` constructor temporarily added to
   `Setting`, §1 **compiled**, so the `#guard_msgs` block reported an
   unexpected success and the build broke. That is the mutation this file is
   for, and it was observed killing it.
-/

namespace Ndugueo
namespace ConfigNegative

/-! ## 1. The defect itself: a fallback for a setting the process cannot know

a real site's base-URL configuration, transcribed. There is no constructor to put the
fallback in, so the author does not get a subtly-wrong server — they get this,
at the line they wrote it on. -/

/--
error: Unknown constant `Ndugueo.Setting.defaulted`
-/
#guard_msgs in
#check (Setting.defaulted "RL_BASE_URL" "http://localhost:8200" : Setting)

/-! ## 2. A fallback smuggled in as an extra argument to `required`

The second thing an author tries once §1 fails: keep the constructor and add the
string anyway. `required` takes `key`, `what` and `remedy` — and `remedy` is
prose for a human, not a value the reader ever returns. Supplying a fourth
positional argument is a function-application error. -/

/--
error: Function expected at
  required (Source.ofList []) "RL_BASE_URL" "the public origin" "the origin a browser reaches this server at"
but this term has type
  Validated String

Note: Expected a function because this term is being applied to the argument
  "http://localhost:8200"
-/
#guard_msgs in
#check (required (Source.ofList []) "RL_BASE_URL" "the public origin"
          "the origin a browser reaches this server at" "http://localhost:8200")

/-! ## 3. `derived` cannot be written without a reason

The escape hatch has a price, and the price is the thing that makes it
reviewable. Omitting the reason is a compile error rather than a shorter call —
the same discipline `Tls.Policy.insecure` and `Transport.plaintext` enforce. -/

/--
error: Type mismatch
  Setting.derived "RL_SESSION_KEY" "the session signing key"
has type
  String → Setting
but is expected to have type
  Setting
-/
#guard_msgs in
#check (Setting.derived "RL_SESSION_KEY" "the session signing key" : Setting)

end ConfigNegative
end Ndugueo
