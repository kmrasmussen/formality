-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc3986.Resolve
public import Rfc3986.Normalize
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Rfc3986.Normalize

/-!
# `Rfc3986.Examples` — §5.4, every reference resolution example a kernel-checked theorem

> Within a representation with a well defined base URI of
>
>    http://a/b/c/d;p?q
>
> a relative reference is transformed to its target URI as follows. (§5.4)

The 23 normal examples (§5.4.1) and the 19 abnormal ones (§5.4.2), each a
theorem `resolveString? base "R" = some "T"`: the base parsed as an
`AbsoluteUri`, the reference as a `UriReference`, resolved by the §5.2
transcription, recomposed by §5.3 — all of it evaluated by the kernel
(`decide +kernel`; no `native_decide`, so no compiled code is trusted). The
last abnormal example has two answers in the RFC; ours is the strict one
(`"http:g" = "http:g" ; for strict parsers`).

The two worked traces of §5.2.4 are theorems too (`trace_1`, `trace_2`),
and so are §6.2.2's normalization examples (`normalize_6_2_2_a`, `normalize_6_2_2_b`,
`normalize_6_2_2_1`), and §3's two URIs read component by component
(`components_3_foo`, `components_3_urn`).
-/

public section

namespace Rfc3986.Examples

/-- The base URI of §5.4. -/
def base : String := "http://a/b/c/d;p?q"

set_option maxRecDepth 100000

/-! ## §5.4.1 Normal Examples -/

/-- §5.4.1: `"g:h" = "g:h"` -/
theorem normal_01 : resolveString? base "g:h" = some "g:h" := by decide +kernel

/-- §5.4.1: `"g" = "http://a/b/c/g"` -/
theorem normal_02 : resolveString? base "g" = some "http://a/b/c/g" := by decide +kernel

/-- §5.4.1: `"./g" = "http://a/b/c/g"` -/
theorem normal_03 : resolveString? base "./g" = some "http://a/b/c/g" := by decide +kernel

/-- §5.4.1: `"g/" = "http://a/b/c/g/"` -/
theorem normal_04 : resolveString? base "g/" = some "http://a/b/c/g/" := by decide +kernel

/-- §5.4.1: `"/g" = "http://a/g"` -/
theorem normal_05 : resolveString? base "/g" = some "http://a/g" := by decide +kernel

/-- §5.4.1: `"//g" = "http://g"` -/
theorem normal_06 : resolveString? base "//g" = some "http://g" := by decide +kernel

/-- §5.4.1: `"?y" = "http://a/b/c/d;p?y"` -/
theorem normal_07 : resolveString? base "?y" = some "http://a/b/c/d;p?y" := by decide +kernel

/-- §5.4.1: `"g?y" = "http://a/b/c/g?y"` -/
theorem normal_08 : resolveString? base "g?y" = some "http://a/b/c/g?y" := by decide +kernel

/-- §5.4.1: `"#s" = "http://a/b/c/d;p?q#s"` -/
theorem normal_09 : resolveString? base "#s" = some "http://a/b/c/d;p?q#s" := by decide +kernel

/-- §5.4.1: `"g#s" = "http://a/b/c/g#s"` -/
theorem normal_10 : resolveString? base "g#s" = some "http://a/b/c/g#s" := by decide +kernel

/-- §5.4.1: `"g?y#s" = "http://a/b/c/g?y#s"` -/
theorem normal_11 : resolveString? base "g?y#s" = some "http://a/b/c/g?y#s" := by decide +kernel

/-- §5.4.1: `";x" = "http://a/b/c/;x"` -/
theorem normal_12 : resolveString? base ";x" = some "http://a/b/c/;x" := by decide +kernel

/-- §5.4.1: `"g;x" = "http://a/b/c/g;x"` -/
theorem normal_13 : resolveString? base "g;x" = some "http://a/b/c/g;x" := by decide +kernel

/-- §5.4.1: `"g;x?y#s" = "http://a/b/c/g;x?y#s"` -/
theorem normal_14 : resolveString? base "g;x?y#s" = some "http://a/b/c/g;x?y#s" := by decide +kernel

/-- §5.4.1: `"" = "http://a/b/c/d;p?q"` -/
theorem normal_15 : resolveString? base "" = some "http://a/b/c/d;p?q" := by decide +kernel

/-- §5.4.1: `"." = "http://a/b/c/"` -/
theorem normal_16 : resolveString? base "." = some "http://a/b/c/" := by decide +kernel

/-- §5.4.1: `"./" = "http://a/b/c/"` -/
theorem normal_17 : resolveString? base "./" = some "http://a/b/c/" := by decide +kernel

/-- §5.4.1: `".." = "http://a/b/"` -/
theorem normal_18 : resolveString? base ".." = some "http://a/b/" := by decide +kernel

/-- §5.4.1: `"../" = "http://a/b/"` -/
theorem normal_19 : resolveString? base "../" = some "http://a/b/" := by decide +kernel

/-- §5.4.1: `"../g" = "http://a/b/g"` -/
theorem normal_20 : resolveString? base "../g" = some "http://a/b/g" := by decide +kernel

/-- §5.4.1: `"../.." = "http://a/"` -/
theorem normal_21 : resolveString? base "../.." = some "http://a/" := by decide +kernel

/-- §5.4.1: `"../../" = "http://a/"` -/
theorem normal_22 : resolveString? base "../../" = some "http://a/" := by decide +kernel

/-- §5.4.1: `"../../g" = "http://a/g"` -/
theorem normal_23 : resolveString? base "../../g" = some "http://a/g" := by decide +kernel

/-! ## §5.4.2 Abnormal Examples -/

/-- §5.4.2: `"../../../g" = "http://a/g"` -/
theorem abnormal_01 : resolveString? base "../../../g" = some "http://a/g" := by decide +kernel

/-- §5.4.2: `"../../../../g" = "http://a/g"` -/
theorem abnormal_02 : resolveString? base "../../../../g" = some "http://a/g" := by decide +kernel

/-- §5.4.2: `"/./g" = "http://a/g"` -/
theorem abnormal_03 : resolveString? base "/./g" = some "http://a/g" := by decide +kernel

/-- §5.4.2: `"/../g" = "http://a/g"` -/
theorem abnormal_04 : resolveString? base "/../g" = some "http://a/g" := by decide +kernel

/-- §5.4.2: `"g." = "http://a/b/c/g."` -/
theorem abnormal_05 : resolveString? base "g." = some "http://a/b/c/g." := by decide +kernel

/-- §5.4.2: `".g" = "http://a/b/c/.g"` -/
theorem abnormal_06 : resolveString? base ".g" = some "http://a/b/c/.g" := by decide +kernel

/-- §5.4.2: `"g.." = "http://a/b/c/g.."` -/
theorem abnormal_07 : resolveString? base "g.." = some "http://a/b/c/g.." := by decide +kernel

/-- §5.4.2: `"..g" = "http://a/b/c/..g"` -/
theorem abnormal_08 : resolveString? base "..g" = some "http://a/b/c/..g" := by decide +kernel

/-- §5.4.2: `"./../g" = "http://a/b/g"` -/
theorem abnormal_09 : resolveString? base "./../g" = some "http://a/b/g" := by decide +kernel

/-- §5.4.2: `"./g/." = "http://a/b/c/g/"` -/
theorem abnormal_10 : resolveString? base "./g/." = some "http://a/b/c/g/" := by decide +kernel

/-- §5.4.2: `"g/./h" = "http://a/b/c/g/h"` -/
theorem abnormal_11 : resolveString? base "g/./h" = some "http://a/b/c/g/h" := by decide +kernel

/-- §5.4.2: `"g/../h" = "http://a/b/c/h"` -/
theorem abnormal_12 : resolveString? base "g/../h" = some "http://a/b/c/h" := by decide +kernel

/-- §5.4.2: `"g;x=1/./y" = "http://a/b/c/g;x=1/y"` -/
theorem abnormal_13 : resolveString? base "g;x=1/./y" = some "http://a/b/c/g;x=1/y" := by decide +kernel

/-- §5.4.2: `"g;x=1/../y" = "http://a/b/c/y"` -/
theorem abnormal_14 : resolveString? base "g;x=1/../y" = some "http://a/b/c/y" := by decide +kernel

/-- §5.4.2: `"g?y/./x" = "http://a/b/c/g?y/./x"` -/
theorem abnormal_15 : resolveString? base "g?y/./x" = some "http://a/b/c/g?y/./x" := by decide +kernel

/-- §5.4.2: `"g?y/../x" = "http://a/b/c/g?y/../x"` -/
theorem abnormal_16 : resolveString? base "g?y/../x" = some "http://a/b/c/g?y/../x" := by decide +kernel

/-- §5.4.2: `"g#s/./x" = "http://a/b/c/g#s/./x"` -/
theorem abnormal_17 : resolveString? base "g#s/./x" = some "http://a/b/c/g#s/./x" := by decide +kernel

/-- §5.4.2: `"g#s/../x" = "http://a/b/c/g#s/../x"` -/
theorem abnormal_18 : resolveString? base "g#s/../x" = some "http://a/b/c/g#s/../x" := by decide +kernel

/-- §5.4.2: `"http:g" = "http:g"` -/
theorem abnormal_19 : resolveString? base "http:g" = some "http:g" := by decide +kernel

/-! ## §5.2.4's two traces -/

/-- §5.2.4, the first trace: `/a/b/c/./../../g` → `/a/g`. -/
theorem trace_1 : removeDotSegments "/a/b/c/./../../g".toList = "/a/g".toList := by decide +kernel

/-- §5.2.4, the second trace: `mid/content=5/../6` → `mid/6`. -/
theorem trace_2 : removeDotSegments "mid/content=5/../6".toList = "mid/6".toList := by decide +kernel

/-! ## §6.2.2's examples of normalization -/

/-- §6.2.2: *"an application using this approach could reasonably consider
the following two URIs equivalent: example://a/b/c/%7Bfoo%7D
eXAMPLE://a/./b/../b/%63/%7bfoo%7d"* — the first is already normal… -/
theorem normalize_6_2_2_a :
    normalizeString? "example://a/b/c/%7Bfoo%7D" = some "example://a/b/c/%7Bfoo%7D" := by decide +kernel

/-- …and the second normalizes to it (scheme case, `.`/`..`, `%63` is `'c'`,
`%7b`/`%7d` upper-cased). -/
theorem normalize_6_2_2_b :
    normalizeString? "eXAMPLE://a/./b/../b/%63/%7bfoo%7d" = some "example://a/b/c/%7Bfoo%7D" := by
  decide +kernel

/-- §6.2.2.1: *"the URI <HTTP://www.EXAMPLE.com/> is equivalent to
<http://www.example.com/>"*. -/
theorem normalize_6_2_2_1 :
    normalizeString? "HTTP://www.EXAMPLE.com/" = some "http://www.example.com/" := by decide +kernel

/-! ## The `/.` guard (U2): the farm's minimised repros

An authority-less path that §5.2 or §6.2.2 makes `//`-initial is written
with a `/.` prefix (`Rfc3986.Resolve`, "The `/.` guard"); until 2026-11-17
each of these was `none`. -/

/-- `a:/.//` is already its normal form: removing its `.` would give `a://`,
an empty authority. -/
theorem normalize_dot_guard : normalizeString? "a:/.//" = some "a:/.//" := by decide +kernel
/-- `a:/..//`: `..` at the root is removed, the guard restores `/.` (uriparser
answers `a://`, a different URI — the farm's R12). -/
theorem normalize_dotdot_guard : normalizeString? "a:/..//" = some "a:/.//" := by decide +kernel
/-- Base `p:`, reference `.///`. -/
theorem resolve_dot_guard : resolveString? "p:" ".///" = some "p:/.//" := by decide +kernel
/-- The RFC-silent case of the module header: `s:/a/b` + `..//c`. -/
theorem resolve_dot_guard_c : resolveString? "s:/a/b" "..//c" = some "s:/.//c" := by decide +kernel
/-- With an authority the guard never fires: `//` stays a path. -/
theorem resolve_authority_unguarded : resolveString? "s://h/a/b" "..//c" = some "s://h//c" := by
  decide +kernel

/-- The default port of `"http"`, as RFC 9110 §4.2.1 gives it — for §6.2.3's example
only; this package names no scheme. -/
def httpDefault (scheme : String) : Option Nat := if scheme = "http" then some 80 else none

/-- §6.2.3: *"the following four URIs are equivalent: http://example.com
http://example.com/ http://example.com:/ http://example.com:80/"*, and
*"the second URI above is the normal form for the "http" scheme"*. -/
theorem normalize_6_2_3 :
    [normalizeSchemeString? httpDefault "http://example.com",
     normalizeSchemeString? httpDefault "http://example.com/",
     normalizeSchemeString? httpDefault "http://example.com:/",
     normalizeSchemeString? httpDefault "http://example.com:80/"] =
    List.replicate 4 (some "http://example.com/") := by decide +kernel

/-! ## §3's two examples, component by component

The quantified laws (`UriReference.toString_accessors`,
`UriReference.accessors_unique`) say the accessors are the string's one valid
reading; these say which reading that is for the RFC's own pictures. -/

/-- The five accessors of a reference, with the authority's host and port. -/
def accessorsOf (s : String) :
    Option (Option String × Option (String × Option String) × String × Option String × Option String) :=
  (UriReference.parse? s).map fun u =>
    (u.scheme, u.authority.map (fun a => (a.host, a.port)), u.path, u.query, u.fragment)

/-- §3: *"foo://example.com:8042/over/there?name=ferret#nose"* — scheme
`"foo"`, authority `"example.com:8042"`, path `"/over/there"`, query
`"name=ferret"`, fragment `"nose"`. -/
theorem components_3_foo :
    accessorsOf "foo://example.com:8042/over/there?name=ferret#nose"
      = some (some "foo", some ("example.com", some "8042"), "/over/there", some "name=ferret", some "nose") := by
  decide +kernel

/-- §3: *"urn:example:animal:ferret:nose"* — scheme `"urn"`, no authority, the
rest a path. -/
theorem components_3_urn :
    accessorsOf "urn:example:animal:ferret:nose"
      = some (some "urn", none, "example:animal:ferret:nose", none, none) := by decide +kernel

/-- A URI's scheme accessor: *"http"*. -/
theorem uri_scheme_http : (Uri.parse? "http://h/").map (·.scheme) = some "http" := by decide +kernel

end Rfc3986.Examples
