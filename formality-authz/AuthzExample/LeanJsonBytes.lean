-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz
public import Rfc8259.LeanPrint
public import Oauth.LeanJsonBytes
import KernelDecide
-- Private: the proofs have the kernel compare member names.
import all Init.Data.Ord.String

public section
@[expose] section

/-!
# The `details` column and the introspection answer — byte identity, proved

**Not imported by any run-time module** (`AuthzExample` is an audit library).
Until 2026-11-11 a RAR registry encoded an entry as `Lean.Json`
(`Json.mkObj`) and the `details` column stored `printD` of the array
(`Authz.Rar.Registry.grantCodec`); since then it encodes a `JsonValue` and the
column stores `JsonValue.printD`. A grant row written before is compared
byte for byte with one written now — so the bytes must not have changed.

* `printsAs_encodeEntry` — the first application's `contact-landlord` entry, the old
  encoder verbatim (`legacyEncodeEntry`) and the new one, print as one string
  at every depth, for every entry: both list the members sorted (the old one
  through `Json.mkObj`), the `window` object included.
* `printD_wire` — so the column's text is what it was, for every list of
  entries.
* `printD_introspection` — and the introspection answer carrying them prints
  as it did (formality-oauth's `Oauth.LeanJsonBytes.Introspection.printD_response`
  at this registry).

A second application's `room-booking` registry made the same move; its proof is
not here (a package above this one).
-/

namespace AuthzExample.LeanJsonBytes

open Lean (Json)
open Rfc8259 (PrintsAs printsAs_mkObj printsAs_arr)
open Authz.ContactLandlord

/-- `encodeEntry` as it stood until 2026-11-11, verbatim — at the `type` URI the
deployment supplies (the law below holds at every one, `typeUri` a parameter). -/
def legacyEncodeEntry (typeUri : String) (d : Authz.ContactLandlord) : Json :=
  let strs (l : List String) : Json := .arr (l.map Json.str).toArray
  Json.mkObj
    [ ("type", .str typeUri)
    , ("locations", strs d.locations)
    , ("actions", strs (d.actions.map actionWire))
    , ("districts", strs (d.districts.map districtWire))
    , ("max_rent_dkk", (d.maxRentDkk : Json))
    , ("max_messages", (d.maxMessages : Json))
    , ("window", Json.mkObj [("not_before", (d.window.notBefore : Json)), ("not_after", (d.window.notAfter : Json))])
    , ("withhold", strs (d.withhold.map withheldWire)) ]

/-- `Registry.encodeList` as it stood until 2026-11-11. -/
def legacyEncodeList (typeUri : String) (ds : List Authz.ContactLandlord) : Json :=
  .arr (ds.map (legacyEncodeEntry typeUri)).toArray

/-- **An entry prints as it did**, for every entry and every `type` URI, at
every depth. -/
theorem printsAs_encodeEntry (typeUri : String) (d : Authz.ContactLandlord) :
    PrintsAs (legacyEncodeEntry typeUri d) (encodeEntry typeUri d) := by
  unfold legacyEncodeEntry encodeEntry encodeFields windowJson strs
  refine printsAs_mkObj (by simp only [List.map_cons, List.map_nil]; kernel_decide)
    (by simp only [List.map_cons, List.map_nil]; kernel_decide)
    (fun k => by simp only [List.map_cons, List.map_nil]; exact List.Perm.mem_iff (by decide))
    ?_
  simp [List.lookup, -List.map_map]
  -- What is left is the `window` member: an object inside the object.
  exact printsAs_mkObj (by simp only [List.map_cons, List.map_nil]; kernel_decide)
    (by simp only [List.map_cons, List.map_nil]; kernel_decide)
    (fun k => by simp only [List.map_cons, List.map_nil]; exact List.Perm.mem_iff (by decide))
    (by simp [List.lookup])

/-- **The `details` column stores the text it stored**, for every list of
entries. -/
theorem printD_wire (typeUri : String) (ds : List Authz.ContactLandlord) :
    Rfc8259.printD (legacyEncodeList typeUri ds) =
      ((Authz.ContactLandlord.registryOf { typeUri := typeUri }).encodeList ds).printD :=
  (printsAs_arr fun d _ => printsAs_encodeEntry typeUri d).printD

/-- **The introspection answer for a `contact-landlord` grant prints as it
did**, for every answer about an unbound token (a DPoP-bound one carries `cnf` and `token_type: DPoP`, RFC 9449 §6.2, which the old writer never wrote). -/
theorem printD_introspection (typeUri : String)
    (r : Oauth.Introspection.Response (List Authz.ContactLandlord))
    (hb : Oauth.LeanJsonBytes.Introspection.Unbound r) :
    Rfc8259.printD (Oauth.LeanJsonBytes.Introspection.legacyResponse (legacyEncodeList typeUri) r)
      = (r.toJson (Authz.ContactLandlord.registryOf { typeUri := typeUri }).encodeList).printD :=
  Oauth.LeanJsonBytes.Introspection.printD_response _ _
    (fun _ => printsAs_arr fun d _ => printsAs_encodeEntry typeUri d) r hb

/-- info: 'AuthzExample.LeanJsonBytes.printD_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms printD_wire
/-- info: 'AuthzExample.LeanJsonBytes.printD_introspection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms printD_introspection

end AuthzExample.LeanJsonBytes
