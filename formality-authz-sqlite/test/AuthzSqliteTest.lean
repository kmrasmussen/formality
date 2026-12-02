-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import AuthzSqlite.Sql
public import Check

public section

/-!
# `authzsqlitetest` — the grant row's columns, as the SQL binding writes and reads them

The checks that sat in `authztest` while the SQL binding was in formality-authz
(moved with it): the `scopes` column round-trips, including
the empty set and the corrupt spelling, the `details` column of a scope-only
grant is `[]`, and the column codec is the registry's. Offline: no connection,
no file.
-/

open Check Authz

namespace AuthzSqliteTest

/-- Two decoder results are the same. (`Except` has no `BEq`.) -/
private def same {ε α : Type} [BEq ε] [BEq α] : Except ε α → Except ε α → Bool
  | .ok a, .ok b => a == b
  | .error e, .error f => e == f
  | _, _ => false

/-- A consent entry, as the scenario in `authztest` words it. -/
def entry : ContactLandlord :=
  { locations := ["https://rooms.example.com/mcp"], actions := [.sendMessage], districts := [.norrebro],
    maxRentDkk := 8000, maxMessages := 5, window := ⟨1000, 1000 + 7 * 86400, by decide, by decide⟩, withhold := [.phone] }

def columns : CheckM Unit := do
  -- The grant row's `scopes` column round-trips, including the empty set.
  let two : Oauth.ScopeSet := ⟨[listingsRead, ⟨"openid", by decide⟩], by decide⟩
  check "scopes column: two scopes round-trip" ((Sql.scopesOf (Sql.scopesWire two)).toOption == some two)
  check "scopes column: no scopes is \"\" and round-trips" (Sql.scopesWire ∅ == "" && (Sql.scopesOf "").toOption == some ∅)
  check "scopes column: a doubled space is corruption, not two scopes"
    (match Sql.scopesOf "openid  admin" with | .error _ => true | .ok _ => false)
  check "details column: a scope-only grant stores [] and reads it back"
    (Sql.detailsWire [] == "[]" && (match Sql.detailsOf "[]" with | .ok [] => true | _ => false))
  check "the column codec is the registry's" (same (Sql.detailsOf (Sql.detailsWire [entry])) (.ok [entry]))

end AuthzSqliteTest

def main : IO UInt32 :=
  Check.main "formality-authz-sqlite"
    [ ("the grant row's columns", AuthzSqliteTest.columns) ]
