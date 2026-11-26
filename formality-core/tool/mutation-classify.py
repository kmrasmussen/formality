# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0

# mutation-classify.py — what refused a mutant: a property, or the mutant's own
# ill-formedness. Called by mutation-driver.sh (never by hand), with
# `python3 -I`, on a FAILED build's log.
#
#   classify  BUILD_DIR MUTATED_FILE NEW_FIRST_LINE NEW_LAST_LINE MODE [KILLER]  < log
#       prints one line: VERDICT <TAB> DETAIL, VERDICT one of
#         KILLED     a property refused the mutant (and the KILLER, if named, among them)
#         ELSEWHERE  a property refused it, but not the named KILLER (informational)
#         VACUOUS    the mutant was never a well-formed program, or nothing located refused it
#       MODE is `breaks` or `unrepresentable` (see THE RULE).
#   find-decl NAME ROOT...
#       exit 0 when some .lean file under a ROOT declares NAME (preflight: an
#       entry's named killer still exists), 1 otherwise.
#
# THE RULE (2026-11-11). Every `error: FILE:LINE:COL: MSG` line in
# the build log is located and sorted on two axes. Two spellings of the same
# line are read (2026-11-20): Lake's `error: FILE:LINE:COL: MSG`
# and Lean's own `FILE:LINE:COL: error: MSG`, which is what the compile action
# leaves in a Bazel log (`build`'s stderr, verbatim). One regex per engine
# would mean the classifier's whole verdict exists twice; the line is one
# fact about a refusal, whoever printed it.
#
#   REGION  site       on the lines the edit changed (NEW less the prefix and
#                      suffix it shares with OLD — context a pattern carries to be
#                      unique is not the edit)
#           decl       inside the declaration that holds the mutation, outside NEW
#           elsewhere  anywhere else
#           unresolved the path matches no file of the build's packages (Lake
#                      prints a path relative to the module's OWN package), or
#                      several — never a kill
#   KIND    parse      the text is not Lean            ("unexpected token", "expected …")
#           name       a name does not resolve         ("Unknown identifier", "unknown constant", …)
#           obligation a proof was demanded and failed ("unsolved goals", "failed to prove", a tactic)
#           other      every other elaboration error   ("type mismatch", a #guard_msgs diff, …)
#
# An error is a KILL when it is not parse/name and EITHER it is elsewhere, OR it
# is an obligation (a proof the mutant itself owes: an index bound, termination),
# OR it is in the mutated declaration outside NEW and the entry names that
# declaration as its killer (a `Spec` whose `impl` is the mutated field, whose
# `satisfies` then fails), OR the entry is `unrepresentable` (the type design
# refusing the mutant at its own site is the claim). Every other error is
# VACUOUS evidence: the mutant did not elaborate where it was written, or it
# made a name disappear, or it is not Lean at all.
#
# One exception: a theorem, example or `#`-check ELSEWHERE with a NAME error
# in it (a proof projecting a field the mutant deleted) is INERT as a whole —
# its errors are neither kills (the rest are that error's recovery) nor
# vacuous evidence, because a proof's body reaches no other declaration. In a
# `def` the same error cascades (its body becomes `sorry`), so it dominates.
#
#   no located error                    → VACUOUS (the build died: OOM, link, C)
#   any vacuous error                   → VACUOUS (it dominates: a site error's
#                                         sorry-recovery cascades into theorems
#                                         that then "fail" for no reason)
#   only inert errors                   → VACUOUS (only names went missing)
#   only kills (and inert errors)       → KILLED, or ELSEWHERE when a KILLER was
#                                         named and no kill lies in it
#
# "First error" is NOT the test, though it is what is printed: lake builds
# modules in parallel and prints them as they finish, so the ORDER of a log is
# not a function of the tree; the SET of errors is (Lean keeps elaborating a
# module after an error, and lake builds every module whose imports built).
#
# WHERE IT CAN MISCLASSIFY — it errs towards VACUOUS on purpose; calling a kill
# vacuous costs a reviewer a look, calling a vacuous mutant killed is the defect
# this exists to end.
#  * Declarations are found by a column-0 scan (keywords, `@[…]`, docstrings,
#    `set_option … in`, block comments), not by Lean: a declaration whose
#    keyword is not at column 0, or prose at column 0 inside a string literal,
#    shifts a boundary. The mutated declaration is then larger or smaller than
#    Lean's. Every table in the tree is column-0 style.
#  * KIND is read from the message's first line by pattern. A proof failure
#    whose message matches none of the obligation patterns, at the site, is
#    called vacuous (fail-closed). A `type mismatch` at the site that IS the type
#    design refusing the mutant is called vacuous unless the entry says
#    `unrepresentable` — which is then a claim the reader must check, as a
#    `builds` entry's comment is.
#  * A name error anywhere makes the mutant vacuous, including "Unknown
#    constant" from a PRIVATE constructor the mutant reached for — which is the
#    `#mints` design working. Such an entry says `unrepresentable`.
#  * An error in another module is attributed to its declaration there; a
#    mutation that changes a definition's TYPE (not its body) breaks every
#    use as `other`, elsewhere, and is called a kill. No table in the tree
#    mutates a signature; a reviewer reading the printed killer sees it.
#
# TheoDD-comment-required: not provable — what refused a mutant is read from
#   Lean's human-readable log (positions and message text), which no Lean
#   proposition here describes. Covered by the planted controls in
#   formality-core's coretest ("mutation driver: vacuity"), which run this
#   driver on a scratch package and require VACUOUS for an unknown identifier,
#   KILLED for a refuted theorem, ELSEWHERE for a wrongly named killer, and a
#   stale suite binary refused.
#
# TheoDD-comment-required: regression check added — a build tool's own label in
#   front of a diagnostic it repeats (`fbz: first error: <Lean's line>`) is
#   stripped before the line is located, because `ERR_LEAN_RE`'s `.+?\.lean`
#   read the label as part of the path: the path resolved to no file, the
#   error was `unresolved`, and its vacuity dominated every real kill in the
#   same log. Seen failing first, on the service's own log for
#   formality-crypto's H2 (2026-11-23): the unprefixed line alone KILLED, the
#   log with both lines VACUOUS. CoreTest's classifier case now feeds the
#   labelled line and requires KILLED. Not provable: text matching over a build
#   tool's output.
import os
import re
import sys

ERR_RE = re.compile(r'^error: (.+?\.lean):(\d+):(\d+): (.*)$')
# Lean's own diagnostic line (`FILE:LINE:COL: error: MSG`), as a Bazel compile
# action prints it. `warning:` and `info:` lines are not read: the driver
# counts refusals, and a refusal is an error.
ERR_LEAN_RE = re.compile(r'^(.+?\.lean):(\d+):(\d+): error: (.*)$')
# a BUILD TOOL'S OWN label in front of a diagnostic it repeats. `fbz` prints
# `fbz: first error: <the first error line, verbatim>` at the end of a failed
# build; when that line is Lean's spelling, ERR_LEAN_RE's `.+?\.lean` reads the
# label as part of the PATH — `fbz: first error: formality-crypto/…/X.lean` —
# which resolves to no file, so the error is `unresolved` and its vacuity
# dominates every real kill in the same log. Measured 2026-11-23 on
# formality-crypto's H2 through the build service (a killed mutant reported
# VACUOUS); the unprefixed line alone is KILLED. The label is not a path.
FBZ_LABEL_RE = re.compile(r'^fbz: (?:first|last) error: ')

PARSE_RE = re.compile(r'^(unexpected |expected |unterminated |missing end of)|; expected ', re.I)
NAME_RE = re.compile(
    r'^unknown (identifier|constant|namespace|declaration|attribute|universe|tactic|'
    r'free variable|module|option|syntax|field|structure)'
    r"|^invalid field\b|^invalid dotted identifier"
    r'|elaboration function for .* has not been implemented'
    r'|^the name .* has not been declared|is not a structure|^unknown package', re.I)
OBLIGATION_RE = re.compile(
    r'unsolved goals|failed to prove|termination|decreasing|tactic|could not prove|'
    r'\bdecide\b|\brfl\b|made no progress|linarith|\bomega\b|\bgoals?\b|'
    r'proposition .* is false|kernel', re.I)

KEYWORDS = ('theorem', 'lemma', 'example', 'def', 'abbrev', 'instance', 'structure',
            'class', 'inductive', 'opaque', 'axiom', 'macro_rules', 'macro', 'syntax',
            'elab_rules', 'elab', 'notation', 'infixl', 'infixr', 'infix', 'prefix',
            'postfix', 'initialization', 'builtin_initialize', 'declare_syntax_cat',
            'register_option', 'add_decl_doc')
MODIFIERS = r'(?:(?:private|protected|public|noncomputable|partial|unsafe|nonrec|meta|scoped|local)\s+)*'
ATTRS = r'(?:@\[[^\]]*\]\s*)*'
DECL_RE = re.compile(r'^' + ATTRS + MODIFIERS + r'(' + '|'.join(KEYWORDS) + r')\b\s*([^\s:({\[⦃]*)')
SECTION_RE = re.compile(r'^' + ATTRS + MODIFIERS + r'section\b\s*(\S*)')
NAMESPACE_RE = re.compile(r'^namespace\s+(\S+)')
END_RE = re.compile(r'^end\b\s*(\S*)')
OTHER_RE = re.compile(r'^(open|variable|universe|set_option|attribute|export|import|module|'
                      r'mutual|omit|include|deriving|public import|meta import)\b')
COMMAND_RE = re.compile(r'^#(\w+)')


class Item:
    __slots__ = ('start', 'kind', 'name')

    def __init__(self, start, kind, name):
        self.start, self.kind, self.name = start, kind, name


def scan(text):
    """The file's top-level items, in order: (first line, kind, full name)."""
    items, pending, depth, ns = [], None, 0, []
    for i, line in enumerate(text.split('\n'), 1):
        if depth > 0:
            depth = max(0, depth + line.count('/-') - line.count('-/'))
            continue
        if not line or line[0].isspace() or line.startswith('--'):
            continue
        if line.startswith('/-'):
            if line.startswith('/--') and pending is None:
                pending = i
            depth = max(0, line.count('/-') - line.count('-/'))
            continue
        start = pending if pending is not None else i
        m = DECL_RE.match(line)
        if m:
            kind, name = m.group(1), m.group(2)
            if kind in ('instance', 'example') or not name:
                name = f'{kind}@{i}'
            elif name.startswith('_root_.'):
                name = name[len('_root_.'):]
            else:
                name = '.'.join([n for (k, n) in ns if k == 'ns'] + [name])
            items.append(Item(start, kind, name))
            pending = None
            continue
        m = SECTION_RE.match(line)
        if m:
            ns.append(('sec', m.group(1)))
            items.append(Item(i, 'other', ''))
            pending = None
            continue
        m = NAMESPACE_RE.match(line)
        if m:
            ns.append(('ns', m.group(1)))
            items.append(Item(i, 'other', ''))
            pending = None
            continue
        m = END_RE.match(line)
        if m:
            if ns:
                ns.pop()
            items.append(Item(i, 'other', ''))
            pending = None
            continue
        if line.startswith('@[') or (line.startswith('set_option') and line.rstrip().endswith(' in')):
            if pending is None:
                pending = i
            continue
        m = COMMAND_RE.match(line)
        if m:
            items.append(Item(start, '#' + m.group(1), f'#{m.group(1)}@{i}'))
            pending = None
            continue
        if OTHER_RE.match(line):
            items.append(Item(i, 'other', ''))
            pending = None
            continue
        # Column 0 but none of the above: a `| pattern` arm, `where`,
        # `termination_by`, a continued expression — inside the current item.
    return items


def enclosing(items, line):
    best = None
    for it in items:
        if it.start <= line:
            best = it
        else:
            break
    return best


PROOF_KINDS = ('theorem', 'lemma', 'example')


def kind_of(msg):
    if PARSE_RE.search(msg):
        return 'parse'
    if NAME_RE.search(msg):
        return 'name'
    if OBLIGATION_RE.search(msg):
        return 'obligation'
    return 'other'


def names_match(full, wanted):
    return full == wanted or full.endswith('.' + wanted) or wanted.endswith('.' + full)


def read(path):
    try:
        with open(path, encoding='utf-8') as f:
            return f.read()
    except OSError:
        return None


def package_roots(build_dir, mutated_abs):
    """Where a log's relative paths may start. Lake prints a module's path
    relative to ITS package, not to the package being built: an error in a
    dependency (`Client/Session.lean` of a package `client`, built from a
    package that requires it) is `Client/Session.lean`. So: the build's package, every package its
    lake-manifest.json names (path packages by `dir`, git packages under
    `.lake/packages`), and the mutated file's package."""
    import json
    roots = [os.path.realpath(build_dir)]
    try:
        with open(os.path.join(build_dir, 'lake-manifest.json'), encoding='utf-8') as f:
            manifest = json.load(f)
        for pk in manifest.get('packages', []):
            if pk.get('type') == 'path' and pk.get('dir'):
                roots.append(os.path.realpath(os.path.join(build_dir, pk['dir'])))
            elif pk.get('name'):
                roots.append(os.path.realpath(os.path.join(
                    build_dir, manifest.get('packagesDir', '.lake/packages'),
                    pk['name'].strip('«»'))))
    except (OSError, ValueError):
        pass
    roots.append(package_of(mutated_abs))
    return list(dict.fromkeys(roots))


def resolve(rel, roots, mutated_abs):
    """The one file REL names, or None: absent everywhere, or present in more
    than one package and none of them the mutated file."""
    if os.path.isabs(rel):
        return os.path.realpath(rel) if os.path.exists(rel) else None
    found = list(dict.fromkeys(os.path.realpath(os.path.join(r, rel)) for r in roots
                               if os.path.isfile(os.path.join(r, rel))))
    if mutated_abs in found:
        return mutated_abs
    return found[0] if len(found) == 1 else None


def classify(build_dir, mutated, first, last, mode, killer):
    log = sys.stdin.read()
    mutated_abs = os.path.realpath(mutated)
    scans = {}

    def items_of(path):
        if path not in scans:
            t = read(path)
            scans[path] = scan(t) if t is not None else []
        return scans[path]

    roots = package_roots(build_dir, mutated_abs)
    errors = []
    unlocated = None
    for raw in log.split('\n'):
        raw = FBZ_LABEL_RE.sub('', raw)
        m = ERR_RE.match(raw) or ERR_LEAN_RE.match(raw)
        if not m:
            # What a build says that names no `FILE:LINE:COL` at all: Lake's
            # `error: …`, Bazel's `ERROR: … Lean X failed: …` (the failing
            # action, never the refusal — the refusal is a Lean line if there
            # is one). Kept for the DETAIL of a VACUOUS verdict.
            if unlocated is None and (raw.startswith('error:') or raw.startswith('ERROR:')) \
                    and not raw.startswith('error: build failed'):
                unlocated = raw
            continue
        rel, ln, msg = m.group(1), int(m.group(2)), m.group(4)
        path = resolve(rel, roots, mutated_abs)
        if path is None:
            # Not found, or more than one package has such a file: fail closed.
            errors.append(('unresolved', 'unlocated', rel, f'{rel}:{ln}', msg[:200], ''))
            continue
        it = enclosing(items_of(path), ln)
        where = it.name if it and it.name else f'{os.path.basename(path)}:{ln}'
        if path == mutated_abs and first <= ln <= last:
            region = 'site'
        elif path == mutated_abs and it is not None and \
                it is enclosing(items_of(mutated_abs), first):
            region = 'decl'
        else:
            region = 'elsewhere'
        errors.append((region, kind_of(msg), where, f'{rel}:{ln}', msg[:200], it.kind if it else ''))

    def is_kill(e):
        region, kind, where = e[0], e[1], e[2]
        if kind in ('parse', 'unlocated'):
            return False
        if mode == 'unrepresentable' and region in ('site', 'decl'):
            return True
        if kind == 'name':
            return False
        if region == 'elsewhere' or kind == 'obligation':
            return True
        return region == 'decl' and killer is not None and names_match(where, killer)

    if not errors:
        print(f'VACUOUS\tno located Lean error, so nothing refused it: '
              f'{(unlocated or "the log names no error")[:200]}')
        return
    def proofish(e):
        return e[5] in PROOF_KINDS or e[5].startswith('#')
    # A PROOF elsewhere that has a name error (a theorem projecting a field the
    # mutant deleted) refuses nothing and cascades nowhere — a theorem's body
    # reaches no other declaration — so it is INERT as a whole: its name error
    # is not a kill, and neither are the errors after it in the same proof,
    # which are that error's recovery. It does not hide kills in OTHER proofs.
    # The same error in a `def` cascades (its body becomes `sorry`), so there
    # it dominates.
    named_out = {e[2] for e in errors
                 if e[0] == 'elsewhere' and e[1] == 'name' and proofish(e)}

    def inert(e):
        return e[0] == 'elsewhere' and proofish(e) and e[2] in named_out
    vac = [e for e in errors if not is_kill(e) and not inert(e)]
    kills = [e for e in errors if is_kill(e) and not inert(e)]
    if not vac and not kills:
        vac = errors
    if vac:
        region, kind, where, loc, msg = vac[0][:5]
        said = {'site': 'at the mutation itself', 'decl': f'in the mutated declaration {where}',
                'elsewhere': f'in {where}',
                'unresolved': 'in a file no package of the build resolves'}[region]
        article = 'an' if kind[0] in 'aeiou' else 'a'
        print(f'VACUOUS\t{article} {kind} error {said} ({loc}: {msg}); '
              f'{len(vac)} of {len(errors)} error(s) are not a property refusing it')
        return
    by = kills[0]
    if killer is not None:
        hit = [e for e in kills if names_match(e[2], killer)]
        if not hit:
            print(f'ELSEWHERE\tkilled by {by[2]} ({by[3]}: {by[4]}), not by {killer}; '
                  f'{len(kills)} error(s), in {", ".join(sorted(set(e[2] for e in kills)))}')
            return
        by = hit[0]
    print(f'KILLED\tby {by[2]} ({by[3]}: {by[4]})')


def package_of(path):
    """The nearest directory at or above PATH holding a lakefile: a package."""
    d = os.path.realpath(path if os.path.isdir(path) else os.path.dirname(path) or '.')
    while True:
        if any(os.path.exists(os.path.join(d, f)) for f in ('lakefile.toml', 'lakefile.lean')):
            return d
        up = os.path.dirname(d)
        if up == d:
            return os.path.realpath(path)
        d = up


def find_decl(name, roots):
    for root in sorted(set(package_of(r) for r in roots)):
        for d, dirs, files in os.walk(root):
            dirs[:] = [x for x in dirs if not x.startswith('.')]
            for f in files:
                if not f.endswith('.lean'):
                    continue
                t = read(os.path.join(d, f))
                if t is None or name.split('.')[-1] not in t:
                    continue
                if any(names_match(it.name, name) for it in scan(t)):
                    return 0
    return 1


def main(argv):
    if len(argv) >= 6 and argv[0] == 'classify':
        mode = argv[5]
        if mode not in ('breaks', 'unrepresentable'):
            print(f'VACUOUS\tclassifier: unknown mode {mode}')
            return 0
        classify(argv[1], argv[2], int(argv[3]), int(argv[4]), mode,
                 argv[6] if len(argv) > 6 and argv[6] else None)
        return 0
    if len(argv) >= 3 and argv[0] == 'find-decl':
        return find_decl(argv[1], argv[2:])
    print('usage: mutation-classify.py classify DIR FILE FIRST LAST MODE [KILLER] < log | '
          'find-decl NAME ROOT...', file=sys.stderr)
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
