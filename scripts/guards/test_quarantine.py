"""Negative tests on independent temporary files, never on live anchors."""
from pathlib import Path
import json
from tempfile import TemporaryDirectory
import shutil
from check_frozen_anchors import Guard


def verify():
    manifest = json.loads(Path('docs/frozen-anchors.json').read_text())
    draft = next((a for a in manifest['anchors'] if a['state'] == 'DRAFT_SORRY'), None)
    if draft is None:
        draft = next(a for a in manifest['anchors'] if a['id'] == 'K4')
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        for entry in manifest['anchors']:
            files = [entry['path']]
            if 'implementation' in entry:
                files.append(entry['implementation']['module'].replace('.', '/') + '.lean')
            for file in files:
                target = root / file
                target.parent.mkdir(exist_ok=True, parents=True)
                shutil.copyfile(file, target)

        def check(expected=None):
            guard = Guard(root)
            guard.check(manifest)
            # Run the real manifest check, even after the last proof is sealed.
            # Exercise the two draft import rules on a temporary record only.
            if draft['state'] == 'SEALED':
                anchor = root / draft['path']
                provider = root / (draft['implementation']['module'].replace('.', '/') + '.lean')
                fixture = {**draft, 'state': 'DRAFT_SORRY'}
                guard.check_draft_quarantine([(fixture, anchor, provider)])
            if expected is None and guard.errors:
                raise ValueError(guard.errors)
            if expected and not any(expected in s for s in guard.errors):
                raise ValueError((expected, guard.errors))

        check()
        probe = root / 'TFIMCKG/Unexpected.lean'
        probe.write_text('module\npublic theorem bogus : False := by sorry\n')
        check('unauthorized `sorry`')
        module = draft['path'][:-5].replace('/', '.')
        probe.write_text(f'module\npublic import {module}\n')
        check('DRAFT_SORRY imported')
        probe.write_text(f'module\npublic import {draft["implementation"]["module"]}\n')
        check('DRAFT provider imported')
        probe.write_text('module\n')
        anchor = root / draft['path']
        anchor.write_text('-- drift\n' + anchor.read_text())
        check('frozen prefix hash drift')
    print('QUARANTINE: PASS (clean control and four expected rejections)')


if __name__ == '__main__':
    verify()
