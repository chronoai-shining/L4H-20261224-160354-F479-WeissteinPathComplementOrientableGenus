from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys


directory = Path(sys.argv[1])
sources = json.loads(Path(__file__).with_name('sources.json').read_text())
if len(sys.argv) > 2:
    extra = json.loads(Path(sys.argv[2]).read_text())
    if sources.keys() & extra.keys():
        raise ValueError('Extra source names overlap the base manifest')
    sources.update(extra)
responses = {}

for output, source in sources.items():
    endpoint = source['endpoint']
    if endpoint not in responses:
        args = ['gh', 'api']
        if 'block' not in source:
            args += ['-H', 'Accept: application/vnd.github.raw+json']
        responses[endpoint] = subprocess.check_output(args + [endpoint])
    payload = responses[endpoint]
    if 'block' in source:
        name = re.escape(source['block'])
        body = json.loads(payload)['body']
        match = re.search(
            rf'(?:\*\*{name}\*\*|<summary>{name}</summary>)\s*```lean\n(.*?)\n```',
            body, re.S,
        )
        if match is None:
            raise ValueError(f'No Lean block for {output} at {endpoint}')
        payload = (match[1].rstrip() + '\n').encode()
    if hashlib.sha256(payload).hexdigest() != source['sha256']:
        raise ValueError(f'Source digest differs for {output} at {endpoint}')
    block = payload.decode()
    if source.get('transform', 'none') == 'cycle_target':
        block = block.replace('def wishpool_target_prop', 'def cycleWishpoolTarget')
    if source.get('transform', 'none') == 'cycle_import':
        block = block.replace('import Target', 'import CycleTarget')
    if source.get('transform', 'none') == 'integrality':
        block = block.replace('import Excess', 'import ExactArcs')
        block = block[:block.index('theorem faceCriterion')] + 'end PathComplement\n'
    (directory / output).write_text(block)
