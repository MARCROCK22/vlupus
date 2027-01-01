// Checks the colors that do not need the server.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import oniguruma from 'vscode-oniguruma';
import textmate from 'vscode-textmate';

const root = new URL('..', import.meta.url);
/** @param {string} path */
const read = (path) => readFileSync(new URL(path, root), 'utf8');

await oniguruma.loadWASM(readFileSync(createRequire(import.meta.url).resolve('vscode-oniguruma/release/onig.wasm')));
const registry = new textmate.Registry({
	onigLib: Promise.resolve({
		createOnigScanner: (patterns) => new oniguruma.OnigScanner(patterns),
		createOnigString: (text) => new oniguruma.OnigString(text),
	}),
	loadGrammar: async (scope) => {
		const name = scope === 'source.v' ? 'v' : 'v.mod';
		return textmate.parseRawGrammar(read(`syntaxes/${name}.tmLanguage.json`), `${name}.json`);
	},
});

/** @param {string} code @param {string} [scope] @returns {Promise<[string, string][]>} */
async function colors(code, scope = 'source.v') {
	const grammar = await registry.loadGrammar(scope);
	assert(grammar);
	/** @type {[string, string][]} */
	const out = [];
	let state = textmate.INITIAL;
	for (const line of code.split('\n')) {
		const { tokens, ruleStack } = grammar.tokenizeLine(line, state);
		state = ruleStack;
		out.push(...tokens.map((t) => /** @type {[string, string]} */ ([line.slice(t.startIndex, t.endIndex), t.scopes.join(' ')])));
	}
	return out;
}

/** @type {[string, Record<string, string>][]} */
const cases = [
	["import net.http as web", { import: 'keyword', 'net.http': 'namespace', as: 'keyword', web: 'namespace' }],
	["fn (mut a App) run[T](x int) !string {", { fn: 'keyword', mut: 'storage.modifier', App: 'type', run: 'entity.name.function', int: 'support.type', string: 'support.type' }],
	["pub struct C.point {", { pub: 'storage.modifier', struct: 'keyword', C: 'support.class', point: 'entity.name.type' }],
	["a.type.match(b)", { type: '!keyword', match: 'function' }],
	["for i in 0..n { x := 1.5e3 + .5 }", { for: 'keyword', in: 'keyword', '0': 'numeric', n: '!numeric', '1.5e3': 'numeric', '.5': 'numeric' }],
	["'a ${b + {'k': 'v'}['k']} c' + d", { 'a ': 'string', b: 'interpolation', "k": 'string', ' c': '!interpolation', d: '!string' }],
	["a := uint(b)", { uint: 'support.type' }],
	["a := bitsof(u24)", { bitsof: 'support.function', u24: 'support.type' }],
	["r'\\' + x", { x: '!string' }],
	["'it\\'s' + x", { "\\'": 'escape', x: '!string' }],
	["`\\`` + x", { '\\`': 'escape', x: '!string' }],
	["/* a /* b */ c */ d", { ' c ': 'comment', d: '!comment' }],
	["'http://x' // y", { 'http://x': '!comment', '// y': 'comment' }],
	["@[deprecated: 'no'; inline]", { deprecated: 'attribute', no: 'string', inline: 'attribute' }],
	["fn f(x &'a T, y ['b', 'c]'])", { "'a": 'lifetime', T: 'type', b: 'string', 'c]': 'string' }],
	["#include <x.h> // 'not", { include: 'directive' }],
	["$if linux { a#[1..] }", { $if: 'keyword', a: '!directive' }],
	["sql db { select from User where id == 1 }", { sql: 'keyword', select: 'keyword', User: 'type', where: 'keyword' }],
	["x := y as Z\nassert x !is Z && @FILE != ''", { as: 'keyword', '!is': 'keyword', '@FILE': 'constant' }],
];
for (const [code, wanted] of cases) {
	const got = await colors(code);
	for (const [text, scope] of Object.entries(wanted)) {
		const found = got.filter(([t]) => t === text || t.trim() === text);
		assert(found.length > 0, `${code}: no token ${JSON.stringify(text)} in ${JSON.stringify(got.map(([t]) => t))}`);
		const no = scope.startsWith('!');
		assert(
			found.every(([, s]) => s.includes(scope.slice(no ? 1 : 0)) !== no),
			`${code}: ${JSON.stringify(text)} should be ${scope}, got ${found.map(([, s]) => s)}`,
		);
	}
}

// Every reserved word that the server knows.
const words = [...read('../../internal/syntax/token.go').matchAll(/\bKw\w+: +"(\w+)"/g)].map((m) => m[1] ?? '');
assert(words.length > 40);
for (const word of words) {
	const [found] = (await colors(` ${word} `)).filter(([t]) => t.trim() === word);
	assert.match(found?.[1] ?? '', /keyword|storage\.modifier|constant\.language|support\.function/, `${word} has no color`);
}

const mod = await colors("Module {\n\tname: 'x' // y\n}", 'source.v.mod');
assert(mod.some(([t, s]) => t === 'name' && s.includes('property')) && mod.some(([t, s]) => t === 'x' && s.includes('string')));
console.log(`${cases.length} lines and ${words.length} keywords have the right colors`);
