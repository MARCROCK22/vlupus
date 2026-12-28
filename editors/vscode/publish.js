// Publishes dist/*.vsix as VERSION, and makes sure that they arrive: the Marketplace may say
// yes to several at once and keep only the first. It can run again after a failure.
import { execFileSync } from 'node:child_process';
import { readdirSync } from 'node:fs';
import { setTimeout as sleep } from 'node:timers/promises';
import manifest from './package.json' with { type: 'json' };

const attempts = 3;
const patience = 10 * 60_000; // it takes a minute or two to serve what it has got
const pause = 20_000;

process.chdir(import.meta.dirname);
const version = process.env.VERSION;
const packages = readdirSync('dist').filter((file) => file.endsWith('.vsix'));
if (!version || !packages.length) {
	throw new Error('set VERSION, and build the packages first');
}

const gallery = 'https://marketplace.visualstudio.com/_apis/public/gallery/publishers';
const url = `${gallery}/${manifest.publisher}/vsextensions/${manifest.name}/${version}/vspackage`;

/** @param {string} file */
async function arrived(file) {
	const platform = file.slice(`${manifest.name}-`.length, -'.vsix'.length);
	try {
		const answer = await fetch(`${url}?targetPlatform=${platform}`, { signal: AbortSignal.timeout(30_000) });
		await answer.body?.cancel();
		return answer.ok;
	} catch {
		return false; // asked again later
	}
}

async function missing() {
	const there = await Promise.all(packages.map(arrived));
	return packages.filter((_, i) => !there[i]);
}

let left = await missing();
for (let i = 0; i < attempts && left.length; i++) {
	const files = left.map((file) => `dist/${file}`);
	execFileSync('bunx', ['vsce', 'publish', '--oidc', '--skip-duplicate', '--packagePath', ...files], { stdio: 'inherit' });
	for (const end = Date.now() + patience; left.length && Date.now() < end; left = await missing()) {
		await sleep(pause);
	}
	console.log(left.length ? `The Marketplace does not have ${left.join(', ')}` : `The Marketplace has all ${packages.length}`);
}
if (left.length) {
	throw new Error(`${left.length} of ${packages.length} packages did not arrive`);
}
