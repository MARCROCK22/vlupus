// Bundles the extension into dist, with the files that it shares with the server.
import { cpSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { build } from 'esbuild';

/** @param {string} entry @param {string} outfile */
export async function bundle(entry, outfile) {
	const { metafile } = await build({
		entryPoints: [entry],
		outfile,
		bundle: true,
		minify: true,
		metafile: true,
		platform: 'node',
		format: 'cjs',
		target: 'node20',
		external: ['vscode'],
		logLevel: 'warning',
	});
	return Object.keys(metafile.inputs);
}

process.chdir(import.meta.dirname);
const inputs = await bundle('src/extension.ts', 'dist/extension.cjs');
cpSync('../../assets/avatar.png', 'dist/icon.png');
cpSync('../../LICENSE', 'LICENSE');

// The licenses of the packages in the bundle ask to go with it.
const packages = new Set(inputs.flatMap((file) => /^.*node_modules\/(?:@[^/]+\/)?[^/]+/.exec(file) ?? []));
const notices = [...packages].sort().map((dir) => {
	const license = readdirSync(dir).find((file) => /^licen[sc]e/i.test(file));
	if (!license) {
		throw new Error(`${dir} has no license`);
	}
	return `${dir.replace(/^.*node_modules\//, '')}\n\n${readFileSync(`${dir}/${license}`, 'utf8').trim()}\n`;
});
writeFileSync('dist/licenses.txt', notices.join(`\n${'-'.repeat(80)}\n\n`));
