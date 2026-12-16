const fs = require('fs');
const path = require('path');
const { pathToFileURL } = require('url');
const katexDirectory = process.argv[2] ? path.resolve(process.argv[2]) : path.dirname(require.resolve('katex'));
if (require(path.join(katexDirectory,'katex.js')).version !== '0.16.22') throw Error('Use KaTeX 0.16.22');
const katex = require(path.join(katexDirectory, 'katex.js'));
const mathCSS = pathToFileURL(path.join(katexDirectory, 'katex.min.css'));
const source = fs.readFileSync(path.join(__dirname,'Proof.md'), 'utf8').replace(/\r/g, '').trim();
function formula(input, displayMode = false) {
  return katex.renderToString(input, {displayMode, output: 'html', throwOnError: true});
}
function inline(s) {
  return s.split('$').map((t, i) => i % 2 === 1 ? formula(t) : t
    .replace(/\*\*(.+?)\*\*/g, '<b>$1</b>')
    .replace(/\[([^\]]+)\]\((https:[^)]+)\)/g, '<a href="$2">$1</a>')).join('');
}
function table(s) {
  const rows = s.split('\n').filter((v,i)=>i !== 1).map((v,i)=>{
    const cell = i === 0 ? 'th' : 'td';
    return '<tr>' + v.split('|').slice(1,-1).map(t=>'<'+cell+'>'+inline(t.trim())+'</'+cell+'>').join('') + '</tr>';
  });
  return '<table>'+rows.join('\n')+'</table>';
}
function page(s, i) {
  let refs = false;
  const body = s.trim().split(/\n\n+/).map(block=>{
    if (block.startsWith('# ')) return '<h1>'+block.slice(2)+'</h1>';
    if (block.startsWith('## ')) {
      if (block.includes('References')) refs = true;
      return '<h2 class="'+ (refs ? 'refs':'')+'">'+block.slice(3)+'</h2>';
    }
    if (block.startsWith('$$')) return formula(block.slice(2,-2).trim(), true);
    if (block.startsWith('|')) return table(block);
    const cl = block.startsWith('[1]') || /^\[\d\]/.test(block) ? 'citation' : refs ? 'verification' : '';
    return '<p class="'+cl+'">'+inline(block)+'</p>';
  }).join('\n');
  const topics = ['Branch numbers', 'Orthogonal arrays', 'The threshold', 'Verification'];
  return '<article id="p'+(i+1)+'"><header><span>Research note</span> <span>'+topics[i]+'</span></header><main>'+body+'</main><footer><span><a href="https://doi.org/10.5281/zenodo.25305131">10.5281/zenodo.25305131</a> &nbsp; / &nbsp; CC BY 4.0 &nbsp; / &nbsp; AI-assisted preprint</span><span>'+(i+1)+' &nbsp; / &nbsp; 4</span></footer></article>';
}
const sections = source.split('\n---\n').map(page);
const style = fs.readFileSync(path.join(__dirname,'note.css'), 'utf8');
const html = '<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><title>A separation of linear and differential branch numbers</title><link rel="stylesheet" href="'+mathCSS+'"><style>'+style+'</style></head><body>'+sections.join('\n')+'</body></html>';
fs.writeFileSync(path.join(__dirname,'Proof.html'),html);
