// Re-emit the leaf boxes of ../../middle-strip.mjs (unchanged logic) as boxes-50767eb.json.
// Instrumentation only: the original source is patched in memory to record each leaf.
import fs from "fs"; import path from "path"; import url from "url";
const here = path.dirname(url.fileURLToPath(import.meta.url));
let s = fs.readFileSync(path.join(here, "../../middle-strip.mjs"), "utf8");
const P = "if(ql*ql*(B-mr)>mr*B*B){pruned++;continue;}";
const A = "if(ok(ml,mr,ql,qr)){done++;";
if (!s.includes(P) || !s.includes(A)) throw Error("middle-strip.mjs changed; refusing to dump");
s = s.replace(P, "if(ql*ql*(B-mr)>mr*B*B){pruned++;OUT.push(['P',ml,mr,ql,qr].map(String));continue;}");
s = s.replace(A, "if(ok(ml,mr,ql,qr)){done++;OUT.push(['A',ml,mr,ql,qr].map(String));");
s = "const OUT=[];\n" + s + `\nfs.writeFileSync(${JSON.stringify(path.join(here, "boxes-50767eb.json"))},JSON.stringify({B:String(B),R:String(R),boxes:OUT}));`;
const tmp = path.join(here, ".dump-tmp.mjs"); fs.writeFileSync(tmp, "import fs from 'fs';\n" + s);
await import(url.pathToFileURL(tmp).href); fs.unlinkSync(tmp);
