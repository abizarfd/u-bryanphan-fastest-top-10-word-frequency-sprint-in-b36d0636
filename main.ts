// Fastest Top-10 Word Frequency Sprint in Node.
//
// One pass over the raw bytes, three counting lanes by word length:
//   * 1-3 letters: direct-indexed Int32Array. A word is packed base-27
//     (a=1 .. z=26), so its key is its own array slot; no hashing at all.
//   * 4-11 letters: open-addressing table keyed by the same base-27 pack,
//     padded on the right with zero digits to 11 digits. Padding makes
//     numeric order identical to lexicographic order (a zero digit sorts
//     before every letter, so a word that begins another comes first),
//     which turns tie-breaking into one integer compare. 27^11 < 2^53,
//     so every key is an exact integer in a Float64Array slot.
//   * 12+ letters: open-addressing table over the bytes themselves,
//     storing the first occurrence's offset; a hash+length match is
//     always confirmed by comparing the bytes, so hash collisions and
//     the long shared-prefix families in the tests stay distinct.
// Both tables double and rehash past 80% load, so no input shape can
// fill one up. Selection is two passes: first the 10th-highest count
// (integer compares only), then full consideration of just the
// candidates at or above that count.
const fs = require('node:fs');

const POW27 = [1, 27, 729, 19683, 531441, 14348907, 387420489,
  10460353203, 282429536481, 7625597484987, 205891132094649,
  5559060566555523];

function decodePadded(key) {
  let s = '';
  for (let p = 10; p >= 0; p--) {
    const d = Math.floor(key / POW27[p]) % 27;
    if (d === 0) break;
    s += String.fromCharCode(96 + d);
  }
  return s;
}

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const name = fs.readdirSync(inputDir)[0];
  const buf = fs.readFileSync(inputDir + '/' + name);
  const b = new Uint8Array(buf.buffer, buf.byteOffset, buf.length);
  const n = b.length;

  const small = new Int32Array(19683); // 27^3, every 1-3 letter key
  const smallUsed = [];

  let cap = 8192;
  while (cap < n / 10) cap <<= 1;
  if (cap > 524288) cap = 524288;
  let mask = cap - 1;
  let growAt = cap * 0.8;
  let keys = new Float64Array(cap);
  let counts = new Int32Array(cap);
  let used = [];

  // Long words are rare in most tests, so start this table small and
  // let the 80%-load growth handle the long-word families.
  let lcap = 4096;
  while (lcap < n / 512) lcap <<= 1;
  if (lcap > 131072) lcap = 131072;
  let lmask = lcap - 1;
  let lgrowAt = lcap * 0.8;
  let lhash = new Int32Array(lcap);
  let lstart = new Int32Array(lcap);
  let llen = new Int32Array(lcap);
  let lcount = new Int32Array(lcap);
  let lused = [];

  function growNum() {
    const ncap = cap << 1;
    const nmask = ncap - 1;
    const nkeys = new Float64Array(ncap);
    const ncounts = new Int32Array(ncap);
    const nused = [];
    for (let u = 0; u < used.length; u++) {
      const s = used[u];
      const pk = keys[s];
      let slot = Math.imul(pk | 0, 2654435761) & nmask;
      while (ncounts[slot] !== 0) slot = (slot + 1) & nmask;
      nkeys[slot] = pk;
      ncounts[slot] = counts[s];
      nused.push(slot);
    }
    cap = ncap; mask = nmask; growAt = cap * 0.8;
    keys = nkeys; counts = ncounts; used = nused;
  }

  function growLong() {
    const ncap = lcap << 1;
    const nmask = ncap - 1;
    const nh = new Int32Array(ncap);
    const ns = new Int32Array(ncap);
    const nl = new Int32Array(ncap);
    const nc = new Int32Array(ncap);
    const nused = [];
    for (let u = 0; u < lused.length; u++) {
      const s = lused[u];
      const h = lhash[s];
      let slot = (h ^ (h >>> 16)) & nmask;
      while (nc[slot] !== 0) slot = (slot + 1) & nmask;
      nh[slot] = h; ns[slot] = lstart[s]; nl[slot] = llen[s]; nc[slot] = lcount[s];
      nused.push(slot);
    }
    lcap = ncap; lmask = nmask; lgrowAt = lcap * 0.8;
    lhash = nh; lstart = ns; llen = nl; lcount = nc; lused = nused;
  }

  let i = 0;
  while (i < n) {
    let c = b[i];
    while (c < 97 || c > 122) {
      i++;
      if (i >= n) break;
      c = b[i];
    }
    if (i >= n) break;
    const start = i;
    let key = 0;
    let len = 0;
    while (i < n) {
      c = b[i];
      if (c < 97 || c > 122) break;
      len++;
      if (len <= 11) key = key * 27 + (c - 96);
      i++;
    }
    if (len <= 3) {
      if (small[key] === 0) smallUsed.push(key);
      small[key]++;
    } else if (len <= 11) {
      const pk = key * POW27[11 - len];
      let slot = Math.imul(pk | 0, 2654435761) & mask;
      for (;;) {
        if (counts[slot] === 0) {
          keys[slot] = pk;
          counts[slot] = 1;
          used.push(slot);
          if (used.length > growAt) growNum();
          break;
        }
        if (keys[slot] === pk) {
          counts[slot]++;
          break;
        }
        slot = (slot + 1) & mask;
      }
    } else {
      let h = len | 0;
      for (let j = start; j < i; j++) h = (Math.imul(h, 31) + b[j]) | 0;
      let slot = (h ^ (h >>> 16)) & lmask;
      for (;;) {
        if (lcount[slot] === 0) {
          lhash[slot] = h;
          lstart[slot] = start;
          llen[slot] = len;
          lcount[slot] = 1;
          lused.push(slot);
          if (lused.length > lgrowAt) growLong();
          break;
        }
        if (lhash[slot] === h && llen[slot] === len) {
          const s0 = lstart[slot];
          let same = true;
          for (let j = len - 1; j >= 0; j--) {
            if (b[s0 + j] !== b[start + j]) { same = false; break; }
          }
          if (same) {
            lcount[slot]++;
            break;
          }
        }
        slot = (slot + 1) & lmask;
      }
    }
  }

  // Pass 1: the 10th-highest count, so pass 2 only weighs real contenders.
  const distinct = smallUsed.length + used.length + lused.length;
  let threshold = 1;
  if (distinct > 10) {
    const tc = [];
    // Inlined three times: this loop runs once per distinct word and
    // a closure call per word measurably costs more than the compare.
    for (let u = 0; u < smallUsed.length; u++) {
      const c = small[smallUsed[u]];
      if (tc.length === 10 && c <= tc[9]) continue;
      if (tc.length === 10) tc.pop();
      let j = tc.length;
      while (j > 0 && tc[j - 1] < c) j--;
      tc.splice(j, 0, c);
    }
    for (let u = 0; u < used.length; u++) {
      const c = counts[used[u]];
      if (tc.length === 10 && c <= tc[9]) continue;
      if (tc.length === 10) tc.pop();
      let j = tc.length;
      while (j > 0 && tc[j - 1] < c) j--;
      tc.splice(j, 0, c);
    }
    for (let u = 0; u < lused.length; u++) {
      const c = lcount[lused[u]];
      if (tc.length === 10 && c <= tc[9]) continue;
      if (tc.length === 10) tc.pop();
      let j = tc.length;
      while (j > 0 && tc[j - 1] < c) j--;
      tc.splice(j, 0, c);
    }
    threshold = tc[9];
  }

  // Pass 2: keep the best ten, count descending then word ascending.
  // Entries are [count, paddedKeyOrNull, wordOrNull]; the word is only
  // decoded when a tie against a long word forces a string compare.
  const top = [];
  const wordOf = (e) => e[2] ?? (e[2] = decodePadded(e[1]));
  const beats = (c, k, w, e) => {
    if (c !== e[0]) return c > e[0];
    if (k !== null && e[1] !== null) return k < e[1];
    const cw = w ?? decodePadded(k);
    return cw < wordOf(e);
  };
  const consider = (c, k, w) => {
    if (c < threshold) return;
    if (top.length === 10) {
      if (!beats(c, k, w, top[9])) return;
      top.pop();
    }
    let j = top.length;
    while (j > 0 && beats(c, k, w, top[j - 1])) j--;
    top.splice(j, 0, [c, k, w]);
  };
  for (let u = 0; u < smallUsed.length; u++) {
    const k = smallUsed[u];
    let len = 1;
    while (k >= POW27[len]) len++;
    consider(small[k], k * POW27[11 - len], null);
  }
  for (let u = 0; u < used.length; u++) {
    const s = used[u];
    consider(counts[s], keys[s], null);
  }
  for (let u = 0; u < lused.length; u++) {
    const s = lused[u];
    if (lcount[s] >= threshold) {
      consider(lcount[s], null,
        buf.toString('latin1', lstart[s], lstart[s] + llen[s]));
    }
  }

  let out = '';
  for (let u = 0; u < top.length; u++) out += wordOf(top[u]) + ' ' + top[u][0] + '\n';
  fs.writeFileSync(outputDir + '/' + name.replace(/\.in$/, '.out'), out);
}

main();
