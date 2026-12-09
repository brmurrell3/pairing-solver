// Known answers from docs/proofs.md, through the WebAssembly build: node wasm/test.mjs
import createModule from "../build-wasm/pairing.mjs";

const m = await createModule();
let failures = 0;
const check = (cond, what) => { if (!cond) { failures++; console.log("failed:", what); } };
const near = (a, b) => Math.abs(a - b) < 0.005;

const april = "2026-04-17";
const condor = m.solve({
  underlying: 97.29, as_of: "2026-01-15", rel_gap: 0,
  options: [
    { type: "call", strike: 107.5, expiry: april, quantity: -1, value: 2.34 },
    { type: "call", strike: 115, expiry: april, quantity: 1, value: 1.07 },
    { type: "put", strike: 75, expiry: april, quantity: 1, value: 0.22 },
    { type: "put", strike: 90, expiry: april, quantity: -1, value: 2.71 },
  ],
});
check(!condor.error, `condor error ${condor.error}`);
check(near(condor.total, 1629), `condor total ${condor.total}`);
check(near(condor.lp_bound, 1622.9), `condor bound ${condor.lp_bound}`);
check(condor.optimal, "condor optimal");
const parts = condor.structures.reduce((a, x) => a + x.requirement, 0) + condor.residuals.reduce((a, x) => a + x.requirement, 0);
check(near(parts, condor.total), "parts add up");
check(condor.greedy >= condor.total, "greedy never lower");

const calls = m.solve({
  underlying: 55.83, as_of: "2026-01-15", rel_gap: 0,
  options: [
    { type: "call", strike: 40, expiry: "2026-02-20", quantity: 1, value: 15.83 },
    { type: "call", strike: 45, expiry: "2026-02-20", quantity: -3, value: 10.85 },
    { type: "call", strike: 67.5, expiry: "2026-03-20", quantity: 4, value: 0.22 },
  ],
});
check(near(calls.total, 5622.6), `three calls total ${calls.total}`);
check(near(9 * calls.lp_bound, 50264.6), `three calls bound ${calls.lp_bound}`);

const bad = m.solve({ underlying: 50, as_of: "2026-01-15", options: [{ type: "straddle", strike: 1, expiry: april, quantity: 1, value: 1 }] });
check(typeof bad.error === "string", "bad type reports an error");

console.log(failures ? `${failures} failed` : "wasm: all checks passed");
process.exit(failures ? 1 : 0);
