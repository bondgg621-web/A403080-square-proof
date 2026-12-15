'use strict';
const assert = require('node:assert/strict');

// Scan cells in row-major order. A mask records cells already paired to an
// earlier cell. Track the minimum number of straight dimers and its count.
function scan(rows, cols) {
  let states = new Map([[0, [0, 1n]]]);
  for (let i = 0; i < rows * cols; i++) {
    const row = Math.floor(i / cols);
    const col = i % cols;
    const moves = [];
    if (col + 1 < cols) moves.push([1, 1]);
    if (row + 1 < rows) moves.push([cols, 1]);
    if (row + 1 < rows && col + 1 < cols) moves.push([cols + 1, 0]);
    const next = new Map();
    function add(mask, cost, count) {
      const old = next.get(mask);
      if (!old || cost < old[0]) next.set(mask, [cost, count]);
      else if (cost === old[0]) old[1] += count;
    }
    for (const [mask, [cost, count]] of states) {
      if (mask & 1) add(mask >>> 1, cost, count);
      else for (const [delta, weight] of moves) {
        if (!(mask & (1 << delta))) {
          add((mask | (1 << delta)) >>> 1, cost + weight, count);
        }
      }
    }
    states = next;
  }
  return states.get(0);
}

function factorial(n) {
  let result = 1n;
  for (let i = 2; i <= n; i++) result *= BigInt(i);
  return result;
}

console.log('rows,columns,maximum_diagonal_dimers,extremal_matchings');
for (let n = 1; n <= 8; n++) {
  const [minimumStraight, count] = scan(2 * n, 2 * n);
  const expected = n % 2 === 0
    ? factorial(n) ** 2n
    : factorial(n - 1) * factorial(n + 1);
  assert.equal(minimumStraight, 2 * n);
  assert.equal(count, expected);
  console.log([2 * n, 2 * n, 2 * n * (n - 1), count].join(','));
}
