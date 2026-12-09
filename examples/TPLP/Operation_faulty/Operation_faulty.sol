// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

contract Operation {
  function positiveDifference(uint256 x, uint256 y)
    public pure returns (uint256) {
      require(x > 0 && y > 0 && x != y,
        "Inputs must be non-zero and different");

      int256 diff;
      assembly {
        switch gt(x, y)
        case 0  { diff := sub(y, x) }
        default { diff := sub(x, y) }
      }

      int256 m = int256(x > y ? x : y);
      assert(diff > 0 && diff < m);
      return uint256(diff);
  }
}
