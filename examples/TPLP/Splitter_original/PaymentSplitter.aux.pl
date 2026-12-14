% OpenZeppelin PaymentSplitter v4.9.6: example of a limitation. Its state lives
% in mappings, which are unsupported: step 2 stops with
%   [MAPSystem] ERROR: unsupported: keccak256-derived storage slot (...) at
%   subO_mapping_index_access_..._Block0_4
% solc compiles it, and its SMTChecker (--model-checker-engine chc) analyses it.
% Storage layout (solc --storage-layout):
%   slot 0 _totalShares, 1 _totalReleased, 2 _shares (mapping),
%   3 _released (mapping), 4 _payees (array length),
%   5 _erc20TotalReleased (mapping), 6 _erc20Released (mapping of mappings).
% Only the scalar slots 0 and 1 are tracked (globals/1 in PaymentSplitter.pl):
% the entries of a mapping live at keccak256(key . slot), which is not one of them.
evm_globals([
    'address',
    'balance',
    'gas',
    'msg.sender',
    'msg.value'
]).

initial_state(symbolic).

% one transaction release(address payable) from a symbolic state with
% symbolic calldata (YULCHC_ENTRY selects another external function)
prop(Env1, Cf0, []) :-
    init_mode(symbolic),
    entry_function(subO_external_fun_release_327, F),
    external_call(F, Env1, Cf0).

% contract invariant: only the scalar part of the real invariant can be stated.
% The real one, _totalShares = sum_a _shares[a] and, for every a,
% _released[a] =< (balance + _totalReleased) * _shares[a] / _totalShares,
% quantifies over the keys of the mappings, which are not storage slots of Env.
inv(Env, [S > 0]) :-
    slot_value(Env, 0, S).        % _totalShares

:- initialization(detect_jps).
