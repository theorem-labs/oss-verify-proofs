(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the recorded hand-off states are replaced by the join and hand-off states computed in the build per CONFIG_RSEQ flag by PlanRegen's collectors over the start-up check, the hand-off states collected in one run of the check, with the plan's fresh variables renumbered by maps read from probe runs). *)
(* Modified by Theorem Labs, 2026-12: the definitions are in X0n2d.v, and the states at the CONFIG_RSEQ values 0 and 1 in X0n2r0.v and X0n2r1.v, which
   compile side by side; every name is exported from here. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.speex.speex_decode_fuzzer_float.lib.AS Require Import X0m4 X0li X0lh X0ly X0lj X0kj X0lv X0n6 X0n4 PlanRegen.
From OSSVerify.Proofs.speex.speex_decode_fuzzer_float.lib.AS Require Export X0n2d X0n2r0 X0n2r1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

(** The join states of the plan's two [PVia]s (ids 0 and 3), collected from the recorded ones
    renumbered by [vsh1] as seeds, then the hand-off states reached from them, once per flag.
    [X0lx] checks the plan against them. *)
Definition su_plan (r : Z) : plan := pjs (hlookup (if Z.eqb r 1 then JS_1 else JS_0)) su_P.
Definition HS_asan (r : Z) (h : nat) : option acs :=
  if Z.eqb r 0 then hlookup HL_0 h else if Z.eqb r 1 then hlookup HL_1 h else None.
