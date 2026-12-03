(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate ZcU2StuckU to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateInvCall.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState GzHeader InflateHead InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvCall.
Local Open Scope Z_scope.

 
Definition u2_zcall_ok (zc : ZCall) : Prop :=
  Forall (fun b => 0 <= b < 256) (zc_input zc) /\ zlength (zc_input zc) < 2 ^ 32
  /\ 0 <= zc_avail_out zc < 2 ^ 32
  /\ 0 <= zs_total_in (zc_strm zc) < 2 ^ 64 /\ 0 <= zs_total_out (zc_strm zc) < 2 ^ 64
  /\ 0 <= zs_adler (zc_strm zc) < 2 ^ 64 /\ - 2 ^ 31 <= zs_data_type (zc_strm zc) < 2 ^ 31.

 
Definition INF_STUCK : Prop :=
  forall (St : Type) (hooks : zhooks St) (s : inflate_state) (zc : ZCall) (hd : gz_header) (st : St)
         (x : (inflate_state * ZRet) * gz_header) (st' : St),
    u2_zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> CAR s -> InflateInvCall.UI s ->
    InflateHead.inflate_hm ivar_16 hooks s zc Z_NO_FLUSH hd st = MRet (x, st') ->
    zr_rc (snd (fst x)) = Z_OK ->
    (zr_consumed (snd (fst x)) = zlength (zc_input zc) \/ zlength (zr_output (snd (fst x))) = zc_avail_out zc)
    /\ (0 < zr_consumed (snd (fst x)) \/ zr_output (snd (fst x)) <> nil).
