(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2BTStmt — IH3 (d), the Z_BLOCK / Z_TREES stop bound: STATEMENT DRAFT r0 (       ,           ), for
    pc-inflate's co-sign before any proof.  Statements only, as Definitions of Prop; nothing here is assumed.

    Why a bound exists.  A call at Z_BLOCK / Z_TREES may take no byte, give no byte and still not stall: it stops
    at a block boundary (InflateArms: arm_TYPE at Z_BLOCK / Z_TREES; arm_TYPEDO's fixed block, arm_STORED and
    arm_CODELENS at Z_TREES).  Such a call only uses held bits, so the measure [bphi] below, the spec's PHI
    (InflateInv) without its input and output counts, goes down at each one.  [bphi] is below 512 (UR: bits < 64;
    mrank <= 7), so 512 such calls in a row are impossible.

    Who uses what.  (d1) is the core and has no flush-context premise.  Context (i) (unread input left) gets the
    stop premise from (d2); contexts (ii) / (iii) (no input left) get it from pc-inflate's precise stall LVS and
    its liveness argument, which (d) does not need.  (d3) is IH3 at context (i), the composition of (d1), (d2)
    and pc-inflate's Z2IH3a.ih3_first_moves at the zo2 instance. *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms
  ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.InflateInv ubsan_halts.ZlibSpec.zmodel.InflateInvW
  Core.ZlibSpec.zmodel.InflateInvCall ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.RtLoop
  Core.ZL2.RtGlueIface.
Import ListNotations.
Local Open Scope Z_scope.

(** The measure at a call boundary: held bits (weight 8) plus the spec's loop rank of the mode. *)
Definition bphi (s : inflate_state) : Z := 8 * is_bits s + mrank (is_mode s).

(** The modes a Z_BLOCK / Z_TREES flush exit leaves in. *)
Definition bt_stop (m : Z) : Prop := m = TYPE \/ m = LEN_ \/ m = COPY_.

(** (d0) The range. *)
Definition BT_RANGE : Prop := forall st, UI st -> 0 <= bphi st < 512.

(** (d1) A call at Z_BLOCK / Z_TREES that takes no byte, gives no byte, answers Z_OK / Z_BUF_ERROR and leaves at a
    stop lowers [bphi].  Premises as Z2LeaveC.inflate_p_moves, plus the flush-exit switch of the variant. *)
Definition BT_STOP_DECR : Prop :=
  forall iv ans st zc fl s1 zr asked,
    iv_flush_exits iv = true ->
    UI st -> zcall_ok zc -> WCL st -> inflateStateCheck st = false ->
    (fl = Z_BLOCK \/ fl = Z_TREES) ->
    inflate_p iv ans st zc fl = ((s1, zr), asked) ->
    (zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) ->
    zr_consumed zr = 0 -> zlength (zr_output zr) = 0 ->
    bt_stop (is_mode s1) ->
    bphi s1 < bphi st.

(** (d2) With input and room, such a call leaves at a stop: it cannot stall, since a stall would have taken every
    input byte, and it cannot fill the room, since it gave no byte. *)
Definition BT_INPUT_STOP : Prop :=
  forall iv ans st zc fl s1 zr asked,
    iv_flush_exits iv = true ->
    UI st -> zcall_ok zc -> WCL st -> inflateStateCheck st = false ->
    (fl = Z_BLOCK \/ fl = Z_TREES) ->
    inflate_p iv ans st zc fl = ((s1, zr), asked) ->
    (zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) ->
    zr_consumed zr = 0 -> zlength (zr_output zr) = 0 ->
    1 <= zlength (zc_input zc) -> 1 <= zc_avail_out zc ->
    bt_stop (is_mode s1).

(** (d3) IH3 at context (i): RtGlueIface.IH3 with its [ictx] premise narrowed to [u <> []] (and its no-Z_STREAM_END
    premise dropped, which (i) does not need).  To be proved at Z2Inst.zo2 from IH2 with K = 511; IH3 is monotone
    in K, so this K joins (ii) / (iii)'s under one K <= 1022. *)
Definition IH3_CTX_I (zo : zops) (K : nat) : Prop :=
  forall f w enc X iwb s0 ops s u obs outs more s' u' obs' outs',
    J1Frame f w enc X -> rt_iwb_ok f w iwb -> i_init zo iwb = (RZ_OK, s0) ->
    Forall harness_iop ops -> (exists rest, ifed ops ++ rest = enc) ->
    irun zo s0 [] ops = (s, u, obs, outs) -> u <> [] ->
    length more = S K -> Forall (fun o => io_extra o = [] /\ harness_iop o) more ->
    irun zo s u more = (s', u', obs', outs') -> ifeed_ok zo s0 ops ->
    existsb obs_moved obs' = true.
