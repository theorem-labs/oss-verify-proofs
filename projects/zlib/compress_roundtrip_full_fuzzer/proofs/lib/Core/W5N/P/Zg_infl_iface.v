(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                       md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                       md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_infl_iface.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 2b02bdbd62831633cf20646d03eca532 *)
                                               
(* W5N at 1.4 (pc-inflate           , round B inflate class,                      ): diff3 merge of live W5N (       's N4 edits) with             's 1.4 W5R port over their common W5R base. *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_c_tab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export ubsan_halts.W5P.P.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.InflateFast
  ubsan_halts.Z.InffastSafe ubsan_halts.Z.AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_INFFAST : Z := (symaddr Symbols.Plain.s_inflate_fast).

Definition ff_restored (s : inflate_state) (c : icall) (r : iregs) : Prop :=
  ic_next_in c = ir_next r /\ ic_avail_in c = ir_have r /\ ic_next_out c = ir_put r /\ ic_avail_out c = ir_left r
  /\ is_hold s = ir_hold r /\ is_bits s = ir_bits r.

Definition ff_typed (X : ictx) (s : inflate_state) (c : icall) (r : iregs) : Prop :=

  ic_input c = ix_input X /\ arr_len (ic_outbuf c) = Z.of_nat (length (ix_rest0 X))
  /\ 0 <= ir_next r /\ 0 <= ir_have r /\ ir_next r + ir_have r <= arr_len (ic_input c) /\ arr_len (ic_input c) < 2^31
  /\ 0 <= ir_put r /\ 0 <= ir_left r /\ ir_put r + ir_left r <= arr_len (ic_outbuf c) /\ arr_len (ic_outbuf c) < 2^31
  /\ 0 <= ir_out r < 2^32 /\ wrap32 (ir_out r - ir_left r) <= ir_put r

  /\ (forall i, 0 <= arr_get (ic_input c) i < 256)
  /\ (forall i, 0 <= i < ir_put r -> 0 <= arr_get (ic_outbuf c) i < 256)
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256)

  /\ 0 <= ir_bits r <= 63 /\ 0 <= ir_hold r < 2 ^ ir_bits r

  /\ 0 <= is_lenbits s <= 31 /\ 0 <= is_distbits s <= 31 /\ cp_ofs_ok (is_lencode s) /\ cp_ofs_ok (is_distcode s)
  /\ 0 <= is_wsize s < 2^31 /\ 0 <= is_whave s < 2^31 /\ 0 <= is_wnext s < 2^31
  /\ 0 <= is_sane s < 2^31
  /\ (is_window_blk s = None -> is_wsize s = 0) /\ (is_wsize s = 0 -> is_whave s = 0 /\ is_wnext s = 0)
  /\ (is_window_blk s <> None -> ix_hasw X = true)
  /\ is_wbits s = ix_wb X.   (* [N4] the call's window bits *)

Definition inflate_fast_post (X : ictx) (s : inflate_state) (c : icall) (r : iregs)
    (ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 m',
    ms' = MS (mkR ra (wz (bv_unsigned (ix_sp X) + -224)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             (ix_F X) (ret_pc ra) (ix_fc X) None m' (seg_rom psegs)
    /\ IMEM X (LOAD (inflate_fast (mkW s c r))) m'
    /\ (let c2 := w_c (inflate_fast (mkW s c r)) in
        ic_input c2 = ic_input c /\ arr_len (ic_outbuf c2) = arr_len (ic_outbuf c)
        /\ ic_next_out c <= ic_next_out c2 <= arr_len (ic_outbuf c)
        /\ (forall i, 0 <= i < ic_next_out c2 -> 0 <= arr_get (ic_outbuf c2) i < 256)).

Definition inflate_fast_stmt : Prop :=
  forall (X : ictx) (s : inflate_state) (c : icall) (r : iregs)
         (ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (m : mem),
    IMEM X (mkW s c r) m -> ix_ok X -> ff_restored s c r -> ff_typed X s c r -> ff_ok s c r = true ->
    evt psegs (inflate_fast_post X s c r ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR ra (wz (bv_unsigned (ix_sp X) + -224)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 (wz (il_S (ix_L X))) (wz (ir_out r)) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          (ix_F X) (wz Z_INFFAST) (ix_fc X) None m (seg_rom psegs)).

