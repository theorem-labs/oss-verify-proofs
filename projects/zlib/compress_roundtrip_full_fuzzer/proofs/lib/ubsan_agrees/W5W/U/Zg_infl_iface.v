(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W (                  , the UBSan bridge):        's N4 step (W5N/P/Zg_infl_iface.v md5                                  over W5R/P/Zg_infl_iface.v) on W5V/U/Zg_infl_iface.v md5                                 , by declaration blocks: blocks N4 left as they were keep W5V's text (KReplay records); blocks N4 changed are W5N's, renamed to the U trees and marked [N4->U] (                 r2). *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* W5V (                  , the UBSan bridge): copy of                       md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* w5u-carry (       ): U/Zg_infl_iface.v, source md5                                  *)
(* reloc-w5rtu                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_c_tab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_adler32.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastSafe AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_adler32.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.isep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_INFFAST : Z := (symaddr Symbols.Ubsan.s_inflate_fast).

Definition ff_restored (s : inflate_state) (c : icall) (r : iregs) : Prop :=
  ic_next_in c = ir_next r /\ ic_avail_in c = ir_have r /\ ic_next_out c = ir_put r /\ ic_avail_out c = ir_left r
  /\ is_hold s = ir_hold r /\ is_bits s = ir_bits r.

(* [N4->U] definition merged *)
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
    ms' = MS (mkR ra (wz (bv_unsigned (ix_sp X) + -256)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             (ix_F X) (ret_pc ra) (ix_fc X) None m' (seg_rom usegs)
    /\ IMEMg (fun X' _ m0 => iframe X' r m0) X (LOAD (inflate_fast (mkW s c r))) m'
    /\ (let c2 := w_c (inflate_fast (mkW s c r)) in
        ic_input c2 = ic_input c /\ arr_len (ic_outbuf c2) = arr_len (ic_outbuf c)
        /\ ic_next_out c <= ic_next_out c2 <= arr_len (ic_outbuf c)
        /\ (forall i, 0 <= i < ic_next_out c2 -> 0 <= arr_get (ic_outbuf c2) i < 256)).

(*         (U, frz-w14,                  ,               ): + `6 <= ic_avail_in c` (inflate's LEN arm calls
   inflate_fast only at have >= 6; ff_ok is loop_ok and does not give it). With the weak xo_ni (frz-w7) next_in may
   be NULL; on the U image the UBSan guard on in + (avail_in - 5) then traps, so no proof exists without it *)
Definition inflate_fast_stmt : Prop :=
  forall (X : ictx) (s : inflate_state) (c : icall) (r : iregs)
         (ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (m : mem),
    IMEM X (mkW s c r) m -> ix_ok X -> ff_restored s c r -> ff_typed X s c r -> ff_ok s c r = true -> 6 <= ic_avail_in c ->
    evt usegs (inflate_fast_post X s c r ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR ra (wz (bv_unsigned (ix_sp X) + -256)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 (wz (il_S (ix_L X))) (wz (ir_out r)) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          (ix_F X) (wz Z_INFFAST) (ix_fc X) None m (seg_rom usegs)).

