(** * ZL2W.RtTopUProof — the UBSan internal top PROVED, and ZTOPU from the instance alone (       ,           ,
              s4: "        takes ... ZTOPU, the UBSan internal top at every fuel").  NEW.
    - [main_rtu_top_proof]: RtTopUStmt.main_rtu_top_stmt (statement         fit-checked at       ), by the relocated
      UBSan driver chain's W5U/UR/Drv_rt_closed.main_rt_closed (plain's W5P/P cone moved to the UBSan image by
      byte-verified shifts,                         ). Its m3 premise and stack bounds are RtTopUStmt's word for word
      up to delta (W5U/UR/Fuzz_rt.m3_inst_stmt's body is m3u_inst_stmt's; RT_FUZZ_STACK = RT_FUZZ_STACK_U), and its
      conclusion W5U/UR/Driver_iface.rmain_stmt is rmain_stmtU up to delta (cli.c's read_stage StageU.pstageU =
      PSTAGE_U =        ; W5U/UR/Target_rt.run_g is W5P/P/Target_rt.run_g's text);
    - [ztopu_of_instance]: RtWireU's premise ZTOPU from m3 at the instance's stacks (RtM3UInstStkM's conclusion form)
      alone, through RtTopUGlue.rmain_u_of_top. *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtTopUStmt RtTopUGlue RtStkInstU RtCuSpec RtWireU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Drv_rt_closed.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Target_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.
Open Scope Z_scope.

(* kitfix4 alias stage: Module US := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtTopUStmt expanded *)

Theorem main_rtu_top_proof : forall {CE__ : Ceiling} {RN__ : RunRnd} (cu : list Z -> Z -> Z * list Z * Z)
    (u2win : list Z -> Z -> bool), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtTopUStmt.main_rtu_top_stmt cu u2win.
Proof.
  intros CE RN cu u2win. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtTopUStmt.main_rtu_top_stmt.
  intros fuel cstk hstk fcstk M3I CST HST FST.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Drv_rt_closed.main_rt_closed CE RN cu u2win fuel cstk hstk fcstk
           M3I CST HST FST).
Qed.

(** ZTOPU (RtWireU's premise, word for word) from m3 at the instance's stacks *)
Theorem ztopu_of_instance :
  (forall (CE : Ceiling) (RN : RunRnd),
     @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtTopUStmt.m3u_inst_stmt CE RN OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCuSpec.cu_spec
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCuSpec.u2win_spec
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtStkInstU.cstk_instU
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtStkInstU.hstk_instU
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtStkInstU.fcstk_instU) ->
  forall (CE : Ceiling) (RN : RunRnd) (fuel : nat),
    @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtTopUStmt.rmain_stmtU CE RN (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireU.rtu_run (CE__ := CE) fuel).
Proof.
  intros M3 CE RN fuel.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtTopUGlue.rmain_u_of_top CE RN
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCuSpec.cu_spec
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCuSpec.u2win_spec
           (main_rtu_top_proof _ _) (M3 CE RN) fuel).
Qed.
