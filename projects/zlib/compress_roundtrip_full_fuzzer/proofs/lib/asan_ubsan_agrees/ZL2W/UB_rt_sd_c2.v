(** * ZL2W.UB_rt_sd_c2 — both-image rt_settings_decode, the case of 2 bytes read *)
(* r2 (pc-inflate           ,           s3): the plan S may also sit on the ASan fake arm below lo (the kit's widened rtb_sd_case); this
   lemma is now joined from its four placement files UB_rt_sd_c2_p0 .. p3 (UB_rt_sd_sx) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitA2 UB_rt_settings_decode UB_rt_sd_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require U_rt_settings_decode UB_rt_cur UU_rt_cur U_run_init UB_rt_piece
  UU_rt_piece UA_rt_piece.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shA | solve_load_shC | solve_load_shL | solve_load_shzR psegs
        | solve_load_shzL psegs | sh_guard | solve_load_base | solve_load_image ].

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import UB_rt_sd_sx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import UB_rt_sd_c2_p0 UB_rt_sd_c2_p1 UB_rt_sd_c2_p2 UB_rt_sd_c2_p3.

Lemma sdb_c2 : rtb_sd_case 2.
Proof.
  apply caseP_to_case. intros j Hj.
  destruct j as [|[|[|[|j]]]]; [exact sdb_c2_p0 | exact sdb_c2_p1 | exact sdb_c2_p2 | exact sdb_c2_p3 | exfalso; lia].
Qed.
