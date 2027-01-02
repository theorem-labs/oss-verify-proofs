(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_infl_a_lenfast.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 41 of its 47 lines of code are new or changed and 140 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Frame.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate Inftrees ItableModel RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateA_LEN1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs RT_iface D_defs D_kit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_env ZA_ienv ZA_itab_kit Z_dimgA Z_iimgA Z_infl_ifaceA Z_infl_defsA Z_infl_c_kitA Z_infl_t_kitA Z_infl_a_copydefA Zg_infl_defsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).


Section TKG.
Variable RT : rt_sig.

Definition core_stmtG (M PC : Z) (arm : iw -> ares unit) : Prop := forall X w Σ q ms,
  ILOOPh RT X w Σ PC q ms -> hhome X (w_r w) q ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm w) ms' /\ PATG X (wof (arm w))) ms.

Definition core_cpsG (flush M PC : Z) (E : ictx -> inflate_state -> iregs -> iscrh -> Prop) (arm : iw -> ares unit) (cost : Z) : Prop :=
  forall X w Σ PMc q ms,
  fdfs_only PMc -> mat_stable PMc -> ix_flush X = flush ->
  ILOOPk RT X w Σ PC q ms -> E X (w_s w) (w_r w) q ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M -> cost <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' cost /\ ASTA RT Σ' PMc (fun ms' => IPOST RT X Σ' (arm w) ms' /\ PATG X (wof (arm w))) cf).

Definition lenlens_coreG (flush : Z) : Prop := core_cpsG flush LENLENS PC_LL_J LLE (arm_LENLENS ivar_ref flush) 3.

Definition codelens_coreG (flush : Z) : Prop := forall X w Σ PMc q ms,
  fdfs_only PMc -> mat_stable PMc -> ix_flush X = flush ->
  ILOOPh RT X w Σ PC_CODELENS q ms -> CLE X (w_r w) q ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = CODELENS -> 2 <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' 2 /\ ASTA RT Σ' PMc (fun ms' => IPOST RT X Σ' (arm_CODELENS ivar_ref flush w) ms' /\ PATG X (wof (arm_CODELENS ivar_ref flush w))) cf).

Definition len__coreG : Prop := core_stmtG LEN_ PC_LEN_ (arm_LEN_ ivar_ref).


Definition len_coreG : Prop := core_stmtG LEN PC_LEN (arm_LEN ivar_ref).
Definition dist_coreG : Prop := core_stmtG DIST PC_DIST (arm_DIST ivar_ref).
Definition match_coreG : Prop := core_stmtG MATCH PC_MATCH (arm_MATCH ivar_ref).

Definition len_fastG : Prop := forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_LEN q ms -> hhome X r q ->
  ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> ATY s -> PATG X (mkW s c r) -> is_mode s = LEN ->
  6 <= ir_have r -> 258 <= ir_left r ->
  (* 1.4 takes the fast path only when bits < 8 (0x9f294), as the plain 1.4 kit *)
  ir_bits r < 8 ->
  evt bsegs (fun ms' => IPOST RT X Σ (lf_res s c r) ms' /\ PATG X (wof (lf_res s c r))) ms.

End TKG.
