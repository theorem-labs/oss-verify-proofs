(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                         md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                         md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_infl_t_iface.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 5d5ff1407a1e077d19b874c1fadddc61 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LEN1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition PC_LENLENS_E : Z := (symaddr (Symbols.Plain.s_inflate + 0x67c)%Z).
Definition PC_CODELENS_E : Z := (symaddr (Symbols.Plain.s_inflate + 0x7c8)%Z).

Definition lenlens_core_stmt (flush : Z) : Prop := forall X w q ms,
  ix_flush X = flush -> ILOOPg X w PC_LENLENS_E q ms ->
  sc12 q = wz (is_ncode (w_s w)) -> sc15 q = wz (is_have (w_s w)) -> sc26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = LENLENS ->
  evt psegs (fun ms' => IPOST X (arm_LENLENS ivar_ref flush w) ms' /\ PATG X (wof (arm_LENLENS ivar_ref flush w))) ms.

Definition codelens_core_stmt (flush : Z) : Prop := forall X w q ms,
  ix_flush X = flush -> ILOOPg X w PC_CODELENS_E q ms ->
  sc13 q = wz (is_have (w_s w)) -> sc26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = CODELENS ->
  evt psegs (fun ms' => IPOST X (arm_CODELENS ivar_ref flush w) ms' /\ PATG X (wof (arm_CODELENS ivar_ref flush w))) ms.

Definition len__core_stmt : Prop := forall X w x8 x12 ms,
  ILOOP X w PC_LEN_ x8 x12 ms -> ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = LEN_ ->
  evt psegs (fun ms' => IPOST X (arm_LEN_ ivar_ref w) ms' /\ PATG X (wof (arm_LEN_ ivar_ref w))) ms.

Definition PC_LENEXT_NB : Z := (symaddr (Symbols.Plain.s_inflate + 0x20c)%Z).
Definition PC_LENEXT_OFF : Z := (symaddr (Symbols.Plain.s_inflate + 0x1690)%Z).
Definition PC_DISTEXT_E : Z := (symaddr (Symbols.Plain.s_inflate + 0x183c)%Z).

Definition len_core_stmt : Prop := forall X w x8 x12 ms,
  ILOOP X w PC_LEN x8 x12 ms -> ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = LEN ->
  evt psegs (fun ms' => IPOST X (arm_LEN ivar_ref w) ms' /\ PATG X (wof (arm_LEN ivar_ref w))) ms.

Definition lenext_core_on_stmt : Prop := forall X w q ms,
  ILOOPg X w PC_LENEXT_NB q ms -> sc13 q = wz (is_extra (w_s w)) -> sc26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = LENEXT -> is_extra (w_s w) <> 0 ->
  evt psegs (fun ms' => IPOST X (arm_LENEXT ivar_ref w) ms' /\ PATG X (wof (arm_LENEXT ivar_ref w))) ms.

Definition lenext_core_off_stmt : Prop := forall X w q ms,
  ILOOPg X w PC_LENEXT_OFF q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = LENEXT -> is_extra (w_s w) = 0 ->
  evt psegs (fun ms' => IPOST X (arm_LENEXT ivar_ref w) ms' /\ PATG X (wof (arm_LENEXT ivar_ref w))) ms.

Definition dist_core_stmt : Prop := forall X w x8 x12 ms,
  ILOOP X w PC_DIST x8 x12 ms -> ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = DIST ->
  evt psegs (fun ms' => IPOST X (arm_DIST ivar_ref w) ms' /\ PATG X (wof (arm_DIST ivar_ref w))) ms.

Definition distext_core_stmt : Prop := forall X w q ms,
  ILOOPg X w PC_DISTEXT_E q ms -> sc13 q = wz (is_extra (w_s w)) -> sc26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = DISTEXT ->
  evt psegs (fun ms' => IPOST X (arm_DISTEXT ivar_ref w) ms' /\ PATG X (wof (arm_DISTEXT ivar_ref w))) ms.

Definition match_core_stmt : Prop := forall X w x8 x12 ms,
  ILOOP X w PC_MATCH x8 x12 ms -> ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = MATCH ->
  evt psegs (fun ms' => IPOST X (arm_MATCH ivar_ref w) ms' /\ PATG X (wof (arm_MATCH ivar_ref w))) ms.

Definition len_fast_stmt : Prop := forall X s c r x8 x12 ms,
  ILOOP X (mkW s c r) PC_LEN x8 x12 ms -> ix_ok X -> WINV (mkW s c r) -> PATG X (mkW s c r) -> is_mode s = LEN ->
  6 <= ir_have r -> 258 <= ir_left r -> ir_bits r < 8 ->
  evt psegs (fun ms' => IPOST X (lf_res s c r) ms' /\ PATG X (wof (lf_res s c r))) ms.

Definition copy__core_stmt : Prop := forall X w x8 x12 ms,
  ILOOP X w PC_COPY_ x8 x12 ms -> ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = COPY_ ->
  evt psegs (fun ms' => IPOST X (arm_COPY_ w) ms' /\ PATG X (wof (arm_COPY_ w))) ms.
