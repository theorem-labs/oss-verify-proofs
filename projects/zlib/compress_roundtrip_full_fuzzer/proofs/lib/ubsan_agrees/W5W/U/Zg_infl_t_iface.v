(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W at 1.4 (                  , DEV;                     ): the 1.3.1 W5W text W5W/Zg_infl_t_iface.v re-based onto route Z's 1.4 W5U/U text W5U/Zg_infl_t_iface.v by declaration blocks (base = the 1.3.1 U text W5V/Zg_infl_t_iface.v). NOT A DELIVERABLE until checked. *)
(* W5W (                  , the UBSan bridge):        's N4 step (W5N/P/Zg_infl_t_iface.v md5                                  over W5R/P/Zg_infl_t_iface.v) on W5V/U/Zg_infl_t_iface.v md5                                 , by declaration blocks: blocks N4 left as they were keep W5V's text (KReplay records); blocks N4 changed are W5N's, renamed to the U trees and marked [N4->U] (                 r2). *)
(* W5V (                  , the UBSan bridge): copy of                         md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* w5u-carry (       ): U/Zg_infl_t_iface.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_t_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_a_dist1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_a_distext.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_a_lenext.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_LEN1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs2.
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
Definition lenlens_core_stmt (flush : Z) : Prop := forall X w q ms,
  ix_flush X = flush -> ILOOPh X w PC_LENLENS_E q ms ->
  h17 q = wz (is_have (w_s w)) -> h14 q = wz (il_NI (ix_L X) + ir_next (w_r w)) -> h12 q = wz (ir_have (w_r w)) ->
  h9 q = wz (il_NO (ix_L X) + ir_put (w_r w)) -> h11 q = wz (ix_flush X) -> h13 q = wz (il_S (ix_L X)) ->
  h18 q = wz (ir_bits (w_r w)) -> h22 q = wz (ir_hold (w_r w)) ->
  ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = LENLENS ->
  evt usegs (fun ms' => IPOST X (arm_LENLENS ivar_ref flush w) ms' /\ PATG X (wof (arm_LENLENS ivar_ref flush w))) ms.
Definition codelens_core_stmt (flush : Z) : Prop := forall X w q ms,
  ix_flush X = flush -> ILOOPh X w PC_CODELENS_E q ms ->
  h9 q = wz (il_NO (ix_L X) + ir_put (w_r w)) -> h10 q = wz (-2) -> h18 q = wz (ir_bits (w_r w)) -> h22 q = wz (ir_hold (w_r w)) ->
  h24 q = wz (ir_have (w_r w)) -> h25 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = CODELENS ->
  evt usegs (fun ms' => IPOST X (arm_CODELENS ivar_ref flush w) ms' /\ PATG X (wof (arm_CODELENS ivar_ref flush w))) ms.
Definition len__core_stmt : Prop := forall X w x26 x12 ms,
  ILOOP X w PC_LEN_ x26 x12 ms -> ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = LEN_ ->
  evt usegs (fun ms' => IPOST X (arm_LEN_ ivar_ref w) ms' /\ PATG X (wof (arm_LEN_ ivar_ref w))) ms.
Definition len_core_stmt : Prop := forall X w q ms,
  ILOOPh X w PC_LEN q ms -> DE X (w_r w) q -> h13 q = wz (il_S (ix_L X)) -> ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = LEN ->
  evt usegs (fun ms' => IPOST X (arm_LEN ivar_ref w) ms' /\ PATG X (wof (arm_LEN ivar_ref w))) ms.
Definition lenext_core_on_stmt : Prop := forall X w q ms,
  ILOOPh X w PC_LENEXT_NB q ms -> LXE X (w_s w) (w_r w) q ->
  ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = LENEXT -> is_extra (w_s w) <> 0 ->
  evt usegs (fun ms' => IPOST X (arm_LENEXT ivar_ref w) ms' /\ PATG X (wof (arm_LENEXT ivar_ref w))) ms.
Definition lenext_core_off_stmt : Prop := forall X w q ms,
  ILOOPh X w PC_LENEXT_OFF q ms -> LXO X (w_r w) q ->
  ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = LENEXT -> is_extra (w_s w) = 0 ->
  evt usegs (fun ms' => IPOST X (arm_LENEXT ivar_ref w) ms' /\ PATG X (wof (arm_LENEXT ivar_ref w))) ms.
Definition dist_core_stmt : Prop := forall X w q ms,
  ILOOPh X w PC_DIST q ms -> DE X (w_r w) q -> ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = DIST ->
  evt usegs (fun ms' => IPOST X (arm_DIST ivar_ref w) ms' /\ PATG X (wof (arm_DIST ivar_ref w))) ms.
Definition distext_core_stmt : Prop := forall X w q ms,
  ILOOPh X w PC_DISTEXT_E q ms -> DXE X (w_s w) (w_r w) q ->
  ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = DISTEXT ->
  evt usegs (fun ms' => IPOST X (arm_DISTEXT ivar_ref w) ms' /\ PATG X (wof (arm_DISTEXT ivar_ref w))) ms.
Definition match_core_stmt : Prop := forall X w x26 x12 ms,
  ILOOP X w PC_MATCH x26 x12 ms -> ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = MATCH ->
  evt usegs (fun ms' => IPOST X (arm_MATCH ivar_ref w) ms' /\ PATG X (wof (arm_MATCH ivar_ref w))) ms.
Definition len_fast_stmt : Prop := forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_LEN q ms -> DE X r q -> h13 q = wz (il_S (ix_L X)) -> ix_ok X -> WINV (mkW s c r) -> PATG X (mkW s c r) -> is_mode s = LEN ->
  6 <= ir_have r -> 258 <= ir_left r -> ir_bits r < 8 ->
  evt usegs (fun ms' => IPOST X (lf_res s c r) ms' /\ PATG X (wof (lf_res s c r))) ms.
Definition copy__core_stmt : Prop := forall X w x26 x12 ms,
  ILOOP X w PC_COPY_ x26 x12 ms -> ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = COPY_ ->
  evt usegs (fun ms' => IPOST X (arm_COPY_ w) ms' /\ PATG X (wof (arm_COPY_ w))) ms.

