(* reloc-zl14c 863b48ee9a8174105890b24ecb159041 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_a_dist.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_MATCH1 RefInflateA_DISTEXT RefInflateSafeOK2 RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST RefInflateSafeOK InffastMem RefInflateA_LENEXT RefInflateA_LEN1 RefInflateA_LEN RefInflateA_TABLE RefInflateSafeOK3.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_bkit ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Z_infl_t_kitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.

Definition PC_TABLE_P : Z := 0x9e640.
Definition PC_TABLE_J : Z := 0x9ec5c.

Lemma tb_f1 : forall h, Z.land h 31 = h mod 2^5.
Proof. intros h. change 31 with (Z.ones 5). apply Z.land_ones. lia. Qed.
Lemma tb_f2 : forall h, 0 <= h < 2^64 -> Z.land (h ≪ 54) 18446744073709551615 ≫ 59 = h mod 2^10 / 2^5.
Proof.
  intros h H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2^64) with 18446744073709551616 in *. change (2^54) with 18014398509481984. change (2^59) with 576460752303423488.
  change (2^10) with 1024. change (2^5) with 32. Z.div_mod_to_equations. lia.
Qed.
Lemma tb_f3 : forall h, 0 <= h < 2^64 -> Z.land (h ≪ 50) 18446744073709551615 ≫ 60 = h mod 2^14 / 2^10.
Proof.
  intros h H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2^64) with 18446744073709551616 in *. change (2^50) with 1125899906842624. change (2^60) with 1152921504606846976.
  change (2^14) with 16384. change (2^10) with 1024. Z.div_mod_to_equations. lia.
Qed.
Lemma tb_ranges : forall h, 0 <= h mod 2^5 < 32 /\ 0 <= h mod 2^10 / 2^5 < 32 /\ 0 <= h mod 2^14 / 2^10 < 16.
Proof. intros h. change (2^5) with 32. change (2^10) with 1024. change (2^14) with 16384. Z.div_mod_to_equations. lia. Qed.

Section A_TABLE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition TBQ (X : ictx) (r1 : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h26 q = wz (il_NI (ix_L X) + ir_next r1) /\ h20 q = wz (ir_have r1) /\ h12 q = wz (ir_bits r1) /\ h23 q = wz (ir_hold r1).

Section Table.
Variable flush : Z.
Hypothesis LLCORE : lenlens_coreA RT flush.

Definition TPOST (X : ictx) (Σ : rts RT) (w : iw) : machine_state -> Prop := fun ms' =>
  (IPOST RT X Σ (arm_TABLE ivar_ref flush w) ms' /\ PATI X (wof (arm_TABLE ivar_ref flush w)))
  \/ (exists w2 q', arm_TABLE ivar_ref flush w = arm_LENLENS ivar_ref flush w2 /\ ILOOPk RT X w2 Σ PC_LL_J q' ms'
        /\ LLE X (w_s w2) (w_r w2) q'
        /\ WINV w2 /\ ATY (w_s w2) /\ PATI X w2 /\ is_mode (w_s w2) = LENLENS).

End Table.
End A_TABLE.
