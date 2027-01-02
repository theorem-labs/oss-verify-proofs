(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_deallocate.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 73 of its 90 lines of code are new or changed and 785 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzIB/IA14_W1.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require Import GiReset2 GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzIB Require Import IA_Kit IA_Init14S.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ia_solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Local Ltac ck3 := zstep; zstep; zstep.
Local Ltac sl := zstep; if_false.
Local Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [exfalso; lia | clear K].
(** a branch not taken *)
Local Ltac nt := first [ if_false | brF ].

(** hides a disjunction from lia *)
Definition ia14_w1_box (P : Prop) : Prop := P.

Section W1.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ii14_w1 : ii14_w1S RT.
Proof using AF.
  unfold ii14_w1S. intros until m. intros CTX STK CC MI HA LOW ING VB VBOK VBY CELLS.
  unfold IA14_INFLATE_INIT2, IA14_RA_ZALLOC, IA14_ZVERSION, e_malloc, ia14_saved in *.
  destruct CTX as (LO & LOS & SPH & RS1 & RS2 & RS3 & RS4 & RG1 & RG2). unfold ZA_SEGTOP in RS3.
  replace (sp - 80) with (sp + -80) by lia.
  pose proof STK as (STa & STb & _).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range 142848 ltac:(lia)) as SRV. unfold SHB, K_HIGH_SHADOW_hi in SRV.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU80 : bv_unsigned (wz (sp + -80)) = sp + -80) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp + -80, sp); (S + 48, S + 88)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(sp + -80, sp); (S + 48, S + 88)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists Sg, ng. split; [exact ING| lia]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  change (ia14_w1_box (bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8)) in VBOK.
  unfold ia14_strm0, zs_pub in CELLS. cbn [app] in CELLS.
  carve_frame 80%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  (* add sp,sp,-80; the 10 saves *)
  zstep. do 10 zstep.
  (* li s4,-6; beqz a2 *)
  zstep. zstep. brF.
  (* auipc; ld a4 (the shadow-offset GOT cell); ld s5 *)
  zstep. zstep. clear G1. zstep.
  (* the version's shadow byte *)
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (VBR : ov_read_bytes bsegs mm (wz (Z.shiftr 142848 3 + SHB)) 1 = Some [vb])
      by (apply (ro_cells_read_at bsegs mm (shad 142848) [C1 vb] 0%nat (C1 vb) 1);
          [exact VB| reflexivity| reflexivity| unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia]) end.
  zstep. clear VBR VB. unfold ia14_w1_box in VBOK. assert (BB : bv_unsigned vb < 128) by lia. rewrite (sxb_small vb) by lia.
  zstep.
  destruct VBOK as [H0 | H1];
    [ rewrite H0; if_false
    | ifT; zstep; change (Z.land 142848 7) with 0; zstep; ifT_s ].
  (* stream_size 112, version[0] '1', strm non-NULL *)
  all: zstep; zstep; try brF.
  all: zstep; zstep; zstep; try brF.
  all: zstep; try brF.
  (* UBSan: strm 8-aligned *)
  all: zstep; try ia_al8 S; zstep; try nt.
  (* msg = NULL *)
  all: zstep; ck3; sl; zs.
  (* zalloc == 0: zalloc = zcalloc (auipc + add), opaque = NULL *)
  all: zstep; ck3; sl; zstep; zstep; zstep; try nt.
  all: zstep; sl; zstep; zstep; zs.
  all: ck3; sl; zs.
  (* zfree == 0: zfree = zcfree (auipc + add) *)
  all: zstep; ck3; sl; zstep; zstep; try nt.
  all: zstep; sl; zstep; zstep; zs.
  (* the reloaded shadow byte of zalloc; mv s8,a0; opaque's shadow *)
  all: zstep; sl.
  all: zstep; ck3; sl.
  (* mv s4,a1; ld zalloc; ld opaque; lui; addw 7176; li 1; mv; jalr *)
  all: zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep.
  (* zcalloc: mul; sll; srl; j malloc's trampoline *)
  all: zstep; zstep; zstep; zstep.
  all: apply evt_done; do 5 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact STK|]; split; [exact FR|].
  all: unfold ia14_strm1, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact CELLS.
Qed.

End W1.
