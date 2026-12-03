(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_allocate3L.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 131 of its 151 lines of code are new or changed and 456 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzIB/IR14_W2.v of this fuzz target, with its module paths changed. *)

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
Local Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [clear K | exfalso; lia].
Local Ltac nt := first [ if_false | brF ].
Local Ltac tk := first [ brT | ifT ].
(** a 32-bit load ([lw] / [lwu]) of a small literal cell *)
Local Ltac zl := zstep; rewrite ?sx32_wz, ?zx32_wz, ?bv_swrap32_id by lia.

(** The IR14_W1 mode-check pieces: [lw] of mode HEAD (16180), [addw] with -16180, the bound check falls through *)
Lemma ir14b2_swrap32_sub : forall x k c, c = 18446744073709551616 - k -> 0 <= k < 2^31 -> - 2^31 <= x - k < 2^31 ->
  bv_swrap 32 (x + c) = x - k.
Proof.
  intros x k c -> Hk H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in H, Hk. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
Local Ltac ir_br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Local Ltac ir_br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with false; [cbv iota| symmetry; ir_br_norm; solve_cond_rec] end.
Local Ltac ir_mode_head := zstep; try (rewrite (sx32_wz 16180) by lia).
Local Ltac ir_mode_sub := try (rewrite (ir14b2_swrap32_sub 16180 16180 _ eq_refl) by lia).
Local Ltac ir_nt := first [ ir_br_false | nt ].

(** The stream after inflateReset: data_type (4 bytes, now 0) and its pad as GiEnd's 8-byte [jdt]; adler 0; the 8
    reserved bytes. *)
Lemma ir14b_strm_recast : forall segs (m : mem) S ni ai no ao p1 p2 A P R,
  rw_cells segs m S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz 0); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz 0);
                     C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0);
                     C4 (wz 0); CB 4 P; C8 (wz 0); CB 8 R] ->
  rw_cells segs m S (zs_pub ni ai 0 no ao 0 p1 p2 ++ gi_privG ZA_ZCALLOC ZA_ZCFREE A (le4 (wz 0) ++ P) R).
Proof.
  intros segs m S ni ai no ao p1 p2 A P R H. pose proof H as [[W _] _]. cbn [cells_wf cell_wf] in W.
  destruct W as (_ & _ & L1 & _ & _ & _ & L2 & _ & _ & _ & _ & _ & _ & _ & L3 & _ & L4 & _).
  eapply ia14_cells_recast; [exact H| |].
  - unfold zs_pub, gi_privG. cbn [app cells_wf cell_wf]. rewrite length_app, length_le4, L3.
    repeat split; assumption.
  - unfold zs_pub, gi_privG. cbn [app cells_bytes cbytes]. rewrite <- !app_assoc. reflexivity.
Qed.

Section IRW2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ir14_w2 : ir14_w2S RT.
Proof using AF.
  unfold ir14_w2S. intros until m.
  intros LO LOS SPH RS1 RS2 RS3 RS4 RG1 RG2 BLK STK CC MI HA LOW ING INA CELLS GA TL.
  unfold IA14_IRESET in *.
  unfold ZA_SEGTOP in RS3. destruct BLK as (A0 & A8 & ALO & SA).
  replace (spr - 144) with (spr + -144) by lia.
  pose proof STK as (STa & STb & _).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range A ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (EU : bv_unsigned (wz spr) = spr) by (apply unsigned_lit; lia).
  assert (EU144 : bv_unsigned (wz (spr + -144)) = spr + -144) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(spr + -144, spr); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(spr + -144, spr); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] m m' ->
                          wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists Sg, ng; split; [exact ING| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists A, 7176; split; [exact INA| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  (* the stream's last 24 bytes cut at data_type (4), its pad (4), adler (8), the reserved bytes (8) *)
  unfold ia14_strm2 in CELLS.
  apply (rw_cells_split_CB bsegs m S
           (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0)])
           24 jrest [] [4; 4; 8; 8]%nat) in CELLS; [| reflexivity].
  unfold zs_pub, ZA_ZCALLOC, ZA_ZCFREE in CELLS. cbn [mk_CB_cells app] in CELLS.
  unfold ia14_scal in GA. unfold ia_tail14 in TL.
  carve_frame 144%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 144 _ [] [40; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  (* add sp,sp,-144; the 13 saves *)
  zstep. do 13 zstep.
  (* li s0,-2; beqz a0; UBSan: strm 8-aligned *)
  zstep. zstep; try nt. zstep; try ia_al8 S. zstep; try nt.
  (* auipc; ld a1 (the shadow-offset GOT cell); ld s7 *)
  zstep. zstep. clear G1. zstep.
  (* inflateStateCheck: zalloc, zfree, state non-NULL *)
  zstep. ck3. sl. zstep. zstep; try nt.
  zstep. ck3. sl. zstep. zstep; try nt.
  zstep. ck3. sl. zstep. zstep; try nt.
  (* UBSan: state 8-aligned; its shadow; state->strm == strm *)
  zstep; try ia_al8 A. zstep; try nt.
  ck3. sl. zstep. zstep; try nt.
  (* mode in [HEAD, HEAD + 32) *)
  zstep. ck3. sl.
  ir_mode_head. zstep. zstep. zstep. ir_mode_sub. zstep. zstep; try ir_nt.
  (* inflateReset2(strm, state->wbits): state reloaded, non-NULL, 8-aligned *)
  zstep. sl. zstep. zstep; try nt. zstep; try ia_al8 A. zstep; try nt.
  (* wbits (68) and reqbits (64), each after its shadow: equal, so no window free *)
  zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zstep. zstep. zl. sl. zl. zstep; try tk.
  (* wrap := reqwrap *)
  zstep. ck3. sl.
  zstep. ck3. zl. sl. zs.
  (* wsize, whave, wnext := 0 *)
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  (* inflateResetKeep: inflateStateCheck again *)
  zstep. sl. zstep. zstep; try nt.
  zstep. sl. zstep. zstep; try nt.
  zstep. sl. zstep. zstep; try nt.
  zstep; try ia_al8 A. zstep; try nt.
  ck3. sl. zstep. zstep; try nt.
  zstep. zstep. zstep. zstep. sl.
  ir_mode_head. zstep. ir_mode_sub. zstep. zstep; try ir_nt.
  (* total := 0; total_out := 0; total_in := 0; msg := NULL; data_type := 0 *)
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  (* wrap (6) non-zero: adler := wrap & 1 = 0 *)
  zstep. ck3. sl. zl. zstep; try nt.
  zstep. ck3. sl. zstep. zs.
  (* mode := HEAD (its shadow: a4 = A + 8's) *)
  zstep. sl. zstep. zstep. zstep. zs.
  (* last := 0 *)
  ck3. sl. zs.
  (* havedict := 0 *)
  zstep. ck3. sl. zs.
  (* flags := -1 *)
  zstep. ck3. sl. zstep. zstep. zs.
  (* dmax := 32768 *)
  ck3. sl. zstep. zstep. zs.
  (* head := NULL *)
  ck3. sl. zs.
  (* hold := 0, bits := 0 *)
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  (* next := codes; distcode := codes *)
  zstep. ck3. sl. zstep. zstep. zs.
  ck3. sl. zs.
  (* lencode := codes *)
  zstep. ck3. sl. zstep. zstep. zstep. zs.
  (* sane := 1; back := -1 (li s0,0 for Z_OK) *)
  ck3. sl. zstep. zs.
  zstep. ck3. sl. zstep. zstep. zs.
  (* mv a0,s0; the 13 restores; add sp,sp,144 *)
  zstep.
  do 13 lstep. lstep.
  release_frame FR STK spr.
  (* ret *)
  lstep.
  apply evt_done. eexists. split; [unfold ia_ret_fc; do 15 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|].
  split; [do 2 eexists; apply ir14b_strm_recast; exact CELLS|].
  split; [unfold ia14_scal; exact GA| unfold ia_tail14; exact TL].
Qed.

End IRW2.
