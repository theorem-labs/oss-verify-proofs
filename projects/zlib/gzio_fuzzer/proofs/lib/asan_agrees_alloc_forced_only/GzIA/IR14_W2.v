(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_allocate1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 82 of its 98 lines of code are new or changed and 594 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzIA/IR14_W2.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_dkit ZA_kit Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require Import GiReset2 GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require Import IA_Kit IA_Init14S.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ia_solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Local Ltac ck3 := zstep; zstep; zstep.
Local Ltac sl := zstep; if_false.
Local Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [exfalso; lia | clear K].
(** a 32-bit load ([lw] / [lwu]) of a small literal cell *)
Local Ltac zl := zstep; rewrite ?sx32_wz, ?zx32_wz, ?bv_swrap32_id by lia.

(** The stream's last 24 bytes after inflateReset's data_type store ([C4 0] then the 20 bytes [j20]) cut for the adler
    store at 96: GiEnd's [gi_privG] shape (data_type's 8 bytes, adler, the 8 reserved bytes). *)
Lemma ir14_tail_cut : forall segs (m : mem) S pre j20,
  rw_cells segs m S (pre ++ [C4 (wz 0); CB 20 j20]) ->
  rw_cells segs m S (pre ++ [CB 8 (le4 (wz 0) ++ firstn 4 j20); CB 8 (firstn 8 (skipn 4 j20)); CB 8 (skipn 12 j20)]).
Proof.
  intros segs m S pre j20 H. pose proof H as [[W _] _].
  apply cells_wf_app in W. destruct W as [W1 W2]. cbn [cells_wf cell_wf] in W2. destruct W2 as [_ [L _]].
  eapply ia14_cells_recast; [exact H| |].
  - apply cells_wf_app. split; [exact W1|]. cbn [cells_wf cell_wf].
    rewrite length_app, !length_firstn, !length_skipn, L. cbn. repeat split.
  - rewrite !cells_bytes_app. f_equal. cbn [cells_bytes cbytes]. rewrite !app_nil_r, <- !app_assoc. f_equal.
    replace (skipn 12 j20) with (skipn 8 (skipn 4 j20)) by (rewrite skipn_skipn; reflexivity).
    rewrite firstn_skipn. apply firstn_skipn.
Qed.

Section IRW2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ir14_w2 : ir14_w2S RT.
Proof using AF.
  unfold ir14_w2S. intros until m.
  intros LO LOS SPH RS1 RS2 RS3 RS4 RG1 RG2 BLK MI HA LOW ING INA ST FR CELLS GA TL.
  unfold IA14_IRESET_RA_MEMSET, ir14_saved in *.
  unfold ZA_SEGTOP in RS3. destruct BLK as (A0 & A8 & ALO & SA).
  replace (spr - 144) with (spr + -144) in * by lia.
  pose proof ST as (STa & STb & _).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range A ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (EU : bv_unsigned (wz spr) = spr) by (apply unsigned_lit; lia).
  assert (EU144 : bv_unsigned (wz (spr + -144)) = spr + -144) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(spr + -144, spr); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(spr + -144, spr); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] m m' ->
                          wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists Sg, ng; split; [exact ING| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists A, 7176; split; [exact INA| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  apply (ir14_tail_cut asegs m S
           (zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0)]))
    in CELLS.
  unfold zs_pub, ZA_ZCALLOC, ZA_ZCFREE in CELLS. cbn [app] in CELLS.
  unfold ia14_scal in GA. unfold ia_tail14 in TL.
  zhide.
  (* wrap (6) non-zero: adler := wrap & 1 *)
  ck3. sl. zl. zstep; try brF.
  zstep. ck3. sl. zstep. zs.
  (* mode := HEAD *)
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
  (* sane := 1; back := -1 *)
  ck3. sl. zstep. zs.
  zstep. ck3. sl. zstep. zstep. zs.
  (* mv a0,a2; the 13 restores; add sp,sp,144 *)
  zstep.
  do 13 lstep. lstep.
  release_frame FR ST spr.
  (* ret *)
  lstep.
  apply evt_done. eexists. split; [unfold ia_ret_fc; do 15 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [unfold ir14_strm4, gi_privG, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact CELLS|].
  split; [unfold ia14_scal; exact GA| unfold ia_tail14; exact TL].
Qed.

End IRW2.
