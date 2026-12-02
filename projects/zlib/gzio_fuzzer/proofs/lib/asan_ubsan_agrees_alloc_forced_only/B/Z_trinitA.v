(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_lift.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 85 of its 106 lines of code are new or changed and 481 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trinitA.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit Zlib_iface D_libiface L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_env Z_dimgA ZA_trkit Z_trees_iface Z_trinitA_w.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RetF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section TI.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition init_block_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (s : deflate_state) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> tp = wz TP_A ->
  DST haI bsegs m L s -> denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_TRINIT_STACK <= bv_unsigned sp ->
  FP.frm0 fc ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_INIT_BLOCK m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
            [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE)] 0 m
            (fun _ m' => DST haI bsegs m' L (init_block s))).

Local Ltac ul := unfold ZA_TRINIT_STACK in *; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Lemma init_block_proofA : init_block_cpsA.
Proof using AF.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s lo FDO MST -> ETP ST ENV LOR FCZ.
  intros T c Hc Hk.
  pose proof ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm].
  pose proof (st_lay _ _ _ _ _ _ ST) as LAY.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  assert (LO16 : lo + 16 <= bv_unsigned sp) by ul.
  pose proof (ib_w RT AF Σ L LAY INs s lo ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                ST MI (af_client_consts RT AF Σ m HA) HA LOW LV STK LO16 TOP) as W.
  unfold ZA_INIT_BLOCK in Hc. change 691892 with Z_trinitA_w.ZA_INIT_BLOCK in Hc.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m1 & -> & MU1 & WM1 & MI1 & ST1 & DST1) & Hc1'). clear Hc1.
  apply Hk. exists Σ. split; [| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity|]; lia]]]].
  eapply ASTA_conseq; [exact Hc1'|]. intros ms <-. exists v0, m1.
  split; [unfold ret_stF; rewrite ETP; do 15 eexists; exists (mkFc fc FCZ); reflexivity|].
  split.
  { split; [| split; [exact MI1| split; [exact WM1| exact ST1]]].
    apply (ART_of_munch RT AF Σ m m1 _ lo HA LOW MU1 WM1).
    apply wclient_cons; [intros x Hx; left; ul|]. apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)| apply wclient_nil]. }
  split; [| exact DST1].
  intros a Ha Ho. exact (MU1 a Ho).
Qed.

Lemma denvA_munch : forall (Σ : rts RT) (m m' : mem) L sp lo W,
  denvA RT Σ m L sp lo -> dlay_okA haI L -> munch W m m' -> wmono bsegs m m' -> mem_inv bsegs m' -> stk bsegs m' lo sp ->
  wclient W (rt_live RT Σ) (rt_frames RT Σ) lo -> disjoint_from W (shad (dl_S L)) 14 -> (forall x, in_ranges LIB_FP x -> outside W x) ->
  denvA RT Σ m' L sp lo.
Proof using AF.
  intros Σ m m' L sp lo W [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm] LAY MU WM MI' STK' WC D DL.
  constructor; try assumption.
  - exact (ART_of_munch RT AF Σ m m' W lo HA LOW MU WM WC).
  - exact (zsh_munch bsegs W m m' (dl_S L) 14 ZS MU D).
  - exact (LIB_A_of_munch m m' W LIBm MU DL).
Qed.

Theorem tr_init_proofA : init_block_cpsA -> tr_init_cpsA RT.
Proof using AF.
  intros IB Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s lo FDO MST -> ETP ST ENV LOR FCZ.
  intros T c Hc Hk.
  pose proof ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm].
  assert (LAY : dlay_okA haI L) by (destruct ST; assumption).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  pose proof (la_zs _ _ LAY) as SHs. unfold sh_apart in SHs. pose proof (shad_range (dl_S L) ltac:(lia)) as SHR.
  assert (LO16 : lo + 16 <= bv_unsigned sp) by ul.

  pose proof (ti_w RT AF Σ L LAY INs s lo ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                ST MI (af_client_consts RT AF Σ m HA) HA LOW LV STK LO16 TOP) as W.
  unfold ZA_TR_INIT in Hc. change 691472 with Z_trinitA_w.ZA_TR_INIT in Hc.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (b1 & b2 & b4 & b5 & m1 & -> & MU1 & WM1 & MI1 & ST1 & DST1) & Hc1'). clear Hc1.
  assert (ENV1 : denvA RT Σ m1 L (bv_unsigned sp) lo).
  { apply (denvA_munch Σ m m1 L (bv_unsigned sp) lo _ ENV LAY MU1 WM1 MI1 ST1).
    - apply wclient_cons; [intros x Hx; left; ul|]. apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)| apply wclient_nil].
    - cbn [disjoint_from]. unfold K_HIGH_SHADOW_hi in SHR. split; [left; ul| split; [lia| exact I]].
    - intros x Hx. pose proof (LIB_FP_range x Hx). cbn [outside]. unfold SEGTOP_A in *. lia. }

  eapply (cps_realizes bsegs _ _ T c1).
  { apply (IB Σ PMc ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) b1 b2 (wz SHB) b4 b5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 L
             (set_bi_valid (set_bi_buf s 0) 0) lo FDO MST eq_refl ETP DST1 ENV1 LOR FCZ). }
  { exact Hc1'. }
  clear Hc1'. intros c2 (Σ' & Hc2 & SAME). apply Hk. exists Σ'. split; [| exact SAME].
  eapply ASTA_conseq; [exact Hc2|]. intros ms (v & m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & DST2). exists v, m2.
  split; [exact RS2|]. split; [split; [exact ART2| split; [exact MI2| split; [exact (wmono_trans bsegs m m1 m2 WM1 WM2)| exact ST2]]]|].
  split; [| exact DST2].
  intros a Ha Ho. rewrite (PRES2 a Ha Ho). exact (MU1 a Ho).
Qed.
End TI.
