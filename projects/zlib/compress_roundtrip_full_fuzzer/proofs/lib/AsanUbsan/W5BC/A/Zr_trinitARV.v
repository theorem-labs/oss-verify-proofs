(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                         (          s2): the V-CLASS COPY at B of W5BR/A/Zr_trinitAR.v (mmap-port's          , md5
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
                                   ), made by                           with my A generator's edits (                 ): the class
   [fdfs_only PMc] -> [vmgrow_stable PMc], the memset interceptor at [memset_icontractV], _tr_init at
   [tr_init_cpsAGV], the V names; nothing else.  NEW. *)
(* W5BR B port (mmap-port           ): B twin of                      md5                                 , re-composed on
   P4's W5B/A/Z_trinitA (init_block_proofA / tr_init_proofA at gzio's geometry) *)
(** * W5BR.A.Zr_trinitAR — _tr_init's contract on the RT-both round-trip image at every deflateInit2 geometry:
                                   PROVED (mmap-port,           ; the B twin of                   )

    P4's W5B/A/Z_trinitA over W5AR/A/ZG_drepG's rep at the state's own sizes, from the walks of W5BC/A/Zr_trinitAR_w.
    On B, init_block clears its 20 counter bytes by stores (no memset call), so [init_block_proofARV] is one walk
    ([ib_wR]) and a return, as P4's [init_block_proofA] is; [MSET] is kept as a hypothesis of [tr_init_proofARV] only so
    that the family's consumers (                      ) read the A twin's interface.
    - [init_block_proofARV]: init_block on DSTAG haG at any geometry;
    - [tr_init_proofARV : tr_init_cpsAGV RT]: _tr_init = the bi_buf / bi_valid clear, then init_block. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_trinitA_w.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.A.ZAr_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.A.ZAr_envV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.A.Zr_trinitAR_w.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section TI.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MSET : memset_icontractV RT e_asan_memset.

Definition init_block_cpsARV : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (s : deflate_state) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> tp = wz TP_A ->
  DSTAG haG asegs m L s -> denvAG RT Σ m L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) (bv_unsigned sp) lo ->
  lo + ZA_TRINIT_STACK_R <= bv_unsigned sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_INIT_BLOCK m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
            [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE)] 0 m
            (fun _ m' => DSTAG haG asegs m' L (init_block s))).

Local Ltac ul := unfold ZA_TRINIT_STACK_R in *; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Lemma init_block_proofARV : init_block_cpsARV.
Proof using AF.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s lo FDO MST -> ETP ST ENV LOR.
  intros T c Hc Hk.
  pose proof ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm].
  pose proof (stag_lay _ _ _ _ _ _ ST) as LAY.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  assert (LO16 : lo + 16 <= bv_unsigned sp) by ul.
  pose proof (ib_wR RT AF Σ L INs s lo ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                ST MI (af_client_consts RT AF Σ m HA) HA LOW LV STK LO16 TOP) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m1 & -> & MU1 & WM1 & MI1 & ST1 & DST1) & Hc1'). clear Hc1.
  apply Hk. exists Σ. split; [| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [lia| exact (fun _ h => h)]]]]]].
  eapply ASTA_conseq; [exact Hc1'|]. intros ms <-. exists v0, m1.
  split; [unfold ret_stF; rewrite ETP; exn_16; reflexivity|].
  split.
  { split; [| split; [exact MI1| split; [exact WM1| exact ST1]]].
    apply (ART_of_munch RT AF Σ m m1 _ lo HA LOW MU1 WM1).
    apply wclient_cons; [intros x Hx; left; ul|]. apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)| apply wclient_nil]. }
  split; [| exact DST1].
  intros a Ha Ho. exact (MU1 a Ho).
Qed.

Lemma denvAG_munch : forall (Σ : rts RT) (m m' : mem) L WS HS LB sp lo W,
  denvAG RT Σ m L WS HS LB sp lo -> munch W m m' -> wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo sp ->
  wclient W (rt_live RT Σ) (rt_frames RT Σ) lo -> disjoint_from W (shad (dl_S L)) 14 -> (forall x, in_ranges LIB_FP x -> outside W x) ->
  denvAG RT Σ m' L WS HS LB sp lo.
Proof using AF.
  intros Σ m m' L WS HS LB sp lo W [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm] MU WM MI' STK' WC D DL.
  constructor; try assumption.
  - exact (ART_of_munch RT AF Σ m m' W lo HA LOW MU WM WC).
  - exact (zsh_munch asegs W m m' (dl_S L) 14 ZS MU D).
  - exact (LIB_A_of_munch m m' W LIBm MU DL).
Qed.

Theorem tr_init_proofARV : tr_init_cpsAGV RT.
Proof using AF MSET.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s lo FDO MST -> ETP ST ENV LOR.
  intros T c Hc Hk.
  pose proof ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm].
  pose proof (stag_lay _ _ _ _ _ _ ST) as LAY.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  pose proof (lag_zs _ _ _ _ _ LAY) as SHs. unfold sh_apart in SHs. pose proof (shad_range (dl_S L) ltac:(lia)) as SHR.
  assert (LO16 : lo + 16 <= bv_unsigned sp) by ul.

  pose proof (ti_wR RT AF Σ L INs s lo ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                ST MI (af_client_consts RT AF Σ m HA) HA LOW LV STK LO16 TOP) as W.
  (* B: _tr_init's entry is         = 616584 (P4 W5B/A/Z_trinitA_w) *)
  unfold ZA_TR_INIT_RR in Hc. change 617804 with ZA_TR_INIT in Hc.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (b1 & b2 & b4 & b5 & m1 & -> & MU1 & WM1 & MI1 & ST1 & DST1) & Hc1'). clear Hc1.
  assert (ENV1 : denvAG RT Σ m1 L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) (bv_unsigned sp) lo).
  { apply (denvAG_munch Σ m m1 L _ _ _ (bv_unsigned sp) lo _ ENV MU1 WM1 MI1 ST1).
    - apply wclient_cons; [intros x Hx; left; ul|]. apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)| apply wclient_nil].
    - cbn [disjoint_from]. unfold K_HIGH_SHADOW_hi in SHR. split; [left; ul| split; [lia| exact I]].
    - intros x Hx. pose proof (LIB_FP_range x Hx). cbn [outside]. unfold SEGTOP_A in *. lia. }

  eapply (cps_realizes asegs _ _ T c1).
  { apply (init_block_proofARV Σ PMc ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) b1 b2 (wz SHB) b4 b5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 L
             (set_bi_valid (set_bi_buf s 0) 0) lo FDO MST eq_refl ETP DST1 ENV1 LOR). }
  { exact Hc1'. }
  clear Hc1'. intros c2 (Σ' & Hc2 & SAME). apply Hk. exists Σ'. split; [| exact SAME].
  eapply ASTA_conseq; [exact Hc2|]. intros ms (v & m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & DST2). exists v, m2.
  split; [exact RS2|]. split; [split; [exact ART2| split; [exact MI2| split; [exact (wmono_trans asegs m m1 m2 WM1 WM2)| exact ST2]]]|].
  split; [| exact DST2].
  intros a Ha Ho. rewrite (PRES2 a Ha Ho). exact (MU1 a Ho).
Qed.
End TI.
