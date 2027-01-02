(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_HfEpi.v md5                                  *)
(* w5a-carry (            ): GzDAA/DAA_HfEpi.v, source md5                                  *)
(** * GzDAA.DAA_HfEpi: deflate_huff's epilogue on gzio's ASan image (gzio P2a)

            ..        : s0 .. s11 and ra back from the frame, the frame popped, the return ([hufA_epiw]);
    [hufA_epig] closes an [DAA_HfKit.HKAret] continuation with the statement's post.  The twins of tier 1's
    [A.Zg_fastA_epi] lemmas. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_HfDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_HfKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_HfModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_RlModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section HE.
Variables (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.

Lemma hufA_epiw : forall (j0 j128 j176 : list byte) (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  mem_inv asegs m -> stk asegs m lo (sp + -288) ->
  rw_cells asegs m (sp + -288) (FRMH2 L flush j0 j128 j176 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  evt asegs (fun ms => ms = MS (mkR ra0 (wz sp) gp tp x5 x6 x7 s0 s1 x10 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                            F (ret_pc ra0) fc None m (seg_rom asegs) /\ stk asegs m lo sp)
    (MS (mkR x1 (wz (sp + -288)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz HA_EPI) fc None m (seg_rom asegs)).
Proof using LO LOS SPH.
  intros until m. intros MI STK FR. unfold HA_EPI, FRMH2, hufA_slots2, slowA_saved in *. cbn [app] in FR.
  assert (EU : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  do 13 zstep.
  release_frame FR STK sp. zstep. zstep.
  apply evt_done. split; [reflexivity| exact STK].
Qed.
End HE.

Section EPI.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_HR_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.

Lemma hufA_epig : forall (T : TSet) (Σc : rts RT) (B k code : Z) (X : deflate_state),
  k <= B ->
  (forall c', dpostA RT Σ0 PMc ra (wz sp_) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L wsG hsG lbG rest0 lo sp_) B me
               (fun v m' => v = wz code /\ DREPAGs haG asegs m' L X wsG hsG lbG /\ dout asegs m' L rest0 (ds_strm X)) c'
                 -> realizes asegs c' T) ->
  HKAret RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σc k code X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc B k code X HK Hk. unfold HKAret. intros until j176. intros c SINV Hc.
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof LO as G_LO'. unfold ZA_HR_STACK, RT_STACK in G_LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  assert (EU : bv_unsigned (wz sp_) = sp_) by (apply unsigned_lit; lia).
  unfold FRH2 in FR.
  pose proof (hufA_epiw L flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH
                j0 j128 j176 x1 x5 x6 x7 x8 x9 (wz code) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m
                (deg_mi _ _ _ _ _ _ _ _ _ ENV) (deg_stk _ _ _ _ _ _ _ _ _ ENV) FR) as W.
  to_cps RT AF W c Hc Σc MST. intros c1 Hc1. clear Hc.
  apply Hk. exists Σc. split.
  - eapply ASTA_conseq; [exact Hc1|]. intros ms (-> & STK'). exists (wz code), m.
    split; [unfold ret_stF; do 16 eexists; reflexivity|].
    split; [split; [exact (deg_art _ _ _ _ _ _ _ _ _ ENV)| split; [exact (deg_mi _ _ _ _ _ _ _ _ _ ENV)| split; [exact WMe| rewrite EU; exact STK']]]|].
    split; [rewrite EU; exact PRES|].
    split; [reflexivity|]. split; [split; [exists zp1, zp2, zp3, zresv; exact ZS| exact ST]| exact OUT].
  - destruct SAME as (Z1 & Z2 & Z3 & Z5 & Z4 & ZAtr). split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z5|]. split; [lia| exact ZAtr].
Qed.
End EPI.
