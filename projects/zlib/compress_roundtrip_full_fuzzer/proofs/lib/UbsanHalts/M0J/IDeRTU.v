(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.IDeRTU - the U twin (UBSan round-trip image RtImageU) of plain live             (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(* unit-d            (          s1: the output-total premise is false at every size): on               's W3 rebase (M0J/DRebaseStmt.dm0w, DRebaseDone.dm0w_call: one call with NO output-total premise) and unit-d's M0J/DRebaseFaces (                 ). *)
(* unit-d            (E2,            the streaming bridge's deflateEnd arm):           's rt_dend_spec (ovl/gw
   ZL2W/RtM2ZDefs.v), stated here at the RtEnvLX instance over rzc_spec (rt_dend_specU, word for word but for the
   instance's names), with               's deflate stream rep (ZL2W/RtM0DRep: dsr / dsown), from W5R's deflateEnd walk
   at every status deflateStateCheck passes (rtw W5R/P/Zg_dend2.deflateEnd_drep2: Z_DATA_ERROR at BUSY, else Z_OK) and
   DM0Pure.dm0_status (the model's status is the machine's). No named premise. NEW file. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.Ceiling ubsan_halts.Lib.Exec ubsan_halts.Lib.Nodes
  ubsan_halts.Lib.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZInst ubsan_halts.Spec.Monad
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZTarget.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RF_free_spec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zs_rtz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_zrd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_dend2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.RefDeflSafeI1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.RefDeflateRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzRel Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg
  Core.ZL2.DhRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtEnvLXU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtM0DRepU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DM0Pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DRebaseStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.TrLeave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IRepU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IBrEnvU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IBrRTU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IBeRTU.
Import ListNotations.
Open Scope Z_scope.
Local Notation usegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

Section De.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.rzc_spec cu u2win).
Variable destk : Z.
Hypothesis DESTK : destk = Z_DEFLATEEND_STACK.

Local Notation call := (call_contract usegs rt_env rt_frame).

(**           's rt_dend_spec at this instance *)
Definition rt_dend_specU : Prop :=
  forall (Ob : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gptr * Z)) (ds : option
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.dblk *
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.DSt) (S : Z),
  call Z_DEFLATEEND_A destk (Ob ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtM0DRepU.dsown
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gptr ds) (zc_dend z ds) [(S, S + 112)]
    (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gaddr Ob) (fun _ => Ob)
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       a0 = wz S /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtM0DRepU.dsr
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gptr
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gaddr ds m S
       /\ (exists (nin ain tin nout aout tout : Z) (p1 p2 : list byte),
             rw_cells usegs m S (zs_pub nin ain tin nout aout tout p1 p2))
       /\ bv_unsigned sp <= S /\ (rt_client c s sp S 112 /\ S mod 8 = 0))
    (fun dret _ m' a0' =>
       a0' = rwintU dret /\ - 2 ^ 31 <= dret < 2 ^ 31 /\ (exists j : list byte, rw_cells usegs m' S [CB 112 j])).

(** W5R's five block pointers *)
Definition dbp (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.dblk) : bptr * bptr *
  bptr * bptr * bptr :=
  let '(b0, b1, b2, b3, b4) := b in (fst b0, fst b1, fst b2, fst b3, fst b4).

(** rzc_spec's deflateEnd arm with the blocks there is W5R's program, then the model's answer *)
Lemma dend_prog : forall (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.dblk) t,
  zc_dend z (Some b, t) = mbind (deflate_end lops (dbp b)) (fun _ => mret (rt_dend t)).
Proof. intros [[[[b0 b1] b2] b3] b4] t. reflexivity. Qed.

(** the stream's blocks: dsown in lx_env's terms is W5R's zd_blocks, reversed *)
Lemma dsown_perm : forall (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.dblk) t L,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtM0DRepU.dblk_at
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gptr
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gaddr b L ->
  Permutation (map rblk (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtM0DRepU.dsown
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gptr (Some b, t))) (zd_blocks (dbp b)
    L).
Proof.
  intros [[[[[p0 a0] [p1 a1]] [p2 a2]] [p3 a3]] [p4 a4]] t L (E0 & E1 & E2 & E3 & E4).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gaddr in *. cbn [snd] in E0, E1,
    E2, E3, E4. subst.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtM0DRepU.dsown, zd_blocks, dbp, rblk. cbn
    [fst snd map].
  change [(p4, dl_Ab L, 65536); (p3, dl_Ah L, 65536); (p2, dl_Ap L, 65536); (p1, dl_Aw L, 65536); (p0, dl_As L, 5968)]
    with (rev [(p0, dl_As L, 5968); (p1, dl_Aw L, 65536); (p2, dl_Ap L, 65536); (p3, dl_Ah L, 65536); (p4, dl_Ab L, 65536)]).
  apply Permutation_rev.
Qed.

Lemma rt_dend_range : forall t, - 2 ^ 31 <= rt_dend t < 2 ^ 31.
Proof.
  intros t. unfold rt_dend. destruct (Z.eqb _ _).
  - change RZ_DATA_ERROR with (-3). lia.
  - change RZ_OK with 0. lia.
Qed.

Theorem rt_dend_br : rt_dend_specU.
Proof.
  unfold rt_dend_specU, call_contract.
  intros Ob ds S.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo.
  intros ENV PRE LOSP SP16 FRM.
  destruct PRE as (-> & DSR & (ni & ai & ti & no & ao & to & p1 & p2 & PUB) & SPS & (CLI & S8)).
  destruct ds as [ob t].
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtM0DRepU.dsr_elim
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gptr
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gaddr ob t m S DSR) as (b & L & sa & ->
    & DB & ES & DRQ & DC & DM0 & DINV).
  subst S.
  assert (ENV' : (exists errv, ubsan_halts.W5U.U.Zlib_iface.lx_env m s (zd_blocks (dbp b) L) (map rblk Ob ++ rc_lb c) sp
    tp (rc_b c) lo errv (rc_canary c))
                 /\ lo <= bv_unsigned sp).
  { destruct ENV as ((errv & HP & REST) & LO). split; [| exact LO]. exists errv. split; [| exact REST].
    eapply RHEAP_perm; [exact HP|]. rewrite map_app. apply perm_mid. apply dsown_perm. exact DB. }
  destruct ENV' as ((errv & ENV') & LOSPe).
  pose proof ENV' as (HP & _ & _ & _ & _ & _ & _ & _ & _ & LOC & _).
  assert (SIF : strm_in_frame sp (dl_S L) (rc_b c)).
  { apply (strm_frame c s m _ sp lo (dl_S L) HP); [| exact LOC| exact LOSPe| exact CLI| exact SPS| exact S8].
    intros b0 Hb. apply in_or_app. right. apply in_or_app. right. exact Hb. }
  pose proof DINV as ((DDs & _) & _). destruct DDs as (DW & _). pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflateRel.df_status _ DW) as CHK.
  pose proof (deflateEnd_drep2 rfree_spec_proof RHEAP_blocks_nodup_proof RHEAP_block_range_proof RHEAP_frame_proof
                L sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.zstrm_of_cs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.ds_strm sa))
                ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m s (map rblk Ob ++ rc_lb c) (dbp b) ni ai ti no ao to p1 p2 lo (rc_b c) errv (rc_canary c)
                ENV' PUB DRQ CHK SIF ltac:(rewrite <- DESTK; exact LOSP) SP16 FRM eq_refl) as W5.
  rewrite dend_prog.
  eapply implM_bind; [exact W5|].
  intros [] s' ms' POST.
  apply implM_ret. apply evt_done.
  unfold deflateEnd_post2 in POST.
  destruct POST as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & POST).
  destruct POST as (EMS & PENV & EA0 & (j & J)).
  destruct PENV as ((errv2 & ENV2) & FRM2 & PRES & ESO & EFA).
  unfold gz_post.
  exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m'.
  split; [exact EMS|]. split; [exact FRM2|].
  split; [exact (env_join0 c s' m' Ob sp tp lo errv2 ENV2 LOSPe)|].
  split.
  { unfold rt_frame. split; [| split; [exact ESO| exact EFA]].
    eapply lx_pres_sub; [exact PRES|]. intros av (NX & HCL). split; [exact NX|].
    destruct HCL as [Hs|[(bb & Hb & Hr)|Hst]];
      [left; exact Hs| right; left; exists bb; split; [apply lb_caller; exact Hb| exact Hr]| right; right; exact Hst]. }
  split.
  { unfold keeps. intros xw Hx.
    pose proof (bv_unsigned_in_range 64 xw) as RX. unfold bv_modulus in RX. cbn in RX.
    set (av := bv_unsigned xw) in *.
    destruct (fp_in Ob av Hx) as (q & Hq & Hr). destruct q as [[qb qa] qn].
    assert (HqL : In (rblk ((qb, qa), qn)) (map rblk Ob ++ rc_lb c)) by (apply in_or_app; left; apply in_map; exact Hq).
    assert (HqL' : In (rblk ((qb, qa), qn)) (zd_blocks (dbp b) L ++ map rblk Ob ++ rc_lb c)) by (apply in_or_app; right; exact HqL).
    pose proof (RHEAP_block_range_proof _ _ _ _ HP HqL') as (_ & _ & _ & QC & _).
    unfold rblk, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gaddr in QC, Hr. cbn
      [blk_addr blk_size fst snd] in QC, Hr.
    rewrite <- (wa_unsigned_id xw). apply (PRES av); [lia|].
    split.
    - cbn [rin_ivs fst snd]. unfold ZS_SIZEOF. intros [HS|[]]. lia.
    - right. left. exists (rblk ((qb, qa), qn)). split; [exact HqL| unfold rblk; cbn [blk_addr blk_size fst snd]; exact Hr]. }
  cbv beta.
  split.
  { rewrite EA0, (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DRebaseStmt.dm0w_status sa t DM0).
    unfold rwintU, wint, rt_dend. reflexivity. }
  split.
  { exact (rt_dend_range t). }
  exists j. exact J.
Qed.

End De.
