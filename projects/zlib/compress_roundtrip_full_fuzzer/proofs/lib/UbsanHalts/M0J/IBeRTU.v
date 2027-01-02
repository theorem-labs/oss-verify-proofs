(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.IBeRTU - the U twin (UBSan round-trip image RtImageU) of plain live             (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(*                    (the iinit re-point,           s3, part C): REPLACE of live M0J/IBeRT.v md5                                 ; the inflate arm over W5N (zlib windowBits 0 and 9..15, every window size); edits marked [C]. *)
(* unit-d            (M0 inflate bridge, the rt_iend arm):           's rt_iend_spec (ovl/gw ZL2W/RtM2ZDefs.v), stated
   here at the RtEnvLX instance over rzc_spec (rt_iend_specU, word for word but for the instance's names), from W5R's
   inflateEnd walk (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5W.U.Zr_iend.inflateEnd_proofR: the
     frees by rt_zfree). No named premise. NEW file. *)
From Stdlib Require Import ZArith List Lia Bool Permutation FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.Ceiling ubsan_halts.Lib.Exec ubsan_halts.Lib.Nodes
  ubsan_halts.Lib.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Malloc.Malloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZInst ubsan_halts.Spec.Monad
  ubsan_halts.Spec.ZHarness.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RF_free_spec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zs_rtz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_iend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzRel Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtEnvLXU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.TrLeave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IRepU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IBrEnvU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IBrProgU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IBrRTU.
Import ListNotations.
Open Scope Z_scope.
Local Notation usegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

Section Be.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation z := (NoAsan.ZL2.RtMSpec.rzc_spec cu u2win).
Variable iestk : Z.
Hypothesis IESTK : iestk = Z_INFLATEEND_STACK.

Local Notation call := (call_contract usegs rt_env rt_frame).

(**           's rt_iend_spec at this instance *)
Definition rt_iend_specU : Prop :=
  forall (Ob : list (NoAsan.ZL2.RtMSpec.gptr * Z)) (is : IRealS.istate NoAsan.ZL2.RtMSpec.gptr) (S : Z),
  call Z_INFLATEEND iestk (Ob ++ isown is) (zc_iend z is) [(S, S + 112)] (fp_of NoAsan.ZL2.RtMSpec.gaddr Ob) (fun _ =>
    Ob)
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       a0 = wz S /\ isr is m S
       /\ (exists (nin ain tin nout aout tout : Z) (p1 p2 : list byte),
             rw_cells usegs m S (zs_pub nin ain tin nout aout tout p1 p2))
       /\ bv_unsigned sp <= S /\ (rt_client c s sp S 112 /\ S mod 8 = 0))
    (fun iret _ m' a0' =>
       a0' = rwintU iret /\ - 2 ^ 31 <= iret < 2 ^ 31 /\ (exists j : list byte, rw_cells usegs m' S [CB 112 j])).

(** rzc_spec's inflateEnd arm is W5R's program over the stream's blocks *)
Lemma iend_prog : forall is : IRealS.istate NoAsan.ZL2.RtMSpec.gptr,
  zc_iend z is = iend_progR (option_map fst (IRealS.ii_w is)) (iw_addr is) (fst (IRealS.ii_s is))
    (NoAsan.ZL2.RtMSpec.gaddr (IRealS.ii_s is)).
Proof.
  intros [ix iz [ps As] iw]. unfold NoAsan.ZL2.RtMSpec.rzc_spec, iend_progR, iw_addr. cbn [zc_iend IRealS.ii_w
    IRealS.ii_s fst].
  destruct iw as [[pw Aw]|]; reflexivity.
Qed.

(** the env after: no stream block *)
Lemma env_join0 : forall (c : rt_cl) s m (O : list (NoAsan.ZL2.RtMSpec.gptr * Z)) sp tp lo errv,
  ubsan_halts.W5U.U.Zlib_iface.lx_env m s [] (map rblk O ++ rc_lb c) sp tp (rc_b c) lo errv (rc_canary c) -> lo <=
    bv_unsigned sp ->
  rt_env c s m O sp tp lo.
Proof. intros c s m O sp tp lo errv (HP & REST) LO. split; [exists errv; split; [exact HP| exact REST]| exact LO]. Qed.

Theorem rt_iend_br : rt_iend_specU.
Proof using CE__ RN__ cu u2win iestk IESTK.
  unfold rt_iend_specU, call_contract.
  intros Ob is S.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo.
  intros ENV PRE LOSP SP16 FRM.
  destruct PRE as (-> & ISR & (ni & ai & ti & no & ao & to & p1 & p2 & PUB) & SPS & (CLI & S8)).
  pose proof (isr_facts is m S ISR) as (WB15 & WLEN).
  destruct (env_split c s m Ob is sp tp lo WLEN ENV) as ((errv & ENV') & LOSPe).
  pose proof ISR as (x & s_z & ZRi & HR2 & HWz).
  pose proof ENV' as (HP & _ & _ & _ & _ & _ & _ & _ & _ & LOC & _).
  assert (SIF : strm_in_frame sp S (rc_b c)).
  { apply (strm_frame c s m _ sp lo S HP); [| exact LOC| exact LOSPe| exact CLI| exact SPS| exact S8].
    intros b Hb. apply in_or_app. right. apply lb_caller. exact Hb. }
  pose proof (inflateEnd_proofR rfree_spec_proof RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof) as W5.
  unfold inflateEnd_stmtR in W5.
  specialize (W5 ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 F fc m s (map rblk Ob ++ rc_lb c) S x
                 (option_map fst (IRealS.ii_w is)) (iw_addr is) (2 ^ ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits
                   (IRealS.ii_x is)) (fst (IRealS.ii_s is)) (NoAsan.ZL2.RtMSpec.gaddr (IRealS.ii_s is))   (* [C] W5N
                   Zr_iend's window size Wn *)
                 ni ai ti no ao to p1 p2 lo (rc_b c) errv (rc_canary c)
                 ENV' PUB ZRi SIF ltac:(rewrite <- IESTK; exact LOSP) SP16 FRM eq_refl).
  rewrite iend_prog.
  eapply implM_mono; [exact W5|].
  intros r s' ms' POST.
  unfold inflateEnd_postR in POST.
  destruct POST as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & POST).
  destruct POST as (EMS & PENV & EA0 & ER0 & (j & J)).
  destruct PENV as ((errv2 & ENV2) & FRM2 & PRES & ESO & EFA).
  subst r.
  unfold gz_post.
  exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m'.
  split; [exact EMS|]. split; [exact FRM2|].
  split; [exact (env_join0 c s' m' Ob sp tp lo errv2 ENV2 LOSPe)|].
  split.
  { unfold rt_frame. split; [| split; [exact ESO| exact EFA]].
    eapply lx_pres_sub; [exact PRES|]. intros av (NX & HCL). split; [exact NX|].
    destruct HCL as [Hs|[(b & Hb & Hr)|Hst]];
      [left; exact Hs| right; left; exists b; split; [apply lb_caller; exact Hb| exact Hr]| right; right; exact Hst]. }
  split.
  { unfold keeps. intros xw Hx.
    pose proof (bv_unsigned_in_range 64 xw) as RX. unfold bv_modulus in RX. cbn in RX.
    set (av := bv_unsigned xw) in *.
    destruct (fp_in Ob av Hx) as (q & Hq & Hr). destruct q as [[qb qa] qn].
    assert (HqL : In (rblk ((qb, qa), qn)) (map rblk Ob ++ rc_lb c)) by (apply in_or_app; left; apply in_map; exact Hq).
    assert (HqL' : In (rblk ((qb, qa), qn)) (iblks is ++ map rblk Ob ++ rc_lb c)) by (apply in_or_app; right; exact HqL).
    pose proof (RHEAP_block_range_proof _ _ _ _ HP HqL') as (_ & _ & _ & QC & _).
    unfold rblk, NoAsan.ZL2.RtMSpec.gaddr in QC, Hr. cbn [blk_addr blk_size fst snd] in QC, Hr.
    rewrite <- (wa_unsigned_id xw). apply (PRES av); [lia|].
    split.
    - cbn [rin_ivs fst snd]. unfold ZS_SIZEOF. intros [HS|[]]. lia.
    - right. left. exists (rblk ((qb, qa), qn)). split; [exact HqL| unfold rblk; cbn [blk_addr blk_size fst snd]; exact Hr]. }
  cbv beta.
  split; [rewrite EA0; reflexivity|].
  split; [lia|].
  destruct (rw_cells_forget usegs m' _ _ J) as (jj & Hj). exists jj. exact Hj.
Qed.

End Be.
