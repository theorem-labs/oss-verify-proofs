(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.IBrEnvU - the U twin (UBSan round-trip image RtImageU) of plain live              (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(*                    (the iinit re-point,           s3, part C): REPLACE of live M0J/IBrEnv.v md5                                 ; the inflate arm over W5N (zlib windowBits 0 and 9..15, every window size); edits marked [C]. *)
(* unit-d            (M0 inflate bridge, rt_inflate): the stream's blocks between RtEnvLX's owned list and W5R's
   lx_env. rt_env keeps every owned block (the gz layer's and the stream's isown) in lx_env's OW part; W5R's inflate
   statement wants the stream's blocks (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Zlib_iface.iblocks) as OW and every other block in LB. A permutation of the
   one RHEAP list (RHEAP_perm), once the window block's size is 32768 (isr gives it). Also isr's windowBits 15. NEW. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5W.U.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZG.RefInflateEqU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZG.RefInflateEqD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.TrLeave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.IStepE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IRepU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtEnvLXU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMSpec.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Transparent ubsan_halts.Spec.ZInst.the_zapi.

(** ** what isr says of the spec state: [C] (W5N) a window has 2 ^ wbits bytes (rzc_spec's UR, in IREL2's SINV) and
    wbits is 0 or 8..23 (SRNGq); was windowBits 15 and a 32768-byte window *)
Lemma isr_facts : forall i m S, isr i m S ->
  (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x i) = 0 \/ 8 <=
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x i) <= 23)
  /\ (IRealS.ii_w i <> None -> ubsan_halts.ZlibSpec.zmodel.ZIface.arr_len
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window (IRealS.ii_x i)) = 2 ^
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x i)).
Proof.
  intros i m S (x & s_z & ZR & HR & HW).
  destruct HR as (IRz & _ & ETR & _ & (UIi & _ & _) & _).
  destruct UIi as ((SR & _ & UW) & _).
  split.
  - destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & WR & _). exact WR.
  - intros NW.
    assert (BL : ubsan_halts.Z.InflateState.is_window_blk s_z <> None) by (intros E; apply NW; apply HW; exact E).
    assert (EB : ubsan_halts.ZlibSpec.zmodel.InflateState.is_window_blk (IRealS.ii_x i) =
      ubsan_halts.Z.InflateState.is_window_blk s_z) by (rewrite <- ETR; reflexivity).
    rewrite EB in UW. destruct (ubsan_halts.Z.InflateState.is_window_blk s_z) as [b|]; [| exfalso; apply BL;
      reflexivity].
    exact (proj1 UW).
Qed.

(** isr's spec state has no gzip header buffer (zlib wrap) *)
Lemma isr_head : forall i m S, isr i m S -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_head (IRealS.ii_x i) = 0.
Proof.
  intros i m S (x & s_z & ZR & HR & _).
  destruct ZR as (s_a & L & w & sp_ & ES & EL & HWa & _ & IRa & _ & PA).
  destruct HR as (IRz & _ & ETR & _).
  unfold ubsan_halts.ZG.ZTaintI.IREL, ubsan_halts.ZG.RefInflateEqU.ICALL, ubsan_halts.ZG.RefInflateEqD.IEQ in IRa, IRz.
    cbv zeta in IRa, IRz.
  destruct IRa as (((_ & _ & _ & _ & _ & _ & _ & HDa & _) & _) & _).
  destruct IRz as (((_ & _ & _ & _ & _ & _ & _ & HDz & _) & _) & _).
  destruct PA as [[(_ & _ & PH & _)|(_ & _ & PH & _)] _].
  all: rewrite <- ETR; cbn [trIS ubsan_halts.ZlibSpec.zmodel.InflateState.is_head]; lia.
Qed.

(** ** the stream's blocks: isown in lx_env's terms is W5N's iblk_list at the window's 2 ^ wbits bytes, up to order *)
Lemma iblks_perm : forall (i : IRealS.istate NoAsan.ZL2.RtMSpec.gptr),
  (IRealS.ii_w i <> None -> ubsan_halts.ZlibSpec.zmodel.ZIface.arr_len
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window (IRealS.ii_x i)) = 2 ^
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x i)) ->   (* [C] was 32768 *)
  Permutation (map rblk (isown i)) (iblks i).
Proof.
  intros i HW. destruct i as [ix iz is iw].
  unfold isown, IRealS.iblocks, iblks, iw_addr, ubsan_halts.W5W.U.Z_irep.iblk_list in *. cbn [IRealS.ii_w IRealS.ii_s
    IRealS.ii_x] in *.
  destruct iw as [p|]; cbn [map option_map app] in *.
  - rewrite (HW ltac:(discriminate)). unfold rblk, NoAsan.ZL2.RtMSpec.gaddr. cbn [fst snd].
    change ubsan_halts.ZlibSpec.zmodel.InflateState.SIZEOF_inflate_state with 7176. change
      ubsan_halts.W5W.U.Z_irep.ZI_SIZE with 7176.   (* [14] sizeof(inflate_state) at 1.4 *) apply perm_swap.
  - unfold rblk, NoAsan.ZL2.RtMSpec.gaddr. cbn [fst snd]. change
    ubsan_halts.ZlibSpec.zmodel.InflateState.SIZEOF_inflate_state with 7176. change ubsan_halts.W5W.U.Z_irep.ZI_SIZE
    with 7176.   (* [14] sizeof(inflate_state) at 1.4 *) apply Permutation_refl.
Qed.

Section Env.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma perm_mid : forall (A B C D : list block), Permutation A B -> Permutation ((D ++ A) ++ C) (B ++ D ++ C).
Proof.
  intros A B C D P. rewrite <- app_assoc. eapply Permutation_trans; [apply Permutation_app_swap_app|].
  apply Permutation_app_tail. exact P.
Qed.

(** rt_env over O ++ isown i is W5R's lx_env with the stream's blocks as OW *)
Lemma env_split : forall (c : rt_cl) s m (O : list (NoAsan.ZL2.RtMSpec.gptr * Z)) (i : IRealS.istate
  NoAsan.ZL2.RtMSpec.gptr) sp tp lo,
  (IRealS.ii_w i <> None -> ubsan_halts.ZlibSpec.zmodel.ZIface.arr_len
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window (IRealS.ii_x i)) = 2 ^
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x i)) ->   (* [C] *)
  rt_env c s m (O ++ isown i) sp tp lo ->
  (exists errv, ubsan_halts.W5U.U.Zlib_iface.lx_env m s (iblks i) (map rblk O ++ rc_lb c) sp tp (rc_b c) lo errv
    (rc_canary c))
  /\ lo <= bv_unsigned sp.
Proof.
  intros c s m O i sp tp lo HW ((errv & HP & REST) & LO). split; [| exact LO]. exists errv. split; [| exact REST].
  eapply RHEAP_perm; [exact HP|]. rewrite map_app. apply perm_mid. apply iblks_perm. exact HW.
Qed.

(** and back *)
Lemma env_join : forall (c : rt_cl) s m (O : list (NoAsan.ZL2.RtMSpec.gptr * Z)) (i : IRealS.istate
  NoAsan.ZL2.RtMSpec.gptr) sp tp lo errv,
  (IRealS.ii_w i <> None -> ubsan_halts.ZlibSpec.zmodel.ZIface.arr_len
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window (IRealS.ii_x i)) = 2 ^
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x i)) ->   (* [C] *)
  ubsan_halts.W5U.U.Zlib_iface.lx_env m s (iblks i) (map rblk O ++ rc_lb c) sp tp (rc_b c) lo errv (rc_canary c) -> lo
    <= bv_unsigned sp ->
  rt_env c s m (O ++ isown i) sp tp lo.
Proof.
  intros c s m O i sp tp lo errv HW (HP & REST) LO. split; [| exact LO]. exists errv. split; [| exact REST].
  eapply RHEAP_perm; [exact HP|]. rewrite map_app. apply Permutation_sym. apply perm_mid. apply iblks_perm. exact HW.
Qed.
End Env.
