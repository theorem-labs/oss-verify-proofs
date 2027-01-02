(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5E.RtbaChkA — the B twin of              (      ,           ;           s5 row 8): CHKM_MOVE and CHKOK at
      W5E's RTBA.  NEW.
    - [chkm_move_RTBA]: MemBX's CHKM_MOVE (                ZL2W/RtM2MemBX l.220) = FileBX's (              
      ZL2W/RtM2FileBX l.230), word for word at chkmB := ZL2W/RtMemsetBXJK.chkmAX RTBA and envR := envAX at RTBA
      (slot5_B, rt_cstatic, flag5_B, W5E RtbaSlotsA.allowBA).  The argument is W5D/RtbaChkA's: chkmAX's bound and its
      n = 0 / stack / caller-block disjuncts move by arithmetic; its ff-slot disjunct moves from m to m' because every
      ART RTBA state at m' is one at m (W5E RtbaSlotsA.AF_RTBA's af_frame from m' back to m at sp'; W5E RtbArA.rtba_lay
      pins rt_sp0 = sp0_B at both states).
    - [chkok_RTBA]: FileBX's CHKOK (l.236), word for word at ZL2W/RtMemcpyKBX.IQK.chk_ok: n = 0 is vacuous; for 0 < n,
      acc is given and W5E/RtbaLiftV.rtba_shw gives qc_words and region_in_mem.
    The imports are MemBX's B block (W5B / W5BB / ZL2W B / W5E), so every name reads as there. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Tac ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbaSlotsA AsanUbsan.W5E.RtbaLiftV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtMemcpyKBX
  AsanUbsan.ZL2W.RtMemsetBXJK.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section RtbaChkB.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState.
Local Notation psegs := RtImageB.rtb_psegs.
Variable rt_cstatic : Z -> Prop.

Local Notation envR := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
  (rts RTBA) (ART RTBA)
                         (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA) (rt_ceil RTBA) slot5_B rt_cstatic flag5_B
                         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtbaSlotsA.allowBA).
Local Notation chkmB := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtMemsetBXJK.chkmAX
  RTBA (St := St)).

(** FileBX's CHKOK at RTBA *)
Theorem chkok_RTBA : forall Σ m p n, ART RTBA Σ m -> 0 <= n <= 2^40 ->
  (0 < n -> acc psegs m p n /\ rng_class RTBA Σ p n) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.I_qck.chk_ok m p n.
Proof.
  intros Σ m p n H Hn Hpre.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.I_qck.chk_ok,
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.I_qck.rng_ok,
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.I_qck.qc_words.
  destruct (Z.eq_dec n 0) as [E|Hn0].
  - subst n. split; [intros i Hi; lia|]. split; intros Hq; lia.
  - destruct (Hpre ltac:(lia)) as (ACC & RC).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtbaLiftV.rtba_shw Σ m p n H
      ltac:(lia) RC) as (QC & RIM).
    split; [exact ACC|]. split; [exact QC|]. intros _. split; [exact RIM| lia].
Qed.

(** every ART RTBA state at m' is one at m, when m' only changed the stack window [spl, sph) above the env's floor *)
Lemma art_back_RTBA : forall (Σ0 Σ : rts RTBA) (m m' : mem) (lo spl sph : Z),
  ART RTBA Σ0 m -> ART RTBA Σ m' -> rt_sp0 RTBA Σ0 - STACK_WIN_X <= lo -> lo <= spl -> spl <= sph -> sph <= USTACK_TOP ->
  stk psegs m lo sph ->
  munch [(spl, sph)] m m' -> ART RTBA Σ m.
Proof.
  intros Σ0 Σ m m' lo spl sph H0 H Hsp0 Hlo Hss Htop STK HM.
  assert (E : rt_sp0 RTBA Σ = rt_sp0 RTBA Σ0).
  { cbn [rt_sp0 RtbArA.RTBA]. unfold sp0_B.
    rewrite (RtbArA.rtba_lay Σ m' H), (RtbArA.rtba_lay Σ0 m H0). reflexivity. }
  apply (@af_frame RTBA (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtbaSlotsA.AF_RTBA CE__
    AR__ LAY) Σ m' m spl H).
  - rewrite E. unfold STACK_WIN_X in Hsp0. unfold STACK_WIN. lia.
  - intros a Hna. symmetry. apply HM. cbn [outside]. split; [| exact I].
    intros Hin. apply Hna. left. lia.
  - intros x Hx.
    destruct (Z_lt_le_dec (bv_unsigned x) spl) as [Hlt|Hge];
      [| destruct (Z_lt_le_dec (bv_unsigned x) sph) as [Hlt2|Hge2]].
    + assert (Ex : m' x = m x) by (apply HM; cbn [outside]; split; [lia| exact I]).
      unfold wview in Hx |- *. rewrite Ex in Hx. exact Hx.
    + destruct STK as (_ & _ & STK). destruct (STK (bv_unsigned x) ltac:(lia)) as (W & _).
      replace (wa (bv_unsigned x)) with x in W; [exact W|].
      unfold wa. apply bv_eq. rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity|apply bv_unsigned_in_range].
    + assert (Ex : m' x = m x) by (apply HM; cbn [outside]; split; [lia| exact I]).
      unfold wview in Hx |- *. rewrite Ex in Hx. exact Hx.
Qed.

(** MemBX's / FileBX's CHKM_MOVE at RTBA *)
Theorem chkm_move_RTBA : forall c s m m' O (sp sp' tp : word) lo A n A' n', envR c s m O sp tp lo ->
  lo <= bv_unsigned sp' -> chkmB c s m sp A n ->
  bv_unsigned sp' <= bv_unsigned sp -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  munch [(bv_unsigned sp', bv_unsigned sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> chkmB c s m' sp' A' n'.
Proof.
  intros c s m m' O sp sp' tp lo A n A' n' HE Hlo HC Hsp HA HAn Hn' HM HW HI.
  destruct HE as (Σ0 & AR0 & _ & STK & LOSP & _ & SP0 & _ & _ & CB & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & SPB & _).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtMemsetBXJK.chkmAX in *.
  destruct HC as (HB & [H0|[(H1 & H2)|[(p & k & Hin & H1 & H2)|(H1 & H2 & HF)]]]).
  - split; [lia|]. left. lia.
  - split; [lia|]. right; left. split; lia.
  - split; [lia|]. right; right; left. exists p, k. split; [exact Hin|]. split; lia.
  - split; [lia|]. right; right; right. split; [lia|]. split; [lia|].
    intros Σ HΣ. apply HF.
    apply (art_back_RTBA Σ0 Σ m m' lo (bv_unsigned sp') (bv_unsigned sp)); try assumption.
    pose proof (bv_unsigned_in_range _ sp) as R. unfold USTACK_TOP. unfold UTOP in *. lia.
Qed.
End RtbaChkB.
