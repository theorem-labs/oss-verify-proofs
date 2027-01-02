(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2LeaveZ — IH3 step 1 at the RT zops call (pc-inflate,           , DRAFT r0): a zstep from a reachable
    state (IRepS.smodS, IJunkRS.ZSOK) with a window grant that answers Z_OK or Z_BUF_ERROR at a flush other than
    Z_BLOCK / Z_TREES took all of its input or filled all of its room. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms
  ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.InflateInvW Core.ZlibSpec.zmodel.InflateInvCall
  ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS Core.GzI.IRealSL
  Core.GzI.IRepS Core.GzI.IJunkRS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.I4bRun Core.ZL2.Z2LeaveC.
Import ListNotations.
Local Open Scope Z_scope.

Lemma inflate_p_moves' : forall iv ans st zc fl s1 zr asked,
  UI st -> zcall_ok zc -> WCL st ->
  inflate_p iv ans st zc fl = ((s1, zr), asked) ->
  (zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) -> fl <> Z_BLOCK -> fl <> Z_TREES ->
  zr_consumed zr = zlength (zc_input zc) \/ zlength (zr_output zr) = zc_avail_out zc.
Proof.
  intros iv ans st zc fl s1 zr asked HU HZ HW E Hrc HB HT.
  destruct (inflateStateCheck st) eqn:HC.
  - unfold inflate_p in E. rewrite HC in E. injection E as E1 E2 E3. rewrite <- E2 in Hrc. cbn in Hrc.
    destruct Hrc as [X|X]; discriminate X.
  - exact (inflate_p_moves iv ans st zc fl s1 zr asked HU HZ HW HC E Hrc HB HT).
Qed.

Section Z.
Context {ptr : Type}.

Theorem zstep_moves : forall (i : istate ptr) inb ao pw jw fl i' used out rc m,
  smodS (ii_x i) -> ZSOK (ii_z i) ->
  zstep ivar_ref i inb ao (Some (pw, jw)) fl = (i', used, out, rc, m) ->
  (rc = Z_OK \/ rc = Z_BUF_ERROR) -> fl <> Z_BLOCK -> fl <> Z_TREES ->
  used = zlength inb \/ zlength out = ao.
Proof.
  intros i inb ao pw jw fl i' used out rc m SM ZS E Hrc HB HT. pose proof SM as (U & W & _ & _).
  unfold zstep in E. destruct (izc_ok inb ao) eqn:EK; cbn [negb] in E.
  2:{ injection E as E1 E2 E3 E4 E5. subst rc. destruct Hrc as [X|X]; discriminate X. }
  destruct (ZCz_of_ok _ i inb ao EK ZS) as [ZC _].
  cbv beta iota zeta in E.
  assert (Lin : zlength (zc_input (izc i inb ao)) = zlength inb).
  { unfold izc, zlength. cbn [zc_input]. rewrite length_map. reflexivity. }
  assert (Lout : zc_avail_out (izc i inb ao) = ao) by reflexivity.
  assert (K : forall ans w0, ifin i w0 (fst (inflate_p ivar_ref ans (ii_x i) (izc i inb ao) fl)) = (i', used, out, rc, m) ->
              used = zlength inb \/ zlength out = ao).
  { intros ans w0 F. destruct (inflate_p ivar_ref ans (ii_x i) (izc i inb ao) fl) as [[s1 zr] asked] eqn:EP.
    unfold ifin in F. cbn [fst] in F. injection F as F1 F2 F3 F4 F5. subst used out rc.
    rewrite <- Lin, <- Lout. exact (inflate_p_moves' _ _ _ _ _ _ _ _ U ZC W EP Hrc HB HT). }
  revert E. destruct (ii_w i) as [w1|]; intros E; [exact (K None _ E)|].
  revert E. destruct (snd (inflate_p ivar_ref None (ii_x i) (izc i inb ao) fl)) as [n|]; intros E.
  - exact (K _ _ E).
  - exact (K None _ E).
Qed.

End Z.
