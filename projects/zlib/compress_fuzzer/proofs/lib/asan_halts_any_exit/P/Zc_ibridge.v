(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2027-01: 9 lemmas that no proof uses are taken out; files that nothing here uses are no
   longer loaded. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim ZApi ZHarness ZInst ZApiL ZHarnessL ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require ZIface ZApiInst ZApiInstC ZApiOk ZApiOkC ZLoopFactsC HarnessSmall.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Zc_u2facts.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Zg_zlib_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Transparent the_zapi the_zapiC.
Notation za := the_zapi.
Notation zc := the_zapiC.

Lemma firstn_skipn_swap : forall (A : Type) (a b : nat) (l : list A), firstn a (skipn b l) = skipn b (firstn (b + a) l).
Proof. intros A a b l. rewrite firstn_skipn_comm. reflexivity. Qed.

Lemma bridge_input : forall (comprc : list Z) (slen tin : Z),
  0 <= tin <= slen -> slen <= zlength comprc ->
  ZIface.zfirstn (slen - tin) (ZIface.zskipn tin comprc) = zdrop tin (ztake slen comprc).
Proof.
  intros comprc slen tin HT HS.
  change (@ZIface.zfirstn Z) with (@Prelim.ztake). change (@ZIface.zskipn Z) with (@Prelim.zdrop).
  unfold ztake, zdrop. rewrite firstn_skipn_swap. f_equal. f_equal. lia.
Qed.

Lemma bridge_zcall : forall (comprc : list Z) (slen : Z) (x : u2L zc) (aout : Z),
  0 <= u2_tin x <= slen -> slen <= zlength comprc ->
  ZApiInst.zi_zcall comprc (u2_is zc x) (slen - u2_tin x) aout
  = ZIface.mkZCall (zdrop (u2_tin x) (ztake slen comprc)) aout (ZApiInst.iz_z (u2_is zc x)).
Proof.
  intros comprc slen x aout HT HS. unfold ZApiInst.zi_zcall. unfold u2_tin in *.
  rewrite (bridge_input comprc slen _ HT HS). reflexivity.
Qed.

Lemma bridge_inflate : forall (comprc : list Z) (slen : Z) (x : u2L zc) (aout : Z) (ok : bool),
  0 <= u2_tin x <= slen -> slen <= zlength comprc ->
  i_inflate za comprc (u2_is zc x) (slen - u2_tin x) aout ok
  = (let '(is', consumed, bs, rc) := ic_inflate zc (zdrop (u2_tin x) (ztake slen comprc)) (u2_is zc x) aout ok in
     (is', (slen - u2_tin x) - consumed, aout - zlength bs, bs, rc)).
Proof.
  intros comprc slen x aout ok HT HS.
  cbn [i_inflate the_zapi ZApiInst.zinst ic_inflate the_zapiC ZApiInstC.zinstC].
  unfold ZApiInst.zi_inflate, ZApiInstC.zic_inflate. cbv zeta.
  rewrite (bridge_zcall comprc slen x aout HT HS).
  lazymatch goal with |- context [HarnessSmall.inflate_p ?a ?b ?c ?d] => destruct (HarnessSmall.inflate_p a b c d) as [[s' zr] asked] end.
  cbn [ZIface.zc_input]. change (@ZIface.zlength) with (@Prelim.zlength).
  replace (zlength (zdrop (u2_tin x) (ztake slen comprc))) with (slen - u2_tin x); [reflexivity|].
  unfold zdrop, ztake, zlength. rewrite length_skipn, length_firstn. unfold zlength in HS. lia.
Qed.

Lemma u2_x0_totals : forall dlen src, u2_tin (u2_x0 zc dlen src) = 0 /\ u2_tout (u2_x0 zc dlen src) = 0.
Proof.
  intros dlen src. unfold u2_tin, u2_tout, u2_x0. cbn [u2_is ic_init the_zapiC ZApiInstC.zinstC]. unfold ZApiInst.zi_init. cbn [ZApiInst.iz_z].
  pose proof ZApiOk.iz0_totals as [T1 T2]. split; [exact T1| exact T2].
Qed.
