(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Lemma stack_bytes m lo hi a n : stk psegsAS m lo hi -> lo<=a -> a+Z.of_nat n<=hi ->
  exists bs, rw_cells psegsAS m a [CB n bs].
Proof.
  intros S L H. destruct (stk_split psegsAS m lo (a+Z.of_nat n) hi S ltac:(lia)) as [ST _].
  destruct (stk_carve psegsAS m lo (a+Z.of_nat n) n ST ltac:(lia)) as [_ [bs B]].
  replace (a+Z.of_nat n-Z.of_nat n) with a in B by lia. eauto.
Qed.
Lemma available m a n: AddrAS.img_hi<=a -> wr_at psegsAS m a (Z.of_nat n) ->
  exists bs,rw_cells psegsAS m a [CB n bs].
Proof.
  intros I (L & H & W). apply (stack_bytes m a (a+Z.of_nat n));try lia.
  split;[exact L|]. split;[exact H|]. intros x X.
  pose proof (W (x-a) ltac:(lia)) as WR. replace (a+(x-a)) with x in WR by lia.
  split;[exact WR|]. rewrite AImg.ref_wview_overlay in WR by (rewrite wa_unsigned by lia;lia).
  rewrite AImg.ref_mrd_overlay by (rewrite wa_unsigned by lia;lia).
  destruct (m (wa x));[eauto|contradiction].
Qed.
Lemma window m a sz bs off n : rw_cells psegsAS m a [CB sz bs] -> (off+n<=sz)%nat ->
  exists sub, length sub=n /\ rw_cells psegsAS m (a+Z.of_nat off) [CB n sub].
Proof.
  intros C LIM. pose proof C as [[[LEN _] _] _]. change (length bs=sz) in LEN. subst sz.
  exists (firstn n (skipn off bs)). split;[rewrite length_firstn,length_skipn;lia|].
  exact (proj1 (proj2 (A_uwbodyFS.cb_split3 m a bs off n C LIM))).
Qed.
Lemma shadow m a n : 0<=a -> a mod 8=0 -> (0<n)%nat ->
  shz0 psegsAS m a (8*Z.of_nat n) -> shw psegsAS m a (8*Z.of_nat n) ->
  rw_cells psegsAS m (shadow_of a) [CB n (repeat (Z_to_bv 8 0) n)].
Proof.
  intros A AL N Z W. unfold shz0,u8ro in Z;unfold shw in W.
  assert (E:nshz a (8*Z.of_nat n)=n).
  { apply Nat2Z.inj. rewrite ShzArithA.nshz_val by lia. Z.div_mod_to_equations;lia. }
  rewrite E in Z,W. split;[split|];[cbn;split;[apply repeat_length|exact I]| |cbn [cells_size csize]; rewrite Nat.add_0_r; exact W].
  cbn [cells_bytes cbytes];rewrite app_nil_r;exact Z.
Qed.
Lemma zeros m a n : 0<=a -> a mod 8=0 -> (0<n)%nat -> shz0 psegsAS m a (8*Z.of_nat n) ->
  wr_at psegsAS m (shadow_of a) (Z.of_nat n) ->
  rw_cells psegsAS m (shadow_of a) [CB n (repeat (Z_to_bv 8 0) n)].
Proof.
  intros A AL N Z W. apply shadow;try assumption. unfold shw. rewrite ShzArithA.nshz_val by lia.
  replace ((a+8*Z.of_nat n-1)/8-a/8+1) with (Z.of_nat n) by (Z.div_mod_to_equations;lia). exact W.
Qed.
Lemma first24 m a j0 j1 j2 rest :
  rw_cells psegsAS m a (C8 j0::C8 j1::C8 j2::rest) ->
  (exists bs, rw_cells psegsAS m a [CB 24 bs]) /\ rw_cells psegsAS m (a+24) rest.
Proof.
  intro C. pose proof (rw_cells_merge psegsAS m a [] [C8 j0;C8 j1;C8 j2] rest C) as C2. cbn [app cells_size csize Nat.add] in C2.
  destruct (proj1 (Startup_kit.rw_cells_app psegsAS m a [CB 24 (cells_bytes [C8 j0;C8 j1;C8 j2])] rest) C2) as (C3 & C4).
  split;[eexists;exact C3|exact C4].
Qed.
Lemma writable24 m a : AddrAS.img_hi<=a -> wr_at psegsAS m a 24 ->
  exists b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : byte, rw_cells psegsAS m a [C1 b0;C1 b1;C1 b2;C1 b3;C1 b4;C1 b5;C1 b6;C1 b7;C1 b8;C1 b9;C1 b10;C1 b11;C1 b12;C1 b13;C1 b14;C1 b15;C1 b16;C1 b17;C1 b18;C1 b19;C1 b20;C1 b21;C1 b22;C1 b23].
Proof.
  intros I W. destruct (available m a 24 I W) as (bs & [[WF RD] WR]).
  destruct WF as [N _]. change (length bs=24%nat) in N.
  do 24 (destruct bs as [|? bs];[discriminate N|]). destruct bs;[|discriminate N].
  do 24 eexists. split;[split;[cbn;repeat split|exact RD]|exact WR].
Qed.
Lemma writable32 m a : AddrAS.img_hi<=a -> wr_at psegsAS m a 32 ->
  exists b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : byte, rw_cells psegsAS m a [C1 b0;C1 b1;C1 b2;C1 b3;C1 b4;C1 b5;C1 b6;C1 b7;C1 b8;C1 b9;C1 b10;C1 b11;C1 b12;C1 b13;C1 b14;C1 b15;C1 b16;C1 b17;C1 b18;C1 b19;C1 b20;C1 b21;C1 b22;C1 b23;C1 b24;C1 b25;C1 b26;C1 b27;C1 b28;C1 b29;C1 b30;C1 b31].
Proof.
  intros I W. destruct (available m a 32 I W) as (bs & [[WF RD] WR]).
  destruct WF as [N _]. change (length bs=32%nat) in N.
  do 32 (destruct bs as [|? bs];[discriminate N|]). destruct bs;[|discriminate N].
  do 32 eexists. split;[split;[cbn;repeat split|exact RD]|exact WR].
Qed.
