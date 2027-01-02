(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia FunctionalExtensionality.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzReadM GzReadFacts GzipReadFileErrorModel
  GzipAvailModel ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
Import ListNotations. Local Open Scope Z_scope.
Module M:=GzipReadFileErrorModel. Module V:=GzipAvailModel.
Definition before g bi ii got er := gz_set_in (Some (bi,V.contents g ii got)) (M.flagged (gz_set_again 0 g) er).

Lemma change_input {G:Type} (hk:ZHooksS.gzhooks G) g ci s :
  ZIface.sbind (GzErrorS.gz_error_h hk g (-1) (Some s)) (fun h=>ZIface.sret (gz_set_in ci h)) =
  GzErrorS.gz_error_h hk (gz_set_in ci g) (-1) (Some s).
Proof.
  extensionality gs. unfold GzErrorS.gz_error_h,ZIface.sbind.
  rewrite ZIface.mbind_assoc'. cbv beta iota zeta. f_equal.
  extensionality u;destruct u as [u gs1]. cbn [fst snd]. replace (-1=?ZIface.Z_MEM_ERROR) with false by reflexivity. cbv iota beta. rewrite ZIface.mbind_assoc'. f_equal.
  extensionality v;destruct v as [[a|] gs2];reflexivity.
Qed.

Local Opaque GzErrorS.gz_error_h.
Theorem reported strerr garb g bi ii t sc cfg s e l r got sy er :
  let n:=gz_size g-gz_avail_in g in let hk:=ZHooksS.hooksS garb in
  (gz_err g=0 \/ gz_err g= -5) -> gz_eof g=0 -> gz_in g=Some (bi,ii) ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] s 0=(r,got,sy,er) -> r<0 -> M.report er got ->
  GzReadM.gz_avail_m strerr (@GzErrorS.gz_error_h) hk g (ZHooksS.mkGS t sc cfg s e l) =
  ZIface.sbind (GzErrorS.gz_error_h hk (before g bi ii got er) (-1) (Some (strerr er)))
      (fun h=>ZIface.sret (-1,h)) (ZHooksS.mkGS t sc cfg sy er l).
Proof.
  intros n hk errors eof input eval negative report.
  destruct (GzReadFacts.gz_avail_m_load strerr _ hk g bi ii (ZHooksS.mkGS t sc cfg s e l) errors eof input)
    as (k & bind & tail). rewrite bind;fold n hk.
  set (gc:=gz_set_in (Some (bi,GzReadFacts.gz_avail_ii g ii)) g).
  rewrite (M.reported_load strerr _ garb gc n t sc cfg s e l r got sy er negative report eval).
  set (gx:=M.flagged (gz_set_again 0 gc) er).
  assert (updated:before g bi ii got er=gz_set_in (Some (bi,V.contents g ii got)) gx)
    by (unfold before,gx,M.flagged;destruct (er=?SysState.EAGAIN);reflexivity).
  rewrite updated,<-change_input. unfold ZIface.sbind;rewrite !ZIface.mbind_assoc'. f_equal.
  extensionality v;destruct v as [h gs];cbn [ZIface.sret Prog.mbind fst snd]. rewrite tail;reflexivity.
Qed.

Lemma read_before g bi ii got er: GzReadM.gz_rhinv g -> gz_in g=Some (bi,ii) -> GzReadM.gz_rhinv (before g bi ii got er).
Proof.
  intros read input. unfold before. apply (GzReadFacts.rhinv_set_in _ bi ii).
  - unfold M.flagged;destruct (er=?SysState.EAGAIN);apply GzReadFacts.rhinv_set_again;try (left;reflexivity);try (right;reflexivity).
    apply GzReadFacts.rhinv_set_again;[exact read|left;reflexivity]. exact read.
  - unfold M.flagged;destruct (er=?SysState.EAGAIN);exact input.
  - apply V.lengths.
Qed.



Section Window.
Local Open Scope nat_scope.
Definition at_window q n (xs ys:list Z) :=
  forall j,q<=j<q+n -> nth j xs 0%Z=nth j ys 0%Z.
Lemma from_slice q n xs ys: firstn n (skipn q xs)=firstn n (skipn q ys) -> at_window q n xs ys.
Proof.
  intros equal j range. pose proof (f_equal (fun l=>nth (j-q) l 0%Z) equal) as equal_nth. cbv beta in equal_nth.
  rewrite !GzReadFacts.nth_firstn_lt,!GzReadFacts.nth_skipn0 in equal_nth by lia.
  replace (q+(j-q)) with j in equal_nth by lia;exact equal_nth.
Qed.
Lemma to_slice q n xs ys: q+n<=length xs -> q+n<=length ys -> at_window q n xs ys ->
  firstn n (skipn q xs)=firstn n (skipn q ys).
Proof.
  intros fit1 fit2 same. apply (nth_ext _ _ 0%Z 0%Z).
  - rewrite !length_firstn,!length_skipn;lia.
  - intros k inside;rewrite length_firstn,length_skipn in inside.
    rewrite !GzReadFacts.nth_firstn_lt,!GzReadFacts.nth_skipn0 by lia. apply same;lia.
Qed.
Lemma compaction q n xs ys: q+n<=length xs -> q+n<=length ys -> at_window q n xs ys ->
  at_window q n (GzReadM.fwd_copy xs q 0 n) (GzReadM.fwd_copy ys q 0 n).
Proof.
  intros fit1 fit2 same j range. rewrite !GzReadFacts.fwd_copy_nth0 by lia.
  destruct (Nat.ltb_spec j n);apply same;lia.
Qed.
Lemma overwritten q n i got xs ys: i+length got<=length xs -> i+length got<=length ys -> at_window q n xs ys ->
  at_window q n (GzReadM.write_at xs i got) (GzReadM.write_at ys i got).
Proof.
  revert i xs ys;induction got as [|b tail IH];intros i xs ys fit1 fit2 same;[exact same|].
  cbn [length] in fit1,fit2. cbn [GzReadM.write_at]. apply IH;try (rewrite GzReadFacts.upd_at_length;lia).
  intros j range;rewrite !GzReadFacts.upd_at_nth by lia. destruct (j=?i);auto.
Qed.
End Window.

Lemma original_slice g xs ys q got :
  let ai:=gz_avail_in g in let n:=Z.to_nat ai in let j:=Z.to_nat q in
  0<=ai -> (0<ai -> gz_next_in g=GpBuf q) ->
  (j+n<=length xs)%nat -> (j+n<=length ys)%nat -> (n+length got<=length xs)%nat -> (n+length got<=length ys)%nat ->
  firstn n (skipn j xs)=firstn n (skipn j ys) ->
  firstn n (skipn j (V.contents g xs got))=firstn n (skipn j (V.contents g ys got)).
Proof.
  intros ai n j bounds cursor lx ly wx wy previous. apply to_slice;try (rewrite V.lengths;lia).
  unfold V.contents;fold ai n;apply overwritten;try (rewrite GzReadFacts.gz_avail_ii_length;lia).
  pose proof (from_slice j n xs ys previous) as old. unfold GzReadFacts.gz_avail_ii;fold ai.
  destruct (ai=?0) eqn:empty;[exact old|]. apply Z.eqb_neq in empty. rewrite (cursor ltac:(lia)).
  destruct (q=?0);[exact old|apply compaction;assumption].
Qed.

Definition retry er := if er=?SysState.EAGAIN then 1 else 0.
Lemma before_set g bi ii got er :
  before g bi ii got er=gz_set_in (Some (bi,V.contents g ii got)) (gz_set_again (retry er) g).
Proof. unfold before,M.flagged,retry;destruct (er=?SysState.EAGAIN);reflexivity. Qed.
Lemma ranges_before g bi ii got er :
  gz_ranges g -> gz_in g=Some (bi,ii) -> 0<=gz_avail_in g+Z.of_nat (length got)<=gz_size g ->
  Forall (fun b:Z=>0<=b<256) got -> gz_ranges (before g bi ii got er).
Proof.
  intros old input count bytes.
  pose proof (V.ranges_flag (er=?SysState.EAGAIN) g bi ii 1 got old input count bytes) as added.
  rewrite before_set;unfold gz_ranges in old,added |- *.
  destruct old as (have & pos & mode & fd & size & want & direct & junk & how & _ & start & eof & past & lev & strat & reset & fin & skip & err & old_pending & out & _ & position).
  destruct added as (_ & _ & _ & _ & _ & _ & _ & _ & _ & again & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & valid & _).
  repeat first [assumption|split].
Qed.
