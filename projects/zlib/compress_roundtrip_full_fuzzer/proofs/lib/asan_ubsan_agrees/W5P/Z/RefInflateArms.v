(* w5-carry r2 (unit-d): Z/RefInflateArms.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import InffastSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import BvAux.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateOkb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateCalleeSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateCalleeSpec2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInffastGen.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefItableGen.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeFCw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateSafeFR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_BAD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_TERM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LIT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_TYPE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LENGTH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DICT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_CHECK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_COPY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_STORED.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_HCRC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_NAME.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_EXTRA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_HDR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_FLAGS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_HEAD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DISTEXT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LENEXT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_MATCH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LEN.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_TABLE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateA_LENLENS1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LENLENS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_CODELENS1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_CODELENS11.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Inflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Arms.

  Definition codelens_chain (flush : Z) (w : iw) : bool :=
    codelens_okb w && match codelens_next flush w with Some w2 => len__chain w2 | None => true end.

  Definition lenlens_chain (flush : Z) (w : iw) : bool :=
    lenlens_okb w && match lenlens_next w with Some w2 => codelens_chain flush w2 | None => true end.

  Definition table_chain (flush : Z) (w : iw) : bool :=
    match table_next w with Some w2 => lenlens_chain flush w2 | None => true end.

  Definition okL (flush : Z) (w : iw) : bool :=
    let s := w_s w in let m := is_mode s in
    if (m =? DICT) || (m =? MEM) || (m =? SYNC) then true
    else leave_okb s &&
      (if m =? DISTEXT then distext_chain w
       else if m =? DIST then dist_chain w
       else if m =? LENEXT then lenext_chain w
       else if m =? MATCH then match_okb s
       else if m =? LEN then len_chain w
       else if m =? LEN_ then len__chain w
       else if m =? TABLE then table_chain flush w
       else if m =? LENLENS then lenlens_chain flush w
       else if m =? CODELENS then codelens_chain flush w
       else true).
  Local Ltac xe_leaf := split; [assumption | repeat (split; [first [assumption | reflexivity] |]); first [assumption | reflexivity]].

  Local Ltac okL_at H Hm := unfold okL in H; cbn [w_s w_c w_r] in H; rewrite Hm in H; cbn -[leave_okb distext_chain dist_chain lenext_chain match_okb len_chain len__chain table_chain lenlens_chain codelens_chain iset_mode] in H.
  Local Ltac ok_leave := intros flush w Hm H; okL_at H Hm; first [exact H | apply andb_prop in H; exact (proj1 H)].
  Local Ltac ok_both := intros flush w Hm H; okL_at H Hm; apply andb_prop in H; exact H.

  Lemma okL_plain : forall flush s c r m,
    is_mode s = m ->
    In m [HEAD; FLAGS; TIME; OS; EXLEN; EXTRA; NAME; COMMENT; HCRC; DICTID; TYPE; TYPEDO; STORED; COPY_; COPY; LIT; CHECK; LENGTH; DONE; BAD] ->
    okL flush (mkW s c r) = leave_okb s.
  Proof.
    intros flush s c r m Hm Hin. unfold okL. cbn [w_s w_c w_r]. rewrite Hm. cbn in Hin.
    repeat (destruct Hin as [<-|Hin]; [cbn -[leave_okb]; apply Bool.andb_true_r|]). destruct Hin.
  Qed.
  Local Ltac inm := cbn; repeat (first [left; reflexivity | right]).

  Lemma okL_carry : forall flush s c r s' c' r' m m',
    is_mode s = m -> okL flush (mkW s c r) = true ->
    In m [HEAD; FLAGS; TIME; OS; EXLEN; EXTRA; NAME; COMMENT; HCRC; DICTID; TYPE; TYPEDO; STORED; COPY_; COPY; LIT; CHECK; LENGTH; DONE; BAD] ->
    is_mode s' = m' ->
    In m' [HEAD; FLAGS; TIME; OS; EXLEN; EXTRA; NAME; COMMENT; HCRC; DICTID; TYPE; TYPEDO; STORED; COPY_; COPY; LIT; CHECK; LENGTH; DONE; BAD] ->
    is_wrap s' = is_wrap s -> is_flags s' = is_flags s -> is_check s' = is_check s ->
    okL flush (mkW s' c' r') = true.
  Proof.
    intros flush s c r s' c' r' m m' Hm H Hin Hm' Hin' E1 E2 E3.
    rewrite (okL_plain flush s c r m Hm Hin) in H. rewrite (okL_plain flush s' c' r' m' Hm' Hin').
    unfold leave_okb in *. rewrite E1, E2, E3. exact H.
  Qed.
  Lemma hcrc_on_flags : forall s, hcrc_on s = true -> (is_flags s =? 0) = false.
  Proof.
    intros s H. unfold hcrc_on in H. apply andb_prop in H. destruct H as [H _].
    apply Z.eqb_neq. intros E. rewrite E in H. discriminate H.
  Qed.

  Lemma okL_hcrc : forall flush s s' c' r' m', hcrc_on s = true -> is_mode s' = m' ->
    In m' [HEAD; FLAGS; TIME; OS; EXLEN; EXTRA; NAME; COMMENT; HCRC; DICTID; TYPE; TYPEDO; STORED; COPY_; COPY; LIT; CHECK; LENGTH; DONE; BAD] ->
    is_flags s' = is_flags s -> okL flush (mkW s' c' r') = true.
  Proof.
    intros flush s s' c' r' m' Hon Hm' Hin' E2. rewrite (okL_plain flush s' c' r' m' Hm' Hin').
    unfold leave_okb. rewrite E2, (hcrc_on_flags s Hon). cbn [negb]. rewrite Bool.orb_true_r. reflexivity.
  Qed.
  Local Ltac carry m m' := intros; eapply (okL_carry _ _ _ _ _ _ _ m m'); [eassumption | eassumption | inm | reflexivity | inm | reflexivity | reflexivity | reflexivity].
  Local Ltac hcarry m' := intros; eapply (okL_hcrc _ _ _ _ _ m'); [eassumption | reflexivity | inm | reflexivity].

  Local Ltac okL_goal m := unfold okL; cbn [w_s w_c w_r]; rewrite m; cbn -[leave_okb distext_chain dist_chain lenext_chain match_okb len_chain len__chain table_chain lenlens_chain codelens_chain iset_mode].

End Arms.
