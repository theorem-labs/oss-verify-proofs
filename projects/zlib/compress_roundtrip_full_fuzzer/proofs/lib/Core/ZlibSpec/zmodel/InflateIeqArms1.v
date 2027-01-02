(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [comment removed for export] *)
(*                           (round B of the 1.4 top, TrArms route P): rt14 REPLACE; the HEAD case at iv_16 = false
   takes the iv_16 script (both branches check the window size first at 1.4).  Edits marked [14]. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateGarbBase Core.ZlibSpec.zmodel.InflateGarb ubsan_halts.ZlibSpec.zmodel.InflateInv
  Core.ZlibSpec.zmodel.InflateInvRun ubsan_halts.ZlibSpec.zmodel.InflateInvTab Core.ZlibSpec.zmodel.InflateInvDec
  Core.ZlibSpec.zmodel.InflateInvKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZlibSpec.zmodel.InflateIeq
  Core.ZlibSpec.zmodel.InflateIeqKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section C1.
  Variables (iv : ivariant) (flush : Z).

  Ltac prep Hm SQ s1 s2 c r :=
    dstate1 s1; dstate2 s2; dcall c; dregs r; cdt_red; proj_cbn_in Hm; subst; seq_open SQ.

  Lemma I_DONE : forall s1 s2 c d r, is_mode s1 = DONE ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_DONE (mkW s1 c r)) (arm_DONE (mkW s2 (cdt c d) r)).
  Proof. intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_DONE. wred. weq_auto. Qed.

  Lemma I_BAD : forall s1 s2 c d r, is_mode s1 = BAD ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_BAD (mkW s1 c r)) (arm_BAD (mkW s2 (cdt c d) r)).
  Proof. intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_BAD. wred. weq_auto. Qed.

  Lemma I_MEM : forall s1 s2 c d r, is_mode s1 = MEM ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_MEM (mkW s1 c r)) (arm_MEM (mkW s2 (cdt c d) r)).
  Proof. intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_MEM. wred. weq_auto. Qed.

  Lemma I_SYNC : forall s1 s2 c d r, is_mode s1 = SYNC ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_SYNC (mkW s1 c r)) (arm_SYNC (mkW s2 (cdt c d) r)).
  Proof. intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_SYNC. wred. weq_auto. Qed.

  Lemma I_LIT : forall s1 s2 c d r, is_mode s1 = LIT ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_LIT (mkW s1 c r)) (arm_LIT (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_LIT. wred.
    destruct (r_left =? 0); wred; weq_auto.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma I_TYPEDO : forall s1 s2 c d r, is_mode s1 = TYPEDO ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_TYPEDO iv flush (mkW s1 c r)) (arm_TYPEDO iv flush (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ.
    prep Hm SQ s1 s2 c r.
    unfold arm_TYPEDO. wred.
    destruct (negb (f_last =? 0)); wred; [weq_auto|].
    nb.
    set (t := BITSv (Z.shiftr ho 1) 2). destruct (t =? 0); wred; [weq_auto|].
    destruct (t =? 1); wred; [destruct (iv_flush_exits iv && (flush =? Z_TREES)); wred; weq_auto|].
    destruct (t =? 2); wred; weq_auto.
  Qed.

  (* [comment removed for export] *)
  Lemma I_TYPEDO' : forall s1 s2 c d r, is_mode s1 = TYPE ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_TYPEDO iv flush (mkW s1 c r)) (arm_TYPEDO iv flush (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ.
    prep Hm SQ s1 s2 c r.
    unfold arm_TYPEDO. wred.
    destruct (negb (f_last =? 0)); wred; [weq_auto|].
    nb.
    set (t := BITSv (Z.shiftr ho 1) 2). destruct (t =? 0); wred; [weq_auto|].
    destruct (t =? 1); wred; [destruct (iv_flush_exits iv && (flush =? Z_TREES)); wred; weq_auto|].
    destruct (t =? 2); wred; weq_auto.
  Qed.

  Lemma I_TYPE : forall s1 s2 c d r, is_mode s1 = TYPE ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_TYPE iv flush (mkW s1 c r)) (arm_TYPE iv flush (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. unfold arm_TYPE.
    destruct (iv_flush_exits iv && ((flush =? Z_BLOCK) || (flush =? Z_TREES))).
    - cbn [aleave RREL]. split; [destruct c; reflexivity|]. split; [reflexivity|]. exact SQ.
    - exact (I_TYPEDO' s1 s2 c d r Hm SQ).
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma I_DICT : forall s1 s2 c d r, is_mode s1 = DICT ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_DICT iv flush (mkW s1 c r)) (arm_DICT iv flush (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_DICT, RESTORE. wred.
    destruct (f_havedict =? 0); wred; [weq_auto|].
    chain I_TYPE.
  Qed.

  Lemma I_DICTID : forall s1 s2 c d r, is_mode s1 = DICTID ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_DICTID iv flush (mkW s1 c r)) (arm_DICTID iv flush (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_DICTID. wred.
    nb. chain I_DICT.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma I_COPY : forall s1 s2 c d r, is_mode s1 = COPY ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_COPY (mkW s1 c r)) (arm_COPY (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_COPY. wred.
    destruct (negb (f_length =? 0)); wred; [| weq_auto].
    match goal with |- context [?x =? 0] => destruct (x =? 0) end; wred; weq_auto.
  Qed.

  Lemma I_COPY_ : forall s1 s2 c d r, is_mode s1 = COPY_ ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_COPY_ (mkW s1 c r)) (arm_COPY_ (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_COPY_. wred. chain I_COPY.
  Qed.

  Lemma I_STORED : forall s1 s2 c d r, is_mode s1 = STORED ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_STORED iv flush (mkW s1 c r)) (arm_STORED iv flush (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_STORED. wred.
    nb.
    destruct (negb (Z.land ho 65535 =? Z.lxor (Z.shiftr ho 16) 65535)); wred; [weq_auto|].
    destruct (iv_flush_exits iv && (flush =? Z_TREES)); wred; [weq_auto|].
    chain I_COPY_.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma I_LENGTH : forall s1 s2 c d r, is_mode s1 = LENGTH ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_LENGTH (mkW s1 c r)) (arm_LENGTH (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_LENGTH. wred.
    destruct (negb (f_wrap =? 0) && negb (f_flags =? 0)); wred; [| chain I_DONE].
    nb.
    destruct (negb (Z.land f_wrap 4 =? 0) && negb (ho =? Z.land f_total 4294967295)); wred; [weq_auto|].
    chain I_DONE.
  Qed.

  Lemma I_CHECK : forall s1 s2 c d r, is_mode s1 = CHECK ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_CHECK (mkW s1 c r)) (arm_CHECK (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_CHECK. wred.
    destruct (Z.eqb_spec f_wrap 0) as [->|W0]; bsimp; wred.
    { chain I_LENGTH. }
    (* [comment removed for export] *)
    assert (EC : g_check = f_check).
    { apply CK. first [reflexivity | rewrite (proj2 (Z.eqb_neq _ _) W0); reflexivity]. }
    subst g_check.
    nb.
    destruct (negb (Z.land f_wrap 4 =? 0) && negb (wrap32 (r_out - r_left) =? 0)); wred;
      destruct (negb (Z.land f_wrap 4 =? 0) && negb (_ =? _)); wred; first [weq_auto | chain I_LENGTH].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma I_HCRC : forall s1 s2 c d r, is_mode s1 = HCRC ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_HCRC (mkW s1 c r)) (arm_HCRC (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_HCRC. wred.
    destruct (negb (Z.land f_flags 512 =? 0)); wred; [| weq_auto].
    nb.
    destruct (negb (Z.land f_wrap 4 =? 0) && negb (ho =? Z.land f_check 65535)); wred; weq_auto.
  Qed.

  Lemma I_COMMENT : forall s1 s2 c d r, is_mode s1 = COMMENT ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_COMMENT (mkW s1 c r)) (arm_COMMENT (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_COMMENT, name_like. wred.
    destruct (negb (Z.land f_flags 4096 =? 0)); wred; [| chain I_HCRC].
    destruct (r_have =? 0); wred; [weq_auto|].
    destruct (scan_zero c_input r_next r_have) as [copy len].
    destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); wred;
      destruct (negb (len =? 0)); wred; first [weq_auto | chain I_HCRC].
  Qed.

  Lemma I_NAME : forall s1 s2 c d r, is_mode s1 = NAME ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_NAME (mkW s1 c r)) (arm_NAME (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_NAME, name_like. wred.
    destruct (negb (Z.land f_flags 2048 =? 0)); wred; [| chain I_COMMENT].
    destruct (r_have =? 0); wred; [weq_auto|].
    destruct (scan_zero c_input r_next r_have) as [copy len].
    destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); wred;
      destruct (negb (len =? 0)); wred; first [weq_auto | chain I_COMMENT].
  Qed.

  Lemma I_EXTRA : forall s1 s2 c d r, is_mode s1 = EXTRA ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_EXTRA (mkW s1 c r)) (arm_EXTRA (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_EXTRA. wred.
    destruct (Z.eqb_spec (Z.land f_flags 1024) 0) as [F|F]; bsimp; wred; [chain I_NAME|].
    (* [comment removed for export] *)
    specialize (LEN eq_refl). subst g_length.
    match goal with |- context [negb (?x =? 0)] => destruct (negb (x =? 0)) end; wred.
    - destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); wred;
        match goal with |- context [negb (?x =? 0)] => destruct (negb (x =? 0)) end; wred; first [weq_auto | chain I_NAME].
    - destruct (negb (f_length =? 0)); wred; first [weq_auto | chain I_NAME].
  Qed.

  Lemma I_EXLEN : forall s1 s2 c d r, is_mode s1 = EXLEN ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_EXLEN (mkW s1 c r)) (arm_EXLEN (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_EXLEN. wred.
    destruct (Z.eqb_spec (Z.land f_flags 1024) 0) as [F|F]; bsimp; wred.
    { apply I_EXTRA; [reflexivity | weq_auto]. intros X. exfalso. live_red_in X. rewrite F in X. cbn in X.
      destruct X as [X|X]; discriminate X. }   (* F1: the length premise is a disjunction (hlen_live EXTRA = false) *)
    nb.
    destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); wred; chain I_EXTRA.
  Qed.

  Lemma I_OS : forall s1 s2 c d r, is_mode s1 = OS ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_OS (mkW s1 c r)) (arm_OS (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_OS. wred.
    nb.
    destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); wred; chain I_EXLEN.
  Qed.

  Lemma I_TIME : forall s1 s2 c d r, is_mode s1 = TIME ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_TIME (mkW s1 c r)) (arm_TIME (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_TIME. wred.
    nb.
    destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); wred; chain I_OS.
  Qed.

  Lemma I_FLAGS : forall s1 s2 c d r, is_mode s1 = FLAGS ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_FLAGS (mkW s1 c r)) (arm_FLAGS (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm SQ. prep Hm SQ s1 s2 c r. unfold arm_FLAGS. wred.
    nb.
    destruct (negb (Z.land (swrap32 ho) 255 =? Z_DEFLATED)); wred; [weq_auto|].
    destruct (negb (Z.land (swrap32 ho) 57344 =? 0)); wred; [weq_auto|].
    destruct (negb (Z.land (swrap32 ho) 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); wred; chain I_TIME.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* E1 respec: the named premise HEADW0 (InflateIeq) closes the wbits-0 branch, where HEAD stores wbits 15 (gzip) or
     len = BITS(4) + 8 (zlib, up to 23) over a state that has no window. *)
  Lemma I_HEAD : forall s1 s2 c d r, is_mode s1 = HEAD -> HEADW0 s1 ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_HEAD iv (mkW s1 c r)) (arm_HEAD iv (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm H0 SQ. unfold HEADW0 in H0. prep Hm SQ s1 s2 c r. unfold arm_HEAD. wred.
    destruct (Z.eqb_spec f_wrap 0) as [->|W0]; bsimp; wred; [weq_auto|].
    nb.
    destruct (Z.eqb_spec f_wbits 0) as [FW0|FW0].
    { cbn [is_wbits is_wrap is_window_blk] in H0. specialize (H0 FW0 W0). subst f_window_blk.
      pose proof WW as [WB WR].
      Local Ltac ihw WR :=
        lazymatch goal with
        | |- WDW _ =>
            unfold WDW; cbn [is_wbits is_wrap is_window_blk is_sane is_whave is_wsize is_wnext is_window] in WR |- *;
            split; [| exact WR];
            try (match goal with |- context [BITSv ?h 4] => pose proof (BITSv_bound h 4 ltac:(lia)) end);
            lia
        end.
      wred.
      destruct (negb (Z.land f_wrap 2 =? 0) && (ho =? 35615)); wred; [weq_auto; ihw WR|].
      destruct ((Z.land f_wrap 1 =? 0) || negb (wrap64 (shl32 (BITSv ho 8) 8 + Z.shiftr ho 8) mod 31 =? 0)); wred; [weq_auto|].
      destruct (negb (BITSv ho 4 =? Z_DEFLATED)); wred; [weq_auto|].
      destruct (iv_16 iv); wred.
      { (* iv_16: the header check first *)
        rewrite ?(proj2 (Z.eqb_eq f_wbits 0) FW0); bsimp.
        match goal with |- context [(15 <? ?l) || ?b] => destruct ((15 <? l) || b) end; wred; [weq_auto; ihw WR|].
        destruct (iv_aux iv); wred; destruct (negb (Z.land (Z.shiftr ho 4) 512 =? 0)); wred; weq_auto; ihw WR. }
      (* [14] rt14: the iv_16 = false branch is the 1.4 order too, so the iv_16 script *)
      rewrite ?(proj2 (Z.eqb_eq f_wbits 0) FW0); bsimp.
      match goal with |- context [(15 <? ?l) || ?b] => destruct ((15 <? l) || b) end; wred; [weq_auto; ihw WR|].
      destruct (iv_aux iv); wred; destruct (negb (Z.land (Z.shiftr ho 4) 512 =? 0)); wred; weq_auto; ihw WR. }
    destruct (negb (Z.land f_wrap 2 =? 0) && (ho =? 35615)); wred; [weq_auto|].
    destruct ((Z.land f_wrap 1 =? 0) || negb (wrap64 (shl32 (BITSv ho 8) 8 + Z.shiftr ho 8) mod 31 =? 0)); wred; [weq_auto|].
    destruct (negb (BITSv ho 4 =? Z_DEFLATED)); wred; [weq_auto|].
    destruct (iv_16 iv); wred.
    { (* iv_16: the header check first *)
      rewrite ?(proj2 (Z.eqb_neq f_wbits 0) FW0); bsimp.
      match goal with |- context [(15 <? ?l) || ?b] => destruct ((15 <? l) || b) end; wred; [weq_auto|].
      destruct (iv_aux iv); wred; destruct (negb (Z.land (Z.shiftr ho 4) 512 =? 0)); wred; weq_auto. }
    (* [14] rt14: the iv_16 = false branch is the 1.4 order too, so the iv_16 script *)
    rewrite ?(proj2 (Z.eqb_neq f_wbits 0) FW0); bsimp.
    match goal with |- context [(15 <? ?l) || ?b] => destruct ((15 <? l) || b) end; wred; [weq_auto|].
    destruct (iv_aux iv); wred; destruct (negb (Z.land (Z.shiftr ho 4) 512 =? 0)); wred; weq_auto.
  Qed.
End C1.
