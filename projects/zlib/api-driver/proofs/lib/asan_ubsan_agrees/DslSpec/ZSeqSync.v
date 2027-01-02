(* unit-d (Part D, E17 row SEQ_inflateSync,          ): the twin congruence of the model's inflateSync (pure: no hooks).
   Equal results and SEQ states, under two NAMED premises that SEQ (InflateIeq) does not carry today (note
                              ):
   - [HV]: a call that starts in SYNC resumes the search from state->have, which SEQ ties only in LENLENS / CODELENS;
   - [CKS]: on success the call switches to TYPE with wrap & ~4 and keeps check, which SEQ's live_check then asks to be
     equal (wrap <> 0) although the entry (BAD / SYNC / HEAD / MEM) did not tie it.
   The respec              ruled at        (live_check at HEAD / BAD / MEM / SYNC when wrap <> 0 and flags <> -1; have tied
   in SYNC) discharges both.
   r2 (                    item 4): every ivariant, so the set-16 driver's model ivar_16 too; the variant's iv_16 step (wbits
   0 -> 15, 15u) acts the same on both twins (wbits is in icoreq), and keeps WDW under [WCL] (no window at wbits 0, pinv's
   appended conjunct), a third named premise. NEW.
   r3 (the SEQ respec,                       ): HV is SEQX's new conjunct and CKS follows from the new live_check, so both
   leave the statement; WCL stays. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateSync InflateInv InflateIeq.
From Stdlib Require Import ZArith NArith List Lia Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the drain of whole bytes from the bit buffer, on (hold, bits, acc) only *)
Fixpoint sync_sd (f : nat) (h b : Z) (acc : list Z) : Z * Z * list Z :=
  match f with
  | O => (h, b, acc)
  | S f' => if Z.leb 8 b then sync_sd f' (Z.shiftr h 8) (b - 8) (acc ++ [Z.land h 255]) else (h, b, acc)
  end.

Lemma sync_drain_sd : forall f s acc,
  sync_drain f s acc = (let '(h, b, buf) := sync_sd f (is_hold s) (is_bits s) acc in (iset_bits (iset_hold s h) b, buf)).
Proof.
  induction f as [|f IH]; intros s acc; cbn [sync_drain sync_sd].
  - destruct s; reflexivity.
  - destruct (Z.leb 8 (is_bits s)) eqn:E.
    + rewrite IH. cbn [is_hold is_bits iset_hold iset_bits].
      destruct (sync_sd f (Z.shiftr (is_hold s) 8) (is_bits s - 8) (acc ++ [Z.land (is_hold s) 255])) as [[h b] buf].
      destruct s; reflexivity.
    + destruct s; reflexivity.
Qed.

Local Ltac pcbn := cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave
                  is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits
                  is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits
                  iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits
                  iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra
                  iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens
                  iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits fst snd].
Local Ltac lred_in H :=
  cbv beta iota zeta delta [live_check live_length hlen_live live_offset live_was live_extra live_lenbits live_distbits live_dyn
       live_codes codes_live] in H;
  cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave
       is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits
       is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits
       iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits
       iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra
       iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens
       iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits] in H;
  cbv beta iota zeta delta [
       HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY
       TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC] in H;
  cbn [andb orb negb Z.eqb Z.ltb Z.leb Z.compare Pos.compare Pos.compare_cont Pos.eqb] in H.

(** the window facts after inflateReset's clear (wsize = whave = wnext = 0, sane = 1) *)
Lemma WDW_reset : forall s wb sn, WDW s -> sn = 1 -> 0 <= wb <= 23 -> wb = is_wbits s \/ is_window_blk s = None ->
  0 <= wb <= 23 /\ sn = 1 /\ 0 <= 0 <= 0 /\ 0 <= 0 <= 0 /\ (0 <> 0 -> 0 < 0 -> 0 = 0)
  /\ match is_window_blk s with
     | Some _ => arr_len (is_window s) = 2 ^ wb /\ (0 = 0 \/ 0 = 2 ^ wb)
     | None => 0 = 0 /\ arr_len (is_window s) = 0
     end.
Proof.
  intros s wb sn (_ & _ & _ & _ & _ & W6) Esn Hwb Ewb. split; [exact Hwb|]. split; [exact Esn|]. split; [lia|]. split; [lia|].
  split; [intros; lia|].
  destruct (is_window_blk s) as [w|] eqn:E.
  - destruct Ewb as [-> | X]; [| discriminate X]. destruct W6 as [W6 _]. split; [exact W6| left; reflexivity].
  - destruct W6 as [_ W6]. split; [reflexivity| exact W6].
Qed.


(** r3: under the respec, a header read and a wrapper make the check live at every mode *)
Lemma live_check_wrap_flags : forall s, is_flags s <> -1 -> is_wrap s <> 0 -> live_check s = true.
Proof.
  intros s F W. unfold live_check. cbv zeta.
  rewrite (proj2 (Z.eqb_neq _ _) F), (proj2 (Z.eqb_neq _ _) W). cbn [negb].
  destruct ((is_mode s =? DICT) || (FLAGS <=? is_mode s) && (is_mode s <=? HCRC)); [reflexivity|].
  cbn [orb]. rewrite Bool.orb_true_r. reflexivity.
Qed.

(** E17 SEQ_inflateSync: same ZRet, SEQ states *)
Theorem SEQ_inflateSync : forall iv s1 s2 zc,
  SEQ s1 s2 ->
  (* WCL (r2): the variant's iv_16 step widens wbits 0 to 15; no window there (pinv's WCL) *)
  (iv_16 iv = true -> is_wbits s1 = 0 -> is_window_blk s1 = None) ->
  snd (inflateSync_m iv s2 zc) = snd (inflateSync_m iv s1 zc)
  /\ SEQ (fst (inflateSync_m iv s1 zc)) (fst (inflateSync_m iv s2 zc)).
Proof.
  intros iv s1 s2 zc SQ WCL.
  pose proof SQ as SQ0.
  unfold SEQ, SEQX in SQ.
  destruct SQ as (CORE & CK & LEN & OFS & WAS & EXT & LB & DB & DYN & ALl & ALw & ALc & ALn & LL & CL & CO & WIq & WW & HV).
  (* r3: CKS from the new live_check: with flags <> -1 and wrap <> 0 it is true at every mode *)
  assert (CKS : live_check s1 = false -> is_flags s1 <> -1 -> Z.land (is_wrap s1) (Z.lnot 4) <> 0 -> is_check s2 = is_check s1).
  { intros LC F W. exfalso.
    assert (W0 : is_wrap s1 <> 0) by (intros E; apply W; rewrite E; reflexivity).
    rewrite (live_check_wrap_flags s1 F W0) in LC. discriminate LC. }
  unfold icoreq in CORE.
  injection CORE as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc Enext
    Esane Eback Eself.
  assert (CS : inflateStateCheck s2 = inflateStateCheck s1) by (unfold inflateStateCheck; rewrite Emode; reflexivity).
  unfold inflateSync_m. rewrite CS.
  destruct (inflateStateCheck s1) eqn:C1; [cbn [fst snd]; split; [reflexivity| exact SQ0]|].
  rewrite Ebits.
  destruct (Z.eqb (zlength (zc_input zc)) 0 && Z.ltb (is_bits s1) 8) eqn:B1; [cbn [fst snd]; split; [reflexivity| exact SQ0]|].
  rewrite Emode.
  (* the resumed search starts from SYNC with equal scalars and an equal count in both twins *)
  destruct (negb (is_mode s1 =? SYNC)) eqn:MS.
  - cbv zeta. rewrite !sync_drain_sd. pcbn. rewrite Ehold, Ebits.
    destruct (sync_sd _ _ _ _) as [[h b] buf].
    pcbn. destruct (syncsearch 0 buf) as [g0 n0]. pcbn.
    destruct (syncsearch g0 (zc_input zc)) as [g n]. pcbn.
    destruct (negb (g =? 4)) eqn:G4.
    + (* Z_DATA_ERROR, left in SYNC *)
      split; [reflexivity|].
      unfold SEQ, SEQX, icoreq; pcbn.
      rewrite ?Elast, ?Ewrap, ?Ehd, ?Eflags, ?Edmax, ?Etotal, ?Ehead, ?Ewbits, ?Ewsize, ?Ewhave, ?Ewnext, ?Ewblk, ?Elc, ?Edc,
        ?Enext, ?Esane, ?Eback, ?Eself.
      split; [reflexivity|].
      repeat match goal with |- _ /\ _ => split end;
        first [ let X := fresh "X" in intros X; lred_in X; discriminate X
              | let X := fresh "X" in intros X; lred_in X; destruct X as [X|X]; discriminate X   (* F1: the length premise *)
              | exact ALl | exact ALw | exact ALc | exact ALn | exact WIq | exact WW | (intros _; reflexivity)
              | (let X := fresh "X" in intros X; lred_in X; apply andb_prop in X as [XF XW]; apply CK; apply live_check_wrap_flags;
                 apply Z.eqb_neq; apply Bool.negb_true_iff; assumption) ].
    + (* Z_OK: the reset, flags kept, mode TYPE *)
      rewrite ?Eflags, ?Ewrap;
      let FL := fresh "FL" in
      destruct (is_flags s1 =? -1) eqn:FL;
      unfold inflateReset, inflateResetKeep, auxp, inflateStateCheck; pcbn;
      replace ((SYNC <? HEAD) || (SYNC <? SYNC)) with false by reflexivity;
      destruct (iv_aux iv) eqn:AUX; destruct (iv_16 iv) eqn:I16; pcbn; rewrite ?Ewbits;
    let W0 := fresh "W0" in destruct (is_wbits s1 =? 0) eqn:W0;
      (split; [rewrite ?Ewrap; reflexivity|]);
      unfold SEQ, SEQX, icoreq; pcbn;
      rewrite ?Emode, ?Elast, ?Ewrap, ?Ehd, ?Eflags, ?Edmax, ?Etotal, ?Ehead, ?Ewbits, ?Ewsize, ?Ewhave, ?Ewnext, ?Ewblk, ?Ehold, ?Ebits,
      ?Elc, ?Edc, ?Enext, ?Esane, ?Eback, ?Eself;
      (split; [reflexivity|]);
      repeat match goal with |- _ /\ _ => split end;
      try first
      [ let X := fresh "X" in intros X; lred_in X; discriminate X
      | let X := fresh "X" in intros X; lred_in X; destruct X as [X|X]; discriminate X   (* F1: the length premise *)
      | exact ALl | exact ALw | exact ALc | exact ALn
      | let X := fresh "X" in let i := fresh "i" in let Hi := fresh "Hi" in intros X i Hi; exfalso; lia
      | let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; exfalso; lia
      | (unfold WDW; pcbn; eapply (WDW_reset s1);
       [exact WW| first [reflexivity| exact (proj1 (proj2 WW))]| first [exact (proj1 WW)| lia]
       | first [left; reflexivity| right; apply WCL; [first [assumption| reflexivity]| apply Z.eqb_eq; assumption]]])
      | let X := fresh "X" in intros X; lred_in X;
      let LC1 := fresh "LC1" in destruct (live_check s1) eqn:LC1; [first [exact (CK eq_refl)| exact (CK LC1)]|];
      apply CKS; [first [exact LC1| reflexivity]| apply Z.eqb_neq; exact FL| let E := fresh "E" in intros E; rewrite E in X; cbn in X; discriminate X] ].
  - (* already in SYNC: the search resumes from the (tied) count *)
    assert (MSY : is_mode s1 = SYNC) by (apply negb_false_iff in MS; apply Z.eqb_eq; exact MS).
    rewrite (HV MSY). destruct (syncsearch (is_have s1) (zc_input zc)) as [g n]. pcbn.
    destruct (negb (g =? 4)) eqn:G4.
    + split; [reflexivity|].
      unfold SEQ, SEQX, icoreq; pcbn.
      rewrite ?Emode, ?Elast, ?Ewrap, ?Ehd, ?Eflags, ?Edmax, ?Etotal, ?Ehead, ?Ewbits, ?Ewsize, ?Ewhave, ?Ewnext, ?Ewblk, ?Ehold, ?Ebits,
        ?Elc, ?Edc, ?Enext, ?Esane, ?Eback, ?Eself.
      rewrite ?MSY.
      split; [reflexivity|].
      repeat match goal with |- _ /\ _ => split end;
        first [ let X := fresh "X" in intros X; lred_in X; rewrite ?MSY in X; lred_in X; discriminate X
              | let X := fresh "X" in intros X; lred_in X; rewrite ?MSY in X; lred_in X; destruct X as [X|X]; discriminate X   (* F1 *)
              | exact ALl | exact ALw | exact ALc | exact ALn | exact WIq | exact WW | (intros _; reflexivity)
              | (let X := fresh "X" in intros X; lred_in X; rewrite ?MSY in X; lred_in X; apply andb_prop in X as [XF XW]; apply CK; apply live_check_wrap_flags;
                 apply Z.eqb_neq; apply Bool.negb_true_iff; assumption) ].
    + rewrite ?MSY. rewrite ?Eflags, ?Ewrap;
    let FL := fresh "FL" in
    destruct (is_flags s1 =? -1) eqn:FL;
    unfold inflateReset, inflateResetKeep, auxp, inflateStateCheck; pcbn;
    rewrite ?Emode, ?MSY; replace ((SYNC <? HEAD) || (SYNC <? SYNC)) with false by reflexivity;
    destruct (iv_aux iv) eqn:AUX; destruct (iv_16 iv) eqn:I16; pcbn; rewrite ?Ewbits;
    let W0 := fresh "W0" in destruct (is_wbits s1 =? 0) eqn:W0;
    (split; [rewrite ?Ewrap; reflexivity|]);
    unfold SEQ, SEQX, icoreq; pcbn;
    rewrite ?Emode, ?Elast, ?Ewrap, ?Ehd, ?Eflags, ?Edmax, ?Etotal, ?Ehead, ?Ewbits, ?Ewsize, ?Ewhave, ?Ewnext, ?Ewblk, ?Ehold, ?Ebits,
    ?Elc, ?Edc, ?Enext, ?Esane, ?Eback, ?Eself;
    (split; [reflexivity|]);
    repeat match goal with |- _ /\ _ => split end;
    try first
    [ let X := fresh "X" in intros X; lred_in X; discriminate X
    | let X := fresh "X" in intros X; lred_in X; destruct X as [X|X]; discriminate X   (* F1: the length premise *)
    | exact ALl | exact ALw | exact ALc | exact ALn
    | let X := fresh "X" in let i := fresh "i" in let Hi := fresh "Hi" in intros X i Hi; exfalso; lia
    | let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; exfalso; lia
    | (unfold WDW; pcbn; eapply (WDW_reset s1);
       [exact WW| first [reflexivity| exact (proj1 (proj2 WW))]| first [exact (proj1 WW)| lia]
       | first [left; reflexivity| right; apply WCL; [first [assumption| reflexivity]| apply Z.eqb_eq; assumption]]])
    | let X := fresh "X" in intros X; lred_in X;
    let LC1 := fresh "LC1" in destruct (live_check s1) eqn:LC1; [first [exact (CK eq_refl)| exact (CK LC1)]|];
    apply CKS; [first [exact LC1| reflexivity]| apply Z.eqb_neq; exact FL| let E := fresh "E" in intros E; rewrite E in X; cbn in X; discriminate X] ].
Qed.
