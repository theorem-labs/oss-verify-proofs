(*                       (E13 (c), the hp <> 0 lift's spec-side fact): InflateHead's loop with the header commutes with
   the input padding of InflateInvC.wpad, the header record included. The J6U call theorems at hp <> 0 run the machine on
   the padded call, so the header record they carry is the padded run's; this says it is the unpadded run's (inflate_hm's).
          's InflatePad.sim2 lifted to the header monad: the values related, the iw part padded, the header equal.
   NAME / COMMENT read the input through scan_store and EXTRA through arr_slice, both at next + 4 on the padded side. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms
  InflateInvC GzHeader InflateHead InflatePad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePHead.
Import ListNotations.
Local Open Scope Z_scope.

(** related results: the values by RA, the work record padded, the header the same.
                           , zlib 1.4 (as rt14's InflatePad.ares_R): on the need-dictionary return the padded
    record's total_in may differ (1.4's DICT arm adds in - avail_in before returning, inflate.c l.709-712) *)
Definition hres_P {A} (RA : A -> A -> Prop) (r1 r2 : hres A) : Prop :=
  match r1, r2 with
  | HRun a1 x1, HRun a2 x2 => RA a1 a2 /\ x1 = (wpad (fst x2), snd x2)
  | HLeave x1, HLeave x2 => x1 = (wpad (fst x2), snd x2)
  | HRet rc1 x1, HRet rc2 x2 =>
      rc1 = rc2 /\ (x1 = (wpad (fst x2), snd x2)
                    \/ (rc2 = Z_NEED_DICT /\ x1 = (wpad (tin_set (fst x2) (ic_total_in (w_c (fst x1)))), snd x2)))
  | _, _ => False
  end.
Definition psim {A} (RA : A -> A -> Prop) (m1 m2 : AMH A) : Prop := forall w g, hres_P RA (m1 (wpad w, g)) (m2 (w, g)).

Lemma psim_bind : forall {A B} (RA : A -> A -> Prop) (RB : B -> B -> Prop) (m1 m2 : AMH A) (f1 f2 : A -> AMH B),
  psim RA m1 m2 -> (forall a1 a2, RA a1 a2 -> psim RB (f1 a1) (f2 a2)) -> psim RB (hbind m1 f1) (hbind m2 f2).
Proof.
  intros A B RA RB m1 m2 f1 f2 H Hf w g. unfold hbind. specialize (H w g).
  destruct (m1 (wpad w, g)) as [a1 x1|x1|rc1 x1]; destruct (m2 (w, g)) as [a2 [w2 g2]|[w2 g2]|rc2 [w2 g2]];
    cbn [hres_P fst snd] in H; try contradiction.
  - destruct H as [Ha ->]. exact (Hf _ _ Ha w2 g2).
  - subst x1. reflexivity.
  - exact H.   (* 1.4: a return passes through bind unchanged, its relation with it *)
Qed.
Lemma psim_lift : forall {A} (RA : A -> A -> Prop) (m1 m2 : AM A), sim2 RA m1 m2 -> psim RA (hlift m1) (hlift m2).
Proof.
  intros A RA m1 m2 H w g. unfold hlift. specialize (H w).
  destruct (m1 (wpad w)) as [a1 w1|w1|rc1 w1]; destruct (m2 w) as [a2 w2|w2|rc2 w2]; cbn [ares_R] in H; try contradiction;
    cbn [hres_P fst snd].
  - destruct H as [Ha ->]. split; [exact Ha | reflexivity].
  - subst w1. reflexivity.
  - (* 1.4: ares_R's return clause carries the need-dictionary disjunct *)
    destruct H as [-> [E|[ND E]]]; split; try reflexivity;
      [left; rewrite E; reflexivity | right; split; [exact ND | f_equal; exact E]].
Qed.
Lemma psim_ret : forall {A} (RA : A -> A -> Prop) a1 a2, RA a1 a2 -> psim RA (hret a1) (hret a2).
Proof. intros A RA a1 a2 H w g. split; [exact H | reflexivity]. Qed.
Lemma psim_leave : forall {A} (RA : A -> A -> Prop), psim RA hleave hleave.
Proof. intros A RA w g. reflexivity. Qed.
Lemma psim_hgs : forall {A} (f : inflate_state -> A), psim eq (hgs f) (hgs f).
Proof. intros A f w g. split; reflexivity. Qed.
Lemma psim_hgr_id : psim (fun r1 r2 => r1 = padr r2) (hgr (fun r => r)) (hgr (fun r => r)).
Proof. intros w g. split; reflexivity. Qed.
Lemma psim_hgw : psim (fun w1 w2 => w1 = wpad w2) hgw hgw.
Proof. intros w g. split; reflexivity. Qed.
Lemma psim_hgh : psim eq hgh hgh.
Proof. intros w g. split; reflexivity. Qed.
Lemma psim_head_upd : forall f, psim eq (head_upd f) (head_upd f).
Proof.
  intros f w g. unfold head_upd. change (is_head (w_s (wpad w))) with (is_head (w_s w)).
  destruct (is_head (w_s w) =? 0); split; reflexivity.
Qed.

(** NAME / COMMENT's scan at the padded input *)
Lemma scan_store_pad4 : forall a next have ds len buf max,
  scan_store (arr_pad4 a) (next + 4) have ds len buf max = scan_store a next have ds len buf max.
Proof.
  intros a next have ds len buf max. unfold scan_store. apply loopZ_ext. intros [[[copy x] len0] buf0]. cbv beta iota.
  replace (next + 4 + copy) with (next + copy + 4) by lia. rewrite arr_get_pad4'. reflexivity.
Qed.

Section HPad.
  Variable iv : ivariant.
  Variable flush : Z.

  Ltac rnormp := cbn [padr irset_next irset_in ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
                      wpad w_s w_c w_r padc icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out
                      ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg fst snd] in *.
  Ltac rec_eqp := intros [rq1 rq2 rq3 rq4 rq5 rq6 rq7 rq8 rq9];
    first [ reflexivity
          | cbv [padr irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret];
            cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret]; f_equal; lia ].
  Ltac sim_leafp :=
    first [ exact sim_PULLBYTE | apply sim_NEEDBITS | exact sim_HOLD | apply sim_BITS | apply sim_DROPBITS | exact sim_INITBITS
          | exact sim_BYTEBITS | apply sim_set_mode | apply sim_set_msg | apply sim_go_bad | apply crc_input_sim
          | apply (sim_aux iv) | apply sim_set_adler_check | apply (sim_dispatch iv flush)
          | apply sim_gs | apply sim_us | apply sim_leave | apply sim_return
          | apply sim_ret; reflexivity
          | apply sim_gr; intros [? ? ? ? ? ? ? ? ?]; reflexivity
          | apply sim_ur; rec_eqp ].
  Ltac hyppsim := match goal with H : psim eq ?a _ |- psim eq ?b _ => constr_eq a b; exact H end.
  Ltac psim_leaf :=
    first [ hyppsim | apply psim_hgs | apply psim_hgh | apply psim_head_upd | apply psim_leave | apply psim_ret; reflexivity
          | apply psim_lift; sim_leafp ].
  Ltac psim_t :=
    repeat first
      [ solve [hyppsim]
      | progress rnormp
      | eapply psim_bind; [exact psim_hgr_id | let H := fresh in intros ?r1 ?r2 H; cbv beta in H; subst]
      | eapply psim_bind; [exact psim_hgw | let H := fresh in intros ?w1 ?w2 H; cbv beta in H; subst]
      | eapply (psim_bind eq); [solve [psim_leaf] | let H := fresh in intros ? ? H; subst]
      | eapply (psim_bind eq); [solve [psim_t] | let H := fresh in intros ? ? H; subst]
      | solve [psim_leaf]
      | progress rewrite ?scan_store_pad4, ?arr_slice_pad4
      | match goal with |- psim _ (if ?b then _ else _) (if ?b then _ else _) => destruct b end
      | match goal with |- context [gzh_extra ?h] => destruct (gzh_extra h) end
      | match goal with |- context [scan_store ?a ?b ?c ?d ?e ?f ?g] =>
          destruct (scan_store a b c d e f g) as [[[? ?] ?] ?] end ].

  Lemma psim_HCRC : psim eq harm_HCRC harm_HCRC.
  Proof. unfold harm_HCRC. psim_t. Qed.
  Lemma psim_hname_like : forall flag getb getmax setb,
    psim eq (hname_like flag getb getmax setb) (hname_like flag getb getmax setb).
  Proof. intros flag getb getmax setb. unfold hname_like. psim_t. Qed.
  Lemma psim_COMMENT : psim eq harm_COMMENT harm_COMMENT.
  Proof. pose proof psim_HCRC. pose proof (psim_hname_like 4096 gzh_comment gzh_comm_max gzh_set_comment). unfold harm_COMMENT. psim_t. Qed.
  Lemma psim_NAME : psim eq harm_NAME harm_NAME.
  Proof. pose proof psim_COMMENT. pose proof (psim_hname_like 2048 gzh_name gzh_name_max gzh_set_name). unfold harm_NAME. psim_t. Qed.
  Lemma psim_EXTRA : psim eq harm_EXTRA harm_EXTRA.
  Proof. pose proof psim_NAME. unfold harm_EXTRA. psim_t. Qed.
  Lemma psim_EXLEN : psim eq harm_EXLEN harm_EXLEN.
  Proof. pose proof psim_EXTRA. unfold harm_EXLEN. psim_t. Qed.
  Lemma psim_OS : psim eq harm_OS harm_OS.
  Proof. pose proof psim_EXLEN. unfold harm_OS. psim_t. Qed.
  Lemma psim_TIME : psim eq harm_TIME harm_TIME.
  Proof. pose proof psim_OS. unfold harm_TIME. psim_t. Qed.
  Lemma psim_FLAGS : psim eq harm_FLAGS harm_FLAGS.
  Proof. pose proof psim_TIME. unfold harm_FLAGS. psim_t. Qed.
  Lemma psim_HEAD : psim eq (harm_HEAD iv) (harm_HEAD iv).
  Proof. unfold harm_HEAD. psim_t. Qed.

  Lemma psim_dispatch_h : psim eq (dispatch_h iv flush) (dispatch_h iv flush).
  Proof.
    pose proof psim_HCRC. pose proof psim_COMMENT. pose proof psim_NAME. pose proof psim_EXTRA. pose proof psim_EXLEN.
    pose proof psim_OS. pose proof psim_TIME. pose proof psim_FLAGS. pose proof psim_HEAD.
    unfold dispatch_h. psim_t.
  Qed.
End HPad.

(**                        , zlib 1.4 (as rt14's InflatePad.PRes / inf_loop_pad_gen): the loop with the header,
    related to the unpadded one: the same stop, the same header, and the work record padded, except on the
    need-dictionary return, where the padded record's total_in may differ *)
Definition HPRes (b1 b2 : istop * hw) : Prop :=
  fst b1 = fst b2 /\ snd (snd b1) = snd (snd b2) /\
  (fst (snd b1) = wpad (fst (snd b2))
   \/ (fst b2 = SRet Z_NEED_DICT /\ fst (snd b1) = wpad (tin_set (fst (snd b2)) (ic_total_in (w_c (fst (snd b1))))))).

Definition hpstep (iv : ivariant) (flush : Z) (x : hw) : hw + (istop * hw) :=
  match dispatch_h iv flush x with
  | HRun _ x' => inl x'
  | HLeave x' => inr (SLeave, x')
  | HRet rc x' => inr (SRet rc, x')
  end.

Lemma hpstep_eq : forall iv flush x, hpstep iv flush x =
  match dispatch_h iv flush x with
  | HRun _ x' => inl x'
  | HLeave x' => inr (SLeave, x')
  | HRet rc x' => inr (SRet rc, x')
  end.
Proof. reflexivity. Qed.

Lemma inf_loop_h_hpstep : forall iv flush x,
  inf_loop_h iv flush x =
  match iterK_nat (Z.to_nat (64 * (ic_avail_in (w_c (fst x)) + ic_avail_out (w_c (fst x)) + 64))) (hpstep iv flush) x with
  | inl x' => (SLeave, x')
  | inr b => b
  end.
Proof. intros iv flush x. unfold inf_loop_h, hpstep. rewrite iterZ_nat. reflexivity. Qed.

Lemma iterK_hpad : forall iv flush n a g,
  match iterK_nat n (hpstep iv flush) (wpad a, g), iterK_nat n (hpstep iv flush) (a, g) with
  | inl x1, inl x2 => x1 = (wpad (fst x2), snd x2)
  | inr b1, inr b2 => HPRes b1 b2
  | _, _ => False
  end.
Proof.
  intros iv flush n. induction n as [|n IH]; intros a g; cbn [iterK_nat]; [reflexivity|].
  rewrite (hpstep_eq iv flush (wpad a, g)), (hpstep_eq iv flush (a, g)).
  pose proof (psim_dispatch_h iv flush a g) as D.
  destruct (dispatch_h iv flush (wpad a, g)) as [u1 x1|x1|rc1 x1];
    destruct (dispatch_h iv flush (a, g)) as [u2 [a2 b2]|[a2 b2]|rc2 [a2 b2]];
    cbn [hres_P fst snd] in D; try contradiction.
  - destruct D as [_ ->]. apply IH.
  - subst x1. unfold HPRes. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity| left; reflexivity].
  - destruct x1 as [x1a x1b]. destruct D as [-> D]. unfold HPRes. cbn [fst snd] in D |- *. split; [reflexivity|].
    destruct D as [E|[ND E]]; injection E as E1 E2; subst x1b.
    + split; [reflexivity| left; exact E1].
    + split; [reflexivity| right; split; [rewrite ND; reflexivity| exact E1]].
Qed.

Theorem inf_loop_h_pad_gen : forall (iv : ivariant) (flush : Z) (w : iw) (g : gz_header),
  HPRes (inf_loop_h iv flush (wpad w, g)) (inf_loop_h iv flush (w, g)).
Proof.
  intros iv flush w g. rewrite !inf_loop_h_hpstep. cbn [fst].
  change (ic_avail_in (w_c (wpad w))) with (ic_avail_in (w_c w)). change (ic_avail_out (w_c (wpad w))) with (ic_avail_out (w_c w)).
  pose proof (iterK_hpad iv flush (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) w g) as K.
  destruct (iterK_nat _ (hpstep iv flush) (wpad w, g)) as [a1|b1];
    destruct (iterK_nat _ (hpstep iv flush) (w, g)) as [a2|b2]; try contradiction.
  - subst a1. unfold HPRes. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity| left; reflexivity].
  - exact K.
Qed.

(** the loop with the header: the padded run is the unpadded one, its work record padded, its header the same;
    at 1.4 under "the stop is not the need-dictionary return" (the 1.3.1 equation held unconditionally) *)
Theorem inf_loop_h_pad : forall (iv : ivariant) (flush : Z) (w : iw) (g : gz_header),
  fst (inf_loop_h iv flush (w, g)) <> SRet Z_NEED_DICT ->
  inf_loop_h iv flush (wpad w, g)
  = (fst (inf_loop_h iv flush (w, g)), (wpad (fst (snd (inf_loop_h iv flush (w, g)))), snd (snd (inf_loop_h iv flush (w, g))))).
Proof.
  intros iv flush w g H. destruct (inf_loop_h_pad_gen iv flush w g) as (F & Hh & [E|[ND _]]); [|contradiction].
  destruct (inf_loop_h iv flush (wpad w, g)) as [x [y z]]. cbn [fst snd] in F, Hh, E. subst x y z. reflexivity.
Qed.

(** the form the hp <> 0 call theorems use: the head put back on the padded entry (statement unchanged at 1.4: the
    stop and the header are equal on every outcome) *)
Corollary inf_loop_h_pad_hd : forall (iv : ivariant) (flush : Z) (w : iw) (h : Z) (g : gz_header),
  snd (snd (inf_loop_h iv flush (InflatePHead.whd (wpad w) h, g))) = snd (snd (inf_loop_h iv flush (InflatePHead.whd w h, g)))
  /\ fst (inf_loop_h iv flush (InflatePHead.whd (wpad w) h, g)) = fst (inf_loop_h iv flush (InflatePHead.whd w h, g)).
Proof.
  intros iv flush w h g.
  change (InflatePHead.whd (wpad w) h) with (wpad (InflatePHead.whd w h)).
  destruct (inf_loop_h_pad_gen iv flush (InflatePHead.whd w h) g) as (F & Hh & _). split; [exact Hh| exact F].
Qed.
