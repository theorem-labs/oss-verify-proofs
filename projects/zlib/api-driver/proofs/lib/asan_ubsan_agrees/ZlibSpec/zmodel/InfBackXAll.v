(** * spec/zmodel/InfBackXAll — BK_EXTRA / BK_OUT: what every answer of an input helper keeps (g-residue,           ;
           's        /        pieces)

    [AF s c r w']: an answer's record (ARun, ALeave or ARet alike) keeps [wsize], the window array, the input array,
    [left], keeps [last] or makes it one bit, and keeps the message unless the mode is BAD.  A BOut out of a lifted
    helper (in() refusing after an ALeave) is built from such a record, so BK_OUT reads it; a BOk reads it with
    InfBackFuelTab's register facts.  One symbolic run per helper ([nbK] / [dcK]: InflateIeq's [NEEDBITS_free] /
    [DECODE_k_par] with the registers destructed); the order loops by induction. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvKit
  InflateIeq InflateInvTab InfBack InfBackArrs1 InfBackArrs3 InfBackArrs5 InflateIeqArms3.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Definition aall {A} (Q : iw -> Prop) (a : ares A) : Prop :=
  match a with ARun _ w | ALeave w | ARet _ w => Q w end.

Definition AF (s : inflate_state) (c : icall) (r : iregs) (w' : iw) : Prop :=
  is_wsize (w_s w') = is_wsize s /\ is_window (w_s w') = is_window s /\ ic_input (w_c w') = ic_input c
  /\ ir_left (w_r w') = ir_left r
  /\ (is_last (w_s w') = is_last s \/ 0 <= is_last (w_s w') <= 1)
  /\ (ic_msg (w_c w') = ic_msg c \/ is_mode (w_s w') = BAD).

Lemma AF_refl : forall s c r, AF s c r (mkW s c r).
Proof. intros. unfold AF. cbn [w_s w_c w_r]. repeat split; try reflexivity; left; reflexivity. Qed.

Lemma aall_match : forall {A B} (Q1 : iw -> Prop) (Q : iw -> Prop) (a : ares A) (k : A -> iw -> ares B),
  aall Q1 a -> (forall w, Q1 w -> Q w) -> (forall x w, Q1 w -> aall Q (k x w)) ->
  aall Q (match a with ARun x w => k x w | ALeave w => ALeave w | ARet rc w => ARet rc w end).
Proof. intros A B Q1 Q [x w|w|rc w] k H M K; cbn [aall] in *; [exact (K x w H) | exact (M w H) | exact (M w H)]. Qed.

Lemma aall_mono : forall {A} (Q1 Q2 : iw -> Prop) (a : ares A), aall Q1 a -> (forall w, Q1 w -> Q2 w) -> aall Q2 a.
Proof. intros A Q1 Q2 [x w|w|rc w] H M; cbn [aall] in *; exact (M w H). Qed.

(** the newest register record destructed and its [keep5] flattened to field equations *)
Ltac kp_norm :=
  match goal with KP : keep5 _ ?r' |- _ =>
    is_var r'; destruct r' as [?n1 ?h1 ?p1 ?l1 ?o1 ?b1 ?i1 ?u1 ?t1]; unfold keep5 in KP;
    cbn [ir_put ir_left ir_in ir_out ir_ret] in KP
  end.

(** one [NEEDBITS] / [DECODE_k], every answer: the state and call kept, put / left / in / out / ret kept *)
Ltac nbK :=
  match goal with |- context [NEEDBITS ?n (mkW ?s ?c ?r)] =>
    let K := fresh "K" in
    destruct (NEEDBITS_free n s s c c r eq_refl) as [_ K];
    destruct (NEEDBITS n (mkW s c r)) as [[] ?w|?w|?rc ?w]; destruct K as (?r' & -> & ?KP); kp_norm
  end.
Ltac dcK :=
  match goal with |- context [DECODE_k ?k ?p ?ix ?nd (mkW ?s ?c ?r)] =>
    let K := fresh "K" in
    destruct (DECODE_k_par k p ix nd s s c c r eq_refl (fun h => eq_refl)) as [_ K];
    destruct (DECODE_k k p ix nd (mkW s c r)) as [?here ?w|?w|?rc ?w];
    [ destruct K as (?hq & ?r' & ?Hhere & -> & ?KP) | destruct K as (?r' & -> & ?KP) | destruct K as (?r' & -> & ?KP) ]; kp_norm
  end.
Ltac runK := repeat (first [ progress nbK | progress dcK
                           | match goal with |- context [if ?b then _ else _] => destruct b end ]; wred).

(** a leaf: the window fields by computation, [left] through the [keep5] chain *)
Ltac af_close :=
  cbn [aall]; unfold AF; cbn [w_s w_c w_r is_wsize is_window ic_input icset_msg ir_left is_last is_mode ic_msg
                              irset_bits irset_hold irset_ret];
  unfold keep5 in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
  split; [ congruence |];
  split; [ first [ left; reflexivity
                 | right; match goal with |- context [BITSv ?h 1] =>
                            pose proof (BITSv_root h 1 ltac:(lia)); change (2 ^ 1) with 2 in *; lia end ]
         | first [left; reflexivity | right; reflexivity] ].

Lemma type_af : forall s c r, aall (AF s c r) (back_type_am (mkW s c r)).
Proof. intros s c r. dst s. destruct r. unfold back_type_am. wred. runK; af_close. Qed.

Lemma stored_af : forall s c r, aall (AF s c r) (back_stored_am (mkW s c r)).
Proof. intros s c r. dst s. destruct r. unfold back_stored_am. wred. runK; af_close. Qed.

Lemma go_bad_af : forall m s c r, aall (AF s c r) (go_bad m (mkW s c r)).
Proof. intros m s c r. dst s. destruct r. unfold go_bad, set_msg, set_mode. wred. af_close. Qed.

Lemma lsym_af : forall s c r, aall (AF s c r) (back_lsym_am (mkW s c r)).
Proof. intros s c r. dst s. destruct r. unfold back_lsym_am. wred. runK; af_close. Qed.

Lemma dist_af : forall op s c r, aall (AF s c r) (back_dist_am op (mkW s c r)).
Proof. intros op s c r. dst s. destruct r. unfold back_dist_am, back_extra_am. wred. runK; af_close. Qed.

(** CODELENS's body: the repeat writes lens / have only *)
Lemma codelens_af : forall s c r, aall (AF s c r) (codelens_body (mkW s c r)).
Proof.
  intros s c r. dst s. destruct r. unfold codelens_body. wred. runK.
  all: try (rewrite lens_repeat_eq; wred;
            match goal with |- context [loopZ ?a ?b ?d] => destruct (loopZ a b d) as [[?l ?h] ?cc] end;
            cbv beta iota).
  all: af_close.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** TABLE: the order loops, the code-length code's table, the two tables *)
(* ------------------------------------------------------------------------ *)

(** the same fields exactly *)
Definition EQF (s0 : inflate_state) (c0 : icall) (r0 : iregs) (w : iw) : Prop :=
  is_wsize (w_s w) = is_wsize s0 /\ is_window (w_s w) = is_window s0 /\ ic_input (w_c w) = ic_input c0
  /\ ir_left (w_r w) = ir_left r0 /\ is_last (w_s w) = is_last s0 /\ ic_msg (w_c w) = ic_msg c0.

Lemma AF_compose : forall s0 c0 r0 s1 c1 r1 w, EQF s0 c0 r0 (mkW s1 c1 r1) -> AF s1 c1 r1 w -> AF s0 c0 r0 w.
Proof.
  intros s0 c0 r0 s1 c1 r1 w (E1 & E2 & E3 & E4 & E5 & E6) (A1 & A2 & A3 & A4 & A5 & A6). cbn [w_s w_c w_r] in *.
  unfold AF. rewrite A1, A2, A3, A4, E1, E2, E3, E4. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [destruct A5 as [X|X]; [left; rewrite X; exact E5 | right; exact X]|].
  destruct A6 as [X|X]; [left; rewrite X; exact E6 | right; exact X].
Qed.

Lemma EQF_AF : forall s0 c0 r0 w, EQF s0 c0 r0 w -> AF s0 c0 r0 w.
Proof.
  intros s0 c0 r0 w (E1 & E2 & E3 & E4 & E5 & E6). unfold AF.
  split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|].
  split; [left; exact E5 | left; exact E6].
Qed.

Lemma lw1_af : forall k s c r, aall (EQF s c r) (lenlens_while1 k (mkW s c r)).
Proof.
  induction k as [|k IH]; intros s c r.
  { cbn [lenlens_while1 aret aall]. unfold EQF; cbn [w_s w_c w_r]. repeat split; reflexivity. }
  cbn [lenlens_while1]. unfold abind at 1, gs at 1. cbn [w_s].
  destruct (is_have s <? is_ncode s).
  2:{ cbn [aret aall]. unfold EQF; cbn [w_s w_c w_r]. repeat split; reflexivity. }
  rewrite abind_run.
  destruct (NEEDBITS_free 3 s s c c r eq_refl) as [_ K].
  destruct (NEEDBITS 3 (mkW s c r)) as [[] w1|w1|rc w1]; destruct K as (r1 & -> & KP); unfold keep5 in KP;
    destruct KP as (K1 & K2 & K3 & K4 & K5).
  2, 3: cbn [aall]; unfold EQF; cbn [w_s w_c w_r]; repeat split; try reflexivity; exact K2.
  cbv beta iota delta [abind BITS gr gs set_lens us DROPBITS ur wset_s wset_r w_s w_c w_r].
  eapply aall_mono; [apply IH|]. intros w' (L1 & L2 & L3 & L4 & L5 & L6). unfold EQF.
  rewrite L1, L2, L3, L4, L5, L6. cbn [ir_left irset_bits irset_hold].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact K2|].
  split; reflexivity.
Qed.

Lemma lw2_af : forall k s c r, aall (EQF s c r) (lenlens_while2 k (mkW s c r)).
Proof.
  induction k as [|k IH]; intros s c r.
  { cbn [lenlens_while2 aret aall]. unfold EQF; cbn [w_s w_c w_r]. repeat split; reflexivity. }
  cbn [lenlens_while2]. unfold abind at 1, gs at 1. cbn [w_s].
  destruct (is_have s <? 19).
  2:{ cbn [aret aall]. unfold EQF; cbn [w_s w_c w_r]. repeat split; reflexivity. }
  cbv beta iota delta [abind gs set_lens us wset_s w_s w_c w_r].
  eapply aall_mono; [apply IH|]. intros w' (L1 & L2 & L3 & L4 & L5 & L6). unfold EQF.
  rewrite L1, L2, L3, L4, L5, L6. repeat split; reflexivity.
Qed.

Lemma tab_codes_af : forall s c r, aall (AF s c r) (tab_codes_k (mkW s c r)).
Proof.
  intros s c r. unfold tab_codes_k.
  cbv beta iota delta [abind gs us ur aret go_bad set_msg set_mode uc wset_s wset_r wset_c w_s w_c w_r].
  destruct (inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s)) as [[[[ret tbl] nx] lb] wk].
  cbv beta iota. destruct (negb (ret =? 0)); cbn [aall]; unfold AF; cbn [w_s w_c w_r].
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [left; reflexivity | right; reflexivity].
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [left; reflexivity | left; reflexivity].
Qed.

Lemma table_af : forall s c r, aall (AF s c r) (back_table_am (mkW s c r)).
Proof.
  intros s c r. rewrite back_table_am_eq. dst s. destruct r as [nx0 hv0 pt0 lf0 hd0 bt0 ri0 ro0 rt0]. wred. nbK; wred.
  2, 3: af_close.
  destruct KP as (KP1 & KP2 & KP3 & KP4 & KP5). destruct (_ || _); wred; [af_close|].
  eapply aall_match; [apply lw1_af | |].
  { intros w E. apply EQF_AF. revert E. unfold EQF. cbn [w_s w_c w_r is_wsize is_window ic_input ir_left is_last ic_msg
                                                       iset_have iset_ncode iset_ndist iset_nlen].
    intros (E1 & E2 & E3 & E4 & E5 & E6). rewrite E1, E2, E3, E4, E5, E6. repeat split; try reflexivity. exact KP2. }
  intros [] [s2 c2 r2] E. cbv beta.
  eapply aall_match; [apply lw2_af | |].
  { intros w E'. apply EQF_AF. destruct E as (E1 & E2 & E3 & E4 & E5 & E6). destruct E' as (F1 & F2 & F3 & F4 & F5 & F6).
    cbn [w_s w_c w_r] in *. unfold EQF. rewrite F1, F2, F3, F4, F5, F6, E1, E2, E3, E4, E5, E6.
    cbn [is_wsize is_window ic_input ir_left is_last ic_msg iset_have iset_ncode iset_ndist iset_nlen].
    repeat split; try reflexivity. exact KP2. }
  intros [] [s3 c3 r3] E'. cbv beta.
  eapply aall_mono; [apply tab_codes_af|]. intros w A.
  destruct E as (E1 & E2 & E3 & E4 & E5 & E6). destruct E' as (F1 & F2 & F3 & F4 & F5 & F6). cbn [w_s w_c w_r] in *.
  apply (AF_compose _ _ _ s3 c3 r3 w); [| exact A].
  unfold EQF. cbn [w_s w_c w_r]. rewrite F1, F2, F3, F4, F5, F6, E1, E2, E3, E4, E5, E6.
  cbn [is_wsize is_window ic_input ir_left is_last ic_msg iset_have iset_ncode iset_ndist iset_nlen].
  repeat split; try reflexivity. exact KP2.
Qed.

Ltac af_abs := cbn [aall]; unfold AF; cbn [w_s w_c w_r];
  split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
  split; [left; reflexivity | first [left; reflexivity | right; reflexivity]].

Lemma tables_af : forall s c r, aall (AF s c r) (back_tables_am (mkW s c r)).
Proof.
  intros s c r. unfold back_tables_am.
  cbv beta iota delta [abind gs us ur aret go_bad set_msg set_mode uc wset_s wset_r wset_c w_s w_c w_r].
  destruct (is_mode s =? BAD); [af_abs|].
  destruct (arr_get (is_lens s) 256 =? 0); [af_abs|].
  match goal with |- context [inflate_table LENS ?a ?b ?d ?e ?f ?g ?h] => destruct (inflate_table LENS a b d e f g h)
    as [[[[ret1 tbl1] nx1] lb1] wk1] end.
  cbv beta iota. destruct (negb (ret1 =? 0)); [af_abs|].
  match goal with |- context [inflate_table DISTS ?a ?b ?d ?e ?f ?g ?h] => destruct (inflate_table DISTS a b d e f g h)
    as [[[[ret2 tbl2] nx2] lb2] wk2] end.
  cbv beta iota. destruct (negb (ret2 =? 0)); af_abs.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** no helper answers ARet (so no BOut carries a return code a helper chose) *)
(* ------------------------------------------------------------------------ *)

Definition anoret {A} (a : ares A) : Prop := match a with ARet _ _ => False | _ => True end.

Lemma PULLBYTE_noret : forall w, anoret (PULLBYTE w).
Proof. intros w. unfold PULLBYTE. destruct (_ =? 0); exact I. Qed.

Lemma NEEDBITS_k_noret : forall k n w, anoret (NEEDBITS_k k n w).
Proof.
  induction k as [|k IH]; intros n w; cbn [NEEDBITS_k]; [exact I|].
  rewrite abind_run. unfold gr. cbv beta iota. destruct (ir_bits (w_r w) <? n); [| exact I].
  rewrite abind_run. pose proof (PULLBYTE_noret w) as P. destruct (PULLBYTE w) as [u w1|w1|rc w1];
    [apply IH | exact I | destruct P].
Qed.
Lemma NEEDBITS_noret : forall n w, anoret (NEEDBITS n w). Proof. intros. apply NEEDBITS_k_noret. Qed.

Lemma DECODE_k_noret : forall k p ix nd w, anoret (DECODE_k k p ix nd w).
Proof.
  induction k as [|k IH]; intros p ix nd w; cbn [DECODE_k].
  - rewrite abind_run. unfold HOLD, gr, gs. cbv beta iota. exact I.
  - rewrite abind_run. unfold HOLD, gr. cbv beta iota. rewrite abind_run. cbv beta iota.
    rewrite abind_run. unfold gs. cbv beta iota.
    destruct (_ <=? _); [exact I|].
    rewrite abind_run. pose proof (PULLBYTE_noret w) as P. destruct (PULLBYTE w) as [u w1|w1|rc w1];
      [apply IH | exact I | destruct P].
Qed.

Ltac nbN :=
  match goal with |- context [NEEDBITS ?n ?w0] =>
    let NR := fresh "NR" in pose proof (NEEDBITS_noret n w0) as NR;
    destruct (NEEDBITS n w0) as [[] ?w|?w|?rc ?w]; [ | | destruct NR]
  end.
Ltac dcN :=
  match goal with |- context [DECODE_k ?k ?p ?ix ?nd ?w0] =>
    let NR := fresh "NR" in pose proof (DECODE_k_noret k p ix nd w0) as NR;
    destruct (DECODE_k k p ix nd w0) as [?here ?w|?w|?rc ?w]; [ | | destruct NR]
  end.
Ltac runN := repeat (first [ progress nbN | progress dcN
                           | match goal with |- context [if ?b then _ else _] => destruct b end ]; wred).
Ltac nr_close := cbn [anoret]; exact I.

Lemma type_nr : forall w, anoret (back_type_am w).
Proof. intros [s c r]. dst s. unfold back_type_am. wred. runN; nr_close. Qed.
Lemma stored_nr : forall w, anoret (back_stored_am w).
Proof. intros [s c r]. dst s. unfold back_stored_am. wred. runN; nr_close. Qed.
Lemma go_bad_nr : forall m w, anoret (go_bad m w).
Proof. intros m [s c r]. dst s. unfold go_bad, set_msg, set_mode. wred. nr_close. Qed.
Lemma lsym_nr : forall w, anoret (back_lsym_am w).
Proof. intros [s c r]. dst s. unfold back_lsym_am. wred. runN; nr_close. Qed.
Lemma dist_nr : forall op w, anoret (back_dist_am op w).
Proof. intros op [s c r]. dst s. unfold back_dist_am, back_extra_am. wred. runN; nr_close. Qed.
Lemma codelens_nr : forall w, anoret (codelens_body w).
Proof.
  intros [s c r]. dst s. unfold codelens_body. wred. runN.
  all: try (rewrite lens_repeat_eq; wred;
            match goal with |- context [loopZ ?a ?b ?d] => destruct (loopZ a b d) as [[?l ?h] ?cc] end;
            cbv beta iota).
  all: nr_close.
Qed.
Lemma tables_nr : forall w, anoret (back_tables_am w).
Proof.
  intros [s c r]. unfold back_tables_am.
  cbv beta iota delta [abind gs us ur aret go_bad set_msg set_mode uc wset_s wset_r wset_c w_s w_c w_r].
  destruct (is_mode s =? BAD); [exact I|].
  destruct (arr_get (is_lens s) 256 =? 0); [exact I|].
  match goal with |- context [inflate_table LENS ?a ?b ?d ?e ?f ?g ?h] => destruct (inflate_table LENS a b d e f g h)
    as [[[[ret1 tbl1] nx1] lb1] wk1] end.
  cbv beta iota. destruct (negb (ret1 =? 0)); [exact I|].
  match goal with |- context [inflate_table DISTS ?a ?b ?d ?e ?f ?g ?h] => destruct (inflate_table DISTS a b d e f g h)
    as [[[[ret2 tbl2] nx2] lb2] wk2] end.
  cbv beta iota. destruct (negb (ret2 =? 0)); exact I.
Qed.

Lemma anoret_match : forall {A B} (a : ares A) (k : A -> iw -> ares B),
  anoret a -> (forall x w, anoret (k x w)) ->
  anoret (match a with ARun x w => k x w | ALeave w => ALeave w | ARet rc w => ARet rc w end).
Proof. intros A B [x w|w|rc w] k H K; cbn [anoret] in *; [exact (K x w) | exact I | destruct H]. Qed.

Lemma lw1_nr : forall k w, anoret (lenlens_while1 k w).
Proof.
  induction k as [|k IH]; intros [s c r]; cbn [lenlens_while1]; [exact I|].
  unfold abind at 1, gs at 1. cbn [w_s]. destruct (is_have s <? is_ncode s); [| exact I].
  rewrite abind_run. pose proof (NEEDBITS_noret 3 (mkW s c r)) as NR.
  destruct (NEEDBITS 3 (mkW s c r)) as [[] w1|w1|rc w1]; [| exact I | destruct NR].
  cbv beta iota delta [abind BITS gr gs set_lens us DROPBITS ur wset_s wset_r w_s w_c w_r]. apply IH.
Qed.
Lemma lw2_nr : forall k w, anoret (lenlens_while2 k w).
Proof.
  induction k as [|k IH]; intros [s c r]; cbn [lenlens_while2]; [exact I|].
  unfold abind at 1, gs at 1. cbn [w_s]. destruct (is_have s <? 19); [| exact I].
  cbv beta iota delta [abind gs set_lens us wset_s w_s w_c w_r]. apply IH.
Qed.
Lemma tab_codes_nr : forall w, anoret (tab_codes_k w).
Proof.
  intros [s c r]. unfold tab_codes_k.
  cbv beta iota delta [abind gs us ur aret go_bad set_msg set_mode uc wset_s wset_r wset_c w_s w_c w_r].
  destruct (inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s)) as [[[[ret tbl] nx] lb] wk].
  cbv beta iota. destruct (negb (ret =? 0)); exact I.
Qed.
Lemma table_nr : forall w, anoret (back_table_am w).
Proof.
  intros [s c r]. rewrite back_table_am_eq. dst s. wred. nbN; wred; [| exact I].
  destruct (_ || _); wred; [exact I|].
  apply anoret_match; [apply lw1_nr|]. intros [] w2. cbv beta.
  apply anoret_match; [apply lw2_nr|]. intros [] w3. apply tab_codes_nr.
Qed.

