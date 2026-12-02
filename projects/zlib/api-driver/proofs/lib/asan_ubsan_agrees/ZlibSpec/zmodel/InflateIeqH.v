(*        (Part D, the inflate DU lift at hp <> 0,           ; M1,                     /          ): the SEQ congruence of
   InflateHead's header loop at head <> 0 (inflate_hm's inf_loop_h). The relation: SEQX up to the head value (both heads
   <> 0 or both 0), plus the NAME / COMMENT length clause of F1 (SEQ_HLEN road (a); a named premise of the non-header
   steps until pc-inflate lands it in InflateIeq.SEQX), with the header record equal. The header arms harm_* are
   InflateIeqArms1's I_* over AMH, with the record's stores; their proofs follow I_*'s scripts on an AMH copy of the kit. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarb
  InflateInv InflateInvRun InflateInvTab InflateInvDec InflateInvKit GzHeader InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateIeq InflateIeqKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateHmBridge InflatePHead InfcLoop InflateIeqLoopC InflateIeqLoop.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** F1's NAME / COMMENT length clause (SEQ_HLEN road (a); InflateIeq.hlen_live once landed) *)
Definition hlenM (m : Z) : bool := (m =? NAME) || (m =? COMMENT).
Definition hlenq (s1 s2 : inflate_state) : Prop := hlenM (is_mode s1) = true -> is_length s2 = is_length s1.

(** SEQX up to the head value, with the length clause *)
Definition SEQXh (chk : bool) (s1 s2 : inflate_state) : Prop :=
  SEQX chk s1 (iset_head s2 (is_head s1)) /\ hlenq s1 s2 /\ (is_head s2 =? 0) = (is_head s1 =? 0).
Definition WEQh (w1 w2 : iw) : Prop :=
  w_c w2 = cdt (w_c w1) (ic_data_type (w_c w2)) /\ w_r w2 = w_r w1 /\ SEQXh (chk_guard (w_s w1) (w_r w1)) (w_s w1) (w_s w2).
(** the header record equal *)
Definition HWEQ (x1 x2 : hw) : Prop := snd x2 = snd x1 /\ WEQh (fst x1) (fst x2).
Definition HRREL {A} (r1 r2 : hres A) : Prop :=
  match r1, r2 with
  | HRun a1 x1, HRun a2 x2 => a2 = a1 /\ HWEQ x1 x2
  | HLeave x1, HLeave x2 => HWEQ x1 x2
  | HRet rc1 x1, HRet rc2 x2 => rc2 = rc1 /\ HWEQ x1 x2
  | _, _ => False
  end.

(* ---- the kit over AMH ---- *)

Ltac proj_cbn :=
  cbn [w_s w_c w_r is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].

(** InflateIeqKit.seq_open with the head equation trivial (the second state's head is the first's) *)
Ltac seq_openh SQ :=
  unfold SEQX, icoreq in SQ; proj_cbn_in SQ;
  destruct SQ as (CORE & CK & LEN & OFS & WAS & EXT & LB & DB & DYN & ALl & ALw & ALc & ALn & LL & CL & CO & WIq & WW & HVq);
  injection CORE; clear CORE;
  repeat (match goal with
          | |- ?a = ?a -> _ => intros _
          | |- ?a = ?b -> _ => intros ->
          end);
  (* F1 (SEQ_HLEN): the length premise as one boolean, as InflateIeqKit.seq_open does *)
  let L' := fresh "L" in pose proof (len_or_hyp _ _ _ LEN) as L'; clear LEN; rename L' into LEN;
  clause1 LEN; clause1 OFS; clause1 WAS; clause1 EXT; clause1 LB; clause1 DB;
  live_red_in DYN;
  first [ match type of DYN with
          | true = true -> _ => destruct (DYN eq_refl) as (-> & -> & -> & ->); clear DYN
          | false = true -> _ => clear DYN
          end | idtac ];
  live_red_in LL; first [ specialize (LL eq_refl) | clear LL | idtac ];
  live_red_in CL; first [ specialize (CL eq_refl) | clear CL | idtac ];
  live_red_in CO;
  first [ match type of CO with true = true -> _ => specialize (CO eq_refl) | false = true -> _ => clear CO end | idtac ];
  live_red_in CK;
  first [ match type of CK with true = true -> ?g = _ => specialize (CK eq_refl); subst g end | idtac ];
  clause1 HVq; try (let H := fresh "SYh" in rename HVq into H).

Ltac hl_open HL :=
  unfold hlenq, hlenM in HL; proj_cbn_in HL; live_red_in HL;
  first [ match type of HL with
          | true = true -> ?g = _ => specialize (HL eq_refl); subst g
          | false = true -> _ => clear HL
          end | idtac ].

Ltac hprep Hm SQh s1 s2 c r :=
  let SQ := fresh "SQ" in let HL := fresh "HL" in let HZ := fresh "HZ" in
  destruct SQh as (SQ & HL & HZ);
  dstate1 s1; dstate2 s2; dcall c; dregs r; cdt_red; proj_cbn_in Hm; subst;
  unfold iset_head in SQ; proj_cbn_in HZ;
  seq_openh SQ; hl_open HL.

(** the head test: both heads take the same branch (the second head's test rewritten to the first's, that one split,
    later tests rewritten by the split's equation) *)
Ltac hhead1 :=
  first [ match goal with HZ : (?g =? 0) = (?f =? 0) |- context [?g =? 0] => rewrite HZ end
        | match goal with HZ : (?g =? 0) = (?f =? 0) |- context [?f =? 0] => let E := fresh "EH" in destruct (f =? 0) eqn:E end
        | match goal with E : (?f =? 0) = true |- context [?f =? 0] => rewrite E end
        | match goal with E : (?f =? 0) = false |- context [?f =? 0] => rewrite E end ].
Ltac hhead := repeat hhead1.

Ltac hwred0 := cbv beta iota zeta delta [hbind hret hlift hgs hgr hgw hgh hus hur head_upd hleave fst snd].
Ltac hwred := hwred0; wred; hhead; hwred0; wred.

(** SEQXh of two exit states *)
Ltac hseqxh :=
  unfold SEQXh; split; [| split];
  [ unfold iset_head; seqx_split; try weq_clause
  | unfold hlenq, hlenM; proj_cbn; live_red; first [ (let X := fresh in intros X; discriminate X) | intros _; reflexivity | idtac ]
  | proj_cbn; first [ assumption | reflexivity | congruence ] ].

Ltac hweq_auto :=
  lazymatch goal with
  | |- HRREL (HRun _ _) (HRun _ _) => cbn [HRREL]; split; [reflexivity|]
  | |- HRREL (HLeave _) (HLeave _) => cbn [HRREL]
  | |- HRREL (HRet _ _) (HRet _ _) => cbn [HRREL]; split; [reflexivity|]
  end;
  unfold HWEQ; cbn [fst snd]; split; [reflexivity|];
  unfold WEQh; cbn [w_c w_r w_s]; split; [cdt_red; reflexivity|]; split; [reflexivity|];
  hseqxh.

Ltac hchain I := apply I; [reflexivity | hseqxh].

(** NEEDBITS inside hlift: InflateIeqKit.nb_step over HRREL *)
Ltac hnb_step :=
  lazymatch goal with |- HRREL ?A ?B =>
    match A with context [NEEDBITS ?n (mkW ?s1 ?c ?r)] =>
    match B with context [NEEDBITS n (mkW ?s2 ?c2 r)] =>
      let E := fresh "E" in let K := fresh "K" in let r1 := fresh "r" in
      let n1 := fresh "n" in let h1 := fresh "hv" in let p1 := fresh "p" in let l1 := fresh "l" in
      let ho1 := fresh "ho" in let b1 := fresh "b" in let i1 := fresh "i" in let o1 := fresh "o" in let rt1 := fresh "rt" in
      pose proof (NEEDBITS_free n s1 s2 c c2 r ltac:(reflexivity)) as [E K]; rewrite E; clear E;
      destruct (NEEDBITS n (mkW s1 c r)) as [[] ?|?|? ?];
      destruct K as (r1 & -> & K); destruct r1 as [n1 h1 p1 l1 ho1 b1 i1 o1 rt1];
      cbv beta iota delta [keep5 ir_put ir_left ir_in ir_out ir_ret] in K;
      destruct K as (-> & -> & -> & -> & ->);
      cbv beta iota delta [reput w_r]
    end end
  end.
Ltac hnb := hnb_step; [ hwred | hweq_auto | hweq_auto ].

Ltac hdone := try solve [hweq_auto].
Ltac hfin I := first [solve [hweq_auto] | solve [hchain I]].

(* ---- the header arms (the head test splits automatically in hwred, so the scripts run over all goals) ---- *)

Lemma I_hHCRC : forall s1 s2 c d r g, is_mode s1 = HCRC ->
  SEQXh (chk_guard s1 r) s1 s2 -> HRREL (harm_HCRC (mkW s1 c r, g)) (harm_HCRC (mkW s2 (cdt c d) r, g)).
Proof.
  intros s1 s2 c d r g Hm SQh. hprep Hm SQh s1 s2 c r. unfold harm_HCRC. hwred.
  all: destruct (negb (Z.land f_flags 512 =? 0)); hwred; hdone.
  all: hnb.
  all: destruct (negb (Z.land f_wrap 4 =? 0) && negb (ho =? Z.land f_check 65535)); hwred; hweq_auto.
Qed.

(** NAME / COMMENT's scan: the same call on both sides (the length clause ties is_length) *)
Ltac hscan :=
  match goal with |- context [scan_store ?a ?b ?c ?d ?e ?f ?h] =>
    let cp := fresh "copy" in let ln := fresh "len" in let lg := fresh "lng" in let bf := fresh "buf" in
    destruct (scan_store a b c d e f h) as [[[cp ln] lg] bf]
  end.

Lemma I_hCOMMENT : forall s1 s2 c d r g, is_mode s1 = COMMENT ->
  SEQXh (chk_guard s1 r) s1 s2 -> HRREL (harm_COMMENT (mkW s1 c r, g)) (harm_COMMENT (mkW s2 (cdt c d) r, g)).
Proof.
  intros s1 s2 c d r g Hm SQh. hprep Hm SQh s1 s2 c r. unfold harm_COMMENT, hname_like. hwred.
  all: destruct (negb (Z.land f_flags 4096 =? 0)); hwred; try solve [hfin I_hHCRC].
  all: destruct (r_have =? 0); hwred; hdone.
  all: hscan; hwred.
  all: destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); hwred.
  all: destruct (negb (len =? 0)); hwred; hfin I_hHCRC.
Qed.

Lemma I_hNAME : forall s1 s2 c d r g, is_mode s1 = NAME ->
  SEQXh (chk_guard s1 r) s1 s2 -> HRREL (harm_NAME (mkW s1 c r, g)) (harm_NAME (mkW s2 (cdt c d) r, g)).
Proof.
  intros s1 s2 c d r g Hm SQh. hprep Hm SQh s1 s2 c r. unfold harm_NAME, hname_like. hwred.
  all: destruct (negb (Z.land f_flags 2048 =? 0)); hwred; try solve [hfin I_hCOMMENT].
  all: destruct (r_have =? 0); hwred; hdone.
  all: hscan; hwred.
  all: destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)); hwred.
  all: destruct (negb (len =? 0)); hwred; hfin I_hCOMMENT.
Qed.

(** split every remaining test (the header arms test fields both sides share once the clauses are opened) *)
Ltac hsplit :=
  repeat (first [ match goal with |- context [match gzh_extra ?h with _ => _ end] => destruct (gzh_extra h) end
                | match goal with |- context [if ?b then _ else _] => destruct b end ]; hwred).

Lemma I_hEXTRA : forall s1 s2 c d r g, is_mode s1 = EXTRA ->
  SEQXh (chk_guard s1 r) s1 s2 -> HRREL (harm_EXTRA (mkW s1 c r, g)) (harm_EXTRA (mkW s2 (cdt c d) r, g)).
Proof.
  intros s1 s2 c d r g Hm SQh. hprep Hm SQh s1 s2 c r. unfold harm_EXTRA. hwred.
  all: destruct (Z.eqb_spec (Z.land f_flags 1024) 0) as [F|F]; bsimp; hwred; try solve [hfin I_hNAME].
  all: specialize (LEN eq_refl); subst g_length.
  all: hsplit; hfin I_hNAME.
Qed.

Lemma I_hEXLEN : forall s1 s2 c d r g, is_mode s1 = EXLEN ->
  SEQXh (chk_guard s1 r) s1 s2 -> HRREL (harm_EXLEN (mkW s1 c r, g)) (harm_EXLEN (mkW s2 (cdt c d) r, g)).
Proof.
  intros s1 s2 c d r g Hm SQh. hprep Hm SQh s1 s2 c r. unfold harm_EXLEN. hwred.
  all: destruct (Z.eqb_spec (Z.land f_flags 1024) 0) as [F|F]; bsimp; hwred.
  all: try solve [apply I_hEXTRA; [reflexivity | hseqxh]; intros X; exfalso; live_red_in X; rewrite F in X; cbn in X;
                  destruct X as [X|X]; discriminate X].   (* F1: the length premise is a disjunction *)
  all: hnb.
  all: hsplit; hfin I_hEXTRA.
Qed.

Lemma I_hOS : forall s1 s2 c d r g, is_mode s1 = OS ->
  SEQXh (chk_guard s1 r) s1 s2 -> HRREL (harm_OS (mkW s1 c r, g)) (harm_OS (mkW s2 (cdt c d) r, g)).
Proof.
  intros s1 s2 c d r g Hm SQh. hprep Hm SQh s1 s2 c r. unfold harm_OS. hwred.
  all: hnb.
  all: hsplit; hfin I_hEXLEN.
Qed.

Lemma I_hTIME : forall s1 s2 c d r g, is_mode s1 = TIME ->
  SEQXh (chk_guard s1 r) s1 s2 -> HRREL (harm_TIME (mkW s1 c r, g)) (harm_TIME (mkW s2 (cdt c d) r, g)).
Proof.
  intros s1 s2 c d r g Hm SQh. hprep Hm SQh s1 s2 c r. unfold harm_TIME. hwred.
  all: hnb.
  all: hsplit; hfin I_hOS.
Qed.

Lemma I_hFLAGS : forall s1 s2 c d r g, is_mode s1 = FLAGS ->
  SEQXh (chk_guard s1 r) s1 s2 -> HRREL (harm_FLAGS (mkW s1 c r, g)) (harm_FLAGS (mkW s2 (cdt c d) r, g)).
Proof.
  intros s1 s2 c d r g Hm SQh. hprep Hm SQh s1 s2 c r. unfold harm_FLAGS. hwred.
  all: hnb.
  all: hsplit; hfin I_hTIME.
Qed.

(** InflateIeqArms1.I_HEAD's wbits-0 exit: HEAD stores wbits 15 or len (8..23) over a state with no window *)
Ltac ihw WR :=
  lazymatch goal with
  | |- WDW _ =>
      unfold WDW; cbn [is_wbits is_wrap is_window_blk is_sane is_whave is_wsize is_wnext is_window] in WR |- *;
      split; [| exact WR];
      try (match goal with |- context [BITSv ?h 4] => pose proof (BITSv_bound h 4 ltac:(lia)) end);
      lia
  end.

Lemma I_hHEAD : forall iv s1 s2 c d r g, is_mode s1 = HEAD -> HEADW0 s1 ->
  SEQXh (chk_guard s1 r) s1 s2 -> HRREL (harm_HEAD iv (mkW s1 c r, g)) (harm_HEAD iv (mkW s2 (cdt c d) r, g)).
Proof.
  intros iv s1 s2 c d r g Hm H0 SQh. unfold HEADW0 in H0. hprep Hm SQh s1 s2 c r. unfold harm_HEAD. hwred.
  all: destruct (Z.eqb_spec f_wrap 0) as [->|W0]; bsimp; hwred; hdone.
  all: hnb.
  all: destruct (Z.eqb_spec f_wbits 0) as [FW0|FW0].
  (* the test as an equation hhead's rewriting keeps applying to the tests hwred exposes later *)
  all: first [ assert (EW : (f_wbits =? 0) = true) by (apply Z.eqb_eq; assumption)
             | assert (EW : (f_wbits =? 0) = false) by (apply Z.eqb_neq; assumption) ].
  all: try (cbn [is_wbits is_wrap is_window_blk] in H0; specialize (H0 FW0 W0); subst f_window_blk;
            let WB := fresh "WB" in let WR := fresh "WR" in pose proof WW as [WB WR]).
  all: hwred; hsplit.
  all: first [solve [hweq_auto] | solve [hweq_auto; match goal with WR : _ |- WDW _ => ihw WR end]].
Qed.

(* ---- heads and lengths ---- *)

Lemma ih_head_head : forall s h h', iset_head (iset_head s h) h' = iset_head s h'. Proof. intros [] h h'. reflexivity. Qed.
Lemma ih_head_eta : forall s, iset_head s (is_head s) = s. Proof. intros []. reflexivity. Qed.
Lemma ih_is_head : forall s h, is_head (iset_head s h) = h. Proof. intros [] h. reflexivity. Qed.
Lemma whd_whd : forall w h h', InflatePHead.whd (InflatePHead.whd w h) h' = InflatePHead.whd w h'.
Proof. intros [s c r] h h'. unfold InflatePHead.whd. cbn [w_s w_c w_r]. rewrite ih_head_head. reflexivity. Qed.
Lemma whd_eta : forall w, InflatePHead.whd w (is_head (w_s w)) = w.
Proof. intros [s c r]. unfold InflatePHead.whd. cbn [w_s w_c w_r]. rewrite ih_head_eta. reflexivity. Qed.

Lemma SEQX_sethead : forall chk s1 s2 h, SEQX chk s1 s2 -> SEQX chk (iset_head s1 h) (iset_head s2 h).
Proof.
  intros chk s1 s2 h (C & R). split; [| exact R].
  unfold icoreq in *. destruct s1, s2. cbn in *. injection C. intros. congruence.
Qed.

(** SEQXh on the head-erased states: SEQX there, with the length clause *)
Lemma SEQXh_erase : forall chk s1 s2, SEQXh chk s1 s2 ->
  SEQX chk (iset_head s1 0) (iset_head s2 0) /\ hlenq (iset_head s1 0) (iset_head s2 0).
Proof.
  intros chk s1 s2 (S & L & _). split; [| exact L].
  pose proof (SEQX_sethead chk _ _ 0 S) as S'. rewrite ih_head_head in S'. exact S'.
Qed.

(** and back at two heads that agree on the zero test *)
Lemma SEQXh_head : forall chk s1 s2 h1 h2, SEQX chk s1 s2 -> hlenq s1 s2 -> (h2 =? 0) = (h1 =? 0) ->
  SEQXh chk (iset_head s1 h1) (iset_head s2 h2).
Proof.
  intros chk s1 s2 h1 h2 S L Z. unfold SEQXh. rewrite !ih_is_head, ih_head_head.
  split; [exact (SEQX_sethead chk s1 s2 h1 S)|]. split; [exact L | exact Z].
Qed.

(** the carrier invariant at a changed length in a dead mode (a header store's length) *)
(* F1: the mode part of InflateHmBridge.dead (dead is now a pair, and its head part moves with the head) *)
Lemma pinvc_wl : forall NI NO WN TOT0 w l, pinvc NI NO WN TOT0 w ->
  InflateHmBridge.live_mode (is_mode (w_s w)) = false -> 0 <= l < 2 ^ 32 ->
  pinvc NI NO WN TOT0 (InflateHmBridge.wl w l).
Proof.
  intros NI NO WN TOT0 [s c r] l (N & LR & SI & XI & BC & CI & WC) D L.
  cbn [w_s] in D.
  unfold InflateHmBridge.wl. cbn [w_s w_c w_r].
  split; [exact N|]. split; [| split; [| split; [exact XI| split; [exact BC| split; [exact CI| exact WC]]]]].
  - destruct LR as (SR & LR'). split; [| exact LR'].
    clear - SR L. destruct s. unfold SRNGq in *. cbn in *. intuition.
  - clear - SI D. destruct s as [f_mode f_last f_wrap f_havedict f_flags f_dmax f_check f_total f_head f_wbits f_wsize f_whave
                                 f_wnext f_window f_window_blk f_hold f_bits f_length f_offset f_extra f_lencode f_distcode
                                 f_lenbits f_distbits f_ncode f_nlen f_ndist f_have f_next f_lens f_work f_codes f_sane f_back
                                 f_was f_self_blk f_reqwrap f_reqbits].
    unfold sinv in *. cbn [is_mode iset_length] in *.
    destruct SI as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13).
    unfold InflateHmBridge.live_mode in D.
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
    split; [exact A6|].
    split; [intros E; cbn in E; rewrite E in D; cbv in D; discriminate D|].
    split; [intros E; cbn in E; rewrite E in D; cbv in D; discriminate D|].
    split; [intros E; cbn in E; rewrite E in D; cbv in D; discriminate D|].
    split; [intros E; cbn in E; rewrite E in D; cbv in D; discriminate D|].
    split; [intros [E|E]; cbn in E; rewrite E in D; cbv in D; discriminate D|].
    split; [exact A12| exact A13].
Qed.

Lemma pinvc_head0 : forall NI NO WN TOT0 w, pinvc NI NO WN TOT0 w -> is_head (w_s w) = 0.
Proof. intros NI NO WN TOT0 w (_ & (SR & _) & _). unfold SRNGq in SR. decompose [and] SR. assumption. Qed.
Lemma whd_eta0 : forall w, is_head (w_s w) = 0 -> InflatePHead.whd w 0 = w.
Proof. intros w E. rewrite <- E. apply whd_eta. Qed.
Lemma whd_wl : forall w l h, InflatePHead.whd (InflateHmBridge.wl w l) h = InflateHmBridge.wl (InflatePHead.whd w h) l.
Proof. intros [[] c r] l h. reflexivity. Qed.
Lemma ih_whd : forall w h, is_head (w_s (InflatePHead.whd w h)) = h. Proof. intros [[] c r] h. reflexivity. Qed.
Lemma ih_wl : forall w l, is_head (w_s (InflateHmBridge.wl w l)) = is_head (w_s w). Proof. intros [[] c r] l. reflexivity. Qed.

(** two head-erased twins, each given back its own head: WEQh *)
Lemma WEQ_whd : forall q1 q2 h1 h2, WEQ q1 q2 -> hlenq (w_s q1) (w_s q2) -> (h2 =? 0) = (h1 =? 0) ->
  WEQh (InflatePHead.whd q1 h1) (InflatePHead.whd q2 h2).
Proof.
  intros [s1 c1 r1] [s2 c2 r2] h1 h2 (Ec & Er & S) L Z. unfold WEQh, InflatePHead.whd. cbn [w_s w_c w_r] in *.
  split; [exact Ec|]. split; [exact Er|]. exact (SEQXh_head _ s1 s2 h1 h2 S L Z).
Qed.

(** dispatch_h's switch, unfolded once *)
Lemma dispatch_h_eq : forall iv flush x,
  dispatch_h iv flush x =
  (let m := is_mode (w_s (fst x)) in
   if m =? HEAD then harm_HEAD iv else if m =? FLAGS then harm_FLAGS else if m =? TIME then harm_TIME
   else if m =? OS then harm_OS else if m =? EXLEN then harm_EXLEN else if m =? EXTRA then harm_EXTRA
   else if m =? NAME then harm_NAME else if m =? COMMENT then harm_COMMENT else if m =? HCRC then harm_HCRC
   else hlift (dispatch iv flush)) x.
Proof. intros iv flush x. reflexivity. Qed.

(* ---- the loop ---- *)

Section HLoop.
  Variables (iv : ivariant) (flush NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Hypothesis AUX : iv_aux iv = true.
  (** F1 for one step of InflateArms.dispatch (SEQ_HLEN road (a), pc-inflate's; named until it lands): the NAME / COMMENT
      length clause carried through the step *)
  Hypothesis IDISPC_HL : forall s1 s2 c d r, pinvc NI NO WN TOT0 (mkW s1 c r) -> SEQX (chk_guard s1 r) s1 s2 -> hlenq s1 s2 ->
    hlenq (w_s (InflateHmBridge.rstate (dispatch iv flush (mkW s1 c r))))
          (w_s (InflateHmBridge.rstate (dispatch iv flush (mkW s2 (cdt c d) r)))).

  (** the loop's relation: the header record and the states (up to the head) related, the first run's head <> 0 and its
      head-erased record in the carrier invariant *)
  Definition RH (x1 x2 : hw) : Prop :=
    HWEQ x1 x2 /\ is_head (w_s (fst x1)) <> 0 /\ pinvc NI NO WN TOT0 (InflatePHead.whd (fst x1) 0).

  (** a step that runs on: the head stays, and the carrier invariant (the header stores move only a dead length) *)
  Lemma hd_exit : forall w g a y, pinvc NI NO WN TOT0 (InflatePHead.whd w 0) -> is_head (w_s w) <> 0 ->
    dispatch_h iv flush (w, g) = HRun a y ->
    is_head (w_s (fst y)) <> 0 /\ pinvc NI NO WN TOT0 (InflatePHead.whd (fst y) 0).
  Proof.
    intros w g a y PI H1 EA.
    pose proof (InflateHmBridge.hsim_dispatch iv flush w w g (InflateHmBridge.srel_refl w)) as HS.
    rewrite EA in HS.
    replace (dispatch iv flush w) with (dispatch iv flush (InflatePHead.whd (InflatePHead.whd w 0) (is_head (w_s w)))) in HS
      by (rewrite whd_whd, whd_eta; reflexivity).
    rewrite (InflatePHead.hob_dispatch iv flush) in HS.
    pose proof (proj2 (InfcLoop.dispatch_okc iv flush NI NO WN TOT0 NI32 NO32 _ PI)) as AP.
    destruct (dispatch iv flush (InflatePHead.whd w 0)) as [a' q|q|rc q];
      cbn [InflatePHead.amap InflateHmBridge.hrel] in HS; try contradiction.
    destruct HS as [_ S]. destruct AP as [PQ _].
    pose proof (pinvc_head0 _ _ _ _ _ PQ) as Q0.
    destruct S as [E | (l & E & D & L)]; rewrite E.
    - rewrite ih_whd, whd_whd, (whd_eta0 q Q0). split; [exact H1 | exact PQ].
    - rewrite ih_wl, ih_whd, whd_wl, whd_whd, (whd_eta0 q Q0). split; [exact H1|].
      apply pinvc_wl; [exact PQ | exact (proj1 D) | exact L].
  Qed.

  (** one step: the header arms by I_h*, the rest by I_dispatchc on the head-erased records (and F1's length clause) *)
  Lemma hdisp_rel : forall x1 x2, RH x1 x2 -> HRREL (dispatch_h iv flush x1) (dispatch_h iv flush x2).
  Proof.
    intros [[s1 c r] g] [[s2 c2 r2] g2] ((Eg & Ec & Er & SQh) & H1 & PI). cbn [fst snd w_s w_c w_r] in *.
    subst g2 r2. rewrite Ec. generalize (ic_data_type c2) as d. intros d. clear Ec c2.
    assert (EM : is_mode s2 = is_mode s1).
    { destruct SQh as ((C & _) & _). unfold icoreq, iset_head in C. destruct s1, s2. cbn in *. congruence. }
    rewrite !dispatch_h_eq. cbv beta zeta. cbn [fst w_s]. rewrite EM.
    destruct (Z.eqb_spec (is_mode s1) HEAD) as [E|NE1].
    { exact (I_hHEAD iv s1 s2 c d r g E (InflateIeqLoopC.HEADW0_of_pinvc NI NO WN TOT0 _ c r PI) SQh). }
    destruct (Z.eqb_spec (is_mode s1) FLAGS) as [E|NE2]; [exact (I_hFLAGS s1 s2 c d r g E SQh)|].
    destruct (Z.eqb_spec (is_mode s1) TIME) as [E|NE3]; [exact (I_hTIME s1 s2 c d r g E SQh)|].
    destruct (Z.eqb_spec (is_mode s1) OS) as [E|NE4]; [exact (I_hOS s1 s2 c d r g E SQh)|].
    destruct (Z.eqb_spec (is_mode s1) EXLEN) as [E|NE5]; [exact (I_hEXLEN s1 s2 c d r g E SQh)|].
    destruct (Z.eqb_spec (is_mode s1) EXTRA) as [E|NE6]; [exact (I_hEXTRA s1 s2 c d r g E SQh)|].
    destruct (Z.eqb_spec (is_mode s1) NAME) as [E|NE7]; [exact (I_hNAME s1 s2 c d r g E SQh)|].
    destruct (Z.eqb_spec (is_mode s1) COMMENT) as [E|NE8]; [exact (I_hCOMMENT s1 s2 c d r g E SQh)|].
    destruct (Z.eqb_spec (is_mode s1) HCRC) as [E|NE9]; [exact (I_hHCRC s1 s2 c d r g E SQh)|].
    (* not a header mode: dispatch on the head-erased records, the heads put back *)
    assert (W1 : mkW s1 c r = InflatePHead.whd (mkW (iset_head s1 0) c r) (is_head s1))
      by (unfold InflatePHead.whd; cbn [w_s w_c w_r]; rewrite ih_head_head, ih_head_eta; reflexivity).
    assert (W2 : mkW s2 (cdt c d) r = InflatePHead.whd (mkW (iset_head s2 0) (cdt c d) r) (is_head s2))
      by (unfold InflatePHead.whd; cbn [w_s w_c w_r]; rewrite ih_head_head, ih_head_eta; reflexivity).
    rewrite W1, W2. unfold hlift. cbv beta iota. rewrite !(InflatePHead.hob_dispatch iv flush).
    destruct (SEQXh_erase _ _ _ SQh) as [SQ0 HL0].
    destruct SQh as (_ & _ & HZ).
    pose proof (InflateIeqLoopC.I_dispatchc iv flush NI NO WN TOT0 NI32 NO32 AUX (iset_head s1 0) (iset_head s2 0) c d r PI SQ0)
      as RR.
    pose proof (IDISPC_HL (iset_head s1 0) (iset_head s2 0) c d r PI SQ0 HL0) as HLo.
    destruct (dispatch iv flush (mkW (iset_head s1 0) c r)) as [a1 q1|q1|rc1 q1];
      destruct (dispatch iv flush (mkW (iset_head s2 0) (cdt c d) r)) as [a2 q2|q2|rc2 q2];
      cbn [RREL] in RR; try contradiction; cbn [InflatePHead.amap HRREL InflateHmBridge.rstate] in *.
    - destruct RR as (-> & WQ). split; [reflexivity|]. unfold HWEQ. cbn [fst snd].
      split; [reflexivity | exact (WEQ_whd q1 q2 _ _ WQ HLo HZ)].
    - unfold HWEQ. cbn [fst snd]. split; [reflexivity | exact (WEQ_whd q1 q2 _ _ RR HLo HZ)].
    - destruct RR as (-> & WQ). split; [reflexivity|]. unfold HWEQ. cbn [fst snd].
      split; [reflexivity | exact (WEQ_whd q1 q2 _ _ WQ HLo HZ)].
  Qed.

  (** THE LOOP: the header loop on RH-related records stops the same way, with the header records equal and the states
      related up to the head *)
  Theorem I_hloop : forall x1 x2, RH x1 x2 ->
    fst (inf_loop_h iv flush x1) = fst (inf_loop_h iv flush x2) /\ HWEQ (snd (inf_loop_h iv flush x1)) (snd (inf_loop_h iv flush x2)).
  Proof.
    intros x1 x2 R0. unfold inf_loop_h.
    assert (EC : w_c (fst x2) = cdt (w_c (fst x1)) (ic_data_type (w_c (fst x2)))) by (destruct R0 as ((_ & Ec & _) & _); exact Ec).
    replace (ic_avail_in (w_c (fst x2))) with (ic_avail_in (w_c (fst x1))) by (rewrite EC; destruct (w_c (fst x1)); reflexivity).
    replace (ic_avail_out (w_c (fst x2))) with (ic_avail_out (w_c (fst x1))) by (rewrite EC; destruct (w_c (fst x1)); reflexivity).
    apply (InflateIeqLoop.iterZ_lock2 RH (fun u v => fst u = fst v /\ HWEQ (snd u) (snd v))).
    - exact R0.
    - intros a b Rab. cbv beta. pose proof (hdisp_rel a b Rab) as HR.
      destruct a as [wa ga]. destruct Rab as (HW0 & HA & PA).
      destruct (dispatch_h iv flush (wa, ga)) as [[] ya|ya|rca ya] eqn:EA;
        destruct (dispatch_h iv flush b) as [[] yb|yb|rcb yb]; cbn [HRREL] in HR; try contradiction.
      + destruct HR as [_ HW]. destruct (hd_exit wa ga tt ya PA HA EA) as [HA' PA']. split; [exact HW | split; assumption].
      + cbn [fst snd]. split; [reflexivity | exact HR].
      + cbn [fst snd]. destruct HR as [-> HW]. split; [reflexivity | exact HW].
    - intros a b [HW _]. cbn [fst snd]. split; [reflexivity | exact HW].
  Qed.
End HLoop.

(* LIA_LEAK firewall (as InflateIeqLoopC): every loader of this file gets back zify's default *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
