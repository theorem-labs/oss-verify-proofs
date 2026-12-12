(*        (Part D, the inflate DU lift at hp <> 0,           ; M1,                     /          ): the SEQ congruence of
   InflateHead's header loop at head <> 0 (inflate_hm's inf_loop_h). The relation: SEQX up to the head value (both heads
   <> 0 or both 0), plus the NAME / COMMENT length clause of F1 (SEQ_HLEN road (a); a named premise of the non-header
   steps until pc-inflate lands it in InflateIeq.SEQX), with the header record equal. The header arms harm_* are
   InflateIeqArms1's I_* over AMH, with the record's stores; their proofs follow I_*'s scripts on an AMH copy of the kit. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarb
  InflateInv InflateInvRun InflateInvTab InflateInvDec InflateInvKit GzHeader InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateIeq InflateIeqKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateHmBridge InflatePHead InfcLoop InflateIeqLoopC InflateIeqLoop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflateIeqH () := KReplay.lz_vm "#$<PI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState2iw00C!s{e;!s{&InvC5pinvc!u>,4Init5Logic2eq00!s@29Datatypes4bool!t]h?!t]&HmBridge9live_modeC!v_r7is!s~x3w_sK!vGA2!w%83and00C56Stdlib6ZArith6BinInt1Z2leK!yx?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!y5v2wl!|gs=i!s3%_state!}ou5icall!s~wregs00K!#3ou1!x%f:!#3o+5LRNGq!szq4sinv!syrx!syi!#6a-4bcnt!turc!tutW3WCLK!#4S;1!#62r;iset_length!z%rS!z%j6ZIface7arr_len!uxs8ic_input!#:,uc!szs9ic_outbuf!t$us_window!#?l8or!#?Lg!wA2s_wbitsC!{W8iff!#A-;6option!tbh4Prog3blk!uVs=!vr+_blkK!uBC2!v~xsiz!#BHs:ic_next_i!}Et;ic_avail_in!#Ar<add!tGw!uJ$o!~iu<!uK+!t'v7ir!u/$!#4nur!tzwhav!zOt6ir_p!vyylef!s~t5ir!|Iv6ir!yv$!|D<sub!v@wbits!y?xol!~Dg!#>~-get!#3>vtotal!x@v<!t&+!#3>u8ic_adler!yG=opp!#PnF1!unwdata_type!xqm6wrap64!swm3arr!#P\r7codeptr!#P^t!#Sf11!#BT77and_in!#<Ms4HEAD!s{tSYNC!#F-74True!#DLg!#OV-ARRB!#F&8not!s?86or_indK!#Gz:1!s@<!#D<s7is_las!#;kus_wrap!#6Wts_havedic!#5Rus_flag!#:Vus_dmax!u#wcheck!t#wtotal!t#ww!#Crv!t#$!#Fov7is!#?Zj!s~4!#AZv9is!#ZXl!t$4offse!}/xextra!t#s:!v'%c!#mnu;is_dist!t&w!u,&!y5w!u,'!t&w8is_!w2x7is_n!#`tws_ndi!#;Dx!#5<v!v#$!#5;ylen!#;?wwor!#:>wcode!u#xsan!x#xba!#=?t6is_wa!u}xhea!#;;f!#GP,:!wy$_live!#}$A!#u7q9tables_o!wFt7LENLENS!s~torder_!#;Ws8CODE!u#j!w#-7ctab!v}v6LENEXT!#W2;6shift!#E|s4DIST!xAtDISTEX!s~t5MATCH!s|tCOPY_!vwtCOPY!#3[q!~:&rep!t#q8!{:$rep!#Tq8eq_indC!#4v:3orb!#_%<eq!#eJs3LI!yquEXTRA!#YA75False00K!#Y^<!#\989!s_$_ind".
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
  ltac2:(KReplay.run1z (kr_t_InflateIeqH ()) [] "#7qjp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np'2p'3p'4g0000S10Q!s%'g000NS11Q11!s4%1cS12f6f5f4f3f1O5g0038S13g003RS14g0042S15g005OS16g006gS17f2O1O1O1g008;S18O3g008[S19g0096S1:g009RS1;f2O2g00:0S1<f!s0$LS1=g00:iS1>g00;GS1?g00;lS1@O1O1S1AQ1>Q1?!s%1!sB&BO1S1CO1S1DO1S1EO1O2S1FO2O2Q12f9f8f7f6g00<QS1Gf4f3O2O5pB1000!s+/i201lpB1120f0g00=gS1Hg00?Gg00@_!vO$2f;f:f9f8g00B7S1If3f2f1O3O5Q19!s%':Q1;f<O2S1JQ1<f<Q!t\%S1K!sE,;O2S1LQ1<f;!sE+MO2Q!vN$CLS1Nf<!t;%Q1I!wS$2O3S1O!t7$g00D`S1PQ17Q1OO1S1QO1!s>%F3S1R!s;$!s6%GFS1S!s6-HZS1T!s6$g00ImS1UQ1QO1O2!s$'Q13Q14Q15Q16!t-$I!x{%O3!xO%Q18O3!u>,3O2Q1<f3Q!w8,?f>f=f<Q1GQ1If7f6f5O3S1Vf4!w?3f0!vQ0>O2S1WQ1<f>!v2+X!sE,=!t9%=!sB+Y!vN$Q1N!tA,V!wO&!v9%VO1S1Z!uq$Q1R!s6$!s1$S!s1,T!s1&UQ1Z!u}1!t#$@!t%%Q1I!y]%O3S1[!t20[O1S1\!t2,[!t2,[!t2,[!t2&\!t2,!w/6!zj$!w/:7!ut%7!w/-CfBfAf@!w/&!yC$O3S1]f8!w/7N!sT%f?Q1I!{'%!zu+!u@%]O1S1^!u@,]!u@,]!u@,]!u@&^!u@/!sj+I!zt%O3S1_O1S1`!su,_!su,_!su,_!su&`!su'!v56=f<f;!v52MQ12fGfFfEfD!uw&!wp$O3S1af<!uw7!tp'!yA$!su%!tj'a!tj,a!tj,a!tj&7!s1$!to,!sZ%I!y3%O3S1b!se,b!se,b!se,b!se'!uT6!wZ$!xc:?!xc%?!{Y+cQ12fKfJfIfH!um&!xt$O3S1df@!um7!ty$!xi$O3!tv,d!tv,d!tv,d!tv,!sM%IfDfCfBO3S1e!sX,e!sX,e!sX%!uN6EfDfC!uN:C!uN%C!uN+fQ12fOfNfMfL!uN&!xK$O3S1gfD!uN7!tl$!xn$!uN+TQ1g!ti,g!ti'!s@%IfHfGfFO3S1h!sK,h!tl%!u44!sT$!u4:GO2S1iQ1<fG!u7+jQ12fSfRfQfP!u7&!wm$O3S1kfH!u77!tb$!x8$!u7%!t_%k!t_:LfKfJ!t_:JO2S1lQ1<fJ!t_+mg00K@S1n!sM$!sP'VO2S1oQ1<fV!sP+p!sE,UO2S1qQ1<fU!sE+r!#5c'VfUfTfSQ1Ig00K[S1sfNfKO2fMfLO3S1tO5S1u!sS$!|z%tO1S1vO1S1w!s<$R!s9&x!yu'!s4$y!wh'!s4$z!v#$!s[${O2S1|O2S1}O2S1~O2S20O2fGQ1nQ1uQ20!#:r$M7S21!vE&N!t[&22O1S2!y/'3!#@l$NKS24!s1%O]S25g00Q6S26Q!sT%7O1O2fV!vx&3Q10Q!sU'RJS28Q!sH&U!sH7SdS29Q23!sH$T!sH$g00U>S2:!sP%fTQ1;O3S2;!s6,=Q1Ag00UXS2<!sb&O3O!#>D%W1S2=Q!sU$g00WJS2>g00WlS2?O1g00Y8S2@!s\$g00ZVS2AQ2?O1!sg&Q!tF'g00[8S2B!sP$S2C!tT$!u3'CfT!sV'!xp$g00\QS2D!ua$S2E!sA1]lS2F!sA&G!sA&!t1&_HS2HQ2EQ2G!vb-!s^&_eS2I!s^&J!sy1aAS2K!sA&L!sy-Q2HQ2JQ2L!w6-!sY&b^S2Mg00d6S2N!x%&OO1S2P!t%1eJS2QQ!sA%R!t%3PQ2R!tw5fbS2S!sY&T!st1h9S2U!sA&V!st3TQ2V!y/2g00iQS2W!sY$!t6+!sv$2Vg00jgS2X!sv&YO2!s>$YfU!#6{':g00l>S2ZQ2Y!t+$S2[Q!tc+!tf,l[S2\!sn&]O2Q1<Q2]!#GU&EO1S2^O1S2_!t#+!sa,n3S2`!sa&a!sa&a!zS%Q2]!#;4,0!s\+f0O2S2bQ1<f0fW!t{,!sw%oKS2c!v2$5Q26Q1IfPfOfNO3S2dO1S2eO1f1O3S2f!t<&f!#IN+!tu%gO1S2hO1S2iO2O2!#Hh&11ipB1121!t],!tS'V!tS0Q!tN&8Q!t;,j!t;&jQ!s{/!sv-!u7+10]S2k!zL&l!s]&l!v0'_O2S2m!vf5129S2n!s\&o!s\&oQ!sQ83VS2p!sQ&q!sQ&q!sQ3g014o!tD&1>g015LS2rQ!s%+!#Lh%2sO1S2tO1S2uO1O2S2vO1S2wg0161S2x!t5&y!t5&yQ2vO!#?i&0g017NS2z!z}$oQ2[O2O1Q!s6$fS!y~$!#3P$!s$[Q1NfW!#9$$Q1IQ1sfOfLO2fNfMO3O5fCQ!#7Y$2dO1!#7K,!#6M$!yV,QfPfOO3S2{O1S2|O1O2fY!#6}3!x^$!sC%X!sC69!t7$!sh$}!sK$W!sK%!#7@'W!#7@%~!s6,!xa%<Q!sX%!#6R'=Q!sK%2>Q2?O1Q2@!sH$Q!#6z9Q2B!sF$S30!#6u-30fW!#6u/Q2D!u7$S31!s<0F!s<&!y4'!#3w&31Q32!v%-!sT%I!sT&!t$1K!s<&4!sj33Q34!vP-!sT%MQ2N!vJ%35O1S36!sr0QQ!s<%7!sr36Q37!t^4S!sT&8!sj0U!s<&9!sj38Q39!x04W!sT$!t#+!sl$39Q2X!sl&:O2!s9$:fXO!~g,2ZQ3:!su$S3;Q!tO+!tR+\!sd&<O!|&$3<Q!#5w4Q2`!sL&!#Q/$Q3=!y,&3<!{J'!#4;2ZO2O2S3>!sk-!#5f0SfRfQO3O1S3?!#4N%3@!t,&@!#4N:!t10YO!#5F8!sv,A!sv&A!#5FAQ2k!y1&B!sX&B!#4c5Q2n!sL&!#I'$Q3C!sL8p!sL&D!sL&D!sL42wQ2x!sL&E!sL&E!#4C/!#4-$Q3CQ3;!#4>,V!x0$!#4>bn!#3x%!#4<$RfOO2fQfPO3S3FO1S3G!#45:!sE%HO1O2fZ!#4&7!sC&!#4G69Q3G!#4G-!#3z'X!#3z$3I!s6,!#3z&!sX%!#3z,!sK%!#3z,!t{$!#3z=3GO1S3J!#3z/JfX!#3z33HO1S3K!s<0F!s<&!#Bl23KQ3L!uy-!#3z&!sT%M!sj0K!s<&N!sj3MQ3N!#3-3MQ2N!w+&OO1S3!#CN-Q2QQ!s<%Q!sr3PQ3Q!t^4S!sT&R!sj0U!s<&S!sj3RQ3S!x$4W!sT$!t#+!sl$3SQ2X!sl&TO!#3z$T!}C02ZQ3T!su$S3UQ!tO+!tR+\!sd&VO!{a%V!#3z:!sL$W!sL&!#:%&3V!{-'!~o3[O!~o7!#3w%Q1sfTfQO2fSfR!#3~$X!#3-&Y!t1&Y!#3~<!#4x58Q!sh,Z!sh&Z!#3pE!y#%[!sX&[!#3p9!sL%\!sL&\!#3p9!sL%!#Fl%3]!#3p9!sL%^!sL&^!#3p7\Q3U!#3p,W!w~$!#3pbH!#3p'f0!#8>&O1!#4,/1!wZ/O1i222SR!vW$2fRQ!#kh,!s%>g018_S3_!~w+!sE49mS3`Q3`!sh93_!s%&!s8+2?!s/'!ty&g01;GS3a!#UO$!#X+$!#ZE&!#\u&!#_l&!#bm&!#ec&!#jI&!#g$$!#i9$f1f0OVS3bp+01^p+01]!uw%g01<gS3c!x/%g01=DS3df!|:$:fVg01>YS3eO2O2S3f!xX/fU!xO$fU!xN&S3g!yE/fTO2S3hQ1<fTQ1>Q1DO1S3!zl$S3j!so0!~{$<fS!so+k!sE0!~/$<fR!sE+l!t60QO2S3mQ1<fQ!#Y1&3!#Yr0PO2S3oQ1<fP!zp&S3p!sH0OO2S3qQ1<fO!sH+rQ!#9+-M!#9+%s!s['>Q1CO1S3tfM!vJ%MQ1>!#JI,!#p6'3uO1S3v!s2%w!zi%S3x!tN0LO2S3yQ1<fL!u:+z!sH0KO2S3{Q1<fK!sH+|!sE$m!sN'!#^W%!u6'}!sf0FO2S3~Q1<fF!sf'4!#ls0EO2S41Q1<fE!sH+!~_0fDO2S43Q1<fD!sH+4!sE$!y/$3`p-0fBQ!#5y+!#Ps,r!s/0!v,%!s$/S45!sw%6g01?nS47Q47i231xi243ofsn011230003101240000S48!tF,AQ46Q!s\$!sP6!u=0@O2S49Q1<f@!u=+:!sE$!{l%!#o`$Y!s+$!#s?$M!sf0:O2S4;Q1:f:Q!u+%Q19g01@JS4<!#ma&!sU$!yP$6!u|$@O1!#:t-2wf5!{=%5!#5u'!t1-4!sB%4!#n2'!ss'N!zE%4=!s9$!#:,-!#A-$fJO2S4>O!#:84fKf1O3S4!#iP$Q4?!#918g01A]S4@!t>&L!t>$O1S4A!sv%fK!{V'LfM!sf,Q19Q4A!{#$!sF%!sd%fMO3!#eT-Q!t#%!#66%fH!#B%,!#eQ$0Q4>!#<g$fNO2!sc'O2!s$GS4B!sE?Q19Q!#4p$!#4W$!#43$!#3r$!#3Y$!#3=$!~y%!~]%!}]%!}A%!|}/!|k%!|O1!#6S$2S4CQ1<!s3$!yt+DQ!tiAO2Q!#6Z1!#@:$fV!#5J&4E!sE'!#gK%!#6H$!sZ0T!sZ%T!sZ+FQ!uW+!yp+RO2S4GQ1<fR!tm+H!sH&!#6D&!#3H%4IQ!v,+2:Q!z2&:Q3tfN!xq%NQ!#5#&!t20MO2S4JQ1<fM!t2+!|W$!vg0!sT'HO2S4LQ1<fH!#?6-!wd$!w$%!#45$!#3q$!~K%C!~K?S4!}f$!~{%!t5+AO2S4NQ1<fA!tc+O!sN$!~ZA9Q1LQ1:f;!~J,Q4<!#wn&!sF$!{R$7!~E:6!w\%6!~E7!~a+!~E3O!~E&P!s9$!~E6KO2S4QO!~E6L!~E%!#;{$Q4R!#DP94@Q3sO1S4S!sg%fL!xC'M!}0$!~6/S!x9$!sF%!#;S$fN!~6@I!~67Q!~6&O!~6S!s$?Q3c!}4,_O2S4T!}4&_!vs$S4U!w8,3dfX!uZ%XQ!#@a$!wp0!#Ip$fW!|N+V!sE'!#qn%!}&,!#3H$!|o%!x<+SO2S4WQ1<fS!yx+!yf%9Q!}%'!|i'!yx$!|o%2:Q!xV&!|i$O!tp%O!|i9NO2S4ZQ1<fN!t2+[!sr$!|o-!sT+IO2S4\Q1<fI!#Hy0!|~'!si']!s>'TQ4UO2S4^Q!}42!}-%D!#<SB4!#;q0BO2S4_Q1<fB!t:+`!sN$!}1A9Q1JQ1:f<!}'1!$&H%!sF$!zG$8!}':!$':'!}'6!}G+!}'3P!}'&a!s9$!}'6LO2S4bO!}'6M!}'%c!}'&c!}'=4=O1S4d!sg%fM!x]'N!{}$!}'/d!xS$!sF%!#>9$fO!}'@J!}'7b!}'&P!}'oO2Q!|u+`!|u&e!}@&3dfZO2S4fQ1:fZ!|u$S4!#J7&4fQ4g!}+2!#Rk$fY!}++h!wt0XO2S4iQ1<fX!}6-!}Q%!#;[%r!sW&!#K3&!{P1!}G&!}/'jQ!#IL-Q!#ZG%!}3'Q!wT%Q!}33!#J\&!{&'!#<B&!#JR&!s>'l!tA$[!sD'!#H~%!t_-!#H{'!#4b&aO2S4m!vk&a!so+n!so$!}M%!#@6$!}6$F!}6C!sM%E!}]D!#I,,!}G<9Q1WQ1:f>!};1!$23%!sF$!vc$:!};:9!xH%9!};78!sB%8!};4R!};&o!s9$!};6NO2S4pO!};6O!};%!#r<%4q!};>aO1S4!yN%:fO!xe'PfQO!};1r!xe$!sF%!#3&$fQ!};@L!};7p!};&R!};s!|s$[!|s$Q!#Tq&Q2wf!#[3$f[!|b+s!wC0!}W$tQ1<fZ!|b&S4u!uf$h!x/0X!sm%X!sm+v!sm0WO2S4wQ1<fW!zv+!#R5'!#;y%!},'y!s>'!#F=%!s>'zQ!}E/S!xk&{!t3&3t!#Ur$:fS!}H+S4|!ty$HQ1!#I$&!}E+!#EK&!t+'}Q1!#I4619Q!#;\&!u-'~Q!|K+H!#E2?5!|u-G!|uD!#F=3!}%519Q4!zE$@!|u1!$;[%!sI$!v;$<!|u:;!wl%;!|u14;Q1<f:!|n-2;!sA$!|a6PO2S5!$94+!|a-Q!|a$5!s@$<Q52!|a>oO1S5!#6I%fQ!w~'RfSO!|a053Q1<!s=%!~P'fS!|a@N!|a651!|a&T!#P3S54!sC=!vv,3df\!u8%\!#DY,!|V%!|:/!{y%!{]%!{K%!{9%!zc;!zQ/1!#8U,cO2S55!#8U%c!#<B$56O2S57Q!u$?!th$!~=2[O2S58!~_%!#P55!#gb$fZ!~4'5!yF%!~Y'!#<[&!|$&5:!s>'!~H&!|j&5!yd$!ui%2:!ys'!}i$!#kl$fT!#<3/!#G0$!v//19Q!#FH&!#;g+!#P65!#Sw$!}#$I!}QA<Q19Q!}W%!#PM:!}6/19Q4NQ1:fA!}01!$DL%!sI$!z`$=!}0:!#zc$f<!}0/M!s],U!#4|$5!#ZJ;QO2S5!#ZJ7R!}-%!#ZJ%5?!}->{O1S5@!sg%fR!wC'S!|$$!}-/@Q1<!s=%!#6k&fT!}-@O!}-7!#Z;&U!#:il!#Dg%2wf]O2S5AQ1<f]!vq$S5B!w6,3df^!uR%^!#N{05AQ5BO2S5C!sS,1;f\O2S5DQ1<f\!#Dg-!|9$!{Y%!sQ+YO2S5EQ1<fY!{]+!#OA&!{u'!za,!{`%2:Q5!#X_,U!ti%U!#Dg3!#iw&!s}&GQ!{r3r!s2$[!t_/p+01eO2S5H!~o&e!sf+!#Z1$!|,-!|#%J!#:$B!|&%!#E#-!|&;19Q4_Q1:fB!{|1!$L\%!sI$!yV$>!{|:!$UD'!{|-K!s],V!{|&J!s9$!{|6RO2S5KO!{|6S!{|%L!{|&L!{|=2;O1S5!}B%:fS!we'T!$==$!{|-M!we$!sF%!tm$TfU!{|@P!{|7K!{|&V!#Cgq!{s%!#v?$S5N!#Cj+1;f^O2S5O!sF%!#CK%5P!uJ$C!wU0!#wy$f\!#8='Q!sE&!#8q&!yq'R!s>&!#DH&!#87&S!sV'!|0&!s>'TQ!#8I%~!t;&3t!#Y9$:fW!#C4+5!#Yv$!#p}$!{R$!{j&!{0$!#;[%!#MM,!#8O%!{<$L!#8=@V!sP,K!#lkCm!t'$!ty$!{l;19Q43Q1:fD!{`1!$TV%Q!{%+@!{`:!$UK'!{`-!~I$3!uc$!{S7TO2S5!$Bm0!{S&U!{S%!#HR$Q5X!{S=5JO1S5!#Y/$:fU!wK'V!$Cm$!{S-YQ1<!s=%!}B'fW!{S@R!{S7!$%O%fX!#BYTZ!sA;!ve,3df`!u6%`!#`26_!w%%_!{4+!yK$!{_/!{F%!{4%!zz%!zh%!zGG1!#7#,gO2S5\!#7#%g!|4+]Q!u<=!s$%!t\&!u%+^O2Q5NO2S5^Q!}U/!#:;&!t$'_!s>'!}N&!|v'`Q!u@+2:!ya'!||$!#cS+!#BG-!#NA$!u^-!#bK$!#E\/!}#-!|O%M!|yAa!tR$!}#%!#Bt,!|^;19Q41Q1:fE!|X1!$]%%!sI$!z?$A!|X:!$<H$f@!|X/c!s],Y!#9:%b!s9$!|e6UO2S5cO!|e6V!|e%d!|e&d!#9:=~O1S5e!sg%fV!w4'W!$@>$!|e-eQ1<!s=%!tm&WfX!|e@S!|e7c!|e&Y!#9:j!#j9'f`O2S5fQ1<f`Q3iO2S5!$'0,3dfb!uP%b!}#7!$Pm$fa!}#+!#JF&5fQ5!#`Z%!};&^!s_,1;!#CS$iQ1<f!#u^'5!$'}&!{a'!#B3,!{L$2:Q!xB&!{F$!$Sd$fY!{F0!#KW$!{L/!#`b$!#tt'!}x+!u`$k!}x&i!tS+!{b%!{n-!{h%N!#AyC!{k$!#Ka4!{k519Q3~Q1:fF!{e1!$e/%!sI$!y?$B!{e:!$D7$fA!{e-!#`$%!s]$Z!{e&!#Ws$!{e6VO2S5nO!{e6W!{e%!$RK%5o!#r|=IO1S5!$bA%fW!wS'X!$<%$!{e-pQ1<!s=%!tm&XfY!{e@T!{e7n!{e&Z!#Ayr!{^$a!{^$Q3cQ5!#]y0`!w0%`!{E+q!sE,1;f_O2S5r!#9h$!yV'!#Ss&!#B[&!#7N&t!s>'!{[&!s>'uQ!#]y-[!x&&!#_1$!{M$[!vx%[!#Ak,!$eL$!#Bj+!tJ'!{\$!#Kb$!{n&!zM$!#Ju5!$$Y$!{@$P!#8&@y!sP,O!#]gC!#sr3!{p51!#se$:fH!{d1!$m,%Q!{,+D!{d:!$mz'!{d-`!s],\!v`&!#Y:$!{d6XO2S5{O!{d6Y!{d%|!{d&|!#B2=mO1S5!$5Y$:fY!wj'Z!$C;$!{d-}!wg$!sF%!}S%f[!{d@V!{d7{!{d&\!#B2T~!s?9!vp,3dfd!u4%d!#8/6cO2S60Q1<fc!#K-$61O2S6!sK-1;fbO2S63Q1<fb!#SS,!|Z%!|A%!{}%!{k%!{Y%!{'%!zqA1!#7U,kO2S64!#7U%k!{Y'65Q!uY;!s$'!tV'!#:8,!~1$!sh'6!s>'!~#&!}O&67!u$,2:Q!yf&!}H$!#a1+!#9o-R!uF3!#iL%!#D{-!}9/!|a$Q!}3@68!sb$!#ao$!#Lt4!#i0::fI!|j1!$uw%!sI$!zD$E!|j:!$U;$fD!#B7-f!s],]!|j%6!sX%!|j6YO2S6:O!|j6Z!|j$6!#h\$Q6;!|j>vO1S6<!sg%fZ!w4'[!{d$!|j-6<Q1<!s=%!#6;&f\!|j@W!|j66:!|j&]!#9PhQ3cQ60Q6!$M>,3dff!u:%f!|p7e!w:%e!#9Z&6=!sE,1;fdO2S6>Q1<fd!|j-6!sj1b!sj%b!sj+?!sj0aO2S6@Q1<f!#y9'6!$<_$!{u,!#BK+!{`%2:Q6!u8+tf]!u8%]!{Z1_Q!{`3!#fg$!$F}/p+01mO2S6B!}t&m!tS+!#NQ$!|&-!{|%R!#9_B!|#%!#Uu;!$8V1lQ1:fJ!{y1!$~F%!sF$!yS$F!{y:!$]h$fE!#9e-4!s],^!{y&D!s9$!{y6ZO2S6EO!{y6[!{y%F!{y&F!{y>zO1S6!#5i$:f[!wS'\!zs$!{y/GQ1<!s=%!#;T&f]!{y@X!{y7E!{y&^!#BKq!#9>$d!#9>%H!#z2/dO2Q6HO2S6I!wE,1;!#9v$J!#9v$!yL'!$<$&!#9i&!#7X&L!s>'!{Q&!s>'MQ!#BA-_!wx&N!t3&3t!#V5$:f_!#BA+6!#v{&!#CM&!tJ'!#VI$jQ!{d,!#V=$!#K=3!#8F$!{6%T!#84@Q!sP,S!#BAC!#s:4!{f419Q3yQ1:fL!{Z1!%-7%Q!z{+H!{Z:G!{Z%G!{Z/0!s],`!v`&!#aI$!{Z6\O2S6SO!{Z6]!{Z%!$Dz$Q6T!{Z=6DO1S6!#Z4$:f]!wj'^f_O!{Z1U!wg$!sF%!}I%f_!{Z@Z!{Z7S!{Z&`!#BAS6V!s=7!vn,3dfh!u2%h!#8M6g!w2%g!{|&WO2S6X!sH,1;ffO2S6YQ1<ff!#8P-=!s+$!|<$!{x%!{f%!{T%!z~%!zlA1!#7F,oO2S6Z!#7F%o!{T+[Q!uT9!s$,Q!}f+!#:C&!sb'\!s>'!}t&!}D']!tz,2:Q!y[&!}=$!#`h+!#9Z-s!u@4!#`E$!#Db-!}--!|V%U!}$A^!sz$!}-$!#M,4!|e51!$+j$:fM!|_1!%6z%!sI$!z9$I!|_:H!xS%H!#B6-j!s],a!|_&!#`r$!|_6]O2S6`O!|_6^!|_%!%'m%6a!|_>NO1S6!#Y6%f^!w4'_!{Y$!|_/!tH$!s=$!#60&f`!|_@[!|_7`!|_&a!#9;f!#xS+!{s$c!{s%!|@%d!w0,3dfj!uL%j!|y7i!wL%i!#A\'e!sE,1;fhO2S6fQ1<fh!|v/!}C'6cQ6dO2S6!$bf0eO2S6hQ1<f!#w,'6i!sY'!{y&!#B:,!{d$2:Q!xZ&!{^$!x'$:fa!{^0!#K^$!{d0!#fi$!$`i/p+021O2S6j!}r%21!tS+!{+$!|-/!|$%V!#B:C!#hV$!#V29!|'/1!$'%$:fN!{}1MfLfK!{}/J!{}:I!wW%I!#9^-]!s],b!{}&!t;%!{}6^O2S6!vz+!{}/_!{}%n!{}&n!{}>RO1S6!$>N$:f_!wS'`!zw$!{}/oQ1<!s=%!#;M&fa!{}@\!{}7m!{}&b!#B:rcQ6W!#xP/gO2S6p!#9R$!y&'!#]U&!#9E&!#7:&!$Fb&!{/'!s>'!z<$!#Ap'c!wV&!#]a$!zy$c!vL%c!#Ap,u!sr'!#B|%!tJ'v!s;$AQ!{B,!#U^$!#Jb4!$\G$!zl$X!#7n@w!sP,W!#x2C!#r:4!$3;63oQ1:fP!{81O!%4N$Q!zY+L!{8:K!{8%K!#87-m!s],d!v`&!}z%!{86`O2S6yO!{86a!{8%z!{8&z!{8>lO1S6!$@s%fa!wj'bfcO!{81{!wg$!sF%!}#%fc!{8@^!{87y!{8&d!#ApT|!s;5!vl,3dfl!u0%l!#7s6k!w0%k!#7s'!$nO0jO2S6~Q1<fj!#7s-e!sj0h!sj%h!wt-!|1%!{w%!{e%!{7%!z}A1!#75,3O2S70!#75%!%^>&S71Q!ue7!s$/Q!}U,!}m&!}=&72!tb,2:Q!yT&!}6$!#`I+!#91-K!u$3!#__%!#D7-!}#-!|O%Y!|y@7!{N$!}#%!#LU4!|^51!$fn$:fQ!|X1!%D#%!sI$!z2$M!|X:!$1=$fL!wb-!#U$%!s]$e!|X%7!#T9$!|X6aO2S7!tH+!|X/b!|X$7!$ZG$Q76!|X>tO1S77!sg%fb!w4'c!{R$!|X-77Q1<!s=%!#6%&fd!|X@_!|X675!|X&e!#8jd!#x++iO2S78Q1<f!#u:$S79!w-,3dfn!uJ%n!|r7m!wJ%m!|r'7!#JV/flO2S7;Q1<fl!|r/}!sj0!%H4$fj!sj+!#`h$9Q78Q79O2S7!#^-&!#BZ&!#Ad+!{_%2:Q!xU&!{Y$e!u#%e!{Y1\Q!{_3!w}$6!$&K,!}U%5O2S7>!}U&!$j9$S7?O2S7@Q!|+2!{~%Z!#9OB!|%%!#UX:!|%/1!$f$$:fR!{{1!%FL%!sI$!yU$N!{{:M!vk%M!{{/z!s],f!{{&!#`j$!{{6bO2S7BO!{{6c!{{%!%=b%7C!{{>xO1S7!#^-$:fc!wV'd!zu$!{{/DQ1<!s=%!#;D&fe!{{@`!{{7B!{{&f!#Agq!{z%j!xo&E!#Aq%!#9%&!#6x&!$C-&!|P'!s>'!xC$!#AO'g!w>&!#5P$!zd$g!v4%g!#AO+7!#S/'!#B[%!#8h&J!s;$iQ!{,,!#Tq$!#Iw4!$`9,\!#7T@!$;,,[!$$HC!#q:4!{+41!$EB$:fT!zx1!%F6%Q!zA+P!zx:O!zx%O!#Ia-[!s],h!v`&!#`Q$!zx6dO2S7MO!zx6e!zx%N!zx&N!zx=7AO1S7!#`h$:fe!wj'ffgO!zx1O!wg$!sF%!|g%fg!zx@b!zx7M!zx&h!#AOS7P!s93!vj,3dfp!u-%p!#7Y6!$'A$fo!#6m'Q!sE,1;fnO2S7RQ1<fn!#7Y,!#7~-2w!#BU$<fl!#FC-!sg'kO2S7SQ1<f!#w&'7T!sj$!yV$!|#%!{Q%!{?A1!#7:,7O2S7U!#7:%!%tx$S7VO2S7WQ!v&5!s$1!tG'!s+$2:Q!yY&!};$!#_^+!#8y-q!tk4!#^w$!#Cb-!}+-!|T%]!|~AX!sz$!}+$!#L94!|c6!$c1$:fU!|]1T!%>9$!sF$!z7$Q!|]:P!wi%P!|]/l!s],i!|]&!$C<$!|]6eO2S7ZO!|]6f!|]%!%Bo%7[!|]>HO1S7!#`u$:ff!w4'g!{W$!|]/\Q1<!s=%!#6-&fh!|]@c!|]7Z!|]&i!#8WbQ3cQ!#@E&2mO2S7]!vz,3dfr!u>%r!|m7!$ll$fq!|m+!$:40pO2S7_Q1<fp!|m/Q!sj0!#W;$fn!sj+`!sj0!t`$aQ1<f!#u~'7!#`D$9Q7;Q7]O2S7!$pQ&!}A'!#:6&dQ!{l&!$H~%Q3t!#^5$:fi!$V;2!#BN&!t3'eQ!|+3!#f%$!$k]/p+029O2S7f!}e&9!}e&gO2S7hQ!|Q2!|K%^!#AyC!|N$!#Ua:!|N0!$lk$:fV!|H1UfTfS!|H/R!|H:Q!wD%Q!|H/k!s],j!|H&!#`Q$!|H6fO2S7jO!|H6g!|H%!#QO$Q7k!|H>LO1S7!}f%:fg!wh'hf!sW-Q19Q7l!wh$!sF%!#;n$fi!|H@d!|H7j!|H&j!#Ayr!|S$m!|S&m!#Ay%7aQ7!s7$nQ!#AZ-k!vw&!#_P%Q3t!#Tq$:fk!#AZ,!#5t&6~Q7EO2S7!zM%=!s+$!z_%!#7A$!#If4AQ!z-+`!#7S@!#w@,_!#d<C!#pQ4!z^41!$`V$:fX!zR1WfV!%rY/!%K0%!zR+!%;B$!#S6%!sG$l!vC&!$>C$!z<6hO2S7tO!z<6i!z<%u!z<&u!z<>iO1S7!$>`%fi!wM'jfkO!z<1vQ1<!s=%!|''fk!z<@f!z<7t!z<&l!#A=Tw!s71Q1!#7L,t!u+%t!#7L6s!~B%s!#6`'!#jR/frO2S7yQ1<fr!#7L-^!sj0p!sj%p!#A;6oO2S7zQ1<f!#v%'7!#_V$9Q!#B<&!#Q|,!{o$!{A%!{6A1!#6c,;O2S7|!#6c%!&=b$S7}O2S7~Q!v73!s$3Q!}2+!y`&!|}$!#_4+!#8V,!#CC%!te-!#^:%!#C=-!|u-!|E%a!|o@8!yU%!#R]$!#we4!|T41!$a4$:fY!|N1XfW!&&T/fU!|N1!%;#$!#Sa%!sG$m!|N%8!$6<$!|N6iO2S8!yc,!|N-j!|N$8!&?^$Q83!|N>oO1S8!#W8%fj!vv'k!{H$!|N-84Q1<!s=%!#5Z&fl!|N@g!|N682!|N&m!#7d`Q3cQ!zr'2mO2S8!&E1'!|^$v!u<%v!|^7!#3[$fu!|^'8!#I8/ftO2S87Q1<ft!|^/x!sj0r!sj%r!sj+!%F~0qO2S89Q1<fq!|a'8!#K\&!#B0&!u,%;O2S8!#\3'zQ85O2S8!zy$2:Q!xi&!{W$m!uI%m!#A/2!#D'&!t6'>Q!{o3!u7%J!tp/p+02=O2S8?!}J&!&D^$S8@O2S8!#JZ$!|<-!|6%b!#9UB!|9%!#UA:!|9/1!$Nm$:fZ!|31YfX!%zV&!y{%V!#9[1g!sj$G!sG,n!|3&!$uT$!|36jO2S8CO!|36k!|3%!%r&%8D!|3>sO1S8!%;H$:fk!wR'l!{,$!|3/E!wR$!sF%!#;J$fm!|3@h!|37C!|3&n!#@qrzQ8;Q3c!#@V+o!v\&!#>8$!y~$o!uR%o!#@V+8!$KE&!#8\&!z%'H!s;$b!up$!z5%!#S7$!#HJ4iQ!y\+d!#6l@I!sP,c!#@]C!#o,4!z441!$_$$:f\!z$1[fZ!%ow/fX!#751!%KW$p!sG,p!vJ&!$w3;lO2S8!$w37m!z$%!$w3%8!$w3=8BO1S8!$w3&m!wT'nfoO!z$1M!wQ$!sF%!{o%fo!z$@j!z$7!$w3&p!#@]S8N!s5/!w0&!#6{$x!u&%x!#6{6w!uy$fw!#67'O!sE,1;fvO2S8PQ1<fv!#6{,!#7H-2w!#Ac$<ft!#@[6sO2S8QQ1<fs!#5$%RO2S8!$w>&!#A_&!#@^+19Q!#7P&!#Q,%8T!s;$!{1$!{IA1!#6L,?O2S8!#[<&!&KQ$S8VO2S8WQ!vJ1!s$5!t;&!#BT$!tA/!#[T%!#B?-!|d-!|4%e!|^AX!sz$!$;_-!|C@1!$_z$:f]!|=1\f[!%~U/fY!|=2!%7B,!sG%q!|=&!#ZT;mO2S8!#ZT7n!|=%!#ZT%8!#ZT=8FO1S8!#ZT&n!#b'&o!{7$!|=/\Q1<!s=%!#5P&fp!|=@k!|=7!#ZT&q!#7?^!#Ph&!#>F%!#6K&]Q!xq3d!s+$!#H24!s8$!xk%f!xkA^!st$!xq$!#Pr:!xq/1!$IX$:f^!xk1]f\f[!xk/Z!xk2!$\B$!$k<,r!xk&!$=Z;nO2S8!$=Z7o!xk%!$=Z%8!$=Z=8JO1S8!$=Z&o!#]e$:fp!we$!xk/!tH$!s=$!#7q&fq!xk@l!xk7!$=Z&r!#6&Tc!s3,Q1!#6$,z!u$%z!#6$6!&?x$f!&?w&S8!$=q,1;fxO2S8eQ1<fx!#6$-O!sj0v!sj%v!sj+f!sj0uO2S8gQ1<fu!#4_%hO2S8!$=G&!#G+&!#5n&!#<>&!#6^&!s>'kQ!#F+%!#`5,!wR&q!#F+/!{JA1!#6L,AO2S8l!#6L%!%gj'8mQ!vi/!s$7!t2&!t8/!#b=$!#P%4!|\%!|V%g!|VAn!sz$!$GN$!#PY9!|\/1!$dn$:f_!|V1^f]f\!|V/[!|V1!%;q$!#Y}%!sG$s!|V&!%TP;oO2S8!%TP7p!|V%!%TP%8!%TP=8YO1S8!#up$:fp!#gY&q!{P$!|V/rQ1<!s=%!#82&fr!|V@m!|V7!%TP&s!#6C\Q3c!#=a'!zw%!#4n&!|f%|!u8%|!|f7{!{z%{!{z+t!sE,1;fzO2S8uQ1<fz!|f/d!sj0x!sj%x!#?h6wO2S8vQ1<fw!zv+!$tQ&!#@i&!#?e0!}8&!|]'xQ!|]&!#b;,s!uG%s!#Oc3yQ8sO2S8y!sp$:Q!{b,!zr%>!tj/p+02CO2S8z!|h&!&b9'8!|8%!|+-!{~%h!#OYC!#[U$!#us4!|%41!$e4$:f`!{{1_f^f]!{{/\!#9S1!xI$5!#?@,t!{{&!$5W$!{{6pO2S8}O!{{6q!{{%~!{{&~!{{>_O1S9!t'$!{r$!wH&r!zu$!{{-90!zE$!sF%!#;B$fs!{{@n!{{7}!{{&t!#OYryQ8RQ3cQ!#G%$!y>&!xP$!#FZ5TQ!xh+j!#5h?91!sP,i!#ovC!#Ov9!y@/1!$GI$:fb!y41af`f_!y4/^!#611!$jS$_!sG,v!y4%9!xj%!y46rO2S93O!y46s!y4$9!&+?$Q94!y4>|O1S9!#\b$:fs!#\B$:ftfuO!y415Q1<!s=%!z{'fu!y4@p!y4693!y4&v!#?aS96!s1'Q1!#5w,!{g$:f~!#5w6}!uu$f}!#5w&97!sE,1;f|O2S98Q1<f|!#5w-t!sj0!$Hg$fz!sj+9!sj0yO2S9:Q1<fy!#7f$9;O2S9!#^F&!#@f&!#5}0!#6R%!#5}%9!#^b&!vu%u!xd&!&Bi&3!w:&:fu!#622!#@e&!#5Q%9?!s;$!|,:1!#69,EO2S9@!#69%!&6v$S9AO2S9BQ!w-,!s$9!t/'!s+%!u_$!#OU4!}<%!|d%k!}6A!{]$!}<%!#P,:!|s/1!$bX$:fc!|m1bfaf`!|m/_!|m2!$XM$!$`+,w!w/&!$rA;sO2S9!$rA7t!|m%!$rA%9!$rA=9>O1S9!$rA&t!#fM&u!{g$!|m/GQ1<!s=%!xv'fv!|m@q!|m7!$rA&w!#6{ZQ3cQ8gQ8!%5F,3dp+01A!u/$!s0$!|y6p+01!%B\$!s0$!|;+!z80f~O2S9IQ1<f~!}#-!}L/2w!#A$$<f|!sj+!#fm/f{O2S9KQ1<f{!{^+!$s#&!#@|&2mO2S9!&QY&9Q!}W'!s>%NO2S9OQ!}&%!xl&!|u$w!wb%w!|u4!#@z%!|5%PO2S9Q!s>$!zU$!}+&!#Ya$!$-0,!|x%GO2S9R!|x&!&y5$S9SO2S9!sW%!|B-!|<%l!#9zB!|?%!#SS:!|?/1!$c0$:fd!|91cfbfa!|9/`!|92[!sa$P!sG,x!|9&!$qm$!|96tO2S9!&ka6fu!|9%!&R>%9W!|9>2O1S9!#s<$:fu!wU'v!{3$!|9/X!wU$!sF%!#;o$fw!|9@r!|97V!|9&x!#@6q8gQ9PQ3cQ!y;&kQ!#75+!#FT-{Q!xb+n!#5x@Y!sP,m!#FDC!#pC4!y:41!$F&$:ff!y-1efdfc!y-/b!y-2!$2e,!sG%z!y-&ZQ!y-:vO2S9!&WX6fw!y-%!&UQ%9\!y->UO1S9!|h%:f!#VM%:fxfyO!y-1]Q1<!s=%!zu'fy!y-@t!y-7[!y-&z!#@0T^!s/%Q1!#690CO!#69&C!#699!&eg$!s0$!#5M'!$\o21AO2S9`!sN&A!#6?-!#6d,2w!#AH$<f~!sp+a!sp/f}O2S9!wk$}!#4=%cO2S9!#O}&!#AG&!#@@/!#6o&!#@@&!yc$!#@@'y!xt&f!ul't!wj'y!#6I3!#AF%!tG%gO2S9!yk$!#Pf$!|@5!uv-2IO2S9i!#6I%!%|r&Q!w;'!s$;!s{'j!s+$!#AR-!}C-!|k%o!}=A!sh$!}C%!#K14!|z51!$`~$:fg!|t1ffefd!|t/c!|t1!%7J$!#Px%!sG${!v~&!$:m$!|t6wO2S9lO!|t6x!|t%!$[7$Q9m!|t>fO1S9!$jL$:fx!#`_&y!{n$!|t/nQ1<!s=%!xm'fz!|t@u!|t7!&|T%f{!#6|XQ3cQ8eQ9!%W8/p+01E!|z+E!|z:D!|z+!%@]&S9oQ!z&11CO2S9p!sN&C!|z/_!sv3A!sv+A!#Y;5!#AO%S9q!#AR'!{b%rO2S9!#[2&!#AK&!}'1!}[&!}''!%EI&!xv&!|v${!wl%{!|v4!#A@%!#AX&u!sw$<!s+$!}#%xQ!#@J'!tz-2KO2S9v!|s&!&[:$S9!yv$!sW$!|I/!|C%p!#@>C!}0%!#TQ9!|F/1!$F:$:fh!|@1gfffe!|@/d!|@2!sO$!$FN%!sG$|!|@&!#3J$!|@6xO2S9zO!|@6y!|@%!#_B$Q9{!|@>ZO1S9!#ZY$:fy!wR'z!{:$!|@/|!wR$!sF%!#;}$f{!|@@v!|@7z!|@&|!#@>reQ9;Q3cQ!#Q>$!#FY5SQ!x\+r!#5y@}!sP,q!#@8C!#ja4!y441!$`H$:fj!y$1ifhfg!y$/f!y$2!$;8$\!sG,~!y$&!%Vj$!y$6zO2S:0O!y$6{!y$$:1!y$%:1!y$>yO1S:!sg&f{!#V~$:f|f}O!y$0:!#LP$!sF%!zo%f}!y$@x!y$6:0!y$&~!#@8S:!#[{+!#6:,GO!#6:&G!#6:9!#RO$!s0$!#6:&:4!sK,!#5E$EO2S:!&3[&E!#6:-o!sv3C!sv+!%ZU&S:!$\421BO2S:7!#AV'!#5%%:!$9^&!#AI,!#6=0!#6p+!#6@%:!s>$!#@E'}!y%%::!u{'t!ww'}!#6M2!#AK&1FO2S:;O2S:!#6J$L!s+$!#6\$!|M-!u5-2MO2S:=!#6P%!&]0$S:>O2S:?Q:!&s~A!s{&!#AT/!}P-!|x%s!}J@:@!sV$!}P$!#KF4!}/51!$V{$:fk!}%1jfifh!}%/g!}%2gQ!#Q/+3Q10!#;3%!w%$!$nw;{O2S:!$nw7|!}+%!$nw%:!$nw=::O1S:!$nw&|!#aH&}!{~$!}+/DQ1<!s=%!xp'f~!}+@y!}+7!$nw%!#=o%!#71TQ3cQ9:Q9!%K-$!}5-I!}5+I!}5:H!|=+!%>p&S:!&ex'!|='GO2S:F!sN&G!}5-!}`/!sv%E!sv+E!#@I9DO2S:G!#Af'!z{%HO2S:!$o\&!#A\,!}50!}h-!}5'JQ!}5%!x}&:Q3t!vd&!un&@!}-4!#AN%!~R'K!s;$d!t-$!}7%O!s+$h!u-22O!uP'2!&S+&Q!|P2!|J%t!#:DB!|M%!#Tm:!|M/1!$EW$:fl!|G1kfjfi!|G/h!|G2!$h2$J!sG+p+01A!|G&!$pF;|O2S:!$pF7}!|G%!$pF%:!$pF=9~O1S:!$pF&}!wR,f~!s2&!|M0O!wR$!sL+!#<E$!s5%!|S?z!|S7M!|S,A!#@^q9:Q9M!|s$!#Fs4!%8f,v!#64@!$m9,u!#F`C!#k>4!y@41!$Db$:fn!y41mflfk!y4/j!y42e!sa$eQ!y4/!'TB$S:!#9b$!y46~O2S:RO!y45!wu$!y7%!'%5$Q:S!#6X=LO1S:!#Bh$!}W%p!#WS&!#g0$!s5&!y=0!&`1&!sC'!{;-!s8%!yC?|!yC7R!yC,C!#@yTU!#5+-!#6h$K!u8+K!#6h9J!#3F&1J!#6h'!&k^'!#5s&IO2S:W!sN&I!#6h-E!sv3G!sv+!%Y3&S:X!sv3FO2S:Y!sN&!'%f$S:ZO2S:!%P|&!#B5,!#6k0!#7I+!#6k&\Q!#@z,!w?$!yK&!#_/%!#6{%!x;,B!#6{3!#B7+!tY%^O2S:_!sA$s!tD$!#75$!zZ$9u!uD22Q!ui'2!'/G&Q:UO!ws@!}i'!}o4!}?%w!}iA`!tb$!}o$!#L,4!}N519Q7zQ1:fo!}H1nfmfl!}H/k!}H1!%4W$!#Qh%!v{'D!v{&!&l3:p!#U]%:!&l66!w&$!}K%!&l9%:!&l9=:]O1S:!&l9%p!|e'!#bB+B!s5&!}K0d!#<{&!sR+!y,+!s8%!}K?}!}K7b!}K,D!#7hTQ3cQ98Q:!%m,$!}Q-M!u>+M!}Q:L!|Y+!%>B&S:!$KJ21KO2S:!$ty%1K!}Q/V!sv3I!sv+I!#A;9HO2S:g!sK&!&tl':!#?[&!#BK,!}K1!~%,!}K'!zU$2:Q!y>&!};'D!uk+D!};4!#B=+!};%jO2S:k!t-$8!s+$!}G%tQ!#AJ'!u1-2S!};+S!#A>-!|o-!|i%x!#A>C!|l$!#Us:!|l/1!$IG$:fp!|f1ofnfm!|f/l!#;01}!sa$q!sG+p+01E!|f&!%UA:p!#j6%:!w?,!|f1B!|f%!%UG%:!%UG=:QO1S:!$9`%p!|$'!wa,C!s5&!|f0o!wd'!sR+!#=:'!s8%!|f?~!|f7m!|f,E!#APr8Q9c!}0$!#Gh-LQ!xt+z!#6_@!%dv,y!#AJC!#lE4!yL41!$W+$:fr!y@1qfpfo!y@/n!#7$1!#7l$>Q!y@/G!y@&!yV%!y@9CO2S:rO!y@9D!y@%!$sj$Q:s!y@>lO1S:!%X<%!sa$p!#Xj&!#hH$!s5&!y@0t!#=P&!sR+!{J+!s8%!y@>p!#X+$!yC5r!yC,G!#APT!#=I,!#6{$O!u9+O!#6{9N!#3V&1N!#6{'!%+v21MO2S:w!sN&M!#6{-e!sv3K!sv+!%Xi&S:x!sv3JO2S:y!sN&!'zP':!&iD&!#Ba,!#6~0!#7Y+!#6~&{Q!#AK1F!yL&!#fD%!#76%!x9,F!#762!#B`,!tV'}!s>$I!s+$!#7?$!sP%K!u>22U!uc'2!'{t&Q:uO!wk@!}a&!}g/!}7%{!}aA~!sV$!}g$!#Lo4!}F51!$R%$:fs!}@1rfqfp!}@/o!}@2`Q!#R^+!vr'H!vr%;!{^$!}@:DO2S;!&rZ6!vy$!}@$;!sC$<Q;!&r]=:|O1S;!tn%!}1,!#cN+F!s5&!}@/;3!#=,&!sR+!x|+!s8%!}@BB!}@6;1!}@,H!}@SQ3cQ9qQ9!%Gx&!}F+Q!u?+Q!}F:P!|N+!%>1&S;!#eg3OO2S;!zv'O!}F/v!sv3M!sv+M!#AC9LO2S;6!sK&!'O]$S;7O2S;!#eg&!#BV,!}F1!}y,!}F&;!s>$2:Q!yB&!}6'H!un+H!}64!#BK+!tI%:O2S;;!sA$[!s+$!}E%J!s+$!%_k3W!}9+W!#AF,!#\F-!|m%|!#AFC!|p$!#Va:!|p/1!$BF$:ft!|j1sfrfq!|j/p!|j2!sj%!%2d+p+01I!|j&!#Co$!|j9EO2S;=O!|j9F!|j%>!|j&>!|j>qO1S;!~}%!|[,!wa,G!s5&!|j0!$|3%!sC+!#=6,!s8%!|jBC!|j7=!|j,I!#AIrqQ:^Q3cQ!#R6-!xq%~!#6`?;@!sP,}!yCD!#mC4!yI41!$>f$:fv!y=1uftfs!y=/r!y=2!$iP$]Q!y=/K!y=&!#k>:p!#gN%;!#kA6!wo$!y=%!#kD%;!#kD=;<O1S;!#kD%!sa$p!#Y6&!s5$I!s5&!y=0D!#=H&!sR+!{G+!s8%!y=BE!y=7!#k_,K!y=QS;!#ZO,!#6y$S!u7+S!#6y9R!#3Q&1!'`q';F!sK,!#6+$QO2S;!#Z;&Q!#6y,;!#kS3!#i%'1!%X[&S;!$N721NO2S;I!sN&!'Gr$S;JO2S;!#?T&!#BW,!#6|/!#7Z,!#6|&!&0:&!wC+!'r_$S;!$|c%!#74%!x:,J!#743!#BY+!#AD%;N!s>$!{?$!#7=%\!s+$k!uA2!+43$<!s0$!#71-_Q;EO!wvB!}d&!s+%!}:$p+01@!}gAO!ta$!#ud$!#Ln3!}L51!$Sn$:fw!}F1vfuft!}F/s!}F1!%4n$8!$r`+!w:%!vw%!$G9$!}F9HO2S;!'Rz6!v~$!}F%!'R}%;!'R}=;MO1S;!'R}%p!|`'!#cx+J!s5&!}F0S!#=0&!sR+!y%+!s8%!}FBF!}F7Q!}F,L!}FQQ3cQ9pQ:!$pu&!}L+U!u=+U!}L:T!|T+!'\?';TQ!z911SO2S;!%$0%1S!}L/F!sv3!#cL'1Q!#AG9PO2S;V!sK&!'H:';W!sN&!#BW,!}F1!}|,!}F'XQ!#AD%P!uk't!v[&!uk&L!}64!#BI+!~i%YO2S;Z!sA$z!t4$!}E%i!s+$}!u122[!}9+[!}9/!#\L,!|k+!'hvC!|n%!#wH5!|n41!$CM$:fx!|h1wfvfu!|h/t!#;01!$98,!z^+!'oG%;!#j@$!|h9IO2S;\O!|h9J!|h%!'xk%;]!|h>AO1S;!%J+$!|Y,!wd,K!s5&!|h0^!wg'!sR+!#=:'!s8%!|hBG!|h7\!|h,M!#AGrpQ:HQ3c!#R/%!xn+!'cA@;!#700B!#AGC!#m\4!yI41!$?l$:fz!y=1yfxfw!y=/v!#7#16!sj$?Q!y=/!'bx%;!%_9$!y=9KO2S;aO!y=9!'b~$;!&X_$Q;b!y=>[O1S;!&6/%!sa$p!#Y/&!s5$M!s5&!y=0c!#=K&!sR+!{G+!s8%!y=B!'cA6;a!y=,!'cDOS;!&A2/p+01W!u5+W!#6w9V!#3R&1!'ll';!#k]3UO2S;!#4b&!'l|-!#7J-!sv%!#i0'1!'|O';g!sv3RO2S;h!sN&!'m0$S;iO2S;!#91&!#B[,!#6}0!#7X+!#6}&!%'C&!wA+!'td%;!%_w%!#75%!x8,!'m^3!#BZ,!#8U&m!t;$8!s+$!#7>${Q!#AQ'!uA-!+Mb%!s0$!#72-!#\K&;dO!w~D!}j3!'c}?S;n!tW$!#B$$!#ma-!}L:1!$Tu$:f{!}F1zfyfx!}F/w!}F2fQ!#Rj+!vy'!'c;%;!%'T:p!#Vh&!%'W6!w$$!}F%!%'Z%;!%'Z=;lO1S;!%'Z%p!|`'!#cq+N!s5&!}F0r!#=3&!sR+!y'+!s8%!}FB!'c\6;p!}F,!'c_OQ3cQ:YQ:!$^d$!}L-Y!u;+Y!}L:X!|T+!'X]';!%+O,!|T%WO2S;!#hn&W!}L/!#f-3!#cI'1U!#AE9TO2S;u!sK&!'Dp$S;vO2S;!#RE&!#BX,!}I1!~#,!}I'!%+/&;!%+/+!v\&!un&P!}93!#BM,!tI%yO2S;!#AB$!{9$!}H&!sS%N!u422_!}<+_!}<-!#\N-!|l+!'c4C!|o%!#wR5!|o41!$DP$:f|!|i1{fzfy!|i/x!|i2!$:\$Q!sG+p+01!'gC$S;!$3=$!|i9MO2S;|O!|i9N!|i%!${C$Q;}!|i>`O1S;!'B#%p!|''!wd,O!s5&!|i0~!wg'!sR+!#=;'!s8%!|iBK!|i7|!|i,Q!#AHq:YQ;:Q3c!xh,!'_#?S<!u]$!sS+!'irC!#mV5!yC41!$@Y$:f~!y71}f|f{!y7/z!y72!#mT$hQ!y7/!'c5%<!x4$!y7:OO2S<2O!y79P!y7$<!%dA%<!%dA=;{O1S<!%dA%!sa$p!#Y0&!s5$Q!s5&!y7/<!&|{&!sC'!{A-!s8%!y7BM!y76<2!y7,S!y7MS<!%d;/p+01[!u3+[!#6r9Z!#3J&1!']C'<!$QK3YO2S<!$Fa&Y!#6r-s!sv3!#i&'1!'}z'<8!sv3VO2S<9!sN&!+pz'<!$&p&!#BS,!#6r0!#7P+!#6r%<!'U~&!w<+!'oB%<<!u~'tp!x30R!#7&3!#BR+1FO2S<=O2S<>!sA$W!s+$!#76$L!s+$Z!uA2!+gA%!s0$!#7&-!#\G,<0Q<5O2!s$EQ!}C%!s+%!#m6/!|}:1!$UN$!uN$!'iP1~f}f|!|z/{!|z1!%1O$!#RA%!vZ'!+q:%<!#KT$!|z9PO2S<@O!|z9!'iA$<!+YZ%<A!|z=<<O1S<!%f;$!|k,!#cN+R!s5&!|z0!&|%&!sC'!xd-!s8%!|zB!'i\6<@!|z,!'i_M!#6a/!'o4@<CQ!#=+1!xD;1!$?m$!uw$!'d^0!xP$f~f}!xA/|!#6=1t!sg$uQ!xA/!'dN%<!%1m:p!#fu%<!%1p6!vx$!xA%!%1s%<!%1s=<1O1S<!%1s%!w[+T!xA+S!w%'!xA/!}3'!sC'!#8G,!s8%!xAB!'do6<E!xA,!'drKS<!#i5,!#6;$]!u1+]!#6;9\!~['1!'[A'<!&}P/p!#7&$S<J!sN&!'mD-!#6f-!sv%!#h4'1Y!#F/9XO2S<K!sK&!'mW$S<LO2S<!+23&!#GB,!#6;/!#6n,!#6;&NQ!#6;$!~O&!#6'&!wy,T!#6'3!#G4+!#7[&!#hx$j!t1$!#64$X!s+$!+&d22c!uS'2c!#6$-!#a6,!|_+I!#?mB<CQ<HO2!s$GQ!}6%!#lS/!}<:1!$Zg$!uq$B!}64!yf$@f~!}9/}!#6T1J!s+$L!sG+!w6%!}9%!#jm>RO2S<!#jm:!'ei$<!#jm%<!#jm=<?O1S<!#jm,!|S$!#hV+T!s5&!}90!#jm&!sC'!#8^,!s8%!}9B!'f+6<!#jm,!'f/KQ3cQ!#qH5!ws41!$DW$!uH$C!wm4Bp!wr+!wp/~!wp27!sv$!#;F0!+u@%<!#Z}$!wp9SO2S<!,#o,!wp0T!wp%!+cK%<V!wp>DO1S<!#k=$!wa,V!wp+U!vX'!wp/!#tn&!sC'!#85,!s8%!wpBQ!wp7U!wp,W!wpIS<!$T{,!#6%$_!u/+_!#6%9^!~\'1!+bJ&S<!+?-&!+NL,!#5t,I!si3!#lo'1!+0C'<!#Bn21ZO2S<[!sN&!'O;$S<\O2S<!$Rf&!#FG,!#5w0!#6U+!#5w&^Q!#5w%!#oJ0!wm,V!#5w3!#F9+!tI%_O2S<`!sA$w!t4$!#6-$kQ!#E0'!u4-2e!uY'2e!#5z-!#_~,!#5z'!'kUC!sP+!'tgC;NQ<XO2!s$I!}Y&!}_A1!$ZD$!vB$D!}Y4Cp!}^+!}Y-p!$pQ$!}\0aQ!#Vu+!sJ'!+rz%<!$V|>TO2S<!$V|:!'ld$<!$V|%<!$V|=<PO1S<!$V|,!|v$!#h,+V!s5&!}\0!$V|&!sC'!#8X,!s8%!}\B!'m#6<!$W#,!'m&IQ3cQ:fQ;!+H{'!}b'a!u5+a!}b:`O2S<e!u=&!'ZU$S<fO2S<!+DS'!+O$+!}h-Y!so3!#gM'1]!}h+!$n|21!}S$!%:H%1!'kq'<!#j2&!#Aq,!}e1!~C,!}e'!#j2&<!$Vo0X!ug+X!}e4!#Ac+!}e%lO2S<!|}$!#QD$!}q&xQ!#@m'!u1-2g!}e+g!}e/!#`O,!};+M!}eLL!}eD!#{y4!}=41!$I3$!ul$E!}74Dp!}<+!}72!'mC1!%Ac$!$IS%!sJ'!'m0%<!%;E$!}79UO2S<oO!}79!'m6$<!&E3$Q<p!}7>TO1S<!$RD$!}$,!x?,W!s5&!}70!%%A&!sC'!#=w,!s8%!}7B!'mQ6<o!}7,Y!#`BrfQ;7Q3c!#q00!xM41!$D>$!un$G!xA4Fp!$J/&D!xA2C!xA2!$3T,!sJ+!'d`%<!#n7$!xA9WO2S<sO!xA9X!xA%!&0q$Q<t!xA>nO1S<!#Q\$!}K%p!#\u&!s5$Y!s5&!xA0!#[?&!sC'!zK-!s8%!xABU!xA7s!xA,[!xAGS<!$J`,!#6J$c!u,+c!#6J9b!#3%&1!'VV'<!'hH'!+Pb+!#6D,g!si3!#lU'1_!#O|9^O2S<x!sK&!'M}'<!%J3&!#B>,!#6A0!#6t+!#6A&!z4$!#_6-!'on%<!'/p%!#6Q%!wu,Z!#6Q2!#B=,!tV'|!s>$M!s+$!#6Z$;Q!#AA'!u>-2i!u`'2i!#6N,!#_s-!#5|'O!#6NK!'s{C!#B='<vO2!s$K!}c'!}i:1!$Z0$!vA$H!}c4Gp!}h+!}c2!'kv1!%8-$!#[d%!sJ'!'kc%<!#BH$!}c9XO2S<~O!}c9!'ki$=0!}c%=0!}c>{O1S=!#kB$!}T,!#g|+Z!s5&!}c/=1!#=/&!sR+!yc+!s8%!}cB!'l+6<~!}c,!'l/GQ3cQ;IQ;!%d>,!}i%e!u3+e!}i:d!|~+d!}i'=!sK'!+Iv,!}i-w!si3!#g<'1!'}k$S=3!}l5`O2S=4Q4eO2S=!#l%&!#B8,!}b1!~=,!}b&=!y2$2:Q!xw&!}R'\!uW+\!}R4!#B&+1FO2S=7O2S=!yt$!#M5$!}a&!{%$<`!u#22k!}U+k!}U/!#[H,!}'+Q!}ULP!}UD!#{V4!}'41!$Hl$!ul$I!|}4Hp!}&+!|}2!'l11!%BR$!#[S%!sJ'!'kv%=!v&%!|}9YO2S=!'ky6p+01!'k|$=!'k|%=!'k|=<rO1S=!#ny%p!|?'!x?,[!s5&!|}0<!xB'!sR+!#=l'!s8%!|}B!'l?6=:!|},]!#@}q;IQ;y!}U$!xG:1!$Cq$!uh$K!x;4Jp!$I]&H!x;2G!#6:14!s+$}!sJ0!'c>%==!x;>[O2S=!+OY6!vm$!x;%!+O\%=!+O\==9O1S=@!x;,\p!#XV&!s5$]!s5&!x;0!%y]%!sC+!zE-!s8%!x;BY!x;7>!x;,_!x;ES=!&1-&!#62'g!u'+g!#629f!~y'1f!#62'!+P#&!+M9,!#62+=!si4!#gF'1c!#@u9bO2S=!#@Z&!'M&'=!#oB$!#B,/!#69/=!#}:&!'qV&S=EQ!#@u1!'n@%=!&Ww+p!ws0^!#6I/4!tA$!#QY$!#6=%^Q!#@l'!u%-2m!uK'2m!#61-!#[W,!#5_'S!#61K!'r8C!#z]1=AO2!s$M!}N'!}T41!$YN$!v-$L!}N4Kp!}S+!}N2!'j?1!%7q$:[!sJ0!'j+%=!#sE$!}N9\O2S=HO!}N9!'j2$=!%-^$Q=I!}N>FO1S=!#>V$!}?,!#cH+^!s5&!}N0!#<#&!sC'!yP-!s8%!}NB!'jM6=H!}N,!'jPEQ3cQ;GQ<!%a4&!}T+i!u1+i!}T:h!|i+!'Nd&S=!$_%&!+Gf,!}T-B!si3!#bx'1e!}T:dO2S=L!sK&!'i8$S=MO2S=!#G8&!#As,!}W1!~2,!}W'!&#X&!y#&!}G'`!ua+!'iV0!,%B$!#L_$!}S&kQ!#@^'!tt-!,gi%!s0$!}G/!#[9,!|u+U!}GLT!}GD!#u|4!$,2-!$cU-!uT$M!|m4Lp!|r+!|m2!'jM1!%B,$!$HA%!sJ'!'j:%=!#t2>]O2S=!#t2:!'j@$=!#t2%=!#t2===O1S=!#t2,^!x#1_!s5&!|m0!#t2&!sC'!#=G,!s8%!|mB!'j[6=!#t2,a!#@RrGQ;i!}G$!xA41!$Bu$!ub$O!x54Np!$Hb&L!x52K!x52V!sp$N!sJ0!'ar%=!#tO>_O2S=!#tO:`!x5%!#tO%=!#tO==PO1S=!#tO,`p!#Wt&!s5$a!s5&!x50!#tO&!sC'!z?-!s8%!x5B]!x57!#tO,c!x5CS=!#tI3k!u%+k!#5t9j!~q'1!'Sf'=!#iA&!+Kb,!#5t,K!si3!#g/'1g!#5t9fO2S=!'xj&!'K}'=!#f'&!#AZ,!#5q0!#6O+!#5q&!%Kr3!'lP%=!%Kr0!wq,b!#6%0n!s~$5Q!#65+zQ!#@V'!u%-!,p<$<!s0$!#6%-!#Zl,!#5W'W!#6%K!'pHC!#v'5jQ=!#tMK!s$%!}N&!}T/1!$XU$!v0$P!}N4Op!}S+!}N2!'hs1!%6o$!#Q+%!sJ'!'h`%=!$d]$!}N9`O2S=!,br+!}N1!'hf$=!+LX$Q=`!}N>]O1S=!#oG%p!|h'!#bf+b!s5&!}N0a!#<N&!sR+!yR+!s8%!}NB!'i%6=_!}N,!'i+CQ3cQ;uQ;!#do3m!u/+m!}T:l!|i+!'Ma&S=!%ay&!+Ea,!}T-!#t53!#b5'1i!}T:hO2S=!$bu&!'CS'=!$Qf&!#AZ,!}T1!~/,!}T'!&1c&!xz&!}D'd!u^+!'h4057!sn$DQ!}P,6Q!#@S'!tq-!,yn$!}D$!-IE+!#KD'!&0f+p+01Y!}DLX!}DD!#ub4!}P1!tt%;!#~'&Q!|h4Pp!|m+!|h2!'i'1!%@~$!$GH%!sJ'!'hp%=!&5D$!|h9aO2S=gO!|h9!'hv$=!#G$$Q=h!|h>TO1S=!$`H$!|Y,!x#,c!s5&!|h0!#j`&!sC'!#=B,!s8%!|hB!'i96=g!|h,e!#@GruQ<_Q3c!x;01!$=/$!u\$S!x/4Rp!$H,&P!x/2O!x/2!~<$;m!sJ0!'`d%=j!x/>cO2S=kO!x/9d!x/%!-2O%=l!x/>fO1S=m!x/,dp!#W@&!s5$e!s5&!x/0!#V2&!sC'!z9-!s8%!x/Ba!x/7k!x/,g!x/AS=!'{y&!#5i'o!u#+o!#5i9n!~i'1!'R]'=!%~l&!+IV,!#5i,b!si3!#fI'1k!#5i9jO2S=!%YF&j!#5i'!&FR&!#AO,!#5i0!#6D+!#5i&!'vq&!vx+!'k$%=s!un'tp!wo0f!#5y0I!s~$NQ!#6,+EQ!#@K'!u%-35!uK'3!,Yd-!#ZK-!#5O'[!#5yK!'nxC!#u55!#6,&=nO2!s$Q!}N&!#kB';u!v2&T!}N4Sp!}S+!}N2!'ge1!%5o$;!$'K0!'gR%=!%TG$!}N9dO2S=uO!}N9!'gX$=!&xy$Q=v!}N>sO1S=!#3p$!}?,!#b2+f!s5&!}N0!$sc&!sC'!yT-!s8%!}NB!'gs6=u!}N,!'gvAQ3cQ;tQ<!+6a&!}T'21!u,'21!}T920!zD'20!}T+!%TT&!+Cd,!}T-!&1`3!#al'1m!}T:lO2S=!%JA&!'Bc'=!#os&!#AO,!}T1!~/,!}T'!%U<&=!+3W+!v>&!we&!'fw05]!sn$[Q!}P,OQ!#@K'!tq-!-9}$!}D$7!}D/!#ZH,!|r+]!}DL\!sPC!#t|5!}P41!$BF$!uT$U!|f4Tp!|k+!|f2!'gn1!%?|$;!#J%0!'g[%=!&sk:p!,8F%=!&sn6p+01!'ga$=!&sq%=!&sq==jO1S>!t1$!|W-!x#,g!s5&!|f/>!+/z%!sC+!#=@,!s8%!|fB!'g|6=}!|f,i!#@?rtQ<LQ3cQ!$WG/!uV$W!x%4Vp!$BB&T!x%2S!x%2FQ1!#P#'!sJ'!'_C%>1!x%>gO2S>2O!x%9h!x%$>!$mA%>!$mA==|O1S>!$mA,hp!#W/&!s5$i!s5&!x%0!~2'!sC'!z3-!s8%!x%Be!x%6>!$mA,k!x%?S>!$m3223!t}'23!#5a92!~a'22!#5a&>!$]K&!+GS,!#5a,x!si21oO2S>!$2q&!'w7$S>8O2S>9!sQ,!#5j$nO2S>:!sQ&!'JL$S>;O2S>!%'Y&!#AS,!#5m0!#6H+!#5m%>!&s,/!v}$!y4&>!uz't!wy1j!#5}0l!s~$dQ!#61+\Q!#@O'!u+-!-H8$<!s0$!#5}-!#ZD,!#5S'_!#5}K!'mBC!#tp5!#610>5!xr5!s$C!}Z,<K!v4&X!}Z4Wp!}_+!}Z2!'fW1!%4o$!#Pq%!sJ'!'fZ%>!$my>hO2S>!$my:!'f`$>!$my%>!$my=>>O1S>!$my,!|t$!#b,+j!s5&!}Z0!yw'!sC'!yV-!s8%!}ZB!'f{6>!$my,!'f~?Q3cQ<[Q<!'d5,!}`%5!}`+5!}`:4!}`+4!}`+!,:c&!+A~,!}`,>!$hK221O2S>D!~3+!}`%EO2S>!%U?220O2S>!$l%%20!}`&HO2S>!$ZS&!#A_,!}`0!~>-!}`'!&@w&>!$hT0l!wo+!'f&06!|b$!#L6$!}\&eQ!#@['!tt-3;!}P+;!}P-!#ZP-!|~+a!}PL`!}PD!#ty4!}\41!$A]$!uT$Y!|p4Xp!|u+!|p2!'fy1!%?-$!$A}%!sJ'!'f|%>!#JM$!|p9iO2S>LO!|p9!'g&$>!%j;$Q>M!|p>1O1S>!#oI$!|a,!x#,k!s5&!|p0N!xo&!sC'!#=V,!s8%!|pB!'gE6>L!|p,m!#@Oq<[Q=7Q!'N:$<J!uP&[!w{&S>O!w~,Zp!$AW&X!w~2W!w~2!zo$<`!sJ0!'_9%>!#x1>kO2S>!#x1:l!w~%!#x1%>!#x1=>KO1S>!#x1,lp!#W<&!s5$m!s5&!w~0!#x1&!sC'!z0-!s8%!w~Bi!w~7!#x1,o!w~=S>!%GW,!#5h$7!t{'27!#5h96!~\'2!-1M&S>!-,>&!+F9,!#5h,C!si3!#f1'23!#O,82!s|$!%H'%22!#O,&>!#y?&!#AZ,!#5\0!#6:+!#5\&!%X]&!vt+!'ho%>!'M3+!wk1n!#5l0!u3$!#PN$!#5x%!'t$$]!u%2!-_V%!s0$!#5l-!#ZC,!#5B'c!#5lK!'lQC!#td5!#5x3>OQ>TO2!s$UQ!}</[p!}A+!}<2!'f$1!%3]$<!%cB/2!-gp$S>!&}::p!#Tj%>!&}=6!{s$!}<%!&}@%>!&}@=>YO1S>!#xC%!|V+!#at+n!{|'!}</]!#<,&!sR+!yF+!s8%!}<B!'fL6>[!}<+20!}<=Q3cQ4C!tk&!'`u$S>!#`R,!}O%9!}O+9!}O:8!|d+8!}O+!%4=&!+@N,!}O-U!si3!#a_'25!}O:4O2S>!&Ha%2!-H1&S>!&}s&!#AI,!}O1!~&,!}O'bQ!#@,%Z!u^'t!vG&!u^&0!}?1[!sn$<Q!}K,{Q!#@9'!tq-3?!}?+?!}?/!#Z>,!|m+e!}?Ld!sPC!#t_5!}K419Q4CQ>^O!#?{,\p!|j+!|e2!'fP1!%=i$<!#m\/21!|e&!%[o$!|e9mO2S>dO!|e9!'fY$>!$9|$Q>e!|e>PO1S>!'&<%!|#'!wu,1o!{M'!|e/!$w\&!sC'!#=,,!s8%!|eB!'ft6>d!|e,1!#?{q!}>+!'eH$!}Q$!u7$!-[=$!ww$O3S>g!wp0!'[}1!%3F$<|!wp03!wp&h!wp>oO2S>!}U+!wp120!wp%!-~V%>j!wp>cO1S>k!wp+2!sf$2!|g+1!s5&!wp0!#nu%!sC+!yz-!s8%!wpB!'\I6>i!wp,3!wp;S>!#gr3;!ty+;!#5B9:!~B'2:!#5B'!$Gr&!+D',!#5B,_!si3!#e]'27!#5B96O2S>n!sK&!-A%$S>!wj$!+>G&!#@~,!#5E0!#5x+!#5E&qQ!#?n022!y#&!%\B%!#5U%!wl,2!#5U0!x=$!#Om$!#5a%!&yT$5!u+23!'+8'3A!#5U-!#Yn,!#5''g!#5UKf!#5UC!#t;4!#5a31!$_l$!|n$!'e`->gQ>lO2!s$WQ!}@2!']B1!%-E$<!&-U/24!w?&!#vd$!}@8!#T7$!+@X6p+02!-m^$>!+@[%>!+@[=>rO1S>!+@[%p!|Z'!#aV+2!s5&!}@0!'-v&!sC'!yI-!s8%!}@B!']f6>t!}@,4!}@;Q3c!vh,]!vh,S>!$-Y$!xQ%!$jR/25!vk&x!vk>1O2S>y!vk:2!vk%!+y0%>!+y0=>hO1S>{!vk,2!uD&!s5&3!uS'!vk/{!#?v&!sR+!#77'!s8%!vkBo!vk7y!vk,5!vk9S>!$M7,!#5'$=!tw+=!#5'9<!}p'2!-/|&S>!%1l&!+BK,!#5',m!si3!#dc'29!#5'98O2S>!%^|%2!-Dq$S?0O2S?1!t9'!#DZ+!#5'0!#5a+!#5'%?!sA$2:Q>!$$@/!wZ-4!#4s/7!t1$!#O+$!#5#%!'OO$C!tt23!'&q'3C!#4s,!#]9-!#4I'i!#4sK!'j[C!#wj5!#5#31!$^N$:p!#]t$!#\Q1`p!$Mq&^!#40$>wQ>!+|HA!s$=Q!}/&!%WU$!#fo/26!}/%?!#Db$!}/9!wj$!{x$Q1!}/43!}/$?!#Ii$Q?5!}/>sO1S?!#c^$!|x,!#dj+4!s5&!}//?!&87%!sC+!#6~,!s8%!}/A20!}/6?4!}/,6!}/9Q3c!%5F%!$>$%!tD'7!vN&7!vN>3O2S?8!vN:4!vN%!|p%Q?9!vN>xO1S?:!vN,4!u#&!s5&5!u6'!vN/!#f>%!sC+!#6a,!s8%!vNB1!vN78!vN,7!vN7S?!&iq22?!tu+?!#4U9>!}R'2>!#4U&?!&0a'!+EV+!#4U,}!si3!#gh'2;!#4U9:O2S?!'3v&!-HX$S?>O2S?!&V%&!#Cm,!#4U0!#53+!#4U&@Q!#4U$!|;&!#4U&!wX,6!#4U0!sV$!#R2$!#4a%!+1%$[!tt23!'-9'3E!#4U-!#[z,!#4''k!#4UKj!#4UC!#vB4!#4a31!$aL$:p!#\]$!#4U1bp!$LO&`!#Q'1!'h>1<YQ?;O2!s$[!}A&<!&6+/28!}A&!&J6=24O2S?!&J6925!}A%!&J6%?!&J6=?3O1S?!&J6+!|[%!#ck+6!s5&!}A0!#qb&!sC'!#6s,!s8%!}AB2!}A7!&J6+28!}A7Q3cQ<eQ<!+20,!}G%!'i%'2!'i%92!'i%'2!'i%'?!&Ji&!+@Q,!}G,!}e+!si+!#cC'2=!}G:<O2S?!&XE%2!/r;$S?GO2S?!%`-&!#@1,!}G0!}}-!}G'!zg$2:Q?!'6B/!#]X$!ua$8!}G1WQ19Q!#N4$!}S&bQ!#?&'!tt-3!'$p'3G!}G/!#\&,!|u+m!}GL!'iCC!#v95!}S41!$\z$!}G$e!}G4dp!$LH&b!}G2a!}G2!-pK$^!sJ/29!|_&!+L8:p!#<q$S?!+L;6p+026!|_%!+L>%?!+L>=?7O1S?!&NY%p!{y'!x#,7!s5&!|_0M!xo&!sC'!#=+,!s8%!|_B3!|_7K!|_,9!#tIreQ=3Q3c!$<k&!t|';!w-&N!w->7O2S?OO!w-98!w-%!&d^$Q?P!w->JO1S?Q!w-,8p!#XE&!s5$9!s5&!w-0Q!#;X&!sR+!y8+!s8%!w-B5!w-7O!w-,;!w-5S?!+[F&!#4_'!'+3'2!'gO92!'gO'2!'gO'?!&w2&!+>d,!#4_,!'4922!#fc'2?!#4_9>O2S?!%7[%2!/|I$S?UO2S?!'&[&!#@;,!#4_0!#5=+!#4_&WQ!#Z\1:!xy&!'rG%!#4o%!wf,:!#4o0h!s~$!xK$!#4{%!'[x$1!u+23!'+6'3I!#4o-!#[D,!#4E'o!#4oKn!#4oC!#u<4!#4{31!$`=$:p!#\#$!#4o1fp!$KF&d!#4o1!'g?1!%=&$4nQ?RO2!s$]!}Q3<!wV&!+QT:p!#RY%?!+QW6p+029!}Q%!+QZ%?!+QZ=?XO1S?!+QZ%p!|k'!#c:+:!s5&!}Q0!$co%!sC+!y`-!s8%!}QB6!}Q7Z!}Q,<!}Q5Q3cQ55Q5!$3W,!}W%!'h+'2!'h+92!'h+'2!'h+'?!#{7&!+?S,!}W-S!si3!#be'2!'gw92@O2S?!&QP%2!'gw%?_O2S?!$TS&!#@K,!}W1!~5,!}W'aQ!#?8%!#}m/!#YI$!ua$<!}G1~!sn$?Q!}S,!s>%@!tt23!&~Z'3K!}G-!#Wp-!|u'21!}GK20!}GD!#uD4!}S41!$[s$!}G$i!}G4hp!$KA&f!}G2e!}G1!%8?$!$Av%!zS'=!|]&!$]v$!|]99O2S?c!|]::!|]%!-JI%?!-JI=?NO1S?!&Cj$!|N,!x#,!#ET&!|]0!%d3%!sC+!#=:,!s8%!|]B7!|]7c!|],=!#?8q55Q=M!#e6-2?!w$&!$kG=2;O2S?!$kG92<!w$%!$kG%?!$kG=?bO1S?!$kG+2!|J%!w$+=!s5&!w$0!'zA&!sC'!y2-!s8%!w$B9!w$7!$kG+2?!w$3S?!$o[&!#4W'!'%y'2!'fI92!'fI'2!'fI'?!#J3&!+=q,!#4W,]!si3!#bI'2C!#4W9BO2S?!#?}&!'f9$S?mO2S?!$Z:&!#@C,2!s?$oO2S?!#s+&!#5;,!#4]&!#rl3>!x}&!#rl0!wj,>!#4m/!+wx$!#N8$!#4y%@Q!#?B'!u2-3!'&%'3M!#4m-!#X0,!#4C'3!#4mK2!#4mC!#t\4!#4y31!$_4$:p!#Xk$!#4m1jp!$J7&h!#4m1!'f01!%;X$!#XI$?fQ?jO2!s$_Q!}G@<O2S?!%eA92=!}G%!%eA%?!%eA=?rO1S?!%eA+!|a%!#_`+>!s5&!}G0!%eA%!sC+!yR-!s8%!}GB:!}G7!%eA+2!'g,3Q3c!u~;=O2S?v!u~:>!u~%!+rx$Q?w!u~6S?x!v%'fO1S?y!v%,>!tZ&!s5&?!ti'!v%/!$VT%!sC+!#6T,!s8%!v%B;!v%7v!v%,!'`[1S?!zo'!#4H'!'i\'2!'i\92!'i\'2!'i\'?!'_&&!+AA,!#4H,k!si3!#b<'2!'iO92DO2S?!#Ym&!'iO%?}O2S?!-P\&!#C4,2mO2S@0O2S@!#K=&!#5+,!#B?+!#4E-!'oa%@!xV'!#4E$!we,!'ib08W!s{$VQ!#4Q+!}N$7!%yR23!'#M'3!'iP-!#[--!#3s'5!#4EK4!sPC!#t-5!#4Q31!$]d$:p!#[i$!#4E1lp!$L~&j!#4E1i!#4E1KQ!#[G'!vl+!'j-%@!sH$?xQ?zO2!s$aQ!|W+@2O1S@!$d$+!{q%!#as+@!s5&!|W/@!$d$%!sC+!xg-!s8%!|WB<!|W6!#3''>O!$d2+2B!|a1Q3c!u'$3O1S@5!u',@!sR&!s5&!sa+!u'&S@6!u-$!%Kv%!sF+!w%-!s8%!u-B=!u-??O2S@7!u1,!'f+/S@!%<},!~j%!'$d'2!'e^92!'e^'2!'e^'@!sH%9Q!+=b,!~j-{!si3!#c_'2G!~j:FO2S@!#sL&!'eN%@;O2S@!&jW'!#AG+!#Me0!#3H+!~d9!'eK%@=!un'!~d$!wm,!'eK08m!s{$`Q!~p,!s+$7~!u%23!'$e'3Q!~d/!#X{,!~:+7!~dL6!~dD!#r=4!~p41!$^h$!~d$o!~d4np!$J4&l!~d2!'e<1!%;9$5l!sJ/!0Dz%S@!$ig$!#<O/@7!w]+!#<B0!'oT$@!%cd%@!%cd:@6Q@8O2!s$cQ!|u%4@Q@=O!%s<%2Bp!#GS&!y,+!s8%!|zB>!|z?@O!#3&,!'eX/!#3$&>O1S@!zw'C!sM&!vk-!s8%!tR0S@A!tU5?!tU?AO2S@!#qX,!']J,S@!$,s,!~O%!'f\'2!'f\92LO2S@!#sM&!'f_$S@EO2S@!$f1&!+?D,!~U,!~s+!so+!#aE'2!'fU92HO2S@!$W]&!'fU$S@!s;$!{/'!#?T,!~U0!#33,!~U9!'l}$!uq'!~R$!'b#'2!'fb0!+sv$!#L~$!~^&!|n$8A!t~23!&|@'3!'fJ-!#Z--!~$+9!~RL8!~RD!#sH4!~^41!$[^$!uT$1!~R32!~=$o!~\$!~R2m!~R2!#tI$5!sJ/2!'g$%@!#qX5@!#{+:!'fs$@!#\o$Q@K!~R;!%o0+!}H%!wj,!|='!#>2/AQ@CO2!s$eQ!|t7@!|t?BO!~K-F!|q,g01B6!vJ,!']d%@!,oQ+!sV&!uL&!']d&S@!$ul&!}P+!&|>'2!'a192NO2S@!$ia%2!'a4$S@OO2S@!,;5&!+:D,!}P-!'<A22!#aN'2K!}P:JO2S@!#qI&J!{S-!#>40!#He$RO2S@!#ds&!~--!}P0@LQ@!+fN%9BQ19Q!#I]$!}3&qQ!#<_'!tU-3!&{s'3U!tR-!#V@-!|U+;!|U?S@T!sS0:!}&D!#o[4!}641!$[9$!wy$3!}&42p!$Fq&0!}&2!'`P1!%7P$!$>E%!y^'!'jj%@!+f,:p!,%t%@!+f06p+02!'jj$@!+f3%@!+f3=@JO1S@!#rj%!sa$p!zq0E!s5&!}?0X!xS&!sC'!#34,!s8%!#<GA!'jj6@V!|p,G!#cJq@LQ!0dF%!|}'PO2S@Y!uZ&P!}$$S@ZO2S@!$5@,!|=%!|q$!#ok&!'P%$S@]O2S@!%D\2!}Y%_!}Y+3iO2S@`O2S@a!s|3MO2S@b!}f+!s|%cO2S@dQ!}l+9!%-z&!}C-!}'%!t~$f!sA$!}1$2:Q!yD&!#3|&GO2S@!&8>%2GQ3wO2S@hO2S@!td$j!sb$!'>,$!}G-!#a0$?!&0v23VO2S@!$Xw%3!&uu$S@lO2S@!#;y$!#S?,!|u+<!}JA!wW$!}P%!#o4/!}+:1!$VZ$!uE$4!$gQ$@oO2S@!sJ$!}+%3p!}1+O3S@!'zi/20!$O=,@r!sv$!s|%!&_X/2!'j\%@!$S&>DO2S@!$S&:!'j\$@!$S&%@!$S&6S@!,K&$@Q@LO1S@!%FG+!|O%!#gd+F!s5&O2S@x!#C]&yQ19Q@!%FM%!sI+S@z!#:$,!s;%!#E31{!}A5!'jk/S@|!}D'!$S<,HO2O3S@}!sl'~O2SA0O2SA1O2SA2O2SA3O2SA4O2SA5O2SA6O2SA7O2SA8O2SA9O2SA:O2SA;O2SA<O2SA=O2SA>O2SA?O2SA@O2SAAO2SABO2SACO2SADO2SAEO2SAFO2SAGO2SAHO2SAIO2SAJO2SAKO2SALO2SAMO2SANO2SAOO2SAPQ1nQ@YQ@Zp!#}u+4!s;$^QAO!s/$\Q@]p!$>M+!sD%aQAN!s/$_Q@`p!$d%+!sD%dQAM!s/$bQ@cp!$}3+!sD%FQAL!s/$DQ@Ep!%>w+!sD$9xQAK!s/$vQ9wp!%XP+!sb%fQAJ!s/$QQ@!t}$!%r1%!sD%SQAI!sb$iQ@Rp!&3u+!sD%jQAHg01BRQ@UQ@if0O3!s>$<QAG!s/$:Q@;p!&Sg+!t^%BQAF!s/$@Q9Af~f}!s>%?~QAE!s/$|Q?}fzfy!s>&pQADQ1nQ8lQ?ofvfu!s>&`QAC!s/$^Q?_frfq!td&mQAB!s/$kQ@lp!#wz+!s\%VQAA!s/$TQ?Ufjfi!s>%8AQA@!s/$?Q8@fffe!st&nQA?fd!s1$TQA>fb!sc$?QA=!s/$=Q?>f^f]!sT%7hQA<!s/$fQ7gfZfY!tD&1QA;Q1nQ>~Q?0fVfU!sV&WQA:!s/$UQ7VfRfQ!s>%>pQA9!s/$nQ>ofNfM!sV&@QA8!s/$>Q7?fJfI!tt&pQA7!sV$`Q@ofFfE!s>&qQA6f!v\$@rQA5f!v7$>9QA!t5%7Q>8f>f=!tD&<QA!x/$>:Q>!0$K$!sl%sQA2f!tF$@vQA1f6!s1$yQA0Q@wf5f0O1Q@xQ3c!#3D-!|@$Q!#8W&!s8+RQ19QAQQARO2SASQ!sI+Hp!+qb%ATf6f3!#SL'Ip!#[V&!#3k&!s8&3SAU!#>[&n!sk&!sA$!}S$!%p/%2J!s8+Wf2f1O4i253H62pB2125i263H63pB0126i273H58!s3$7f0O5!sJ'81H!s;$!uy%{Q@~Q@wQ@zf6f1O1QAS!uq,G!u<+XQAT!#B9,!uw%3QAX!ty/JO2SAYf7f4!uf+!u#'!sb,!s8&3SAZ!uf%f0!sV$AZf0i293H59!tx$!s+%6i2:3H64!u$$:!uC26!s6$5!uD&@|f2!x'%}f0!uc%!s@%O4!s$ei2;3H60!sw$;Q@MQ3cQ@gQ@hQ19Q@[QAPO2Q!#>h'!'x?$Q!#Ae1!y:$[!sI&R!#Ae$A\O!#Kj3QO2SA!%#7%2!'`?$SA^O2SA!'xX3PO2SA!$mC&P!#Ab$AaO2SAb!tg$^!s+$PQ19Q:?!sc3LO2SA!%aM%2!'jo$SAdO2SA!'GX&!#WL,!sD%fO2SAgQ!#V#1!'wv%Ah!ue'tp!yN'i!y6'!#Ar$AjO2SAkO2SAl!ti$I!t5$TQ!#A~'!#nZ$?!%W\3XO2SA!%g;%3!'%W%AnO2SAoQ1!#bM0!#Ar'>!#Ar?A!#m~0=!sSAqQ1!#|`1!#BM91!$cp$!ul$6!#BA$ArO2SAsQ!#BA'5p!$Zt&3O3SA!%[$$!vl'2!#BA,Au!sv$FQ!#bx+!|V+!w;&!$m4$!#BA8!vC$w!#BA9Gf!t0$!,Qr$QAx!#BA6A!%2'$@Q@sO1SAzQ19Q!~j$O2SA{!#@Z%A|!s=$!#sp&!#5Q+}!#D?,!s;%!#B%0A~!#B%4D!#B%/B0!#B%%Aw!#B%+JO2O3SB1!sl&B2O2SB3O2SB4O2SB5O2SB6O2SB7O2SB8O2SB9O2SB:O2SB;O2SB<O2SB=O2SB>O2SB?O2SB@O2SBAO2SBBO2SBCO2SBDO2SBEO2SBFO2SBGO2SBHO2SBIO2SBJO2SBKO2SBLO2SBMO2SBNO2SBOO2SBPO2SBQO2SBR!~i%A[QA\!#=X2A_QBR!s/$]QA^p!$O++!sD%bQBQ!s/$`QAap!$gB+!#:h$^QB!#C$$!#Bb&!%+6%!sD%PQB!#C$$NQ@Op!%EQ+!sD$:?QBN!s/$=Q:>p!%_@+!tF%eQBM!s/$cQAdp!%xw+!sD%gQBLQ!#Bb$Afp!&:^+!sD%lQBKg01BlQAhQAk!s:$iQAjf1f0O4!#B3%IQB!#C/$GQ@Hp!&iY+!si$9TQB!#C/$RQ9!tf$Ap+01@!uO&<QBH!s/$:Q@;f|f{!s>&1QBGQ1nQ8zQ@0fxfw!s>%?nQBF!s/$lQ?mftfs!tw&oQBE!s/$mQAnp!$,F+!s\%`QBDQ!#Bo'lfk!s>%8WQBC!s/$UQ8Vfhfg!st&pQBBff!s1$qQBA!#BD$?HQB@!s/$FQ?Gf`f_!sT%7~QB?!s/$|Q7}f\f[!tD&?QB>Q!#Bi'XfW!sV&hQB=Q!#Bi'TfS!sV&1QB<Q!#Bi'PfO!sV&WQB;Q!#Bi'LfK!tt&sQB:!sV$nQArfHfG!s>&tQB9f!vD$AuQB8!#BD$>FQB!#Bg$DQ>Ef@f?!sT%>IQB6!s/$GQ>Hf<f;!sl&vQB5f!t-$AyQB4!#BD$A|QB3QAzf7f0O1QA{!#?F+H!~,&SBSQAYQ19Q!s/$O2SBT!s1$Wf8!#As,Kp!#:T$!#3]+!s8&3!#Ap2!s>$!#kn+L!s5&!#Aj$!#>z,!#?88!vX$A~QB2QAzQA}f8f1O1QBTQ3cQAVQAWQAUQ!#Bs'!te'f9!#A/,!tA'!tz,!s8&3SBU!#A//BU!#@=%!#A$$:i2<3H6!#@J$<!tn2!t~%!tt'B0f4!vr$B1!si&!s@&!#@^D!s$E!#B:-!tN%012;p+01FO6i2=3H61!s:$=!s+$9!sJ-!u&-0129i2>3H5!ti%>!s=+7i2?3H52!s3$?f2O5i2@3H57!s7$@i2A3H5!tT%Af1!s[&>!sT/B3H5!s=%Bi2C3H5!#Fx$C!sT+A!sT&!tA'Ci2D3H5!#CL$D!s=+?i2E3H3!to%E!t&%F3H5!uU%Fi2G3H4!#Go$G!t&+D!sT/H3H49!s7$Hi2I3H4!sr%I!sT+G!sT/J3H4!u\%Ji2K3H4!u\%K!sT+I!sT/L3H4!s=%Li2M3H4!vP%M!sT+K!sT/N3H4!u}%Ni2O3H4!uc%O!sT+M!sT/P3H4!u\%Pi2Q3H3!u\%Q!sT+O!sT/R3H3!u\%Ri2S3H3!u;%S!sT+Q!sT&!vw'Si2T3H3!uU%T!s=+Ei2U3H1!sd%U!t&%V3H3!sD%Vi2W3H3!u\%W!t&+T!sT/X3H3!u\%Xi2Y3H3!u\%Y!sT+W!sT/Z3H3!u\%Zi2[3H2!u\%[!sT+Y!sT/\3H2!u\%\i2]3H!|b&]!sT+[!sT/^3H2!u?%^i2_3H2!uc%_!sT+]!sT/`3H!|a&`i2a3H2!u\%a!sT+_!sT/b3H2!u\%bi2c3H2!u\%c!sT+a!sT/d3H2!u\%di2e3H1!u;%e!sT+c!sT&!wM'e!s+$8!sd%f3H1!v5%fi2g3H1!sJ%g!sd+U!sT/h3H1!v5%hi2i3H1!tu%i!sT+g!sT/j3H1!v5%ji2k3H1!tu%k!sT+i!sT/l3H1!v5%li2m2H!u=%m!sS+k!sS/n3H1!v4%ni2o2H!wQ%o!sS+m!sS/p2H!uY%pi2q2H!sH%q!sR+o!sR/r2H!uW%ri2s2H!t2%s!sR+q!sR&4O5i2t2H!uU%ti2u2H!v&%uf3O5i2v2H!uC%vi2w2H!up%w!#@z$!sq%s!sq&0O!%r#/!1Q:'Q1sQ3a!1Om&!0yDfOVSBVp!&Up$p!%,F,O1SBWO1SB!'0V$QB!0_P6g01CFQ!sN%!1%B%B!'QK6g01D^!sN&!1%$%BZ!#vP,!sv-F6!sN&!$^{%B[!sv4!sN$GR!sN&!%T3%B\!tF9Hk!sN&!+/5%B]!#v{0!sN'JC!sN&!1$|%B^!$%W0!sN'K\!sN&!''7$QB_!$%g5Q2<!sL&`!$%m0QB!&Xr$QB!&]q0!t/'Q2B!s_&!--a%Ba!t}9M5SBb!sQ&!'@2%Bc!sQ9NNSBd!sQ&!%Mq%Be!sQ9Og!sN&!1J<%Bf!u{9Q?!sN&!&Rq$QBg!sv9RWSBh!sQ&!&Hn$QBi!sQ9T1SBj!sQ&!-aN%Bk!sQ9UKSBl!sQ&!,NE%B!&k?-3`p-0g01V!ul%!$+gGg01X?!sUH!tW-Y[!tT&!+jj%Bn!u#9[!{:'!/x<%Bo!sN9\RSBp!sQ&!'~E%Bq!sQ9]kSBr!sQ&!+ev%Bs!sQ9_CSBt!sQ&!#pQ%Bu!sQ9`\SBv!sQ&!$N1%Bw!sQ9b4!sN&!-Bo$QB!+:Y0g01cLSBy!sK$g01ddSBz!s3'f<SB{!s3$!#}`,g01gU!wH%!#}e/!tB%!~R$hm!tB&!/s>%B|!~R9jE!sN&!'x?%B}!u:/!t;&k!~#%!}V,!#Y+4!1K~%!#6u'W!#6wlOVSB~!#6i$2p!%=B'O3O1SC0O1O2SC!+aB6!t`3X!tbmOVSC!#8P$!t`%!%1H&O1SC3!19e%C!,{D%C!,{D=!#5W$B!&h[$O1SC!$H`%QBdQC0O1Q2B!s-$SC!%5I$QBb!s6&7QC!%:#1C5!t<$!s?%!t$'dQC3O1!s]$3O1!$%O>Q2@!xR%!$%R4C!+b|%Q2<!tL$!$%UpeQ21!tH$!#B5$2i2x:is_reqbit!#=z$xi2y!s:&wrap!s:$yi2z;is_self_bl!#@k$zi2{6is_wa!s_%{i2|7is_bac!sG%|i2}7is_san!t=%}i2~8is_code!sZ%~i307is_wor!sZ$30i317is_len!sH$31i327is_next!s7$2i337is_hav!s|$33i348is_ndis!sI%4i35!sZ$len!s7$5i36!sI$cod!s[%6i37;is_dist!uq'37i38:!tK%!s:+8i39!sO'!sd+9i3:!sO&!s:+:i3;8is_extra!s8$;i3<9is_offse!th%<i3=9!s_%gth!s9$=i3>!vU$!t@'>i3?!uW$old!s7$?i3@=is_window!wF'3@i3A9!s=+!s9$Ai3B8is_w!vL+Bi3C!s8$!vM+Ci3D!s8$siz!s8%Di3E!s8$!tQ+Ei3F!tQ$ea!tQ%Fi3G8is_total!s8$Gi3H!x:$he!x]%3Hi3I7is_dmax!s7$Ii3J8is_flag!s~%Ji3K;!x&&dic!tq%Ki3L!xr$!z+&3Li3M!xr$a!x>&Mi3N7is_m!w2'N!1?[pn011210001V113N13M13L13K13J13I13H13G13F13E13D13C13B13A13@13?13>13=13<13;13:13913813713613513413313213113012~12}12|12{12z12y12xf1O1f0O4i3O3LR'!uW$!#R0$!tm%2n20110!s#$!tu%!#\3&wQ1~Q1H!1z]+0!1_&%!1s,1f!1rw-P!1E@+2fNO2!/?^$O1O1i3P1DpB113Pi3Q2SI!s2$QfNQ10!s%H!1EF;Q!1EAX!tz+!1DC$!%vU&!uU3QBVO!1uO/!#:8&Bb!sf&!#:p$!%m[$!#8J$8O1SC!%s4$QC9Q2BQ!s9%!';L+!sk+d!sA&!%%2$QC;Q!sL1!#G~$4Q10QBy!sR$O!#p'$!23Z1?Q3u!1?81C<!#?N,!sj'z!sj=2rQ1BO1SC=!sm1>O3!sj1{!sj'45O!,[F+3Q14g01m4SC?Q16!uN&@O1g01nMSCAO3SCB!sN+nmSCC!v`&!#<p$!%lI&O1SCDO1QC!$^z'!u<,C@g020ESCE!wT0!1EO$g!t~%FQBrQCDO1SC!$4n$QC!';E$?Q!1iC/C!u]1HO2O2SCI!s}01@O1QBt!su&!+d/$QCJ!su't!sa%K!sa%L!sa1!vj$MQBp!sd&!+JN$QCN!t~&!w-%SCO!y+5v!sY&PO2SCQ!s\$PQ!sO'!#C8/Bv!{+'a!-lX$!#AOhOVSCRp+!1MB-SCSO1!u_%T!ty,!#B~$By!tT,Z!tVmOVSCU!#TM1CVO1SCW!tG%g02!'54%CXO3SC!1t~%CY!w%$sO1SC!'X},!#C7$!#@<&!yq835SC[O3SC\Q19Q!x{%!xF+!wP+2HQCGQCJ!so%Q!{d,24NSC]Q!z}+!s~$!vL4C!0FD$C!'<1$QC^!t|$tO1SC_!t|P5dSC!%PL&!{l'1@!yl%aQBh!y\&bO2SCc!yx1l!sB&!&lr$QCdQ!tJ%SCeQ1:Q2Z!u[$bg027;SC!,j4'QCdO2SCgO!#}8+2!|j-^!|['h!u+>7[SC!,Wn%Cc!tK$bQChO2SCjO2SCk!s[890SC!$a`%CkQ!}V2j!uC&mO2SCn!sJ$!u</mQ!u#8!s%52h!~q/!u@%o!wH@:HSCp!#491!vF%bO2QCj!y4%Cn!u]$mQ!st'!sr,!#Y2'!su$;^SCq!#6m'!s9$=4SCr!1dn0!t&$!vV%!1Sy-!s%<!#8g1!uT/!-N81CBg02>ISC!#5H$!s?&C\g02?bSCu!s<-O2!s$7!y{1b!#Nt+!#81$[O!#883vO1SC!-6`$QCwQ2BQ!s9%xO!#;r6!sA$!-+B$QCyQ!sL1!#;r1v!xZ$!#;L:!sD&!#:{6v!#:{8Q!#:v%!tR$z!~@&SC{!sD'C!ud-R!uX%2!#6A2|!#:v:zQ!#:q0!#:d%|O1SC!,mc$QC}Q!#:C&!$lu-!#:C,|O1SD!&+=$QD0Q!#:6%D1!s}-!#:-$!sO$2!sO&2Q!#9y9!sL$3O2SD4!sO$3!#9yA1sQ!#7U$!#e'4D5!#92%D6!t2,!#921!#U2$[!#97lOVSD7p!#Vl6O1SD8QCXO3SD!#C-%D9Q!#8zMzQC[O3SD:Q19Q!wU%!w,+!vL+2HQC}QD0!|%-!y@%]Q!xw+Q10Q!v25D!%Q\$D!#DD%D;Q!#8hMzQ!#8c,!#8V%!x9$<O2SD=!xU1l!sB&!%5=$QD>!#8V&D?Q!#6@'D<Q!#8Q,D>O2SD@O!#6P-!#8?;zQ!#8:&D=!t/$<!#8:$DAO2SDB!sV7!#85%D!&WE%!#85/!tz$CO2SDD!sJ$!ts/CQ!tc3o!vB?!#7]7D<O2QDA!wt%DD!u$$C!#7]?zQ!#7X-zQ!#7S2!sx$!uo&!#6l2{QC!}l%!s:&D:QCu!s7-O2!s$9f1!x0-bQCSO1SD!%Jq$QDEQ2BQ!#C2&!x[1dQCVO1SD!$_<$QDF!sQ$V!sQ1!#5c,CW!#6?=V!#6?<V!#6?@!tR$G!#6?&DH!#6?2!}k%!#aR,DI!#659DG!#657DIO1SD!#H|%DJ!#65&DK!x_5Bt!sT&!+we$QDL!#65'!$j9,!#65$!sO%!#I=%DN!#659!sL%OO2SDP!sO$O!#I0D\!#5MlOVSDQp!#cP0DRO1SDS!uM%!#I3?]!tYmOVSDUp!%oP'!tW%!xi$W!#6x%!#vb%DX!#6xMDG!#6x%YQ19Q!x@%!wp+!w7+2HQDJQDL!sj%Q!z?,]Q!yb+!st$!v'4D!#Hj$D!'wl$QDZ!#6xMDG!#6x4!x|%[O2SD\!y@1l!sB&!+Ly$QD]!#6x'^Q!#5'+[!#6x/]O2SD_O!#6xFDG!#6x+\!t/$[!#6x%`O2SDa!sV7!#6x&!+2B&!#6x,!tz%bO2SDc!sJ$!ts/bQ!tc3o!vB?!#6x8[O2QD`!wt%Dc!u$$b!#6x>DG!#6x-DG!#6x4!'w2$!uo$!#6x1DHQC!~W%!#6x&YQCu!s7-O2!s$7!x/1d!v3&!#MY%DdQ2B!s9$O!#Ej;!sD%!#6Q:!sD'!#6Q5!sA&!#6Q:!tW%e!#6Q'f!#6Q+DR!#6::e!#6:8RO1SD!'-@$QDg!#6:'h!wy5Bt!sT&!'_L$QDi!#6:'!%PV,!#6:%!sO$!&mx$QDk!#6:6DSO2SDl!sG$S!#62;D!#:M%SDm!sa,!#4w4^!#4ylOVSDnp!%r{,O1SDoO1SDp!#4w%!/&x$QDq!#4wNe!#4w%rQ19Q!v}%!vU+!u|+2HQDgQDi!z>-!#4w'R!#4w-!v'4D!/$;$D!-vc$QDs!#4wNe!#4w5!x/$tO2SD!,wH/QBl!sB&!-gx$QDv!#4w'wQ!#3&+t!#4w/vO2SDxO!#4wGe!#4w+u!t/$t!#4w%yO2SDz!sV7!#4w&zQ1!#4w3!tz${O2SD|!sJ$!ts/{Q!tc3o!vB?!#4w8tO2QDy!wt%D|!u$${!#4w?e!#4w/e!#4w4!/\y$!uo$!#4w2fQC!}<%!#4w&rQCu!s7-O!#4s3!}+2!#TS-!#>w$!#{P4D}O1SD!-:m$QD~Q2BQ!s9$E0O!#5l6!sA$1!sT%E1Q!sL1!#5g1}!#5g?}!#5g<}!#5g@!tR$2!#5g&E3!#5g+!ud,U!uX%2!#@31E4!#609E2!#607E4O1SE!&<:$QE5!#60&E!+rI-!#60+!sT%!&-}$QE7!#60&E!%FR,!#60$!sO%!#QT%E9!#ED9!sL%:O2SE;!sO$:!#TSD!#4|$a!uo%!#5'+!#6V%E<!t/,!#TP7_!#6[lOVSE=!tO%!t[$!&&b$!#TP%E>!#6]$E!%Z4$QE?!#6]ME2!#6]$E@Q19Q!wR%!w&+!vI+2HQE5QE7!{~-!#6]&!xt+!st$!v24E!%YY$E!%OD$QEA!#6]ME2!#6]4!x6%BO2SE!&Gp/QBl!sB&!%9J$QED!#6]&EEQ!#4h'EB!#6]-EDO2SEFO!#6]FE2!#6]'EC!t/$B!#6]$EGO2SEH!sV7!#6]%EHQ!{E2j!tz&IO2SEJ!sJ$!ts/IQ!tc3o!vB?!#6]7EBO2QE!2fC%EJ!u$$I!#6]>E2!#6]-E2!#6]3!sx$!uo&!#6]1E3QC!}i%!s:&E@QCu!s7-O2!s$9!2~_%!#5i'VO1SE!%Q\$QEKQ2B!#@V'!uX'!#55,Dp!#5i=o!#5i<o!#5i@oO1SEL!#5i'M!#5i2!}@%!}9,SEN!#5_:L!#5_8NO1SE!%>?$QEO!#5_'P!x45Bt!sT&!,nX$QEQ!#5_'!&-K,!#5_%!sO$!+z^$QES!#5_:!sL$TO2SEU!sO$T!#S}D`!#4zlOVSEVp!&&_,O1SEWO1SEX!uM%Y!t|,!#F+4!tYnOVSEZp!&+='!tW%[O1SE\!#6M%!#Q#%E]!#6MNL!#6M%^Q19Q!x@%!wp+!w7+2HQEOQEQ!sj%Q1!#6M-N!#6M-!v'4E!+8J$E!+,A$QE_!#6MNL!#6M5!x|$`O2SEa!y@1l!sB&!#pR%Eb!#6M'!0f@$!#4X$`!#6M/bO2SEdO!#6MGL!#6M+a!t/$`!#6M%eO2SEf!sV7!#6M&!-te&!#6M-!tz$gO2SEh!sJ$!ts/gQ!tc3o!vB?!#6M8`O2QEe!wt%Eh!u$$g!#6M?L!#6M/L!#6M4!$Nj%E`!#6M4MQC!~W%!#6M&^QCu!s7-O!#6G3O!#Dg9EN!#Dg>!sD'!#5|5!sA&!#5|:!w7%i!#5|'j!#5|+EW!#5e:i!#5e8!~]$!#RQ%Ek!#5e'l!wL5Bt!sT&!'rR$QEm!#5e'!$}\,!#5e%!sO$!'%B$QEo!#5e6EXO2SEp!sG$X!#5];E[!#Cx&q!sa,!#4J4b!#4LlOVSErp!&/;,O1SEsO1SEt!#4J%!/>_$QEu!#4JNi!#4J%vQ19Q!v}%!vU+!u|+2HQEkQEm!yk-!#4J'W!#4J-!v'4E!/;k$E!#zC%Ew!#4JNi!#4J5!x/$xO2SEy!w}0Bl!sB&!-{9$QEz!#4J'{Q!~U,x!#4J/zO2SE|!#4JHi!#4J+y!t/$x!#4J%}O2SE~!sV7!#4J&!,Hj%!#4J/WO1SF0O2SF1!sJ$!ts-F0Q!tc3o!vB?!#4J8xO2QE}!wt%F1Q1:QF0!#4J?i!#4J/i!#4J4!$S}%Ex!#4J4jQC!}<%!#4J&vQCu!s7-O!#4H;!x'%!#SN,!#>H$c!#LB$!#>O,F2O1SF!&sB$QF3Q2BQ!s9%4!su5d!sA&!#Pf%F5Q!sL1!#5e0F2!#5e>!sD'!#5e5!sA&!#5e:!tR%6!#5e&F7!#5e+!ud,Z!uX%2!#?\1F8!#6-9F6!#6-7F8O1SF!#RO%F9!#6-&F:Q1!#6-5!sT%!#{g%F;!#6-&F!&Xf,!#6-$!sO%!&qq$QF=!#Dm9!sL%>O2SF?!sO$>!#SND!#4z$e!uo%!#5%+!#6T%F@!t/,!#SN7c!#6YlOVSFA!tO%!t[$!&>x$!#SN%FB!#6[$F!&O<$QFC!#6[MF6!#6[$FDQ19Q!wR%!w&+!vI+2HQF9QF;O!#6[4!xt+!st$!v24F!%e9$F!#z\%FE!#6[MF6!#6[4!x6%FO2SFG!xR1l!sB&!-3?$QFH!#6[&FIQ!#4f+F!#6[-FHO2SFJO!#6[FF6!#6['FG!t/$F!#6[$FKO2SFL!sV7!#6[%F!%e=&!#6[,!tz%MO2SFN!sJ$!ts/MQ!tc3o!vB?!#6[7FFO2QF!2v@%FN!u$$M!#6[>F6!#6[-F6!#6[3F!$#=%FF!#6[3F7QC!}i%!s:&FDQCu!s7-O2!s$9f!uA-!#4b$E\!#C}=[!#C}<[!#C}@sO1SFO!#5>'P!#5>2!|m%!|f,SFQ!#54:O!#548QO1SF!,RK$QFR!#54'S!wa5Bt!sT&!2wV%FT!#54'!'C5,!#54%!sO$!,5L$QFV!#54:!sL$WO2SFX!sO$W!#R{Dd!#4OlOVSFYp!&>L,O1SFZO1SF[!uM%\!t|,!#EW4e!tYmOVSF]p!&@&'!tW%^O1SF_!#5z%!#L'%F`!#5zNO!#5z%a!{R$!x@$!wp+!w7+2HQFRQF!'ND%Q1!#5z-Q!#5z-!v'4F!12K$F!#Qi%Fb!#5zNO!#5z5!x|$cO2SFd!y@1l!sB&!+r#$QFe!#5z'fQ!#4,+c!#5z/eO2SFg!#5zHO!#5z+d!t/$c!#5z%!s'$i!sV7!#5z&!&Lj%!#5z/!tz$jO2SFk!sJ$!ts/jQ!tc3o!vB?!#5z8cO2QFh!#5z%k!u$$j!#5z?O!#5z/O!#5z4!+D|$!uo$!#5z2PQC!~W%!#5z&aQCu!s7-O!#5t3Q1!#4t0!v/%l!#4t'm!#4t+FZ!#4]:l!#4]8!}U$!'Xa$QFn!#4]'o!vD5Bt!sT&!01`$QFp!#4]'q!s}-!#4]$!sO$!/zl$QFr!#4]6F[O2SFs!sG$[!#4U;F!3_m%SFt!sa,!#3B4f!#3DlOVSFup!&>z,O1SFvO1SFw!#3B%!#J{%Fx!#3BNl!#3B%y!xr$!v}$!vU+!u|+2HQFnQFpO!#3B5Z!#3B-!v'4F!/WE$F!#Pa%Fz!#3BNl!#3B5!x/${O2SF!+a6/QBl!sB&!$K4%F}!#3B'~Q!}M,{!#3B/}O2SG0!#3BHl!#3B+|!t/${!#3B$G1O2SG!sV8!#3B%G!}7+!#3B,ZO1SG3O2SG4!sz$!ts-G3Q!tc3o!vB?!#3B8{O2QG1!wt%G4Q1:QG3!#3B?l!#3B/l!#3B4!/Hf$!uo$!#3B2mQC!}<%!#3B&yQCu!s7-O!#3@6!x%+!#Qq,!#=>$g!#Je$!#=E,G5O1SG!$yr%G6Q2BQ!s9%7!su5d!sA&!&yI$QG8Q!sL1!uW$!#Qq'G5!#Qq>!sD'!#CY5!sA&!#CY:!tR%9!#5c&G:!#5c+!ud,]!uX%2!#>R1G;!#6+9G9!#6+7G;O1SG!$Hx%G<!#6+&G!$MC-!#6++!sT%!$MH%G>!#6+&G!%aT,!#6+$!sO%!&Ni$QG@!#Cc9!sL%AO2SGB!sO$A!#QqD!#4x$i!uo%!#5#+!#6R%GC!t/,!#Qq7g!#6WlOVSGD!tO%!t[$!&N]$!#Qq%GE!#6Y$G!#Jy%GF!#6YMG9!#6Y$GGQ19Q!wR%!w&+!vI+2HQG<QG>O!#6Y4!xt+!st$!v24G!%{g$G!#P_%GH!#6YMG9!#6Y4!x6%IO2SG!/s0/QBl!sB&!#y7%GK!#6Y&GLQ!#4d+I!#6Y-GKO2SGMO!#6YFG9!#6Y'GJ!t/$I!#6Y%NO2SGO!sV7!#6Y&!/<c%!#6Y-!tz%PO2SGQ!sJ$!ts/PQ!tc3o!vB?!#6Y7GIO2QG!3H1%GQ!u$$P!#6Y>G9!#6Y-G9!#6Y3!sx$!uo&!#6Y1G:QC!}i%!s:&GGQCu!s7-O2!s$9f0!#4=/F^O1!ye+!#Bt'v!#3n916!sB$SGR!#3v7!}B%!|F%!|?,SGSO1SG!#PD%GT!#45'U!vb5BtQ!sT%!#PI%GV!#45'!&9u,!#45%!sO$!$N+%GX!#45:!sL$YO2SGZ!sO$Y!#PrDh!#3PlOVSG[p!&O;,O1SG\O1SG]!uM%^!t|,!#DV4i!tYmOVSG_p!&Pq'!tW%`O1SGa!#4{%!#O-%Gb!#4{NR!#4{%c!zS$!x@$!wp+!w7+2HQGTQG!3MI-!#4{'S!#4{-!v'4G!+jE$G!$KS%Gd!#4{NR!#4{5!x|$eO2SG!0Kg/QBl!sB&!$JA%Gg!#4{'hQ!#3-+e!#4{/gO2SGi!#4{HR!#4{+f!t/$e!#4{%jO2SGk!sV7!#4{&!$rw5!tz%lO2SGm!sJ$!ts/lQ!tc3o!vB?!#4{8eO2QG!$rG%Gm!u$$l!#4{?R!#4{/R!#4{4!#Tl%Ge!#4{3!#4?'G!$Is'C!~g%!#53&cQCu!s7-O!#5'1!uG,16!v:&n!#AH8!}1$!#zD%Go!#49'p!ux5Bt!sT&!$Lu%Gq!#49'!-z#,!#49%!sO$!$KZ%Gs!#496G]O2SGt!sG$]!#41;G!40F%SGu!sa,!~v5j!~xmOVSGvp!&Q8,O1SGwO1SGx!~v&!$tF%Gy!~vOn!~v&z!yV$!v}$!vU+!u|+2HQGoQGqO!~v6\!~v/!v'4G!/vw$G!#KB%G{!~vOn!~v6!x/$|O2SG!-a</!~v$!sB$!$JE%G~!~v'H0Q!}%,|!~v0~O2SH1!~vIn!~v,}!t/$|!~v%H!t2$3!sV7!~v&H!u9'!~v/\O1SH4O2SH5!sJ$!ts-H4Q!tc3o!vB?!~v9|O2QH!wt&H5Q1:QH4!~v@n!~v0n!~v5!0SI$!uo$!~v<n!~v/\!~v,z!~v$\!~v9!x71!#P\,!#=$$k!#IP$!#=/,H6O1SH!$L3%H7Q2BQ!s9%8!su5d!sA&!#xg%H9Q!sL1!ue$!#P\'H6!#P\>!sD'!#P\5!sA&!#P\:!tR%:!#P\&H;!sD'!#P\,!#>5$l!ud%!#><,H<!#Cl9H:!#6:7H<O1SH!#zP%H=!#6:&H!,oJ-!#6:+!sT%!$LR%H?!#6:&H!':e,!#6:$!sO%!$K7%HA!#CM9!sL%BO2SHC!sO$B!#P\D!#5-$m!uo%!#55+!#6`%HD!t/,!#P\7k!#6elOVSHE!tO%2p!&a%'!#P\%HF!#6g$H!%=,%HG!#6gMH:!#6g$HHQ19Q!wR%!w&+!vI+2HQH=QH?O!#6g4!xt+!st$!v24H!//7$H!#KP%HI!#6gMH:!#6g4!x6%JO2SHK!xR1l!sB&!$t`%HL!#6g'MQ!#4r+J!#6g-HLO2SHNO!#6gFH:!#6g'HK!t/$J!#6g%OO2SHP!sV7!#6g&!-'R&!#6g,!tz%QO2SHR!sJ$!ts/QQ!tc3o!vB?!#6g7HJO2QHO!wt%HR!u$$Q!#6g>H:!#6g-H:!#6g3H!$y0%HJ!#6g3H;QC!}i%!s:&HHQCu!s7-O2!s$9!#P\%!#BV$`O1!#BS8wO1SH!$LX%HS!#3?%!ui5Bt!sQ&!#P9%H!#yW&!sw-!#BM$!sL$!-9[$QHU!#O`:!sL$!#PW%HV!#36A!}V$!}O-SHWO1SH!4$T-!#Bi7l!#3-lOVSHYp!&bw,O1SHZO1!~}&!$rV%H[!~}N16!u}&\!#3,%]!wc3!u]%!%BR%H^!wc?!sQ%!$L:%H_!wc41;QH!#T=%HX!{o$^QH!}z$O!#3z1!$@$-!wS1HZO1SH`!w<Cm!w>mOVSHap!&]/,O1SHb!%cj%H!#uo%Hc!#5NN\!#5N5!vZ$dO2SH!-rT/QBl!sB&!,%C$QHf!#5N'gQ!#3Y+d!#5N/fO2SHhO!#5NG\!#5N+e!t/$d!#5N%iO2SHj!sV7!#5N&j!xr3j!tz&kO2SHl!sJ$!ts/kQ!tc3o!vB?!#5N8dO2QHi!xm%Hl!u$$k!#5N?\!#5N/\!#5N4!#V;%Hd!#E7<H\!#E7,H!$Ad+H]QCu!s7-O!#5T/!uE,16!v8&m!|v&!$LN-!|v%!{?$!#Q0%Ho!|v@!sQ$!#zU%Hp!|v8!$+?%H`!w?$oQH!#w'6HZ!|v=b!#A=$!sy,!|s5n!|umOVSHqp!&g%'!|s%r!|s'!#S?%H!$wsNHm!|s6!vW$tO2SH!$ws3!sB%!$ws%H!$ws'H!$u~,H!$ws/HvO2SH!$wsHHm!|s,u!t/$!$ws%HyO2SHz!sV7!|s'!$ws5!tz%{O2SH|!sJ$!ts/{QH!$wsJHm!|s;tO2QH!$ws%H|!u$$!$ws?Hm!|s0m!|s5!$ws%Ht!|s>m!|s/!#xd+Hn!|s$!#xd7!x51!#O&,HY!#=A$2!#;w2}O1SH!#T\%H~Q2BQ!s9$I!$w{7!sA%1!sT%I1QI!$w{=H!$w{?H!$w{<H!$w{@!tR%!$w{'I!#kO,!ud,a!uX%2!#:G1I!$w{:I!$w{8I4O1SI!$N;%I!$w{'I!$w{8!sT%!#Rn%I!$w{'I!$w{3!sO%!#Ri%I!$w{:!sL%:O2SI;!sO$!$w{E!#3<$1!uo%!#3C+!#O&%I!$w{Bo!#4slOVSI=!tO%!t[$!&Y[&O1O1SI!$w{%I!#RO%I!$w{NI!$w{%I@Q19Q!wR%!w&+!vI+2HQI5QI!$w{6I!$w{-!v25I!$w{$I!#Sj%I!$w{NI!$w{5!x6%BO2SI!$w{3!sB%!$w{%I!$w{'I!$v-,I!$w{/IDO2SI!$w{HI!$w{+IC!t/$!$w{%IGO2SIH!sV7!#6e%I!$w{5!tz%IO2SIJ!sJ$!ts/IQI!$w{JI!$w{:IBO2QI!$w{%IJ!u$$!$w{?I!$w{/I!$w{4I!$w{%I!$w{4I3QC!}i%!s:&I@QCu!s7-O2!s$9!#O&-HbO1!zK$!uC,!#@M%rO1SI!#~$%IK!#@M?!sQ$!#Tu%IL!#@M6Bv!sL&!&SO$QIM!w:$KQI!%Er6Hr!#@U;!~J%!}N%!}G,SIN!#@lDp!~{mOVSIOp!&eT'!tQ%P!#@l%I!$xZ%IQ!},N16!v?&!#tr5INO1SISO2SI!/N8/!}5$!sB$!#Rx%IU!}5+V!{@-S!}50UO2SIW!}5I!#tr+IT!t/$S!}5&XO2SIY!sV7!}5'Y!y>3j!tz&ZO2SI[!sJ$!ts/ZQ!tc3!}5=!#tr:ISO2QIX!}5&[!u$$Z!}5@!#tr/I!#tr4I!#Wk%IS!#@t<I!#tr-I!$rs+!s{,[O3!}P$N!#A#;!xr'!vA%!#P]5IPO1SI]O2SI!'4T/!xr$!sB$!#TU%I!$yi&SI`!v}-]!xr0_O2SIa!xrI!#P]+I^!t/$]!xr&bO2SIc!sV7!xr'cQ!xr5!tz$dO2SIe!sJ$!ts/dQ!tc3!xr=!#P]:I]O2QIb!xr&e!u$$d!xr@!#P]/I!#P]4I!%#O%I]!xr>!#P]-IP!xr3\!xr,P!xr5!x>1!#Fq,!#3j$3!#?e$!#3q-fO1SI!$$G%IgQ2BQ!s9%h!su5d!sA&!%Kb%IiQ!sL1!to$!#Fq'If!#Fq>!sD'!#Fq5!sA&!#Fq:!tR%j!#Fq'k!sD'C!#CD/q!#7KlOVSIl!vQ%!v]$6!vb$!v]%m!#Gj:j!#Gj8mO1SI!$PR%I!$PR'I!$PR8!sT%!#T{%I!$PR'I!$PR3!sO%!$PR%Ir!#Gj:!sL$sO2SIt!sO$s!#GjD3a!0#O$!vjiOVSIu!v\%!vh$7!vm$!#Hc-v!u$,!#Hc7s!t]mOVSIw!tO%!t[$8!t`$!#Hc&!$$P%I!$$P%I!$$PNIj!#Hc%zQ19Q!xK%!w{+!wB+2HQInQI!#Ys6!ym+!st$!v24I!$$P$I!$$P%I!$$PNIj!#8`5!y/$|O2SI!$$P3!sB%!#Rr%I!$$P'J!#~[,I!$$P/I~O2SJ1O!#8`Gj!#8`+}!t/$!$$P%J!t2$!|d8!#8`%J!u9'!#8`-mO1SJ4O2SJ5!sJ$!ts-J4Q!tc3o!vB?!#8`8|O2QJ!wt&J5Q1:QJ!$$P?Ij!#8`/j!#8`4!$$P%I!$$P4IkQC!~b%!s:&IzQCu!s7-!u5'!s$3!#Hc-!#Fc%l!#4f0O1!xs5!sP&u!}N1SJ6O1SJ7!#3T2lQ!s?%!$R/%J8!y/&!w7-7!y+/J!$$o%!y%D16!t$&!$HP+!tq3w!}d1SJ:O1SJ!${>%J;!yX&<O2SJ=!t,3J!$Hw+J=!yX5!sq%>O2SJ?!ug4!sB$!$Q1%J@!ug5>!ug0@!ug3!z,<J!$IL:!uJ$J<!z,&?!tF$>!z,?J!$IL/J!$IL4!vD/!#?g:J9!#?g,J:!#?g1J9!#?g'!sB,!z:,!x71!vP$A!x7;3aft!#7wlOVSJBp!+EO&8!y0%CO1SJ!#VP%JD!y0&EO2SJF!wL4A!y0,F!y06!sq$GO2SJH!y04!sB$!$$u%JI!y05G!y00I!y0MA!y0;DO2QJ!56Q%JH!tF$G!y0@A!y00A!y05!vD-!y0<A!y0/C!y03A!y0,C!y03!vQ1!#Eo,!wz%7!#<q$!x%/JO1SJ!#V3%JKQ2BQ!s9%L!su5d!sA&!#Uh%JMQ!sL1!tm$!#Eo'JJ!#Eo>!sD'!#Eo5!sA&!#Eo:!tR%!%Hc&SJO!sD'!#Eo0u!{[mOVSJP!vQ%!v]$:!vb$!v]%!$|z:JN!#Eo7JQO1SJ!$|z%J!$|z'J!$|z8!sT%!$&I%J!$|z'J!$|z3!sO%!$%~%J!$|z:!sL%WO2SJX!sO$W!#EoGv!vjmOVSJY!v\%!vh$;!vm$!#Eo,JZ!u$,!#Eo7w!t]mOVSJ[!tO%!t[$<!t`$!#Eo%J!%Q&%J!#PY%J!%Q&NJN!#Eo$J^Q19Q!xK%!w{+!wB+2HQJRQJ!$},6J!$},-!v25J!%Q&$J!#V?%J!%Q&NJN!#?z4!y/%`O2SJ!%Q&3!sB%!$V7%J!%Q&'J!%O5,J!%Q&/JbO2SJ!%Q&HJN!#:S'Ja!t/$!%Q&%JeO2SJf!sV7!#93&!%Q&5!tz%gO2SJh!sJ$!ts/gQJ!%Q&JJN!#8^:`O2QJ!%Q&%Jh!u$$!%Q&?JN!#8^/N!#8^4!#~d%J!%Q&4JOQC!~b%!s:&J^QCu!s7-!u5'!s$3!#Eo4!#4m$!#4f+O1!#>k:!}U%!}N,SJiO1SJ!,ox$QJj!x9&!vP316Q!sO%k!wg+!t&6[!|u1SJlO1SJ!%PH%Jm!xi&n!v>,!xI-!sQ$oO2SJ!$Tw-!za%!sB$!$Tr%Jq!#>V4o!z^0qO!#>VKk!xv;mO2Q!tw'Jp!tF$o!xv@k!xv0k!xv5!u|-!#>V;k!#>V-l!#>V2k!#>V+l!#>V7!wp+!vN$r!wp>3afx!#6ilOVSJsp!+K0&<!xi%tO1SJ!%S;%Ju!xi&v!xi8!sQ$wO2SJx!xi4!sB$!#V;%Jy!xi5w!xi0y!xiMr!xi;uO2Q!tw'Jx!tF$w!xi@r!xi0r!xi5!u|-!xi<r!xi/t!xi3r!xi,t!xi1!vO1!#D?-!wX$;!#;A$!w_/zO1SJ!#XA%J{Q2BQ!s9%|O!#D?6!sA$!%&W%J}Q!sL1!tk$!#D?+z!#D??z!#D?<z!#D?@!tR$~!#D?&K!$od'!#D?0y!{9mOVSK!+EY$!v]%>!vb$!v]$K2!#D?:~!#D?7K2O1SK!x~$:QK3!#D?&K!0\p-!#D?+!sT%!$+J%K5!#D?&K!$+J,!#D?$!sO%!$+E%K7!#D?9!sL%8O2SK!s<$K8!#D?Gz!vjmOVSK:!v\%!vh$?!vm$!#D?,K;!u$,!#D?7{!t]mOVSK<!tO%!t[$@!t`$!#D?%K=!#D?$K!%%t%K>!#D?N~!#D?$K?Q19Q!xK%!w{+!wB+2HQK3QK5O2!{M2]Q!ym+Q10Q!v25K!+[E$K!#Y+%K@!#D?N~!#D?4!y/%AO2SKB!yK1l!sB&!%T@%KC!#D?&KDQ!#6t'KA!#6t-KCO2SKEO!#D?G~!#@#'KB!t/$A!#8i$KFO2SKG!sV7!#:d%K!-rs&!#91,!tz%HO2SKI!sJ$!ts/HQ!tc3o!vB?!#8\7KAO2QKF!wt%KI!u$$H!#8\?~!#8\/~!#8\3K!$1y%KA!#8\3K0QC!~b%!s:&K?QCu!s7-!u5'!s$3!#D?4!#4m$!#4f+O1!#>L=!}X%!}Q,SKJO1SK!#V3%KK!x<&!wE6!sN$L!#4#2l!s?&!#VF%KM!#=M3KL!yW0!1BC%!woF16!t&&!#I8:!uK,<!~A1SKOO1SK!010$QKP!uK=!sN$!$+`%K!$ZN?K!#It/K!#It4!t=/!#>9:KN!#>9,KO!#>91KN!#>9'!sB,!t_%!v41!u+$R!v4C3af|!#6QlOVSKSp!+Xg&@!w,%TO1SK!$-}%KU!w,=!sN$!#Wy%KV!w,@!$+B/K!$+B4!t=/!w,<!$+B-KT!w,3!$+B+!sB,O!#B>>!uo%?!#9@$!uv/WO1SK!$Y:%KXQ2BQ!s9%Y!su5d!sA&!&TA%KZQ!sL1!ti$!#B>'KW!#B>>!sD'!#B>5!sA&!#B>:!tR%[!#B>'\!sD'!#B>0}!yPmOVSK]!vQ%!v]$B!vb$!v]%^!#B>9K[!#B>8^O1SK!#Xw%K_!#B>'!+;e-!#B>,!sT$!/cR$QKa!#B>'!-^h,!#B>%!sO$!$\$%Kc!#B>:!sL$dO2SKe!sO$d!#B>G~!vjmOVSKf!v\%!vh$C!vm$!#B>-g!u$,!#B>6p!0+R&!t`iOVSKh!tR%!t^$D!tc$!#BA&i!#BA%!#Vl%Kj!#BAMK[!#BA%kQ19Q!xN%!w~+!wE+2HQK_QKaO2O!#BA3^!#BA-!v54K!-DR$K!-:#$QKl!#BAMK[!#BA5!y2$mO2SK!+$=/QBl!sB&!$\7%Ko!#BA'pQ!#;h+m!#;h/oO2SKqO!#BAFK[!#BA+n!t/$!#Yo%KrO2SKs!sV7!#BA&!,dX&!#7N-!tz$tO2SKu!sJ$!ts/tQ!tc3o!vB?!#BA8mO2QK!6-Q%Ku!u$$t!#8]?[!#8]/[!#8]4!#Yb%K!#Yb4K\QC!~e%!s:&KkQCu!s7-!u5'!s$3!#BA5]!#4i0O1!#?yCf!}Y1SKvO1SK!&'D%Kw!#;r<!sN$!%Zc%Kx!v;?16!sT&y!vC0y!vC4!td,h!}_1SKzO1SK!#Ux%K{!#<A=y!#<A-z!#<A2y!#<A+z!#<A2!t~0!t>$|!t~0|!t~=!#4b$A!#4goOVSK}p!+IR&D!u}%~O1SL!'#Z%L0!u}>|!u}/~!u}3|!u},!sB+O!#?>=!tV$C!#6=$!t]-L1O1SL!#Gl%L2Q2BQ!s9%!#=j+!su+d!sA&!,oQ$QL4Q!sL1!tg$!#?>'L1!#?>>!sD'!#?>5!sA&!#?>:!tR%5!#?>&L6!sD'C!#9w2B!x@sOVSL7!vZ%!vf$F!vk$!vf%!&+&:L5!#?G7L8O1SL!$^V%L!&+&'L!&+&8!sT%!$+L%L!&+&'L!&+&3!sO%!%0X%L!&+&:!sL%>O2SL?!sO$!&+&E!vq%C!vvvOVSL@!vh%!vt$G!vy$!#?S,LA!u4,!#?S:D!tlyOVSLB!t^%!tj$H!to$!#?_%LC!#?_$L!$&{%LD!#?_ML5!#?_$LEQ19Q!xf%!x>+!w]+2HQL9QL!&,>6L!&,>-!vA5LCf1O3SL!%\7%LF!#?_ML5!#?_4!yJ%GO2SL!$003!sB%!$00%L!$00&SLJQ!#=j'L!$03/LIO2SLKO!#?_FL5!#?_'LH!t/$G!#?_$LLO2SLM!sV7!#?_%L!1/u&!#;;,!tz%NO2SLO!sJ$!ts/NQ!tc3o!vB?!#=-7LGO2QL!#Wd%LO!u$$N!#<J>L5!#:B-L5!#:B3L!%7e%LG!#8|3L6QC!~}%!s:&LEQCu!s7-O2!s$9f0!#;s/!|\%!#53$!#5++O1SLP!tk0P!#</<!}z%!}s,SLQO1SL!$-3%LR!#;0<16Q!sR%S!#;8,!s{&B!}+1SL!#Si2LS!#;O'!sB,O!#9+4TO1SLU!t/4!#3D$E!#3I{OVSLVp!+P{&H!u:%W!u:3U!u:,!sB-!#=a9!sv%G!#4?$!s}/XO1SL!'NP%LYQ2BQ!s9%ZO!#=a6!sA$!%2X%L[Q!sL1!#=a1X!#=a?X!#=a<X!#=a@!tR$!$X`&SL]!sD'!#=a3F!wl~`OVSL^!vf%!vr$J!vw$!vr%_!#=m:\!#=m8_O1SL!$&{%L`!#=m'!$/F-!#=m,!sT$!$/K%Lb!#=m'!'PI,!#=m%!sO$!%-+%Ld!#=m:!sL$eO2SLf!sO$e!#=mJG!w&~fbfaOVSLg!vt%!w$$K!w,$!#=y-h!u@,!#=y:H!tx~!tx&OVSLi!tj%!tv$L!t{$!xx%jO1SLk!#>0%!#T}%Ll!#>0N!%;p%LmQ19Q!y%%!xY+!wx+2HQL`QLb!sj%Q1!#>0-_!#>0-!vP4L!3IB$L!$\n%Ln!#>0N!$gp5!ye%oO2SL!$/b3!sB%!$/b%L!$/b&SLrQ!#<;+!$/e/LqO2SLsO!#>0G!$gp+Lp!t/$o!#>0%tO2SLu!sV7!#>0&!%Zn'!#>0,!tz$vO2SLw!sJ$!ts/vQ!tc3o!vB?!#>08oO2QLt!wt%Lw!u$$v!#>0?!$gp/L!$gp4L!#Zc%Lo!#>04]QC!#3@$!s:&LmQCu!s7-O2!s$9!%qU1!#<N%^!#5G0O1!#<q4g!}h1SLx!#:]116QLxO1!#:b'!s^&i!|P1!s[,n!ya-bQ!|g%!$0Z%LyQ2B!s9&!2Nc+!#:U-!sA$!#VD%L{Q!sL%SL!&0j'!#9w,Lk!#:S=j!#:S<j!#:S/SL!/}L'!#:V'!tS$!$+i'M0!#:V;I!#4g~!#4g'OV!w+%2p+02M!w=$!wp$M1!#:\/SM2!{4-!$,/8M1O1SM!$,/%M!$,/'M!$,/8!sT%!$,/%M!$,/'M!$,/3!sO%!$,/%M!$,/:!sL%8O2SM!s<$M8!#:_JJ!w3~!w30!w1%L!w1%N!w6$!w1%:!#:h%M!$,PAp!/z=0!u%~!u%%!u#%M!u#%O!u+$!u#%<O1SM!$,t%M!$,t%M!$,tDSM?!y[1[O3SM@Q19Q!y;%!xk+!x2+2HQM3QM!$,w6!z`+Q10Q!vY5M!$,w$M!$$k%M!%3fDSMB!tm1`O3SM!&-I&!#:w$!y}%DO2SM!2Gj/QBl!sB&!#S;%M!#S;&SMGQ!#9&'MD!#:w-MFO2SMHO!#:w<SMI!ta1iO3SMJ!vA$E!t5$!$]Q%MKO2SM!&XG%SMM!s\1lO3SMN!s\$!&XM5!u-%OO2SMP!sJ$!u#/OQ!to3!#;'1SMQ!t;1pO3SM!'#?,!ud+DO2QM!&XS%MP!u4$O!#;11SM!,3_&!sv,!#;4,!$-:&SM!'Or,M!#Y9%M!$]60SMU!t7$0QC!#3s$!s='VQM@QCu!s:0WO2SMXO2SMYO2SMZO2SM[O2SM\O2SM]O2SM^O2SM_O2SM`O2SMaO2f]Q1nQL|QMafY!s1$}QM`fUQ1nQM2QM_fQ!s1$?QM^fM!s1$BQM]fI!s1$IQM\QMCg02A9SMb!+^s$1IQ1!#8`%g02AUSMcQ!s%4g02B2SMdf0QCqO2Q!s0%!2$p$Mdf0g02BOSMe!s7+QC`!s2-i!s2-l!s2-p!sg/CcSMf!s7$18O3i3R6f!+0C+RSMgfaQC`f0O!#dq&!tw7QMdQC`!ts'!s1$!tt'QC`Q!tp+!s@$`!s3/i!s3/l!s3/p!sg/!tp,QMb!~u$AQ14Q14p-0f0Q47g02E9SMhi3S1bn0113S00020000i3T!+:Z$3Tg02EVQ18f0O6SMiQMhg02F2SMj!~Z1<O1SMkO2SMl!~Z4!sB$!#rD%Mm!~Z+n!|Y-k!~Z0mO2SMo!~Z8f0O!,$p$8pB213Pi3U1E!ty$!yr%MQM[QMJQ!yL-!wW%i!wWGi!wW,i!wW/i!wW/i!wW/i!wW/i!wW/i!wW/i!wW1iQMhQ!va%Ml!v5$k!#4Z%pO2SMq!u\3!uW-QQMZQMN!uW5l!uWGl!uW,l!uW/l!uW/l!uW/l!uW/l!uW/l!uW/l!uW=q!#6U5!y%$rO2SMs!sJ$!xz/rQ!xj3!#6U'!v6>SQMYQMR!v65p!v6Gp!v6,p!v6/p!v6/p!v6/p!v6/p!v6/p!v6/p!v6<!#8P1kO2QMp!#8P%s!y&$r!up+!un>UQMXQMT!#bU/!#:T$t!#8n-MtQCr!#Q@'!#b?$M:O1SM!$Qf%M!$Qf&!#|&-!sH%v!so%!vx+KQMgfcQCq!vxGq!vx,q!vx/q!vx/q!vx/q!vx/q!vx/q!vx/q!vx=!uW'!#DN1!,=W$p!#DX~!#DX1!#DT$O!#DT$Qp+02P!#g#%M!$#-%Mw!w=+!xQ'SMx!xT/f0!+K}'Mv!x3%!wP4r!wPGr!wP,r!wP/r!wP/r!wP/r!wP/r!wP/r!wP/r!wP1!u44n200100001021100!+BG$pB!,9/&MVQMW!+~Q%!s$8i3V3A!+h#$3Vi3W3A!+g=$3W!+CB&1!+CB$1!+CB+!t,%i3X3A!+h3$3X!sSEY3A!+gj$3Y!sSEZ2A9!sR$Z!sRE[2A8!sR$[!sRE\2A7!sR$\!sRE]2A6!sR$]!sRE^2A5!sR$^!sRE_2A4!sR$_!sRE`2A!wa%`!sREa2A!x$%a!sREb2A!x#%b!sR=!#?R0!#l<,!+Ec$Z!}0$!+Ej-MyO1SM!&bd%MzQ2BQ!s9%!5Pw+!su+d!sA&!%34%M|Q!sL1!#X--y!sR$!#Xg<!sD'!#Xg5!sA&!#l<:!tR%}!#Xd'~!sD'CQC!&Nu:M}!#W+7CvO1SN!$/K%N0!#W+&N1!#:-4Bt!sT&2!sT&2!#W+&N!s}/MQBp!sO&!$-=%N4!#W+9!sL%5O2SN6!sO$5!#W+8D!#[e$N7!sd,!#UG'D5O1SN!+-p%N!$'m%N!+-pNM}!#Sa$N:Q19Q!up%!uH+!tg+2HQN0QN!sj&Q!wX,]!w:,Q10Q!ts5N!+-p$N!$,'%N!+-pNM}!#gT4!vT%<O2SN!+-p4!sB$!#Vb%N!+-p'N!++{,N!+-p/N>O2SN!+-pHM}!#gT'N=!t/$!+-p%NAO2SNB!sV7!#gT%N!+-p6!tz$CO2SND!sJ$!ts/CQN!+-pJM}!#gT9N<O2QN!+-p%ND!u$$!+-p?M}!#AV/}!#gT3N!&dv%N!+-p4M~QC!|/%!s:&N!+-p$v!#gTBeQ1P!~0$!#Mu$!#;k$Qi3c9f!+aV-3ci3d!s9%!+ZO'di3e:f!+aT/3ei3f5f!+aS&3fi3g6f!+aR'3gi3h6f!+aQ'3hi3i7f!+aP+3ii3j6f!+aO+ji3k6f!+aN+ki3l6f!+aM+li3m6f!+aL+mi3n7f!+aK,ni3o6f!+aJ+oi3p7f!+aI,pi3q:f!+aH0qi3r9f!+aG/ri3s!sM&!sa+si3t!sM%!s9+ti3u7f!+aD,ui3v8f!+aC-vi3w8f!+aB-wi3x6f!+aA+xi3y6f!+a@+yi3z<f!+a?2zi3{8f!+a>-{i3|7f!+a=,|i3}7f!+a<,}i3~7f!+a;,~i407f!+a:+40i416f!+a9'41i427f!+a8+42i437f!+a7+43i446f!+a6'44i457f!+a5+45i46:f!+a4/46i476f!+a3'47i486f!+a2'!,4@$3R!&PKDf!+a#~!+a#p?f1O!,S>$xQ1}f;!s1$yQ1|f7!s1$zQ1{f3f2!#E?-Q12!${,&!#?-%23fKO2Q27Q2OO3O5e!sI0GQ22fKO2O5ei491L!vk$!#DC$Pi4:2WC!s8$:i4;2CI!s2$;!+bM'!#G:$0!#A/34<2B!s^%<!sRE=2X!s~%=!sRC!td$Q!sxE>2LR!sx$>!sRE?1N!sQ$?!tKG20i4@1r!sW$@i4A1c!s1$Ai4B1!zy%B!yQ&3i4C3w_si4D3w_ci4E3w_r!yf,3114C14D14Ei4F1!}E$4Fi4G4TOT!t@$4Gi4H2W!tl%Hi4I2NO!s2$Ii4J2N!vQ%Jo").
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
