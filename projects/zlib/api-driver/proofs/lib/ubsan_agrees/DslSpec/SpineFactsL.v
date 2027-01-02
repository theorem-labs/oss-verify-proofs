(* [comment removed for export]


 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KLink KEv KEvP ModelInv LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts DslLogic VmRep CapsD ArmSpec DslPrimDFacts DslRunDFacts SpinePure LiveD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require RefuseDFacts.   (*             patch 13x's serializer refusal *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_SpineFactsL () := KReplay.lz_vm "#$_EI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list!sF?prod00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Malloc8ProgDeps4bptrI!soV7DslSpec6DState6dstate00I8!srYZlib2zt!sga4zobj00!uF_9SpinePure2LI!wJ45Logic2eq!wd?bool!wdY!tS'7DslRunD9loop_liveK!t<A1!t<_8Dsl!uN$6dspecL!v]W4!xz$P!xz%!s,%!vA?unit!vAa5LiveD3atQ!w/g;frame_iterDC!uub5ps_so!slc9set_so_ps!xIcZlibD=zlib_targetDP!w?fstQ!|&83and!xHa!#3X%8d_budgetC56Stdlib6ZArith6BinInt1Z3addK!#6`>2!sD=8positive03!tzf:d_step_max!stf6d_prog!#4t^7ArmSpec4dinv00!va<2le!v`@!#3^_!#6I+6NB_MAX!wUG2!v_f9d_alloc_n!yR=mulC!w#f=ARM_TICKS_MAX!u2f;d_out_bytes!wCi9FRAME_OUT!tmf7d_n_chk!~?in_failC!#8u:9andb_prop!x6=ltb!tZf4d_pc!#7Y]relim7zlength!||>!#4{<6ltb_lt!#7@_VmRep6vw_cur!{Cg5di_wf!xYiop_off!wqife!uT`!#>2%4hdrZK!#Cf:1K!#HL@!#5pi8dinv_hdrK!#J'@2I4!yO&9micromega:ZM!s1';!yd%!tU$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@2!sD@1I!sD?!wF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!t<<4kind!u|8!t\35!sJF4K!u$L!tA77EnvRing5PExpr!sI8!st13Op2!wk8!sp2!#CkG!yA>unit!vCH3!sj<6option!|[F!uK$5!x?<8B!t;&!sH6!{l-CZ!sT$Checker_sound!sXA=!sX0C!z|<4find!#7Ke5s!#7Lb!so-!#=0X!#DB2s!#9zf!#Lk$6bind_!#Q/g:!#Q/$hd!#Q-X!su'8DslMonad5bind!sqdPrimD6modify!wBj!#O2%!#?2esd_nbits!vNh2MD!#E2<eqbC:!t3U6Common3Dsl6!xU%9DSL_OP_VM!yJg8dsl_vopD!vljste!#Vd`!#J:+!sqd!uZ,tD!st$!wd,N!wd+Nat1N6modulo!x+<4to_N!tYg7dtD_o!uMjaccount!z3=4of_N!z4W!t9';SpineFactsL6!s2$L<!#3k+_L!#5Ud8!~w%!#5W`=!#3m&!tx$4hel!#9n_!#RM,dinv_bump!sv_<!ww&!tl$7hdrZ!#9}a!#N[$7vw_progC!#K=66eq_ind!y1<8eqb_spec!#e-;7reflec!#e1g8bind_stQ!#jlivf00!{>r;!#5_&_vf!wbe9vw!#:De!uh,7!zG$vf!x><>pow_pos_nonneg!#9~<pow!#eB74True!#`l=:pow!t'&!yI<:comparison!sp>7!sL%e!#OkJ5!sOK7!#IWD5!sIE!#JEE7!#cn=N!#bT`!#4&,lib!xc&!#8{^!#Yu&li_vmI!#?h`8Dsl!#g|$handle!#kbg3d_h!smit!#{i=N!#m^klocks!#5ieresQ_s!#sy`!#LG&d_cfg!sof9d_repeat!#CIiters!#Nxf6d_n_o!#gOf:d_n_liberr!x~in_skip!srf<d_saw!tjm9d_last_rc!tki!#ol$ba!x?h8d_digest!{dirng!zoiarena!zoiliv!vHg=!tc&_calls!tii!#RPb!vN,n!sqj9d_sched32!#vd=!#{Wg=!#uj$written!$0a9x!#8|g5!t9$!#t@;3app!#mI73and01K!tO^!$3?0!#mui!#L{$pcfe!#a&5;ZifyClasses7rew_iff!sMB5mkrel!#L+77iff_sym!x{34Znat3N2Z7inj!t1$!sG;9i!#G1C8max!#Lq6!xs&or!#kC7!#eZ51!#EwJ4!#E1=3Pol!#h%-!$%w53!vJ83no!#K'i:!xO$!#Ymc!#Lp$8vw!sqfLiveD9!#PL&v!u^i5dinv2!$/9f9arm_frame!#QFs9z!v]$D_L!#]L?_lt!|uB;!}D&_rev!#K~?1!soB9not_morph!#oGE7!|c85Fals!#JUa!wB';ARM_OUT!$/Rb!sv'8arm_room!|t88!#YF$_r!zAi;!#`J%_fun!#9`e8d_failed!yB<2leI!~2d5vm_wf!$B&-5Lists7ListDef6Forall!$BK=3nat00!#;Y;6!$-s%!#Q]k_kind!suk3h_n!xmi=!xm+ram!#DT_!#d%05d!#d&l<dinv_!tw&!$31<of_nat!#<v75Nat!#=AE6inj_le!si>!#=c,!wEinorm_rc_case!#kRg7!sx&!zxlDSL_OK!~yf7s!#SBk9s!#Ntm:s!#QV+!vSeBytes8fnv_fol!~Ol:DSL_LIBERR!uhf=s!#U8q;s!#Wso9s!#Wt&!#=vE6!#;l;transC5!#?O'!#?G%6IntDef!#tC&!#:F19!#:F$Def!#w3;9!#3y$!sj%to_N!t2>3add!#o};sym!#=[pD_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

Section SpineL.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable libinv : DS -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf libinv.
  (** op 27 (mutate) is CONCRETE ([op_mutateD]); its model contract has the shape of [am_specP] and is proved in
      DslSpec/MutateFacts.v from the [li_*]/[ak_*] fields — a hypothesis of this section until then *)
  Hypothesis H27L : forall (d : dstate bptr zt zobj) (X : list (bptr * Z)), dinv d -> libinv d -> arm_room d -> callerX X ->
    mspecL LBUDGET (QD X d) (@op_mutateD PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf d)
           (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation KILL := (@z_killD PState bptr zkill_def zkill_inf).
  Implicit Types (d : DS).
  (** the pure vocabulary of DslSpec/SpinePure at this section's parameters *)
  #[local] Abbreviation dinv2 := (SpinePure.dinv2 libinv).
  #[local] Abbreviation LI := (SpinePure.LI libinv).
  #[local] Abbreviation ginv := (SpinePure.ginv libinv).
  #[local] Abbreviation rinit_post := (SpinePure.rinit_post libinv).
  #[local] Abbreviation rbody_post := (SpinePure.rbody_post libinv).
  #[local] Abbreviation dinv_fresh := (SpinePure.dinv_fresh zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation summary_state := (SpinePure.summary_state zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation zlength_summary_lineD := (SpinePure.zlength_summary_lineD zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation libinv_vf := (SpinePure.libinv_vf zstepD zkill_def zkill_inf libinv AM).
  #[local] Abbreviation libinv_fresh := (SpinePure.libinv_fresh zstepD zkill_def zkill_inf zser_def zser_inf libinv AM).
  #[local] Abbreviation libinv_empty_t := (SpinePure.libinv_empty_t zstepD zkill_def zkill_inf libinv AM).
  #[local] Abbreviation libinv_zalloc_push := (SpinePure.libinv_zalloc_push zstepD zkill_def zkill_inf libinv AM).
  (* (Ltac definitions do not survive SpinePure's section: re-declared) *)
  Ltac dinv_by Hd :=
    let W := fresh "W" in
    destruct Hd as [W ?L ?A ?H00]; destruct W; constructor; [constructor| | | | |]; cbn; try assumption; try lia.
  Ltac libvm Hl := eapply (li_vm _ _ _ _ AM); [exact Hl| reflexivity| reflexivity| reflexivity].

  (** an [mspecL LBUDGET] fact about [m d0] read as a pointwise [dspecL] triple *)
  Lemma at_mspecL : forall {A} (m : MDP A) X (d0 : DS) (Q : A * DS -> assn PState),
    (callerX X -> mspecL LBUDGET (QD X d0) (m d0) Q) -> dspecL (atQ X d0) m (fun a d s mo => Q (a, d) s mo /\ callerX X).
  Proof.
    intros A m X d0 Q Hm d s mo [-> [HQ HC]]. eapply etwl_mono; [exact (Hm HC s mo HQ)|]. intros [[a dd] s'] mo'; cbn; auto.
  Qed.

  (* ----------------------------------------------------------------- *)
  (** *** the destructor dispatch and dsl_hclear *)
  (* ----------------------------------------------------------------- *)
  Lemma z_killD_L : forall X (d0 : DS) slot e, dinv d0 -> libinv d0 -> nthN slot (d_h d0) h_empty = e ->
    dinv (hclr slot d0) ->
    dspecL (atQ X (hclr slot d0)) (KILL (h_kind e) (h_p e) (h_n e)) (stQ X (fun d' => dinv2 d' /\ kill_frame (hclr slot d0) d')).
  Proof.
    intros X d0 slot e Hd Hl He Hdc. unfold z_killD.
    assert (KF0 : kill_frame (hclr slot d0) (hclr slot d0)) by (split; [destruct d0; reflexivity| apply incl_refl]).
    assert (NL : lib_payload (h_p e) = false -> libinv (hclr slot d0)) by (intros Hp; apply (li_clear _ _ _ _ AM); [exact Hl| rewrite He; exact Hp]).
    destruct (h_p e) as [[bs|bs|z ds|z st]|] eqn:Ep.
    - eapply resQ_stQ; [apply ret_Q|]. split; [split; [exact Hdc| apply NL; reflexivity]| exact KF0].
    - eapply resQ_stQ; [apply ret_Q|]. split; [split; [exact Hdc| apply NL; reflexivity]| exact KF0].
    - eapply dspecL_post; [apply at_mspecL|].
      + intros HC. replace (QD X (hclr slot d0)) with (QD X d0) by (destruct d0; reflexivity).
        apply (ak_live_def _ _ _ _ AM); [exact Hd| exact Hl| exact HC| rewrite He; exact Ep].
      + intros [] d s mo ((HG & H1 & H2 & H3) & HC); cbn in *. split; [split; [split; assumption| exact H3]| split; [exact HG| exact HC]].
    - eapply dspecL_post; [apply at_mspecL|].
      + intros HC. replace (QD X (hclr slot d0)) with (QD X d0) by (destruct d0; reflexivity).
        apply (ak_live_inf _ _ _ _ AM); [exact Hd| exact Hl| exact HC| rewrite He; exact Ep].
      + intros [] d s mo ((HG & H1 & H2 & H3) & HC); cbn in *. split; [split; [split; assumption| exact H3]| split; [exact HG| exact HC]].
    - eapply resQ_stQ; [apply ret_Q|]. split; [split; [exact Hdc| apply NL; reflexivity]| exact KF0].
  Qed.

  Lemma dsl_hclear_L : forall X (d0 : DS) slot, dinv d0 -> libinv d0 ->
    dspecL (atQ X d0) (dsl_hclear KILL slot) (stQ X (fun d' => dinv2 d' /\ hclear_rel slot d0 d')).
  Proof.
    intros X d0 slot Hd Hl. unfold dsl_hclear.
    eapply bind_Q; [unfold handle_at; apply pure_Q; reflexivity|]. cbn [fst snd].
    destruct (Z.eqb_spec (h_kind (nthN slot (d_h d0) h_empty)) 0) as [E|NE].
    - eapply resQ_stQ; [apply ret_Q|]. split; [split; [exact Hd| exact Hl]| left; split; [| reflexivity]].
      rewrite nthN_nth in *. destruct (Nat.ltb_spec (N.to_nat slot) (length (d_h d0))) as [Hlt|Hge].
      + apply (proj1 (Forall_forall _ _) (di_h0 _ Hd)); [| exact E]. apply nth_In. exact Hlt.
      + apply nth_overflow. lia.
    - eapply bind_Q; [apply modify_Q; reflexivity|]. fold (hclr slot d0).
      eapply stQ_weaken; [eapply z_killD_L; [exact Hd| exact Hl| reflexivity| apply dinv_clear_slot; exact Hd]|].
      intros d [H1 H2]. split; [exact H1| right; auto].
  Qed.

  Lemma clear_kindD_L : forall X (d0 : DS) k, dinv2 d0 ->
    dspecL (atQ X d0) (clear_kindD TGT k) (stQ X (fun d' => dinv2 d' /\ td_keep d0 d')).
  Proof.
    intros X d0 k [Hd Hl]. unfold clear_kindD. eapply bind_stQ.
    - apply (mrep_stQ _ X (fun _ d => dinv2 d /\ td_keep d0 d)); [| split; [split; [exact Hd| exact Hl]| apply td_keep_refl]]. intros j d Hj [[Hdj Hlj] Kj].
      eapply bind_Q; [unfold handle_at; apply pure_Q; reflexivity|]. cbn [fst snd].
      destruct (h_kind (nthN j (d_h d) h_empty) =? k).
      + eapply stQ_weaken; [apply dsl_hclear_L; [exact Hdj| exact Hlj]|]. intros d' [H1 H2]. split; [exact H1|].
        eapply td_keep_trans; [exact Kj| eapply hclear_rel_keep; exact H2].
      + eapply resQ_stQ; [apply ret_Q| split; [split; [exact Hdj| exact Hlj]| exact Kj]].
    - intros _ d1 H1. eapply resQ_stQ; [apply ret_Q| exact H1].
  Qed.

  Lemma clear_kinds_descD_L : forall X k (d0 : DS), dinv2 d0 ->
    dspecL (atQ X d0) (clear_kinds_descD TGT k) (stQ X (fun d' => dinv2 d' /\ td_keep d0 d')).
  Proof.
    intros X k. induction k as [|k IH]; intros d0 Hd; cbn [clear_kinds_descD].
    - eapply resQ_stQ; [apply ret_Q| split; [exact Hd| apply td_keep_refl]].
    - eapply bind_stQ; [apply clear_kindD_L; exact Hd|]. intros _ d1 [H1 K1].
      eapply stQ_weaken; [apply IH; exact H1|]. intros d [H2 K2]. split; [exact H2| eapply td_keep_trans; [exact K1| exact K2]].
  Qed.

  Lemma teardownD_L : forall X (d0 : DS), dinv2 d0 ->
    dspecL (atQ X d0) (teardownD TGT) (stQ X (fun d' => dinv2 d' /\ td_keep d0 d' /\ slots_empty d')).
  Proof.
    intros X d0 Hd. unfold teardownD. eapply bind_stQ; [apply clear_kinds_descD_L; exact Hd|]. intros _ d1 [H1 K1].
    eapply bind_stQ.
    - apply (mrep_stQ _ X (fun i d => dinv2 d /\ td_keep d0 d /\ length (d_h d) = 16%nat /\ forall j, (j < i)%N -> nthN j (d_h d) h_empty = h_empty)).
      + intros j d Hj ([Hdj Hlj] & Kj & Lj & Ej).
        eapply stQ_weaken; [apply dsl_hclear_L; [exact Hdj| exact Hlj]|]. intros d' [H2 H3]. split; [exact H2|].
        destruct (hclear_rel_slots _ _ _ H3) as (S1 & S2 & S3).
        split; [eapply td_keep_trans; [exact Kj| eapply hclear_rel_keep; exact H3]|]. split; [rewrite S3; exact Lj|].
        intros j' Hj'. destruct (N.eq_dec j' j) as [->|NE]; [exact S1|]. rewrite (S2 _ NE). apply Ej. lia.
      + split; [exact H1|]. split; [exact K1|]. split; [exact (vw_h_len _ (di_wf _ (proj1 H1)))| intros j Hj; lia].
    - intros _ d2 (H2 & K2 & L2 & E2). eapply resQ_stQ; [apply ret_Q|]. split; [exact H2|]. split; [exact K2|].
      apply slots_empty_of; [exact L2| exact E2].
  Qed.

  #[local] Abbreviation VF X k c f d0 := (stQ X (vf k c f d0)).

  Lemma bind_vf : forall {A B} (m : MDP A) (g : A -> MDP B) X k1 c1 f1 k2 c2 f2 (d0 : DS),
    dspecL (atQ X d0) m (VF X k1 c1 f1 d0) ->
    (forall a d1, vf k1 c1 f1 d0 d1 -> dspecL (atQ X d1) (g a) (VF X k2 c2 f2 d1)) ->
    0 <= k1 -> 0 <= c1 -> 0 <= f1 ->
    dspecL (atQ X d0) (bindD m g) (VF X (k1 + k2) (c1 + c2) (f1 + f2) d0).
  Proof.
    intros A B m g X k1 c1 f1 k2 c2 f2 d0 Hm Hg Hk Hc Hf. eapply bind_stQ; [exact Hm|]. intros a d1 V1.
    eapply stQ_weaken; [apply Hg; exact V1|]. intros d V2. eapply vf_trans; eauto.
  Qed.

  Lemma weaken_vf : forall {A} (m : MDP A) X k c f k' c' f' (d0 : DS),
    dspecL (atQ X d0) m (VF X k c f d0) -> k <= k' -> c <= c' -> f <= f' -> dspecL (atQ X d0) m (VF X k' c' f' d0).
  Proof. intros A m X k c f k' c' f' d0 Hm Hk Hc Hf. eapply stQ_weaken; [exact Hm|]. intros d V. eapply vf_mono; eauto. Qed.

  Lemma pure_vf : forall {A} (g : DS -> A * DS) X (d0 : DS),
    vf 0 0 0 d0 (snd (g d0)) -> dspecL (atQ X d0) (pureD g) (VF X 0 0 0 d0).
  Proof.
    intros A g X d0 V. eapply resQ_stQ; [apply pure_Q; apply (vf_held 0 0 0); exact V| exact V].
  Qed.

  Lemma same_vf : forall {A} (m : MDP A) X (a : A) (d0 : DS),
    dspecL (atQ X d0) m (resQ X a d0) -> dspecL (atQ X d0) m (VF X 0 0 0 d0).
  Proof. intros A m X a d0 Hm. eapply resQ_stQ; [exact Hm| apply vf_refl; lia]. Qed.

  Lemma ret_vf : forall {A} (a : A) X (d0 : DS), dspecL (atQ X d0) (ret a) (VF X 0 0 0 d0).
  Proof. intros A a X d0. eapply same_vf. apply ret_Q. Qed.

  Lemma getD_vf : forall X (d0 : DS), dspecL (atQ X d0) getD (VF X 0 0 0 d0).
  Proof. intros X d0. eapply same_vf. apply getD_Q. Qed.

  (** NEVER [cbn in *] here: the section hypothesis [AM] unfolds into a monster.  [vf_by_cases d0 E] reduces the goal and [E] only. *)
  Ltac vf_by_cases d0 :=
    destruct d0; cbn; constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).

  Lemma dsl_u8_vf : forall X (d0 : DS), dspecL (atQ X d0) (@dsl_u8 PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof.
    intros X d0. unfold dsl_u8. apply pure_vf. cbn [snd].
    destruct (d_fe d0 <=? d_pc d0) eqn:E; [apply vf_refl; lia|]. apply Z.leb_gt in E. destruct d0; cbn in E |- *.
    constructor; cbn; try reflexivity; try lia. exists []; reflexivity.
  Qed.

  (** chains of VM steps: [vchain] builds the [vf] bound bottom-up, [weaken_vf] fits it to the stated one.
      The atom dispatcher matches the HEAD SYMBOL syntactically — never let [apply] try a lemma about another helper:
      unifying two different monadic terms unfolds both (minutes and gigabytes). *)
  (* (each dispatcher starts with [idtac;] so that Ltac does not evaluate the [lazymatch] eagerly when it is passed as an argument) *)
  Ltac vatom_basic :=
    idtac;
    lazymatch goal with
    | |- dspecL _ (pureD _) _ => fail
    | |- dspecL _ (@dsl_u8 _ _ _ _) _ => apply dsl_u8_vf
    | |- dspecL _ (ret _) _ => apply ret_vf
    | |- dspecL _ (retD _) _ => apply ret_vf
    | |- dspecL _ getD _ => apply getD_vf
    end.
  Ltac vchain_with atom :=
    cbv beta;
    lazymatch goal with
    | |- dspecL _ (bindD _ _) _ => eapply bind_vf; [ atom | intros; vchain_with atom | lia | lia | lia ]
    | |- dspecL _ (bind _ _) _ => eapply bind_vf; [ atom | intros; vchain_with atom | lia | lia | lia ]
    | |- _ => atom
    end.
  Ltac vsolve_with atom := eapply weaken_vf; [ vchain_with atom | cbn; lia | cbn; lia | cbn; lia ].

  Lemma dsl_u16_vf : forall X (d0 : DS), dspecL (atQ X d0) (@dsl_u16 PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof. intros X d0. unfold dsl_u16. vsolve_with vatom_basic. Qed.

  Ltac vatom2 := idtac; lazymatch goal with |- dspecL _ (@dsl_u16 _ _ _ _) _ => apply dsl_u16_vf | |- _ => vatom_basic end.
  Lemma dsl_u32_vf : forall X (d0 : DS), dspecL (atQ X d0) (@dsl_u32 PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof. intros X d0. unfold dsl_u32. vsolve_with vatom2. Qed.

  Ltac vatom3 := idtac; lazymatch goal with |- dspecL _ (@dsl_u32 _ _ _ _) _ => apply dsl_u32_vf | |- _ => vatom2 end.
  Lemma dsl_u64_vf : forall X (d0 : DS), dspecL (atQ X d0) (@dsl_u64 PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof. intros X d0. unfold dsl_u64. vsolve_with vatom3. Qed.

  Lemma fr_avail_vf : forall X (d0 : DS), dspecL (atQ X d0) (@fr_avail PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof. intros X d0. unfold fr_avail. apply pure_vf. cbn [snd]. apply vf_refl; lia. Qed.

  Lemma handle_at_vf : forall X (d0 : DS) i, dspecL (atQ X d0) (@handle_at PState bptr zt zobj i) (VF X 0 0 0 d0).
  Proof. intros X d0 i. unfold handle_at. apply pure_vf. cbn [snd]. apply vf_refl; lia. Qed.

  Lemma tget_vf : forall X (d0 : DS), dspecL (atQ X d0) (@tget PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof. intros X d0. unfold tget. apply pure_vf. cbn [snd]. apply vf_refl; lia. Qed.

  Lemma chk_enter_vf : forall X (d0 : DS), dspecL (atQ X d0) (@chk_enter PState bptr zt zobj) (VF X 0 1 0 d0).
  Proof. intros X d0. unfold chk_enter. eapply resQ_stQ; [apply modify_Q; reflexivity|]. vf_by_cases d0. Qed.

  Lemma chk_fail_vf : forall X (d0 : DS), dspecL (atQ X d0) (@chk_fail PState bptr zt zobj) (VF X 0 0 1 d0).
  Proof. intros X d0. unfold chk_fail. eapply resQ_stQ; [apply modify_Q; reflexivity|]. vf_by_cases d0. Qed.

  Lemma dsl_vnote_vf : forall X (d0 : DS) line,
    dspecL (atQ X d0) (dsl_vnote ps_so set_so_ps Lz line) (VF X 1 0 0 d0).
  Proof.
    intros X d0 line. unfold dsl_vnote. eapply resQ_stQ; [apply dsl_vnote_v_L|]. apply vnote_upd_vf; [apply Lz_line_239| apply Lz_out_max].
  Qed.

  (** branching: both arms bounded, the [if] by the max *)
  Lemma if_vf : forall {A} (b : bool) (m1 m2 : MDP A) X k1 c1 f1 k2 c2 f2 (d0 : DS) P,
    dspecL P m1 (VF X k1 c1 f1 d0) -> dspecL P m2 (VF X k2 c2 f2 d0) ->
    dspecL P (if b then m1 else m2) (VF X (Z.max k1 k2) (Z.max c1 c2) (Z.max f1 f2) d0).
  Proof.
    intros A b m1 m2 X k1 c1 f1 k2 c2 f2 d0 P H1 H2. destruct b.
    - eapply stQ_weaken; [exact H1|]. intros d V. eapply vf_mono; [exact V| lia| lia| lia].
    - eapply stQ_weaken; [exact H2|]. intros d V. eapply vf_mono; [exact V| lia| lia| lia].
  Qed.

  Lemma z_serD_vf : forall X (d0 : DS) kind p n,
    dspecL (atQ X d0) (@z_serD PState bptr ps_so set_so_ps zser_def zser_inf kind p n) (VF X 0 0 0 d0).
  Proof.
    intros X d0 kind p n. unfold z_serD. destruct p as [[bs|bs|z ds|z st]|]; try apply ret_vf.
    - destruct (dslp_win13 ds).   (*           , patch 13x: the refusal never returns *)
      { apply RefuseDFacts.refuseD_L. intros d s mo (_ & QD0 & _). exists (held d0 ++ X). exact QD0. }
      vsolve_with ltac:(idtac; lazymatch goal with |- dspecL _ (@tget _ _ _ _) _ => apply tget_vf | |- _ => vatom_basic end).
    - vsolve_with ltac:(idtac; lazymatch goal with |- dspecL _ (@tget _ _ _ _) _ => apply tget_vf | |- _ => vatom_basic end).
  Qed.

  (** the full atom dispatcher for VM code; [self] is the dispatcher used for the sub-chains under [if]/[match]
      (so that an extended dispatcher stays in charge below a branch) *)
  Ltac vatom_gen self :=
    idtac;
    lazymatch goal with
    | |- dspecL _ (@dsl_u8 _ _ _ _) _ => apply dsl_u8_vf
    | |- dspecL _ (@dsl_u16 _ _ _ _) _ => apply dsl_u16_vf
    | |- dspecL _ (@dsl_u32 _ _ _ _) _ => apply dsl_u32_vf
    | |- dspecL _ (@dsl_u64 _ _ _ _) _ => apply dsl_u64_vf
    | |- dspecL _ (@fr_avail _ _ _ _) _ => apply fr_avail_vf
    | |- dspecL _ (@handle_at _ _ _ _ _) _ => apply handle_at_vf
    | |- dspecL _ (@tget _ _ _ _) _ => apply tget_vf
    | |- dspecL _ (@chk_enter _ _ _ _) _ => apply chk_enter_vf
    | |- dspecL _ (@chk_fail _ _ _ _) _ => apply chk_fail_vf
    | |- dspecL _ (dsl_vnote _ _ _ _) _ => apply dsl_vnote_vf
    | |- dspecL _ (@z_serD _ _ _ _ _ _ _ _ _) _ => apply z_serD_vf
    | |- dspecL _ (ret _) _ => apply ret_vf
    | |- dspecL _ (retD _) _ => apply ret_vf
    | |- dspecL _ getD _ => apply getD_vf
    | |- dspecL _ (if _ then _ else _) _ => eapply if_vf; [vchain_with self | vchain_with self]
    | |- dspecL _ (match ?x with _ => _ end) _ => destruct x; vchain_with self
    end.
  Ltac vatom := idtac; vatom_gen vatom.
  Ltac vsolve := vsolve_with vatom.

  Lemma vop_checkD_vf : forall X (d0 : DS) sub,
    dspecL (atQ X d0) (vop_checkD ps_so set_so_ps TGT sub) (VF X 1 0 0 d0).
  Proof.
    intros X d0 sub. unfold vop_checkD. cbn [dtD_serialize zlib_targetDP zlib_targetD dtD_limits]. vsolve.
  Qed.

  Lemma snap_slotD_vf : forall X (d0 : DS) i,
    dspecL (atQ X d0) (snap_slotD ps_so set_so_ps TGT i) (VF X 1 0 0 d0).
  Proof. intros X d0 i. unfold snap_slotD. cbn [dtD_serialize zlib_targetDP zlib_targetD dtD_limits]. vsolve. Qed.

  Lemma snap_slots_vf : forall X (d0 : DS),
    dspecL (atQ X d0) (mrep 16 (snap_slotD ps_so set_so_ps TGT)) (VF X 16 0 0 d0).
  Proof.
    intros X d0. eapply stQ_weaken.
    - apply (mrep_stQ _ X (fun j d => vf (Z.of_N j) 0 0 d0 d)); [| apply vf_refl; lia].
      intros j d Hj Vj. eapply stQ_weaken; [apply snap_slotD_vf|]. intros d' V'.
      replace (Z.of_N (N.succ j)) with (Z.of_N j + 1) by lia. replace 0 with (0 + 0) by lia. eapply vf_trans; [exact Vj| exact V'| lia| lia| lia].
    - intros d V. exact V.
  Qed.

  Ltac vatom_snap := idtac; lazymatch goal with |- dspecL _ (mrep _ _) _ => apply snap_slots_vf | |- _ => vatom_gen vatom_snap end.
  Lemma dsl_snapD_vf : forall X (d0 : DS),
    dspecL (atQ X d0) (dsl_snapD ps_so set_so_ps TGT) (VF X 17 0 0 d0).
  Proof.
    intros X d0. unfold dsl_snapD. cbn [dtD_limits zlib_targetDP zlib_targetD].
    vsolve_with vatom_snap.
  Qed.

  Ltac vatom_vop := idtac; lazymatch goal with
                     | |- dspecL _ (dsl_snapD _ _ _) _ => apply dsl_snapD_vf
                     | |- dspecL _ (vop_checkD _ _ _ _) _ => apply vop_checkD_vf
                     | |- _ => vatom_gen vatom_vop end.
  Lemma dsl_vopD_vf : forall X (d0 : DS),
    dspecL (atQ X d0) (dsl_vopD ps_so set_so_ps TGT) (VF X 17 1 1 d0).
  Proof.
    intros X d0. unfold dsl_vopD. cbn [dtD_limits zlib_targetDP zlib_targetD].
    vsolve_with vatom_vop.
  Qed.

  (** the dispatched arm (any k < 28): the library arms by [AM], op 27 by [H27] *)
  Lemma z_stepD_L : forall X (d0 : DS) k, (k < 28)%N -> dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecL (atQ X d0) (dtD_step TGT k) (stQv X (fun rc d' => 0 <= rc <= 2 /\ dinv2 d' /\ arm_frame d0 d')).
  Proof.
    intros X d0 k Hk Hd Hl Hr. cbn [dtD_step zlib_targetDP zlib_targetD]. unfold z_stepD.
    destruct (N.eqb_spec k 27) as [->|NE].
    - eapply dspecL_post; [apply at_mspecL; intros HC; apply H27L; [exact Hd| exact Hl| exact Hr| exact HC]|].
      intros rc d s mo ((HG & H1 & H2 & H3 & H4) & HC); cbn in *. unfold stQv, dinv2, QC. auto.
    - eapply dspecL_post; [apply at_mspecL; intros HC; apply (am_live _ _ _ _ AM); [exact Hk| exact NE| exact Hd| exact Hl| exact Hr| exact HC]|].
      intros rc d s mo ((HG & H1 & H2 & H3 & H4) & HC); cbn in *. unfold stQv, dinv2, QC. auto.
  Qed.

  Lemma frame_hdrD_L : forall X (d0 : DS) raw p fe, hdrZ (d_prog d0) (d_pc d0) = (raw, p, fe) ->
    dspecL (atQ X d0) (@frame_hdrD PState bptr zt zobj) (resQ X raw (sd_fe (sd_pc (sd_op_off d0 (d_pc d0)) p) fe)).
  Proof.
    intros X d0 raw p fe E. unfold frame_hdrD. apply dspecL_pure. intros d s mo [-> HG]. rewrite E. cbn [fst snd].
    split; [reflexivity|]. split; [reflexivity|]. exact HG.
  Qed.

  (** one frame keeps the loop invariant and advances the budget *)
  Lemma frame_iterD_L : forall nb X (d0 : DS), LI nb d0 -> loop_live d0 = true ->
    dspecL (atQ X d0) (frame_iterD ps_so set_so_ps TGT)
           (stQ X (fun d' => LI nb d' /\ d_budget d' = d_budget d0 + 1 /\ d_step_max d' = d_step_max d0 /\ d_prog d' = d_prog d0)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_SpineFactsL ()) [] "#-A=p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p'4g0000S10g000NS11g000nS12g001NS13Q10O2S14O1S15g002WQ13g003cS16g004dS17O3S18g005gS19p,6libinvf2f0O3g0072S1:g007LS1;g007lQ13Q16Q17f1O4g009:S1<O3Q!sd/4f2g009ZS1=g00:fS1>!s]+g00;oS1?g00<OS1@f4f3O2g00=UQ!sM1>eS1Ag00?kS1Bg00A5p,6zstepDp,9zkill_def!s2+infp,8zser!s=%!s1%infO5S1CO7S1Dg00BHS1EQ1?f4Q!uo$CNS1F!u406f0O3Q1FQ1:Q!v|$CiS1G!un,0O4S1Hg00E5S1IQ!sA/4O4S1Jg00ERS1Kg00F0S1LO1O2!sx1FUS1M!sx2NQ!s9/!sp$OO3!sY$1Q10O1g00GcS1P!s^2QQ!s9/!s^$RO3O2O2O2i202d'pB0120O3O8f1g00HmS1Sf:O1!ui,;O1Q1Fg00J8S1Tg00JTS1Uf>O2Q1Tf>g00K2S1VO2!s7$!tw0=O4S1WQ!ud$L?S1XQ!s%QLO1O1S1YO1S1ZO1S1[O1S1\O1S1]!sA%^!s,%_!s,%`!s,%a!s,%bO1S1c!td$g00LdS1d!ti,>O4Q1If@g00N1S1eg00NNS1f!wy0>O4!vJ%!si%O`S1g!sD,?O4Q!s_$PoS1h!s_0?!s_%!s]%R?S1i!sB,@O4!sR0@O4!sP'SJS1j!s@,A!sP2AO4!{t$TVg00U9S1kg00UVS1!}/-B!}/$V^S1mQ10!xm0B!tc%S1nQ1k!t#0BO4!w~0!sP$S1of@!zY,;Q1nQ!~+%!s4%o!s4$O2!sG-kQ!tY/CO4Q!tT5C!v9'!sq-!t\1C!t\2!sX$!sV&=!~f/Q1?Q1@fEfDO2Q1DQ!}r%EQ18Q!}m2G!}m0Q1HQ!}S2EO4Q1KQ!}F4Q!}12EO4!}-0Q!|q2EO4S1p!|q'!|k-0!vB9E!vB,p!v5BF!v52F!v5-0!s%$!wN,f1f0!sC&g00WfS1qf2f1O2S1rpB1000S1sQ1q!sN'!s]'!sJ$!s]$S1t!sO%Q1tQ1qf3f!uF$1000g00XB!s`%f1n20010!s#$12!s-%0i211m!ur$1i221n!s1$2S1u!tw'spB1121!s+$2S1vf0!v30HO4S1w!yR6H!zV%xf!wi$qQ1wQ1xO2Q1uQ!sk%!vM-JO4S1y!vP0!s9$zf3!sc&yQ1z!|^$Xb!sG&Kg00YkS1{fKf@O2O4!vr$FQ1TQ1Ug00[5S1|!sv,KO4S1}!#5M%}!u90!sA$~!x@%!sf%~g00\AS20!sK12!w7$TQ21!uf6K!#4-&!tu$]IS22!sF0LO4!tD0L!y%%!s%%0!#=z$2!#>&%24g00^RS25Q24!xd'24Q!sy2M!sy2MO4O2!|L%2Q!sr$!s^9O!s^2O!s^,!}j7QfP!}j/Q!}j6S!}jCQ!}jJQ!}jB!sF$!}g3i231E!z_$3f1!uo$!vq&!ux<S!ux2S!#7T%^lS26!vY%!|C$4!v2;UfT!v2/U!v26W!v2CU!v2JU!v2BUO4S27!v55!v0%i241z!s1$4f0!v5BV!v52V!zb$!v0'Q26!sc%f2f1O4!v=%g00_LfWf3f2f1fLf0p-!t4,g00`[S28g00a;S29g00agS2:g00bSS2;!sI%c<S2<!s1&eS2=Q!s%$g00dDS2>O1O1S2?O1S2@O2S2AQ!s^$Q!sY$Q2?O2S2B!s4'>O2S2CO3!tf$dcS2D!xE$eOS2EQ29O1O3Q11!s0$g00eoS2F!tG%fMS2G!uQ$O2S2Hf1Q!s@$Q!sF+kS2I!wD$f3Q!sP%3O2S2JO4S2Kf3Q!sD&O4O4g00gIS2L!#Cs&ggS2Mg00hKS2N!s;'i6S2O!yc$?g00iUS2Pg00j5S2QQ!sL&Q!sG'Q2PQ!s=9g00jYS2R!sB:k=S2S!u7%khS2T!w\$UO2S2Ug00lKS2Vg00m2S2W!sL%mUS2XQ1XQ2!#CX'2YO1S2ZO2S2[!uR$n:S2\O7Q!tD9Q!t?$Q2[Q2VQ!s}$Q1LO2S2]O4Q2\O7O7g00nZS2^!se7f5O6!sH$o>S2_Q1?O1Q2M!t79!tN@]g00o`S2`!tS'!uG&2S2a!tX&S2bQ!t2+Q!t2VU!uZ$!uO'S2cQ2bO7O8O8g010G!sa,PO2S2dg010if0f2Q25Q1;Q1<!#=e&g011[f!z;$Q1<O3dg01!y{$Q1Uf1O3O4S2ei254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!~n$8i294__x!~|%9i2:4__x3!s4$:i2;4__p!sP%;S2f!}y/!#<D-!|'%gQ1Tf2f0O2O2f3O2!#@%$!sA$hQ1FQ2gQ1qf!sA$!#?l&!s++12!#4D$9!s+$:!s+$;S2if0!t3'!#4+,XO4S2jQ!#<t-!s9$k!#<t%k!#<t5XO4O2S2l!#=d$|!s?0Q2lQ2jf<f?O6i2<7__arith!vM$<O7!tP$Sg012fS2m!s`+g013oS2n!s7/58S2o!t&,W!u,0WO4O5f2O5f1O5O1!v\,!vJ&3Q1KQ1^O1S2p!#7Y$!tH%Q!tC-Q!t>-Q!t9/XQ2jO5f3!t0%!t+/!un$qQ1qf4Q!t#%!#:X8ZfY!#:X-Z!#:X5\!#:XBZ!#:XIZ!#:XAZ!#=d6f0!v'KZ!w>0Z!w>$5O5f4!v817!w>%7!v5&g016ES2r!t~$?g017N!vE/O4Q10g018]S2s!v^4?g019hS2t!s@18g01;4S2u!s:+g01<AS2v!tn,0Q1UO5!vi$H!v\-5S2wi2=1d!ux$=S2xO5S2yQ1?Q!tN7!#34$=M!s@2O5S2zg01>US2{f1g01?2S2|!ud$@B!sS1AQ1BQ1CO7S2}!t29!uU7AOS2~!uD0Ig01B[S3!}V-0!y/05!uI&31O5S32!uI7!wI&CfS33!s@1Cg01E3S34g01ESS35f2O1g01F1!sN2O5S36O2O6!w~%G=S37!#\p01HJS38Q34Q35f3O1Q!sV$1f0O6i2>1r!tu$>O8pB0000O8n!#M<&20001!v/8!zR/f0!#4R/0O4S39O5S3:!uv';O5S3<!t,%S3=!t8,i2?3raw!sN$?f]Q1@f]f\O2S3>f8!{jH\!{j0\!{j$7O5f6O5S3?!~C&]!~C6_!~CC]!~CJ]O4S3@!~F@]!~F5S3Ag01Hhf]f\f8f7f6f5O6Q3?!v{$r!zG'!{n?Q2zQ2{f:Q2|O2Q!{2;!z6=Q!z14!y9&;!y9'6Q10Q!yd1Q!y_+<!y_0!yZB!xc,f^Q1@f^f0O2Q2\Q2w!wj&^!wj6`!wjC^O4S3B!wmH^!#72A!sq$C!wm3g01JDS3DQ2xf^f0Q25Q15g01KOS3E!{W+3S3FO2O4!uD$8g01L^f1f!#X:&!#HI%!#HG&!#H$&Hf1!#G\+S3GQ!#GX%!#Cv;!#C4,bO8Q2dQ2e!#AC$!#A7$!#A-$!#@~$!#@v$!#@Q&qf0f1O2Q2h!#?p4f0!vE0_O!#`V0_O4fDO3!#>c$Q1q!sC/!}WH^!}W0^!}W$9O5f8O5S3H!#[n0Q3HO4O2eO3Q1Sf0O1g01Mn!wm0_O4S3I!sz0!s9$JQ2fQ!#B#9`O4S3K!#4S/!s9$L!#B#$3L!#B#5!sG$MO2S3N!#B&3!sB$OQ3NQ3KfDfGO!wA%<g01O?!tc'Q1{f_fTO2O4O4!#W7'p-0Q22Q3IQ3JO!#XJ+p-0f!#=H'!uT1c!#45-!#XZ$!#Eh%!#GW$S3PQ1Tf2!u:6c!#Z1&!#>J+1O2S3QQ1qf1!#>M%S3RO2O2i2@2p0i2A1pn200112@00012112?12Ai2B1xi2C2fe!sE&B!sE'@12Cg01PI!#SW%3MQ3KO2Q2!ul0f0!ucGe!uc:!uZ=e!uZ+!u>%!u37!u$7!|/$Af0!#U45<f;O4f:O4f9O6!tv,3K!ti-;!wN/;f:!y`$f:Q!yD'!w6'<!#BZ$<!w3&!#B^%Pef=Q!#@+%QGS3S!#4a$!s;%3Q2{!sE&O2Q2{f>!#8/$1;Q!sO+?!sO%!#F_7ff7O2S3T!#9,=f1!#8}nB!#8}GC!#8}=S3UO8S3V!#9'5!#8l%f!#8l5h!#8lBfO4S3W!#8lGf!#8lAf!#=X&S3X!#=[-YO8f1!w[&@!w[$S3Zg01QjS3[!#7b&}Q3=ffQ3Tg01S5S3\Q1KQ2XQ1ZO1O1S3]!tq'!s-'f7O4Q3Yg01T!x>&!sq$8Q3\Q!sT69f0O5g01U[!t|&hQ1{fhf]!#g='TQ1U!v90hO4S3^!#5V%^!v%0!sA$_!zh&Vg!t?7;f2f:f1!#:x4!#:m$!#:h+!#V=ET!yK$]O2S3`!#VH%!#:y:!u>&3]O2f0!#:0%!tQl!y<+S3a!tVI!#4W,!t[%S3bQ3bg01X5S3c!sF$!#\5'3d!xc&!s%/!sB'eO1S3fO1S3gO1S3hO1S3iO2S3jQ1q!ui$dO2S3k!uw'iO2!s?%g01X]S3lQ3d!s<$S3m!#Vr&S3n!s/'o!s^'!sl$pg01Y:S3qg01YVS3r!sc%f1O3!}D%i2D2Ha!{J$DS3sQ3pQ3q!si'm!#Wz,!sF$tf1Q25g01Z:g01Z`!t7'O2Q3keS3uO1S3vQ3n!#6\$!w=$8Q29Q2:!#cP$g01[AS3w!s1&jS3x!wV&!vL3!#`$&!s5+2XQ1YO1S3yO1!s$7S3z!x@%{Q2AO3!#dh&B!s/&!tB$Q3{!#dl&=Q2>!sV%|O3Q!#dv$O3Q2DO2Q!#dn3!#dO-Q2H!#d1-f1Q2KO4S3}!#CZC!z\@W!tm$eO2S3~Q!#`X+YO2S40!#_\&41Q!#a_`Q2Vg01\SS42Q10Q!s+%!{z+!wG2!zi$43O1S44!w++45O2S46!s[01!wv-!{l,47O1S48!s`,9O2O3S4:Q3~O3S4;!}0+!uI^40!~4-cO2S4<!vK+=!t$,!si>g01]6S4>!v?&!v7&6Q3`O3S4?O3Q2`g01]YS4@!vL,!|m$4Ag01^<S4BQ3hO1O3S4C!#fx&8O8!#I-H!s+$!#:E$!s%%rQ1Tf1Q1eQ1eQ45Q49O2S4D!#bB$Q1Tf3!u`&E!~v$If3!sO&3]O2S4FO2S4G!}s1!#bu=!#z<1mO4S4H!#8r/!s9$IQ!$,8-mO4fRf]f_!#G4&i2E6__sat!u]%Ei2F!s6%4!s6$F!s<%!t~%!sp/Q!#\4,Q!#\/,!#K4Gi!#D}/iO4O5fDO5fCO5S4J!#\p+!#L3,4J!#ZS0S4KO4Q4FO2!vO$eQ3jQ3oQ3sQ3tQ!#4x?Q!#qS+!#3i'|Q2CO3S4LO3S4M!#3T<!#32D!~GgQ3~!|pJ!|8JQ!|3+3a!{}$Q!{U\S4N!{X4f3O2Q!{;/!#=;'4O!{5LS4Pf0Q4HQ4IQ!$4K-!zp%\!zp,!zP%!z\7!s\,Q!y4$!tV+!y9<4NQ!tE/j!tE3[!tEGj!tEAO=Q1S!#aM%^Z!$>SE!#G`%p,2AM!#C^6<f3g01_jS4Q!stRfj!}m`j!}m0jO4S4RO5fE!}t%S4S!}p9S!}p1f^Q25Q11g01a4S4TQ17!#9\$Ug01bES4V!t20O!#t7$6g01cLS4W!sC71Q12g01dSS4XQ14O2O1S4Yg01e1S4Z!u%2[O2O;f2O<!#Kj+3!wc$f=S4\Q1?Q3<flQ1@flf4!#^=%!#du,4!#WH/4O4O5!#Ld5n!#LdBl!v3/S4]!#Ld=lO4S4^!#Lg?!sI$_!#^U0Q3DQ3;flf4!#^N$Q!#^I'!#M;$4!#Kn9=f4!uD4!ux05!ux05O4O5S4`!u70!xm/`O4Q!uV2M!sE3!uT3P!sG3!uR+f!sO027Q3C!sb0g01gHS4a!to,VO4Q!s6/_!#PS'0!#[v/WO4Q3!$FB&0Q2k!u]0a!s\,g01hQS4b!sC,YO4Q!s6/b!sS+;g01i^S4c!sC,ZO4Q!s6/c!t^/!xe-[!#_\0fd!sN/!y`-\!#aB1e!sN-!#o\-]O4!s60fO4S4d!uK-jiS4e!sF,^O4Q!s6/g!ux0l3S4f!vs0Q!s6/h!sS0mAS4!#?k,!x@$!s6-i!vM0nMS4h!sC,aO4Q!s6/j!t$0o]S4!#8{,bO4Q!s6/k!sS/20jS4!#81,cO4Q!s6/!|S$k!sV-2:S4!#5G,dO4Q!s6/m!t'03FS4!#6B+feO4Q!s6/n!sS+5g024OS4!|`-fO4Q!s6/oO4S4o!t'-5ZS4p!sF,gO4Q!s6/p!t''4Xg026dS4q!sC,hO4Q!s6/q!sS+UQ!#6j-iO4!s60r!sN+YQ4[Q!#6F-s!up085S4r!w:0Q!s6/t!sS09?S4s!w:0Q!s6/u!sS0:JS4t!w70S4uQ!s9/v!{{/d!w50!s60w!sN+6Q!#9:-oO4!s60x!sN%!#hk3yO4S4v!s90pO4S4w!#Z;$4wg02;WS4xQ4v!#3>/y!#f\2!z\-zO4S4y!s90qO4S4z!s{&zQ1IQ4y!#<',!sn-!zw-{O4S4{!s90rO4S4|!sn&|!sn${!sn9!}>-|O4S4}!s90sO4S4~!sn&~!sn$}Q4F!si/g02<4S5!uj-}O4S51Q!s9/tO4S5!#Lt$Q52Q4xQ5!#9h$!#Q-$bO1O1S53O1S5!vN&g02=ES5!#=t$!#8&$O1S56Q56Q1:Q56g02=_S57!x{0g02>hS58!sY'f0Q!sH-p+01@O4O3O3i2G3ne!#zr$G!t<$?ES59!#;=-p+020!#;@/!xI1vO4O5S5:O3S5;!#;C7fvO4S5<!#>:1p+01n!#>=/5=O3S5>!#;h7!sj%?!s9/!sg&S5@O3S5A!sZ$!#<$4fvO4!s6/!s\+BO3S5CO2S5D!uo%`S5E!ul25:g02@kS5FfvfsO2Q1SQ5:O1S5GeQ5GeQ!#ERTvQ5:frQ25!#4#2v!#Ck+!}B0!s>+4Y!#4+/!s>$O;!t,+!tg&HeQ5Heg02B;S5I!#5d$!#5O/!vg$J!s9/!v1+K!#3K'38Q5JO1S5L!s1$KO1S5MO3S5Ng02BbS5OQ4X!wi$:Q4XO1Q38!s`%O1!t>$Xg02CGS5P!sv+f1!sL$f0!#PX$:Q4Xf1!$c7$2Cd!$Ql$O3i2H1y!zL$H!s+$BS5QQ5JQ5L!v8$0Q5LO2Q5KQ5M!s7'MO2O<f=O4S5RQ!tn$DES5S!uW3oO4S5TO1S5U!#aU&8Q5T!z7%VQ!sW1fxO4S5WO1S5X!sT-W!sT%Yg02DhS5Z!~:/p+021O4S5[Q54O2S5\g02EJS5]!{6$qQ!s?&!v/&4x!s7'S5^Q54!$ZO'TQ54Q5[!sO+5^Q5[!#l=%5_!s^$!tC12O4!sn&`!sV$Zp+01Np+01MO2S5aQ!tP'!s>/!tT+!sS1b!s0%!tZ+!s5$!sI$!t^,!sJ$N!t`'c!sj&O!sL&S5dQ!#Vp+!#if1!#~vE!$By9c!#V-F!$Cs+5eO7S5f!#Ul'5f!#U3HS5g!u4'!#uk&0O2S5h!#z`$!xl$i!v;%3Q!#UK$!#K1%!#T|2S5jf0Q1Vp+028p+01i!$#~&i2I3z3!#\F$Ii2J3H!s3&Ji2K3z3!sM%Ki2L3H!s3&Li2M5cstr!#l&$Mi2N4cstr!s4$Ni2O?vf_arena_calls!sM%O!u;+p+020O2!x?%20Q!$g;$S5keQ!s&$RQ5NQ5UQ5VQ5XQ5YQ5\Q5_Q!yg&aQ5cQ!xE0!#\7&4MQ2DO2S5l!#[k+S5m!#hD:2!#hD0!$+}'5n!#hI`]g02EdS5oQ!#h8+5p!#[{j!yr%!#em+5q!#[qJ!vP':Q10!yT$3!#~W%cO2S5rQ5r!#[R:!$-f0p+026!#Lu1~O4fRp+01hO!yT%!#Z8$I!y`%!yY%!yR%!yI%!yA%!y-'TQ5?!tU$e!y7$!#Q?,5:O4S5s!sC&!y0S1!#bJAg02FKS5t!s1%G4S5u!s1&US5vQ1]O1O2Q2BO3Q4L!#o65S5w!ys9!$T]%2!$T]%4O2S5x!y}%!sG0!$T~&5O2S5yO4O4S5z!z<bQ5o!#oT%2YO2S5{!#m-f!sw&!$R#'5|Q5o!#cG%3~Q3aO3S5}!t8g5{!{F$!#dI$a!#pa21]O1S5~O2S60!#o^$61O3!tF4!|OF!t/160Q5|O3!sq+O8O8S62!#eZNi2P4__x4!s4$Pi2Q4__x!$E]$QQ!zQ3!}:&3O3S6!#@s%f3Q1If5!#J-,!}V$5!#nQ'5~f6!#IY&T!sT%4!s>&5O!#8F0000S64!$RY?P!s+$Q!#nn0!~9&S65!#Nf-!s<+6!#Gm/~O4S6!sC$8!#O</~O4f?fQp+01gO8!~lW!st/vO4Q1I!#8w%eQ1fQ5<!ud%e!sQ2Q5:!sR4!#^2-5:O4S68!sc'!#3SK!$W90!#nw<5t!s+$u!s+$vQ!#|-$!#3D>69!#3D8!s+$5xf4!#:3,6:!#:N2!#3O/4Q2JO4S6;O4S6<!#@eZ!$^U86O6S6=!|cN!#|Y$ZO2S6>Q4?!|c,!#42aaQ5oQ!#3l'S6?!su`6>!u%$;!#3CV!#zs$:Q2a!#381@!#38N!#30$!s+$;!y{31Ff4Q1Tf0Q4G!~Q%:Q10f2Q4OO3S6A!~y&eQ4Df4O2S6B!~u'6B!~g3C!~gF;f0!#Vw1!~T+D!#Vz/!~T$EO2Q6DQ65Q67Q6Ef:!~M%f!~MZg!~M2eQ1h!~E&e!sG2!~C&!sH$!~&%!~$~!~$&!#;:%6F!~'@GQ!$K'6!s1$6:!}W&O4S6H!}TZ!}9U3yO2S6IQ3a!}9N!|dcI!#{q85e!|/%J!|/vO!|/$!{z&f!%/L$f3f4!{n3K!{nGS6L!{q&i!{q5M!#aM/!{q$NO2Q6M!{q'Nf<!{q%e!{qZi!{q15<!{i'i!{i268!{a`!zm5!#F816:O4f1Q!#9H$O!zr~!zr148O2S6P!zr~!zr6P!zrAQ!zr[Q!yb+j!yb5R!#gA/!yb$SO2Q6R!yb'Sf;!yb%d!ybZj!yb;j!yb7O;Q59Q5>Q5DfIQ5>e!s5$AQ5CfJQ5AefPQ5CeO4!$SZ$FQ!#e4-68Q5=O!#yC,5sQ5!$_~2P!tD25B!#y5&ei2R6vf_out!vW$Ri2S>!s6%_writte!%2:$Si2T<!s>&bytes!s<$Ti2U9vf_n_fail!s9$Ui2V8!s9$chk!s8$Vi2W5vf_pc!s5$Wi2X4vf_!t>%Xi2Y:vf_alloc_!t:%Yi2Z:vf_sched3!#}T$Zi2[!s}$bit!tJ%[i2\7vf_!s7+\i2]9vf_block!s9%]i2^4vf_h!s4$^i2_>!#Xn0!s>$_i2`7vf_live!s7$`i2a8!sO'!s8$ai2b6vf_rng!s6$bi2c9vf_diges!u@%ci2d=!u@+bas!sr%di2e:vf_last_r!uy%ei2f6vf_s!$g&%fi2g!ve%skip!s9$gi2h;!s9$liber!$h{$hi2i7!s;$o!vy%ii2j8vf_step!uB%ji2k!u{$udge!tg%ki2l;!sK&_max!s;$li2m8vf_ter!tw&mi2n:vf_repea!vq&ni2o5vf_f!sI%oi2p9vf_op_off!s9$pi2q6vf_cf!v7%qi2r7vf_pro!s7%rfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9!$g=&f4!%,4%0OQn5000!%9|%101Q112r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12RO9i2s3Hl!#__$si2t3Hd!s3%ti2u3Hbw!s3$ui2v2V!$|C$vi2w2d!s2%wi2x1u!s1$xO:i2y2E!x4%y!$`q$2H3S6TQ3ZO1Q!$S;'3V!$S;&!$UP6Q3:O3Q3XO2i2z2d!#R@$zS6UQ3Y!$j\+32Q3U!sj%2\Q!$qt-7Q1I!$%%/7!$>B16V!$Vw'6UO3Q3DQ31fff7!$/X2!%3>$4Q6VQ18g02HLf8f7g02I]!sH&fQ1{fff[!$T;04d!#v9%dQ3WO2O2!#;c+!#gIl!#Mb84O6Q5e!#K4N`!#WQ+!#;Z-!#:0L!#Ap-Ff2Q!#gX$qf1Q1If2!#yu-!#AU9!#J9&U!w|0hO4S6WO2Q3^Q6Wf1!#a-&Q1q!sN0gO4!$5|2g!#ve/6XO2ei2{1H!sg${!sg2!$:z_f!#~Z/fO4O5fAO5f@O5S6Y!$:w76Y!zM3Z!$1A0Q6Z!$jG0!#vtUg!{x/!uX`g!uX0g!uX$B!u\%S6[!uX9[!uX3\!}I2Q6\!sI1f[!#xp5g!#xp9g!#xp9g!#xp1f1O1g02Jh!zY$!$cj<D!$cD%S6]O6S6^Q!$cp=E!$cp5S6_fiQ1@fif2O2S6`!t>$!#5/$!#pG'!$Y-%S6aQ1Fg02L4S6b!ty,0O2S6cg02M@S6df4!%3I$!$='&i2|2!#<D%|!#4j%i!#695k!#69$1!$>~<iO!${>H!$6Z+!$>x8!sF$!tp-zO3S6eg02NPfif2Q6]g02Oi!v|'4BQ1XQ43O1S6fO1S6gg02PIQ6T!#{`$Q!s7$Q4S6hO3S6iO1S6j!sD&10Q1KQ!s]%kQ1UO3S6l!xG$QRQ6iQ6lQ!#}4>5QQ6gQ6k!#|,%6kO2Q6hQ1U!s7&1UO2O<O3!$bKBg02R;!#IqT!#h#$!tD$5oQ2U!#6]&6!$b^;6lg02R_!#6&$!$b\&O4Q6jeO3f1f0Q3cQ!$bP$1XQ3gO1S6mO1S6nO2Q!$a}'!s4$!$b>%lQ3d!s7$S6o!$ax'6p!s/%!$a8%!$a`$6n!$a`+!xF$D!$aW/!se,pB1!sC$!tX'!tU%qO2S6r!tS-q!tS3!sH$s!tS,!%TJ%S6u!tV1q!tV3S6v!tY1s!$c216w!v61!yF$xO1S6y!v60y!ta3yO2S6z!ta,{!v67y!v6Az!v63vQ6{f4Q3uO1S6|Q6tf7!s3&}Q6pp-0!s%+Q1!s%7!#\#1!$cS%xQ10Q!#n[$~!$c^,=Q2@O1S70O1S71O2S72!$d>+A!si06~!#\Q-!#\S'!t<8{Q!sn/!t<$70O2!$e63B!$d~<O!$e$85x!#th'6O2!#h<,5y!#t`'7!$|K%!#ATo9O6Q!%JbOQ5e!sr;:O6O7!sC;;O6!#h]c!$g>$!#v]h!$de$!$eYh5|!#YJ37O2S73Q!#v%7!#wI\<!srK!xrP<O6!tLA73!tL$@!uP$AQ4BQ6xO1!#[t7!yJ=!%MIU!vp%5|Q60!$_T%!tQ-3g!tQ-!snG40!$iQ+60O3S74!s|56m!uO0!$`f&!$`lR!s+$!#]%$Qi2}4__x!#AQ$}i2~4__x!sZ%~!#JM$i304__p2pB0130i314__p3!s4$1i324__p4!s4$2!#5~D1Ff!%Kb$FQ5if8O2f9!#o3$qf7f6!#f#$!#o+&8!s@%!#{8%7!#zx%!sV$!s>%9Q!%pt$Ff?!s5%6zO!$F-'f6!$}A$F!$c6%8Q5~O2Q6s!#9F%If9!$k]%5~O2S75O2Q6oO!#{}3!s+>!#|4=!s+$}!s+$~!#MJ$pB113!s\$31!s+$2!#M\&ftO!%,{,N!v+%N!%Lf'Tf!%5%6rO4S76!sH&Q!%101r!#Dd-fMO2!#E&/!sa$7!#Dm/!s9$8ft!#q0/!sl$d!s60fLfMfAfWfbfcfdfeOA!#@}$i33!$me$9pB2133i34!s6%7!s6$!#Op$!$e+/i35!sH%!zc$3!zo$34i36!s<%8!s6$!sB%!$Ng%fCfB!x?-!ti0hO4Q1f!xM0!uA0hO4g02S<S79!xU-e!w<'!vY,!#NEkh!wW0hO4!$o^$fBO5S7:!#NE77:!#NE17;!#NE27;!sI3<O!$c0/Q7<O4!vD:!sB$!vE?!sG%!vA1g02TLQ7<O1eO!%3B$8!s+'FQ6a!s+$cQ6df6!#Lp0!s+$|!%rE&!~O$!%Yc%!%#w&1FQ!#Mg-1O2Q6df5f1!sD%!%5d6mf2O2!#OQ;H!#OQ+3O6!#N5%m!#N55o!#N574H!#N$;4I!#Ms?m!#Ms4!%UP$FQ2qQ1Tf4!uj:4!uj%8f4!sD75!sD%9!s/$!v-8qf6!v->L!v-,7!v-+q!v-6s!#Q=Cq!#Q=Iq!#Q=Aq!vH:!um/!#7\&Sf8!&+<-8O1Q6df=f9!v+;uf:!v+>P!v+,;!v++u!v+6w!v+Du!v+Ju!v+Bu!v+'S7=!v//!#PY&Q!&/866df@f<O2g02UYS7>Q2z!%U$1g02V7S7?!ur,S!ur+S7@f>O2O5Q2z!vd9yf>O2S7Af0!vB&y!vB6{!vBDy!vBJy!vBBy!#W_57BO!#@]$!v+$Af=!u@67A!%X62!v//T!x{,?!v+$7B!&%a'!$YY5WO!$YY/f[!u'3!$n7-XO!$nG0\!$cB-!$nG,YO4!s60]!sN-!$\n-Z!#800!%RZ,0!$nL/[O!$n\0!$og+;!$nG/\O!$nW0`!sv-3@!wc0!$ot,Q3B!xN0b!sA/0!tD0!s60!$o]-!$m}-`O!$n50!$o]-!$mx-aO!$n00!$o]-!$ms-bO!$n'0f!ut/h!t^0!s60!$oU,!$mi/dO!$my0!$oP,!$&r/eO4!s60i!sN/j!t^0!s60!$oF+;g02WIS7C!tc0Q!s6/!$oF,!$o1/hO4Q!$o1+!$jP/iO4Q4uO!$i[6nO4Q4R!#Dg$4R!yr0nO!#:$'1!$6E0oO4S7!$7_0kO4S7E!sn%7EQ1IQ7DQ7!#Hn'!$[2$!t'-pO4S7F!s90lO4S7G!si&GQ4xQ7FQ!$gA&Q55Q!$g/,!$f`-!u:$!$f}:!$o9$O!#uF$G!sn%1!s%%:Q15Q4o!sa$4f0!$qD/s!s\1g02XUS7H!$^u/s!$ps1o!#BK'!$E:0tO4S7!#Ey0!ut$J!ua&J!vL$IQ1f!vL'{p+01lp+01a!tJ$Y1S7K!sa%!s@$O3Q!s6/m!#7c7p+01ofsO2!#5R=p+01JO1Q6gO2O1ftO2O5!#88$!sd$!#8;4p+021!#8>B!sb$!#8AH!sQ&!zt&!#8D7!sI+!#>i4g02Z;S7L!s~$0Q1FQ5hQ1qf0!#MF%i371bpB0137S7M!s{22H!tF$!sd%7M!#7M-p+02I!td%q!#N,4p+02J!xZ$!#bc$!%B&%!%OY$7NO2S7OO2!sa,!t#2K!sa$!sI%!%yx+!#8L-p+02LO4S7P!y8&P!}i/!sD+Q!|i-7Q!}q/!sI+!~7&7R!u<9L!$tW&!zv,!wy%!#92-p+02MO4S7S!ss&S!sL$Y!#xd$Q5]!xG'!$Zb0NO4S7!sw%_O1S7UO3!sR,!s?&`O1S7V!s?6aO1S7W!#4z'7TQ1c!xo'!vQ-!$Pi0OO4S7X!ts&X!t^3O!#4|0!#zM/p+02PO4S7Y!sd&Y!t&3P!sd3!#:M,p+02QO4S7Z!sd&Z!sd3Q!sd4f!sF0RO4S7[!sd&[!sd3R!sd4!$Gm0SO4S7\!sd&\!sd3S!sd4!$?`0TO4S7]!sd&]!{3&!}m$1!w42!s^1UO4S7^O!{N$7^Q3m!sT2!$:20VO4S7_!sT&_!sT44!sT1WO4S7`!sT&`!|u,1\O1S7aO2S7b!t=2!v11XO4S7c!sg&c!t=4!$mk1YO4S7!$'|%7d!#9i%!tk-!}21ZO4S7e!t&&e!tk&!#[}$f!s_2m!s_0[O4S7g!s_&gQ!sT4p!sT0\O4S7h!tc&h!ut$!%N:,53!%Rj+!sm%:g02Z\S7ig02[;S7jQ!%;m%!#}+-p+02]!#|o$=!s%B7!%Sz3!s$%S7k!#64$!t,+!s-&1!&E;-2[[Q17f0O2S7l!u;&l!vD$!ui-g02\j!sM+m!v8&m!v8&O2i381epB0138!u;3!#Fv%!vZ+r!sD0_O4S7!#vB%7n!#^{'!sT+s!sT0`O4S7o!ts&o!w0$Z!{c3!#B+,p+02aO4S7p!t/&pQ!zL4!$]t0bO4S7!#vL%7qQ6sO!%$z$^6p+01i!#<|-2?!#<|'S7rp+01jO3Q7?Q!s3&!sW$O3!#=/&!#<n'!#<k0jO4S7s!#<d@!sJ$t!sJ,!#<j;!sO$u!ss0!#@X,0!#aN0!sW+v!sW0g!sW2g!sW5w!sW0i!sW2i!sW5x!sW0j!sW2j!sW5y!sW/39!#;w1!sJ%z!s{0l!s{2l!sW5{!v`03O1g02_JS7|!s^+3Q!s3'!x=&S7}!#:x%5Q3F!$9g'!sD+~!#;0&!s$1pB2120!tl-!#ad-!#CY/2@!y[+p+01k!t$'80O4Q!y-2!$ot,!sE%!y%6P!sJ3!x|;!sE&!xj;!sE&!xX;!sE&!xF;!sE&!x40!#cs-!sE%!x/;!sE&!wu4!wc+Q8!wq$!wa-E!s?0!w\8!#HG:2f!w?$!#HJB2A!wo0l!#HM/2f!#HM8h!#HME2f!#HMK2f!#HMC2f!#HM8!zGEB!uV0m!u[%3O4!#4_2l!#7u'!zT4!sx2C!sx0n!s}$O3S81O4!#582mO4S82!{5A1O!%5F3!s]$3!{H<1!#5G4m!u42g!sU3g!sU@i!sU3i!sU@j!sU3j!sU?!|001!#\+0!t+7l!t+3l!sU=!|P41!#5C1m!$+s$!|]21O3!#5K/!sL$!|j7!x}FD!x}0o!y&$O3S84O4!$Uy%!xj=4!$U|%!xW:4!xW5n!xW>4!xW5n!xW>4!xW5n!xW>4!xW5n!xW>4!xW5n!xW>4!xW5n!xW@4!xW2n!xW84!xW2n!xW7!#6A;j!x@$!#6ACE!xp/20!#6A0j!#6A8l!#6AFj!#6ALj!#6ADj!#6A@!{H=F!uV0!u[&3!#5D320!ww2!{U3!s}2G!s}02!t&$O3S85!#5g321!yP2!|3/5!|34!sU4g!sU3g!sU@i!sU3i!sU@j!sU3j!sU?!|305!|34!t+4l!t+3l!sU=!|345!|3121!|385!|31!sL%!#5b:!xFEH!xF03!xK$O3S86!xF52!xF>6!xF52!xF>6!xF52!xF>6!xF52!xF>6!xF52!xF>6!xF52!xF>6!xF52!xF@6!xF22!xF86!xF22!xF5!#5Q;n!x&$!#5QCI!xZ04!#5Q0n!#5Q730!#5QFn!#5QL!%]:+!#5Q;!sI$!#5Q9!{7EJ!u[0!s9$4!#5V$!t414!{4=!sx2K!sx06!s}$O3S87!{Z55!{Z>7!{Z55!{Z>7!{Z55!{Z>7!{Z55!{Z>7!{Z55!{Z>7!{Z55!{Z@7!{Z25!{Z87!{Z25!{Z7!whFL!wh0!sq$6O3S88O4Q66!wX<!sE$D!wH<!sE$M!w8<!sE$R!w$<8!w$56!w$>8!w$56!w$@8!w$26!w$88!w$26!w$3!#3Z:32!vi$!#3ZCM!wA08!#3Z/32!#3Z84!#3ZE32!#3ZK32!#3ZC!sI%!#3Z9!yq@N!uV09!u[%3!~X58!~X=!sx2O!sx0:!s}$O3S89!~~59!~~>9!~~59!~~>9!~~59!~~>9!z|59!z|>9!z|59!z|@9!z|29!z|89!z|29!z|5!w7FP!w70;!w<$O3S8:!w75:!w7>:!w75:!w7>:!w75:!w7>:!w75:!w7>:!w75:!w7@:!w72:!w78:!w72:!w71!#33;6!vx$!#33CQ!wP0<!#3306!#3388!#33F6!#33L6!#33D6!#33@!z$=R!uV0=!u[%3!y}5<!y}=!sx2S!sx0>!s}$O3S8;!zK5=!zK>;!zK5=!zK>;!zK5=!zK>;!zK5=!zK@;!zK2=!zK8;!zK2=!zK3!v^FT!v^0?!vc$O3S8<!v^5>!v^><!v^5>!v^><!v^5>!v^><!v^5>!v^@<!v^2>!v^8<!v^2>!v^/!~%<:!vG$!~%DU!vw0@!~%1:!~%9<!~%G:!~%M:!~%E:!~%A!yO=V!uV0A!u[%3!yL5@!yL=!sx2W!sx0B!s}$O3S8=!yr5A!yr>=!yr5A!yr>=!yr5A!yr@=!yr2A!yr8=!yr2A!yr1!v,FX!v,0C!v2$O3S8>!v,5B!v,>>!v,5B!v,>>!v,5B!v,@>!v,2B!v,8>!v,2B!v,,!|w<>!un$!|wDY!vF0D!|w1>!|w9@!|wG>!|wM>!|wE>!|wA!xv=Z!uV0E!u[%3!xs5D!xs=!sx2[!sx0F!s}$O3S8?!yA5E!yA>?!yA5E!yA@?!yA2E!yA8?!yA2E!yA/!uTF\!uT0G!uY$O3S8@!uT5F!uT>@!uT5F!uT@@!uT2F!uT8@!uT2F!uT'!{m<B!u=$!{mD]!um0H!{m1B!{m9D!{mGB!{mMB!{mEB!{m@!xE>^!uV0I!u[%3!xB5H!xB=!sx2_!sx0J!s}$O3S8A!xh5I!xh@A!xh2I!xh8A!xh2I!xh,!t{F`!t{0K!u$$O3S8B!t{5J!t{@B!t{2J!t{8B!t{2!sL$!zc>F!td$!zcDa!u<0L!zc1F!zc9H!zcGF!zcMF!zcEF!#7R@!wl=b!uV0M!u[%3O4Q7Q!wY=!sj2c!sj0N!so$O3S8C!x#2M!x#8C!x#2M!x#'!tJHd!tJ0O!tO$O3S8D!tJ2N!tJ8D!tJ2!sL&!yI:!}#$O!yIDe!ta0P!yI1J!yI9L!yIGJ!yIMJ!yIEJO!#kZ?!w;?f!uX0Q!u]%3!w82P!w87!so2g!so0R!st$!s]$!w[/!s8$g02`Z!sK$!sg0h!sg+S8Ep+02Sp+02GQ!&<x$7iQ!$FC;3LO4O2S8FQ7!&N;-amS8GQ8FO1S8!$qw$[O1S8IO3S8JQ5OQ7i!w8$:Q7iO1Q8G!s`%O1!t;$iQ!&<p'8Gf1!sG$!&<p+7i!&<p'bM!&<p&!wB$!&<k&8KQ8FQ8H!%?B%8HO2Q7kQ8I!s7'IO2S8LO<f^O4S8MQ8JQ5IQ!$\D0p+03MO4S8N!s<22SO4S8OO2Q1TQ38Q8NO1S8P!s1$OO1S8QO2S8R!%AE+7HQ38!&H:$c0S8SQ8NQ8P!tZ'PO2Q8OQ8Q!s7'QO2O<p+01!t6$TQ8Rg02cPS8U!wM>N!wM%VO1S8W!$F{%8GQ!s7%XO2S8YQ!&?D33OO4S8ZO1S8[!sZ&38Q!s7%\O2S8]!sZ52VO4S8^O1S8_!sZ-^O1O2S8`Q!&?E33QO4S8a!&>'$8b!&=n'Q!s:&!xW&4x!s7'S8c!&?@38a!sO+8cQ8a!}%%S8d!&?@43R!&?@&8eQ10!&g^0cQ3dQ7aO2S8f!%?t+7!t+$q!s1$bO!%?i&8g!s/'h!%?l/7a!%AL38i!%?o/!sk,!%AL%8jQ6rQ6uQ6vQ!%AX'5~O2S8k!tU,5~!tU,f!tU,l!s/'m!tU05~!tU5n!tU1f!tU3o!ux'NO2S8p!ux-N!tI,O!tI,q!s/'r!ux1N!tI5!'$R0!sk,!tI'tQ3vQ8qQ6|Q8lQ6}Q6tf:!%Bk$8uQ8gf=!s3&vQ3n!%wgJ!&rb'!%wp$6FQ!'#=>S8!&7,9!s+%J!&&g-!&&d-S8xf!%pM84!s645xO4O4S8y!ss/O4!%pfz!%>6$!{S$zQ2VQ6>O!%p[J!%]$B5oQ8zO!%?,e!&'V$!%;U$6>!%]t-!s},bO8S8{!%;5[!%y+;3!&Fg$!#3A$f1f!#=e&0!&5n'!#>G-q!%yD4!%8dE;S8|!%^y'!$bl03cO4S8}O2Q8}!#?m2!sA$~!$+_2iO4S90!$c[2iO4p+01Bp!&He%2:!%s1&i397!&~0$3pB2139i3:!s7&1!s7$:i3;!s7%3!%7l$;i3<!s7&!%7m$<i3=!s7&!%7V$=i3>!s7&4!s7$>!s='?!s=&!%7h$?!se'@!s=&!%8,$@!t5'A!tW&0!s7$A!t]'B!s=&2!s7$B!u,%!uD$!%u=%i3C5cstr!u7%C!s;$!%uL%i3D?a!&JS43Di3E9vw_h_len!s9%EQ!#=o$8TQ8RQ8WQ8YQ8[Q8]Q8_Q8`Q8bQ8dQ!#8r48fQ8hQ8iQ!#7[18kQ8mQ8nQ8oQ8pQ8rQ8sQ!#5,6Q8uQ8gQ!#4w7!#403!#3a-!#3K'8y!#3:~!&+b$gO2S91!#3:t91!~;3!~6_Q!|i/f!|N492O2Q92Q8~Q90!$l:2!|C&Ap!$-x&:!%|N-!{t&:!s+$;!s+$!s>%=!s+$>!s2-?!sD-@!sV-A!sh-!{,6!s8$!z|0!s8$D!s+$!z\~!z\z!s+-!&4V$!#;q'!s2:!{$~!s+$XQ1[O1O2S93!{,v3!{,|g!{,54O2Q94!{,'g!{,7@p!$;i&!{,~!{,UO7Q1SQ7?Q!#PF,RO3!%p<V!sf$!#R92i!#R9/T!sJ$O3S9!sC$Gg02d5S9!v5$TO1!$z\'g02eIS97!s>'1!${:/!s>-!#><%3!s@43d!#K%%98!s_3U!sw&S99!sA8!sz8U!sz+S9:Q!&wf3Q1;Q18Q2{!sU&VO1g02fUS9;O2g02gdS9<!sT+g02hoS9=!s7/j<S9>!yO0U!sr,O5g02kJS9?!$vB2UO4Q28Q10!w<0k!#Uf+9@!sF&!ss+Q2E!~@%!#cM$5S9AQ1I!#@A-Q9A!#YZ/5!uU9l[S9B!uU$mnS9C!uD/o?S9D!sv/!t0$f!t0?<O5g030NS9E!s_4g!s_=!'Wv,101!s41S9F!&|E0!vP&O3!#aJ'!v4,!y%%GQ7>Q10Q1U!s+$!xV<f0Q9;O2S9HQ!xG-Q!xB-Q!x=2Wf0O5Q!x05WO4S9I!x36m!x3-J!sF%f0!x',S9K!x-'L!x-4L!x-:f0Q9BO2S9MQ!ww-Q!wr0L!wr4L!wr6Q!wm0L!wm4L!wmON!wm5!v5$O!#[_%4!%zu4!w}%4O2!x1&W!'vk%3F2EnpB013Ff0!#3Y,!xX/!~@8V!~@-P!s]3W!s]/S9Q!sC43dO3S9R!~xEXO1!yP$!yML!s^,!yU%!yB+!y''!t#-!~84S!y04S!~8A!tm$BO2!y5=S!y54S!y5DS!y54S!y5OTO4Q9O!}l4X!w[1U!}q'!s9%!}v?!}lMY!}l:Y!#6v7o!}i+Q!}T,V!wJ4V!wJ8!}J?V!w;4V!w;DV!w;4V!w;OW!}J5YO4!}G'S9X!}J9!+54$9Y!wj&Y!&'h+!}G&!x03!|H%Z!x'&3dQ9XQ!se=!+P-'10211000!s'$!tb${!sF=i3G1opB213G!y&695!ua5SO4O3eQ!#@%+!#?-$99Q!#>=$!&/r0Q!#9_$W!si0!#9_&!#9J4!sc3N!sc5WO4S9[!#5U-!s[1p!#5U8!w--!#4s$9QQ!#4D$!tB3!|b$[!to%!|H9!sX3W!tt5!y#0\!tt9!y#&]!y#<!xj0\Q!sP=!xjY!xe,!uG35!uG5!xeC!&5A0!xe&Z!xeJ!sc3N!sc5!xe$^!#;</Y!sJ3!xeP!tB3!xe$^!xe?!sX3W!tt5!xe0_!tt9!xe&`!xeI_Q!sP=!xec!uG35!uG5!xe%!'4D-95O1Q!'P_$!#{,@j!#C+,a!xn%2S9bO5p+03O!#{y%O!ye%2Q2\Q7?Q!sO&!s;%3S9c!#{T8Q!#{TFO!#7z-S9d!#{W@OO4S9e!#{ZB!sL$f!#{]0Q3DQ9b!uC,f2O4Q!'<a33P!%q1/9c!$28/9cO4O5S9g!ts0G!sG1S9h!u]6NO4S9i!u`/j!sk0M!sk3k!uq3!sh$l!uq2P!s]3m!v&3!s]$n!$1g%!'<X03PQ9gQ5FQ9c!+cn$SQ9gO1S9oeQ9o!'<TUQ9cQ9g!+4q$!#:B2cO!&Bd7!s?-!{N3!+,q$!{:/!tk$peQ9pe!#~Y+8V!#~9,Q8XQ8IO3S9q!#}|?8KQ8VQ8X!#{:&X!#}8'8LO<f`O4S9rQ9q!#},%8Z!#y|2UO4S9s!#|r$8\Q38Q9sO1S9tO2S9u!#|j4Q8SQ8ZQ8\!t@'\O2Q9sQ9t!s7&9t!#|e&!t%$vQ9uQ!#|`?P!#4O$wO1S9x!#|`+9w!yu%y!#|]5QO4S9zO1S9{!#|%+9!'uV$9|!#|Z5XO4S9}O1S9~!sW-}!sW$:0!#|Z5SO4S:1!#{E$:2!#|Z+!s:&!wk&4x!s7'S:3!#|Z3:1!sO+:3Q:1!#XW%:4!#|Z5T!#|Z&:!vc$!#c0{Q5gQ!'9Q+3gp+03X!'9Q&!#]J+!#fM~!#fMA!v]%1U!y1%2!'9k$3P!'9k&:6eQ:6e!#;x&!$wa0TO4S:!%|u$Tf!'ug$!#=W%!{k%!zL%9xQ9yQ9{Q9|Q9~Q:0Q:2Q:4Q!wA~!wA$1!#|q,5l!s/65!%8F$!&>c+!':xCg031[S:8!#etT40Q5o!&H]%7U!+Bo$\O7Q!srdV!srnW!sr,!s[F!&;g'!s$%!#i3B!'=y,!'=&S!#W<&f1Q!%`U/f1Q!%`L/f1Q!%`C+f1!%`B/!s9%f2O3!'=`N3eO!%5?3k!#iP$Gp!$c]$p!~'~!~'STQ:7!'>K%9kfSO6!~;$!#>c-gO4!sG&!~1&G!~15!w=%T!$u\29@p+02V!#:e$3S:!'3U'3Q!'3U$!&0B/4!t/'d!t/5;!#3:+!sf/!t[3UO4S:<!sz0!#3_~!#3_I!&>L5!'@v,!'@-E!&D^O7!&D^B!&yZ-5{Q60!&DY6!'=AP!s+$!&B/%!s+$;!&A86Ff5!x2'f3!%_@%O2Q!'<FH!$,X$f!y}3!}$&S:=!yN3kO4S:>O2!#GG2!sT$?Q:=!yS3!sW$@p+03gQ:>p!%]R%2<p+03VO!|d%!}l~!}lR;!{p&P!{p&:!%zW%e!};09cO4fKO6Q9hfW!~;&d!~;3!sn0!#K+/gO4S:A!t#'!}U%!~K,!#^p,:!'3K'!~1%!~/1g!~/5BQ!~/+eQ1hQ!}l%!}j~!}jb!'?A,!'>M[!'+'N6>Q74!}O8!';Xu!}F$7!'Fr%Q!':}\!|j%C!x_3!|g$DO2Q:CQ:?Q:@Q:Dp!%RZ%!|m%U!$-/~!$-/S1TQ:B!zV'9!|c&g!|c2G!|c1g!|c3!sd%A!|H9i!|H1f0!|@3i!|@5E!|@+:<!sU'S:F!#G`~!#G`Q!|8&!'5_+!'=1E!$,wD6I!$,w2!';:V!tq13Q!':ZBS:Gf!wN33eO4!{#&!wg2!#Cg$!%Cq$!{7$TO7p!{7~!{7VE!{1$e!z:0!{/$C!{/1i!{/2:A!{#7j!{#Cj!{#5HQ!zl~!zlgO!zlgP!zl4!';4UQ!z<%j!z<;j!z<74!z<+S!z<~!z<YH!z<'j!z<2?!z<1j!z<7O;!z>1!#cR%f0Q!#fD1M!zT1Q!#f?3P!sG3fO3S:I!#@@3!#WJ%!t#':<!t8$S:J!tK0eO3Q!sc4!t95!{g+K!sD,FQ!sr-!#P=2U!u15f0Q!#h6&i3H1lpB013HQ59!tp'9Q!#ff0:7Q9lO3S:L!uw/:KQ9nO3S:MO2g032?S:N!vw'!#C~,7?g032]g033=g033`p!#l-/p!#kZ-:OO4S:Pg034AQ!#hG/:Qg034`S:R!t1$PQ:9fWO4Q!tA&PQ:9Q:QfWp+01eO6O6Q59Q:LQ:M!sI'!&`3/Q!t8%SQ9lQ!sy&SQ:!,CE$!sV&S!um%fSp+01f!sy$:N!us/!xo0!su$TQ9n!su$!sK'TQ:KfO!sz&!s;/Q9nfOp+01lO6O6O4O4Q9mfOO6!#S?&!{,%O4O9i3I3Hl!$P2$Ii3J3Hd!s3%Ji3K3B11!x,$Ki3L3B10!s3$L!$ev$!#qY,12!s/$!#qw&i3M2B9!sR$M!sR+1!sR;N2B8!sR$N!sREO2B7!sR$O!sREP2B!#sw$P!sREQ2B5!sR$Q!sRER2B!&jb$R!sRES2B!&kD$S!sRET2B!}S$3T!sREU2B!w_%U!sR=i3V3AFr!x;$Vi3W:vw!'Fc-3Wi3X:vw!'Fc-3Xi3Y8vw!'Fc+3Yi3Z7vw!'Fc'3Zi3[4vw!'FP$3[i3\8!$TR&!s8$\i3]7vw!'FJ'3]i3^6vw!'F8&3^i3_9vw!'F8,3_i3`>vw!'Ij23`i3a<!s>&!'Ij'3ai3b=!uC+!'Ff&3bi3c9vw!'J%,3ci3d!uE$!'J%&3di3e:vw!'G3-3ei3f!s_%!'F{&3fi3g;!s9$!'F{+3gi3h7!s;$!'F{$3hi3i8vw!'F{+3ii3j9vw!'F{,3ji3k;!sK&!'F{&3ki3l:vw!'Fi-3li3m6vw_cu!t=%mi3n:vw_cfg!v{+ni3o;vw_pro!s;,oi3p!s_$!'G$$3pi3q7!sK&!s7$q!'FtYKn30!~B,K113q13p13o13n13m13l13k13j13i13h13g13f13e13d13c13b13a13`13_13^13]13\13[13Z13Y13X!z@$r2W!#}l$r!&M<;mfq!&M<C!&gv,rO!$yK-1m!#|u71o!&M<FmO!$yK<!&%1$!#|_/83!$y'4ei3s:a!'Pl/3si3t>a!'Ol33ti3u8a!'O[,3ui3v6a!'Rz'3vi3w>a!'Rz33wi3x<a!'Rz13xi3y5a!'RU&3yi3z:a!'R3/3zi3{=a!'PA23{i3|9af!|W$ed!s9$|i3}9a!'So-3}i3~8a!'So,3~i40:a!'Py/40i416a!'Py'41i42!so%!||'42i43;a!'Py043i447a!'Py+44i458a!'Py,45i469a!'Py-46i47;a!'Py047i488a!'Py,48i49:a!'Py/49i4:5a!'Py&4:i4;9a!'Py-4;i4<6a!'Py'4<i4=7a!'Py+4=!|uXJ!#<8-J114=14<14;14:14914814714614514414314214114013~13}13|13{13z13y13x13w13v13u13t13s!&k'27@f>O6g035<!s2%2O6i4>2AF!u8$>i4?3Hl4!s3$?i4@3Hd!s3%@!#>4B!#>TC4A3H!y'&A!sSEB2!tG&B!s8$|O:!#3$56`!,%i86^Q6_O8Q6eO8!#L:$s!s+$!,Pr$wO;Q1?!~w5fi!~t56X!$0K<!&bp,!$0E7!sF%O!%@<+!t9-j!+E]/1!$/y-f1O4O5!$/u9f1O4Q1IQ3^!#4I9M!sQ13_!#Jv;f!&6]1!&dg$O!%?e:fj!&wy$<!&n'%!&++5fl!+^cB!&'}If!&'zAf!&'w2!,N@'!t[/!w%03!w%03!w%4J!ty3k!ty<O!ty0k!ty4R!ty0k!vt,!x>75O!+_3=!sD%!+_2<!sF%_O!%<|:fn!&ym$!wz'!%zU5fp!wzC!+LH0:U!w}>!%zNAfn!w};!v547O4Q!t92!t6-8!#zW0f!&c'4P!sS2P!sS2O!&:`8f9!t$2p!t$?9!t$2!sS&!wO7r!&{8$!wO'r!wO6t!wO777!|><78!w2476!v}?!uM-;O4!sf5!u@-<!uP2!+[f$!+jk'u!&}[$=O!+jk3=!|u0=O4O5S:V!ud6w!&N;$!&|<&!+iS&uf=Q!'`y1=!uJ$!$??2fvQ:VO3S:W!|f9=O!'\j3t!{/1XO3S:Y!sd-W!vA0tO4S:ZO3S:[!vD;=!vD2!sY$\O3S:]O2S:^O2f9Q59Q:YQ:^f5!s1$[Q:]f1f0!'p[+!u8:Q:VO4Q:X!{j:!sE&Z!x2<!sG&\!y$'eO9i4C2K!#<D$Ci4D2K3!s2$D!#<|DE2K!wn$4E!sREF2K1!sR$F!sRC!s+$z!s+$xO:i4G3N!'hq$4Gf0O1n10213712>!$I=$1381112!%#J$!#am$>i4H2HhpB214H!s+%i4I3Hd!sK$4Ii4J2!s2&JO;i4K2d1!s4$KO;!}_63>Q1DQ3AO8ei4L4H!,X2%4Li4M3Hd!uM%M!uM?2!uM'!$Lz$!,F-%!s+$?!s^-12A!s^%12412!+>6$@!sF9A124f0O!u,$2!$;d$Ai4N4Hcur!uA$Ni4O4Hbud!s4$O!tR%i4P3Hpc!s9$P!te,4O!s+$P!u9=i4Q5H!#Tk$214Qi4R3Hn!#F~$Ri4S3Hn!#CI$Si4T3Hob!s3$Ti4U3Han!s3$Ui4V3Hsm!s3$Vi4W3Hn!sM%Wi4X2Hl!s2$Xi4Y2Hd!s2$Y!#G:38i4Z7li_dinvi4[6li_libi4\5li_nbi4];li!#I\'i4^:li!#M{&i4_<li!#L{+i4`8li!#Km$i4a9!s2$fail!#R=/8114Z14[14\14]14^14_14`14a!tq$Qi4b3HLI!s3$bi4c2d!{'$4ci4d1X!s1$di4e2!ua&eo").
Qed.

  (** the frame loop: fuel = step_max - budget is exact; [unrD] is never reached *)
  Lemma run_framesD_L : forall fuel nb X (d0 : DS), LI nb d0 -> Z.of_nat fuel = d_step_max d0 - d_budget d0 ->
    dspecL (atQ X d0) (run_framesD ps_so set_so_ps TGT fuel)
           (stQ X (fun d' => LI nb d' /\ loop_live d' = false /\ d_step_max d' = d_step_max d0 /\ d_prog d' = d_prog d0)).
  Proof.
    induction fuel as [|f IH]; intros nb X d0 HLI Hfuel; cbn [run_framesD].
    - eapply bind_Q; [apply getD_Q|]. destruct (loop_live d0) eqn:E.
      + exfalso. unfold loop_live in E. apply andb_prop in E. destruct E as [_ E]. apply Z.ltb_lt in E. cbn in Hfuel. lia.
      + eapply resQ_stQ; [apply ret_Q|]. split; [exact HLI| split; [exact E| split; reflexivity]].
    - eapply bind_Q; [apply getD_Q|]. destruct (loop_live d0) eqn:E.
      + eapply bind_stQ; [apply frame_iterD_L; [exact HLI| exact E]|]. intros u d1 (L1 & B1 & S1 & P1).
        eapply stQ_weaken; [apply IH; [exact L1| rewrite B1, S1; lia]|]. intros d (L2 & E2 & S2 & P2).
        split; [exact L2| split; [exact E2| split; congruence]].
      + eapply resQ_stQ; [apply ret_Q|]. split; [exact HLI| split; [exact E| split; reflexivity]].
  Qed.

  (** dsl_unreached: the pure walk then at most one line; afterwards pc = prog_len *)
  Lemma dsl_unreachedD_L : forall nb X (d0 : DS), LI nb d0 -> loop_live d0 = false ->
    dspecL (atQ X d0) (dsl_unreachedD ps_so set_so_ps TGT)
           (stQ X (fun d' => dinv d' /\ d_alloc_n d' = d_alloc_n d0 /\ d_arena d' = d_arena d0 /\ d_blocks d' = d_blocks d0
                           /\ d_h d' = d_h d0 /\ d_t d' = d_t d0)).
  Proof.
    intros nb X d0 HLI Hdead. destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf]. pose proof (di_wf _ Hd) as W. 
    unfold dsl_unreachedD. cbn [dtD_limits zlib_targetDP zlib_targetD].
    eapply bind_Q; [apply getD_Q|].
    destruct (Z.leb_spec (zlength (d_prog d0)) (d_pc d0)) as [Hge|Hlt].
    - eapply resQ_stQ; [apply ret_Q|]. split; [exact Hd| repeat split; reflexivity].
    - (* the walk *)
      pose proof (vw_cur _ W) as Hcur. pose proof (vw_prog _ W) as HB.
      destruct (uloop_fun_total (length (d_prog d0)) 0 d0 HB ltac:(lia) ltac:(unfold zlength; lia)) as [[n d1] E1].
      pose proof (uloop_fun_frame _ _ _ _ _ HB ltac:(lia) E1) as ([Ueq Upc Ucur] & Un & Uend).
      assert (Hc1 : 0 <= d_op_off d1 <= d_pc d1 /\ d_pc d1 <= d_fe d1 <= zlength (d_prog d0)).
      { destruct Ucur as [E|C]; [rewrite E; lia| lia]. }
      eapply bind_Q.
      { intros d s mo [-> HG]. rewrite unreached_loopD_eq, E1. cbn. split; [reflexivity|]. split; [reflexivity|].
        rewrite Ueq. unfold dheld, held. cbn. exact HG. }
      destruct (Z.eqb_spec n 0) as [->|Hn].
      + eapply resQ_stQ; [apply ret_Q|]. rewrite Ueq. cbn. split; [| repeat split; reflexivity].
        destruct Hd as [W' L A H00]. destruct W'; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      + set (g := fun d : DS => sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + n)) (d_n_fail d + n)) true).
        assert (Hd2 : dinv (g d1)).
        { subst g. rewrite Ueq. pose proof (vw_prog_len _ W). pose proof (vw_budget _ W).
          destruct Hd as [W' L A H00]. destruct W'; constructor; [constructor| | | | |]; cbn in *; try assumption; unfold zlength in *; try lia. }
        eapply bind_Q; [apply (modify_Q g); rewrite Ueq; reflexivity|].
        eapply bind_Q; [apply getD_Q|].
        eapply resQ_stQ; [apply dsl_vnote_v_L|].
        match goal with |- context [vnote_upd Lz false ?l (g d1)] => pose proof (vnote_upd_vf Lz l (g d1) Lz_line_239 Lz_out_max) as V end.
        split.
        * eapply (dinv_vf 1 0 0 (g d1)); [exact Hd2| exact V| lia| lia| lia| | |];
            subst g; rewrite Ueq; cbn; pose proof (vw_prog_len _ W); pose proof (vw_budget _ W); unfold FRAME_OUT, zlength in *; lia.
        * rewrite (vf_alloc_n _ _ _ _ _ V), (vf_arena _ _ _ _ _ V), (vf_blocks _ _ _ _ _ V), (vf_h _ _ _ _ _ V), (vf_t _ _ _ _ _ V).
          subst g. rewrite Ueq. cbn. repeat split; reflexivity.
  Qed.

  Lemma dsl_zalloc_stQ : forall X (d0 : DS) n (K : DS -> Prop), dinv d0 -> libinv d0 ->
    (forall d', dinv d' -> (d' = d0 \/ exists p, d' = zalloc_push Lz n p d0) -> K d') ->
    dspecL (atQ X d0) (dsl_zalloc raw_malloc Lz n) (stQ X K).
  Proof.
    intros X d0 n K Hd Hl HK. eapply dspecL_post; [apply dsl_zalloc_L; [exact Hd| exact (li_facts _ _ _ _ AM _ Hd Hl)]|].
    intros b d s mo [(-> & Hok & -> & HG)|(-> & Hok & p & -> & HG)]; split; auto.
    - apply HK; [| right; eexists; reflexivity]. apply dinv_zalloc_push; auto.
  Qed.

  Lemma rinitD_L : forall nb X (d0 : DS) config payload repeats terse step_max,
    inputs_ok config payload -> 1 <= repeats <= 4 ->
    (step_max = 1024 \/ step_max = 4096 \/ step_max = 16384 \/ step_max = 65536) ->
    ginv nb d0 -> d_arena d0 = [] ->
    dspecL (atQ X d0) (rinitD TGT config payload repeats terse step_max)
           (stQ X (rinit_post (d_alloc_n d0) config payload repeats terse step_max)).
  Proof.
    intros nb X d0 config payload repeats terse step_max IO Hr Hs G Har. unfold rinitD.
    eapply bind_Q; [apply getD_Q|].
    (* NEVER let [cbn] see TGT unapplied to a projection: it would normalise op_mutateD.  Expose the limits first. *)
    cbn [dtD_begin dtD_limits zlib_targetDP zlib_targetD].
    set (d1 := fresh_dstate _ config payload repeats terse step_max (d_out d0) (d_sched32 d0) (d_alloc_n d0) (d_arena_calls d0) (d_blocks d0) (d_t d0)).
    assert (Hd1 : dinv d1) by (subst d1; eapply dinv_fresh; eauto; eapply (SpinePure.ginv_blocks zstepD zkill_def zkill_inf libinv AM); eauto).
    assert (Hl1 : libinv d1) by (subst d1; eapply libinv_fresh; eauto).
    assert (HE1 : slots_empty d1) by reflexivity.
    eapply bind_Q.
    { apply dspecL_put. intros d s mo [-> HG]. split; [reflexivity|]. split; [reflexivity|].
      eapply QD_held; [| exact HG]. subst d1. unfold held. rewrite Har. reflexivity. }
    unfold z_beginD.
    set (Q := fun d : DS => d_budget d = 0 /\ d_step_max d = step_max /\ d_prog d = payload /\ d_cfg d = config /\ d_repeats d = repeats
                          /\ d_terse d = terse /\ d_alloc_n d = d_alloc_n d0 /\ d_out_bytes d = 0 /\ d_n_chk d = 0 /\ d_n_fail d = 0 /\ d_pc d = 0
                          /\ libinv d /\ slots_empty d).
    assert (HQ1 : Q d1) by (subst Q d1; cbn [fresh_dstate d_budget d_step_max d_prog d_cfg d_repeats d_terse d_alloc_n d_out_bytes d_n_chk d_n_fail d_pc]; repeat split; try reflexivity; assumption).
    assert (QZ : forall d n p, Q d -> Q (zalloc_push Lz n p d)).
    { intros d n p. subst Q. cbv beta. intros (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & QL & QE).
      split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]]];
        [.. | exact (libinv_zalloc_push d n p QL) | revert QE; unfold slots_empty, zalloc_push; destruct d; cbn; intros QE; exact QE];
        revert Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11; unfold zalloc_push; destruct d; cbn -[Z.add Z.of_N N.add N.succ]; intros; assumption. }
    assert (QT : forall d t, Q d -> Q (sd_t d t)).
    { intros d t. subst Q. cbv beta. intros (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & QL & QE).
      split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]]];
        [.. | exact (libinv_empty_t d t QL QE) | revert QE; unfold slots_empty; destruct d; cbn; intros QE; exact QE];
        revert Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11; destruct d; cbn; intros; assumption. }
    assert (STEP : forall (d : DS) n X', dinv d -> Q d ->
      dspecL (atQ X' d) (dsl_zalloc raw_malloc Lz n) (stQ X' (fun d' => dinv d' /\ Q d'))).
    { intros d n X' Hd HQ. apply dsl_zalloc_stQ; auto; [subst Q; cbv beta in HQ; tauto|]. intros d' Hd' [->|[p ->]]; auto. }
    eapply bind_stQ; [apply STEP; [exact Hd1| exact HQ1]|]. intros a d2 [Hd2 HQ2].
    eapply bind_stQ; [apply STEP; [exact Hd2| exact HQ2]|]. intros b d3 [Hd3 HQ3].
    eapply bind_stQ; [apply STEP; [exact Hd3| exact HQ3]|]. intros c d4 [Hd4 HQ4].
    eapply bind_stQ; [apply STEP; [exact Hd4| exact HQ4]|]. intros w d5 [Hd5 HQ5].
    unfold tput. eapply resQ_stQ; [apply modify_Q; reflexivity|].
    match goal with |- rinit_post _ _ _ _ _ _ (sd_t d5 ?t) => pose proof (QT d5 t HQ5) as HQ6; set (d6 := sd_t d5 t) in * end.
    assert (Hd6 : dinv d6) by (subst d6; destruct Hd5 as [W L A H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn; assumption).
    clearbody d6. subst Q. destruct HQ6 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & HL6 & HE6).
    destruct G as [GL GH GS GA GNB].
    unfold rinit_post. rewrite E1, E2, E3, E4, E5, E6.
    split; [| repeat apply conj; try reflexivity].
    - constructor; try assumption; rewrite ?E1, ?E2, ?E7, ?E8, ?E9, ?E10; unfold ARM_TICKS_MAX, FRAME_OUT, NB_MAX in *; try lia.
    - unfold loop_live. rewrite E11, E3, E1, E2. reflexivity.
  Qed.
  Lemma summaryD_L : forall X (d0 : DS) rep,
    dspecL (fun d s mo => d = d0 /\ QI (map snd (d_blocks d0) ++ X) Pdsl s mo /\ callerX X)
           (summaryD ps_so set_so_ps TGT rep) (resQ X tt (summary_state rep d0)).
  Proof.
    intros X d0 rep. unfold summaryD. eapply bind_Q; [apply summary_clear_L|].
    eapply bind_Q; [apply getD_Q|]. unfold emit_raw.
    eapply bind_Q; [apply modify_Q; reflexivity|].
    eapply conseq_Q; [apply emitD_L| reflexivity| reflexivity].
  Qed.

  Lemma rbodyD_L : forall nb X (d0 : DS) config payload repeats terse step_max rep,
    rinit_post nb config payload repeats terse step_max d0 ->
    dspecL (atQ X d0) (rbodyD raw_free ps_so set_so_ps TGT rep) (stQv X (fun _ d' => rbody_post nb d')).
  Proof.
    intros nb X d0 config payload repeats terse step_max rep (HLI & HB & HS & HP & HC & HR & HT & HLL). unfold rbodyD.
    pose proof (di_wf _ (li_dinv _ _ _ HLI)) as W. pose proof (vw_budget _ W) as Hbud.
    eapply bind_Q; [apply getD_Q|].
    eapply bind_stQ; [apply (run_framesD_L _ nb); [exact HLI| rewrite Z2Nat.id; lia]|]. intros u1 d1 (L1 & E1 & S1 & P1).
    eapply bind_stQ; [apply (dsl_unreachedD_L nb); [exact L1| exact E1]|]. intros u2 d2 (Hd2 & A2 & Ar2 & B2 & Hh2 & T2).
    assert (Hl2 : libinv d2) by (eapply (li_vm _ _ _ _ AM); [exact (li_lib _ _ _ L1)| exact Hh2| exact T2| exact B2]).
    eapply bind_stQ; [apply teardownD_L; split; [exact Hd2| exact Hl2]|]. intros u3 d3 ([Hd3 Hl3] & (A3 & Ar3 & T3) & HE3).
    cbn [dtD_end zlib_targetDP zlib_targetD]. unfold z_endD, tput.
    pose proof (libinv_empty_t d3 zt_init Hl3 HE3) as Hl4.
    eapply bind_Q; [apply modify_Q; reflexivity|].
    eapply dspecL_bind; [apply arena_releaseD_L|]. intros []. cbv beta.
    eapply bind_Q; [apply summaryD_L|].
    eapply bind_Q; [apply getD_Q|].
    eapply resQ_stQv; [apply ret_Q|].
    (* the pure bookkeeping *)
    pose proof (li_alloc_n _ _ _ L1) as HA1. pose proof (li_step_max _ _ _ L1) as HSM1.
    pose proof (vw_budget _ (di_wf _ (li_dinv _ _ _ L1))) as HB1.
    unfold rbody_post, summary_state. cbn -[Z.add Z.mul summary_lineD ARM_TICKS_MAX].
    split; [| split; [| split; [exact HE3| split; [reflexivity|]]]].
    - destruct Hd3 as [W3 L3 A3' H003]. destruct W3; constructor; [constructor| | | | |]; cbn -[Z.add Z.mul Z.pow summary_lineD]; try assumption; try lia.
      constructor.
    - revert Hl4. destruct d3; cbn. intros Hl4. libvm Hl4.
    - unfold ARM_TICKS_MAX in *. rewrite A3, A2. lia.
  Qed.

  Lemma run_repeatsD_L : forall k nb X (d0 : DS) rep config payload repeats terse step_max status any_failed,
    inputs_ok config payload -> 1 <= repeats <= 4 -> step_max_ok step_max ->
    ginv nb d0 -> d_arena d0 = [] -> nb + 2^22 * Z.of_nat k + 2^23 <= NB_MAX ->
    dspecL (atQ X d0) (run_repeatsD raw_free ps_so set_so_ps TGT k rep config payload repeats terse step_max status any_failed)
           (stQv X (fun _ d' => exists nb', ginv nb' d' /\ d_arena d' = [])).
  Proof.
    induction k as [|k IH]; intros nb X d0 rep config payload repeats terse step_max status any_failed IO Hr Hs G Har Hroom; cbn [run_repeatsD].
    - eapply resQ_stQv; [apply ret_Q|]. exists nb. auto.
    - eapply bind_stQ; [apply (rinitD_L nb); try assumption|]. intros u1 d1 R1.
      eapply bind_stQv; [eapply rbodyD_L; exact R1|]. intros [failed saw] d2 (Hd2 & Hl2 & HE2 & Har2 & HA2).
      pose proof (di_wf _ Hd2) as W2.
      apply (IH (nb + 2^22)); try assumption.
      + destruct G as [GL GH GS GA GNB]. constructor.
        * exact Hl2.
        * exact HE2.
        * exact (vw_sched32 _ W2).
        * pose proof (vw_alloc_n _ W2). rewrite ARM_TICKS_rep in HA2. lia.
        * unfold NB_MAX in *. lia.
      + lia.
  Qed.

  Theorem target_runD_specL : forall X bitmap config payload,
    inputs_ok config payload -> 0 <= bitmap < 2^32 -> callerX X ->
    mspecL LBUDGET (QI X Pdsl) (target_runD raw_free ps_so set_so_ps TGT bitmap config payload)
           (fun r s mo => exists J, QI (J ++ X) Pdsl s mo).
  Proof.
    intros X bitmap config payload IO Hbm HX. unfold target_runD.
    set (c0 := nth 0 config 0). set (repeats := 1 + c0 mod 4).
    set (step_max := Z.shiftl _ _). set (d0 := init_dstate _ _ _ _).
    pose proof (Z.mod_pos_bound c0 4 ltac:(lia)) as Hm.
    assert (G0 : ginv 0 d0).
    { subst d0. unfold init_dstate. constructor; cbn; [| reflexivity| lia| lia| unfold NB_MAX; lia].
      apply (li_init _ _ _ _ AM); cbn; [| reflexivity].
      rewrite repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. reflexivity. }
    eapply mspecL_bind.
    - eapply mspecL_pre.
      + exact (run_repeatsD_L (Z.to_nat repeats) 0 X d0 0 config payload repeats (Z.testbit c0 2) step_max 0 false
                 IO ltac:(subst repeats; lia) (step_max_of_scale c0) G0 eq_refl ltac:(subst repeats; unfold NB_MAX; rewrite Z2Nat.id; lia) d0).
      + intros s mo HG. split; [reflexivity|]. split; [| exact HX]. subst d0. unfold QD, held, init_dstate. cbn. exact HG.
    - intros [st d'] . cbn [fst snd]. apply mspecL_ret. intros s mo [[nb' [G' Har']] [HG _]].
      exists (held d'). exact HG.
  Qed.

End SpineL.
