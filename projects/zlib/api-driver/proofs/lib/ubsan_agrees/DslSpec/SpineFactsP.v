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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KLink KEv KEvP ModelInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts DslLogic VmRep CapsD ArmSpec DslPrimDFacts DslRunDFacts SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require RefuseDFacts.   (*             patch 13x's serializer refusal *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_SpineFactsP () := KReplay.lz_vm "#$`#I47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Malloc8ProgDeps4bptrI!soV7DslSpec6DState6dstate00I8!srYZlib2zt!sga4zobj00!uF_9SpinePure2LI!wJ45Logic2eq!wd?bool!wdY!tS'7DslRunD9loop_liveK!t<A1!t<_8Dsl!uN$6dspecP!v]W4!xz$P!xz%!s,%!vA?unit!vAa=DslPrimDFacts3atG!w7g;frame_iterDC!u}b5ps_so!slc9set_so_ps!xQcZlibD=zlib_targetDP!sy_<!vQ&!wF%stG!|983and!xWa!#3g%8d_budgetC56Stdlib6ZArith6BinInt1Z3addK!#6O>2!sD=8positive03!tzf:d_step_max!stf6d_prog!#5'^7ArmSpec4dinv00!va<2le!v`@!#3m_!#6X+6NB_MAX!wUG2!v_f9d_alloc_n!yR=mulC!w#f=ARM_TICKS_MAX!u2f;d_out_bytes!wCi9FRAME_OUT!tmf7d_n_chk!~?in_failC!#9+:9andb_prop!x6=ltb!tZf4d_pc!#7`]relim7zlength!||>!#4{<6ltb_lt!uB_5VmRep6vw_cur!{Cg5di_wf!xYiop_off!wqife!uT`!#:f%4hdrZ!#@@<prod00K!#D=:1K!s`A!#68i8dinv_hdrK!#J:@2I4!yo&9micromega:ZM!s1';!z+%!tU$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@2!sD@1I!sD?!wF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!t<<4kind!u|8!t\35!sJF4K!u$L!tA77EnvRing5PExpr!sI8!st13Op2!wk8!sp2!#D3G!yA>unit!vCH3!sj<6option!|[F!uK$5!x?<8B!t;&!sH6!{l-CZ!sT$Checker_sound!sXA=!sX0C!z|<4find!#7ke5s!#7lb!so-!#=PX!#Db2s!#:Bf!#Q[06bind_!#Q^g:!#Q^$hd!#Q]X!su'8DslMonad5bind!sqd!ua$6modify!wJj!#OZ%!#?Zesd_nbits!vNh2MD!#EZ<eqbC:!t3U6Common3Dsl6!xU%9DSL_OP_VM!yJg8dsl_vopD!vljste!#W;`!#Jb+!sqd!uZ,tD!st$!wd,N!wd+Nat1N6modulo!x+<4to_N!tYg7dtD_o!uMjaccount!z3=4of_N!z4W!t9';SpineFactsP6!#EF$<!#3k+!#4d`!#5]08!#3#$!syo5dhel!#:#_!#R~,dinv_bump!sv_!#^\/7hdrZ!#:6a!#O4$7vw_progC!#KN66eq_ind!y:<8eqb_spec!#LT;7reflec!#eqa!ur08bind_stG!#k[ivf00!{Nr;!#5o&_vf!wie9vw!#:Te!uh,7!zN$vf!xE<>pow_pos_nonneg!#:6<pow!#ez74True!#aL=:pow!t'&!yP<:comparison!sp>7!sL%e!#P'J5!sOK7!#IoD5!sIE!#J]E7!#dN=N!#c4`!#41,lib!xc&!#93^!#ZU&li_vmI!#?x`8Dsl!#h\$handle!#lBg3d_h!smit!#|8=N!#n>klocks!#5plresG_s!#tg`!#Lf&d_cfg!sof9d_repeat!#C`iters!#O?f6d_n_o!#h6f:d_n_liberr!y,in_skip!srf<d_saw!tjm9d_last_rc!tki!#pS$ba!x?h8d_digest!{dirng!zoiarena!zoiliv!vHg=!tc&_calls!tii!#Rgb!vN,n!sqj9d_sched32!#wK=!#|>g=!#vQ$written!$1W9x!#9'g5!t9$!#u#;3app!#mh73and01K!tO^!$450!#n<i!#M1$pcfe!#aI5;ZifyClasses7rew_iff!sMB5mkrel!#L:77iff_sym!x{34Znat3N2Z7inj!t1$!sG;9i!#G8C8max!#M#6!xs&or!#kb7!#ey51!#E~J4!#E8=3Pol!#hH-!$&^53!vJ83no!#K2i:!xO$!#Z+c!#Lw$8vw!sq&!#Nmp9!#P`&v!uki5dinv2!$0,f9arm_frame!#QZs9z!vj$D_G!#]p?_lt!}&B;!}Q&_rev!#L:?1!soB9not_morph!#osE7!|p85Fals!#Jia!wB';ARM_OUT!$0Fb!sv'8arm_room!}%88!#Ya$_r!zAi;!#`n%_fun!#9me8d_failed!yB<2leI!~?d5vm_wf!$C,-5Lists7ListDef6Forall!$CN=3nat00!#;f;6!$/g%!#Qqk_kind!suk3h_n!xmi=!xm+ram!#Da_!#dE04!#dDl<dinv_!tv&!$3|<of_nat!#=&75Nat!#=ME6inj_le!si>!#=o,!wDinorm_rc_case!#kug7!sx&!zwlDSL_OK!~xf7s!#SNk9s!#O$m:s!#Qb+!vSeBytes8fnv_fol!~Nl:DSL_LIBERR!uhf=s!#UDq;s!#X#o9s!#X$&!#=uE6!#;k;transC5!#?N'!#?F%6IntDef!#tf&!#:E19!#:E$Def!#wV;9!#3y$!sj%to_N!t2>3add!#p?;sym!#=ZpD_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

Section SpineP.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable libinv : DS -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf libinv.
  (** op 27 (mutate) is CONCRETE ([op_mutateD]); its model contract has the shape of [am_specP] and is proved in
      DslSpec/MutateFacts.v from the [li_*]/[ak_*] fields — a hypothesis of this section until then *)
  Hypothesis H27 : forall (d : dstate bptr zt zobj) (X : list bptr), dinv d -> libinv d -> arm_room d ->
    mspecP (GI (dheld d ++ X)) (@op_mutateD PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).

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

  (** an [mspecP] fact about [m d0] read as a pointwise [dspecP] triple *)
  Lemma at_mspecP : forall {A} (m : MDP A) X (d0 : DS) (Q : A * DS -> assn PState),
    mspecP (GI (dheld d0 ++ X)) (m d0) Q -> dspecP (atG X d0) m (fun a d s mo => Q (a, d) s mo).
  Proof. intros A m X d0 Q Hm d s mo [-> HG]. eapply etwfP_mono; [exact (Hm s mo HG)|]. intros [[a dd] s'] mo'; cbn; auto. Qed.

  (* ----------------------------------------------------------------- *)
  (** *** the destructor dispatch and dsl_hclear *)
  (* ----------------------------------------------------------------- *)
  Lemma z_killD_G : forall X (d0 : DS) slot e, dinv d0 -> libinv d0 -> nthN slot (d_h d0) h_empty = e ->
    dinv (hclr slot d0) ->
    dspecP (atG X (hclr slot d0)) (KILL (h_kind e) (h_p e) (h_n e)) (stG X (fun d' => dinv2 d' /\ kill_frame (hclr slot d0) d')).
  Proof.
    intros X d0 slot e Hd Hl He Hdc. unfold z_killD.
    assert (KF0 : kill_frame (hclr slot d0) (hclr slot d0)) by (split; [destruct d0; reflexivity| apply incl_refl]).
    assert (NL : lib_payload (h_p e) = false -> libinv (hclr slot d0)) by (intros Hp; apply (li_clear _ _ _ _ AM); [exact Hl| rewrite He; exact Hp]).
    destruct (h_p e) as [[bs|bs|z ds|z st]|] eqn:Ep.
    - eapply resG_stG; [apply ret_G|]. split; [split; [exact Hdc| apply NL; reflexivity]| exact KF0].
    - eapply resG_stG; [apply ret_G|]. split; [split; [exact Hdc| apply NL; reflexivity]| exact KF0].
    - eapply dspecP_post; [apply at_mspecP|].
      + replace (dheld (hclr slot d0)) with (dheld d0) by (destruct d0; reflexivity).
        apply (ak_specP_def _ _ _ _ AM); [exact Hd| exact Hl| rewrite He; exact Ep].
      + intros [] d s mo (HG & H1 & H2 & H3); cbn in *. split; [split; [split; assumption| exact H3]| exact HG].
    - eapply dspecP_post; [apply at_mspecP|].
      + replace (dheld (hclr slot d0)) with (dheld d0) by (destruct d0; reflexivity).
        apply (ak_specP_inf _ _ _ _ AM); [exact Hd| exact Hl| rewrite He; exact Ep].
      + intros [] d s mo (HG & H1 & H2 & H3); cbn in *. split; [split; [split; assumption| exact H3]| exact HG].
    - eapply resG_stG; [apply ret_G|]. split; [split; [exact Hdc| apply NL; reflexivity]| exact KF0].
  Qed.

  Lemma dsl_hclear_G : forall X (d0 : DS) slot, dinv d0 -> libinv d0 ->
    dspecP (atG X d0) (dsl_hclear KILL slot) (stG X (fun d' => dinv2 d' /\ hclear_rel slot d0 d')).
  Proof.
    intros X d0 slot Hd Hl. unfold dsl_hclear.
    eapply bind_G; [unfold handle_at; apply pure_G; reflexivity|]. cbn [fst snd].
    destruct (Z.eqb_spec (h_kind (nthN slot (d_h d0) h_empty)) 0) as [E|NE].
    - eapply resG_stG; [apply ret_G|]. split; [split; [exact Hd| exact Hl]| left; split; [| reflexivity]].
      rewrite nthN_nth in *. destruct (Nat.ltb_spec (N.to_nat slot) (length (d_h d0))) as [Hlt|Hge].
      + apply (proj1 (Forall_forall _ _) (di_h0 _ Hd)); [| exact E]. apply nth_In. exact Hlt.
      + apply nth_overflow. lia.
    - eapply bind_G; [apply modify_G; reflexivity|]. fold (hclr slot d0).
      eapply stG_weaken; [eapply z_killD_G; [exact Hd| exact Hl| reflexivity| apply dinv_clear_slot; exact Hd]|].
      intros d [H1 H2]. split; [exact H1| right; auto].
  Qed.

  Lemma clear_kindD_G : forall X (d0 : DS) k, dinv2 d0 ->
    dspecP (atG X d0) (clear_kindD TGT k) (stG X (fun d' => dinv2 d' /\ td_keep d0 d')).
  Proof.
    intros X d0 k [Hd Hl]. unfold clear_kindD. eapply bind_stG.
    - apply (mrep_stG _ X (fun _ d => dinv2 d /\ td_keep d0 d)); [| split; [split; [exact Hd| exact Hl]| apply td_keep_refl]]. intros j d Hj [[Hdj Hlj] Kj].
      eapply bind_G; [unfold handle_at; apply pure_G; reflexivity|]. cbn [fst snd].
      destruct (h_kind (nthN j (d_h d) h_empty) =? k).
      + eapply stG_weaken; [apply dsl_hclear_G; [exact Hdj| exact Hlj]|]. intros d' [H1 H2]. split; [exact H1|].
        eapply td_keep_trans; [exact Kj| eapply hclear_rel_keep; exact H2].
      + eapply resG_stG; [apply ret_G| split; [split; [exact Hdj| exact Hlj]| exact Kj]].
    - intros _ d1 H1. eapply resG_stG; [apply ret_G| exact H1].
  Qed.

  Lemma clear_kinds_descD_G : forall X k (d0 : DS), dinv2 d0 ->
    dspecP (atG X d0) (clear_kinds_descD TGT k) (stG X (fun d' => dinv2 d' /\ td_keep d0 d')).
  Proof.
    intros X k. induction k as [|k IH]; intros d0 Hd; cbn [clear_kinds_descD].
    - eapply resG_stG; [apply ret_G| split; [exact Hd| apply td_keep_refl]].
    - eapply bind_stG; [apply clear_kindD_G; exact Hd|]. intros _ d1 [H1 K1].
      eapply stG_weaken; [apply IH; exact H1|]. intros d [H2 K2]. split; [exact H2| eapply td_keep_trans; [exact K1| exact K2]].
  Qed.

  Lemma teardownD_G : forall X (d0 : DS), dinv2 d0 ->
    dspecP (atG X d0) (teardownD TGT) (stG X (fun d' => dinv2 d' /\ td_keep d0 d' /\ slots_empty d')).
  Proof.
    intros X d0 Hd. unfold teardownD. eapply bind_stG; [apply clear_kinds_descD_G; exact Hd|]. intros _ d1 [H1 K1].
    eapply bind_stG.
    - apply (mrep_stG _ X (fun i d => dinv2 d /\ td_keep d0 d /\ length (d_h d) = 16%nat /\ forall j, (j < i)%N -> nthN j (d_h d) h_empty = h_empty)).
      + intros j d Hj ([Hdj Hlj] & Kj & Lj & Ej).
        eapply stG_weaken; [apply dsl_hclear_G; [exact Hdj| exact Hlj]|]. intros d' [H2 H3]. split; [exact H2|].
        destruct (hclear_rel_slots _ _ _ H3) as (S1 & S2 & S3).
        split; [eapply td_keep_trans; [exact Kj| eapply hclear_rel_keep; exact H3]|]. split; [rewrite S3; exact Lj|].
        intros j' Hj'. destruct (N.eq_dec j' j) as [->|NE]; [exact S1|]. rewrite (S2 _ NE). apply Ej. lia.
      + split; [exact H1|]. split; [exact K1|]. split; [exact (vw_h_len _ (di_wf _ (proj1 H1)))| intros j Hj; lia].
    - intros _ d2 (H2 & K2 & L2 & E2). eapply resG_stG; [apply ret_G|]. split; [exact H2|]. split; [exact K2|].
      apply slots_empty_of; [exact L2| exact E2].
  Qed.

  #[local] Abbreviation VF X k c f d0 := (stG X (vf k c f d0)).

  Lemma bind_vf : forall {A B} (m : MDP A) (g : A -> MDP B) X k1 c1 f1 k2 c2 f2 (d0 : DS),
    dspecP (atG X d0) m (VF X k1 c1 f1 d0) ->
    (forall a d1, vf k1 c1 f1 d0 d1 -> dspecP (atG X d1) (g a) (VF X k2 c2 f2 d1)) ->
    0 <= k1 -> 0 <= c1 -> 0 <= f1 ->
    dspecP (atG X d0) (bindD m g) (VF X (k1 + k2) (c1 + c2) (f1 + f2) d0).
  Proof.
    intros A B m g X k1 c1 f1 k2 c2 f2 d0 Hm Hg Hk Hc Hf. eapply bind_stG; [exact Hm|]. intros a d1 V1.
    eapply stG_weaken; [apply Hg; exact V1|]. intros d V2. eapply vf_trans; eauto.
  Qed.

  Lemma weaken_vf : forall {A} (m : MDP A) X k c f k' c' f' (d0 : DS),
    dspecP (atG X d0) m (VF X k c f d0) -> k <= k' -> c <= c' -> f <= f' -> dspecP (atG X d0) m (VF X k' c' f' d0).
  Proof. intros A m X k c f k' c' f' d0 Hm Hk Hc Hf. eapply stG_weaken; [exact Hm|]. intros d V. eapply vf_mono; eauto. Qed.

  Lemma pure_vf : forall {A} (g : DS -> A * DS) X (d0 : DS),
    vf 0 0 0 d0 (snd (g d0)) -> dspecP (atG X d0) (pureD g) (VF X 0 0 0 d0).
  Proof.
    intros A g X d0 V. eapply resG_stG; [apply pure_G; apply (vf_dheld 0 0 0); exact V| exact V].
  Qed.

  Lemma same_vf : forall {A} (m : MDP A) X (a : A) (d0 : DS),
    dspecP (atG X d0) m (resG X a d0) -> dspecP (atG X d0) m (VF X 0 0 0 d0).
  Proof. intros A m X a d0 Hm. eapply resG_stG; [exact Hm| apply vf_refl; lia]. Qed.

  Lemma ret_vf : forall {A} (a : A) X (d0 : DS), dspecP (atG X d0) (ret a) (VF X 0 0 0 d0).
  Proof. intros A a X d0. eapply same_vf. apply ret_G. Qed.

  Lemma getD_vf : forall X (d0 : DS), dspecP (atG X d0) getD (VF X 0 0 0 d0).
  Proof. intros X d0. eapply same_vf. apply getD_G. Qed.

  (** NEVER [cbn in *] here: the section hypothesis [AM] unfolds into a monster.  [vf_by_cases d0 E] reduces the goal and [E] only. *)
  Ltac vf_by_cases d0 :=
    destruct d0; cbn; constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).

  Lemma dsl_u8_vf : forall X (d0 : DS), dspecP (atG X d0) (@dsl_u8 PState bptr zt zobj) (VF X 0 0 0 d0).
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
    | |- dspecP _ (pureD _) _ => fail
    | |- dspecP _ (@dsl_u8 _ _ _ _) _ => apply dsl_u8_vf
    | |- dspecP _ (ret _) _ => apply ret_vf
    | |- dspecP _ (retD _) _ => apply ret_vf
    | |- dspecP _ getD _ => apply getD_vf
    end.
  Ltac vchain_with atom :=
    cbv beta;
    lazymatch goal with
    | |- dspecP _ (bindD _ _) _ => eapply bind_vf; [ atom | intros; vchain_with atom | lia | lia | lia ]
    | |- dspecP _ (bind _ _) _ => eapply bind_vf; [ atom | intros; vchain_with atom | lia | lia | lia ]
    | |- _ => atom
    end.
  Ltac vsolve_with atom := eapply weaken_vf; [ vchain_with atom | cbn; lia | cbn; lia | cbn; lia ].

  Lemma dsl_u16_vf : forall X (d0 : DS), dspecP (atG X d0) (@dsl_u16 PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof. intros X d0. unfold dsl_u16. vsolve_with vatom_basic. Qed.

  Ltac vatom2 := idtac; lazymatch goal with |- dspecP _ (@dsl_u16 _ _ _ _) _ => apply dsl_u16_vf | |- _ => vatom_basic end.
  Lemma dsl_u32_vf : forall X (d0 : DS), dspecP (atG X d0) (@dsl_u32 PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof. intros X d0. unfold dsl_u32. vsolve_with vatom2. Qed.

  Ltac vatom3 := idtac; lazymatch goal with |- dspecP _ (@dsl_u32 _ _ _ _) _ => apply dsl_u32_vf | |- _ => vatom2 end.
  Lemma dsl_u64_vf : forall X (d0 : DS), dspecP (atG X d0) (@dsl_u64 PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof. intros X d0. unfold dsl_u64. vsolve_with vatom3. Qed.

  Lemma fr_avail_vf : forall X (d0 : DS), dspecP (atG X d0) (@fr_avail PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof. intros X d0. unfold fr_avail. apply pure_vf. cbn [snd]. apply vf_refl; lia. Qed.

  Lemma handle_at_vf : forall X (d0 : DS) i, dspecP (atG X d0) (@handle_at PState bptr zt zobj i) (VF X 0 0 0 d0).
  Proof. intros X d0 i. unfold handle_at. apply pure_vf. cbn [snd]. apply vf_refl; lia. Qed.

  Lemma tget_vf : forall X (d0 : DS), dspecP (atG X d0) (@tget PState bptr zt zobj) (VF X 0 0 0 d0).
  Proof. intros X d0. unfold tget. apply pure_vf. cbn [snd]. apply vf_refl; lia. Qed.

  Lemma chk_enter_vf : forall X (d0 : DS), dspecP (atG X d0) (@chk_enter PState bptr zt zobj) (VF X 0 1 0 d0).
  Proof. intros X d0. unfold chk_enter. eapply resG_stG; [apply modify_G; reflexivity|]. vf_by_cases d0. Qed.

  Lemma chk_fail_vf : forall X (d0 : DS), dspecP (atG X d0) (@chk_fail PState bptr zt zobj) (VF X 0 0 1 d0).
  Proof. intros X d0. unfold chk_fail. eapply resG_stG; [apply modify_G; reflexivity|]. vf_by_cases d0. Qed.

  Lemma dsl_vnote_vf : forall X (d0 : DS) line,
    dspecP (atG X d0) (dsl_vnote ps_so set_so_ps Lz line) (VF X 1 0 0 d0).
  Proof.
    intros X d0 line. unfold dsl_vnote. eapply resG_stG; [apply dsl_vnote_v_G; apply Lz_line_ok|]. apply vnote_upd_vf; [apply Lz_line_239| apply Lz_out_max].
  Qed.

  (** branching: both arms bounded, the [if] by the max *)
  Lemma if_vf : forall {A} (b : bool) (m1 m2 : MDP A) X k1 c1 f1 k2 c2 f2 (d0 : DS) P,
    dspecP P m1 (VF X k1 c1 f1 d0) -> dspecP P m2 (VF X k2 c2 f2 d0) ->
    dspecP P (if b then m1 else m2) (VF X (Z.max k1 k2) (Z.max c1 c2) (Z.max f1 f2) d0).
  Proof.
    intros A b m1 m2 X k1 c1 f1 k2 c2 f2 d0 P H1 H2. destruct b.
    - eapply stG_weaken; [exact H1|]. intros d V. eapply vf_mono; [exact V| lia| lia| lia].
    - eapply stG_weaken; [exact H2|]. intros d V. eapply vf_mono; [exact V| lia| lia| lia].
  Qed.

  Lemma z_serD_vf : forall X (d0 : DS) kind p n,
    dspecP (atG X d0) (@z_serD PState bptr ps_so set_so_ps zser_def zser_inf kind p n) (VF X 0 0 0 d0).
  Proof.
    intros X d0 kind p n. unfold z_serD. destruct p as [[bs|bs|z ds|z st]|]; try apply ret_vf.
    - destruct (dslp_win13 ds).   (*           , patch 13x: the refusal never returns *)
      { apply RefuseDFacts.refuseD_P. intros d s mo (_ & G0). exists (dheld d0 ++ X). exact G0. }
      vsolve_with ltac:(idtac; lazymatch goal with |- dspecP _ (@tget _ _ _ _) _ => apply tget_vf | |- _ => vatom_basic end).
    - vsolve_with ltac:(idtac; lazymatch goal with |- dspecP _ (@tget _ _ _ _) _ => apply tget_vf | |- _ => vatom_basic end).
  Qed.

  (** the full atom dispatcher for VM code; [self] is the dispatcher used for the sub-chains under [if]/[match]
      (so that an extended dispatcher stays in charge below a branch) *)
  Ltac vatom_gen self :=
    idtac;
    lazymatch goal with
    | |- dspecP _ (@dsl_u8 _ _ _ _) _ => apply dsl_u8_vf
    | |- dspecP _ (@dsl_u16 _ _ _ _) _ => apply dsl_u16_vf
    | |- dspecP _ (@dsl_u32 _ _ _ _) _ => apply dsl_u32_vf
    | |- dspecP _ (@dsl_u64 _ _ _ _) _ => apply dsl_u64_vf
    | |- dspecP _ (@fr_avail _ _ _ _) _ => apply fr_avail_vf
    | |- dspecP _ (@handle_at _ _ _ _ _) _ => apply handle_at_vf
    | |- dspecP _ (@tget _ _ _ _) _ => apply tget_vf
    | |- dspecP _ (@chk_enter _ _ _ _) _ => apply chk_enter_vf
    | |- dspecP _ (@chk_fail _ _ _ _) _ => apply chk_fail_vf
    | |- dspecP _ (dsl_vnote _ _ _ _) _ => apply dsl_vnote_vf
    | |- dspecP _ (@z_serD _ _ _ _ _ _ _ _ _) _ => apply z_serD_vf
    | |- dspecP _ (ret _) _ => apply ret_vf
    | |- dspecP _ (retD _) _ => apply ret_vf
    | |- dspecP _ getD _ => apply getD_vf
    | |- dspecP _ (if _ then _ else _) _ => eapply if_vf; [vchain_with self | vchain_with self]
    | |- dspecP _ (match ?x with _ => _ end) _ => destruct x; vchain_with self
    end.
  Ltac vatom := idtac; vatom_gen vatom.
  Ltac vsolve := vsolve_with vatom.

  Lemma vop_checkD_vf : forall X (d0 : DS) sub,
    dspecP (atG X d0) (vop_checkD ps_so set_so_ps TGT sub) (VF X 1 0 0 d0).
  Proof.
    intros X d0 sub. unfold vop_checkD. cbn [dtD_serialize zlib_targetDP zlib_targetD dtD_limits]. vsolve.
  Qed.

  Lemma snap_slotD_vf : forall X (d0 : DS) i,
    dspecP (atG X d0) (snap_slotD ps_so set_so_ps TGT i) (VF X 1 0 0 d0).
  Proof. intros X d0 i. unfold snap_slotD. cbn [dtD_serialize zlib_targetDP zlib_targetD dtD_limits]. vsolve. Qed.

  Lemma snap_slots_vf : forall X (d0 : DS),
    dspecP (atG X d0) (mrep 16 (snap_slotD ps_so set_so_ps TGT)) (VF X 16 0 0 d0).
  Proof.
    intros X d0. eapply stG_weaken.
    - apply (mrep_stG _ X (fun j d => vf (Z.of_N j) 0 0 d0 d)); [| apply vf_refl; lia].
      intros j d Hj Vj. eapply stG_weaken; [apply snap_slotD_vf|]. intros d' V'.
      replace (Z.of_N (N.succ j)) with (Z.of_N j + 1) by lia. replace 0 with (0 + 0) by lia. eapply vf_trans; [exact Vj| exact V'| lia| lia| lia].
    - intros d V. exact V.
  Qed.

  Ltac vatom_snap := idtac; lazymatch goal with |- dspecP _ (mrep _ _) _ => apply snap_slots_vf | |- _ => vatom_gen vatom_snap end.
  Lemma dsl_snapD_vf : forall X (d0 : DS),
    dspecP (atG X d0) (dsl_snapD ps_so set_so_ps TGT) (VF X 17 0 0 d0).
  Proof.
    intros X d0. unfold dsl_snapD. cbn [dtD_limits zlib_targetDP zlib_targetD].
    vsolve_with vatom_snap.
  Qed.

  Ltac vatom_vop := idtac; lazymatch goal with
                     | |- dspecP _ (dsl_snapD _ _ _) _ => apply dsl_snapD_vf
                     | |- dspecP _ (vop_checkD _ _ _ _) _ => apply vop_checkD_vf
                     | |- _ => vatom_gen vatom_vop end.
  Lemma dsl_vopD_vf : forall X (d0 : DS),
    dspecP (atG X d0) (dsl_vopD ps_so set_so_ps TGT) (VF X 17 1 1 d0).
  Proof.
    intros X d0. unfold dsl_vopD. cbn [dtD_limits zlib_targetDP zlib_targetD].
    vsolve_with vatom_vop.
  Qed.

  (** value-carrying predicate posts *)
  Definition stGv {A} (X : list bptr) (K : A -> DS -> Prop) : A -> dassn PState bptr zt zobj :=
    fun a d s mo => K a d /\ GI (dheld d ++ X) s mo.
  Lemma bind_stGv : forall {A B} (m : MDP A) (f : A -> MDP B) X (P : dassn PState bptr zt zobj) (K : A -> DS -> Prop) (Q : B -> dassn PState bptr zt zobj),
    dspecP P m (stGv X K) -> (forall a d1, K a d1 -> dspecP (atG X d1) (f a) Q) -> dspecP P (bindD m f) Q.
  Proof.
    intros A B m f X P K Q Hm Hf. eapply dspecP_bind; [exact Hm|].
    intros a d. apply mspecP_pointwise. intros s mo [HK HG].
    eapply mspecP_pre; [exact (Hf a d HK d)|]. intros s' mo' (-> & ->). split; [reflexivity| exact HG].
  Qed.

  Lemma resG_stGv : forall {A} (m : MDP A) X P (a1 : A) (d1 : DS) (K : A -> DS -> Prop),
    dspecP P m (resG X a1 d1) -> K a1 d1 -> dspecP P m (stGv X K).
  Proof. intros A m X P a1 d1 K Hm HK. eapply dspecP_post; [exact Hm|]. intros a d s mo (-> & -> & HG). split; [exact HK| exact HG]. Qed.

  Lemma stGv_weaken : forall {A} (m : MDP A) X P (K K' : A -> DS -> Prop),
    dspecP P m (stGv X K) -> (forall a d, K a d -> K' a d) -> dspecP P m (stGv X K').
  Proof. intros A m X P K K' Hm HK. eapply dspecP_post; [exact Hm|]. intros a d s mo [H1 H2]. split; [apply HK; exact H1| exact H2]. Qed.

  (** the dispatched arm (any k < 28): the library arms by [AM], op 27 by [H27] *)
  Lemma z_stepD_G : forall X (d0 : DS) k, (k < 28)%N -> dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecP (atG X d0) (dtD_step TGT k) (stGv X (fun rc d' => 0 <= rc <= 2 /\ dinv2 d' /\ arm_frame d0 d')).
  Proof.
    intros X d0 k Hk Hd Hl Hr. cbn [dtD_step zlib_targetDP zlib_targetD]. unfold z_stepD.
    destruct (N.eqb_spec k 27) as [->|NE].
    - eapply dspecP_post; [apply at_mspecP; apply H27; [exact Hd| exact Hl| exact Hr]|]. intros rc d s mo (HG & H1 & H2 & H3 & H4); cbn in *. unfold stGv, dinv2. auto.
    - eapply dspecP_post; [apply at_mspecP; apply (am_specP _ _ _ _ AM); [exact Hk| exact NE| exact Hd| exact Hl| exact Hr]|].
      intros rc d s mo (HG & H1 & H2 & H3 & H4); cbn in *. unfold stGv, dinv2. auto.
  Qed.

  Lemma frame_hdrD_G : forall X (d0 : DS) raw p fe, hdrZ (d_prog d0) (d_pc d0) = (raw, p, fe) ->
    dspecP (atG X d0) (@frame_hdrD PState bptr zt zobj) (resG X raw (sd_fe (sd_pc (sd_op_off d0 (d_pc d0)) p) fe)).
  Proof.
    intros X d0 raw p fe E. unfold frame_hdrD. apply dspecP_pure. intros d s mo [-> HG]. rewrite E. cbn [fst snd].
    split; [reflexivity|]. split; [reflexivity|]. exact HG.
  Qed.

  (** one frame keeps the loop invariant and advances the budget *)
  Lemma frame_iterD_G : forall nb X (d0 : DS), LI nb d0 -> loop_live d0 = true ->
    dspecP (atG X d0) (frame_iterD ps_so set_so_ps TGT)
           (stG X (fun d' => LI nb d' /\ d_budget d' = d_budget d0 + 1 /\ d_step_max d' = d_step_max d0 /\ d_prog d' = d_prog d0)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_SpineFactsP ()) [] "#-FZp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p'4g0000S10g000NS11g000nS12O1g0027Q12g003CS13g004DS14O3S15g005GS16p,6libinvf2f0O3g006RS17g006lS18g007LQ12Q13Q14f1O4g008ZS19O3Q!sd/4f2g009:S1:g00:FS1;!s]+g00;OS1<g00;oS1=!ss&4f3!su$==Q!sS1>MS1>g00?SS1?g00@]p,6zstepDp,9zkill_def!s2+infp,8zser!s=%!s1%infO5S1@O7S1Ag00B0S1B!t2%Q1<f4Q!u{$C=S1C!u@06f0O3Q1CQ17Q!vu$CXS1D!uz,0O4S1Eg00DdS1FQ!sA/4O4S1Gg00EAS1Hg00E_S1IO1O2!sx1FDS1J!sx2KQ!s9/!sp$LO3!sY$1Q10!x=$GRS1M!s^2NQ!s9/!s^$OO3O2O2O2i202d'pB0120O5O8f1g00H\S1Pf:O1!ui,;O1Q1Cg00IgS1Qg00JCS1Rf>O2Q1Qf>g00JaS1SO2!s7$!tw0=O4S1TQ!ud$KnS1UQ!s%QIO1O1S1VO1S1WO1S1XO1S1YO1S1Z!sA%[!s,%\!s,%]!s,%^!s,%_O1S1`!td$g00LSS1a!ti,>O4Q1Ff@g00M`S1bg00N=S1c!wy0>O4!vJ%!si%OOS1d!sD,?O4Q!s_$P^S1e!s_0?!s_%!s]%QnS1f!sB,@O4!sR0@O4!sP'S9S1g!s@,A!sP2AO4O2g00TEg00ThS1hg00UES1i!sJ,B!|D$VMS1jQ10!xm0B!tc%S1kQ1h!t#0BO4!w~0!sP$S1lf@!zY,8Q1kQ!~8%!s4%l!s4$O2!sG-hQ!tY/CO4Q!tT5C!v9'!sq-!t\1C!t\2!sX$!sV&:!~l/Q1<Q!#37'EfDO4Q1AQ!}~/EQ15Q!}y2G!}y0Q1EQ!}_2EO4Q1HQ!}R4Q!}=2EO4!}:0Q!|}2EO4S1m!|}'!|w-0!vN9E!vN,m!vABF!vA2F!vA-0!s%$!wZ,f1f0!sC&g00WUS1nf2f1O2S1opB1000S1pQ1n!sN'!s]'!sJ$!s]$S1q!sO%Q1qQ1nf3f!uF$1000g00X1!s`%f1n20010!s#$12!s-%0i211m!ur$1i221n!s1$2S1r!tw'ppB1121!s+$2S1sf0!v30HO4S1t!y^6H!zb%uf!wi$nQ1tQ1uO2Q1rQ!sk%!vM-JO4S1v!vP0!s9$wf3!sc&vQ1w!|j$XQ!sG&Kg00YZS1xfKf@O2O4!vr$CQ1QQ1Rg00ZdS1y!sv,KO4S1z!#5Y%z!u90!sA${!x@%!sf%{g00\0S1|!sK2}!sf&}!uf6K!#4:&!tu$]8S1~!sF0LO4!tD0L!#33%^AS20Q2!w3%0O2S21!s-&!sD$aS23Q22!xi'22Q!s~2M!s~2MO4O2!|Q$20Q!sr$!s^9O!s^2O!s^+!}{>QfP!}{5Q!}{6S!}{CQ!}{JQ!}{B!sF$!}x3i231E!zp$3f1Q21!v}+!v+<S!v+2S!wd&_;S24!ve%!|T$4!v>AUfT!v>5U!v>6W!v>CU!v>JU!v>BUO4S25!vA5!v<%i241z!s1$4f!vACV!vA2VO4O2Q!v<'Q24!sc%f2f1O4!vI%g00_[fWf3f2f1fLf0p-!t4,g00`jS26g00aJS27g00b6S28g00bbS29!sI%cKS2:!s1%d4S2;Q!s%$g00dSS2<O1O1S2=O1S2>O2S2?Q!s^$Q!sY$Q2=O2S2@!s4'<O2S2AO3!tf$e2S2B!xQ$e^S2CQ27O1O3Q11!s0$g00f>S2D!tG%f\S2E!uQ$O2S2Ff1Q!s@$Q!sF'g:S2G!wD$f3Q!sP%3O2S2HO4S2If3Q!sD&O4O4g00gXS2J!#DD&h6S2Kg00hZS2L!s;'iES2M!yo$<g00idS2Ng00jDS2OQ!sL&Q!sG'Q2NQ!s=9g00jhS2P!sB:kLS2Q!u7%l7S2R!w\$RO2S2Sg00lZS2Tg00mAS2U!sL%mdS2VQ1UQ2V!#D%&2WO1S2XO2S2Y!uR$nIS2ZO7Q!tD9Q!t?$Q2YQ2TQ!s}$Q1IO2S2[O4Q2ZO7O7g00niS2\!se7f5O6!sH$oMS2]Q1<O1Q2K!t79!tN@[g00ooS2^!tS'!#FJ%2S2_!tX&S2`Q!t2+O!t2VS!uZ$!uO'S2aQ2`O7O8O8g010V!sa,NO2S2bg0118f0f2Q23Q18Q19!#>&&g011jf!z;$Q19O3dg012V!wt%f1O3O4S2ci254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!~n$8i294__x!~|%9i2:4__x3!s4$:i2;4__p!sP%;S2d!}y/!#<a-!|'%eQ1Qf2f0O2O2f3O2!#@F$!sA$fQ1CQ2eQ1nf!sA$!#@1&!s++12!#4D$9!s+$:!s+$;S2gf0!t3'!#4+,XO4S2hQ!#=9-!s9$i!#=9$2i!#=95XO4O2S2j!#>%$y!s?0Q2jQ2hf<f?O6i2<7__arith!vM$<O7!tP$Pg0135S2k!s`+g014>S2l!s7/5GS2m!t&,W!u,0WO4O5f2O5f1O5O1!v\,!vJ&3Q1HQ1[O1S2n!#7Y$!tH%Q!tC-Q!t>-Q!t9/XQ2hO5f3!t0%!t+/!un$oQ1nf4Q!t#%!#:d>ZfY!#:d4Z!#:d5\!#:dBZ!#:dIZ!#:dAZ!#=|6f0!v7KZ!wJ0Z!wJ$5O5f4!vD17!wJ%7!vA&g016TS2p!uz'0Q1<g017e!vW/O4Q10g0194S2q!vp4<g01:?S2r!s@15g01;KS2s!s:+g01<XS2t!tt,0Q1RO5!vo$E!vb-5S2ui2=1d!u~$=S2vO5S2wQ1<Q!tN7!#3F$=d!s@2O5S2xg01>lS2yf1g01?IS2z!uj$@Y!sS1>Q1?Q1@O7S2{!t29!uU7AfS2|!uD0Fg01C2S2}!s<-!y505!uI'~O5S30!uI7!wI&D=S31!s@1@g01EJS32g01EjS33f2O1g01FH!sN2O5S34O2O6!w~%GTS35!#]Y01HaS36Q32Q33f3O1Q!sV$1f0O6i2>1r!tu$>O8pB0000O8n!#Mk&20001!v/8!zX/f0!#4d/0O4S37O5S38!uv&39O5S3:!t,%S3;!t8,i2?3raw!sN$?f]!}h,]f\O4S3<f8!{vH\!{v0\!{v$7O5f6O5S3=!~U0]!~U6_!~UC]!~UJ]O4S3>!~X@]!~X5S3?g01I?f]f\f8f7f6f5O6Q3=!w/$!}e+!zY%!|$?Q2xQ2yf:Q2zO2Q!{D;!zH=Q!zC4!yK&;!yK'6Q10Q!yv1Q!yq+<!yq0!ylB!xu,f^!xf,^!|Q$2ZQ2u!w|0^!w|6`!w|C^O4S3@!x#H^!#7VA!sq$A!x#3g01J[S3!tv'2vf^f0Q23!sl$!}e%KnS3C!sk&0O3S3D!vd$2u!#3\$M>f1f!#Y:&!#I+%!#I&&!#Hc&Ff1!#H?+S3EQ!#H;%!#DY;!#Co,`O8Q2bQ2c!#A~$!#Ar$!#Ai$!#Aa$!#AY$!#A4&nf0f1O2Q2f!#@S4f0!vP0_O!#ab0_O4fDO3!#?F$Q1n!sC/!}zH^!}z0^!}z$9O5f8O5S3!#\n1Q3FO4O2eO3Q1Pf0!w0$N!wx1_O4S3G!sz0!s9$HQ2dQ!#Bb9`O4S3I!#4|/!s9$J!#Bb$3J!#Bb5!sG$KO2S3L!#Be3!sB$MQ3LQ3IfDfGO!wA%<g01O_!tc'Q1xf_fTO2O4O4!#X2'p-0Q1~Q3GQ3HO2!#UF'p-0f!#=w'F!u30c!#4R-!#YU$!#FK%!#H:$S3NQ1Qf2!u:6c!#[1&!#>y+1O2S3OQ1nf1!#>|%S3PO2O2i2@2p0i2A1pn200112@00012112?12Ai2B1xi2C2fe!sE&B!sE'@12Cg01Pi!#T:%3KQ3IO2Q22!ul/f0!ucGe!uc:!uZ=e!uZ+!u>%!u37!u$7!|/$Af0!#Uo5<f;O4f:O4f9O6!tv,3I!ti-;!wN/;f:!y`$f:Q!yD'!w6'<!#C1$<!w3&!#C5%QEf=Q!#@U%QgS3Q!#4l$!s;%3Q2y!sE&O2Q2yf>!#8F$18Q!sO+?!sO%!#GB=ff7O4S3R!#9J=f1!#9BnB!#9BGC!#9B=S3SO8S3T!#9H5!#9'/f!#9'5h!#9'BfO4S3U!#9'Gf!#9'Af!#>%&S3V!#>+-WO8f1!wg&@!wg$S3Xg01RJS3Y!v}02{Q3;ffQ3Rg01S\S3ZQ1HQ2VQ1WO1O1S3[!tw'!s-'f7O4Q3Wg01Tg!xJ$2!sq$5Q3ZQ!sT69f!#:e$V!vU&fhQ1xfhf]!#hO'QQ1R!v?0hO4S3\!#5h%\!v/0!sA$]!zz&WN!t?7;f2f:f1!#;24!#;#$!#:z+!#W2ER!yW$[O2S3^!#W=%!#;3:!u>&3[O2f0!#:B%!tQl!yB+S3_!tVI!#4i,!t[%S3`Q3`g01X\S3a!sF$!#z,'3b!xc&!s%/!sB'cO1S3dO1S3eO1S3fO1S3gO2S3hQ1n!ui$bO2S3i!uw'gO2!s?%g01YDS3jQ3b!s<$S3k!#Wg&S3l!s/'m!s^'!sl$ng01YaS3og01Z=S3p!sc%f1O3!}P%i2D2Ha!{P$DS3qQ3nQ3o!si'k!#Xo,!sF$rf1Q23g01Zag01[G!t7'O2Q3ieS3sO1S3tQ3l!#6n$!w=$6Q27Q28!#dE$g01[hS3u!s1%\QS3v!wV&!vL3U!#`u%!s5+2VQ1VO1S3wO1!s$7S3x!x@%yQ2?O3!#e]&@!s/&!tB$Q3y!#ea&;Q2<!sV%zO3Q!#ek$O3Q2BO2Q!#ec3!#eD-Q2F!#d~-f1Q2IO4S3{!#ClC!z\@U!tm$cO2S3|Q!#aM+VO2S3}!#`Q&3~Q!#bT`Q2Tg01]:S4!wc$!s+%!{z+!wG2!zi$41O1S42!w++43O2S44!s[0!$&m'!s2&!{P%45O1S46!s`,7O2O3S48Q3|O3S49!}0+!uI^3}!~4-`O2S4:!vK'4;!t$,!si>g01]]S4<!v?&!v7&4Q3^O3S4=O3Q2^g01^@S4>!vL,!|m$4?g01^cS4@Q3fO1O3S4A!#gm&8O8!#I@H!s+$!zR$!s%&oQ1Qf1Q1bQ1bQ43Q47O2S4B!#c7$Q1Qf3!u`&C!~v$Ff3!sO&3[O2S4DO2S4E!}s1!#cj=!#{N1mO4S4F!#8r/!s9$GQ!$-V-mO4fRf]f_!#GF&i2E7__sat29!s7$Ei2F!s7&8!s7$F!s=%!u$%!sr/Q!#\q,Q!#\l,!#KHGi!#E9/iO4O5fDO5fCO5S4H!#]U+!#LG,4H!#[80S4IO4Q4DO2!vQ$eQ3hQ3mQ3qQ3rQ!#4z?Q!#rJ+!#3k'zQ2AO3S4JO3S4K!#3V<!#34D!~IgQ3|!|rJ!|:JQ!|5+3_!|#$Q!{W\S4L!{Z4f3O2Q!{=/!#=='4M!{7LS4Nf0Q4FQ4GQ!$5k-!zr%\!zr,!zP%!z\7!s\,Q!y4$!tV+!y9<4LQ!tE/g!tE3[!tEGg!tEAO=Q1P!#b2%_A!$?yE!#Gh%p,2AM!#C`6<f3g01`QS4O!stRfj!}m`j!}m0jO4S4PO5fE!}t%S4Q!}p9!$'705f^!#ZW$g01a[S4RQ14!#9^$Sg01blS4T!t20O!#u-$3g01d3S4U!sC71Q20g01e:S4VQ20!sI$0O2S4WO2O1S4Xg01eXS4Y!u42ZO2O;f2O<!#K}+3!wn$fdS4[!u6&1<Q3:fl!#O/+lf4!#^y%!#eq,4!#Ws/4O4O5!#M'5n!#M'Bl!vJ/S4\!#M'=lO4S4]!#M-?!sI$^!#_30Q!#_+'39flf4!#_+,Q!#_#'!#Me$6!#L:9=f4!uO4!v'05!v'05O4O5S4_!uB0!y7/_O4Q!ua2J!sE3!u_3M!sG3!u]+f!sO025Q3A!sb0g01h6S4`!to,VO4Q!s6/_!#P}'0!#\T/WO4Q3M!sA+2i!u]0a!s\,g01i?S4!$E',YO4Q!s6/b!sS+8g01jLS4b!sC,ZO4Q!s6/c!t^/!xp-[!#`:0fd!sN/!yk-\!#ax1e!sN-!#pc-]O4!s60fO4S4c!uK-kWS4!#?5,^O4Q!s6/g!ux0laS4e!vs0Q!s6/h!sS0moS4!#8C,`O4Q!s6/i!vM0o;S4!#7Q,aO4Q!s6/j!t$/20KS4h!sC,bO4Q!s6/k!sS01XS4!#`x1!s6/!|^$j!sV-2hS4!#67+fdO4Q!s6/m!t'044S4!|3-eO4Q!s6/n!#X3,4WO1S4mg025=S4n!sK,fO4Q!s6/oO4S4o!t3-6HS4p!sF,gO4Q!s6/p!t3'4Vg027RS4q!sC,hO4Q!s6/q!sS+SQ!#7<-iO4!s60r!sN+XQ4ZQ!#6e-s!ux08cS4r!wB0Q!s6/t!sS09mS4s!wB0Q!s6/u!sS0;8S4t!w?0S4uQ!s9/v!|'/a!w=0!s60w!sN+3Q!#9d-oO4!s60x!sN%!#iQ3yO4S4v!s90pO4S4w!#Zg$4wg02<ES4xQ4v!#3F/y!#gB2!{f-zO4S4y!s90qO4S4!$E,%4zQ1FQ4y!#<U,!sn-!|%-{O4S4{!s90rO4S4|!sn&|!sn${!sn9!~H-|O4S4}!s90sO4S4~!sn&~!sn$}Q4D!si/g02<bS50!s[,}O4S51Q!s9/tO4S5!#MH$Q52Q4xQ5!#9p$!#Qc$_O1O1S53O1S5!vN&g02>3S55Q11!#82&O1S56Q56Q17Q56g02>MS57!x{0g02?VS58!sY'f0Q!sH-p+01@O4O3O3i2G3ne!#|%$G!t<$@3S59!#;E-p+020!#;H/!xI1vO4O5S5:O3S5;!#;K7fvO4S5<!#>M1p+01n!#>P/5=O3S5>!#;p7!sj%?!s9/!sg&S5@O3S5A!#3d%!#<02fvO4!s6/!s\+BO3S5CO2S5D!uo%NS5E!ul25:g02AYS5FfvfsO2Q1PQ5:O1S5GeQ5GeQ!#E|TvQ5:frQ23!#4#2v!#D=+!}B0!s>+4X!#4+/!s>$O;!t,+!tg&HeQ5Heg02BiS5I!#5d$!#5O/!vg$J!s9/!v1+K!#3K'36Q5JO1S5L!s1$KO1S5MO3S5Ng02CPS5OQ4!$;s$7Q4VO1Q3!zM$!wC$4V!#7#$D5S5P!sv+f1!sL$f0!#Q&$7Q4Vf1!$e5$2DR!$SR$O3i2H1y!zL$H!s+$BS5QQ5JQ5L!v8$0Q5LO2Q5KQ5M!s7'MO2O<f=O4S5RQ!tn$E3S5S!uW3oO4S5TO1S5U!#b%&6Q5T!z7%VQ!sW1fxO4S5WO1S5X!sT-W!sT%Yg02EVS5Z!~:/p+021O4S5[Q54O2S5\g02F8S5]!{6$nQ!s?&!v/&4x!s7'S5^Q54!$\A'QQ54Q5[!sO+5^Q5[!#lo%5_!s^$!tC12O4!sn&`!sV$Zp+01Np+01MO2S5aQ!tP'!s>/!tT+!sS1b!s0%!tZ+!s5$!sI$!t^,!sJ$N!t`'c!sj&O!sL&S5dQ!#WB+!#j:1!$#\E!$DB9a!#VXF!$E<+5eO7S5f!#V>'5f!#U]HS5g!u4'!#vQ&0O2S5h!#{F$!xl$i!v;%3O!#Uu$!#KD%!#UN2S5jf0Q1Sp+028p+01i!$$d&i2I3z34!s3$Ii2J3H!s3&Ji2K3z3!sM%Ki2L3H!s3&Li2M5cstr!#lV$Mi2N4cstr!s4$Ni2O?vf_arena_calls!sM%O!u;+p+020O2!x?%20Q!$i,$S5keQ!s&$RQ5NQ5UQ5VQ5XQ5YQ5\Q5_Q!yg&aQ5cQ!xE0!#\a&4KQ2BO2S5l!#\=+S5m!#hp:2!#hp0!$,c'5n!#hu`[g02FRS5oQ!#hd+5p!#\Mj!yr%!#fA+5q!#\CJ!vP'7Q10!yT$3!$#=%`O2S5rQ5r!#[|:!$/L0p+026!#L}1~O4fRp+01hO!yT%!#Zb$I!y`%!yY%!yR%!yI%!yA%!y-'QQ5?!tU$e!y7$!#QG,5:O4S5s!sC&!y0S1!#btAg02G9S5t!s1&bS5!#q+$2HCS5vQ1ZO1O2Q2@O3Q4J!#ob5S5w!ys9!$U~%2!$U~%4O2S5x!y}%!sG0!$VG&5O2S5yO4O4S5z!z<bQ5o!#p$%2WO2S5{!#mZf!sw&V!#AR'|Q5o!#cq%3|Q3_O3S5}!t8g5{!{F$!#ds$_!#q521ZO1S5~O2S60!#p2$61O3!tF4!|OF!t/160Q5|O3!sq+O8O8S62!#f+Ni2P4__x4!s4$Pi2Q4__x!$Fl$!tF$!s%0!}:&3O3S6!#@s%f3Q1Ff5!#J-,!}V$5!#n}'5~f6!#IY&Q!sT%4!s>&5O!#8F0000S64!$Sz?P!s+$Q!#oB0!~9&S65!#Nf-!s<+6!#Gm/~O4S67p+028!#O</~O4f?fQp+01gO8!~lW!st/vO4Q1F!#8w%bQ1cQ5<!ud%e!sQ2Q5:!sR4!#^:-5:O4S68!sc'!#3SK!$XZ0!#oI<5t!s+$u!s+$vQ!#|Z$!#3D>69!#3D8!s+$5xf4!#:3,6:!#:N2!#3O/4Q2HO4S6;O4S6<!#@eZ!$_v86O6S6=!|cN!#},$WO2S6>Q4=!|c,!#42a_Q5oQ!#3l'S6?!su`6>!u%$9!#3CV!xv$48Q2_!#381@!#38N!#30$!s+$;!y{31Cf4Q1Qf0Q4E!~Q%7Q10f2Q4MO3S6A!~y&bQ4Bf4O2S6B!~u'6B!~g3C!~gF;f0!#Vw1!~T+D!#Vz/!~T$EO2Q6DQ65Q67Q6Ef:!~M%f!~MZd!~M2bQ1e!~E&e!sG2!~C&!sH$!~&%!~$~!~$&!#;:%6F!~'@GQ!$Ki6!s1$6:!}W&O4S6H!}TZ!}9U3wO2S6IQ3_!}9N!|dcI!#|C85e!|/%J!|/vM!|/$!{z&f!%1>$f3f4!{n3K!{nGS6L!{q&f!{q5M!#aM/!{q$NO2Q6M!{q'Nf<!{q%e!{qZf!{q15<!{i'f!{i268!{a`!zm5!#F816:O4f1Q!#9H$O!zr~!zr146O2S6P!zr~!zr6P!zrAQ!zr[Q!yb+g!yb5R!#gA/!yb$SO2Q6R!yb'Sf;!yb%d!ybZg!yb;g!yb7O;Q59Q5>Q5DfIQ5>e!s5$AQ5CfJQ5AefPQ5CeO4O4!$G'$!#e4-68Q5=O!#yK,5sQ5@!#pq'!w>$!#y=-!tD$5B!#y=&ei2R6vf_out!vW$Ri2S>!s6%_writte!%3x$Si2T<!s>&bytes!s<$Ti2U9vf_n_fail!s9$Ui2V8!s9$chk!s8$Vi2W5vf_pc!s5$Wi2X4vf_!t>%Xi2Y:vf_alloc_!t:%Yi2Z:vf_sched3!#}g$Zi2[!s}$bit!tJ%[i2\7vf_!s7+\i2]9vf_block!s9%]i2^4vf_h!s4$^i2_>!#Xn0!s>$_i2`7vf_live!s7$`i2a8!sO'!s8$ai2b6vf_rng!s6$bi2c9vf_diges!u@%ci2d=!u@+bas!sr%di2e:vf_last_r!uy%ei2f6vf_s!$h9%fi2g!ve%skip!s9$gi2h;!s9$liber!$j2$hi2i7!s;$o!vy%ii2j8vf_step!uB%ji2k!u{$udge!tg%ki2l;!sK&_max!s;$li2m8vf_ter!tw&mi2n:vf_repea!vq&ni2o5vf_f!sI%oi2p9vf_op_off!s9$pi2q6vf_cf!v7%qi2r7vf_pro!s7%rfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9!$h@&f4!%-U%0OQn5000!%;b%101Q112r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12RO;i2s3Hl!#__$si2t3Hd!s3%ti2u3Hbw!s3$ui2v2V!$}d$vi2w2d!s2%wi2x1u!s1$xO<i2y2E!x4%y!$aW$2HaS6TQ3XO1Q!$Sm13T!$Sm&!$V06Q38O3Q3VO2i2z2d!#RF$zS6UQ3W!$ke230Q3S!sp%2ZQ!$s7-7Q1F!$%=/7!$>x16V!$Wc16UO5!$/}+2~fff7!$/}77!$/}%6VQ15g02I:f8f7g02JK!sH&fQ1xfff[!$U+04c!#vV%cQ3UO2O2!#<$+!#gfl!#N#84O6Q5e!#KQN^!#Wn+!#;w-!#:ML!#B5-Cf2Q!#gu$nf1Q1Ff2!#z:-!#Ar9!#JV&R!x50hO4S6WO2Q3\Q6Wf1!#aK&Q1n!sN0gO4!$6T2g!#w&/6XO2ei2{1H!sg${!sg2!$;i_f!#~w/fO4O5fAO5f@O5S6Y!$;f76Y!z^3Z!$1f0Q6Z!$kJ0!#w9Ug!|1/!uX`g!uX0g!uX$B!u\%S6[!uX9[!uX3\!}Z2Q6\!sI1f[!#y55g!#y59g!#y59g!#y51f1O1g02K!#w|$!$dg<D!$dA%S6]O6S6^Q!$dm=E!$dm5S6_fi!$>n+if2O4S6`!tD$!#5L$!#pj'!$Y}%S6aQ1Cg02LoS6b!u#,0O2S6cg02N;S6df4!%55$!$=a&i2|2!#<g%|!#5%/i!#6\5k!#6\$1!$?b<iO!$|jH!$73+!$?\8!sF$!tv-zO5S6eg02OKfif2Q6]g02Pd!w0'4@Q1UQ41O1S6fO1S6gg02QDQ6T!#|1$Q!s7%oS6hO3S6iO1S6j!sD&10Q1HQ!s]%kQ1RO3S6l!xS$RMQ6iQ6lQ!#}]>5QQ6gQ6k!#|V%6kO2Q6hQ1R!s7&1RO2O<O3!$cHBg02S6!#JBT!#hP$!tD$5oQ2S!#6i&6!$c[;6lg02SZ!#66$!$cY&O4Q6jeO3f1f0Q3aQ!$cM$1UQ3eO1S6mO1S6nO2Q!$bz'!s4$!$c;%jQ3b!s7$S6o!$bu'6p!s/%!$b5%!$b]$6n!$b]+!xF$D!$bT/!se,pB1!sC$!tX'!tU%qO2S6r!tS-q!tS3!sH$s!tS,t!s/'u!tV1q!tV3S6v!tY1s!$d/16w!v61dO1S6xO1S6y!v60y!ta3yO2S6z!ta,{!v67y!v6Az!v63tQ6{f4Q3sO1S6|Q6tf7!s3&}Q6pp-0!s%+Q1!s%7!#\P1!$dP%vQ10Q!#o+$~!$d[,;Q2>O1S70O1S71O2S72!$e;+?!si06~!#\z-!#\|'!t<8yQ!sn/!t<$70O2!$f33@!$e{<O!$e}85x!#u9'6O2!#he,5y!#u1'7!$}Z&!#A`n9O6Q!%LTOQ5e!sr;:O6O7!sC;;O6!#i-c!$h;$!#w-h!$eb$!$fVh5|!#Ys35O2S73Q!#vR7!#wr\:!srK!xrP<O6!tLA73!tL$>!uP$?Q4@Q6xO1!#\E7!yJ=!%O;U!vp%5|Q60!$`O%!tQ-3e!tQ-!snG3}!$jN+60O3S74!s|56m!uO0!$aa&!$agR!s+$!#]R$Qi2}4__x!#A]$}i2~4__x!sZ%~!#JY$i304__p2pB0130i314__p3!s4$1i324__p4!s4$2!#5~D1Cf!%MT$CQ5if8O2f9!#o\$nf7f6!#fP$!#oU&8!s@%!#{a%7!#{I%!sV$!s>%9Q!%s7$Cf?!s5%6!%+<$1CQ1Qf6!$~>$!$d1&8Q5~O2Q6s!#9F%Ff9!$lZ%5~O2S75O2Q6oO!#|N3!s+>!#|]=!s+$}!s+$~!#MV$pB113!s\$31!s+$2!#Mh&ftO!%/2,N!v+%N!%NX'QfL!%1H5rO4S76!sH&Q!%2?1r!#Dd-fMO2!#E&/!sa$7!#Dm/!s9$8ft!#qY/!sl$a!s60fLfMfAfWfbfcfdfeOA!#@}$i33!$na$!$8H$33i34!s7&1!s7$!#O~$!$f%/i35!sI&0!sI$!zr$34i36!s=&2!s7$!{'$3!$O<%fCfB!xC-!tm0hO4Q1c!xQ0!uE0hO4g02T7S79!xY-e!w@'!v],!#NUk!%s70hO4!$p]$fBO5S7:!#NU77:!#NU17;!#NU27;!sI3<O!$cp/Q7<O4!vD:!sB$!vE?!sG%!vA1g02UGQ7<O1eO!#IV$5!s+'CQ6a!s+$cQ6df6!#Lz0!s+$|!%tX&!~S$!%[Y%!%$x&1CQ!#Mq-1O2Q6df5f1!sD%!%6w<mf2O4!#Og;H!#Og+3O6!#NE/m!#NE5o!#NE74F!#N8;4G!#N'?m!#N'4!%WF$CQ2oQ1Qf4!uv:4!uv%8f4!sD75!sD%9!s/$!v:>qf6!v:>L!v:,7!v:2q!v:6s!#QYCq!#QYIq!#QYAq!vT:!uy/!#7x&Pf8!&-s-8O1Q6df=f9!v8Auf:!v8>P!v8,;!v82u!v86w!v8Du!v8Ju!v8Bu!v8'S7=!v;/!#Q%&Q!&1{66df@f<O2g02VTS7>Q2x!%W01g02W2S7?!ux,S!ux+S7@f>O2O5Q2x!vp?yf>O4S7Af0!vN0y!vN6{!vNDy!vNJy!vNBy!#X;57BO!#A9$!v8$Af=!uL67A!%ZJ2!v;/T!y5,?!v8$7B!&+L'!$Z^5WO!$Z^/f[!u'3!$oD-XO!$oT0\!$dG-!$oT,YO4!s60]!sN/!#k6,Z!#8`0!%TP,0!$oY/[O!$oi0!$pt+8!$oT/\O!$od0`!sv-3>!wc0!$q%,Q3@!xN0!$po+!$oJ0_O!$oJ0!$pj-!$o2-`O!$oB0!$pj-!$o,-aO!$o=0!$pj-!$o$-bO!$o80f!ut/g!t^0!s60!$pb,!$nv/dO!$o-0!$p],!$'w/eO4!s60i!sN/g!t^0!s60!$pS+8g02XDS7C!tc0Q!s6/!$pS,!$p>/hO4Q!$p>+!$kU/iO4Q4uO!$j`6nO4Q4P!#EC$4P!yr0nO!#:L'1!$7J0oO4S7!$8d0kO4S7E!sn%7!~_$7DQ7!#IJ'!$\7$!$hH,pO4S7F!s90lO4S7G!si&GQ4xQ7FQ!$hF&Q55Q!$h4,!$ge-!u:$!$h&:!$p>$O!#vK$G!sn%4mQ4mQ17!s/$oQ58Q4Wf0!$rI/s!s\1g02YPS7H!$_z/s!$qx1o!#B{'!$F?0tO4S7I!s90!ut$!%Y6%7J!vL$IQ1c!vL'xp+01lp+01a!tJ%lS7!#uK%!s@$O3Q!s6/m!#7o=p+01o!ty$!#5X<p+01JO1Q6gO2O1ftO2O5!#8D-!sj$!#8G4p+021!#8JB!sb$!#8MH!sQ&!{$&!#8P7!sI+!#?54g02[6S7L!s~$0Q1CQ5hQ1nf0!#N-%i371bpB0137S7M!s{22H!tF$!sd%7M!#7Y-p+02I!td%n!#Nm4p+02J!xf$!#cK$!%Cg%XO1O1S7NO2S7OO2!sa,!t#2K!sa$!sI%!%|R+!#8X-p+02LO4S7!}Z&7P!}u/!sD+Q!|u-7Q!}}/!sI+R!sg&R!u<9L!$uh&!{&,!wy%!#9>-p+02MO4S7S!ss&S!sL$V!#yX$Q5]!xG'!$[s0NO4S7T!sQ$\O1S7UO3!sR,!s?&]O1S7V!s?6^O1S7W!#5-'7TQ1`!xo'!vQ-!$Qz0OO4S7X!ts&X!t^3O!#500!#{A/p+02PO4S7Y!sd&Y!t&3P!sd34!$GZ0QO4S7Z!sd&Z!sd3Q!sd4e!sF0RO4S7[!sd&[!sd3R!sd4!$@30SO4S7!%W,%7\!sd3S!sd4h!sF0TO4S7]!sd&]!{3&!}m$1!w42!tD1UO4S7^O!{N$7^Q3k!sT2!$;C0VO4S7_!sT&_!sT44!{E1WO4S7`!sT&`!|u,1YO1S7aO2S7b!t=2!wU1XO4S7c!sg&c!t=4!$n|1YO4S7d!uy&d!#9u%!tk-k!sT0ZO4S7e!t&&e!tk&!#\e$f!s_2l!s_0[O4S7!%Vt%7gQ!sT4p!sT0\O4S7h!tc&h!ut$!&Sf,53!%TO+!sm%7g02[WS7ig02\6S7jQ!%=P%!#}x-p+02]!#}c$;!s%B7!%U_3!s$%S7k!#64$!t,+!s-&1!&H2-2\VQ14f0O2S7l!u;&l!vD$!ui-g02]e!sM+m!v8&m!v8&O2i381epB0138!u;3!#G&%!vZ+r!sD0_O4S7!#w&%7n!#_c'!sT+s!sT0`O4S7o!ts&o!w0$W!{c3!#B8,p+02aO4S7p!t/&pQ!zL4!#6<0bO4S7!#w4%7qQ6sO!%&3$_1p+01i!#=&-2?!#=&'S7rp+01jO3Q7?Q!s3&!sW$O3!#=/&!#<n'!#<k0jO4S7s!#<d@!sJ$t!sJ,!#<j;!sO$u!ss0!#@d,0!#b60!sW+v!sW0d!sW2d!sW5w!sW0f!sW2f!sW5x!sW0g!sW2g!sW5y!sW/37!#;w1!sJ%z!s{0i!s{2i!sW5{!v`02O1Q3D!$:-'!x-&S7|!#:i$4mg02`ES7}!s|+3Q!s3'!sS+~!#;0&!s$1pB2120!tl-!#bH-!#C_/2@!y[+p+01k!t$'80O4Q!y-2!$q,,!sE%!y%6M!sJ3!x|;!sE&!xj;!sE&!xX;!sE&!xF;!sE&!x40!#dW-!sE%!x/;!sE&!wu6C!sG,3Q!wp,!w^+!s?&!w\8!#HS@2f!wE$!#HVB2A!wu0l!#HY52f!#HY8h!#HYE2f!#HYK2f!#HYC2f!#HY8!zSEB!u\0m!ua%3O4!#4k2l!#8%'!z`4!sx2C!sx0n!s}$O3S81O4!#5D2mO4S82!{AA1O!%6c3!s]$3!{T<1!#5S4m!u42d!sU3d!sU@f!sU3f!sU@g!sU3g!sU@|!sU3|!sU@i!sU3i!sU=!|\41O3!#5^/m!$,g$!|i21!#5W1!sL$!|v7!x}FD!x}0o!y&$O3S84O4!$W>%!xj=4!$WA%!xW:4!xW5n!xW>4!xW5n!xW>4!xW5n!xW>4!xW5n!xW>4!xW5n!xW>4!xW5n!xW@4!xW2n!xW84!xW2n!xW7!#6MAjp!#VW%!#6M@E!xv/20!#6M6j!#6M8l!#6MFj!#6MLj!#6MDj!#6M@!{T=F!u\0!ua&3!#5P320!x'2!{a3!s}2G!s}02!t&$O3S85!#5s321!y\2!|?/5!|?4!sU4d!sU3d!sU@f!sU3f!sU@g!sU3g!sU@|!sU3|!sU@i!sU3i!sU=!|?45!|?121!|?85!|?1!sL%!#5n:!xFEH!xF0!s9$2O3S86!xF52!xF>6!xF52!xF>6!xF52!xF>6!xF52!xF>6!xF52!xF>6!xF52!xF>6!xF52!xF@6!xF22!xF86!xF22!xF5!#5]An!x0$!#5]CI!x`04!#5]6n!#5]730!#5]Fn!#5]L!%^w-!#5]9!sI$!#5]9!{CEJ!ua05!uf%3!{@54!{@=!sx2K!sx06!s}$O3S87!{f55!{f>7!{f55!{f>7!{f55!{f>7!{f55!{f>7!{f55!{f>7!{f55!{f@7!{f25!{f87!{f25!{f7!whFL!wh07!wm$O3S88O4Q66!wX<!sE$D!wH<!sE$M!w8<!sE$R!w$<8!w$56!w$>8!w$56!w$@8!w$26!w$88!w$26!w$3!#3f@32!vo$!#3fCM!wG08!#3f532!#3f84!#3fE32!#3fK32!#3fC!sI%!#3f9!y}@N!u\09!ua%3!~d58!~d=!sx2O!sx0:!s}$O3S89!#3249!#32=9!#3249!#32=9!#3249!#32=9!{059!{0>9!{059!{0@9!{029!{089!{029!{05!w7FP!w70;!w<$O3S8:!w75:!w7>:!w75:!w7>:!w75:!w7>:!w75:!w7>:!w75:!w7@:!w72:!w78:!w72:!w71!#3?A6!v~$!#3?CQ!wV0<!#3?66!#3?88!#3?F6!#3?L6!#3?D6!#3?@!z4=R!u\0=!ua%3!z15<!z1=!sx2S!sx0>!s}$O3S8;!zW5=!zW>;!zW5=!zW>;!zW5=!zW>;!zW5=!zW@;!zW2=!zW8;!zW2=!zW3!v^FT!v^0?!vc$O3S8<!v^5>!v^><!v^5>!v^><!v^5>!v^><!v^5>!v^@<!v^2>!v^8<!v^2>!v^/!~5B:!vM$!~5DU!v}0@!~57:!~59<!~5G:!~5M:!~5E:!~5A!y[=V!u\0A!ua%3!yX5@!yX=!sx2W!sx0B!s}$O3S8=!y~5A!y~>=!y~5A!y~>=!y~5A!y~@=!y~2A!y~8=!y~2A!y~1!v,FX!v,0C!v2$O3S8>!v,5B!v,>>!v,5B!v,>>!v,5B!v,@>!v,2B!v,8>!v,2B!v,,!}'B>!ut$!}'DY!vL0D!}'7>!}'9@!}'G>!}'M>!}'E>!}'A!y&=Z!u\0E!ua%3!y#5D!y#=!sx2[!sx0F!s}$O3S8?!yM5E!yM>?!yM5E!yM@?!yM2E!yM8?!yM2E!yM/!uTF\!uT0G!uY$O3S8@!uT5F!uT>@!uT5F!uT@@!uT2F!uT8@!uT2F!uT'!{yBB!uC$!{yD]!us0H!{y7B!{y9D!{yGB!{yMB!{yEB!{yA!xQ=^!u\0I!ua%3!xN5H!xN=!sx2_!sx0J!s}$O3S8A!xt5I!xt@A!xt2I!xt8A!xt2I!xt,!t{F`!t{0K!u$$O3S8B!t{5J!t{@B!t{2J!t{8B!t{2!%&_$!zoCF!tj$!zoDa!uB0L!zo7F!zo9H!zoGF!zoMF!zoEF!zoA!wx=b!u\0M!ua%3O4Q7Q!we=!sj2c!sj0N!so$O3S8C!x32M!x38C!x32M!x3'!tJHd!tJ0O!tO$O3S8D!tJ2N!tJ8D!tJ2!sL&!yU@!}9$O!yUDe!tg0P!yU7J!yU9L!yUGJ!yUMJ!yUEJO!#lV?!wG?f!u^0Q!uc%3!wD2P!wD7!so2g!so0R!st$!s]$!wg/!s8$g02aT!sK$!sg0h!sg+S8Ep+02Sp+02GQ!&?Q$7iQ!$Gc;3LO4O2S8FQ7k!vI&0g02bgS8GQ8FO1S8H!w4$XO1S8IO3S8JQ5OQ7i!w8$7Q7iO1Q8G!s`%O1!t;$iQ!&?I'8Gf1!sG$!&?I+7i!&?I'cG!&?I&!wB$!&?D&8KQ8FQ8H!%AJ%8HO2Q7kQ8I!s7'IO2S8LO<f^O4S8MQ8JQ5IQ!$]p0p+03MO4S8N!s<22SO4S8OO2Q1QQ36Q8NO1S8P!s1$OO1S8QO2S8R!%CM+7HQ36!&Jk$cjS8SQ8NQ8P!tZ'PO2Q8OQ8Q!s7'QO2O<p+01!t6$TQ8Rg02dJS8U!wM>N!wM%VO1S8W!$HC%8GQ!s7%XO2S8YQ!&Au33OO4S8ZO1S8[!sZ&36Q!s7%\O2S8]!sZ52VO4S8^O1S8_!sZ-^O1O2S8`Q!&Av33QO4S8a!&@\$8b!&@G'Q!s:&!xW&4x!s7'S8c!&Aq38a!sO+8cQ8a!}%%S8d!&Aq43R!&Aq&8eQ10!&ja0aQ3bQ7aO2S8f!%A|+7!t+$n!s1$bO!%Aq&8g!s/'h!%At/7a!%CT38i!%Aw/!sk,!%CT%8jQ6rQ6uQ6vQ!%C`'5~O2S8k!tU,5~!tU,f!tU,!'&O&8m!tU05~!tU5n!tU1f!tU3o!ux'NO2S8p!ux-N!tI,O!tI,!'v%%S8r!ux1N!tI5s!tI1O!tI3tQ3tQ8qQ6|Q8lQ6}Q6tf:!%Ds$8uQ8gf=!s3&vQ3l!%z@J!&ue'!%zI$6FQ!'&B>S8!&9^9!s+%H!&,@-!&,=-S8xf!%r~84!s645xO4O4S8y!ss/O4!%s?z!%@>$!{q$zQ2TQ6>O!%s4J!%_<B5oQ8zO!%A5e!&-/$!%=]$6>!%`0-!s},`O8S8{!%==[!%{];3!&I@$!#3A$f1f!#=e&0!&8G'!#>G-n!%{u4!%:lE;S8|!%a5'!$d403cO4S8}O2Q8}!#?m2!sA$~!$,[2iO4S90!$d{2iO4p+01Bp!&K>%2:!%ub&i39!%8^$4!%9Q$9i3:!s7&!%9Q$:i3;!%9$%9!s7$;i3<!s7&7!s7$<i3=!s7&!%9[$=i3>!s7&4!s7$>!s='?!s=&!%9l$?!se'@!s=&!tb$3@!t5'A!tW&!%:_$A!t]'B!s=&!%:_$B!u,%!uD$!%wn%i3C5cstr!u7%C!s;$!%w}%i3D?a!&M+43Di3E9vw_h_len!s9%EQ!#=o$8TQ8RQ8WQ8YQ8[Q8]Q8_Q8`Q8bQ8dQ!#8r48fQ8hQ8iQ!#7[18kQ8mQ8nQ8oQ8pQ8rQ8sQ!#5,6Q8uQ8gQ!#4w7!#403!#3a-!#3K'8y!#3:~!&/;$eO2S91!#3:t91!~;3!~6_Q!|i/e!|N492O2Q92Q8~Q90!$mZ2!|C&Ap!$/t&:!&##-!{t&:!s+$;!s+$!s>%=!s+$>!s2-?!sD-@!sV-A!sh-!{,6!s8$!z|0!s8$D!s+$!z\~!z\z!s+-!&7/$!#;q'!s2:!{$~!s+$VQ1XO1O2S93!{,v3!{,|f!{,54O2Q94!{,'f!{,7@p!$<e&!{,~!{,UO7Q1PQ7?Q!#PF,RO3!%rPV!sf$!#R92i!#R9/T!sJ$O3S95p+02Gg02doS9!v5$TO1!${|'g02fCS97!s>'1R!$|A-!s>-!#><%3!s@43b!#K%%98!s_3U!sw&S99!sA8!sz8U!sz+S9:Q1!&z?2Q18Q15Q2y!sU&VO1g02gOS9;O2g02h^S9<!sT+g02iiS9=!s7/k6S9>!yO0U!sr,O5g02lDS9?!$wb2UO4Q2!'X|$!w<-k!#Uf+9@!sF&!ss+Q2C!~@%!#ce$5S9AQ1F!#@A-Q9A!#YZ/5!uU9mUS9B!uU$nhS9!%7C+g0309S9!$dg,!t0&e!t0?9O5g031HS9E!s_4f!s_=!'[/,101!s41S9F!&~v0!vP&O3!#aV'!v4,!y%%GQ7>Q10Q1!&Ya$!xV<f0Q9;O2S9HQ!xG-Q!xB-Q!x=2Wf0O5Q!x05WO4S9I!x36m!x3-J!sF%f0!x',S9K!x-'L!x-4L!x-:f0Q9BO2S9MQ!ww-Q!wr0L!wr4L!wr6Q!wm0L!wm4L!wmON!wm5!v5$O!#[_%4!%}14!w}%4O2!x1&W!'zS%3F2EnpB013Ff0!#3Y,!xX/!~@8V!~@-P!s]3W!s]/S9Q!sC43bO3S9R!~xEXO1!yP$!yML!s^,!yU%!yB+!y''!t#-!~84S!y04S!~8A!tm$BO2!y5=S!y54S!y5DS!y54S!y5OTO4Q9O!}l4X!w[1U!}q'!s9%!}v?!}lMY!}l:Y!#6v7o!}i+Q!}T,V!wJ4V!wJ8!}J?V!w;4V!w;DV!w;4V!w;OW!}J5YO4!}G'S9X!}J9!+9-$9Y!wj&Y!&,|+!}G&!x03!|H%Z!x'&3bQ9XQ!se=!+TE'10211000!s'$!tb${!sF=i3G1opB213G!y&695!ua5SO4O3eQ!#@%+!#?-$99Q!#>=$!&2-0Q!#9_$U!si0!#9_&!#9J4!sc3N!sc5WO4S9[!#5U-!s[1p!#5U8!w--!#4s$9QQ!#4D$!tB3!|b$[!to%!|H9!sX3W!tt5!y#0\!tt9!y#&]!y#<!xj0\Q!sP=!xjY!xe,!uG35!uG5!xeC!&7U0!xe&Y!xeJ!sc3N!sc5!xe$^!#;</X!sJ3!xeP!tB3!xe$^!xe?!sX3W!tt5!xe0_!tt9!xe&`!xeI_Q!sP=!xec!uG35!uG5!xe%!'6u-95O1Q!'SW-!#{9@j!#C2,a!xt%2S9bO5p+03O!#|3/O!yq%4Q2ZQ7?Q!sU&!s;%3S9c!#{`8Q!#{`FO!#8--S9d!#{c@OO4S9e!#{fB!sL$f!#{i0!&K@+9b!uI,f3O6Q!'?L33P!%sG/9c!$2b/9cO4O5S9g!ty0D!sG1S9h!uc6NO4S9i!uf/j!sk0J!sk3k!uw3!sh$l!uw2M!s]3m!v03!s]$n!$29%!'?C03PQ9gQ5FQ9c!+h?$PQ9gO1S9oeQ9o!'??UQ9cQ9g!+8G$!#:T2cO!&E27!s?-!{`3!+1B$!{L/!tk$peQ9pe!#~k+8V!#~K,Q8XQ8IO3S9q!#~6?8KQ8VQ8X!#{L&X!#}J'8LO<f`O4S9rQ9q!#}?%8Z!#z62UO4S9s!#}+$8\Q36Q9sO1S9tO2S9u!#||4Q8SQ8ZQ8\!t@'\O2Q9sQ9t!s7&9t!#|w&!t%$vQ9uQ!#|r?P!#4a$wO1S9x!#|r+9w!yu%y!#|o5QO4S9zO1S9{!#|;+9z!sW%|!#|l5XO4S9}O1S9~!sW-}!sW$:0!#|l5SO4S:1!#{W$:2!#|l+!s:&!wk&4x!s7'S:3!#|l3:1!sO+:3Q:1!#Xi%:4!#|l5T!#|l&:5Q!#cB~Q5gQ!'<<+3gp+03X!'<<&!#]\+!#f_~!#f_A!v]%1R!y1%2!'<V$3P!'<V&:6eQ:6e!#<2&!$xo0TO4S:!#46$Qf!'x~$!#=i%!{k%!zL%9xQ9yQ9{Q9|Q9~Q:0Q:2Q:4Q!wA~!wA$1!#}',5l!s/65!%9l$!&@}+!'=cCg032US:8!#f-T3}Q5o!&Jw%7UO2!#f6&!srdV!srnW!sr,!s[F!&>%'!s$%!#iEB!'@d,!'?mS!#WN&f1Q!%b//f1Q!%a~/f1Q!%au+f1!%at/!s9%f2O3!'@KN3eO!%6Y3k!#ib$Gp!$dS$p!~'~!~'SQQ:7!'A6%9kfSO6!~;$!#>c-gO4!sG&!~1&D!~15!w=%Q!$v^29@p+02V!#:e$3S:!'6@'3Q!'6@$!&2X/4!t/'a!t/5;!#3:+!sf/!t[3UO4S:<!sz0!#3_~!#3_I!&@f5!'Ca,!'BqE!&FxO7!&FxB!&|E-5{Q60!&Fs6!'@+P!s+$!&DI%!s+$;!&CR6Cf5!x2'f!&Aw$!|w$!'?1H!$,j$f!y}3!}$&S:=!yN3kO4S:>O2!#GG2!sT$?Q:=!yS3!sW$@p+03gQ:>p!%_+%2<p+03VO!|d%!}l~!}lR;!{p&P!{p&:!%|=%e!};09cO4fKO6Q9hfW!~;&a!~;3!sn0!#K+/gO4S:A!t#'!}U%!~K,!#`J,:!'66'!~1%!~/1d!~/5BQ!~/+bQ1eQ!}l%!}j~!}jb!'B+,!'A8[!'-nN6>Q74!}O8!'>Cu!}F$7!'I]%Q!'=h\!|j%C!x_3!|g$DO2Q:CQ:?Q:@Q:Dp!%T$%!|m%U!$-A~!$-AS1QQ:B!zV'9!|c&d!|c2G!|c1d!|c3!sd%A!|H9f!|H1f0!|@3f!|@5E!|@+:<!sU'S:F!#G`~!#G`Q!|8&!'8J+!'?tE!$-1D6I!$-12!'=}V!tq13Q!'=EBS:Gf!wN33eO4!{#&!wg2!#Cg$!%E#$!{7$TO7p!{7~!{7VE!{1$e!z:0!{/$C!{/1f!{/2:A!{#7g!{#Cg!{#5HQ!zl~!zlgO!zlgP!zl4!'=wUQ!z<%g!z<;g!z<74!z<+S!z<~!z<YH!z<'g!z<2?!z<1g!z<7O;!z>1!#cR%f0Q!#fJ1J!zT1Q!#fE3M!sG3fO3S:I!#@@3!#WJ%!t#':<!t8$S:J!tK0eO3Q!sc4!t95!{g+K!sD,CQ!sr-!#P=2U!u15f0Q!#h<&i3H1lpB013HQ59!tp'9Q!#ff0:7Q9lO3S:L!uw/:KQ9nO3S:MO2g0339S:N!vw'!#C~,7?g033Wg0347g034Zp!#l:/p!#k`-:OO4S:Pg035;Q!#hG/:Qg035ZS:R!t1$PQ:9fWO4Q!tA&PQ:9Q:QfWp+01eO6!#jD$:LQ:M!sI'!&bM/Q!t8%SQ9lQ!sy&SQ:7fS!sy,S!um%fSp+01f!sy$:N!us/!xo0!su$TQ9n!su$!sK'TQ:KfO!sz&!s;/Q9nfOp+01lO6O6O4O4Q9mfOO6!#S?&!{,%O4O;i3I3Hl!$PD$Ii3J3Hd!s3%Ji3K3B11!x,$Ki3L3B10!s3$L!$f0$!#qk,12!s/$!#r1&i3M2B9!sR$M!sR+1!sR;N2B8!sR$N!sREO2B7!sR$O!sREP2B!#t1$P!sREQ2B5!sR$Q!sRER2B!&l|$R!sRES2B!&m^$S!sRET2B!}S$3T!sREU2B!w_%U!sR=i3V3AFr!x;$Vi3W:vw!'IN-3Wi3X:vw!'IN-3Xi3Y8vw!'IN+3Yi3Z7vw!'IN'3Zi3[4vw!'I;$3[i3\8!$Td&!s8$\i3]7vw!'I5'3]i3^6vw!'H{&3^i3_9vw!'H{,3_i3`>vw!'LU23`i3a<!s>&!'LU'3ai3b=!uC+!'IQ&3bi3c9vw!'Ll,3ci3d!uE$!'Ll&3di3e:vw!'Iv-3ei3f!s_%!'If&3fi3g;!s9$!'If+3gi3h7!s;$!'If$3hi3i8vw!'If+3ii3j9vw!'If,3ji3k;!sK&!'If&3ki3l:vw!'IT-3li3m6vw_cu!t=%mi3n:vw_cfg!v{+ni3o;vw_pro!s;,oi3p!s_$!'Ik$3pi3q7!sK&!s7$q!'I_YKn30!~B,K113q13p13o13n13m13l13k13j13i13h13g13f13e13d13c13b13a13`13_13^13]13\13[13Z13Y13X!z@$r2W!#}~$r!&NzAmfqO!&NzB!&j4,rO!$yi41m!#}/71o!&NzFmO!$yi<!&&c$!#|q/83!$yI4ei3s:a!'Sc/3si3t>a!'Rc33ti3u8a!'RR,3ui3v6a!'Uq'3vi3w>a!'Uq33wi3x<a!'Uq13xi3y5a!'UL&3yi3z:a!'U&/3zi3{=a!'S823{i3|9af!|c$ed!s9$|i3}9a!'Vf-3}i3~8a!'Vf,3~i40:a!'Sp/40i416a!'Sp'41i42!so%!}0'42i43;a!'Sp043i447a!'Sp+44i458a!'Sp,45i469a!'Sp-46i47;a!'Sp047i488a!'Sp,48i49:a!'Sp/49i4:5a!'Sp&4:i4;9a!'Sp-4;i4<6a!'Sp'4<i4=7a!'Sp+4=!}%XJ!#<D-J114=14<14;14:14914814714614514414314214114013~13}13|13{13z13y13x13w13v13u13t13s!&m/27@f>O6g0366!s2%2O6i4>2AF!u8$>i4?3Hl4!s3$?i4@3Hd!s3%@!#>@B!#>`C4A3H!y'&A!sSEB2!tG&B!s8$|O:!#3456`!,,@86^Q6_O8Q6eO8epB212s!s+$!,U2$wO=Q1<!~w5fi!~t56X!$0]<!&db,!$0W7!sF%O!%@~+!t9-j!+HT/1!$0,-f1O4O5!$0%9f1O4Q1FQ3\!#4I9J!sQ13!+\~<f!&871!&fY$O!%@O@fj!&zC$:!&p%/!&,^5fl!+ayB!&,WIf!&,TAf!&,Q2!,RX'!t[/!w503!w503!w54G!ty3k!ty<L!ty0k!ty4O!ty0k!w$,!xJ75O!+b>=!sD%!x=>!sF$^O!%=f@fn!&|7$!x-1!%|/5fp!x-C!+OW0:U!x1>!%|$Afn!x1;!vA47O4Q!t92!t6-8!#z{0f!&e%4M!sS2M!sS2O!&<R8f9!t$2p!t$?9!t$2!sS&!w[=r!&}Z$!w[1r!w[6t!w[777!|V<78!w>476!w1?!uY-;O4!sf5!uL-<!u\2!+_%$!+nM1u!u[,uf=!$A6$!}A/=!}A0=O4O5S:V!up6w!&P3$!&~j&!+m50uf=Q!'d66=!ua$!$@-2fvQ:VO3S:W!}=9=O!'`#3t!{R1XO3S:Y!sd-T!vX0tO4S:ZO3S:[!v[;=!v[2!sY$\O3S:]O2S:^O2f9Q59Q:YQ:^f5!s1$[Q:]f1f0!'t5+!u8:Q:VO4Q:X!|5:!sE&Z!xI<!sG&\!y?'eO;i4C2K!#=#$Ci4D2K3!s2$D!#=_DE2K!wy$4E!sREF2K1!sR$F!sRC!s+$z!s+$xO<i4G3N!'lK$4Gf0O1n10213712>!$J>$1381112!%$K$!#b\$>i4H2HhpB214H!s+%i4I3Hd!sK$4Ii4J2!s2&JO=i4K2d1!s4$KO!'&F63<Q1AQ3?O8ei4L4H!,\s%4Li4M3Hd!uM%M!uM?2!uM'!$M{$!,JF%!s+$?!s^-12A!s^%12412!+Ah$@!sF9A124f0O!u,$2!$<S$Ai4N4Hcur!uA$Ni4O4Hbud!s4$O!tR%i4P3Hpc!s9$P!te,4O!s+$P!u9=i4Q5H!#UZ$214Qi4R3Hn!#Ga$Ri4S3Hn!#D+$Si4T3Hob!s3$Ti4U3Han!s3$Ui4V3Hsm!s3$Vi4W3Hn!sM%Wi4X2Hl!s2$Xi4Y2Hd!s2$Y!#Gu38i4Z7li_dinvi4[6li_libi4\5li_nbi4];li!#J?'i4^:li!#N^&i4_<li!#M^+i4`8li!#LP$i4a9!s2$fail!#S+/8114Z14[14\14]14^14_14`14a!tq$Qi4b3HLI!s3$bi4c2d!{'$4ci4d1X!s1$di4e2!ua&eo").
Qed.

  (** the frame loop: fuel = step_max - budget is exact; [unrD] is never reached *)
  Lemma run_framesD_G : forall fuel nb X (d0 : DS), LI nb d0 -> Z.of_nat fuel = d_step_max d0 - d_budget d0 ->
    dspecP (atG X d0) (run_framesD ps_so set_so_ps TGT fuel)
           (stG X (fun d' => LI nb d' /\ loop_live d' = false /\ d_step_max d' = d_step_max d0 /\ d_prog d' = d_prog d0)).
  Proof.
    induction fuel as [|f IH]; intros nb X d0 HLI Hfuel; cbn [run_framesD].
    - eapply bind_G; [apply getD_G|]. destruct (loop_live d0) eqn:E.
      + exfalso. unfold loop_live in E. apply andb_prop in E. destruct E as [_ E]. apply Z.ltb_lt in E. cbn in Hfuel. lia.
      + eapply resG_stG; [apply ret_G|]. split; [exact HLI| split; [exact E| split; reflexivity]].
    - eapply bind_G; [apply getD_G|]. destruct (loop_live d0) eqn:E.
      + eapply bind_stG; [apply frame_iterD_G; [exact HLI| exact E]|]. intros u d1 (L1 & B1 & S1 & P1).
        eapply stG_weaken; [apply IH; [exact L1| rewrite B1, S1; lia]|]. intros d (L2 & E2 & S2 & P2).
        split; [exact L2| split; [exact E2| split; congruence]].
      + eapply resG_stG; [apply ret_G|]. split; [exact HLI| split; [exact E| split; reflexivity]].
  Qed.

  (** dsl_unreached: the pure walk then at most one line; afterwards pc = prog_len *)
  Lemma dsl_unreachedD_G : forall nb X (d0 : DS), LI nb d0 -> loop_live d0 = false ->
    dspecP (atG X d0) (dsl_unreachedD ps_so set_so_ps TGT)
           (stG X (fun d' => dinv d' /\ d_alloc_n d' = d_alloc_n d0 /\ d_arena d' = d_arena d0 /\ d_blocks d' = d_blocks d0
                           /\ d_h d' = d_h d0 /\ d_t d' = d_t d0)).
  Proof.
    intros nb X d0 HLI Hdead. destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf]. pose proof (di_wf _ Hd) as W. 
    unfold dsl_unreachedD. cbn [dtD_limits zlib_targetDP zlib_targetD].
    eapply bind_G; [apply getD_G|].
    destruct (Z.leb_spec (zlength (d_prog d0)) (d_pc d0)) as [Hge|Hlt].
    - eapply resG_stG; [apply ret_G|]. split; [exact Hd| repeat split; reflexivity].
    - (* the walk *)
      pose proof (vw_cur _ W) as Hcur. pose proof (vw_prog _ W) as HB.
      destruct (uloop_fun_total (length (d_prog d0)) 0 d0 HB ltac:(lia) ltac:(unfold zlength; lia)) as [[n d1] E1].
      pose proof (uloop_fun_frame _ _ _ _ _ HB ltac:(lia) E1) as ([Ueq Upc Ucur] & Un & Uend).
      assert (Hc1 : 0 <= d_op_off d1 <= d_pc d1 /\ d_pc d1 <= d_fe d1 <= zlength (d_prog d0)).
      { destruct Ucur as [E|C]; [rewrite E; lia| lia]. }
      eapply bind_G.
      { intros d s mo [-> HG]. rewrite unreached_loopD_eq, E1. cbn. split; [reflexivity|]. split; [reflexivity|].
        rewrite Ueq. unfold dheld, held. cbn. exact HG. }
      destruct (Z.eqb_spec n 0) as [->|Hn].
      + eapply resG_stG; [apply ret_G|]. rewrite Ueq. cbn. split; [| repeat split; reflexivity].
        destruct Hd as [W' L A H00]. destruct W'; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      + set (g := fun d : DS => sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + n)) (d_n_fail d + n)) true).
        assert (Hd2 : dinv (g d1)).
        { subst g. rewrite Ueq. pose proof (vw_prog_len _ W). pose proof (vw_budget _ W).
          destruct Hd as [W' L A H00]. destruct W'; constructor; [constructor| | | | |]; cbn in *; try assumption; unfold zlength in *; try lia. }
        eapply bind_G; [apply (modify_G g); rewrite Ueq; reflexivity|].
        eapply bind_G; [apply getD_G|].
        eapply resG_stG; [apply dsl_vnote_v_G; apply Lz_line_ok|].
        match goal with |- context [vnote_upd Lz false ?l (g d1)] => pose proof (vnote_upd_vf Lz l (g d1) Lz_line_239 Lz_out_max) as V end.
        split.
        * eapply (dinv_vf 1 0 0 (g d1)); [exact Hd2| exact V| lia| lia| lia| | |];
            subst g; rewrite Ueq; cbn; pose proof (vw_prog_len _ W); pose proof (vw_budget _ W); unfold FRAME_OUT, zlength in *; lia.
        * rewrite (vf_alloc_n _ _ _ _ _ V), (vf_arena _ _ _ _ _ V), (vf_blocks _ _ _ _ _ V), (vf_h _ _ _ _ _ V), (vf_t _ _ _ _ _ V).
          subst g. rewrite Ueq. cbn. repeat split; reflexivity.
  Qed.

  Lemma dsl_zalloc_stG : forall X (d0 : DS) n (K : DS -> Prop), dinv d0 ->
    (forall d', dinv d' -> (d' = d0 \/ exists p, d' = zalloc_push Lz n p d0) -> K d') ->
    dspecP (atG X d0) (dsl_zalloc raw_malloc Lz n) (stG X K).
  Proof.
    intros X d0 n K Hd HK. eapply dspecP_post; [apply dsl_zalloc_G; cbv; reflexivity|].
    intros b d s mo [(-> & Hok & -> & HG)|(-> & Hok & p & -> & HG)]; split; auto.
    - apply HK; [| right; eexists; reflexivity]. apply dinv_zalloc_push; auto.
  Qed.

  Lemma rinitD_G : forall nb X (d0 : DS) config payload repeats terse step_max,
    inputs_ok config payload -> 1 <= repeats <= 4 ->
    (step_max = 1024 \/ step_max = 4096 \/ step_max = 16384 \/ step_max = 65536) ->
    ginv nb d0 -> d_arena d0 = [] ->
    dspecP (atG X d0) (rinitD TGT config payload repeats terse step_max)
           (stG X (rinit_post (d_alloc_n d0) config payload repeats terse step_max)).
  Proof.
    intros nb X d0 config payload repeats terse step_max IO Hr Hs G Har. unfold rinitD.
    eapply bind_G; [apply getD_G|].
    (* NEVER let [cbn] see TGT unapplied to a projection: it would normalise op_mutateD.  Expose the limits first. *)
    cbn [dtD_begin dtD_limits zlib_targetDP zlib_targetD].
    set (d1 := fresh_dstate _ config payload repeats terse step_max (d_out d0) (d_sched32 d0) (d_alloc_n d0) (d_arena_calls d0) (d_blocks d0) (d_t d0)).
    assert (Hd1 : dinv d1) by (subst d1; eapply dinv_fresh; eauto; eapply (SpinePure.ginv_blocks zstepD zkill_def zkill_inf libinv AM); eauto).
    assert (Hl1 : libinv d1) by (subst d1; eapply libinv_fresh; eauto).
    assert (HE1 : slots_empty d1) by reflexivity.
    eapply bind_G.
    { apply dspecP_put. intros d s mo [-> HG]. split; [reflexivity|]. split; [reflexivity|].
      unfold dheld, held in *. rewrite Har in HG. subst d1. cbn [d_arena d_blocks fresh_dstate app map] in *. exact HG. }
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
      dspecP (atG X' d) (dsl_zalloc raw_malloc Lz n) (stG X' (fun d' => dinv d' /\ Q d'))).
    { intros d n X' Hd HQ. apply dsl_zalloc_stG; auto. intros d' Hd' [->|[p ->]]; auto. }
    eapply bind_stG; [apply STEP; [exact Hd1| exact HQ1]|]. intros a d2 [Hd2 HQ2].
    eapply bind_stG; [apply STEP; [exact Hd2| exact HQ2]|]. intros b d3 [Hd3 HQ3].
    eapply bind_stG; [apply STEP; [exact Hd3| exact HQ3]|]. intros c d4 [Hd4 HQ4].
    eapply bind_stG; [apply STEP; [exact Hd4| exact HQ4]|]. intros w d5 [Hd5 HQ5].
    unfold tput. eapply resG_stG; [apply modify_G; reflexivity|].
    match goal with |- rinit_post _ _ _ _ _ _ (sd_t d5 ?t) => pose proof (QT d5 t HQ5) as HQ6; set (d6 := sd_t d5 t) in * end.
    assert (Hd6 : dinv d6) by (subst d6; destruct Hd5 as [W L A H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn; assumption).
    clearbody d6. subst Q. destruct HQ6 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & HL6 & HE6).
    destruct G as [GL GH GS GA GNB].
    unfold rinit_post. rewrite E1, E2, E3, E4, E5, E6.
    split; [| repeat apply conj; try reflexivity].
    - constructor; try assumption; rewrite ?E1, ?E2, ?E7, ?E8, ?E9, ?E10; unfold ARM_TICKS_MAX, FRAME_OUT, NB_MAX in *; try lia.
    - unfold loop_live. rewrite E11, E3, E1, E2. reflexivity.
  Qed.
  Lemma summaryD_G : forall X (d0 : DS) rep,
    dspecP (fun d s mo => d = d0 /\ GI (map (fun b => fst (snd b)) (d_blocks d0) ++ X) s mo)
           (summaryD ps_so set_so_ps TGT rep) (resG X tt (summary_state rep d0)).
  Proof.
    intros X d0 rep. unfold summaryD. eapply bind_G; [apply summary_clear_G|].
    eapply bind_G; [apply getD_G|]. unfold emit_raw.
    eapply bind_G; [apply modify_G; reflexivity|].
    eapply conseq_G; [apply emitD_G; apply zlength_summary_lineD| reflexivity| reflexivity].
  Qed.

  Lemma rbodyD_G : forall nb X (d0 : DS) config payload repeats terse step_max rep,
    rinit_post nb config payload repeats terse step_max d0 ->
    dspecP (atG X d0) (rbodyD raw_free ps_so set_so_ps TGT rep) (stGv X (fun _ d' => rbody_post nb d')).
  Proof.
    intros nb X d0 config payload repeats terse step_max rep (HLI & HB & HS & HP & HC & HR & HT & HLL). unfold rbodyD.
    pose proof (di_wf _ (li_dinv _ _ _ HLI)) as W. pose proof (vw_budget _ W) as Hbud.
    eapply bind_G; [apply getD_G|].
    eapply bind_stG; [apply (run_framesD_G _ nb); [exact HLI| rewrite Z2Nat.id; lia]|]. intros u1 d1 (L1 & E1 & S1 & P1).
    eapply bind_stG; [apply (dsl_unreachedD_G nb); [exact L1| exact E1]|]. intros u2 d2 (Hd2 & A2 & Ar2 & B2 & Hh2 & T2).
    assert (Hl2 : libinv d2) by (eapply (li_vm _ _ _ _ AM); [exact (li_lib _ _ _ L1)| exact Hh2| exact T2| exact B2]).
    eapply bind_stG; [apply teardownD_G; split; [exact Hd2| exact Hl2]|]. intros u3 d3 ([Hd3 Hl3] & (A3 & Ar3 & T3) & HE3).
    cbn [dtD_end zlib_targetDP zlib_targetD]. unfold z_endD, tput.
    pose proof (libinv_empty_t d3 zt_init Hl3 HE3) as Hl4.
    eapply bind_G; [apply modify_G; reflexivity|].
    eapply dspecP_bind; [apply arena_releaseD_G|]. intros []. cbv beta.
    eapply bind_G; [apply summaryD_G|].
    eapply bind_G; [apply getD_G|].
    eapply resG_stGv; [apply ret_G|].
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

  Lemma run_repeatsD_G : forall k nb X (d0 : DS) rep config payload repeats terse step_max status any_failed,
    inputs_ok config payload -> 1 <= repeats <= 4 -> step_max_ok step_max ->
    ginv nb d0 -> d_arena d0 = [] -> nb + 2^22 * Z.of_nat k + 2^23 <= NB_MAX ->
    dspecP (atG X d0) (run_repeatsD raw_free ps_so set_so_ps TGT k rep config payload repeats terse step_max status any_failed)
           (stGv X (fun _ d' => exists nb', ginv nb' d' /\ d_arena d' = [])).
  Proof.
    induction k as [|k IH]; intros nb X d0 rep config payload repeats terse step_max status any_failed IO Hr Hs G Har Hroom; cbn [run_repeatsD].
    - eapply resG_stGv; [apply ret_G|]. exists nb. auto.
    - eapply bind_stG; [apply (rinitD_G nb); try assumption|]. intros u1 d1 R1.
      eapply bind_stGv; [eapply rbodyD_G; exact R1|]. intros [failed saw] d2 (Hd2 & Hl2 & HE2 & Har2 & HA2).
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

  Theorem target_runD_specP : forall X bitmap config payload,
    inputs_ok config payload -> 0 <= bitmap < 2^32 ->
    mspecP (GI X) (target_runD raw_free ps_so set_so_ps TGT bitmap config payload)
           (fun r s mo => exists J, GI (J ++ X) s mo).
  Proof.
    intros X bitmap config payload IO Hbm. unfold target_runD.
    set (c0 := nth 0 config 0). set (repeats := 1 + c0 mod 4).
    set (step_max := Z.shiftl _ _). set (d0 := init_dstate _ _ _ _).
    pose proof (Z.mod_pos_bound c0 4 ltac:(lia)) as Hm.
    assert (G0 : ginv 0 d0).
    { subst d0. unfold init_dstate. constructor; cbn; [| reflexivity| lia| lia| unfold NB_MAX; lia].
      apply (li_init _ _ _ _ AM); cbn; [| reflexivity].
      rewrite repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. reflexivity. }
    eapply mspecP_bind.
    - eapply mspecP_pre.
      + exact (run_repeatsD_G (Z.to_nat repeats) 0 X d0 0 config payload repeats (Z.testbit c0 2) step_max 0 false
                 IO ltac:(subst repeats; lia) (step_max_of_scale c0) G0 eq_refl ltac:(subst repeats; unfold NB_MAX; rewrite Z2Nat.id; lia) d0).
      + intros s mo HG. split; [reflexivity|]. subst d0. unfold dheld, held, init_dstate. cbn. exact HG.
    - intros [st d'] . cbn [fst snd]. apply mspecP_ret. intros s mo [[nb' [G' Har']] HG].
      exists (dheld d'). exact HG.
  Qed.

End SpineP.
