(* The open inflate arms: OP_INF_COPY (23), OP_INF_BACK (24) and OP_INF_PUSH (20), P / L / R each.
   Arm 23 follows             's ZArmsDef4 (arm 12): inflateCopy_m's run lemma for the unbalanced atom (the state
   block, then the window block when the source has a window; a refused window frees the state block), then the arm's
   P / L through want_inf + zliftD_new + note_X + hput_fileX, and R in a restated R section (ZArmsR's is local). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateApi2
     InfBack.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateApi2 InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZDefStatus. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFactsR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmGrowP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD ZArmsGen.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZArmsInf5 () := KReplay.lz_vm "#$5@I47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees7DslSpec6DState6dstate00I8!sw^Zlib2zt!slf4zobj00C56Stdlib6ZArith6BinInt1Z2leK!v7?2!sD=8positive03C!wB;6length!wB>N00C!wBj8d_blocks!swd5RSimD6Lz_req!vZ<3add!sC<4of_NC:!tWZ6Common3Dsl8Dsl!uU$=DSL_ARENA_HDRC!yvdLz!tmp;DSL_BUF_MAX!wGj7REQMAXD!suj?RSDat_bind_room!s}d8DslPrimD:dsl_choic!|\?N!|\I2!tfhMonad5bindD!#5p<bool!}6f!u~+8dsl_flag!sym4tget!v0m2MD!#4[;4negb!sD=andb!}+d8zt_in_ok!spd9zt_w!sq%!w3l3ret!~sp8DSL_SKIP!#82dZArmsD6stageD!v\d5SC_IN!smd6K_ZBUF!|p<6option00I!vt[8Zlib!uw$zmodel<Inflate!#8a$i!s3%_!#?[&!t4k6ZIface5zstrm!#3$e7ZHooksD6zliftD!svmreq_fa!svl2G!vbt6zhooks!#E9e!vc,ghost00C!tyk7InfBackA!yf&BackInit_mC!v+t!yh$K!#:1@2!#BR<eqb!tbs4Z_OK!#;k<unit!#;kiZlibD5znote!#9^;3app!#7&jBytes1sK4!vl&7Strings6!s-%6s!s,$02!sG45Ascii5ascii01!wtB1!t-C1!uFp5sdecZ!#F~dnl!#;1o:DSL_LIBERR!#A4nput!uad:zt_set_win!#39s7ibr!t#$!ujdZArmsGen7ib_instI!sxl8ib_outst!#;hm!uv'9ib_resul!#76v=!#76,_m!w%m5!w%$!svm6!w#%!#B,d!#FR$K!#Zi@1K!y0v1!#XU?!#4pp9fnv_basi!#WP\4!yD$Prelim7z!#Y\$!vU=list!u:^!z];@!z]-End!#>lm!t0'5ibr_s!#95pudecZ!txt6ibr_rc!|bm9ibo_total!tzt8ibr!{]$!t|rcall!szn;ibo_stopped!xqqhex16!#6Moo_h!#Emr<Z_STREAM_END!#@9o6DSL!#Fq45Logic3and!#jk3!sA%2eq!#gp=3sub!vqd!#`7$>!#`7$frame_eq!s|j4CL_r!u534Znat3N2Z9is_nonnegI!#FL&9micromega:ZM!s1';!s^%!tU$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind!#I:,!t\=4K!t\L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!#Nz@!#L-<!#Z=&2!v[<8B!uI&C!y+@CZ!sT$Checker_soundK!|R;1!srA=!sr0C!yZ<4findI!|&i7CapLaws!#RFe!|{'APr!srj6LROOMrC;!stZ4D17b!sy'9ZArmsInf52RZ9killZ_Rr5!tyj3RSD!#V$l7z_kill!sxe!#dk%:z!su$_def!sysinf!vaj<!#pZ+_R!szj5RSDat!xRkeqA!sqj:!#p>&!u`l6tget!stl:!#<w$retgK!#>k;1!t;j=cl_!~H$_mono!#:-E5!#8iD4!#An[!#3;/;!{S$FactsR8!#n@$_R!#4>u:zliftZ_Rk5!u/i!t+,D!#fY2reqs!{,onot!}gm6tput_R!u{sC!#Qg1!uzh!#Kv+op_inf_back!s|nz_stepD_all!#~}F1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation HKfa := (hooksD req_fa G0).

(* ===================================================================== *)
(** ** The requests *)
(* ===================================================================== *)
(** bounded by the u32 [items] alone (the lockstep pass, R) *)
Lemma req_fa_u32_I : forall x c, 0 <= c <= 4 -> 0 <= req_fa (wrap32 x) c <= REQMAXD.
Proof. intros x c Hc. pose proof (wrap32_range x). unfold req_fa, REQMAXD. nia. Qed.

(* ===================================================================== *)
(** ** OP_INF_COPY (23): inflateCopy as a run lemma for the unbalanced atom *)
(* ===================================================================== *)
Definition CIf (a : option inflate_state * Z) : Prop := fst a = None.
Definition CIs (z : zstrm) (t : Z) (a : option inflate_state * Z) (es : list zev) : Prop :=
  exists dd, fst a = Some dd /\ snd a = Z_OK /\ inf_blks dd = za_ids es /\ OI_D (ZO_inf z dd).

Section Copy.
  Variables (z : zstrm) (st : inflate_state).
  Hypothesis HOI : OI_D (ZO_inf z st).

  Theorem inflateCopy_runN : run_lemmaN 2 req_fa G0 (fun hk => Api14.inflateCopy14_m hk st) CIf (CIs z).
  Proof.
    (* zlib 1.4 (      ,           ): the row is Api14.inflateCopy14_m (the copy's window is the source's first whave
       bytes over the new block's own bytes); OI_D carries the reqbits clause *)
    pose proof (OI_D_inf z st HOI) as Hc. pose proof HOI as HOI2. cbn [OI_D] in HOI2. destruct HOI2 as (Hm & Hw & Hrq).
    pose proof req_fa_istate as RS. pose proof (req_fa_window (is_wbits st) Hw) as RW.
    intros t sc cf. cbv beta. change (mkG t sc cf []) with (ggh t sc cf 0 []).
    unfold Api14.inflateCopy14_m. rewrite Hc. cbv beta iota.
    rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 0 [] 1 SIZEOF_inflate_state)). cbv beta.
    unfold ggr at 1. destruct (gden t sc cf 0) eqn:F0; cbv beta iota.
    { (* the state block refused *)
      eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
      left. split; [| reflexivity]. constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity.
      - exists 1%nat. split; [reflexivity| lia].
      - unfold gev. rewrite F0. repeat constructor.
      - unfold gev. rewrite F0. cbn; lia.
      - unfold gev. rewrite F0. intros ps bs _. reflexivity. }
    destruct (is_window_blk st) as [w0|] eqn:Hwb; cbv beta iota.
    - (* the source has a window: a second grant *)
      rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 1 _ _ _)). cbv beta.
      pose (ISSUE := [gev t sc cf 0 (req_fa 1 SIZEOF_inflate_state); gev t sc cf 1 (req_fa (shl32 1 (is_wbits st)) 1)]).
      unfold ggr at 1. destruct (gden t sc cf 1) eqn:F1; cbv beta iota.
      + (* the window refused: the state block is freed (LIFO) *)
        rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zfree_run req_fa G0 _ _)). rewrite ZLogFacts.sret_run.
        eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log fst ggh]. split; [reflexivity|]. split; [reflexivity|].
        left. split; [| reflexivity].
        constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity;
          [ exists 2%nat; split; [reflexivity| lia]
          | unfold gev; rewrite ?F0, ?F1; cbv beta iota;
            repeat (apply Forall_cons; [cbn [req_okT]; first [exact I| assumption]|]); apply Forall_nil
          | unfold gev; rewrite ?F0, ?F1; cbv beta iota; cbn [nZA]; lia
          | apply (balanced_lifo _ ISSUE);
            [ unfold allocs_only, ISSUE; repeat constructor; apply gev_alloc
            | unfold ISSUE, gev; rewrite ?F0, ?F1; reflexivity ] ].
      + (* both granted: the copy holds the two new blocks *)
        rewrite ZLogFacts.sret_run.
        eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log fst snd ggh]. split; [reflexivity|]. split; [reflexivity|].
        right. unfold gev. rewrite F0, F1. cbv beta iota.
        split.
        { cbn [rev app chrono]. unfold gtk.
          repeat match goal with
                 | |- True => exact I
                 | |- _ = _ /\ _ => split; [reflexivity|]
                 | |- (1 <= _ <= _) /\ _ => split; [assumption|]
                 end. }
        split; [cbn [length]; lia|]. split; [reflexivity|].
        eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        cbn [OI_D]. split; [exact Hm| split; [exact Hw| exact Hrq]].
    - (* no window: one grant *)
      rewrite ZLogFacts.sret_run.
      eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log fst snd ggh]. split; [reflexivity|]. split; [reflexivity|].
      right. unfold gev. rewrite F0. cbv beta iota.
      split.
      { cbn [rev app chrono]. unfold gtk.
        repeat match goal with
               | |- True => exact I
               | |- _ = _ /\ _ => split; [reflexivity|]
               | |- (1 <= _ <= _) /\ _ => split; [assumption|]
               end. }
      split; [cbn [length]; lia|]. split; [reflexivity|].
      eexists. split; [reflexivity|]. split; [reflexivity|]. split; [unfold inf_blks; cbn [is_self_blk is_reqwrap is_reqbits is_window_blk iset_self_blk iset_reqwrap iset_reqbits]; rewrite Hwb; reflexivity|].
      cbn [OI_D]. split; [exact Hm| split; [exact Hw| exact Hrq]].
  Qed.
End Copy.

(** the lockstep pass: every grant is u32-sized, whatever the state *)
Theorem inflateCopy_reqsD : forall st t sc cf a g',
  Api14.inflateCopy14_m HKfa st (mkG t sc cf []) = Prog.MRet (a, g') -> Forall req_ok (zg_log g').
Proof.
  intros st t sc cf a g'. change (mkG t sc cf []) with (ggh t sc cf 0 []). unfold Api14.inflateCopy14_m.
  destruct (inflateStateCheck st); cbv beta iota; [rewrite ZLogFacts.sret_run; intros E; injection E as _ <-; constructor|].
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 0 [] 1 SIZEOF_inflate_state)). cbv beta.
  unfold ggr at 1. destruct (gden t sc cf 0) eqn:F0; cbv beta iota.
  { rewrite ZLogFacts.sret_run. intros E. injection E as _ <-. cbn [zg_log ggh]. unfold gev. rewrite F0. repeat constructor. }
  destruct (is_window_blk st) as [w0|]; cbv beta iota.
  - rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 1 _ _ _)). cbv beta.
    unfold ggr at 1. destruct (gden t sc cf 1) eqn:F1; cbv beta iota.
    + rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zfree_run req_fa G0 _ _)). rewrite ZLogFacts.sret_run.
      intros E. injection E as _ <-. cbn [zg_log ggh]. unfold gev. rewrite F0, F1. cbv beta iota.
      repeat (apply Forall_cons; [cbn [req_ok]; first [exact I| unfold shl32; apply req_fa_u32_I; lia
                                                     | unfold req_fa, SIZEOF_inflate_state, REQMAXD; lia]|]).
      apply Forall_nil.
    + rewrite ZLogFacts.sret_run. intros E. injection E as _ <-. cbn [zg_log ggh]. unfold gev. rewrite F0, F1. cbv beta iota.
      repeat (apply Forall_cons; [cbn [req_ok]; first [exact I| unfold shl32; apply req_fa_u32_I; lia
                                                     | unfold req_fa, SIZEOF_inflate_state, REQMAXD; lia]|]).
      apply Forall_nil.
  - rewrite ZLogFacts.sret_run. intros E. injection E as _ <-. cbn [zg_log ggh]. unfold gev. rewrite F0. cbv beta iota.
    repeat (apply Forall_cons; [cbn [req_ok]; first [exact I| unfold req_fa, SIZEOF_inflate_state, REQMAXD; lia]|]).
    apply Forall_nil.
Qed.

(* ===================================================================== *)
(** ** P *)
(* ===================================================================== *)
Lemma armG_zalloc_i5 : forall {B} (g : bool -> MDP B) X k (d0 : DS) n Q,
  (forall ok, armG X k d0 (g ok) Q) -> armG X k d0 (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) g) Q.
Proof. intros B g X k d0 n Q Hg. apply armG_step; [intros; apply dsl_zalloc_mfZ; assumption| exact Hg]. Qed.

Theorem arm23_P : armPZ 23%N.
Proof.
  intros d0 X D L HR. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_copy.
  apply (armG_specP X 23 d0 _ D L P); [cbv; discriminate|].
  apply armG_want_inf; [lia| cbv; discriminate| exact HR|]. intros w Hw. cbv beta.
  destruct w as [[[[slot hn] z] st]|]; cbv beta iota; [| asteps].
  cbn [WINFv] in Hw. destruct Hw as (Hs & Hn64 & HOI).
  apply armG_zalloc_i5; intros ok. cbv beta. asteps.
  intros d1 M1.
  eapply (zliftD_new _ _ X (0 + 2) 2 d0 d1 req_fa G0 CIf (CIs z));
    [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply (inflateCopy_runN z st HOI)| |].
  - (* failure: balanced *)
    intros [od rc] d2 HRf M2. unfold CIf in HRf. cbn [fst] in HRf. subst od. cbv beta iota.
    lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 2 + 2) d0 m Q) by exact (G d M2) end.
    asteps.
  - (* the copy: its grants pending, then filed *)
    intros [od rc] d2 es HRs M2. destruct HRs as (dd & Hod & Hrc & Hbl & HOI'). cbn [fst snd] in Hod, Hrc. subst od rc.
    cbv beta iota. rewrite Z.eqb_refl.
    unfold znote at 1. eapply bind_stG.
    { eapply stG_weaken; [apply (note_X X (za_ids es) (0 + 2 + 2) d0 d2); [exact M2| lia| destruct M2 as (_ & _ & F2); destruct F2; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d3 M3; exact M3]. }
    intros [] d3 M3. cbv beta iota.
    eapply bind_stGv.
    { eapply (hput_fileX X (za_ids es) (0 + 2 + 2 + 1) d0 d3 _ _ _ M3);
        [lia| reflexivity| exact HOI'| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
    intros slot' d4 (M4 & _ & _). eapply resG_stGv; [apply ret_G|]. split; [eapply MP_mono; [exact M4| lia]| cbv; split; discriminate].
Qed.

(* ===================================================================== *)
(** ** L *)
(* ===================================================================== *)
Lemma armQ_zalloc_i5 : forall {B} (g : bool -> MDP B) (X : list (bptr * Z)) k (d0 : DS) n Q,
  (forall ok, armQ X k d0 (g ok) Q) -> armQ X k d0 (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) g) Q.
Proof. intros B g X k d0 n Q Hg. apply armQ_step; [intros; apply dsl_zalloc_mfLZ; assumption| exact Hg]. Qed.

Theorem arm23_L : armLZ 23%N.
Proof.
  intros d0 X D L HR HX. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_copy.
  apply (armQ_specL X 23 d0 _ D L P HX); [cbv; discriminate|].
  apply armQ_want_inf; [lia| cbv; discriminate| exact HR|]. intros w Hw. cbv beta.
  destruct w as [[[[slot hn] z] st]|]; cbv beta iota; [| lsteps].
  cbn [WINFv] in Hw. destruct Hw as (Hs & Hn64 & HOI).
  apply armQ_zalloc_i5; intros ok. cbv beta. lsteps.
  intros d1 M1.
  eapply (zliftD_newL _ _ X (0 + 2) 2 d0 d1 req_fa G0 CIf (CIs z));
    [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply (inflateCopy_runN z st HOI)| |].
  - intros [od rc] d2 HRf M2. unfold CIf in HRf. cbn [fst] in HRf. subst od. cbv beta iota.
    lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 2 + 2) d0 m Q) by exact (G d M2) end.
    lsteps.
  - intros [od rc] d2 es HRs M2. destruct HRs as (dd & Hod & Hrc & Hbl & HOI'). cbn [fst snd] in Hod, Hrc. subst od rc.
    cbv beta iota. rewrite Z.eqb_refl.
    unfold znote at 1. eapply bind_stQ.
    { eapply stQ_weaken; [apply (note_XL X (za_ids es) (0 + 2 + 2) d0 d2); [exact M2| lia| destruct M2 as (_ & _ & F2); destruct F2; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d3 M3; exact M3]. }
    intros [] d3 M3. cbv beta iota.
    eapply bind_stQv.
    { eapply (hput_fileXL X (za_ids es) (0 + 2 + 2 + 1) d0 d3 _ _ _ M3);
        [lia| reflexivity| exact HOI'| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
    intros slot' d4 (M4 & _ & _). eapply resQ_stQv; [apply ret_Q|]. split; [eapply MPL_mono; [exact M4| lia]| cbv; split; discriminate].
Qed.

(* ===================================================================== *)
(** ** OP_INF_BACK (24): inflateBackInit_m grants the state block (pending), inflateBack_m is pure, and
       inflateBackEnd_m frees the pending block again *)
(* ===================================================================== *)
Definition BIf (a : option inflate_state * zstrm * Z) : Prop := fst (fst a) = None.
Definition BIs (t : Z) (a : option inflate_state * zstrm * Z) (es : list zev) : Prop :=
  exists st, fst (fst a) = Some st /\ snd a = Z_OK /\ [is_self_blk st] = za_ids es.

Theorem inflateBackInit_runN : forall z wb, run_lemmaN 1 req_fa G0 (fun hk => inflateBackInit_m hk z wb false) BIf BIs.
Proof.
  intros z wb t sc cf. cbv beta. change (mkG t sc cf []) with (ggh t sc cf 0 []). unfold inflateBackInit_m.
  pose proof req_fa_istate as RS.
  destruct (false || (wb <? 8) || (15 <? wb)) eqn:Hb; cbv beta iota.
  { (* windowBits refused: nothing is asked *)
    eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
    left. split; [| reflexivity]. constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity.
    - exists 0%nat. split; [reflexivity| lia].
    - constructor.
    - cbn; lia.
    - intros ps bs _. reflexivity. }
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 0 [] 1 SIZEOF_inflate_state)). cbv beta.
  unfold ggr at 1. destruct (gden t sc cf 0) eqn:F0; cbv beta iota.
  { (* the state block refused *)
    eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
    left. split; [| reflexivity]. constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity.
    - exists 1%nat. split; [reflexivity| lia].
    - unfold gev. rewrite F0. repeat constructor.
    - unfold gev. rewrite F0. cbn; lia.
    - unfold gev. rewrite F0. intros ps bs _. reflexivity. }
  (* granted: the state block stays pending *)
  cbv zeta. rewrite ZLogFacts.sret_run.
  eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log fst snd ggh]. split; [reflexivity|]. split; [reflexivity|].
  right. unfold gev. rewrite F0. cbv beta iota.
  split.
  { cbn [rev app chrono]. unfold gtk.
    repeat match goal with
           | |- True => exact I
           | |- _ = _ /\ _ => split; [reflexivity|]
           | |- (1 <= _ <= _) /\ _ => split; [assumption|]
           end. }
  split; [cbn [length]; lia|]. split; [reflexivity|].
  eexists. split; [reflexivity|]. split; reflexivity.
Qed.

(** inflateBackEnd frees exactly the state block *)
Theorem inflateBackEnd_runF : forall s z,
  run_lemmaF req_fa G0 (fun hk => inflateBackEnd_m hk s z) (fun _ F => F = [is_self_blk s]).
Proof.
  intros s z t sc cf. exists (z, Z_OK), (mkG t sc cf [ZF (is_self_blk s)]), [is_self_blk s].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** the pending-block twin of ArmGrowP's handle-block replay: frees of pending blocks leave the rest pending *)
Lemma libinvX_of_frees : forall (d : DS) nb F rest ps,
  libinvXZ nb d -> Permutation nb (F ++ rest) ->
  libinvXZ rest (sd_blocks d (rapply (map ZF (rev F)) ps (d_blocks d))).
Proof.
  intros d nb F rest ps (P & O & S) HF.
  assert (PB : Permutation (map fst (d_blocks d)) (rev F ++ (rest ++ slots_blks (d_h d)))).
  { etransitivity; [exact P|]. rewrite app_assoc. apply Permutation_app_tail.
    etransitivity; [exact HF|]. apply Permutation_app_tail. apply Permutation_rev. }
  pose proof (rapply_frees_perm (rev F) ps (d_blocks d) _ PB) as PR.
  split; [| split; [destruct d; exact O| destruct d; cbn [DState.d_blocks DState.sd_blocks]; apply incl_Forall with (l1 := d_blocks); [apply rapply_frees_incl; apply frees_onlyZ_map| exact S]]].
  destruct d; cbn [DState.d_blocks DState.sd_blocks DState.d_h] in *. exact PR.
Qed.

Theorem zliftD_freeX : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X nb k (d0 d1 : DS)
                             (req garb : Z -> Z -> Z) (RF : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  MPX nb k d0 d1 -> run_lemmaF req garb m RF ->
  (forall a F, RF a F -> exists rest, Permutation nb (F ++ rest)) ->
  (forall a F rest d2, RF a F -> Permutation nb (F ++ rest) -> MPX rest k d0 d2 -> d_h d2 = d_h d1 -> d_t d2 = d_t d1 ->
     dspecP (atG X d2) (g a) Q) ->
  dspecP (atG X d1) (bindD (ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
Proof.
  intros A B m g X nb k d0 d1 req garb RF Q (D1 & L1 & F1) RUN HRF Hg.
  destruct (RUN (d_alloc_n d1) (d_sched32 d1) (d_cfg d1)) as (a & g' & F & Hrun & Hsc & Hcf & Htk & Hlog & HR).
  eapply dspecP_bind; [apply (zliftD_G X d1 req garb m a g' Hrun); rewrite Hlog; apply frees_req_okP|].
  intros a'. apply dspecP_pointwise. intros d s mo (-> & (ps & Hlenp & ->) & HG).
  destruct (HRF a F HR) as [rest HP].
  eapply dspecP_pre; [apply (Hg a F rest)| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]];
    [exact HR| exact HP| | unfold zapply; destruct d1; reflexivity| unfold zapply; destruct d1; reflexivity].
  unfold zapply. rewrite Htk, Hlog, <- map_rev.
  assert (EA : forall bs, sd_alloc_n (sd_blocks d1 bs) (d_alloc_n d1) = sd_blocks d1 bs) by (intros bs; destruct d1; reflexivity). rewrite EA.
  split; [| split].
  - pose proof (dinv_zapply (map ZF (rev F)) ps d1 (frees_onlyZ_map _) D1) as D2. unfold zapply in D2. rewrite EA in D2. exact D2.
  - exact (libinvX_of_frees d1 nb F rest ps L1 HP).
  - destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
Qed.

Theorem zliftD_freeXL : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) (X : list (bptr * Z)) nb k (d0 d1 : DS)
                              (req garb : Z -> Z -> Z) (RF : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  MPXL nb k d0 d1 -> run_lemmaF req garb m RF ->
  (forall a F, RF a F -> exists rest, Permutation nb (F ++ rest)) ->
  (forall a F rest d2, RF a F -> Permutation nb (F ++ rest) -> MPXL rest k d0 d2 -> d_h d2 = d_h d1 -> d_t d2 = d_t d1 ->
     dspecL (atQ X d2) (g a) Q) ->
  dspecL (atQ X d1) (bindD (ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
Proof.
  intros A B m g X nb k d0 d1 req garb RF Q (D1 & L1 & F1) RUN HRF Hg.
  destruct (RUN (d_alloc_n d1) (d_sched32 d1) (d_cfg d1)) as (a & g' & F & Hrun & Hsc & Hcf & Htk & Hlog & HR).
  eapply dspecL_bind; [apply (zliftD_frees_L X d1 req garb m a g' Hrun); rewrite Hlog; apply frees_onlyZ_map|].
  intros a'. apply dspecL_pointwise. intros d s mo (-> & -> & HQ).
  destruct (HRF a F HR) as [rest HP].
  eapply dspecL_pre; [apply (Hg a F rest)| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HQ]];
    [exact HR| exact HP| | unfold zapply; destruct d1; reflexivity| unfold zapply; destruct d1; reflexivity].
  unfold zapply. rewrite Htk, Hlog, <- map_rev.
  assert (EA : forall bs, sd_alloc_n (sd_blocks d1 bs) (d_alloc_n d1) = sd_blocks d1 bs) by (intros bs; destruct d1; reflexivity). rewrite EA.
  split; [| split].
  - pose proof (dinv_zapply (map ZF (rev F)) [] d1 (frees_onlyZ_map _) D1) as D2. unfold zapply in D2. rewrite EA in D2. exact D2.
  - exact (libinvX_of_frees d1 nb F rest [] L1 HP).
  - destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
Qed.

(** inflateBack keeps the state's own block id (the model restates it) *)
Lemma ibr_self : forall {Ti To} (inf : Ti -> Ti * list Z) (outf : To -> list Z -> To * bool) s win in_null bytes ic oc in_n,
  is_self_blk (ibr_s (inflateBack_m inf outf s win in_null bytes ic oc in_n)) = is_self_blk s.
Proof. intros. reflexivity. Qed.

(** the request halves (R) *)
Theorem inflateBackInit_reqs : forall z wb, log_reqsN 1 req_fa G0 (fun hk => inflateBackInit_m hk z wb false).
Proof.
  intros z wb t sc cf a g' E.
  destruct (inflateBackInit_runN z wb t sc cf) as (r & g2 & E2 & _ & _ & CASES).
  rewrite E2 in E. injection E as <- <-.
  destruct CASES as [[LT _]|(CH & LEN & _)]; [exact (conj (lt_req _ _ _ LT) (lt_nza _ _ _ LT))|].
  split; [rewrite <- (rev_involutive (zg_log g2)); apply Forall_rev; eapply chrono_req; exact CH|].   (* J3 (e): log_reqsN 1 *)
  rewrite <- nZA_rev, (chrono_nZA _ _ _ CH), length_rev. exact LEN.
Qed.
Theorem inflateBackEnd_reqs : forall s z, log_reqsN 0 req_fa G0 (fun hk => inflateBackEnd_m hk s z).
Proof.
  intros s z t sc cf a g' E.
  destruct (inflateBackEnd_runF s z t sc cf) as (a2 & g2 & F & E2 & _ & _ & _ & Hlog & _).
  rewrite E2 in E. injection E as <- <-. rewrite Hlog.
  split; [apply Forall_map, Forall_forall; intros; exact I|].   (* J3 (e): frees only, log_reqsN 0 *)
  assert (N0 : forall F' : list N, nZA (map ZF F') = O) by (intros F'; induction F' as [|? ? IH]; [reflexivity| exact IH]).
  rewrite N0. cbn. lia.
Qed.

Theorem arm24_P : armPZ 24%N.
Proof.
  intros d0 X D L HR. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_back.
  apply (armG_specP X 24 d0 _ D L P); [cbv; discriminate|].
  asteps.
  intros d1 M1.
  eapply (zliftD_new _ _ X 0 1 d0 d1 req_fa G0 BIf BIs);
    [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflateBackInit_runN| |].
  - (* init failed: nothing pending *)
    intros [[os z1] rc0] d2 HRf M2. unfold BIf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
    lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 1) d0 m Q) by exact (G d M2) end.
    asteps.
  - (* the state block pending until inflateBackEnd frees it *)
    intros [[os z1] rc0] d2 es HRs M2. destruct HRs as (st & Hos & Hrc & Hbl). cbn [fst snd] in Hos, Hrc. subst os rc0.
    cbv beta iota. rewrite Z.eqb_refl. cbn [negb].
    eapply bind_stGv; [apply (tget_X X (za_ids es) (0 + 1) d0 d2 M2)|]. intros t1 d3 (_ & M3). cbv beta.
    eapply bind_stG; [apply (tput_X X (za_ids es) (0 + 1) d0 d3 _ M3)|]. intros [] d4 M4. cbv beta.
    eapply (zliftD_freeX _ _ X (za_ids es) (0 + 1) d0 d4 req_fa G0 _ _ M4 (inflateBackEnd_runF _ _)).
    + intros ra F ->. exists []. rewrite app_nil_r, <- Hbl. destruct a0; rewrite ibr_self; apply Permutation_refl.
    + intros ra F rest d5 HF HP M5 _ _. subst F.
      assert (Hr : rest = []).
      { rewrite <- Hbl in HP. apply Permutation_length in HP. destruct rest; [reflexivity| cbn in HP; lia]. }
      subst rest. apply MPX_nil in M5. destruct ra as [z2 rce]. cbv beta iota.
      lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 1) d0 m Q) by exact (G d M5) end.
      asteps.
Qed.

Theorem arm24_L : armLZ 24%N.
Proof.
  intros d0 X D L HR HX. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_back.
  apply (armQ_specL X 24 d0 _ D L P HX); [cbv; discriminate|].
  lsteps.
  intros d1 M1.
  eapply (zliftD_newL _ _ X 0 1 d0 d1 req_fa G0 BIf BIs);
    [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflateBackInit_runN| |].
  - intros [[os z1] rc0] d2 HRf M2. unfold BIf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
    lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 1) d0 m Q) by exact (G d M2) end.
    lsteps.
  - intros [[os z1] rc0] d2 es HRs M2. destruct HRs as (st & Hos & Hrc & Hbl). cbn [fst snd] in Hos, Hrc. subst os rc0.
    cbv beta iota. rewrite Z.eqb_refl. cbn [negb].
    eapply bind_stQv; [apply (tget_XL X (za_ids es) (0 + 1) d0 d2 M2)|]. intros t1 d3 (_ & M3). cbv beta.
    eapply bind_stQ; [apply (tput_XL X (za_ids es) (0 + 1) d0 d3 _ M3)|]. intros [] d4 M4. cbv beta.
    eapply (zliftD_freeXL _ _ X (za_ids es) (0 + 1) d0 d4 req_fa G0 _ _ M4 (inflateBackEnd_runF _ _)).
    + intros ra F ->. exists []. rewrite app_nil_r, <- Hbl. destruct a0; rewrite ibr_self; apply Permutation_refl.
    + intros ra F rest d5 HF HP M5 _ _. subst F.
      assert (Hr : rest = []).
      { rewrite <- Hbl in HP. apply Permutation_length in HP. destruct rest; [reflexivity| cbn in HP; lia]. }
      subst rest. apply MPXL_nil in M5. destruct ra as [z2 rce]. cbv beta iota.
      lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 1) d0 m Q) by exact (G d M5) end.
      lsteps.
Qed.

(* ===================================================================== *)
(** ** R (generic in the two instances; ZArmsR's section and atom tables are local to it, so restated here) *)
(* ===================================================================== *)
Section RZ.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1).
Variables (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation.Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
(** J3 (e): RSimD's capacity laws, one record (RSimD.CapLaws; True at U / P) *)
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDr k := (RSimD.RSD (CAP:=CAPr (CAP:=CAP) (LROOM:=LROOM) k) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killD (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killD (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2)).
#[local] Abbreviation ARMk k K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  RSDatZ E w (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K))).

Lemma killZ_Rr5 k : 0 <= k -> forall kind p n, RSDr k (KILL1 kind p n) (KILL2 kind p n).
Proof. intros Hk. exact (killD_RG step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm (CL_r CL k Hk) HF). Qed.
Lemma zliftZ_Rk5 {A} K (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m -> forall E (w : dstate (P1 * P2) zt zobj) k, 0 <= K <= k -> LROOM (length (d_blocks w)) k ->
  RSDatZ E w (ZHooksD.zliftD malloc1 free1 req garb m) (ZHooksD.zliftD malloc2 free2 req garb m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K)).
Proof. exact (zliftD_Rk step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF K req garb m). Qed.

Ltac atomZ5 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) _ => eapply dsl_hput_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop _ _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop _ _ _) _ => eapply dsl_hdrop_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear _ _) _ => eapply dsl_hclear_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (stageD _ _) (stageD _ _) _ => eapply stageD_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (keepD _ _ _ _) (keepD _ _ _ _) _ => eapply keepD_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hd_get _) (hd_get _) _ => unfold hd_get; grchain_with atomZ5
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hstore _ _ _ _) (hstore _ _ _ _) _ => unfold hstore; gropen
  | |- _ => gratom_prim
  end.
Ltac fsetupZ5 k := pose proof (CL_r CL k ltac:(lia)) as CLr; pose proof (killZ_Rr5 k ltac:(lia)) as HK.
(** the room chain's budgeted atoms of this file: inflateInit2 (1 grant), inflateBackInit (1), inflateBackEnd (frees only) *)
Ltac atomZp5 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => if ?b then _ else _)) _ _ => destruct b; atomZp5
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateInit2_m _ hk _ _)) _ _ =>
      let k := gproom_k in eapply (zliftZ_Rk5 1 _ _ _ (inflateInit2_reqs _ _) _ _ k); [lia| eassumption]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateBackInit_m hk _ _ _)) _ _ =>
      let k := gproom_k in eapply (zliftZ_Rk5 1 _ _ _ (inflateBackInit_reqs _ _) _ _ k); [lia| eassumption]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateBackEnd_m hk _ _)) _ _ =>
      let k := gproom_k in eapply (zliftZ_Rk5 0 _ _ _ (inflateBackEnd_reqs _ _) _ _ k); [lia| eassumption]
  end.

(** arm 23 (inf_copy), by the value-fact route (                       ): want_inf's answer carries the source stream's
    OI_D, which bounds inflateCopy's requests (inflateCopy_runN: 2 grants) *)
#[local] Abbreviation ARMkO k K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  OKH (d_h w) -> RSDatZ E w (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K))).
Lemma want_inf_RkO5 : forall E (w : dstate (P1 * P2) zt zobj) k, 1 <= k -> LROOM (length (d_blocks w)) k -> OKH (d_h w) ->
  RSDatZ E w (want_inf malloc1 free1 get1 set1) (want_inf malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 1) /\ WOK_inf a1).
Proof. intros. eapply want_inf_RkO; eassumption. Qed.
Ltac atompRW5 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w (want_inf _ _ _ _) (want_inf _ _ _ _) _ =>
      let k := gproom_k in lazymatch goal with HO : OKH (d_h w) |- _ => eapply (want_inf_RkO5 _ _ k); [lia| eassumption| exact HO] end
  end.
Ltac atomZp5c :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => Api14.inflateCopy14_m hk ?st)) _ _ =>
      let k := gproom_k in
      lazymatch goal with HOI : WOK_inf (Some (_, _, ?z, st)) |- _ =>
        eapply (zliftZ_Rk5 2 _ _ _ (runN_reqsN _ _ _ _ _ _ (inflateCopy_runN z st HOI)) _ _ k); [lia| eassumption] end
  | |- _ => atomZp5
  end.
Theorem arm23_RkO : ARMkO 23%N 3.
Proof.
  intros E0 w0 kk Hkk HR0 HO0. pose proof RSimD.Lz_req as HLz. cbn [z_stepD_all]. unfold op_inf_copy.
  gpchainR atompRW5 leafOI atomZp5c fsetupZ5 atomZ5.
Qed.

(**                           SPEED EDIT (no statement changed): RSimD's gpchainR / gpleafR with a DEPTH budget [n] (a nat
    literal), word for word otherwise, so one long room-chain walk can be split over several sentences (each sentence walks [n]
    levels; leftover goals are RSDat or leaf goals, which the next [gpleafRf] / RSimD.gpleafR continues exactly where the
    unbounded walk would). 74% of the walk is its per-step [autorewrite with rdmap] (Ltac profile,           round pr1). *)
Local Ltac gpchainRf n atompR leafR atomp fsetup fatom :=
  lazymatch n with
  | O => idtac
  | S ?m =>
  cbv beta; autorewrite with rdmap;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ =>
      tryif (eapply RSDat_bind_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpchainRf m atompR leafR atomp fsetup fatom)
      else (eapply RSDat_bind_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpchainRf m atompR leafR atomp fsetup fatom])
  | |- RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ =>
      tryif (eapply RSDat_bind_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpchainRf m atompR leafR atomp fsetup fatom)
      else (eapply RSDat_bind_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpchainRf m atompR leafR atomp fsetup fatom])
  | |- RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => gpdestr b; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => gpdestr x; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_retg; gpleafRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_retg; gpleafRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ _ _ _ =>
      tryif (eapply RSDat_post_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpleafRf m atompR leafR atomp fsetup fatom)
      else (eapply RSDat_post_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpleafRf m atompR leafR atomp fsetup fatom])
  end
  end
with gpleafRf n atompR leafR atomp fsetup fatom :=
  lazymatch n with
  | O => idtac
  | S ?m =>
  cbv beta;
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- _ = _ /\ (?L (length (d_blocks _)) _ /\ _) => split; [reflexivity| split; [gproom| leafR]]
  | CLh : CapLaws _ _ ?L |- _ = _ /\ ?L (length (d_blocks _)) _ => split; [reflexivity| gproom]
  | |- _ = _ /\ _ => split; [reflexivity| gpchainRf m atompR leafR atomp fsetup fatom]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ => gproom
  | |- eqA _ _ _ => reflexivity
  | |- _ => gpchainRf m atompR leafR atomp fsetup fatom
  end
  end.

Theorem arm24_Rk : ARMk 24%N 1.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZArmsInf5 ()) [] "#-rqp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10g000PS11Q11p,2P!s'$2O2S12g0010S13O2S14O1g001NQ!s=$2_S15g003eS16O3S17Q13g004mS18g005IS19g005gS1:O1f0O2S1;p,5LROOMg006LS1<Q11g006lS1=Q14O2S1>g007JS1?Q12Q15Q16f2O!s@$@f1O2g008[Q!t0$9iS1Ag00:FS1Bg00:dS1Cg00<?S1DO1O1S1EQ!s@$=CS1FQ!s;'G!sl$>\!s,$?kS1Hp,2S1p,2S2!uu,p,5step1!s-&2p,4Phi1!s,%2p,2RXp,3CAP!uI'!t{%Q1=Q13Q13f3f5f4g00ABS1I!t0'P1!sM%g00BWS1Jg00C5S1KQ!s%&:O1!ts%LO1S1MO5S1NQ!se%!tj$!v1&Q!sA%OQ1=g00CZS1P!t06DjS1Q!w\%EJS1R!sI3O4S1SQ1QQ!sd5!s+$3g00F]S1T!s_7U!s1$Qg00GlS1V!sg53O5S1Wg00I9S1Xg00IWS1Yg00J5S1Zf0!yd$K?S1[f0O1O2O1S1\g00LJS1]!su6g00MXS1^O6S1_!u%80Q13O1!sQ%NnS1`!sI,g00P=S1ag00QDS1bO4S1c!sX,!ss61!zY%RLS1dg00RnS1e!u%$TTS1fO2S1gQ!{~%h!t@%UlS1i!sn3p,7malloc1p,5free1Q1hg00W<S1jg00XLS1kg00YXS1lg00[1S1m!t5$\CS1nQ1mf0g00]fS1oQ1AQ19Q!y1%pQ1Bf4O!{x%_=S1qO5i202hkpB0120S1rO:Q1h!u?$g!zQ$Wf0!s4$dQ1eO1Q1fQ1Wf!s6&!s1&QQ1WQ!ws$_]S1sf3g00`:S1t!we%uQ!y~8aOS1v!u{%aoS1w!sI,p,4get1p,4set1g00c?S1x!sQ%c\S1yg00dkS1zg00eLS1{g00ekS1|Q1q!s%$|!s+'|Q1qO8S1}Q1zQ1{!s=-!sI4~!sI4q!sI220!sI'|!s%1q!sI,1!sl1q!sl62!sl-q!sI93!t71!sI74!sI4!uH325!tZ-!t72q!sI&6!sI$!v<%~!s2-{!sR1|!s~07Q1zQ!sa&!v'/!sO2!sL$!uc2!vT2qO8g00fKO2S28O2O2O2S29!s/%!s$81S2:Q!xy'flS2;!{E$!{=$9O1O2S2<O1S2=!sK%Q1y!tz1!w\/!uK1>!sO$4Q!tV'O1S2?!sl&2;f3!|l$h?S2@O3O3S2A!s,%BO5Q1vQ!#4%:iCS2CO6S2DpB0000S2EO8!#67;Q!#5u%!sE6!|7&j[S2F!|Z6kjS2G!~R$m6S2Hg00nOS2Ig00oaS2JQ1Qg0116Q2IQ2JO2S2Kf9g012SS2L!s;%g0142S2Mg015BS2Nf1g016SS2Of0O1Q1qf7g017[S2P!~O$!#5Z&|f7O4g018;g019PS2QQ!s%$g019nO4S2Rg01;ES2SQ13f7O2S2TO;S2UQ!tH'Q2MQ2Nf1Q!t9'|g01<RS2V!t1%!t?2qf7O4Q2RQ!sn%Wi217prefeedn0112100020000O3O2S2XO5S2Y!v_$!#7U8f!#76$2Z!wG$!#71F2ZQ1jQ1kQ1lQ!#6u$1=2S2[!#6u%1>TS2\!uR&1QQ2Kf;!uc33Q2Of2!uE%9!uX3|f9!uX&!vR$9O2S2]O;S2^!sm=|Q!vM<!ss'!si$_!vB3f4O4!#8J%2`O:S2a!uV$!v7&!#8M%!zO:Q!#7[<!}60!#3g-!#6C$!#5~$!~|%!#5D$!#5#$25Q!~^61S2b!}A+!~O,>!~O%cO1S2d!~O7!tE'28O2S2e!sr'f!#3H&1?kS2g!w,&;O2S2hO1S2i!#3C<q!#3C8j!sO$>Q!#5B2!#7\3k!#3f+!tY$l!uM-QQ13f=Q19Q1:O1Q2Q!wq2!vr'!#4E,g01A>S2m!z'0=!y<35Q2Of4!x{%;!z'5;O4S2n!y9$hO;S2o!sf=!y|>!sl$p!sl,q!}C41!vu62k!y0,!#9k2!vX/!x1&r!vX,s!#7B+0O1Q!#7=&tO3!s$,S2u!s,%v!#7L%!{-b!u&&!#;@4|!xV3w!xy7!#;c37Q!zS&!uL+x!uL'gg01BVS2yg01CjS2z!xQ0>!wi36Q2Of5!wP%<!xQ5<O4S2{!#3Y+<O2S2|O;S2}!sp=!x[>!sv$~!sv$|O;S30!x[3S31O1!x`9!~F%3!x`4!vb33!~{$32!w31!}4633!|c/!vg%34!vg/EDS35Q!ta<3!#4/$!#@e$!x$$!~/&!s+%kQ!z6+!t/-6!};/FXS37!t/=!#3C/|!{@6!sy%8!#4F'GnS39g01IAS3:!s~'!{I%!{F03;!#?e=!#3X$Q1sQ!#3#1?!xb37Q2Of6!xI%=!yT5=O4S3<!yT,=O2S3=O;S3>!sp=!yT>!sv$?Q2RQ!sl%@!yT3g01JQS3AO2g01KnS3BQ2Cn010!s#$!sK$S3CO6!#B2$O8!#B:%3DO8i221ei231zi243rcen200112200012112312!#;6$2!s^'O8i252t1!s<$5O8!t7-101!#3;]!#F%&!#:S/8!#Qk$!#7r4f2!xR&S3EO3S3F!xP%GO5Q2EO8i262osi272stn10112600021112701i281pi292z1!ug&8!ug'6129i2:1ri2;3rc0!sF&:!sF'812;!uq$:O8i2<3inb!s5$<!v$0001i2=1t!sA$=!vY$121O8i2>3wbc!s5$>S3HQ1=!vP&!#Vw0!zI%R!s?3O4S3IQ!#VJ'!sZ1!#G9$T!sZ7J!s1$QQ!#V@$!s]13O5S3KQ1\!{}&!sD2Q1^O6S3L!tA8!#Ub'Q!#U]$!sD'aQ1bO4S3M!#US1!sd1h!s_$i!s?3!#Dq'2!#Dq%2!sQ$!#Dq$!#Sv23K!#Sv33K!#Sv'!s1%QQ3KQ!#S]'!tR1!zY-!s?%!zY%2!zY%2Q!#Kx0!v:32CO6S3N!|_'O!#Ks'!w`6!wK&!tR;!#Kn$!s?02XO5S3P!#<y+!sD1Z!v]L!#HP'2`O:S3Q!#F1/!v`%!v9W!#>e/!sbQ!#700!vu3!#4[6RO8!#4JF!#4D?!trRGO5Q3OO8!#3F4!#3;6!#3/>!#3$8!~{3!~t'SQ17!tj$3g01MBS3Tg01M]S3UQ13f1f0O3S3V!#d@+@g01N7S3Wf6!#G5&!#<g$i2?2a2!s}$?i2@2a!tA%@i2A2w'!s2$AS3Xg01NTS3Yp!#7F%!v,%1!v2&!#ewZ!#eq$Q1NQ1Og01OjS3Z!s~0RXcap!sc1p,2CLf3g01Q6S3[Q!#gv+3\Q18Q2QQ1GO2S3]Q3[Q1C!sD+^!sD'EO2S3_!|_$Vg01QYS3`O1Q10Q3`O1g01RE!vc$O2S3ag01RcS3bQ13!sB$SAS3cg01SeS3d!s;'TPS3e!yD$vg01ToS3fg01UOS3gQ!sL&Q!sG'Q!sB$V3S3!#c5$1V^S3i!x:$!w^'S3jg01WAS3kg01W!#5Z$:O2S3lO4g01XKS3mO7S3ng01XkS3oQ1vO1Q!t<9Q!t7$Q!t2%2QO2S3pQ3kQ3lO4Q3mO7O8g01YM!sb,fO2S3qg01Yof0f2g01ZaS3rQ1QQ1|O2Q3U!#XL$[;f0f2O2Q1|O3dg01[g!t2%f1O3O4S3si2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x!zA%ES3t!up$;!x#%f1O2pB1000pB1!sE$uf0f6f5O2i2F7__arith!so$Fi2G5cstr0!s5$Gi2H4cstr!s4$H!uf$\FS3v!z&5g01]WS3w!s@/!z</f3O5g01^cS3x!s:-2!s<$`1S3yf4Q3\Q3]Q3^Q3_Q3tQ!tv$7f6O2!tk%!tb%!tZ&2!uY$dQ16O!#jO$1aNS3z!|vZQ!u0>7O5!#5,'g01bYS3{!t5'P1g01ckS3|!s8,!#ZE4!z;$e>S3}!sLAf2f1f0O7S3~Q!t2%!#6T%!t,%!#6H&!#9z2O4Q!t$%!sG=!t$+40O?i2I1n!xz$I!s+$8i2J4kind!s4$Jg01fQ!vfv5O5S4!#F6'M!xH$?g01geS42!t>[!sw,=Q1=f7f6!#5l'i2S43!st,!sN+O5OCei2K2HK!yb$Ki2L3CL!{K%Lf1OEQ17Q1=!#6t+<Q1>Q!#wv-1O4O2S44f5O2Q!#v|q!#Eu$3f6f8f2Q1SQ!#El-!yR%!sQ'!#f#-!#o_$\Q!#s`BQ!#s<A!#Dg,!s?/!#re7!#bZ0Q!#rL%Q!#rG%pQ1Bf5O1O2Q1qO5pB0120S45!#r4[u!#Lor!#=c$1Q!#j`%46!#LO%!w3D!tU;!#f\;!#E#$!#cWp!#bg7?!uI'!#\]$47O5Q3D!#Cfe!w;a=Q!#PS%48!w&&!#D#~!#D#+S49!#O9?!#N|'!#Nd$!#NIC!#N4t!{v4!#N4~et2Q!{L$!#Me_!#MMA!#Lrj!zz%!#Kb~!#Kb8!za$!#Kb~!#Kb0S4:!#KZ'Q3TQ!#KD/Q3Wf9!#K?0!s\$?!s+$@!s+$AS4;Q!#K$qQ!#9u/!#J{J6!#CH79f8!#CH78Q!#Dw6!#?$>!zx$!#Dm+6O2O5Q3yf7!tF8:f9!#DhFQ!#Dcw:!#Dc,Q3~Q40O?!#BQ-!#BI'j=!tLv8O5S4<!tO%f:f4O>Q!#BA]<!y++Q1Qf:f4!y,&!#B<6QO5OCe!#B6$!#B/%0!#B/%Q!y{+44f8!#Aot!#=7$3f9f;f2Q1U!#8'+!#AP~!#AP[7!#AP3=!#AP~!#APP<O1O2S4>!#AS,?!#ASc!$+\3Q2Gf0Q2H!#m%/:Q2UQ2W!$%w54@!#v:;!$%i]Q!$%d%Q!$%_1<Q2^Q!$$3?4AO:!#CW~!wP$A!$>X%4B!sC'!#~r%Q!#~['!#}Q4>!#}QO!#qK2>Q2oQ!#{|7!#zr0!y-%C!#zob!#y`,Q2yQ!#yV1?Q2}Q!#w|54D!#u8,!#vb,Q35Q!sB1!#uu+Q37!sB2!#u>%Q39Q3:!sB'!#u454E!#u4V@Q3>Q!#sZ4Q3AO2Q!#sP64F!#es2!#I0~!#I0G!zI-;!#Jz%!#IA&G!#IA~!#IA'S4H!#7m%!#Hr~!#Hr@=!#Hr~!#Hr6?!#Hrb!#oY5!#6=0!sA0!#oVV!#5T3!#I_\C!#oS\!}O1!sb13Q!|^x!toR!#oP~!#oP+S4I!#Jd@<!#JdDJ!#Jdr5!#Bj/!#JdJ9!#ID7<f;!#Jdi9!#Jd09!#Jd&:!tF8=f<!#Jd~!#Jd@=!#JdJkOS4K!tOv;O5S4L!tR%f=!#JgbL!#4p,5f=f4!y0&!#Jg65O5S4M!#Jj:5!#Jj-;O2Q1XQ1YQ1Zf1O1Q1[f1!#Am&NQ1QQ3rQ1Qf0O2S4O!#q<$!sW,2!sW%2!sW%f0O3!sX$!sK14!sK%4!sK-!u~\!w%%!#4S+13fBf!#Mt$Wf1!#Km~!#KmV=!#J$$P!#Kp/Q!#Kp~!#KpPB!xW'R!#Kp'S!#Kp~!#Kp,@!#Kp<T!#Kp~!#Kp2B!#KpDU!#Kp~!#Kp%G!wP'V!sC'!#KpED!#Kp_D!#KpOW!#Kp~KfE!#Kp:X!#Kp=X!#Kp=X!#Kp=X!#Kp;Y!#KpVF!#KpSZ!#Kp~!#KpV4B!#K_'[!#K_~00!#IS%f1!#KR~!#KR;Q!#KR~!#KR6S!#KRvT!#KRpU!#KRkW!#KR]Y!#KR?Z!#KR~!#KRH[!#KR~!|#$!#KI>C!#KIBOCi2M3HeqpB112Mf1!#Be2!|V$[f3!#9`&\Q1|O3g01l]S4!#5G'!us%1!ux&!#BnVAf5Q1^!s%$!uG?B!$91,4^!#Mm:_g01moS4`!uD$3!t#%O3S4a!su,!$,835!$,8$bQ3Wf?!t5/cO2S4dQ3r!sq%O2g01nJS4e!uj0!#Ms:Q4bf?Q4c!#LY/13Q2VQ!$<z-Q3aQ!$<i%Q3c!$:{8nQ!$;E%g01o_S4f!sM9!$;a?pQ3kg020CS4!#4z$lQ3jO3S4h!$;i%S4i!siA4h!$<A07O8Q3qQ3spB212B!s+$C!s+$D!wV$E!vU$;Q3T!$?|%3Wf1!v~/jO2S4kQ18Q4jf!zh$!$;B-f0fBfAO2S4l!#Oz4f3O;O4Q3TQ4aQ4dO2eOD!#JEo!zU$_Q3LQ4_OCe!uG$M!|2&4\Q1qO3!#pcr!#K=,3f?!tP%c!#:u4!#=P0!#KIh4>!#K:/m!#K:~!#K:D4B!#J~'n!#J~~!#J~,?!#J~<o!#J~~!#J~2A!#J~Dp!#J~~!#J~%F!#8D&q!sC'!#J~EC!#J~_C!#J~Or!#J~~KfD!#J~:s!#J~=s!#J~=s!#J~=s!#J~;t!#J~VE!#J~Su!#op~!#opb@!#op1v!#K7qS4w!#JVsm!#JV~!#JV6n!#JVvo!#JVpp!#JVkr!#JV]t!#JV?u!#JV~!#JVHv!#JVqS4xQ4_!#n,r!|?%!#@4/!#n2J?!#lj4Q!#Ci6!#n,U?!#n,0?!#n,&@!#n,7CfB!#n,~!#n,@C!#n,I20f!tLvAO5S4y!$n_$fCf7!#n&`y!y+1!y4+Cf7!y2&!#n46!sK%!$9z43!#n6%!sF%!#n;-A!$:#t!#8+$3Q4^fDf2!#God2c!#Go/zO:S4{!#95R!s\$|!#ld~!#ldNC!#D:&}!#Hd'~!#Hd~!#Hd,A!%=D<qf8!%#Y48!%:_-8O2S50O;!%>0=!%#S<!sp&50O;!#J2551!#J2~!#J22C!%=]>:!u|5:O4S52!v#,:O2S53O;!%=]W!ss$!v&%3!v&5!#K^,55!#K^~!#K^%H!zJ&5!#H,'f!#I=,|!#H1'!#Kc4E!#Kc_E!%:{><Q!%5;%|!w&5!%:c7!%4q'!#L[H57!#L[~KfF!%7}>=Q!%1:$3=!uS5!%7[6!%0p+!#MS358!#MS<!sB1!#MS0!sB1!#MS0!sB&!#MS559!#MSVG!%4S>>!|z5>O4S5:!|z,>O2S5;!vI5!%4PG!ss$!w4$5;!v^5!#O#<5=!#s#~!#s#WR!#Nn&5>!#NniS5?!#Mj~!#Mj4~!#Mju!#9/0!sA0!#MjV!#6r3!#Mj[!#3j0!sbR9!#Mj>!z[x!toR>!#MjiS5@!#nd@E!$=PC5Ag022AS5B!{4$!#:2%!#D#&g023_Q1oQ4PO2fDf2fB!#mUnQ!#mP[Q3j!#le%Q3n!#lhT!v4+Q18!s3'!#l`7EfD!#NR6f0O;!w@$h!#J-,Q3W!$-R+O2O2!~{,!#lxnHf3!#j$~!#j$@q!#HB&5C!#HB~!#HB,D!#HB>;Q!%Ta+!#G~G!%TI'!#Gl6D!#Gl~!#Gl2F!#Gl>!#@t>!#GM6!#@t<!#G8-E!#G8~!#G8%K!#dM%!s@&!#G5-SQ13f?O2S5FO!#G?<H!#G?_H!#G?>?!#Af4?O4S5GQ2RQ5F!#GTI!#A\2!si$H!si'!#GiII!#Gi~KfI!#Gi>@!u}5@O4S5J!#De+@O2S5K!#H0H!v/4!ss$L!v/$K!#HE6M!#HE=M!#HE=M!#HE=M!#HE;N!#HEVJ!#HE>A!v^5AO4S5O!v^,AO2S5P!#HEY!ss$Q!v^$P!#HEOR!#pF~!#pFbE!#S1&S!#HY'T!#HYc!#HM~!#HM05C!#HMvD!#HMpE!#HMkI!#HM]N!#HM?R!#HM~!#HMHT!#HMc!#HD@I!$:KDf!#CG'!zq0!#DVnLf7!#DH40!#DH5XQ1sf4Q!&,~%5U!~Xg!#^O+!%`i,4!#7I/S5VO5S5W!~a$S5X!#Dw~!#BO7!#Dw-!#BO>!#Dw6!#BO<O2S5Y!#Dw~!#Dw2H!#Dw>?Q!#@l<!#Dw6!#@W<!#Dw-Z!#Dw~!#Dw%M!#8~&[!sC'!#Dz,5PO!#Dp<J!#Dp_J!#Dp>AQ!#=|$!#=r6!#D[6!#=]<!#DF9\!#DF~KfK!#DF>B!#@f4BO4S5]!#@f+BO2S5^!#DFY!ss$_!v/$^!#DF6`!#DF=`!#DF=`!#DF=`!#DF;a!#DFVL!#DF>C!v^5CO4S5b!v^,CO2S5c!#DFY!ss$d!v^$c!#DFOe!#ee~!#eeWV!#VE'f!#D2%S5g!#<}H!#Ck40!#Ck4!#:c'!#>XQVO5S5hQ3OO8S5i!#CqoY!#CqpZ!#Cqk\!#Cq]a!#Cq?e!#Cq~!#CqHf!#Cq%S5j!yuK!#C`>M!$OU,5k!#Cc>!#BT,!z[$!#C`nPf;!#CM+0!#CM/6!#CM'l!}_g!#=#-J!#=#&m!#<34f6!#Ca1nO5S5o!#aW~!#aW'H!#C^>!#A6>!#C^6!#Zg=2S5p!#C^~!#C^2J!#C^>!#?o>!#C^7!#?o;f5!#C^+q!#C^~!#C^%O!y]'r!sC'!#C^-cO!#C^<L!#C^_L!#C^>CQ!#=<$!#=26!#C^7!#<u;!#C^9s!#C^~KfM!#C^>D!#?~4DO4S5t!#?~+DO2S5u!#C^Y!ss$v!v/$u!#C^6w!#C^=w!#C^=w!#C^=w!#C^;x!#C^VN!#C^>E!v^5EO4S5y!v^,EO2S5z!#C^Y!ss${!v^$z!#C^O|!#<NnS5}!#9$rI!#lz0!#8},5!#8}1!$<o&S60!#==4!#Ce+0!#Ce&l!#>LXnO5S61!#`Utp!#Cbpq!#Cbks!#Cb]x!#Cb?!z:q62!trY!$/:&S63!yN7!#CQ>!#~C,S64!#CQ>e!z-$QQ!%7f/sf7!#BI%!%7]4sf9!sB/!#D%nUf@!t4$Wf!#kgsN!#=/%65!}g6:!}g166!#~<~!#~<,!#=L80!#=LI0!#=LK2S67!#Cc~!#Cc2!#9g8!#Cc%EQ!#9R$!#9H;!#Cc2!#93;f9!#Cc'68!#Cc~!#Cc%S!#~<AGO2S69O!#Cj<P!#Cj_P!vL39!#Cj,G!#=]4GO4S6:Q2RQ69!w159Q!#~<E!si$;!si'!u%1S6<!#D?:6=!#D?~KfQ!uC3:!#D?,H!v$5HO4S6>!#@_+HO2S6?!v25:!#D?F!ss$@!v2$?!v25AO3S6B!#DB<!sB1!#DB0!sB1!#DB0!sB&!#DB56C!#DBVR!ur3;!#DB,I!va5I!$T[-IO2S6D!v^5;!#D?F!sp&6D!v[5E!#D?>6!%Vqq!%9`%!#=0V66!#{uu67!#BFo!#5h3!#BF[!~+1!sbRC!#BF>!xAs!#AH>V!#AH-G!%5}<N4Heq!$@q$N!%5~/sf8!#\m&6HQ1|!%,%tv!u5'WfR!t|/IfTf?!#A-M!#s[+!#@r,9!#@r1JO5S6K!x&@!sI$LQ2EQ3O!v{AU!t}/MO2S6N!$Gv76O!$oArvQ!v=&6KQ6L!$o=JQ6I!$Hxpi!$H2BS6P!v^$;Q4k!&Ij/6Qf0fUfT!%_j8S6R!$pfRQ6I!$pg/Q6IO2O5S6SQ3yQ3WfS!ws/T!u~06PQ!t^$VfU!$p{8S6!%<X$!$p~~OMQ6GO!$q#FS6Vg025DS6W!tSW4sub!sC$ame1p,3io!|`$ub2!s;&2!s;$2!||1!|41!zY&5HXget!s-$set!uQ?3WfT!wG/XO5S6Y!uc'D!~&4r!~&6;!~&2ZfVfAOL!$rt]!tP,vQ1vfVfA!#3v>6ZO5!#3@?ZO5!$sL7vO5S6[OCS6\eQ6\!$sQ0=!$sQ%v!$PD-6XO2S6]Q!%E[nWf2Q2CQ2C!#5'@X!wm/!%E[:6_Q!%EV'!sz$O3S6`Q6N!%Dw%2CO2S6aQ!%DuJ1@Q6MQ6M!$VG~!$VG&!%D1H!%Da'!$VGDS6b!#5;%3TQ!%Cr&Q4j!$V92S6cf0fXfWO2S6d!#3n4f0!%Cv&!vi$!%Cvt!xp$DQ3NQ6_OCS6eeQ6eei2O3HR!$x]$Oi2P2a3!s2$Pi2Q2w!s>%QOJ!tXpTf?!#M=<6K!#W,-2!|Y1!sG$L!#E]$6O!%F4&N!#@@%6H!%F4w!#XK$3!#<c&!&7r+!#XXa!$1134!#XX,BQ!$0t$!$0j64!#XX6!$0U;O2S6f!#XX~!#XX2!#ny8!#XX%DQ!#nd$!#nZ;!#XX2!#nE;f8!#XX+g!#XX~!#XX%R!#XXAFO2S6hO!#XX<O!#XX_O!vL38!#XX,F!#Qs4FO4S6iQ2RQ6!$^I58!#XXF!si$j!si'!#unH6k!#XU~!#[W:!#XU%GQ!#[BA!#X61!#[,:O3S6l!#Wv=l!#Wv=l!#Wv=l!#Wv;m!#WvV!#[Y8!#Wv%HQ!#[D$!#[:;!#WZ1!#Z}:!#WE?n!#R&^S6o!#6E+!#875!#V-6f!#V-pg!#V-kk!#V-]m!#V-?!w&bpQ!#Q7t5!#;R06RQ6SQ6UQ6VQ!&+g\!#H]&fVfA!%=D_!#IN+5Q15!#IN$!&+H$!&+03!#HM&5Q6]!#X$z6M!#BY$!#>S71!#>S2!#<'81!#<'I1!#<'JO2S6qO5S6r!|u8!sA$s!#>q~!#>q0!#:{8!#9}&Q!#:fA3!#4x1!#:Q9S6tO3f:!#>t+u!#>t~!#>t%T!#>t;6?O!#>j<Q!#>jY6A!#=/;v!#=/z6EO3S6!$22=6!$22=6!$22=6!$22;6!$22WS!yT3<Q2Of7!y|%J!#Ay4J!#ln-JO2S6y!z@5!sj,!#B$=!sp&6y!#?P6z!#<O={!#8KVS6|!#;knu!#;kk!'8V]6!$-;?!vF[}Q6_!#etu!#8@$6rQ6s!#etLM!#bt4Q!#V#6!%V4TQ6M!#dL1M!%V6%Q6G!#d:7YfX!%V7~!%V7?Q3WfY!$jN,!%VDI6V!tYyW!#^P-~O5S70!#=U+3!#=U+6tO3O2S71fYf4O?!#@N]!t/+1vQ1vfYf4!#>{671O5!#=R6!s>$6[!&F&:!#bG0~!%Vns!#3h%3Q3WQ6^Q2QO2fZ!%VvJ!#>mD6AO3f<!#=Y'72O:S7!#5$R!s\%4!#>:~pQ1BfV!#>:<y!#>:=S!#>:P6z!#>/875!#T8~KfT!#;P2=Q2Of8!#;7$K!#<<4K!#<<-KO2S76!#<<4!sj,!#<<=!sp&76!#<<577!#?n<!sB1!#?n0!sB1!#?n0!sB&!#?n578!#?nV!'qY3>Q2Of9!uS%L!vX5L!vX/LO2S7!#X-5!sj,!vX>!sp&7!#X@67:!#?n<7;!#<NNS7<!#>oh!{%1!sbR8!#>o>!uGS=!#pE@[!#:N,!#pB87>Q5BQ2ZQ2Q!#44'g027d!#52,<O3f;!#6-%6^!%G=~!%G=Np!%G=&4i!%G=T2QO2Q4k!%G+3[fZ!%G+>2Z!#:E-3WQ3WfZ!w&,!s}$!%G4%!yx$!#n\n^!%G4%!#8e{Y!#goAMO2S7!#P'>V!#go_V!#3@2?Q2Of:!#3#$M!#4+4M!#3:%!#a~5!s`,!#3z=!sf-!#T>17@!#Qc:7A!#:Z~KfW!u@3@Q2Of;!u#%N!uz5N!#7$-NO2S7B!v+5!sj,!v+>!sp&7B!v+5CO3S7!&y?=7!&y?=7!&y?=7!&y?;7!&y?WX!uo3AQ2Of<!uV%O!v[5O!v[/OO2S7!$kA5!sj,!v[>!sp&7!$kS3S7G!#hv>7H!#8<H!#:QfA!#:Q]!&sE?!u;M!#:H>_!#L=,7I!$X3>!#5V$!$=DzQ7I!'\u$7Jfaf6!#6IYZ!#6I;7BO!#6?<W!#6?Y!}Y%K!#4b9LO5S7M!xO@!sI$N!#50x7GO3S7O!#3F=O!#3F=O!#3F=O!#3F;P!#3FVY!~Z3BQ2Of=!~A%P!#3F4P!#3F-PO2S7Q!#3F4!sj,!#3F=!sp&7Q!#F}6R!#3F=S!}13S7T!~D\P!~D@!t96U!~1Ab!~1/V!#EV:W!#]~t!}q&7MQ7N!#]~K7J!#FWo!#F@E!&T|$4hQ3pO3S7X!'ig'!$7?A7Y!w;$;!&TJ'Q4j!#4b%Z!$7B17[f0fbfaO!&~SgQ7J!#`>07J!#`>&!#G1$`!#G11!vp07YQ!t]$cfb!#`R~!#`RBQ3Wfc!tv2S7\!#`]GQ!$Er~!$ErsQ3Wfa!u`4]O5S7^!uc'D!#:d>\!#:d<Q!#:d=Y!#:dP7R!s=,sQ3E!#7t2O3S7_fcf8!$G;_!ui,vQ1vfcf8!#:p>7_O!$G;?!sF$6[OCS7`eQ7`!#cZ04!#cZ67]!&;Jt!#@E-V!xN&afdf2!#KNbZ!#:e2CQ2Of>!#:L$Q!#;Q4Q!#;Q-!tU$b!#;Q4!sj,!#;Q=!sp&7b!#;Q6c!#?'=c!#?'=c!#?'=c!#?';dO5S7e!xu@!sI$f!#?QT[!v:3DQ2Of?!uy%R!v~5R!v~/RO2S7g!v~5!sj,!v~>!sp&7g!$5fN7h!#>;&S7i!#>b=!sM-j!#>Z@e!#>Z-kO2S7l!#>]8m!#>]u!|1%7eQ7f!#>]La!#:k7efd!#<Jja!#<J1a!#<J&7\!tI8ffe!#<6~!#<6Ff!#^92!#<3~!#<3~!#<3@d!#<33nO5S7o!#<33!#6R?\!}f3EQ2Of@!}M%S!~R5S!~R/SO2S7p!~R5!sj,!~R>!sp&7p!#6R6q!#6R=q!#6R=q!#6R=q!#6R;rfff4!#=_`o!#=_/ff4!#=_?r!#=_Ar!#=_'seQ7s!#z;E7nO2!$]Yogf2!#8w;]!x_3FQ2OfA!xF%T!yK5T!yK/TO2S7t!yK5!sj,!yK>!sp&7t!#8wOuQ7u!#8H@h!#nQDv!$_m+!sw$O3S7wQ7l!$_m%7uO2!$_jN3WQ7k!#KV$7k!$_r~!$_rP!#OW+!#n|M!$_o'7Z!&7&5hfg!#n|:!$_i$!ve$!$_it!{$$!#A777uO6!#>l:uO6Q7vOCei2R3HR9!ub$Ri2S2a6!s2$Si2T2w!s>%T!$`:qdf2!#^&<7eQ7i!$`:>7fQ7jO8Q7m!u5$U3HR!$K_$Ui2V2a!$b=$Vi2W2w!s>%W!u5raf6!u5>MQ7T!u5@NQ7UO8Q7W!u5$X2z!}>%X!s+$9f1f0O2!%[z'1!#fB'!#u#p]f2!#u#/1!#u#rX!#Qv<!%7@>U!#QvQ:!#eN9x!#s2z7@O3S7y!#=O=y!#=O=y!#=O=y!#=O;z!#e$G7K!#8j={!#oSU!%1JX!wA1!sbRz!#d5?{!#oSf^!#;JB!}M$Y3HR7!s6$Y!#3V&Z2w!s8%Z!#3VqZ!#5e8!$;<$73Q7<!#3V8!sG&4Q7=O8Q7>!u/$[3HR!#7h$[i2\2a!$-+$\i2]2w!s>%]!u5rW!#7t>6rQ6|!$q0?sQ6}O8!$sF$7|eQ7|!$q7$O!s+$P!s+$!$s3~!$s3-!%Jq&6o!%9IA6p!$s30i2^1bn0112^01!%5\$f0O1pB212N!s+$^!u7pQf<Q5}Q62!{R>6I!{F>_1i!s4$_!$rR$!#^Yx5kfOf:Q5WQ5h!%4lFP!#W?-}O2S7~!#E{780!#W?t!tz0!#W?J5k!$LX7PfO!#W?i5k!#W?05k!#lc+fN!#Ry,!tU7QfP!#WK~!#WK@64!#W7~!#W7~!#W7=!$vm+O2S81O5S8!~y+DQ5nfQf<!#Sg_8!#5s-v!~E%oQ61!#S,$83eQ83!#S,08!#S,681!#S,qR!%1`E6T!#Pb984Q4`Q6`Q7~Q!%18P7}Q7}!{B1bQ6cf0fSfR!#N+@!t=$!#N+tR!%-o'84!#8L&!#:H~Of:Q5XQ5iQ80OCei2`1o!%bb$`01!%bb$_01!tAt!&B]95!%HG&85Q60!#<1?1!%-Jd!&s\3!%|a->Q!&sG$!&s=6!%|a7!&s$;O2S86!#JM;!$nWu!&XE3!%|a-@Q!&X0$!&W~6!%|a7!&Wi;!&AA,87!$nTy!%fD+!%|M-^!#OG=K!$5}Y!vY%!%4M3!%|M-!%4M>!%|M7!%4M<!#Pc788!$Do~!%hT5!%|M-!%hT>!%|-6!%hT<S89!#Qt<!sB1!#Qt0!sB1!#Qt0!sB&!#Qt58:!$7vV!$zQ3!%{q-!$zQ>!%{R6!$zQ<!#S8<8;!%Xao5X!%yh>!&>O&85Q63!#K??1!%-ZP!#5/0!sA0!$qmV!#3N3!$FQ[!|Z1!sbR:!#U|>!x#si!x#6!#<z%a2z0!s]$a!s+$`!#`J8`!#`JrKf!,R'$!&vKE5g!#=;~Q!'7J6!#=;-!'7J>!&uO7!'7J<2S8<!#=;~!#=;2G!#=;>!#?c>!#=;7!#?c;!#=;-=!%+i~!%+i%L!#em;5KO!#=L<I!#=L_I!#=L>!#A#>!#=L7!#A#;!#=L9>!#=L~!&A75!#=L-!&A7>!#=L7!&A7;S8?!#=L=?!#=L=?!#=L=?!#=L;@!#=LVK!#=L>!#B}>!#=L7!#B};!#=L=A!#8Ko!yJ^!',b,!&sO%8B!&sOO!#811!&s,;5j!#>oo<!#>op=!#>ok>!#>o]@!#>o?!yJw!toRB!&rJO!#dt@L!#oGE!s/$!%_;$8!#@D88!#@DrGf!'8x,!#@4$!'7w~!'7w/5S!&`X&8!'7w~!'7w-C!#AN>:Q!'V$$!'Uv6!#Wc74!sT'!#AN6!'7w~!'7w3E!#AN>!#Cv>!'XF7!#Cv;!#AN-!'7wz!&[i+!#A=-;O!#A=<G!#A=_G!#A=>!#E%>!#A=7!#]f<!#A=8F!#A=~!&]v5!#A=-!&]v>!#A=7!&]v;S8G!#A==G!#A==G!#A==G!#A=;H!#A=VI!#A=>!#Fn>!#A=7!#Fn;!#A==I!#A=~!#A=V!#KJ-D!#KJ%!#AN&J!'5wp1!#ApJ!#=@W!'5wv8!'5wp8!'5wk!#3;0!sbRH!#BS?I!#BS~!#BSHJ!'5w~3W!'IZ+!#Bg<S8KeQ8Kei2b3HR!ud%!,kX$Pi2c2w!s8%c!#s[qD!$1$9!$F_${Q5?!{F:!sG%|Q5@O8Q5!$+x$d3HR!#Dx$d!uX%i2e2w!s8%e!u/rAf!#Bw8!$Lh&3Q1cQ4w!u4:!sL,3MQ4xO8!+DS-n0!$137M!$13u>!$PB%WQ4N!+iC~!+iCM2<!'|/-8L!+i4~!+i4Ed!#H}'M!#H}~!#H},<!+Dx;8N!#H,~!#H,2>!+DxC8O!#G5y4}!s8'!+DdE@!#G0_@!+DdN8P!#F8~KfA!+Dd98Q!#E@=Q!#E@=Q!#E@=Q!#E@;R!#E@VB!+DdR8S!#DH~!#DHY4P!#D<,T!+hi~!+hi'Q4N!+hj~!+hj:!#6X3!'U#~et2Q8M!#F-vN!#F-pO!#F-kP!#F-]R!#F-?S!#F-~!#F-H!'U#d!|$C!#FL;4c!$J&=f3HR!sB%f!sB%i2g2w!s8%g!#D0q;!#F99!#>I&4H!{QB4IO8Q4J!u/$h3HR!,8+$hi2i2a!#}c$ii2j2w!s>%j!u5r8!u5:!#8,$SQ49!u5:!sG$3IQ4:O8Q4;!u5$k2HR!tt$ki2l1!$#j$li2m1w!s1$m!u2r5f4!u28!-h[$NQ3!wA;!sG%OQ3SO8Q3XOCe!tfsg029HS8U!tk,!#Ba4!#9|0O6Q!sU%!|y'!#4M2!}31O6!u/|:^S8V!u/MQ1J!-l7&Kg02<4!#Pp$!s$&S8WO7Q8V!uPMQ!sX$!uS$i2n3HLzpB212ni2o3HR!{x%oi2p3Hk!-fu$pi2q2!s2&qi2r2w!sK%ri2s2E!s2%so").
Qed.
End RZ.

(** THE instance: ZArmsR's [armRZ 24] (room is free there: EquivD.CL_P) *)
Theorem arm24_R : armRZ 24%N.
Proof.
  unfold armRZ, z_stepD_allP. intros E0 w0 _. eapply RSDat_room_eqA.
  exact (@arm24_Rk _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free
                   RXP RXP_get RXP_set RXP_perm _ _ _ malloc_pairC CL_P free_pair E0 w0 1 ltac:(lia) I).
Qed.
(** J3 (e) (d): arm 23 (a value-fact arm) at the instance *)
Theorem arm23_R : armRZ 23%N.
Proof. unfold armRZ, z_stepD_allP. instZkO @arm23_RkO 3. Qed.
