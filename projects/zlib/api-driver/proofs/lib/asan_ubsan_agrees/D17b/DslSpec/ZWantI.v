(* [comment removed for export]









 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation MP := (ArmKitP.MP libinvZ).
#[local] Abbreviation MPL := (ArmKitL.MPL libinvZ).
#[local] Abbreviation KILLP := (z_killD zkillD_defP zkillD_infP).
#[local] Abbreviation ST X k d0 := (stG X (MP k d0)).
#[local] Abbreviation STL X k d0 := (stQ X (MPL k d0)).

(* ===================================================================== *)
(** ** inflateInit2_ at THE variant, pure: inflateReset2's windowBits classes and its outcome on the fresh state *)
(* ===================================================================== *)
(** the fresh state inflateInit2_ hands to inflateReset2 (HarnessFacts.iinit_pre at ivar_16) *)
Definition iinit_pre (g : Z -> Z) (b : N) : inflate_state :=
  iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) g b) None) (arr_make 0 0)) HEAD.
(** inflateReset2's reading of windowBits: raw (< 0), zlib / gzip / auto (wrap = bits 4.. + 5), the window size class *)
Definition iwb_bad (wb : Z) : bool := if wb <? 0 then wb <? -15 else false.
Definition iwb_wrap (wb : Z) : Z := if wb <? 0 then 0 else Z.shiftr wb 4 + 5.
Definition iwb_bits (wb : Z) : Z := if wb <? 0 then - wb else if wb <? 48 then Z.land wb 15 else wb.
Definition iwb_ok (wb : Z) : bool := negb (iwb_bad wb) && negb (negb (iwb_bits wb =? 0) && ((iwb_bits wb <? 8) || (15 <? iwb_bits wb))).
(* zlib 1.4 (      ,           ; TEAM BOARD        /       ): inflateReset2 also records the request
   (state->reqwrap = state->wrap = wrap; state->reqbits = state->wbits = windowBits; the lead's spec/zmodel/Inflate.v
   l.89-92), so the prepared state carries the two new fields, in the model's own order *)
Definition ipre_w (g : Z -> Z) (b : N) (wb : Z) : inflate_state :=
  iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap (iinit_pre g b) (iwb_wrap wb)) (iwb_wrap wb)) (iwb_bits wb)) (iwb_bits wb).

Lemma iwb_ok_range : forall wb, iwb_ok wb = true -> iwb_bits wb = 0 \/ 8 <= iwb_bits wb <= 15.
Proof.
  intros wb H. unfold iwb_ok in H. apply andb_prop in H as [_ H].
  destruct (Z.eqb_spec (iwb_bits wb) 0) as [E|NE]; [left; exact E| right]. cbn [negb andb] in H.
  destruct (Z.ltb_spec (iwb_bits wb) 8); [discriminate H|]. destruct (Z.ltb_spec 15 (iwb_bits wb)); [discriminate H|]. lia.
Qed.

(* zlib 1.4 (      ,           ): OI_D's third clause, the lead's InflateCarReq.CARq, for the recorded request *)
(** CARq of the pair inflateInit2 / inflateReset2 record: (iwb_wrap wb, iwb_bits wb) at a windowBits they accept *)
Lemma carq_iwb : forall wb s, iwb_ok wb = true -> is_reqwrap s = iwb_wrap wb -> is_reqbits s = iwb_bits wb ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq s.
Proof.
  intros wb s OK RW RB. pose proof (iwb_ok_range wb OK) as RG.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvW.WBH.
  rewrite RW, RB.
  assert (WR : (wb < 0 /\ iwb_wrap wb = 0 /\ iwb_bits wb = - wb)
               \/ (exists k, (k = 0 \/ k = 1 \/ k = 2) /\ iwb_wrap wb = k + 5)).
  { unfold iwb_wrap, iwb_bits in *. destruct (Z.ltb_spec wb 0) as [N|P0]; [left; split; [exact N| split; reflexivity]|].
    right. cbv beta iota in RG. destruct (Z.ltb_spec wb 48) as [L|G]; cbv beta iota in RG; [| exfalso; lia].
    exists (Z.shiftr wb 4). split; [| reflexivity]. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16.
    assert (0 <= wb / 16 <= 2) by (Z.div_mod_to_equations; lia). lia. }
  split; [lia|]. split; [| split; [lia|]].
  - intros B0. destruct WR as [(N & _ & EB)| (k & Hk & EW)]; [lia| rewrite EW; lia].
  - destruct WR as [(_ & EW & _)| (k & Hk & EW)]; [intros _; exact EW|].
    rewrite EW. intros L. exfalso. destruct Hk as [-> | [-> | ->]]; vm_compute in L; discriminate L.
Qed.

(** inflateReset on the prepared state: Z_OK, the same block, no window, mode HEAD, the accepted wbits *)
Lemma ireset_facts : forall g b z wb, exists s' z', inflateReset ivar_16 (ipre_w g b wb) z = (s', z', Z_OK)
  /\ is_self_blk s' = b /\ is_window_blk s' = None /\ is_wbits s' = iwb_bits wb /\ gmode s' /\ is_reqbits s' = iwb_bits wb
  /\ is_reqwrap s' = iwb_wrap wb.
Proof.
  intros g b z wb. unfold inflateReset.
  match goal with |- context [inflateStateCheck ?x] => replace (inflateStateCheck x) with false by reflexivity end. cbv beta iota.
  unfold inflateResetKeep.
  match goal with |- context [inflateStateCheck ?x] => replace (inflateStateCheck x) with false by reflexivity end. cbv beta iota zeta.
  eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity| split; reflexivity].
Qed.

(** inflateReset2 from the fresh state, any hooks (its window free is dead: there is no window) *)
Lemma inflateReset2_pre_gen : forall {St} (hooks : zhooks St) g b z wb (st : St),
  inflateReset2 ivar_16 hooks (iinit_pre g b) z wb st
  = Prog.MRet ((if iwb_ok wb then inflateReset ivar_16 (ipre_w g b wb) z else (iinit_pre g b, z, Z_STREAM_ERROR)), st).
Proof.
  intros St hooks g b z wb st. unfold inflateReset2.
  match goal with |- context [inflateStateCheck ?x] => replace (inflateStateCheck x) with false by reflexivity end. cbv beta iota.
  replace (is_window_blk (iinit_pre g b)) with (@None N) by reflexivity.
  unfold iwb_ok, iwb_bad, ipre_w, iwb_wrap, iwb_bits.
  destruct (wb <? 0); cbv beta iota.
  - destruct (wb <? -15); cbn [negb andb]; [reflexivity|].
    destruct (negb (- wb =? 0) && ((- wb <? 8) || (15 <? - wb))); cbn [negb]; reflexivity.
  - cbn [negb andb].
    destruct (negb ((if wb <? 48 then Z.land wb 15 else wb) =? 0) && (((if wb <? 48 then Z.land wb 15 else wb) <? 8) || (15 <? (if wb <? 48 then Z.land wb 15 else wb))));
      cbn [negb]; reflexivity.
Qed.

(* ===================================================================== *)
(** ** The run lemma (ArmPendP.run_lemmaN with ONE grant) and its request-range half *)
(* ===================================================================== *)
Definition RIf (a : option inflate_state * ZRet) : Prop := fst a = None.
Definition RIs (wb : Z) (t : Z) (a : option inflate_state * ZRet) (es : list zev) : Prop :=
  exists st, fst a = Some st /\ zr_rc (snd a) = Z_OK /\ inf_blks st = za_ids es /\ OI_D (ZO_inf (zr_strm (snd a)) st).

Lemma req_fa_istate : 1 <= req_fa 1 SIZEOF_inflate_state <= LIBREQ_MAX.
Proof. apply req_fa_ok; cbv; [discriminate| discriminate| intros H; discriminate H]. Qed.

Theorem inflateInit2_runN : forall zc wb, run_lemmaN 1 req_fa G0 (fun hk => inflateInit2_m ivar_16 hk zc wb) RIf (RIs wb).
Proof.
  intros zc wb t sc cf. change (mkG t sc cf []) with (ggh t sc cf 0 []). unfold inflateInit2_m.
  rewrite (sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 0 [] 1 SIZEOF_inflate_state)).
  unfold ggr, gev. destruct (gden t sc cf 0) eqn:F0; cbv beta iota.
  - (* the state block denied *)
    rewrite sret_run. eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
    left. split; [| reflexivity].
    apply mkLogT; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh];
      [reflexivity| reflexivity| exists 1%nat; split; [reflexivity| lia]| repeat constructor| cbn; lia| intros ps bs _; reflexivity].
  - (* granted: inflateReset2 decides *)
    cbv zeta.
    change (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (G0 (gtk t 0)) (Z.to_N (gtk t 0))) None) (arr_make 0 0)) HEAD)
      with (iinit_pre (G0 (gtk t 0)) (Z.to_N (gtk t 0))).
    rewrite (sbind_run _ _ _ _ _ (inflateReset2_pre_gen _ _ _ _ wb _)).
    destruct (iwb_ok wb) eqn:OK.
    + destruct (ireset_facts (G0 (gtk t 0)) (Z.to_N (gtk t 0)) (zs_set_msg MSG_NULL (zc_strm zc)) wb) as (s' & z' & E & Hb & Hw & Hbits & Hm & Hrq & Hrw).
      rewrite E. cbv beta iota. rewrite Z.eqb_refl. cbn [negb]. rewrite sret_run.
      eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst snd ggh]. split; [reflexivity|]. split; [reflexivity|].
      right. cbn [zg_log zg_tick rev app length Z.of_nat Pos.of_succ_nat]. unfold gtk. cbn [ticks].
      split; [split; [reflexivity| split; [exact req_fa_istate| exact I]]|]. split; [cbn; lia|]. split; [reflexivity|].
      exists s'. split; [reflexivity|]. split; [reflexivity|]. split; [unfold inf_blks; rewrite Hb, Hw; reflexivity|].
      (* zlib 1.4 (      ): OI_D's reqbits clause: inflateReset2 recorded the accepted size *)
      cbn [OI_D]. split; [exact Hm| split; [rewrite Hbits; pose proof (iwb_ok_range wb OK); lia| exact (carq_iwb wb s' OK Hrw Hrq)]].
    + cbv beta iota. cbn [Z.eqb negb Z_STREAM_ERROR Z_OK Pos.eqb].
      rewrite (sbind_run _ _ _ _ _ (zfree_run req_fa G0 _ _)). rewrite sret_run.
      eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log fst ggh]. split; [reflexivity|]. split; [reflexivity|].
      left. split; [| reflexivity].
      apply mkLogT; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh];
        [reflexivity| reflexivity| exists 1%nat; split; [reflexivity| lia]
        | constructor; [exact I|]; constructor; [exact req_fa_istate| constructor]
        | cbn; lia
        | apply (balanced_lifo _ [ZA (Z.to_N (gtk t 0)) (req_fa 1 SIZEOF_inflate_state)]); [repeat constructor| reflexivity]].
Qed.

Theorem inflateInit2_reqs : forall zc wb, ZArmsFactsR.log_reqsN 1 req_fa G0 (fun hk => inflateInit2_m ivar_16 hk zc wb).
Proof.
  intros zc wb t sc cf a g' E.
  destruct (inflateInit2_runN zc wb t sc cf) as (r & g2 & E2 & _ & _ & CASES).
  rewrite E2 in E. injection E as <- <-.
  destruct CASES as [[LT _]|(CH & LEN & _)]; [exact (conj (lt_req _ _ _ LT) (lt_nza _ _ _ LT))|].
  split; [rewrite <- (rev_involutive (zg_log g2)); apply Forall_rev; eapply chrono_req; exact CH|].   (* J3 (e): log_reqsN 1 *)
  rewrite <- nZA_rev, (chrono_nZA _ _ _ CH), length_rev. exact LEN.
Qed.

(* ===================================================================== *)
(** ** want_inf, P logic *)
(* ===================================================================== *)
(** what a [want_inf] answer says about the state it leaves *)
Definition WINF (w : option infh) (d : DS) : Prop :=
  match w with
  | None => True
  | Some (slot, hn, z, st) =>
      (slot < 16)%N /\ h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z st) /\ h_kind (nthN slot (d_h d) h_empty) = K_INF
      /\ h_n (nthN slot (d_h d) h_empty) = hn /\ 0 <= hn < 2^64 /\ OI_D (ZO_inf z st)
  end.

Lemma iwb_of_range : forall base mode, 8 <= base <= 15 -> -15 <= iwb_of base mode <= 47.
Proof.
  intros base mode Hb. unfold iwb_of.
  destruct (mode =? 0)%N; [lia|]. destruct (mode =? 1)%N; [lia|]. destruct (mode =? 2)%N; [lia|]. destruct (mode =? 3)%N; lia.
Qed.

Theorem want_inf_P : forall X k (d0 d : DS), MP k d0 d -> 0 <= k -> k + 2 <= ARM_NOTES_MAX -> arm_room d0 ->
  dspecP (atG X d) (want_inf raw_malloc raw_free ps_so set_so_ps) (stGv X (fun w d' => MP (k + 2) d0 d' /\ WINF w d')).
Proof.
  intros X k d0 d M Hk HK HR. pose proof HR as (P0 & HT & HO). unfold want_inf.
  destruct M as (D & L & F). pose proof (mf_pc _ _ _ F) as Pd.
  (* the       *)
  eapply bind_stGv; [apply dsl_hget_hit; [exact D| exact L| destruct F; lia]|]. intros g d1 [M1 Hg].
  assert (M1' : MP k d0 d1) by (eapply MP_join0; [split; [exact D| split; [exact L| exact F]]| exact M1]).
  destruct g as [[slot e]|].
  - (* a live K_INF handle *)
    destruct (Hg slot e eq_refl) as (Hs & -> & Hk3). destruct M1' as (D1 & L1 & F1).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ (di_wf _ D1)) (nthN slot (d_h d1) h_empty)) as Hn.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st']|] eqn:Hp;
      try (eapply resG_stGv; [apply ret_G|]; split; [split; [exact D1| split; [exact L1| eapply mf_mono; [exact F1| lia]]]| exact I]).
    eapply resG_stGv; [apply ret_G|]. split; [split; [exact D1| split; [exact L1| eapply mf_mono; [exact F1| lia]]]|].
    cbn [WINF]. split; [exact Hs|]. split; [exact Hp|]. split; [exact Hk3|]. split; [reflexivity|].
    split; [apply Hn; rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ (di_wf _ D1)); lia|].
    exact (libinvZ_OI d1 slot _ D1 L1 Hp eq_refl).
  - (* a fresh stream *)
    destruct M1' as (D1 & L1 & F1).
    eapply (bind_stG _ _ X _ (MP k d0)); [eapply stG_weaken; [apply dsl_zalloc_mf; [exact D1| exact L1| destruct F1; lia]| intros d2 M2; eapply MP_join0; [split; [exact D1| split; [exact L1| exact F1]]| exact M2]]|].
    intros ok d2 M2. destruct ok; cbn [negb].
    2:{ eapply resG_stGv; [apply ret_G|]. split; [eapply MP_mono; [exact M2| lia]| exact I]. }
    (* two operands *)
    eapply (ArmKitP.stepv_mf libinvZ _ _ X k d0 d2 (fun c => (8%N <> 0%N -> (c < 8)%N)) _ M2); [intros; apply (ArmKitP.dsl_choice_mfv _ _ _ _ AMZ); auto|]. intros bsc d3 Hbsc M3.
    specialize (Hbsc ltac:(discriminate)).
    eapply (ArmKitP.step_mf libinvZ _ _ X k d0 d3 _ M3); [intros; apply (ArmKitP.dsl_choice_mf _ _ _ _ AMZ); auto|]. intros md d4 M4. cbv zeta.
    (* inflateInit2_ under the hooks *)
    match goal with |- dspecP _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflateInit2_m _ hk ?zc ?wb)) _) _ =>
      eapply (zliftD_new _ _ X k 1 d0 d4 req_fa G0 RIf (RIs wb));
        [exact M4| exact Hk| lia| unfold ARM_TICKS_MAX, ARM_NOTES_MAX in *; lia| exact HT| apply inflateInit2_runN| |] end.
    + (* failure: the note, then None *)
      intros [os zr] d5 HRf M5. unfold RIf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
      unfold znote. eapply (ArmKitP.note_step_mf _ _ _ _ AMZ _ X (k + 1) d0 d5); [exact M5| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia|]. intros d6 M6.
      eapply resG_stGv; [apply ret_G|]. split; [eapply MP_mono; [exact M6| lia]| exact I].
    + (* [comment removed for export] *)
      intros [os zr] d5 es HRs M5. unfold RIs in HRs. cbn [fst snd] in HRs. destruct HRs as (st & Hos & Hrc & Hbl & HOI). subst os. cbv beta iota.
      unfold znote. eapply bind_stG.
      { eapply stG_weaken; [apply (note_X X (za_ids es) (k + 1) d0 d5); [exact M5| lia| destruct M5 as (_ & _ & F5); destruct F5; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d6 M6; exact M6]. }
      intros [] d6 M6. rewrite Hrc, Z.eqb_refl.
      match goal with |- context [iwb_of ?b ?w + WB_BIAS] => assert (Hn64 : 0 <= iwb_of b w + WB_BIAS < 2^64) end.
      { match goal with |- 0 <= iwb_of ?b ?w + _ < _ => pose proof (iwb_of_range b w ltac:(lia)) as Hw end. unfold WB_BIAS. lia. }
      eapply bind_stGv.
      { eapply (hput_fileX X (za_ids es) (k + 1 + 1) d0 d6 _ _ _ M6);
          [lia| reflexivity| exact HOI| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
      intros slot d7 (M7 & Hslot & HE).
      eapply resG_stGv; [apply ret_G|]. split; [eapply MP_mono; [exact M7| lia]|].
      cbn [WINF]. rewrite HE. cbn [h_p h_kind h_n]. split; [exact Hslot|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hn64| exact HOI].
Qed.

(** the chain rules *)
Definition WINFv (w : option infh) : Prop :=
  match w with None => True | Some (slot, hn, z, st) => (slot < 16)%N /\ 0 <= hn < 2^64 /\ OI_D (ZO_inf z st) end.
Lemma WINF_v : forall w d, WINF w d -> WINFv w.
Proof. intros [[[[slot hn] z] st]|] d; cbn -[OI_D]; [| exact id]. intros (A & _ & _ & _ & B & C). auto. Qed.
Definition WINFt (w : option infh) (H : list (handle zobj)) : Prop :=
  match w with
  | None => True
  | Some (slot, hn, z, st) =>
      (slot < 16)%N /\ h_p (nthN slot H h_empty) = Some (ZO_inf z st) /\ h_kind (nthN slot H h_empty) = K_INF
      /\ h_n (nthN slot H h_empty) = hn /\ 0 <= hn < 2^64 /\ OI_D (ZO_inf z st)
  end.
Lemma WINF_t : forall w d, WINF w d <-> WINFt w (d_h d).
Proof. intros [[[[slot hn] z] st]|] d; cbn -[OI_D]; tauto. Qed.

Lemma armG_want_inf : forall {B} (g : option infh -> MDP B) X k (d0 : DS) Q,
  0 <= k -> k + 2 <= ARM_NOTES_MAX -> arm_room d0 ->
  (forall w, WINFv w -> armG X (k + 2) d0 (g w) Q) ->
  armG X k d0 (bindD (want_inf raw_malloc raw_free ps_so set_so_ps) g) Q.
Proof.
  intros B g X k d0 Q Hk HK HR Hg d M. eapply bind_stGv; [apply (want_inf_P X k d0 d M Hk HK HR)|].
  intros w d' [M' W]. apply (Hg w (WINF_v w d' W) d' M').
Qed.
Lemma armG_want_inf_st : forall {B} (g : option infh -> MDP B) X k (d0 : DS) Q,
  0 <= k -> k + 2 <= ARM_NOTES_MAX -> arm_room d0 ->
  (forall w d', WINF w d' -> MP (k + 2) d0 d' -> dspecP (atG X d') (g w) Q) ->
  armG X k d0 (bindD (want_inf raw_malloc raw_free ps_so set_so_ps) g) Q.
Proof.
  intros B g X k d0 Q Hk HK HR Hg d M. eapply bind_stGv; [apply (want_inf_P X k d0 d M Hk HK HR)|].
  intros w d' [M' W]. exact (Hg w d' W M').
Qed.
Lemma armG_want_inf_lock : forall {B} (g : option infh -> MDP B) X k (d0 : DS) Q,
  0 <= k -> k + 2 <= ARM_NOTES_MAX -> arm_room d0 ->
  (forall w H, WINFt w H -> armGH X (k + 2) d0 H (g w) Q) ->
  armG X k d0 (bindD (want_inf raw_malloc raw_free ps_so set_so_ps) g) Q.
Proof.
  intros B g X k d0 Q Hk HK HR Hg. apply armG_want_inf_st; [exact Hk| exact HK| exact HR|].
  intros w d' W M'. apply (Hg w (d_h d') (proj1 (WINF_t w d') W) d' M' eq_refl).
Qed.

(* ===================================================================== *)
(** ** want_inf, L logic (the twin) *)
(* ===================================================================== *)
Theorem want_inf_L : forall (X : list (bptr * Z)) k (d0 d : DS), MPL k d0 d -> 0 <= k -> k + 2 <= ARM_NOTES_MAX -> arm_room d0 ->
  dspecL (atQ X d) (want_inf raw_malloc raw_free ps_so set_so_ps) (stQv X (fun w d' => MPL (k + 2) d0 d' /\ WINF w d')).
Proof.
  intros X k d0 d M Hk HK HR. pose proof HR as (P0 & HT & HO). unfold want_inf.
  destruct M as (D & L & F). pose proof (mfL_pc _ _ _ F) as Pd.
  eapply bind_stQv; [apply dsl_hget_hitL; [exact D| exact L| destruct F; lia]|]. intros g d1 [M1 Hg].
  assert (M1' : MPL k d0 d1) by (eapply MPL_join0; [split; [exact D| split; [exact L| exact F]]| exact M1]).
  destruct g as [[slot e]|].
  - destruct (Hg slot e eq_refl) as (Hs & -> & Hk3). destruct M1' as (D1 & L1 & F1).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ (di_wf _ D1)) (nthN slot (d_h d1) h_empty)) as Hn.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st']|] eqn:Hp;
      try (eapply resQ_stQv; [apply ret_Q|]; split; [split; [exact D1| split; [exact L1| eapply mfL_mono; [exact F1| lia]]]| exact I]).
    eapply resQ_stQv; [apply ret_Q|]. split; [split; [exact D1| split; [exact L1| eapply mfL_mono; [exact F1| lia]]]|].
    cbn [WINF]. split; [exact Hs|]. split; [exact Hp|]. split; [exact Hk3|]. split; [reflexivity|].
    split; [apply Hn; rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ (di_wf _ D1)); lia|].
    exact (libinvZ_OI d1 slot _ D1 L1 Hp eq_refl).
  - destruct M1' as (D1 & L1 & F1).
    eapply (bind_stQ _ _ X _ (MPL k d0)); [eapply stQ_weaken; [apply dsl_zalloc_mfL; [exact D1| exact L1| destruct F1; lia]| intros d2 M2; eapply MPL_join0; [split; [exact D1| split; [exact L1| exact F1]]| exact M2]]|].
    intros ok d2 M2. destruct ok; cbn [negb].
    2:{ eapply resQ_stQv; [apply ret_Q|]. split; [eapply MPL_mono; [exact M2| lia]| exact I]. }
    eapply (ArmKitL.stepv_mf libinvZ _ _ X k d0 d2 (fun c => (8%N <> 0%N -> (c < 8)%N)) _ M2); [intros; apply (ArmKitL.dsl_choice_mfv _ _ _ _ AMZ); auto|]. intros bsc d3 Hbsc M3.
    specialize (Hbsc ltac:(discriminate)).
    eapply (ArmKitL.step_mf libinvZ _ _ X k d0 d3 _ M3); [intros; apply (ArmKitL.dsl_choice_mf _ _ _ _ AMZ); auto|]. intros md d4 M4. cbv zeta.
    match goal with |- dspecL _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflateInit2_m _ hk ?zc ?wb)) _) _ =>
      eapply (zliftD_newL _ _ X k 1 d0 d4 req_fa G0 RIf (RIs wb));
        [exact M4| exact Hk| lia| unfold ARM_TICKS_MAX, ARM_NOTES_MAX in *; lia| exact HT| apply inflateInit2_runN| |] end.
    + intros [os zr] d5 HRf M5. unfold RIf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
      unfold znote. eapply (ArmKitL.note_step_mf _ _ _ _ AMZ _ X (k + 1) d0 d5); [exact M5| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia|]. intros d6 M6.
      eapply resQ_stQv; [apply ret_Q|]. split; [eapply MPL_mono; [exact M6| lia]| exact I].
    + intros [os zr] d5 es HRs M5. unfold RIs in HRs. cbn [fst snd] in HRs. destruct HRs as (st & Hos & Hrc & Hbl & HOI). subst os. cbv beta iota.
      unfold znote. eapply bind_stQ.
      { eapply stQ_weaken; [apply (note_XL X (za_ids es) (k + 1) d0 d5); [exact M5| lia| destruct M5 as (_ & _ & F5); destruct F5; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d6 M6; exact M6]. }
      intros [] d6 M6. rewrite Hrc, Z.eqb_refl.
      match goal with |- context [iwb_of ?b ?w + WB_BIAS] => assert (Hn64 : 0 <= iwb_of b w + WB_BIAS < 2^64) end.
      { match goal with |- 0 <= iwb_of ?b ?w + _ < _ => pose proof (iwb_of_range b w ltac:(lia)) as Hw end. unfold WB_BIAS. lia. }
      eapply bind_stQv.
      { eapply (hput_fileXL X (za_ids es) (k + 1 + 1) d0 d6 _ _ _ M6);
          [lia| reflexivity| exact HOI| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
      intros slot d7 (M7 & Hslot & HE).
      eapply resQ_stQv; [apply ret_Q|]. split; [eapply MPL_mono; [exact M7| lia]|].
      cbn [WINF]. rewrite HE. cbn [h_p h_kind h_n]. split; [exact Hslot|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hn64| exact HOI].
Qed.

Lemma armQ_want_inf : forall {B} (g : option infh -> MDP B) X k (d0 : DS) Q,
  0 <= k -> k + 2 <= ARM_NOTES_MAX -> arm_room d0 ->
  (forall w, WINFv w -> armQ X (k + 2) d0 (g w) Q) ->
  armQ X k d0 (bindD (want_inf raw_malloc raw_free ps_so set_so_ps) g) Q.
Proof.
  intros B g X k d0 Q Hk HK HR Hg d M. eapply bind_stQv; [apply (want_inf_L X k d0 d M Hk HK HR)|].
  intros w d' [M' W]. apply (Hg w (WINF_v w d' W) d' M').
Qed.
Lemma armQ_want_inf_st : forall {B} (g : option infh -> MDP B) X k (d0 : DS) Q,
  0 <= k -> k + 2 <= ARM_NOTES_MAX -> arm_room d0 ->
  (forall w d', WINF w d' -> MPL (k + 2) d0 d' -> dspecL (atQ X d') (g w) Q) ->
  armQ X k d0 (bindD (want_inf raw_malloc raw_free ps_so set_so_ps) g) Q.
Proof.
  intros B g X k d0 Q Hk HK HR Hg d M. eapply bind_stQv; [apply (want_inf_L X k d0 d M Hk HK HR)|].
  intros w d' [M' W]. exact (Hg w d' W M').
Qed.
Lemma armQ_want_inf_lock : forall {B} (g : option infh -> MDP B) X k (d0 : DS) Q,
  0 <= k -> k + 2 <= ARM_NOTES_MAX -> arm_room d0 ->
  (forall w H, WINFt w H -> armQH X (k + 2) d0 H (g w) Q) ->
  armQ X k d0 (bindD (want_inf raw_malloc raw_free ps_so set_so_ps) g) Q.
Proof.
  intros B g X k d0 Q Hk HK HR Hg. apply armQ_want_inf_st; [exact Hk| exact HK| exact HR|].
  intros w d' W M'. apply (Hg w (d_h d') (proj1 (WINF_t w d') W) d' M' eq_refl).
Qed.
