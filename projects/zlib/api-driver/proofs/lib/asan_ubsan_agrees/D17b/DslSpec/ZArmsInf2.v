(* [comment removed for export]




 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmGrowP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation MP := (ArmKitP.MP libinvZ).
#[local] Abbreviation MPL := (ArmKitL.MPL libinvZ).

(* ===================================================================== *)
(** ** inflateReset / inflateResetKeep: Z_OK, same blocks and wbits, mode HEAD *)
(* ===================================================================== *)
(** the legality clause of OI_D for inflate streams *)
(* zlib 1.4 (      ,           ): the third clause. 1.4's inflateReset restores wbits from the REQUESTED size
   reqbits (and frees the window when they differ), so a legal stream's reqbits is a legal wbits too (OIdef.OI_D) *)
(*         the third clause is the lead's InflateCarReq.CARq, about the pair (reqwrap, reqbits) (board        /       ) *)
#[local] Abbreviation CARq := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq.
Definition gmodeW (s : inflate_state) : Prop :=
  gmode s /\ (is_wbits s = 0 \/ 8 <= is_wbits s <= 23)   (* 23: OIdef's bound, the issued inflate.c *)
  /\ CARq s.
Lemma OI_D_inf : forall z s, OI_D (ZO_inf z s) = gmodeW s.  Proof. reflexivity. Qed.

(** CARq along a call that leaves the pair alone *)
Lemma carq_eq2 : forall s s', is_reqwrap s' = is_reqwrap s -> is_reqbits s' = is_reqbits s -> CARq s -> CARq s'.
Proof. intros s s' A B. apply CARq_rqk. unfold rqk. rewrite A, B. reflexivity. Qed.

Lemma icheck_wset : forall s, inflateStateCheck (iset_wnext (iset_whave (iset_wsize s 0) 0) 0) = inflateStateCheck s.
Proof. intros s. destruct s; reflexivity. Qed.

(* zlib 1.4 (      ): each shape also says the pure reset keeps reqbits (gmodeW's third clause) *)
Lemma iresetkeep_shape : forall s z, inflateStateCheck s = false ->
  exists s' z', inflateResetKeep ivar_ref s z = (s', z', Z_OK) /\ ikp s' = (is_self_blk s, is_window_blk s, HEAD, is_wbits s)
                /\ is_reqbits s' = is_reqbits s /\ is_reqwrap s' = is_reqwrap s.
Proof.
  intros s z Hc. unfold inflateResetKeep. rewrite Hc. cbv zeta. unfold auxp. cbn [iv_aux ivar_ref].
  eexists _, _. split; [reflexivity|]. split; [| split]; destruct s; reflexivity.
Qed.
Lemma ireset_shape : forall s z, inflateStateCheck s = false ->
  exists s' z', inflateReset ivar_ref s z = (s', z', Z_OK) /\ ikp s' = (is_self_blk s, is_window_blk s, HEAD, is_wbits s)
                /\ is_reqbits s' = is_reqbits s /\ is_reqwrap s' = is_reqwrap s.
Proof.
  intros s z Hc. unfold inflateReset. rewrite Hc.
  destruct (iresetkeep_shape (iset_wnext (iset_whave (iset_wsize s 0) 0) 0) z ltac:(rewrite icheck_wset; exact Hc))
    as (s' & z' & E & K & R & RW).
  exists s', z'. split; [exact E|].
  split; [rewrite K; destruct s; reflexivity| split; [rewrite R; destruct s; reflexivity| rewrite RW; destruct s; reflexivity]].
Qed.

(** the same two shapes at the driver's variant: inflateSync_m ivar_16 resets with its own variant *)
Lemma iresetkeep_shape16 : forall s z, inflateStateCheck s = false ->
  exists s' z', inflateResetKeep ivar_16 s z = (s', z', Z_OK) /\ ikp s' = (is_self_blk s, is_window_blk s, HEAD, is_wbits s)
                /\ is_reqbits s' = is_reqbits s /\ is_reqwrap s' = is_reqwrap s.
Proof.
  intros s z Hc. unfold inflateResetKeep. rewrite Hc. cbv zeta. unfold auxp. cbn [iv_aux ivar_16].
  eexists _, _. split; [reflexivity|]. split; [| split]; destruct s; reflexivity.
Qed.
Lemma ireset_shape16 : forall s z, inflateStateCheck s = false ->
  exists s' z', inflateReset ivar_16 s z = (s', z', Z_OK) /\ ikp s' = (is_self_blk s, is_window_blk s, HEAD, is_wbits s)
                /\ is_reqbits s' = is_reqbits s /\ is_reqwrap s' = is_reqwrap s.
Proof.
  intros s z Hc. unfold inflateReset. rewrite Hc.
  destruct (iresetkeep_shape16 (iset_wnext (iset_whave (iset_wsize s 0) 0) 0) z ltac:(rewrite icheck_wset; exact Hc))
    as (s' & z' & E & K & R & RW).
  exists s', z'. split; [exact E|].
  split; [rewrite K; destruct s; reflexivity| split; [rewrite R; destruct s; reflexivity| rewrite RW; destruct s; reflexivity]].
Qed.

(** what a Reset leaves: the same block list, a legal stream (HEAD, wbits kept, reqbits kept) *)
Lemma ikp_head_facts : forall s s', ikp s' = (is_self_blk s, is_window_blk s, HEAD, is_wbits s) -> is_reqbits s' = is_reqbits s ->
  is_reqwrap s' = is_reqwrap s -> gmodeW s -> inf_blks s' = inf_blks s /\ gmodeW s'.
Proof.
  intros s s' E R RW (G & W & RQ). unfold ikp in E. injection E as E1 E2 E3 E4. unfold inf_blks, gmodeW, gmode, pmode.
  rewrite E1, E2, E3, E4.
  split; [reflexivity| split; [reflexivity| split; [exact W| exact (carq_eq2 _ _ RW R RQ)]]].
Qed.

(** the two pure entry points as the arm calls them: either Z_STREAM_ERROR and the state untouched, or the shape above *)
Lemma ireset_m_facts : forall (keep : bool) st z st' z' rc,
  (if keep then inflateResetKeep_m st z else inflateReset_m st z) = (st', z', rc) -> gmodeW st -> inf_blks st' = inf_blks st /\ gmodeW st'.
Proof.
  intros keep st z st' z' rc E GW. unfold inflateResetKeep_m, inflateReset_m in E.
  destruct (inflateStateCheck st) eqn:Hc.
  - assert (E' : st' = st).
    { destruct keep; [unfold inflateResetKeep in E| unfold inflateReset in E]; rewrite Hc in E; cbv beta iota in E; congruence. }
    subst st'. split; [reflexivity| exact GW].
  - destruct keep.
    + destruct (iresetkeep_shape st z Hc) as (s2 & z2 & E2 & K & R & RW). rewrite E2 in E. injection E as <- _ _. exact (ikp_head_facts _ _ K R RW GW).
    + destruct (ireset_shape st z Hc) as (s2 & z2 & E2 & K & R & RW). rewrite E2 in E. injection E as <- _ _. exact (ikp_head_facts _ _ K R RW GW).
Qed.

(* ===================================================================== *)
(** ** inflateReset2 under the logging hooks: frees the window iff the size class changes *)
(* ===================================================================== *)
(** the answer and the freed ids: the state keeps its blocks minus the freed ones, and stays / becomes legal *)
Definition RRESET2 (st : inflate_state) (a : inflate_state * zstrm * Z) (F : list N) : Prop :=
  Permutation (inf_blks st) (F ++ inf_blks (fst (fst a))) /\ (gmodeW st -> gmodeW (fst (fst a))).

(** zlib 1.4 (      ): inflateReset2 records the request (inflate.c l.176-177): wrap and reqwrap, wbits and reqbits *)
Definition ir2_set (s : inflate_state) (wrap bits : Z) : inflate_state :=
  iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s wrap) wrap) bits) bits.

(** inflateReset2's cases, any hooks *)
Lemma inflateReset2_cases : forall {St} (hooks : zhooks St) st z wb (g : St),
  inflateStateCheck st = false ->
  let bits := iwb_bits wb in let wrap := iwb_wrap wb in
  (iwb_ok wb = false /\ inflateReset2 ivar_ref hooks st z wb g = Prog.MRet ((st, z, Z_STREAM_ERROR), g))
  \/ (iwb_ok wb = true /\
      match is_window_blk st with
      | Some b => if negb (is_wbits st =? bits)
                  then inflateReset2 ivar_ref hooks st z wb g
                       = ZIface.sbind (ZIface.sbind (zfree hooks b) (fun _ => ZIface.sret (iset_window (iset_window_blk st None) (arr_make 0 0))))
                                     (fun s => ZIface.sret (inflateReset ivar_ref (ir2_set s wrap bits) z)) g
                  else inflateReset2 ivar_ref hooks st z wb g = Prog.MRet (inflateReset ivar_ref (ir2_set st wrap bits) z, g)
      | None => inflateReset2 ivar_ref hooks st z wb g = Prog.MRet (inflateReset ivar_ref (ir2_set st wrap bits) z, g)
      end).
Proof.
  intros St hooks st z wb g Hc. cbv zeta. unfold inflateReset2, ir2_set. rewrite Hc. cbv beta iota.
  unfold iwb_ok, iwb_bad, iwb_wrap, iwb_bits.
  destruct (wb <? 0); cbv beta iota.
  - destruct (wb <? -15); cbn [negb andb]; [left; split; reflexivity|].
    destruct (negb (- wb =? 0) && ((- wb <? 8) || (15 <? - wb))); cbn [negb]; [left; split; reflexivity| right; split; [reflexivity|]].
    destruct (is_window_blk st) as [b|]; [destruct (negb (is_wbits st =? - wb)); reflexivity| reflexivity].
  - cbn [negb andb].
    destruct (negb ((if wb <? 48 then Z.land wb 15 else wb) =? 0) && (((if wb <? 48 then Z.land wb 15 else wb) <? 8) || (15 <? (if wb <? 48 then Z.land wb 15 else wb))));
      cbn [negb]; [left; split; reflexivity| right; split; [reflexivity|]].
    destruct (is_window_blk st) as [b|]; [destruct (negb (is_wbits st =? (if wb <? 48 then Z.land wb 15 else wb))); reflexivity| reflexivity].
Qed.

Lemma icheck_wrapbits : forall s w b, inflateStateCheck (ir2_set s w b) = inflateStateCheck s.
Proof. intros s w b. destruct s; reflexivity. Qed.
Lemma icheck_nowin : forall s, inflateStateCheck (iset_window (iset_window_blk s None) (arr_make 0 0)) = inflateStateCheck s.
Proof. intros s. destruct s; reflexivity. Qed.

Theorem inflateReset2_runF : forall st z wb, run_lemmaF req_fa G0 (fun hk => inflateReset2_m hk st z wb) (RRESET2 st).
Proof.
  intros st z wb t sc cf. unfold inflateReset2_m.
  destruct (inflateStateCheck st) eqn:Hc.
  { unfold inflateReset2. rewrite Hc. rewrite sret_run. eexists _, _, []. split; [reflexivity|]. cbn.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply Permutation_refl| exact (fun H => H)]. }
  destruct (inflateReset2_cases (hooksD req_fa G0) st z wb (mkG t sc cf []) Hc) as [[OK E]|[OK CASES]].
  { rewrite E. eexists _, _, []. split; [reflexivity|]. cbn.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply Permutation_refl| exact (fun H => H)]. }
  assert (RANGE : iwb_bits wb = 0 \/ 8 <= iwb_bits wb <= 23) by (pose proof (iwb_ok_range wb OK); lia).
  destruct (is_window_blk st) as [b|] eqn:Hwb.
  - destruct (negb (is_wbits st =? iwb_bits wb)) eqn:Hch; rewrite CASES.
    + (* the window goes *)
      erewrite sbind_run; [| erewrite sbind_run; [apply sret_run| apply zfree_run]]. rewrite sret_run.
      set (s1 := ir2_set (iset_window (iset_window_blk st None) (arr_make 0 0)) (iwb_wrap wb) (iwb_bits wb)).
      destruct (ireset_shape s1 z ltac:(subst s1; rewrite icheck_wrapbits, icheck_nowin; exact Hc)) as (s' & z' & E & K & R & RW). rewrite E.
      eexists _, _, [b]. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log map fst].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      assert (K' : ikp s' = (is_self_blk st, None, HEAD, iwb_bits wb)) by (rewrite K; subst s1; destruct st; reflexivity).
      assert (R' : is_reqbits s' = iwb_bits wb) by (rewrite R; subst s1; destruct st; reflexivity).
      assert (RW' : is_reqwrap s' = iwb_wrap wb) by (rewrite RW; subst s1; destruct st; reflexivity).
      unfold ikp in K'. injection K' as E1 E2 E3 E4. unfold RRESET2. cbn [fst]. unfold inf_blks, gmodeW, gmode, pmode. rewrite E1, E2, E3, E4, Hwb.
      split; [cbn [oblk app]; apply perm_swap| intros _; split; [reflexivity| split; [exact RANGE| exact (carq_iwb wb s' OK RW' R')]]].
    + (* same size class: nothing freed *)
      set (s1 := ir2_set st (iwb_wrap wb) (iwb_bits wb)).
      destruct (ireset_shape s1 z ltac:(subst s1; rewrite icheck_wrapbits; exact Hc)) as (s' & z' & E & K & R & RW). rewrite E.
      eexists _, _, []. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log map fst app].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      assert (K' : ikp s' = (is_self_blk st, is_window_blk st, HEAD, iwb_bits wb)) by (rewrite K; subst s1; destruct st; reflexivity).
      assert (R' : is_reqbits s' = iwb_bits wb) by (rewrite R; subst s1; destruct st; reflexivity).
      assert (RW' : is_reqwrap s' = iwb_wrap wb) by (rewrite RW; subst s1; destruct st; reflexivity).
      unfold ikp in K'. injection K' as E1 E2 E3 E4. unfold RRESET2. cbn [fst]. unfold inf_blks, gmodeW, gmode, pmode. rewrite E1, E2, E3, E4.
      split; [apply Permutation_refl| intros _; split; [reflexivity| split; [exact RANGE| exact (carq_iwb wb s' OK RW' R')]]].
  - rewrite CASES.
    set (s1 := ir2_set st (iwb_wrap wb) (iwb_bits wb)).
    destruct (ireset_shape s1 z ltac:(subst s1; rewrite icheck_wrapbits; exact Hc)) as (s' & z' & E & K & R & RW). rewrite E.
    eexists _, _, []. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log map fst app].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    assert (K' : ikp s' = (is_self_blk st, is_window_blk st, HEAD, iwb_bits wb)) by (rewrite K; subst s1; destruct st; reflexivity).
    assert (R' : is_reqbits s' = iwb_bits wb) by (rewrite R; subst s1; destruct st; reflexivity).
    assert (RW' : is_reqwrap s' = iwb_wrap wb) by (rewrite RW; subst s1; destruct st; reflexivity).
    unfold ikp in K'. injection K' as E1 E2 E3 E4. unfold RRESET2. cbn [fst]. unfold inf_blks, gmodeW, gmode, pmode. rewrite E1, E2, E3, E4.
    split; [apply Permutation_refl| intros _; split; [reflexivity| split; [exact RANGE| exact (carq_iwb wb s' OK RW' R')]]].
Qed.

(* ===================================================================== *)
(** ** zlib 1.4 (      ,           ): inflateReset under the logging hooks (InflateSync.inflateResetH_m, the arm's
       which = 0 call). When wbits differs from the requested reqbits it frees the window and restores wbits; it
       restores wrap from reqwrap; then the pure reset. The answer's shape is inflateReset2's: [RRESET2]. *)
(* ===================================================================== *)
Lemma icheck_resetH : forall s w, inflateStateCheck (iset_wrap s w) = inflateStateCheck s.
Proof. intros s w. destruct s; reflexivity. Qed.
Lemma icheck_wbitsH : forall s b, inflateStateCheck (iset_wbits s b) = inflateStateCheck s.
Proof. intros s b. destruct s; reflexivity. Qed.

Theorem inflateResetH_runF : forall st z, run_lemmaF req_fa G0 (fun hk => InflateSync.inflateResetH_m hk st z) (RRESET2 st).
Proof.
  intros st z t sc cf. unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH.
  destruct (inflateStateCheck st) eqn:Hc.
  { rewrite sret_run. eexists _, _, []. split; [reflexivity|]. cbn.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply Permutation_refl| exact (fun H => H)]. }
  destruct (negb (is_wbits st =? is_reqbits st)) eqn:Hch.
  - destruct (is_window_blk st) as [b|] eqn:Hwb.
    + (* the size class changed and there is a window: it goes, wbits back to reqbits *)
      erewrite sbind_run; [| erewrite sbind_run; [apply sret_run| erewrite sbind_run; [apply sret_run| apply zfree_run]]].
      cbv beta zeta. rewrite sret_run.
      set (s1 := iset_wrap (iset_wbits (iset_window (iset_window_blk st None) (arr_make 0 0)) (is_reqbits (iset_window (iset_window_blk st None) (arr_make 0 0))))
                           (is_reqwrap (iset_wbits (iset_window (iset_window_blk st None) (arr_make 0 0)) (is_reqbits (iset_window (iset_window_blk st None) (arr_make 0 0)))))).
      destruct (ireset_shape s1 z ltac:(subst s1; rewrite icheck_resetH, icheck_wbitsH, icheck_nowin; exact Hc)) as (s' & z' & E & K & R & RW). rewrite E.
      eexists _, _, [b]. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log map fst].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      assert (K' : ikp s' = (is_self_blk st, None, HEAD, is_reqbits st)) by (rewrite K; subst s1; destruct st; reflexivity).
      assert (R' : is_reqbits s' = is_reqbits st) by (rewrite R; subst s1; destruct st; reflexivity).
      assert (RW' : is_reqwrap s' = is_reqwrap st) by (rewrite RW; subst s1; destruct st; reflexivity).
      unfold ikp in K'. injection K' as E1 E2 E3 E4. unfold RRESET2. cbn [fst]. unfold inf_blks, gmodeW, gmode, pmode. rewrite E1, E2, E3, E4, Hwb.
      split; [cbn [oblk app]; apply perm_swap
             | intros (_ & _ & RQ); split; [reflexivity| split; [exact (proj1 RQ)| exact (carq_eq2 _ _ RW' R' RQ)]]].
    + (* the size class changed, no window yet: wbits back to reqbits *)
      erewrite sbind_run; [| erewrite sbind_run; [apply sret_run| apply sret_run]].
      cbv beta zeta. rewrite sret_run.
      set (s1 := iset_wrap (iset_wbits st (is_reqbits st)) (is_reqwrap (iset_wbits st (is_reqbits st)))).
      destruct (ireset_shape s1 z ltac:(subst s1; rewrite icheck_resetH, icheck_wbitsH; exact Hc)) as (s' & z' & E & K & R & RW). rewrite E.
      eexists _, _, []. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log map fst app].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      assert (K' : ikp s' = (is_self_blk st, is_window_blk st, HEAD, is_reqbits st)) by (rewrite K; subst s1; destruct st; reflexivity).
      assert (R' : is_reqbits s' = is_reqbits st) by (rewrite R; subst s1; destruct st; reflexivity).
      assert (RW' : is_reqwrap s' = is_reqwrap st) by (rewrite RW; subst s1; destruct st; reflexivity).
      unfold ikp in K'. injection K' as E1 E2 E3 E4. unfold RRESET2. cbn [fst]. unfold inf_blks, gmodeW, gmode, pmode. rewrite E1, E2, E3, E4.
      split; [apply Permutation_refl
             | intros (_ & _ & RQ); split; [reflexivity| split; [exact (proj1 RQ)| exact (carq_eq2 _ _ RW' R' RQ)]]].
  - (* wbits is the requested size: nothing freed *)
    erewrite sbind_run; [| apply sret_run].
    cbv beta zeta. rewrite sret_run.
    set (s1 := iset_wrap st (is_reqwrap st)).
    destruct (ireset_shape s1 z ltac:(subst s1; rewrite icheck_resetH; exact Hc)) as (s' & z' & E & K & R & RW). rewrite E.
    eexists _, _, []. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log map fst app].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    assert (K' : ikp s' = (is_self_blk st, is_window_blk st, HEAD, is_wbits st)) by (rewrite K; subst s1; destruct st; reflexivity).
    assert (R' : is_reqbits s' = is_reqbits st) by (rewrite R; subst s1; destruct st; reflexivity).
    assert (RW' : is_reqwrap s' = is_reqwrap st) by (rewrite RW; subst s1; destruct st; reflexivity).
    unfold ikp in K'. injection K' as E1 E2 E3 E4. unfold RRESET2. cbn [fst]. unfold inf_blks, gmodeW, gmode, pmode. rewrite E1, E2, E3, E4.
    split; [apply Permutation_refl| intros (_ & W & RQ); split; [reflexivity| split; [exact W| exact (carq_eq2 _ _ RW' R' RQ)]]].
Qed.

(** the same call at any variant and any ghost (inflateSync's own reset, below): Z_OK, the log grows by the frees *)
Definition ishapeT (iv : ivariant) : Prop := forall s z, inflateStateCheck s = false ->
  exists s' z', inflateReset iv s z = (s', z', Z_OK) /\ ikp s' = (is_self_blk s, is_window_blk s, HEAD, is_wbits s)
                /\ is_reqbits s' = is_reqbits s /\ is_reqwrap s' = is_reqwrap s.

Lemma inflateResetH_any : forall iv, ishapeT iv -> forall st z (g : zghost), inflateStateCheck st = false ->
  exists s' z' F, InflateSync.inflateResetH iv (hooksD req_fa G0) st z g
      = Prog.MRet ((s', z', Z_OK), mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (map ZF F ++ zg_log g))
    /\ Permutation (inf_blks st) (F ++ inf_blks s') /\ is_mode s' = HEAD /\ is_reqbits s' = is_reqbits st
    /\ is_reqwrap s' = is_reqwrap st
    /\ (is_wbits s' = is_wbits st \/ is_wbits s' = is_reqbits st).
Proof.
  intros iv SH st z [t sc cf lg] Hc. unfold InflateSync.inflateResetH. rewrite Hc.
  destruct (negb (is_wbits st =? is_reqbits st)) eqn:Hch.
  - destruct (is_window_blk st) as [b|] eqn:Hwb.
    + erewrite sbind_run; [| erewrite sbind_run; [apply sret_run| erewrite sbind_run; [apply sret_run| apply zfree_run]]].
      cbv beta zeta. rewrite sret_run.
      lazymatch goal with |- context [inflateReset iv ?x z] => set (s1 := x) end.
      destruct (SH s1 z ltac:(subst s1; rewrite icheck_resetH, icheck_wbitsH, icheck_nowin; exact Hc)) as (s' & z' & E & K & R & RW). rewrite E.
      exists s', z', [b]. split; [reflexivity|].
      assert (K' : ikp s' = (is_self_blk st, None, HEAD, is_reqbits st)) by (rewrite K; subst s1; destruct st; reflexivity).
      assert (R' : is_reqbits s' = is_reqbits st) by (rewrite R; subst s1; destruct st; reflexivity).
      assert (RW' : is_reqwrap s' = is_reqwrap st) by (rewrite RW; subst s1; destruct st; reflexivity).
      unfold ikp in K'. injection K' as E1 E2 E3 E4. unfold inf_blks. rewrite E1, E2, Hwb.
      split; [cbn [oblk app]; apply perm_swap|]. split; [exact E3|]. split; [exact R'| split; [exact RW'| right; exact E4]].
    + erewrite sbind_run; [| erewrite sbind_run; [apply sret_run| apply sret_run]].
      cbv beta zeta. rewrite sret_run.
      lazymatch goal with |- context [inflateReset iv ?x z] => set (s1 := x) end.
      destruct (SH s1 z ltac:(subst s1; rewrite icheck_resetH, icheck_wbitsH; exact Hc)) as (s' & z' & E & K & R & RW). rewrite E.
      exists s', z', []. split; [reflexivity|].
      assert (K' : ikp s' = (is_self_blk st, is_window_blk st, HEAD, is_reqbits st)) by (rewrite K; subst s1; destruct st; reflexivity).
      assert (R' : is_reqbits s' = is_reqbits st) by (rewrite R; subst s1; destruct st; reflexivity).
      assert (RW' : is_reqwrap s' = is_reqwrap st) by (rewrite RW; subst s1; destruct st; reflexivity).
      unfold ikp in K'. injection K' as E1 E2 E3 E4. unfold inf_blks. rewrite E1, E2.
      split; [apply Permutation_refl|]. split; [exact E3|]. split; [exact R'| split; [exact RW'| right; exact E4]].
  - erewrite sbind_run; [| apply sret_run].
    cbv beta zeta. rewrite sret_run.
    lazymatch goal with |- context [inflateReset iv ?x z] => set (s1 := x) end.
    destruct (SH s1 z ltac:(subst s1; rewrite icheck_resetH; exact Hc)) as (s' & z' & E & K & R & RW). rewrite E.
    exists s', z', []. split; [reflexivity|].
    assert (K' : ikp s' = (is_self_blk st, is_window_blk st, HEAD, is_wbits st)) by (rewrite K; subst s1; destruct st; reflexivity).
    assert (R' : is_reqbits s' = is_reqbits st) by (rewrite R; subst s1; destruct st; reflexivity).
    assert (RW' : is_reqwrap s' = is_reqwrap st) by (rewrite RW; subst s1; destruct st; reflexivity).
    unfold ikp in K'. injection K' as E1 E2 E3 E4. unfold inf_blks. rewrite E1, E2.
    split; [apply Permutation_refl|]. split; [exact E3|]. split; [exact R'| split; [exact RW'| left; exact E4]].
Qed.

(* ===================================================================== *)
(** ** zlib 1.4 (      ,           ): inflateSync under the logging hooks (InflateSync.V14.inflateSync_m, arm 22's
       call): it resets through the hooked inflateReset and, when wbits is then 0, frees the window and sets wbits
       15. At most the window goes; the stream stays legal. *)
(* ===================================================================== *)
Definition RSYNC14 (st : inflate_state) (a : inflate_state * ZRet) (F : list N) : Prop :=
  Permutation (inf_blks st) (F ++ inf_blks (fst a)) /\ (gmodeW st -> gmodeW (fst a)).

Lemma sync_drain_keep14 : forall f s acc,
  is_self_blk (fst (InflateSync.V14.sync_drain f s acc)) = is_self_blk s
  /\ is_window_blk (fst (InflateSync.V14.sync_drain f s acc)) = is_window_blk s
  /\ is_wbits (fst (InflateSync.V14.sync_drain f s acc)) = is_wbits s
  /\ is_reqbits (fst (InflateSync.V14.sync_drain f s acc)) = is_reqbits s
  /\ is_mode (fst (InflateSync.V14.sync_drain f s acc)) = is_mode s.
Proof.
  induction f as [|f IH]; intros s acc; cbn [InflateSync.V14.sync_drain]; [repeat split; reflexivity|].
  destruct (Z.leb 8 (is_bits s)); [| repeat split; reflexivity]. cbv zeta.
  lazymatch goal with |- context [InflateSync.V14.sync_drain f ?x ?a] => destruct (IH x a) as (A & B & C & D & E) end.
  rewrite A, B, C, D, E. destruct s; repeat split; reflexivity.
Qed.

Lemma sync_enter_keep14 : forall s,
  is_self_blk (InflateSync.V14.sync_enter s) = is_self_blk s
  /\ is_window_blk (InflateSync.V14.sync_enter s) = is_window_blk s
  /\ is_wbits (InflateSync.V14.sync_enter s) = is_wbits s
  /\ is_reqbits (InflateSync.V14.sync_enter s) = is_reqbits s
  /\ (is_mode (InflateSync.V14.sync_enter s) = is_mode s \/ is_mode (InflateSync.V14.sync_enter s) = SYNC).
Proof.
  intros s. unfold InflateSync.V14.sync_enter.
  destruct (negb (Z.eqb (is_mode s) SYNC)); [| repeat split; try reflexivity; left; reflexivity]. cbv zeta.
  lazymatch goal with |- context [InflateSync.V14.sync_drain ?f ?s2 []] =>
    pose proof (sync_drain_keep14 f s2 []) as KD; destruct (InflateSync.V14.sync_drain f s2 []) as [s3 buf]; cbn [fst] in KD end.
  cbv beta iota. destruct (InflateSync.V14.syncsearch _ _) as [got x].
  destruct KD as (A & B & C & D & E). destruct s3; destruct s; cbn in *. subst.
  repeat split; try reflexivity; right; reflexivity.
Qed.

Lemma sync_drain_rw14 : forall f s acc, is_reqwrap (fst (InflateSync.V14.sync_drain f s acc)) = is_reqwrap s.
Proof.
  induction f as [|f IH]; intros s acc; cbn [InflateSync.V14.sync_drain]; [reflexivity|].
  destruct (Z.leb 8 (is_bits s)); [| reflexivity]. cbv zeta. rewrite IH. destruct s; reflexivity.
Qed.
Lemma sync_enter_rw14 : forall s, is_reqwrap (InflateSync.V14.sync_enter s) = is_reqwrap s.
Proof.
  intros s. unfold InflateSync.V14.sync_enter.
  destruct (negb (Z.eqb (is_mode s) SYNC)); [| reflexivity]. cbv zeta.
  lazymatch goal with |- context [InflateSync.V14.sync_drain ?f ?s2 []] =>
    pose proof (sync_drain_rw14 f s2 []) as KD; destruct (InflateSync.V14.sync_drain f s2 []) as [s3 buf]; cbn [fst] in KD end.
  cbv beta iota. destruct (InflateSync.V14.syncsearch _ _) as [got x].
  destruct s3; destruct s; cbn in *. subst. reflexivity.
Qed.

Lemma mode_check14 : forall s, mode_okb (is_mode s) = true -> inflateStateCheck s = false.
Proof. intros s H. apply (proj1 (gmode_check s)). exact H. Qed.

Theorem inflateSync14_runF : forall st zc,
  run_lemmaF req_fa G0 (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk st zc) (RSYNC14 st).
Proof.
  intros st zc t sc cf. unfold InflateSync.V14.inflateSync_m. cbv zeta.
  destruct (inflateStateCheck st) eqn:Hc.
  { rewrite sret_run. eexists _, _, []. split; [reflexivity|]. cbn.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply Permutation_refl| exact (fun H => H)]. }
  destruct (_ && _).
  { rewrite sret_run. eexists _, _, []. split; [reflexivity|]. cbn.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply Permutation_refl| exact (fun H => H)]. }
  assert (G0' : mode_okb (is_mode st) = true) by exact (proj2 (gmode_check st) Hc).
  destruct (sync_enter_keep14 st) as (A1 & A2 & A3 & A4 & A5). pose proof (sync_enter_rw14 st) as A6. revert A1 A2 A3 A4 A5 A6.
  generalize (InflateSync.V14.sync_enter st). intros s1 A1 A2 A3 A4 A5 A6.
  assert (GM1 : mode_okb (is_mode s1) = true) by (destruct A5 as [-> | ->]; [exact G0'| reflexivity]).
  destruct (InflateSync.V14.syncsearch (is_have s1) (zc_input zc)) as [got len]. cbv beta iota.
  assert (B : is_self_blk (iset_have s1 got) = is_self_blk st /\ is_window_blk (iset_have s1 got) = is_window_blk st
              /\ is_wbits (iset_have s1 got) = is_wbits st /\ is_reqbits (iset_have s1 got) = is_reqbits st
              /\ is_mode (iset_have s1 got) = is_mode s1)
    by (rewrite <- A1, <- A2, <- A3, <- A4; destruct s1; repeat split; reflexivity).
  destruct B as (B1 & B2 & B3 & B4 & B5).
  assert (BW : is_reqwrap (iset_have s1 got) = is_reqwrap st) by (rewrite <- A6; destruct s1; reflexivity).
  destruct (negb (is_have (iset_have s1 got) =? 4)).
  { rewrite sret_run. eexists _, _, []. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log map fst].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    unfold RSYNC14. cbn [fst]. unfold inf_blks, gmodeW, gmode, pmode. rewrite B1, B2, B3, B5.
    split; [apply Permutation_refl
           | intros (G & W & RQ); split; [exact GM1| split; [exact W| exact (carq_eq2 _ _ BW B4 RQ)]]]. }
  assert (C2 : inflateStateCheck (iset_have s1 got) = false) by (apply mode_check14; rewrite B5; exact GM1).
  lazymatch goal with |- context [InflateSync.inflateResetH ivar_16 _ ?s ?z] =>
    destruct (inflateResetH_any ivar_16 ireset_shape16 s z (mkG t sc cf []) C2) as (s3 & z3 & F1 & E1 & P1 & M1 & R1 & RW1 & W1) end.
  rewrite (sbind_run _ _ _ _ _ E1). cbv beta iota zeta.
  cbn [zg_sched32 zg_cfg zg_tick zg_log] in *. rewrite app_nil_r in *.
  unfold inf_blks in P1. rewrite B1, B2 in P1. fold (inf_blks st) in P1. rewrite B4 in R1. rewrite BW in RW1. rewrite B3, B4 in W1.
  lazymatch goal with |- context [is_wbits ?x =? 0] => set (s4 := x) end.
  assert (K4 : is_self_blk s4 = is_self_blk s3 /\ is_window_blk s4 = is_window_blk s3 /\ is_wbits s4 = is_wbits s3
               /\ is_reqbits s4 = is_reqbits s3)
    by (subst s4; destruct (_ =? -1); destruct s3; repeat split; reflexivity).
  assert (K45 : is_reqwrap s4 = is_reqwrap s3) by (subst s4; destruct (_ =? -1); destruct s3; reflexivity).
  clearbody s4. destruct K4 as (K41 & K42 & K43 & K44).
  destruct (is_wbits s4 =? 0) eqn:W0.
  - destruct (is_window_blk s4) as [b|] eqn:Hwb4.
    + (* wbits 0 after the reset, a window: it goes, wbits 15 *)
      erewrite sbind_run; [| erewrite sbind_run; [apply sret_run| erewrite sbind_run; [apply sret_run| apply zfree_run]]].
      cbv beta zeta. rewrite sret_run.
      eexists _, _, (b :: F1). split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log map fst].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      unfold RSYNC14. cbn [fst].
      lazymatch goal with |- Permutation _ (_ ++ inf_blks ?x) /\ _ => set (sF := x) end.
      assert (FF : is_self_blk sF = is_self_blk s3 /\ is_window_blk sF = None /\ is_mode sF = TYPE /\ is_wbits sF = 15
                   /\ is_reqbits sF = is_reqbits st)
        by (subst sF; destruct s4; cbn in *; subst; repeat split; first [reflexivity | assumption | (symmetry; assumption) | congruence]).
      destruct FF as (Q1 & Q2 & Q3 & Q4 & Q5).
      split.
      * unfold inf_blks. rewrite Q1, Q2. cbn [oblk app].
        eapply Permutation_trans; [exact P1|]. replace (is_window_blk s3) with (Some b) by congruence. cbn [oblk].
        replace (F1 ++ [is_self_blk s3; b]) with ((F1 ++ [is_self_blk s3]) ++ [b]) by (rewrite <- app_assoc; reflexivity).
        apply Permutation_sym. exact (Permutation_cons_append (F1 ++ [is_self_blk s3]) b).
      * assert (QW : is_reqwrap sF = is_reqwrap st)
          by (rewrite <- RW1, <- K45; subst sF; destruct s4; reflexivity).
        intros (G & W & RQ). unfold gmodeW, gmode, pmode. rewrite Q3, Q4.
        split; [reflexivity| split; [right; lia| exact (carq_eq2 _ _ QW Q5 RQ)]].
    + (* wbits 0 after the reset, no window: wbits 15 *)
      erewrite sbind_run; [| erewrite sbind_run; [apply sret_run| apply sret_run]].
      cbv beta zeta. rewrite sret_run.
      eexists _, _, F1. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log map fst].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      unfold RSYNC14. cbn [fst].
      lazymatch goal with |- Permutation _ (_ ++ inf_blks ?x) /\ _ => set (sF := x) end.
      assert (FF : is_self_blk sF = is_self_blk s3 /\ is_window_blk sF = is_window_blk s3 /\ is_mode sF = TYPE /\ is_wbits sF = 15
                   /\ is_reqbits sF = is_reqbits st)
        by (subst sF; destruct s4; cbn in *; subst; repeat split; first [reflexivity | assumption | (symmetry; assumption) | congruence]).
      destruct FF as (Q1 & Q2 & Q3 & Q4 & Q5).
      split.
      * unfold inf_blks at 2. rewrite Q1, Q2. exact P1.
      * assert (QW : is_reqwrap sF = is_reqwrap st)
          by (rewrite <- RW1, <- K45; subst sF; destruct s4; reflexivity).
        intros (G & W & RQ). unfold gmodeW, gmode, pmode. rewrite Q3, Q4.
        split; [reflexivity| split; [right; lia| exact (carq_eq2 _ _ QW Q5 RQ)]].
  - (* wbits is not 0 after the reset *)
    erewrite sbind_run; [| apply sret_run].
    cbv beta zeta. rewrite sret_run.
    eexists _, _, F1. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log map fst].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    unfold RSYNC14. cbn [fst].
    lazymatch goal with |- Permutation _ (_ ++ inf_blks ?x) /\ _ => set (sF := x) end.
    assert (FF : is_self_blk sF = is_self_blk s3 /\ is_window_blk sF = is_window_blk s3 /\ is_mode sF = TYPE
                 /\ is_wbits sF = is_wbits s3 /\ is_reqbits sF = is_reqbits st)
      by (subst sF; destruct s4; cbn in *; subst; repeat split; first [reflexivity | assumption | (symmetry; assumption) | congruence]).
    destruct FF as (Q1 & Q2 & Q3 & Q4 & Q5).
    split.
    * unfold inf_blks at 2. rewrite Q1, Q2. exact P1.
    * assert (QW : is_reqwrap sF = is_reqwrap st)
        by (rewrite <- RW1, <- K45; subst sF; destruct s4; reflexivity).
      intros (G & W & RQ). unfold gmodeW, gmode, pmode. rewrite Q3, Q4.
      split; [reflexivity| split; [destruct W1 as [-> | ->]; [exact W| exact (proj1 RQ)]| exact (carq_eq2 _ _ QW Q5 RQ)]].
Qed.

Theorem inflateSync14_reqs : forall st zc,
  ZArmsFactsR.log_reqsN 0 req_fa G0 (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk st zc).
Proof.
  intros st zc t sc cf a g' E.
  destruct (inflateSync14_runF st zc t sc cf) as (r & g2 & F & E2 & _ & _ & _ & HL & _).
  rewrite E2 in E. injection E as <- <-. rewrite HL.
  split; [apply Forall_map; apply Forall_forall; intros; exact I|].
  assert (N0 : forall F' : list N, nZA (map ZF F') = O) by (intros F'; induction F' as [|? ? IH]; [reflexivity| exact IH]).
  rewrite N0. cbn. lia.
Qed.

(** the request-range half and the per-call count (frees only), for ZArmsR *)
Theorem inflateResetH_reqs : forall st z, ZArmsFactsR.log_reqsN 0 req_fa G0 (fun hk => InflateSync.inflateResetH_m hk st z).
Proof.
  intros st z t sc cf a g' E.
  destruct (inflateResetH_runF st z t sc cf) as (r & g2 & F & E2 & _ & _ & _ & HL & _).
  rewrite E2 in E. injection E as <- <-. rewrite HL.
  split; [apply Forall_map; apply Forall_forall; intros; exact I|].
  assert (N0 : forall F' : list N, nZA (map ZF F') = O) by (intros F'; induction F' as [|? ? IH]; [reflexivity| exact IH]).
  rewrite N0. cbn. lia.
Qed.

(** the request-range half and the per-call count (none: frees only; J3 (e): log_reqsN 0), for ZArmsR *)
Theorem inflateReset2_reqs : forall st z wb, ZArmsFactsR.log_reqsN 0 req_fa G0 (fun hk => inflateReset2_m hk st z wb).
Proof.
  intros st z wb t sc cf a g' E.
  destruct (inflateReset2_runF st z wb t sc cf) as (r & g2 & F & E2 & _ & _ & _ & HL & _).
  rewrite E2 in E. injection E as <- <-. rewrite HL.
  split; [apply Forall_map; apply Forall_forall; intros; exact I|].
  assert (N0 : forall F' : list N, nZA (map ZF F') = O) by (intros F'; induction F' as [|? ? IH]; [reflexivity| exact IH]).
  rewrite N0. cbn. lia.
Qed.

(* ===================================================================== *)
(** ** Arm 15 [inf_reset] *)
(* ===================================================================== *)
(** chain steps that KEEP the operand's value range (the Reset2 branch needs base < 8 for its new handle word) *)
Ltac hstepv :=
  first
    [ lazymatch goal with
      | |- armGH _ _ _ _ (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret _) _) _ => apply armGH_ret_bind; cbv beta iota
      | |- armGH ?X _ ?d0 ?H (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice ?n) _) _ =>
          apply (armGH_stepv _ _ X _ d0 H (fun c => (n <> 0)%N -> (c < n)%N));
          [intros; apply (ArmKitP.dsl_choice_mfv _ _ _ _ AMZ); assumption| apply HK_dsl_choice| intros ? ?]
      end
    | hstep ].
Ltac hstepsv := repeat hstepv.
Ltac lhstepv :=
  first
    [ lazymatch goal with
      | |- armQH _ _ _ _ (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret _) _) _ => apply armQH_ret_bind; cbv beta iota
      | |- armQH ?X _ ?d0 ?H (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice ?n) _) _ =>
          apply (armQH_stepv _ _ X _ d0 H (fun c => (n <> 0)%N -> (c < n)%N));
          [intros; apply (ArmKitL.dsl_choice_mfv _ _ _ _ AMZ); assumption| apply HKL_of0; apply HKL0_dsl_choice| intros ? ?]
      end
    | lhstep ].
Ltac lhstepsv := repeat lhstepv.

Lemma dspecP_ret_bind : forall {A B} (a : A) (g : A -> MDP B) P Q, dspecP P (g a) Q -> dspecP P (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a) g) Q.
Proof. intros A B a g P Q G. apply (dspecP_extm (g a)); [intros d' s; reflexivity| exact G]. Qed.
Lemma dspecL_ret_bind : forall {A B} (a : A) (g : A -> MDP B) P Q, dspecL P (g a) Q -> dspecL P (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a) g) Q.
Proof. intros A B a g P Q G. apply (dspecL_extm (g a)); [intros d' s; reflexivity| exact G]. Qed.

Section P.
  Theorem arm15_P : armPZ 15%N.
  Proof.
    intros d0 X D L HR. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_reset_r2.
    apply (armG_specP X 6 d0 _ D L P); [cbv; discriminate|].
    apply armG_want_inf_lock; [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    hstepsv.
    all: cbn -[OI_D] in Hw; destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI); rewrite OI_D_inf in HOI.
    - (* inflateReset, under the hooks at zlib 1.4 (      ): maybe the window goes, as in the Reset2 branch *)
      intros d M E.
      lazymatch goal with |- dspecP _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => InflateSync.inflateResetH_m hk ?st ?z)) _) _ =>
        eapply (zliftD_freeW _ _ X _ d0 d req_fa G0 (RRESET2 st) _ (ZO_inf z st));
          [exact M| rewrite E; exact Hp| exact Hs| apply inflateResetH_runF| intros ra Fr0 [HPF0 _]; exists (inf_blks (fst (fst ra))); exact HPF0|] end.
      intros [[st' z'] rc] Fr d2 [HPF HG] MW Eh Et. cbn [fst] in HPF, HG. cbv beta iota zeta.
      apply dspecP_ret_bind; cbv beta iota;
        (eapply bind_stG;
          [ lazymatch type of Hp with _ = Some ?o => eapply (hstore_shrinkW X Fr _ d0 d2 _ K_INF o (ZO_inf z' st') _ _) end;
              [exact MW| lia| exact Hs| rewrite Eh, E; exact Hp| rewrite Eh, E; exact Hk| rewrite Eh, E; exact Hn| cbn [obj_blks]; exact HPF| reflexivity
              | rewrite OI_D_inf; exact (HG HOI)| cbv; split; discriminate| exact Hn64]
          | intros [] d3 M3;
            lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 2) d0 m Q) by exact (G d M3) end; asteps ]).
    (* r2 (         ): op_inf_reset_r2 has no inflateResetKeep branch (dsl_choice 2: Reset | Reset2) *)
    - (* inflateReset2 under the hooks: maybe the window goes *)
      cbv zeta. hstepsv.
      intros d M E.
      lazymatch goal with |- dspecP _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflateReset2_m hk ?st ?z ?nwb)) _) _ =>
        eapply (zliftD_freeW _ _ X _ d0 d req_fa G0 (RRESET2 st) _ (ZO_inf z st));
          [exact M| rewrite E; exact Hp| exact Hs| apply inflateReset2_runF| intros ra Fr0 [HPF0 _]; exists (inf_blks (fst (fst ra))); exact HPF0|] end.
      intros [[st' z'] rc] Fr d2 [HPF HG] MW Eh Et. cbn [fst] in HPF, HG. cbv beta iota zeta.
      lazymatch goal with |- context [iwb_of ?b ?m + WB_BIAS] => assert (Hh : 0 <= iwb_of b m + WB_BIAS < 2^64) by (pose proof (iwb_of_range b m ltac:(lia)); unfold WB_BIAS; lia) end.
      destruct (rc =? Z_OK); apply dspecP_ret_bind; cbv beta iota;
        (eapply bind_stG;
          [ lazymatch type of Hp with _ = Some ?o => eapply (hstore_shrinkW X Fr _ d0 d2 _ K_INF o (ZO_inf z' st') _ _) end;
              [exact MW| lia| exact Hs| rewrite Eh, E; exact Hp| rewrite Eh, E; exact Hk| rewrite Eh, E; exact Hn| cbn [obj_blks]; exact HPF| reflexivity
              | rewrite OI_D_inf; exact (HG HOI)| cbv; split; discriminate| first [exact Hh| exact Hn64]]
          | intros [] d3 M3;
            lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 2) d0 m Q) by exact (G d M3) end; asteps ]).
  Qed.
End P.

Section L.
  Theorem arm15_L : armLZ 15%N.
  Proof.
    intros d0 X D L HR HX. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_reset_r2.
    apply (armQ_specL X 6 d0 _ D L P HX); [cbv; discriminate|].
    apply armQ_want_inf_lock; [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    lhstepsv.
    all: cbn -[OI_D] in Hw; destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI); rewrite OI_D_inf in HOI.
    - (* inflateReset, under the hooks at zlib 1.4 (      ) *)
      intros d M E.
      lazymatch goal with |- dspecL _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => InflateSync.inflateResetH_m hk ?st ?z)) _) _ =>
        eapply (zliftD_freeWL _ _ X _ d0 d req_fa G0 (RRESET2 st) _ (ZO_inf z st));
          [exact M| rewrite E; exact Hp| exact Hs| apply inflateResetH_runF| intros ra Fr0 [HPF0 _]; exists (inf_blks (fst (fst ra))); exact HPF0|] end.
      intros [[st' z'] rc] Fr d2 [HPF HG] MW Eh Et. cbn [fst] in HPF, HG. cbv beta iota zeta.
      apply dspecL_ret_bind; cbv beta iota;
        (eapply bind_stQ;
          [ lazymatch type of Hp with _ = Some ?o => eapply (hstore_shrinkWL X Fr _ d0 d2 _ K_INF o (ZO_inf z' st') _ _) end;
              [exact MW| lia| exact Hs| rewrite Eh, E; exact Hp| rewrite Eh, E; exact Hk| rewrite Eh, E; exact Hn| cbn [obj_blks]; exact HPF| reflexivity
              | rewrite OI_D_inf; exact (HG HOI)| cbv; split; discriminate| exact Hn64]
          | intros [] d3 M3;
            lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 2) d0 m Q) by exact (G d M3) end; lsteps ]).
    (* r2 (         ): op_inf_reset_r2 has no inflateResetKeep branch (dsl_choice 2: Reset | Reset2) *)
    - (* inflateReset2 under the hooks: maybe the window goes *)
      cbv zeta. lhstepsv.
      intros d M E.
      lazymatch goal with |- dspecL _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflateReset2_m hk ?st ?z ?nwb)) _) _ =>
        eapply (zliftD_freeWL _ _ X _ d0 d req_fa G0 (RRESET2 st) _ (ZO_inf z st));
          [exact M| rewrite E; exact Hp| exact Hs| apply inflateReset2_runF| intros ra Fr0 [HPF0 _]; exists (inf_blks (fst (fst ra))); exact HPF0|] end.
      intros [[st' z'] rc] Fr d2 [HPF HG] MW Eh Et. cbn [fst] in HPF, HG. cbv beta iota zeta.
      lazymatch goal with |- context [iwb_of ?b ?m + WB_BIAS] => assert (Hh : 0 <= iwb_of b m + WB_BIAS < 2^64) by (pose proof (iwb_of_range b m ltac:(lia)); unfold WB_BIAS; lia) end.
      destruct (rc =? Z_OK); apply dspecL_ret_bind; cbv beta iota;
        (eapply bind_stQ;
          [ lazymatch type of Hp with _ = Some ?o => eapply (hstore_shrinkWL X Fr _ d0 d2 _ K_INF o (ZO_inf z' st') _ _) end;
              [exact MW| lia| exact Hs| rewrite Eh, E; exact Hp| rewrite Eh, E; exact Hk| rewrite Eh, E; exact Hn| cbn [obj_blks]; exact HPF| reflexivity
              | rewrite OI_D_inf; exact (HG HOI)| cbv; split; discriminate| first [exact Hh| exact Hn64]]
          | intros [] d3 M3;
            lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 2) d0 m Q) by exact (G d M3) end; lsteps ]).
  Qed.
End L.
