(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS GzRunFacts GzErrorS GzErrorRun
  GzWrite_m GzWriteRun GzSeekM GzFlushM ZHooksS SysState.
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepS DinvKeepZ DinvKeepH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
 
 
Lemma za_list_app : forall l1 l2, za_list (l1 ++ l2) = za_list l1 ++ za_list l2.
Proof. induction l1 as [|[b r|t|b] l1 IH]; intros l2; cbn; [reflexivity| rewrite IH; reflexivity| exact (IH l2)| exact (IH l2)]. Qed.

Definition runF {A} (m : GH -> SMG A) : Prop :=
  forall gh a gh', m (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (a, gh') ->
    exists es, ZHooksS.gs_log gh' = rev es ++ ZHooksS.gs_log gh /\ za_list es = [] /\ GzRunS.gz_ntick es = O
      /\ ZHooksS.gs_tick gh' = ZHooksS.gs_tick gh.

Lemma sbind_MRet_inv : forall {S A B} (m : ZIface.SM S A) (f : A -> ZIface.SM S B) s b s',
  ZIface.sbind m f s = Prog.MRet (b, s') -> exists a s1, m s = Prog.MRet (a, s1) /\ f a s1 = Prog.MRet (b, s').
Proof.
  intros S A B m f s b s' E. unfold ZIface.sbind in E.
  destruct (m s) as [[a s1]|bs k|c|k]; cbn [Prog.mbind fst snd] in E.
  - exists a, s1. split; [reflexivity| exact E].
  - discriminate E.
  - discriminate E.
  - discriminate E.
Qed.

Lemma runF_ret : forall {A} (a : A), runF (fun _ => ZIface.sret a).
Proof.
  intros A a gh a' gh' E. unfold ZIface.sret in E. injection E as Ea Eg. subst a' gh'.
  exists []. split; [reflexivity| split; [reflexivity| split; reflexivity]].
Qed.

Lemma runF_bind : forall {A B} (m : GH -> SMG A) (k : A -> GH -> SMG B),
  runF m -> (forall a, runF (k a)) -> runF (fun hk => ZIface.sbind (m hk) (fun a => k a hk)).
Proof.
  intros A B m k R1 R2 gh b gh2 E. destruct (sbind_MRet_inv _ _ _ _ _ E) as (a & gh1 & E1 & E2).
  destruct (R1 gh a gh1 E1) as (es1 & L1 & Z1 & N1 & T1). destruct (R2 a gh1 b gh2 E2) as (es2 & L2 & Z2 & N2 & T2).
  exists (es1 ++ es2). split; [rewrite L2, L1, rev_app_distr, app_assoc; reflexivity|].
  split; [rewrite za_list_app, Z1, Z2; reflexivity|].
  split; [rewrite GzRunFacts.gz_ntick_app, N1, N2; reflexivity| rewrite T2, T1; reflexivity].
Qed.

Lemma runF_free : forall b, runF (fun hk => ZHooksS.gh_free hk b).
Proof.
  intros b gh a gh' E. cbn [ZHooksS.gh_free ZHooksS.hooksS] in E. unfold ZHooksS.tramp_free in E.
  injection E as Ea Eg. subst gh'. exists [ZF b]. cbn [ZHooksS.gs_log ZHooksS.gs_tick ZHooksS.gs_with].
  split; [reflexivity| split; [reflexivity| split; reflexivity]].
Qed.

Lemma runF_lseek : forall fd off wh, runF (fun hk => ZHooksS.gh_lseek hk fd off wh).
Proof.
  intros fd off wh gh a gh' E. cbn [ZHooksS.gh_lseek ZHooksS.hooksS] in E. unfold ZHooksS.sys_step in E. cbv beta in E.
  destruct (SysState.sys_lseek (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd off wh) as [[r e'] s'].
  injection E as Ea Eg. subst gh'. exists []. cbn [ZHooksS.gs_log ZHooksS.gs_tick ZHooksS.gs_with].
  split; [reflexivity| split; [reflexivity| split; reflexivity]].
Qed.

Lemma runF_msg_free : forall g, runF (fun hk => GzErrorS.gz_msg_free_h hk g).
Proof.
  intros g. unfold GzErrorS.gz_msg_free_h. destruct (GzStateS.gz_msg_freed g) as [b|].
  - apply runF_free.
  - apply runF_ret.
Qed.

 
Lemma gzlogD_of_runF : forall {A} (m : GH -> SMG A), runF m -> gzlogD 0 ZHooksD.G0 m.
Proof.
  intros A m H gh a gh' Hlog _ T0 T1 E. destruct (H gh a gh' E) as (es & L & Z & N & T).
  rewrite Hlog, app_nil_r in L. split; [lia| left]. rewrite L, rev_involutive, T. unfold logIdsOK. rewrite Z. split; constructor.
Qed.

Lemma run_rewindF : forall g, runF (fun hk => GzSeekM.gzrewind_m hk g).
Proof.
  intros g. unfold GzSeekM.gzrewind_m. destruct (GzSeekM.gzrewind_ok g); [| apply runF_ret].
  apply runF_bind; [apply runF_lseek|]. intros r. cbv beta.
  destruct (r =? -1); [apply runF_ret|].
  apply runF_bind; [apply runF_msg_free|]. intros _. apply runF_ret.
Qed.

Lemma run_seekF : forall g off wh, runF (fun hk => GzSeekM.gzseek_m hk g off wh).
Proof.
  intros g off wh. unfold GzSeekM.gzseek_m, GzSeekM.gzseek64_m.
  destruct (GzSeekM.gzseek64_plan g off wh) as [|disp pos|pos|pos].
  - apply runF_ret.
  - apply runF_bind; [apply runF_lseek|]. intros r. cbv beta.
    destruct (r =? -1); [apply runF_ret|].
    apply runF_bind; [apply runF_msg_free|]. intros _. apply runF_ret.
  - apply runF_bind; [apply run_rewindF|]. intros [rr g1]. cbv beta iota.
    destruct (rr =? -1); apply runF_ret.
  - apply runF_ret.
Qed.

 
 
 
Lemma run_flushL : GzWriteRun.gz_comp_run_L_stmt -> GzWriteRun.gz_zero_run_fine_stmt ->
  forall g fl, (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzRunFacts.gz_runL 16 16 ZHooksD.G0 (fun hk => GzFlushM.gzflush_m hk g fl) (GzStateS.gz_blks g) (fun _ _ => True).
Proof.
  intros COMP ZERO g fl HW. unfold GzFlushM.gzflush_m.
  assert (WR : forall g0 a k k', Permutation k k' -> GzWriteRun.wrel g0 a k -> GzWriteRun.wrel g0 a k').
  { intros g0 a k k' Pk (Wa & Pa & Sa). split; [exact Wa| split; [eapply perm_trans; [exact Pa| exact Pk]| exact Sa]]. }
  assert (CP : forall g2 fl2 kept, GzWriteRun.gz_wokw g2 -> 0 <= fl2 <= 5 -> Permutation (GzStateS.gz_blks g2) kept ->
            GzRunFacts.gz_runL 8 8 ZHooksD.G0
              (fun hk => GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 fl2) kept (fun _ _ => True)).
  { intros g2 fl2 kept W2 HF2 P2. eapply GzRunFacts.gz_runL_perm; [exact P2| intros; exact I|].
    eapply (GzRunFacts.gz_runL_weaken 8 8 8 8); [lia| lia| intros; exact I| exact (COMP g2 fl2 W2 HF2)]. }
  match goal with |- GzRunFacts.gz_runL _ _ _ (fun hk => if ?c then _ else _) _ _ => destruct c eqn:B end.
  - apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
  - assert (HM : GzStateS.gz_mode g = GzStateS.GZ_WRITE).
    { apply Bool.orb_false_iff in B as [B _]. apply Bool.negb_false_iff in B. apply Z.eqb_eq in B. exact B. }
    pose proof (HW HM) as W0.
    eapply (GzRunFacts.gz_runL_weaken (0 + 16) (0 + 16) 16 16); [lia| lia| intros a k Hk; exact Hk|].
    eapply (GzRunFacts.gz_runL_bind 0 0 16 16); [lia| apply GzErrorRun.gz_error_none_runL; [exact (proj1 (proj2 W0))| apply Permutation_refl]|].
    intros g1 kept1 [P1 E1]. cbv beta.
    assert (W1 : GzWriteRun.gz_wokw g1) by (rewrite E1; apply GzErrorRun.gz_error_m_wokw; exact W0).
    match goal with |- GzRunFacts.gz_runL _ _ _ (fun hk => if ?c then _ else _) _ _ => destruct c eqn:F end.
    + apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
    + assert (HF : 0 <= fl <= 5).
      { apply Bool.orb_false_iff in F as [F1 F2]. apply Z.ltb_ge in F1. apply Z.ltb_ge in F2.
        unfold GzWrite_m.ZW_FINISH in F2. lia. }
      destruct (GzStateS.gz_skip g1 =? 0) eqn:SK.
      * eapply (GzRunFacts.gz_runL_weaken (0 + 8) (0 + 8) 16 16); [lia| lia| intros a k Hk; exact Hk|].
        eapply (GzRunFacts.gz_runL_bind 0 0 8 8); [lia|
          apply GzRunFacts.gz_runL_ret with (R := fun p kept => p = (0, g1) /\ Permutation (GzStateS.gz_blks g1) kept);
            [lia| lia| split; [reflexivity| exact P1]]|].
        intros p kept2 [-> P2]. cbv beta iota. cbn [negb andb].
        eapply (GzRunFacts.gz_runL_weaken (8 + 0) (8 + 0) 8 8); [lia| lia| intros a k Hk; exact Hk|].
        eapply (GzRunFacts.gz_runL_bind 8 8 0 0); [lia| exact (CP g1 fl kept2 W1 HF P2)|].
        intros [r3 g3] kept3 _. cbv beta iota. apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
      * assert (HS : 0 < GzStateS.gz_skip g1).
        { destruct W1 as [Wk _]. unfold GzWrite_m.gz_wok in Wk. destruct Wk as (_ & _ & _ & _ & Hsk & _).
          apply Z.eqb_neq in SK. lia. }
        eapply (GzRunFacts.gz_runLd_bind (fun r => if GzStateS.gz_size (snd r) =? 0 then 7 else 8) (fun _ => 8) 8 8 16);
          [lia| intros a; cbv beta; destruct (GzStateS.gz_size (snd a) =? 0); lia|
           eapply GzRunFacts.gz_runLd_perm; [exact P1| intros a k k' Pk Hk; exact (WR g1 a k k' Pk Hk)| exact (ZERO g1 W1 HS)]|].
        intros [r g2] kept2 (W2 & P2 & _). cbv beta iota. cbn [negb andb].
        destruct (r =? -1).
        -- apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
        -- eapply (GzRunFacts.gz_runL_weaken (8 + 0) (8 + 0) 8 8); [lia| lia| intros a k Hk; exact Hk|].
           eapply (GzRunFacts.gz_runL_bind 8 8 0 0); [lia| exact (CP g2 fl kept2 W2 HF P2)|].
           intros [r3 g3] kept3 _. cbv beta iota. apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
Qed.

 
 
 
 
Theorem ad_step_49 : GzWriteRun.gz_comp_run_L_stmt -> GzWriteRun.gz_zero_run_fine_stmt ->
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (ArmsGz4951S.op_gz_flush raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros COMP ZERO d s (Hd & Hr & HP). pose proof (DPRE_okg d HP) as HO. pose proof (DPRE_sys d HP) as HS.
  pose proof (WK_start d Hd HO Hr) as W0.
  enough (H : dT (fun x => x = d) (ArmsGz4951S.op_gz_flush raw_malloc raw_free ps_so set_so_ps) (fun _ x => dinv x))
    by (eapply tall_mono; [exact (H d s eq_refl)| intros p Hp; exact Hp]).
  unfold ArmsGz4951S.op_gz_flush.
  eapply (stepWK _ _ 0 0 d d _ _ W0 ltac:(lia) (hgetok_J K_GZ) (KB_hget _)). intros w d1 Vw W1.
  eapply (stepWK _ _ 0 _ d d1 _ _ W1 ltac:(lia) (choice_J 9) (KB_choice _)). intros c d2 _ W2. cbv zeta.
  destruct w as [[slot e]|]; [| exact (retW _ _ _ _ (proj1 W2))].
  destruct (Vw slot e eq_refl) as [Hne [_ Hgz]].
  destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ep; try exact (retW _ _ _ _ (proj1 W2)).
  assert (HW : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g).
  { intros HM. destruct (Hgz g eq_refl) as (_ & [[HR _]|[_ HWk]] & _ & _); [| exact HWk].
    exfalso. rewrite HM in HR. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in HR. lia. }
  eapply (zliftSW 16 _ _ _ _ _ _ _ (proj1 W2) (WK_sys _ _ _ W2 HS)); [lia| unfold ARM_TICKS_MAX; lia|
    exact (gzlogD_of_runL 16 16 _ _ _ _ ltac:(lia) (run_flushL COMP ZERO g _ HW))|].
  intros [r g'] d3 W3. cbv beta iota.
  eapply hstoreT; [exact (TJ_of_W _ _ _ W3)| unfold K_GZ; lia| exact Hne| intros bs [E|E]; discriminate E|]. intros d4 T4.
  eapply noteT; [exact T4| unfold ARM_TICKS_MAX; lia|]. intros d5 T5. exact (retT _ _ _ _ T5).
Qed.

 
Theorem ad_step_50 :
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (ArmsGz4951S.op_gz_seek raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros d s (Hd & Hr & HP). pose proof (DPRE_okg d HP) as HO. pose proof (DPRE_sys d HP) as HS.
  pose proof (WK_start d Hd HO Hr) as W0.
  enough (H : dT (fun x => x = d) (ArmsGz4951S.op_gz_seek raw_malloc raw_free ps_so set_so_ps) (fun _ x => dinv x))
    by (eapply tall_mono; [exact (H d s eq_refl)| intros p Hp; exact Hp]).
  unfold ArmsGz4951S.op_gz_seek.
  eapply (stepWK _ _ 0 0 d d _ _ W0 ltac:(lia) (hget_J K_GZ) (KB_hget _)). intros w d1 Vw W1.
  eapply (stepWK _ _ 0 _ d d1 _ _ W1 ltac:(lia) (choice_J 4) (KB_choice _)). intros wh d2 _ W2.
  eapply (stepWK _ _ 0 _ d d2 _ _ W2 ltac:(lia) (choice_J 6) (KB_choice _)). intros offsel d3 _ W3.
  eapply (stepWK _ _ 0 _ d d3 _ _ W3 ltac:(lia) u16_J KB_u16). intros mag d4 _ W4. cbv zeta.
  destruct w as [[slot e]|]; [| exact (retW _ _ _ _ (proj1 W4))].
  destruct (Vw slot e eq_refl) as [Hne _].
  destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|]; try exact (retW _ _ _ _ (proj1 W4)).
  eapply (zliftSW 0 _ _ _ _ _ _ _ (proj1 W4) (WK_sys _ _ _ W4 HS)); [lia| unfold ARM_TICKS_MAX; lia|
    exact (gzlogD_of_runF _ (run_seekF _ _ _))|].
  intros [r g'] d5 W5. cbv beta iota.
  eapply hstoreT; [exact (TJ_of_W _ _ _ W5)| unfold K_GZ; lia| exact Hne| intros bs [E|E]; discriminate E|]. intros d6 T6.
  eapply noteT; [exact T6| unfold ARM_TICKS_MAX; lia|]. intros d7 T7. exact (retT _ _ _ _ T7).
Qed.

 
Theorem ad_step_51 :
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (ArmsGz4951S.op_gz_rewind raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros d s (Hd & Hr & HP). pose proof (DPRE_okg d HP) as HO. pose proof (DPRE_sys d HP) as HS.
  pose proof (WK_start d Hd HO Hr) as W0.
  enough (H : dT (fun x => x = d) (ArmsGz4951S.op_gz_rewind raw_malloc raw_free ps_so set_so_ps) (fun _ x => dinv x))
    by (eapply tall_mono; [exact (H d s eq_refl)| intros p Hp; exact Hp]).
  unfold ArmsGz4951S.op_gz_rewind.
  eapply (stepWK _ _ 0 0 d d _ _ W0 ltac:(lia) (hget_J K_GZ) (KB_hget _)). intros w d1 Vw W1.
  destruct w as [[slot e]|]; [| exact (retW _ _ _ _ (proj1 W1))].
  destruct (Vw slot e eq_refl) as [Hne _].
  destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|]; try exact (retW _ _ _ _ (proj1 W1)).
  eapply (zliftSW 0 _ _ _ _ _ _ _ (proj1 W1) (WK_sys _ _ _ W1 HS)); [lia| unfold ARM_TICKS_MAX; lia|
    exact (gzlogD_of_runF _ (run_rewindF _))|].
  intros [r g'] d2 W2. cbv beta iota.
  eapply hstoreT; [exact (TJ_of_W _ _ _ W2)| unfold K_GZ; lia| exact Hne| intros bs [E|E]; discriminate E|]. intros d3 T3.
  eapply noteT; [exact T3| unfold ARM_TICKS_MAX; lia|]. intros d4 T4. exact (retT _ _ _ _ T4).
Qed.
