(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS GzqM GzqRun GzCloseRunS GzRunFacts ZHooksS GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysStateBody GzErrorS GzSeekM GzFlushM GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzCloseEndP GzCompRunPf GzCloseRunNoWf GzRunS GzPut_m GzPutRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzPrintf_m GzPrintfRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS DinvGzqD ArmsGz4951S DinvGz4951S GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS GzPutDinvS GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGenS48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeep58.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepS DinvKeepZ DinvKeepH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require Import SysWfSysS SysOkGzKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Lemma TK_gzq_handle : TK (@ArmsGzqS.gzq_handle PState bptr).
Proof.
  unfold ArmsGzqS.gzq_handle, DslPrimD.ret.
  apply TK_bind; [apply TK_hget| intros w].
  destruct w as [[slot e]|]; [destruct (h_p e) as [o|]; [destruct o|]|]; apply TK_ret.
Qed.

Section GzB.
  Variable A : SysState.sysS -> Prop.

  #[local] Abbreviation PSOK := (fun d : DS => (dinv d /\ arm_room d /\ DPRE d) /\ A (zt_sys (d_t d))).

   
   
   
  Lemma TK_52 : TK (@ArmsGzqS.op_gz_tell PState bptr ps_so set_so_ps).
  Proof.
    unfold ArmsGzqS.op_gz_tell, DslPrimD.ret, DslZlibDS.znote.
    apply TK_bind; [apply TK_gzq_handle| intros h].
    destruct h as [[[slot n] g]|]; cbv zeta; [| apply TK_ret].
    apply TK_bind; [apply TK_note| intros _]. apply TK_ret.
  Qed.

  Definition keeps_sysok_52_stmt : Prop :=
    keeps_sokA A PSOK (@ArmsGzqS.op_gz_tell PState bptr ps_so set_so_ps).

  Lemma keeps_sysok_52 : keeps_sysok_52_stmt.
  Proof. exact (keeps_sokA_TK A _ TK_52). Qed.

   
   
   
  Lemma TK_54 : TK (@ArmsGzqS.op_gz_eof PState bptr ps_so set_so_ps).
  Proof.
    unfold ArmsGzqS.op_gz_eof, DslPrimD.ret, DslZlibDS.znote.
    apply TK_bind; [apply TK_gzq_handle| intros h].
    destruct h as [[[slot n] g]|]; cbv zeta; [| apply TK_ret].
    apply TK_bind; [apply TK_note| intros _]. apply TK_ret.
  Qed.

  Definition keeps_sysok_54_stmt : Prop :=
    keeps_sokA A PSOK (@ArmsGzqS.op_gz_eof PState bptr ps_so set_so_ps).

  Lemma keeps_sysok_54 : keeps_sysok_54_stmt.
  Proof. exact (keeps_sokA_TK A _ TK_54). Qed.

   
   
   
  Lemma TK_57 : TK (@ArmsGzqS.op_gz_error PState bptr ps_so set_so_ps).
  Proof.
    unfold ArmsGzqS.op_gz_error, DslPrimD.ret, DslZlibDS.znote.
    apply TK_bind; [apply TK_gzq_handle| intros h].
    destruct h as [[[slot n] g]|]; cbv zeta; [| apply TK_ret].
    apply TK_bind; [apply TK_note| intros _].
    apply TK_bind; [| intros _; apply TK_ret].
    destruct (GzqS.gz_msgstr g) as [bs|]; [| apply TK_ret].
    unfold DslZlibDS.zreport, dsl_report. apply TK_note.
  Qed.

  Definition keeps_sysok_57_stmt : Prop :=
    keeps_sokA A PSOK (@ArmsGzqS.op_gz_error PState bptr ps_so set_so_ps).

  Lemma keeps_sysok_57 : keeps_sysok_57_stmt.
  Proof. exact (keeps_sokA_TK A _ TK_57). Qed.

   
   
   
   
  Lemma gzq_handle_SOK : forall {B} (g : option (N * Z * GzStateS.gzst) -> MDP B) k (d0 d1 : DS) (Q : B -> DS -> Prop),
    SOK A k d0 d1 -> (forall h d2, SOK A k d0 d2 -> dT (fun d => d = d2) (g h) Q) ->
    dT (fun d => d = d1) (bindD (@ArmsGzqS.gzq_handle PState bptr) g) Q.
  Proof.
    intros B g k d0 d1 Q S1 Hg. unfold ArmsGzqS.gzq_handle.
    eapply (dT_bind _ g _ (fun _ d2 => SOK A k d0 d2)).
    - eapply (stepSOK A _ _ 0 k d0 d1 _ _ S1 ltac:(lia) (hget_J K_GZ) (TK_hget K_GZ)).
      intros w d2 _ S2. rewrite Z.add_0_r in S2.
      destruct w as [[slot e]|]; [destruct (h_p e) as [o|]; [destruct o|]|];
        apply dT_ret; intros d E; subst d; exact S2.
    - intros h. apply dT_at. intros d2 S2. exact (Hg h d2 S2).
  Qed.

  

  Lemma gzq_handle_SOKok : forall {B} (g : option (N * Z * GzStateS.gzst) -> MDP B) k (d0 d1 : DS) (Q : B -> DS -> Prop),
    SOK A k d0 d1 ->
    (forall h d2, (forall slot n gg, h = Some (slot, n, gg) -> 0 <= n < 2^64 /\ GzCloseRunS.gzclose_ok gg) ->
       SOK A k d0 d2 -> dT (fun d => d = d2) (g h) Q) ->
    dT (fun d => d = d1) (bindD (@ArmsGzqS.gzq_handle PState bptr) g) Q.
  Proof.
    intros B g k d0 d1 Q S1 Hg. unfold ArmsGzqS.gzq_handle.
    eapply (dT_bind _ g _ (fun h d2 => (forall slot n gg, h = Some (slot, n, gg) -> 0 <= n < 2^64 /\ GzCloseRunS.gzclose_ok gg)
                                      /\ SOK A k d0 d2)).
    - eapply (stepSOK A _ _ 0 k d0 d1 _ _ S1 ltac:(lia) (hgetok_J K_GZ) (TK_hget K_GZ)).
      intros w d2 Vw S2. rewrite Z.add_0_r in S2.
      destruct w as [[slot e]|].
      + destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
        destruct (h_p e) as [o|] eqn:Ep; [destruct o|].
        all: apply dT_ret; intros d E; subst d; split; [| exact S2]; intros slot' n' gg' E'.
        all: try discriminate E'.
        all: inversion E'; subst; split; [exact Hn| apply Hok; first [exact Ep| reflexivity]].
      + apply dT_ret. intros d E; subst d. split; [intros slot' n' gg' E'; discriminate E'| exact S2].
    - intros h. apply dT_at. intros d2 [Vh S2]. exact (Hg h d2 Vh S2).
  Qed.

  

  Lemma zliftSOK_L : forall {X B} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS X) own R (g : X -> MDP B)
      k (d0 d1 : DS) (Q : B -> DS -> Prop),
    SOK A k d0 d1 -> 0 <= n -> k + n <= ARM_TICKS_MAX -> GzRunFacts.gz_runL n j garb m own R ->
    (forall gh a gh', A (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh')) ->
    (forall a d2, SOK A (k + n) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
    dT (fun d => d = d1) (bindD (@ZHooksS.zliftS PState bptr raw_malloc raw_free X garb m) g) Q.
  Proof.
    intros X B n j garb m own R g k d0 d1 Q S1 Hn Hk RUN HA Hg.
    pose proof S1 as (((D1 & O1 & F1) & (Hx & Han & Hy) & Hk0) & (SW1 & _)).
    apply (zliftSOK A n garb m g k d0 d1 (fun _ => True) Q S1 Hn).
    - eapply dT_conseq; [apply zliftS_J; [exact Hn| exact (gzlogD_of_runL n j garb m own R Hn RUN)| exact D1| exact O1| exact SW1|]
                        | intros d E; exact E| intros a d M; split; [exact I| exact M]].
      destruct F1. unfold ARM_TICKS_MAX in *. lia.
    - exact (run_sokA_L A n j garb m own R RUN HA).
    - intros a d2 _ S2. exact (Hg a d2 S2).
  Qed.

   
  Lemma tail_TK_SOK : forall {B} (m : MDP B) k (d0 d2 : DS), SOK A k d0 d2 -> TK m ->
    dT (fun d => d = d2) m (fun _ d => sokA A (zt_sys (d_t d))).
  Proof.
    intros B m k d0 d2 [_ S2] T.
    eapply dT_conseq; [exact (TK_at m d2 T)| intros d E; exact E| intros a d E; rewrite E; exact S2].
  Qed.

   
   
   
  

  Lemma offset_lift_runW : forall garb (g : GzStateS.gzst) own,
    GzRunFacts.gz_runL 0 0 garb
      (fun hk => ZIface.sbind (ZHooksS.gh_lseek hk (GzStateS.gz_fd g) 0 1) (fun o => ZIface.sret (GzqS.gzoffset_m g o)))
      own (fun _ _ => True).
  Proof.
    intros garb g own.
    eapply (GzRunFacts.gz_runL_weaken (0 + 0) (0 + 0) 0 0 garb _ own (fun _ _ => True));
      [lia | lia | intros a k H; exact I |].
    apply (GzRunFacts.gz_runL_bind 0 0 0 0 garb (fun hk => ZHooksS.gh_lseek hk (GzStateS.gz_fd g) 0 1)
             (fun o _ => ZIface.sret (GzqS.gzoffset_m g o)) own (fun _ _ => True)); [lia | |].
    - exact (GzRunFacts.gz_runL_lseek garb _ 0 1 own (fun _ _ => True) (fun _ => I)).
    - intros a kept _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
  Qed.

   
  Hypothesis K53_A : forall (g : GzStateS.gzst) gh a gh', A (ZHooksS.gs_sys gh) ->
    ZIface.sbind (ZHooksS.gh_lseek (ZHooksS.hooksS ZHooksD.G0) (GzStateS.gz_fd g) 0 1)
                 (fun o => ZIface.sret (GzqS.gzoffset_m g o)) gh = Prog.MRet (a, gh') ->
    A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_53_stmt : Prop :=
    keeps_sokA A PSOK (@ArmsGzqS.op_gz_offset PState bptr raw_malloc raw_free ps_so set_so_ps).

  Lemma keeps_sysok_53 : keeps_sysok_53_stmt.
  Proof.
    unfold keeps_sysok_53_stmt. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (SOK_start A d0 D R Hp HA0) as S0.
    unfold ArmsGzqS.op_gz_offset.
    apply (gzq_handle_SOK _ 0 d0 d0 _ S0).
    intros h d2 S2. destruct h as [[[slot n] g]|]; [| exact (retSOK A _ _ d0 d2 S2)].
    destruct (GzqS.gz_valid g).
    - eapply (zliftSOK_L 0 0 ZHooksD.G0 _ [] (fun _ _ => True) _ 0 d0 d2 _ S2 ltac:(lia) ltac:(unfold ARM_TICKS_MAX; lia)
               (offset_lift_runW ZHooksD.G0 g []) (K53_A g)).
      intros r d3 S3. apply (tail_TK_SOK _ _ d0 d3 S3).
      unfold DslZlibDS.znote, DslPrimD.ret. apply TK_bind; [apply TK_note| intros _]. apply TK_ret.
    - apply (tail_TK_SOK _ _ d0 d2 S2).
      unfold DslZlibDS.znote, DslPrimD.ret. apply TK_bind; [apply TK_ret| intros r].
      apply TK_bind; [apply TK_note| intros _]. apply TK_ret.
  Qed.

   
   
   
   
  Hypothesis K56_A : forall (g : GzStateS.gzst) gh a gh', A (ZHooksS.gs_sys gh) ->
    GzqM.gzclearerr_hm (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_56_stmt : Prop :=
    keeps_sokA A PSOK (@ArmsGzqS.op_gz_clearerr PState bptr raw_malloc raw_free ps_so set_so_ps).

  Lemma keeps_sysok_56 : keeps_sysok_56_stmt.
  Proof.
    unfold keeps_sysok_56_stmt. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (SOK_start A d0 D R Hp HA0) as S0.
    unfold ArmsGzqS.op_gz_clearerr.
    apply (gzq_handle_SOKok _ 0 d0 d0 _ S0).
    intros h d2 Vh S2. destruct h as [[[slot n] g]|]; [| exact (retSOK A _ _ d0 d2 S2)].
    destruct (Vh slot n g eq_refl) as (Hn & Hok).
    assert (HA : GzStateS.gz_err g = GzStateS.Z_MEM_ERROR -> GzStateS.gz_msg g = GzStateS.GzNoMsg)
      by (destruct Hok as (_ & _ & _ & X); exact X).
    eapply (zliftSOK_L 0 0 ZHooksD.G0 _ (GzStateS.gz_blks g) _ _ 0 d0 d2 _ S2 ltac:(lia) ltac:(unfold ARM_TICKS_MAX; lia)
              (GzqRun.gzclearerr_run ZHooksD.G0 g (GzStateS.gz_blks g) HA (Permutation_refl _)) (K56_A g)).
    intros g1 d3 S3. apply (tail_TK_SOK _ _ d0 d3 S3).
    unfold ZArmsGen.hstore, DslZlibDS.znote, DslPrimD.ret, DslPrimD.modify.
    apply TK_bind; [apply TK_modify; intros d; destruct d; reflexivity| intros _].
    apply TK_bind; [apply TK_note| intros _]. apply TK_ret.
  Qed.

   
  

   
   
  Hypothesis K55_A : forall (g : GzStateS.gzst) gh a gh', A (ZHooksS.gs_sys gh) ->
    GzqM.gzdirect_hm (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_55_stmt : Prop :=
    GzReadRun.gz_look_runB_stmt ->
    keeps_sokA A PSOK (@ArmsGzqS.op_gz_direct PState bptr raw_malloc raw_free ps_so set_so_ps).

  Lemma keeps_sysok_55 : keeps_sysok_55_stmt.
  Proof.
    unfold keeps_sysok_55_stmt. intros LOOK. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (SOK_start A d0 D R Hp HA0) as S0.
    unfold ArmsGzqS.op_gz_direct.
    apply (gzq_handle_SOKok _ 0 d0 d0 _ S0).
    intros h d2 Vh S2. destruct h as [[[slot n] g]|]; [| exact (retSOK A _ _ d0 d2 S2)].
    destruct (Vh slot n g eq_refl) as (Hn & Hok).
    eapply (zliftSOK_L 4 4 ZHooksD.G0 _ (GzStateS.gz_blks g) _ _ 0 d0 d2 _ S2 ltac:(lia) ltac:(unfold ARM_TICKS_MAX; lia)
              (DinvGzqD.gzdirect_run LOOK g Hok) (K55_A g)).
    intros rg d3 S3. destruct rg as [r g1]. apply (tail_TK_SOK _ _ d0 d3 S3). cbv beta iota zeta.
    unfold ZArmsGen.hstore, DslZlibDS.znote, DslPrimD.ret, DslPrimD.modify.
    apply TK_bind; [apply TK_modify; intros d; destruct d; reflexivity| intros _].
    apply TK_bind; [apply TK_note| intros _]. apply TK_ret.
  Qed.

   
   
   
   
  Lemma zliftSOK_W : forall {X B} n garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS X) (g : X -> MDP B)
      k (d0 d1 : DS) (Q : B -> DS -> Prop),
    SOK A k d0 d1 -> 0 <= n -> k + n <= ARM_TICKS_MAX -> gzlogD n garb m -> gz_wfk garb m ->
    (forall gh a gh', A (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh')) ->
    (forall a d2, SOK A (k + n) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
    dT (fun d => d = d1) (bindD (@ZHooksS.zliftS PState bptr raw_malloc raw_free X garb m) g) Q.
  Proof.
    intros X B n garb m g k d0 d1 Q S1 Hn Hk LOG HW HA Hg.
    pose proof S1 as (((D1 & O1 & F1) & (Hx & Han & Hy) & Hk0) & (SW1 & _)).
    apply (zliftSOK A n garb m g k d0 d1 (fun _ => True) Q S1 Hn).
    - eapply dT_conseq; [apply zliftS_J; [exact Hn| exact LOG| exact D1| exact O1| exact SW1|]
                        | intros d E; exact E| intros a d M; split; [exact I| exact M]].
      destruct F1. unfold ARM_TICKS_MAX in *. lia.
    - exact (run_sokA_W A garb m HW HA).
    - intros a d2 _ S2. exact (Hg a d2 S2).
  Qed.

   
  Lemma msg_free_wfk : forall g, gz_wfk ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g).
  Proof.
    intros g. unfold GzErrorS.gz_msg_free_h.
    destruct (GzStateS.gz_msg_freed g) as [b|]; [apply gz_wfk_free| apply gz_wfk_ret].
  Qed.

  Lemma rewind_wfk : forall g, gz_wfk ZHooksD.G0 (fun hk => GzSeekM.gzrewind_m hk g).
  Proof.
    intros g. unfold GzSeekM.gzrewind_m. destruct (GzSeekM.gzrewind_ok g); [| apply gz_wfk_ret].
    apply gz_wfk_bind; [apply gz_wfk_lseek|]. intros r. cbv beta.
    destruct (r =? -1); [apply gz_wfk_ret|].
    apply gz_wfk_bind; [apply msg_free_wfk|]. intros _. apply gz_wfk_ret.
  Qed.

  Lemma seek_wfk : forall g off wh, gz_wfk ZHooksD.G0 (fun hk => GzSeekM.gzseek_m hk g off wh).
  Proof.
    intros g off wh. unfold GzSeekM.gzseek_m, GzSeekM.gzseek64_m.
    destruct (GzSeekM.gzseek64_plan g off wh) as [|disp pos|pos|pos].
    - apply gz_wfk_ret.
    - apply gz_wfk_bind; [apply gz_wfk_lseek|]. intros r. cbv beta.
      destruct (r =? -1); [apply gz_wfk_ret|].
      apply gz_wfk_bind; [apply msg_free_wfk|]. intros _. apply gz_wfk_ret.
    - apply gz_wfk_bind; [apply rewind_wfk|]. intros [rr g1]. cbv beta iota.
      destruct (rr =? -1); apply gz_wfk_ret.
    - apply gz_wfk_ret.
  Qed.

   
  Lemma TK_refile_note : forall slot g1 n line (r : Z),
    TK (bindD (ZArmsGen.hstore (St:=PState) (ptr:=bptr) slot K_GZ (ZO_gz g1) n)
          (fun _ => bindD (DslZlibDS.znote (ptr:=bptr) ps_so set_so_ps line) (fun _ => retD r))).
  Proof.
    intros slot g1 n line r. unfold ZArmsGen.hstore, DslZlibDS.znote, DslPrimD.modify.
    apply TK_bind; [apply TK_modify; intros d; destruct d; reflexivity| intros _].
    apply TK_bind; [apply TK_note| intros _]. apply TK_ret.
  Qed.

   
  Hypothesis K49_A : forall (g : GzStateS.gzst) fl gh a gh', A (ZHooksS.gs_sys gh) ->
    GzFlushM.gzflush_m (ZHooksS.hooksS ZHooksD.G0) g fl gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_49_stmt : Prop :=
    GzWriteRun.gz_comp_run_L_stmt -> GzWriteRun.gz_zero_run_fine_stmt ->
    keeps_sokA A PSOK (ArmsGz4951S.op_gz_flush raw_malloc raw_free ps_so set_so_ps).

  Lemma keeps_sysok_49 : keeps_sysok_49_stmt.
  Proof.
    unfold keeps_sysok_49_stmt. intros COMP ZERO. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (SOK_start A d0 D R Hp HA0) as S0.
    unfold ArmsGz4951S.op_gz_flush.
    eapply (stepSOK A _ _ 0 0 d0 d0 _ _ S0 ltac:(lia) (hgetok_J K_GZ) (TK_hget _)). intros w d1 Vw S1.
    eapply (stepSOK A _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) (choice_J 9) (TK_choice _)). intros c d2 _ S2. cbv zeta.
    destruct w as [[slot e]|]; [| exact (retSOK A _ _ d0 d2 S2)].
    destruct (Vw slot e eq_refl) as [Hne [_ Hgz]].
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ep; try exact (retSOK A _ _ d0 d2 S2).
    assert (HW : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g).
    { intros HM. destruct (Hgz g eq_refl) as (_ & [[HR _]|[_ HWk]] & _ & _); [| exact HWk].
      exfalso. rewrite HM in HR. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in HR. lia. }
    eapply (zliftSOK_L 16 16 ZHooksD.G0 _ (GzStateS.gz_blks g) (fun _ _ => True) _ _ d0 d2 _ S2 ltac:(lia)
              ltac:(unfold ARM_TICKS_MAX; lia) (DinvGz4951S.run_flushL COMP ZERO g _ HW) (K49_A g _)).
    intros [r g'] d3 S3. apply (tail_TK_SOK _ _ d0 d3 S3). cbv beta iota zeta. apply TK_refile_note.
  Qed.

   
  Hypothesis K50_A : forall (g : GzStateS.gzst) off wh gh a gh', A (ZHooksS.gs_sys gh) ->
    GzSeekM.gzseek_m (ZHooksS.hooksS ZHooksD.G0) g off wh gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_50_stmt : Prop :=
    keeps_sokA A PSOK (ArmsGz4951S.op_gz_seek raw_malloc raw_free ps_so set_so_ps).

  Lemma keeps_sysok_50 : keeps_sysok_50_stmt.
  Proof.
    unfold keeps_sysok_50_stmt. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (SOK_start A d0 D R Hp HA0) as S0.
    unfold ArmsGz4951S.op_gz_seek.
    eapply (stepSOK A _ _ 0 0 d0 d0 _ _ S0 ltac:(lia) (hget_J K_GZ) (TK_hget _)). intros w d1 _ S1.
    eapply (stepSOK A _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) (choice_J 4) (TK_choice _)). intros wh d2 _ S2.
    eapply (stepSOK A _ _ 0 _ d0 d2 _ _ S2 ltac:(lia) (choice_J 6) (TK_choice _)). intros offsel d3 _ S3.
    eapply (stepSOK A _ _ 0 _ d0 d3 _ _ S3 ltac:(lia) u16_J TK_u16). intros mag d4 _ S4. cbv zeta.
    destruct w as [[slot e]|]; [| exact (retSOK A _ _ d0 d4 S4)].
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|]; try exact (retSOK A _ _ d0 d4 S4).
    eapply (zliftSOK_W 0 ZHooksD.G0 _ _ _ d0 d4 _ S4 ltac:(lia) ltac:(unfold ARM_TICKS_MAX; lia)
              (DinvGz4951S.gzlogD_of_runF _ (DinvGz4951S.run_seekF _ _ _)) (seek_wfk _ _ _) (K50_A _ _ _)).
    intros [r g'] d5 S5. apply (tail_TK_SOK _ _ d0 d5 S5). cbv beta iota zeta. apply TK_refile_note.
  Qed.

   
  Hypothesis K51_A : forall (g : GzStateS.gzst) gh a gh', A (ZHooksS.gs_sys gh) ->
    GzSeekM.gzrewind_m (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_51_stmt : Prop :=
    keeps_sokA A PSOK (ArmsGz4951S.op_gz_rewind raw_malloc raw_free ps_so set_so_ps).

  Lemma keeps_sysok_51 : keeps_sysok_51_stmt.
  Proof.
    unfold keeps_sysok_51_stmt. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (SOK_start A d0 D R Hp HA0) as S0.
    unfold ArmsGz4951S.op_gz_rewind.
    eapply (stepSOK A _ _ 0 0 d0 d0 _ _ S0 ltac:(lia) (hget_J K_GZ) (TK_hget _)). intros w d1 _ S1.
    destruct w as [[slot e]|]; [| exact (retSOK A _ _ d0 d1 S1)].
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|]; try exact (retSOK A _ _ d0 d1 S1).
    eapply (zliftSOK_W 0 ZHooksD.G0 _ _ _ d0 d1 _ S1 ltac:(lia) ltac:(unfold ARM_TICKS_MAX; lia)
              (DinvGz4951S.gzlogD_of_runF _ (DinvGz4951S.run_rewindF _)) (rewind_wfk _) (K51_A _)).
    intros [r g'] d2 S2. apply (tail_TK_SOK _ _ d0 d2 S2). cbv beta iota zeta. apply TK_refile_note.
  Qed.

   
   
   
   
  Hypothesis K58_A : forall g gh a gh', GzCloseRunS.gzclose_ok g -> A (ZHooksS.gs_sys gh) ->
    GzCloseM.gzclose_m (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  

  Lemma gzc_call_sokA : forall v (d1 : DS) g, GzCloseRunS.gzclose_ok g -> sokA A (zt_sys (d_t d1)) ->
    dT (fun d => d = d1) (GzCloseArmS.gzc_call raw_malloc raw_free v g) (fun _ d => sokA A (zt_sys (d_t d))).
  Proof.
    intros v d1 g Hok S1.
    assert (RUN : forall gh a gh', ZHooksS.gs_log gh = [] -> sokA A (ZHooksS.gs_sys gh) ->
                    GzCloseM.gzclose_m (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet (a, gh') -> sokA A (ZHooksS.gs_sys gh')).
    { apply (run_sokA_S A _ _ _ _ _ _
               (GzCloseEndP.gzclose_run_3 GzCompRunPf.gz_comp_run_L GzCompRunPf.gz_comp_run_bufs GzCompRunPf.gz_zero_run_fine g Hok)).
      intros gh a gh' A0 E. exact (K58_A g gh a gh' Hok A0 E). }
    assert (L : dT (fun d => d = d1) (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g))
                  (fun _ d => sokA A (zt_sys (d_t d)))) by exact (zliftS_sokA A ZHooksD.G0 _ d1 RUN S1).
    unfold GzCloseArmS.gzc_call.
    destruct (v =? 0)%N; [exact L|].
    unfold GzCloseM.gzclose_m in L.
    destruct (v =? 1)%N.
    - destruct (Z.eqb_spec (GzStateS.gz_mode g) GzStateS.GZ_READ) as [MR|MR].
      + first [exact L | (rewrite MR in L; exact L)].
      + apply dT_ret. intros d ->. exact S1.
    - destruct (Z.eqb_spec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [MW|MW].
      + first [exact L | (rewrite MW in L; exact L)].
      + apply dT_ret. intros d ->. exact S1.
  Qed.

  Definition keeps_sysok_58_stmt : Prop :=
    GzCloseRunNoWf.gzclose_run_nowf_stmt ->
    keeps_sokA A PSOK (GzCloseArmS.op_gz_close raw_malloc raw_free ps_so set_so_ps).

  Lemma keeps_sysok_58 : keeps_sysok_58_stmt.
  Proof.
    unfold keeps_sysok_58_stmt. intros RUN. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (SOK_start A d0 D R Hp HA0) as S0.
    unfold GzCloseArmS.op_gz_close.
    eapply (stepSOK A _ _ 0 _ d0 d0 _ _ S0 ltac:(lia) DinvKeep58.hget_gz_J (TK_hget _)). intros w d2 Vw S2.
    eapply (stepSOK A _ _ 0 _ d0 d2 _ _ S2 ltac:(lia) (choice_J 3) (TK_choice _)). intros v d3 _ S3.
    destruct w as [[slot e]|]; [| exact (retSOK A _ _ d0 d3 S3)].
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ep; try exact (retSOK A _ _ d0 d3 S3).
    cbv zeta.
    pose proof S3 as (((D3 & O3 & F3) & (Hx3 & Han3 & Hy3) & Hk3) & SA3).
    assert (R3 : d_alloc_n d3 + GZCLOSE_TICKS_S < 2^31) by (destruct F3; unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia).
    pose proof (Vw slot e g eq_refl Ep) as Hok.
    eapply (stepSOK_gen A _ _ GZCLOSE_TICKS_S _ d0 d3 (fun _ => True) _ S3 ltac:(unfold GZCLOSE_TICKS_S; lia)
              (DinvKeep58.gzc_call_J RUN v d3 g D3 O3 Hok R3) (gzc_call_sokA v d3 g Hok SA3)).
    intros r d4 _ S4. apply (tail_TK_SOK _ _ d0 d4 S4).
    unfold DslPrimD.ret, DslZlibDS.znote.
    apply TK_bind.
    - destruct (GzCloseArmS.gzc_closes v (h_n e)); [| apply TK_ret].
      unfold DslPrimD.modify. apply TK_modify. intros d. destruct d. reflexivity.
    - intros _. apply TK_bind; [apply TK_tget| intros t]. apply TK_bind; [apply TK_note| intros _]. apply TK_ret.
  Qed.

   
   
   
   
  Lemma zliftSOK_S : forall {X B} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS X) own R (g : X -> MDP B)
      k (d0 d1 : DS) (Q : B -> DS -> Prop),
    SOK A k d0 d1 -> 0 <= n -> k + n <= ARM_TICKS_MAX -> gzlogD n garb m -> GzRunS.gz_runS n j garb m own R ->
    (forall gh a gh', A (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh')) ->
    (forall a d2, SOK A (k + n) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
    dT (fun d => d = d1) (bindD (@ZHooksS.zliftS PState bptr raw_malloc raw_free X garb m) g) Q.
  Proof.
    intros X B n j garb m own R g k d0 d1 Q S1 Hn Hk LOG RUN HA Hg.
    pose proof S1 as (((D1 & O1 & F1) & (Hx & Han & Hy) & Hk0) & (SW1 & _)).
    apply (zliftSOK A n garb m g k d0 d1 (fun _ => True) Q S1 Hn).
    - eapply dT_conseq; [apply zliftS_J; [exact Hn| exact LOG| exact D1| exact O1| exact SW1|]
                        | intros d E; exact E| intros a d M; split; [exact I| exact M]].
      destruct F1. unfold ARM_TICKS_MAX in *. lia.
    - exact (run_sokA_S A n j garb m own R RUN HA).
    - intros a d2 _ S2. exact (Hg a d2 S2).
  Qed.

  Lemma TK_cstr : forall cap, TK (dsl_cstr (T:=zt) (H:=zobj) raw_malloc Lz cap).
  Proof. intros cap. unfold dsl_cstr. apply TK_bind; [apply TK_take| intros p; apply TK_dup]. Qed.

   
  Hypothesis K47_A : forall (g : GzStateS.gzst) addr cs gh a gh', A (ZHooksS.gs_sys gh) ->
    GzPut_m.gzputs_m (ZHooksS.hooksS ZHooksD.G0) g addr cs gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_47_stmt : Prop :=
    GzPutRun.gzputs_run_stmt ->
    keeps_sokA A PSOK (@GzPutArmsS.op_gz_puts PState bptr raw_malloc raw_free ps_so set_so_ps).

  Lemma keeps_sysok_47 : keeps_sysok_47_stmt.
  Proof.
    unfold keeps_sysok_47_stmt. intros HRUN. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (SOK_start A d0 D R Hp HA0) as S0.
    unfold GzPutArmsS.op_gz_puts, GzPutArmsS.gz_of.
    eapply (stepSOK A _ _ 0 0 d0 d0 _ _ S0 ltac:(lia) (hgetok_J K_GZ) (TK_hget K_GZ)). intros w d1 Hw S1.
    eapply (stepSOK A _ _ 0 (0 + 0) d0 d1 _ _ S1 ltac:(lia) (GzPutDinvS.cstr_bytes_J 4096) (TK_cstr 4096)). intros so d2 Hso S2.
    destruct w as [[slot e]|]; cbv beta iota; [| destruct so; exact (retSOK A _ _ d0 d2 S2)].
    destruct (Hw slot e eq_refl) as (HN & _ & HOK).
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:HP; cbv beta iota; try (destruct so; exact (retSOK A _ _ d0 d2 S2)).
    destruct so as [cs|]; cbv beta iota; [| exact (retSOK A _ _ d0 d2 S2)].
    pose proof (HRUN g GzPutArmsS.GZ_ADDR_ANY (GzPutArmsS.cstr_before_nul cs) (GzPutDinvS.wok_of_ok g (HOK g eq_refl))
                  (GzPutDinvS.cstr_bytes cs (Hso cs eq_refl))) as RUN.
    eapply (zliftSOK_S 8 _ ZHooksD.G0 _ _ _ _ _ d0 d2 _ S2 ltac:(lia) ltac:(unfold ARM_TICKS_MAX; lia)
              (gzlogD_of_events 8 ZHooksD.G0 _ _ _ ltac:(lia) (gzrunE_of_runS _ _ _ _ _ _ RUN)) RUN (K47_A g _ _)).
    intros [r g'] d3 S3. apply (tail_TK_SOK _ _ d0 d3 S3). cbv beta iota.
    change (@GzPutArmsS.gz_hstore PState bptr slot K_GZ (ZO_gz g') (h_n e))
      with (@ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g') (h_n e)).
    apply TK_refile_note.
  Qed.

   
  

   
  Hypothesis K48_A : forall (g : GzStateS.gzst) fmt args gh a gh', A (ZHooksS.gs_sys gh) ->
    GzPrintf_m.gzprintf_x (ZHooksS.hooksS ZHooksD.G0) g fmt args gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_48_stmt : Prop :=
    GzPrintfRun.gzprintf_run_stmt ->
    keeps_sokA A PSOK (@GzPrintfArmS.op_gz_printf PState bptr raw_malloc raw_free ps_so set_so_ps).

  Lemma keeps_sysok_48 : keeps_sysok_48_stmt.
  Proof.
    unfold keeps_sysok_48_stmt. intros HRUN. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D & R & Hp) & HA0).
    pose proof (SOK_start A d0 D R Hp HA0) as S0.
    unfold GzPrintfArmS.op_gz_printf.
    eapply (stepSOK A _ _ 0 0 d0 d0 _ _ S0 ltac:(lia) (hgetok_J K_GZ) (TK_hget K_GZ)). intros w d1 Hw S1.
    eapply (stepSOK A _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) (choice_J 9) (TK_choice _)). intros fmt d2 _ S2.
    eapply (stepSOK A _ _ 0 _ d0 d2 _ _ S2 ltac:(lia) u32_J (TK_of_KB _ KB_u32)). intros a d3 _ S3.
    eapply (stepSOK A _ _ 0 _ d0 d3 _ _ S3 ltac:(lia) (GzPutDinvS.cstr_bytes_J 255) (TK_cstr 255)). intros so d4 Hso S4.
    eapply (stepSOK A _ _ 0 _ d0 d4 _ _ S4 ltac:(lia) u16_J TK_u16). intros wv d5 _ S5.
    unfold GzPrintfArmS.gz_of.
    destruct w as [[slot e]|]; cbv beta iota; [| destruct so; exact (retSOK A _ _ d0 d5 S5)].
    destruct (Hw slot e eq_refl) as (HN & _ & HOK).
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:HP; cbv beta iota; try (destruct so; exact (retSOK A _ _ d0 d5 S5)).
    destruct so as [cs|]; cbv beta iota zeta; [| exact (retSOK A _ _ d0 d5 S5)].
    pose proof (HRUN g fmt a (GzPutArmsS.cstr_before_nul cs)
                  (if GzPrintfArmS.ASTR_MAX <? wv then GzPrintfArmS.ASTR_MAX else wv)
                  (GzPutDinvS.wok_of_ok g (HOK g eq_refl)) (GzPutDinvS.cstr_bytes cs (Hso cs eq_refl))) as RUN.
    eapply (zliftSOK_S 16 _ ZHooksD.G0 _ _ _ _ _ d0 d5 _ S5 ltac:(lia) ltac:(unfold ARM_TICKS_MAX; lia)
              (gzlogD_of_events 16 ZHooksD.G0 _ _ _ ltac:(lia) (gzrunE_of_runS _ _ _ _ _ _ RUN)) RUN (K48_A g _ _)).
    intros [r g'] d6 S6. apply (tail_TK_SOK _ _ d0 d6 S6). cbv beta iota.
    change (@GzPrintfArmS.gz_hstore PState bptr slot K_GZ (ZO_gz g') (h_n e))
      with (@ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g') (h_n e)).
    apply TK_refile_note.
  Qed.

   
  

   
  Theorem keeps_sysok_47_58 :
    GzPutRun.gzputs_run_stmt -> GzPrintfRun.gzprintf_run_stmt -> GzWriteRun.gz_comp_run_L_stmt -> GzWriteRun.gz_zero_run_fine_stmt ->
    GzReadRun.gz_look_runB_stmt -> GzCloseRunNoWf.gzclose_run_nowf_stmt ->
    forall sc k, (47 <= k <= 58)%N -> keeps_sokA A PSOK (ZArmsGenS48.z_stepS_fin sc k).
  Proof.
    intros PUTS PRINTF COMP ZERO LOOK CLOSE sc k Hk.
    pose proof (keeps_sysok_48 PRINTF) as H48.
    assert (E : k = 47%N \/ k = 48%N \/ k = 49%N \/ k = 50%N \/ k = 51%N \/ k = 52%N \/ k = 53%N \/ k = 54%N \/ k = 55%N
                \/ k = 56%N \/ k = 57%N \/ k = 58%N) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]].
    - exact (keeps_sysok_47 PUTS).
    - exact H48.
    - exact (keeps_sysok_49 COMP ZERO).
    - exact keeps_sysok_50.
    - exact keeps_sysok_51.
    - exact keeps_sysok_52.
    - exact keeps_sysok_53.
    - exact keeps_sysok_54.
    - exact (keeps_sysok_55 LOOK).
    - exact keeps_sysok_56.
    - exact keeps_sysok_57.
    - exact (keeps_sysok_58 CLOSE).
  Qed.
End GzB.
