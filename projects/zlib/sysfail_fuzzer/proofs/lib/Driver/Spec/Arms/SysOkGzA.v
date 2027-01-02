(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBufferS GzCloseRunS GzCloseM ZHooksS GzOpenM GzDopenM GzOpenRunNoWf
     GzDopenRun GzPathS GzSetparamsRun GzSetparamsM GzErrorS StrError GzRunS GzWriteRun GzWrite_m GzPutRun GzPut_m
     GzRunFacts GzRdOpsM GzReadFuel GzReadM GzGetsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS GzOpenArmS GzCfgDinv37S GzCfgDinv38S GzWriteArmS
     GzPutArmsS GzWriteDinvS GzPutDinvS GzRdArmsS GzGetsArmS GzRdDinvS GzGetsDinv43S GzReadArmS GzRdRun39 GzReadDinv39S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGenS48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeep35 DinvKeepZ DinvKeepS DinvKeepH ZArmsGen.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require Import SysWfSysS SysOkGzKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
 
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation fuelS := GzReadM.GZ_RD_FUEL.
#[local] Abbreviation LK := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
#[local] Abbreviation DC := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).

 
Ltac tk_tail :=
  repeat first
    [ apply TK_ret
    | apply TK_note
    | (apply TK_bind; [| intros ?])
    | (apply TK_modify; let dd := fresh "dd" in intros dd; destruct dd; reflexivity)
    | progress unfold ZArmsGen.hstore, DslPrimD.modify, DslPrimD.ret, DslZlibDS.znote, DslZlibDS.zreport,
        DslPrimD.dsl_report
    | (lazymatch goal with |- TK (if ?b then _ else _) => destruct b end)
    | (lazymatch goal with |- TK (match ?x with _ => _ end) => destruct x end) ].

 
 
 
Lemma gz_fd_flags_wfk : forall garb gm fd, gz_wfk garb (fun hk => GzOpenM.gz_fd_flags hk gm fd).
Proof.
  intros garb gm fd. unfold GzOpenM.gz_fd_flags.
  apply gz_wfk_bind.
  - destruct (gm_nonblock gm); cbv beta iota; [| apply gz_wfk_ret].
    apply gz_wfk_bind; [apply gz_wfk_fcntl| intros r]. apply gz_wfk_bind; [apply gz_wfk_fcntl| intros r']. apply gz_wfk_ret.
  - intros u. destruct (gm_cloexec gm); cbv beta iota; [| apply gz_wfk_ret].
    apply gz_wfk_bind; [apply gz_wfk_fcntl| intros r]. apply gz_wfk_bind; [apply gz_wfk_fcntl| intros r']. apply gz_wfk_ret.
Qed.

Lemma gz_open_tail_wfk : forall garb self pblk path gm fd,
  gz_wfk garb (fun hk => GzOpenM.gz_open_tail hk self pblk path gm fd).
Proof.
  intros garb self pblk path gm fd. unfold GzOpenM.gz_open_tail.
  lazymatch goal with |- context [if ?c then _ else _] => destruct c end; cbv beta iota.
  { apply gz_wfk_bind; [apply gz_wfk_lseek| intros r]. apply gz_wfk_ret. }
  lazymatch goal with |- context [if ?c then _ else _] => destruct c end; cbv beta iota.
  { apply gz_wfk_bind; [apply gz_wfk_lseek| intros st]. apply gz_wfk_ret. }
  apply gz_wfk_ret.
Qed.

Lemma gz_open_m_wfk : forall garb path fd mode, gz_wfk garb (fun hk => GzOpenM.gz_open_m hk path fd mode).
Proof.
  intros garb path fd mode. unfold GzOpenM.gz_open_m.
  apply gz_wfk_bind; [apply gz_wfk_malloc| intros r].
  destruct r as [[self x]|]; cbv beta iota; [| apply gz_wfk_ret].
  destruct (gz_mode_of mode) as [gm|]; cbv beta iota.
  2: { apply gz_wfk_bind; [apply gz_wfk_free| intros u]. apply gz_wfk_ret. }
  apply gz_wfk_bind; [apply gz_wfk_malloc| intros r2].
  destruct r2 as [[pblk y]|]; cbv beta iota.
  2: { apply gz_wfk_bind; [apply gz_wfk_free| intros u]. apply gz_wfk_ret. }
  destruct (fd =? -1); cbv beta iota.
  - apply gz_wfk_bind; [apply gz_wfk_open| intros fd'].
    destruct (fd' =? -1); cbv beta iota.
    + apply gz_wfk_bind; [apply gz_wfk_free| intros u]. apply gz_wfk_bind; [apply gz_wfk_free| intros u']. apply gz_wfk_ret.
    + apply gz_open_tail_wfk.
  - apply gz_wfk_bind; [apply gz_fd_flags_wfk| intros u]. apply gz_open_tail_wfk.
Qed.

Lemma gzopen_m_wfk : forall garb path mode, gz_wfk garb (fun hk => GzOpenM.gzopen_m hk path mode).
Proof. intros garb path mode. exact (gz_open_m_wfk garb path (-1) mode). Qed.

Lemma gzdopen_m_wfk : forall garb fd mode, gz_wfk garb (fun hk => GzDopenM.gzdopen_m hk fd mode).
Proof.
  intros garb fd mode. unfold GzDopenM.gzdopen_m.
  destruct (fd <? 0); cbv beta iota; [apply gz_wfk_ret|].
  apply gz_wfk_bind; [apply gz_wfk_malloc| intros r].
  destruct r as [[pb x]|]; cbv beta iota; [| apply gz_wfk_ret].
  apply gz_wfk_bind; [apply gz_open_m_wfk| intros g].
  apply gz_wfk_bind; [apply gz_wfk_free| intros u]. apply gz_wfk_ret.
Qed.

 
Lemma TK_hstore : forall slot kind p n, TK (@ZArmsGen.hstore PState bptr slot kind p n).
Proof. intros slot kind p n. unfold ZArmsGen.hstore, DslPrimD.modify. apply TK_modify. intros dd. destruct dd. reflexivity. Qed.

 
 
 
Lemma TK_extrasD : forall k, TK (gz_extrasD (St:=PState) (ptr:=bptr) k).
Proof.
  induction k as [|k IH]; cbn [gz_extrasD]; unfold DslPrimD.ret; [apply TK_ret|].
  apply TK_bind; [apply TK_choice| intros c]. apply TK_bind; [exact IH| intros t]. apply TK_ret.
Qed.

Lemma TK_modeD : TK (gz_modeD (St:=PState) (ptr:=bptr)).
Proof.
  unfold gz_modeD, DslPrimD.ret.
  apply TK_bind; [apply TK_choice| intros b]. apply TK_bind; [apply TK_choice| intros nx].
  apply TK_bind; [apply TK_extrasD| intros xs]. cbv zeta. apply TK_ret.
Qed.

Section GzA.
  Variable A : SysState.sysS -> Prop.

  #[local] Abbreviation PSOK := (fun d : DS => (dinv d /\ arm_room d /\ DPRE d) /\ A (zt_sys (d_t d))).

   
  Hypothesis KGZ_A : forall g gh a gh', GzCloseRunS.gzclose_ok g -> A (ZHooksS.gs_sys gh) ->
    GzCloseM.gzclose_m (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K35_A : forall path mode gh a gh', A (ZHooksS.gs_sys gh) ->
    GzOpenM.gzopen_m (ZHooksS.hooksS ZHooksD.G0) path mode gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K36_A : forall fd mode gh a gh', A (ZHooksS.gs_sys gh) ->
    GzDopenM.gzdopen_m (ZHooksS.hooksS ZHooksD.G0) fd mode gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K38_A : forall g level strategy, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzSetparamsM.gzsetparams_m (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0))
      StrError.strerror_m g level strategy gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K39_A : forall g len, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzReadM.gzread_m strerr (@GzErrorS.gz_error_h) LK DC (ZHooksS.hooksS ZHooksD.G0) fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g gh
      = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K40_A : forall g size nitems, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzRdOpsM.gzfread_m strerr (@GzErrorS.gz_error_h) LK DC (ZHooksS.hooksS ZHooksD.G0) fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS size nitems g gh
      = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K41_A : forall g, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzRdOpsM.gzgetc_m strerr (@GzErrorS.gz_error_h) LK DC (ZHooksS.hooksS ZHooksD.G0) fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g gh
      = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K42_A : forall g c, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzRdOpsM.gzungetc_m strerr (@GzErrorS.gz_error_h) LK DC (ZHooksS.hooksS ZHooksD.G0) (GzRdSFuel.GZ_RD_SFUEL g) fuelS c g gh
      = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K43_A : forall g len, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzGetsM.gzgets_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr fuelS)
      (ZHooksS.hooksS ZHooksD.G0) (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K44_A : forall g addr src len, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzWrite_m.gzwrite_m (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0)) StrError.strerror_m
      g addr src len gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K45_A : forall g addr src size nitems, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzPut_m.gzfwrite_m (ZHooksS.hooksS ZHooksD.G0) g addr src size nitems gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K46_A : forall g addr c, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzPut_m.gzputc_m (ZHooksS.hooksS ZHooksD.G0) g addr c gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

   
   
   
  Definition keeps_sysok_35_stmt : Prop :=
    keeps_sokA A PSOK (GzOpenArmS.op_gz_open raw_malloc raw_free ps_so set_so_ps).

  Lemma keeps_sysok_35 : keeps_sysok_35_stmt.
  Proof.
    unfold keeps_sysok_35_stmt. apply keeps_sokA_of_dT. apply dT_at. intros d ((Hd & Hr & Hp) & HA).
    pose proof (SOK_start A d Hd Hr Hp HA) as S0.
    unfold GzOpenArmS.op_gz_open.
    eapply (stepSOK A _ _ 0 0 d d _ _ S0 ltac:(lia) DinvKeep35.cstr255_J (TK_of_KB _ (DinvKeepZ.KB_cstr 255))).
    intros pc d2 Vc S2.
    destruct pc as [l|]; [| exact (retSOK A _ _ d d2 S2)].
    cbv beta iota zeta.
    eapply (stepSOK A _ _ 0 _ d d2 _ _ S2 ltac:(lia) DinvKeep35.gz_modeD_J TK_modeD). intros [mode rw] d3 Vm S3. cbv beta iota.
    pose proof S3 as (((D3 & O3 & F3) & (_ & Han & _) & Hk3) & _).
    assert (R3 : d_alloc_n d3 + GzOpenRunNoWf.GZOPEN_TICKS < 2^31)
      by (destruct F3; unfold GzOpenRunNoWf.GZOPEN_TICKS, ARM_TICKS_MAX in *; lia).
    assert (HL : Z.of_nat (length (firstn (DeflateApi2.zstrlen l) l)) <= GzPathS.GZ_PATH_MAX)
      by (rewrite length_firstn; specialize (Vc l eq_refl); unfold GzPathS.GZ_PATH_MAX; lia).
    eapply (zliftSOK A GzOpenRunNoWf.GZOPEN_TICKS _ _ _ _ d d3 _ _ S3 ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS; lia)
              (DinvKeep35.gzopen_lift_J d3 _ mode D3 O3 HL R3)
              (run_sokA_W A _ _ (gzopen_m_wfk _ _ _) (K35_A _ _))).
    intros r d4 _ S4.
    pose proof S4 as (((D4 & O4 & _) & _ & _) & _).
    eapply (stepSOK_at A _ _ 0 _ d d4 (fun t => t = d_t d4) _ S4 ltac:(lia) (tget_J d4 D4 O4) TK_tget). intros t d5 _ S5.
    unfold DslZlibDS.znote.
    eapply (noteSOK A _ _ _ d d5 _ S5 ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS, ARM_TICKS_MAX; lia)). intros d6 S6.
    destruct r as [g|]; [| exact (retSOK A _ _ d d6 S6)].
    pose proof S6 as (((D6 & O6 & _) & _ & _) & S6').
    eapply (hput_lastSOK A KGZ_A K_GZ (Some (ZO_gz g)) _ _ d6 _ D6 O6 S6').
    intros slot d7 S7. apply dT_ret. intros d' ->. exact S7.
  Qed.

   
   
   
  Definition keeps_sysok_36_stmt : Prop :=
    keeps_sokA A PSOK (GzCfgArmsS.op_gz_dopen (St:=PState) (ptr:=bptr) raw_malloc raw_free ps_so set_so_ps).

  Lemma keeps_sysok_36 : keeps_sysok_36_stmt.
  Proof.
    unfold keeps_sysok_36_stmt. apply keeps_sokA_of_dT. apply dT_at. intros d ((Hd & Hr & Hp) & HA).
    pose proof (SOK_start A d Hd Hr Hp HA) as S0.
    unfold GzCfgArmsS.op_gz_dopen.
    eapply (stepSOK A _ _ 0 _ d d _ _ S0 ltac:(lia) (choice_J 4) (TK_choice 4)). intros src d2 _ S2.
    match goal with |- dT _ (bindD ?P ?K) _ =>
      eapply (stepSOK A P K 0 _ d d2 (fun _ => True) _ S2 ltac:(lia)) end.
    { destruct (src =? 0)%N; [| destruct (src =? 1)%N; [| destruct (src =? 2)%N]]; cbv beta iota zeta.
      - eapply JAt_bind0; [eapply JAt_conseq; [exact (hget_J K_FD)| lia| intros; exact I]|]. intros w _. apply JAt_ret. exact I.
      - eapply JAt_bind0; [eapply JAt_conseq; [exact (choice_J 16)| lia| intros; exact I]|]. intros c _. apply JAt_ret. exact I.
      - apply JAt_ret. exact I.
      - eapply JAt_bind0; [eapply JAt_conseq; [exact (choice_J _)| lia| intros; exact I]|]. intros c _. apply JAt_ret. exact I. }
    { destruct (src =? 0)%N; [| destruct (src =? 1)%N; [| destruct (src =? 2)%N]]; cbv beta iota zeta.
      - apply TK_bind; [apply TK_hget| intros w]. apply TK_ret.
      - apply TK_bind; [apply TK_choice| intros c]. apply TK_ret.
      - apply TK_ret.
      - apply TK_bind; [apply TK_choice| intros c]. apply TK_ret. }
    intros fdo d3 _ S3.
    destruct fdo as [fd|]; [| exact (retSOK A _ _ d d3 S3)]. cbv beta iota.
    eapply (stepSOK A _ _ 0 _ d d3 _ _ S3 ltac:(lia) DinvKeep35.gz_modeD_J TK_modeD). intros [mode rw] d4 Vm S4. cbv beta iota.
    pose proof S4 as (((D4 & O4 & F4) & (_ & Han & _) & Hk4) & _).
    assert (R4 : d_alloc_n d4 + GzDopenRun.GZDOPEN_TICKS < 2^31)
      by (destruct F4; unfold GzDopenRun.GZDOPEN_TICKS, ARM_TICKS_MAX in *; lia).
    eapply (zliftSOK A GzDopenRun.GZDOPEN_TICKS _ _ _ _ d d4 _ _ S4 ltac:(unfold GzDopenRun.GZDOPEN_TICKS; lia)
              (DinvKeep35.zliftS_val_J GzDopenRun.GZDOPEN_TICKS _ _ _ _ d4 ltac:(unfold GzDopenRun.GZDOPEN_TICKS; lia)
                 (GzDopenRun.gzdopen_run ZHooksD.G0 fd mode) D4 O4 R4)
              (run_sokA_W A _ _ (gzdopen_m_wfk _ _ _) (K36_A _ _))).
    intros r d5 _ S5.
    unfold DslZlibDS.znote.
    eapply (noteSOK A _ _ _ d d5 _ S5 ltac:(unfold GzDopenRun.GZDOPEN_TICKS, ARM_TICKS_MAX; lia)). intros d6 S6.
    destruct r as [g|]; [| exact (retSOK A _ _ d d6 S6)].
    pose proof S6 as (((D6 & O6 & _) & _ & _) & S6').
    eapply (hput_lastSOK A KGZ_A K_GZ (Some (ZO_gz g)) _ _ d6 _ D6 O6 S6').
    intros slot d7 S7. apply dT_ret. intros d' ->. exact S7.
  Qed.

   
   
   
  Lemma TK_37 : TK (GzCfgArmsS.op_gz_buffer (St:=PState) (ptr:=bptr) ps_so set_so_ps).
  Proof.
    unfold GzCfgArmsS.op_gz_buffer, DslPrimD.ret, DslPrimD.modify, DslZlibDS.znote.
    apply TK_bind; [apply TK_hget| intros w].
    apply TK_bind; [apply TK_choice| intros sel].
    destruct w as [[slot e]|]; [| apply TK_ret].
    destruct (h_p e) as [o|]; [| apply TK_ret].
    destruct o; try apply TK_ret.
    cbv zeta. destruct (GzBufferS.gzbuffer_m _ _) as [r g'].
    apply TK_bind; [apply TK_modify; intros d; destruct d; reflexivity| intros _].
    apply TK_bind; [apply TK_note| intros _]. apply TK_ret.
  Qed.

  Definition keeps_sysok_37_stmt : Prop :=
    keeps_sokA A PSOK (GzCfgArmsS.op_gz_buffer (St:=PState) (ptr:=bptr) ps_so set_so_ps).

  Lemma keeps_sysok_37 : keeps_sysok_37_stmt.
  Proof. exact (keeps_sokA_TK A _ TK_37). Qed.

   
   
   
  Definition keeps_sysok_38_stmt : Prop :=
    GzSetparamsRun.gzsetparams_run_stmt ->
    keeps_sokA A PSOK
      (GzCfgArmsS.op_gz_setparams (St:=PState) (ptr:=bptr) raw_malloc raw_free ps_so set_so_ps StrError.strerror_m
         (@GzErrorS.gz_error_h)).

  Lemma keeps_sysok_38 : keeps_sysok_38_stmt.
  Proof.
    unfold keeps_sysok_38_stmt. intros RUN. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D0 & R0 & Hp) & HA).
    pose proof (DPRE_okg d0 Hp) as O0.
    assert (S0 : sokA A (zt_sys (d_t d0))) by (split; [exact (DPRE_sys d0 Hp)| exact HA]).
    unfold GzCfgArmsS.op_gz_setparams, DslPrimD.ret, DslPrimD.modify, DslZlibDS.znote.
    eapply dT_bind.
    { exact (dT_andS _ _ _ _ (GzCfgDinv37S.hget_slot37 K_GZ d0 D0 O0) (TK_at _ d0 (TK_hget K_GZ))). }
    intros w. apply dT_at. intros d1 [(Hw & _ & _) E1].
    eapply dT_bind; [exact (TK_at _ d1 (TK_choice 14))|]. intros lv. apply dT_at. intros d2 E2.
    eapply dT_bind; [exact (TK_at _ d2 (TK_choice 9))|]. intros sv. apply dT_at. intros d3 E3.
    assert (S3 : sokA A (zt_sys (d_t d3))) by (rewrite E3, E2, E1; exact S0).
    cbv zeta.
    destruct w as [[slot e]|]; [| apply dT_ret; intros d ->; exact S3].
    destruct (Hw slot e eq_refl) as [Ee _].
    destruct (h_p e) as [o|] eqn:HP; [| apply dT_ret; intros d ->; exact S3].
    destruct o as [bs|bs|z ds|z st|g|fd]; try (apply dT_ret; intros d ->; exact S3).
    assert (OKg : GzCloseRunS.gzclose_ok g) by (apply (O0 slot g); rewrite <- Ee; exact HP).
    pose proof (RUN g (Z.of_N lv - 2) (Z.of_N sv - 2) (GzCfgDinv38S.gz_wmode38 g OKg)) as RL.
    eapply dT_bind; [exact (zliftS_sokA A _ _ d3 (run_sokA_L A _ _ _ _ _ _ RL (K38_A g _ _ OKg)) S3)|].
    intros res. apply dT_at. intros d4 S4.
    destruct res as [r g']. cbv beta iota.
    apply dT_modify_bind.
    eapply dT_bind; [exact (TK_at _ _ (TK_note _))|]. intros u. apply dT_at. intros d6 E6.
    apply dT_ret. intros d ->. rewrite E6. destruct d4. exact S4.
  Qed.

   
  Lemma TK_close : forall {X} (m : MDP X) (d1 : DS), TK m -> sokA A (zt_sys (d_t d1)) ->
    dT (fun d => d = d1) m (fun _ d => sokA A (zt_sys (d_t d))).
  Proof. intros X m d1 T S. eapply dT_conseq; [exact (TK_at m d1 T)| intros d E; exact E| intros a d E; rewrite E; exact S]. Qed.

   
  Lemma keepSOK : forall kind p k (d0 d1 : DS), SOK A k d0 d1 ->
    dT (fun d => d = d1) (ZArmsD.keepD raw_malloc raw_free kind p) (fun _ d => sokA A (zt_sys (d_t d))).
  Proof.
    intros kind p k d0 d1 S1. unfold ZArmsD.keepD, DslPrimD.ret.
    destruct p as [|x p]; [apply dT_ret; intros d ->; exact (proj2 S1)|].
    cbv zeta.
    eapply (stepSOK A _ _ 0 k d0 d1 _ _ S1 ltac:(lia) (dup_J _ 0) (TK_dup _ 0)). intros q d2 _ S2.
    destruct q as [bs|]; [| apply dT_ret; intros d ->; exact (proj2 S2)].
    pose proof S2 as (((D2 & O2 & _) & _ & _) & S2').
    eapply (hput_lastSOK A KGZ_A _ _ _ _ d2 _ D2 O2 S2'). intros slot d3 S3. apply dT_ret. intros d ->. exact S3.
  Qed.

   
  

   
  Definition keeps_sysok_39_stmt : Prop :=
    GzRdRun39.gzread_run_stmt ->
    keeps_sokA A PSOK (@GzReadArmS.op_gz_read PState bptr raw_malloc raw_free ps_so set_so_ps).

  Lemma keeps_sysok_39 : keeps_sysok_39_stmt.
  Proof.
    unfold keeps_sysok_39_stmt. intros GZREAD_RUN. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D & R & Hp) & HA).
    pose proof (DPRE_okg d0 Hp) as O. pose proof (DPRE_perm d0 Hp) as PM.
    pose proof (DPRE_wq d0 Hp) as WQ0. pose proof (DPRE_ui d0 Hp) as UI0. pose proof (DPRE_wb d0 Hp) as WB0.
    assert (S0 : sokA A (zt_sys (d_t d0))) by (split; [exact (DPRE_sys d0 Hp)| exact HA]).
    unfold GzReadArmS.op_gz_read.
    assert (HG : dT (fun d => d = d0) (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz K_GZ)
                   (fun w d => ((forall slot e, w = Some (slot, e) -> 0 <= h_n e < 2^64 /\
                                  (forall o, h_p e = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)) /\
                                  (forall g, h_p e = Some (ZO_gz g) -> GzRdDinvS.rd_entry g))
                                /\ (forall slot e, w = Some (slot, e) -> e = nthN slot (d_h d0) h_empty))
                               /\ MJ 0 d0 d)).
    { eapply dT_conseq; [exact (dT_andS _ _ _ _ (GzRdDinvS.hget_rd_at d0 D O WQ0 UI0 WB0) (GzReadDinv39S.hget_slot_at d0 D O))
                        | intros d E; exact E|].
      intros w d [[A1 M] B]. exact (conj (conj A1 B) M). }
    eapply (DinvKeepH.stepWK_at _ _ 0 0 d0 d0 _ _ (DinvKeepZ.WK_start d0 D O R) ltac:(lia) HG (DinvKeepS.KB_hget K_GZ)).
    intros w d2 [Vw Vs] WK2.
    eapply (DinvKeepZ.stepWK _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (bounded_J SC_IO) (DinvKeepZ.KB_bounded SC_IO)).
    intros b d3 _ WK3.
    eapply (DinvKeepZ.stepWK _ _ 0 (0 + 0 + 0) d0 d3 _ _ WK3 ltac:(lia) flag_J DinvKeepS.KB_flag).
    intros keepit d4 _ WK4.
    assert (S4 : sokA A (zt_sys (d_t d4))) by (pose proof (proj2 WK4) as E4; injection E4 as _ E4; rewrite E4; exact S0).
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S4].
    destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
    pose proof (Vs slot e eq_refl) as Ee.
    destruct (h_p e) as [o|] eqn:Ep; cbv beta iota; [| apply dT_ret; intros d ->; exact S4].
    destruct o as [bs|bs|z ds|z st|g|fd]; cbv beta iota; try (apply dT_ret; intros d ->; exact S4).
    pose proof (Hok g eq_refl) as HE.
    assert (NDo : List.NoDup (GzStateS.gz_blks g)) by exact (proj1 (proj1 HE)).
    assert (Lo : Forall (fun b0 => Z.of_N b0 < d_alloc_n d4) (GzStateS.gz_blks g)).
    { assert (E0 : h_p (nthN slot (d_h d0) h_empty) = Some (ZO_gz g)) by (rewrite <- Ee; exact Ep).
      pose proof (GzReadDinv39S.gz_slot_ids_lt d0 slot g D PM E0) as L0.
      pose proof (mf_alloc_n _ _ _ (proj2 (proj2 (proj1 (proj1 WK4))))) as MA.
      eapply Forall_impl; [| exact L0]. cbv beta. intros b0 Hb0. lia. }
    cbv zeta.
    destruct (GZREAD_RUN g (Z.of_N b) HE (N2Z.is_nonneg b)) as [j RUN].
    pose proof (proj1 WK4) as W4. pose proof W4 as ((D4 & O4 & F4) & (_ & Han & _) & Hk4).
    assert (S4' : SOK A (0 + 0 + 0 + 0) d0 d4) by (split; [exact W4| exact S4]).
    assert (R4 : d_alloc_n d4 + GzRdRun39.GZREAD_RUN_TICKS < 2^31)
      by (destruct F4; unfold GzRdRun39.GZREAD_RUN_TICKS, ARM_TICKS_MAX in *; lia).
    eapply (zliftSOK A GzRdRun39.GZREAD_RUN_TICKS _ _ _ _ d0 d4 _ _ S4' ltac:(unfold GzRdRun39.GZREAD_RUN_TICKS; lia)
              (GzReadDinv39S.zliftS_valW_J GzRdRun39.GZREAD_RUN_TICKS j ZHooksD.G0 _ _ _ d4
                 ltac:(unfold GzRdRun39.GZREAD_RUN_TICKS; lia) RUN NDo Lo D4 O4 (proj1 S4) R4)
              (run_sokA_L A _ _ _ _ _ _ RUN (K39_A g _ (proj1 HE)))).
    intros [[r bytes] g'] d5 [kept [[_ Hcl] Hnd]] S5. cbn [snd] in Hcl. pose proof (Hcl Hnd) as Hc. cbv beta iota zeta.
    eapply (stepSOK A _ _ 0 _ d0 d5 _ _ S5 ltac:(lia)
              (DinvKeepZ.hstore_J slot K_GZ (ZO_gz g') (h_n e) ltac:(unfold K_GZ; lia) Hn
                 ltac:(unfold hbytes_ok; intros bs' [E|E]; discriminate E)
                 ltac:(intros g0 E; injection E as <-; exact Hc))
              (TK_hstore _ _ _ _)).
    intros [] d6 _ S6.
    unfold DslZlibDS.znote.
    eapply (noteSOK A _ _ _ d0 d6 _ S6 ltac:(unfold GzRdRun39.GZREAD_RUN_TICKS, ARM_TICKS_MAX; lia)). intros d7 S7.
    eapply (dT_bind _ _ _ (fun _ d => sokA A (zt_sys (d_t d)))).
    - destruct (0 <? r).
      + unfold DslZlibDS.zreport, DslPrimD.dsl_report.
        eapply (noteSOK A _ _ _ d0 d7 _ S7 ltac:(unfold GzRdRun39.GZREAD_RUN_TICKS, ARM_TICKS_MAX; lia)). intros d8 S8.
        destruct keepit; [exact (keepSOK _ _ _ d0 d8 S8)| apply dT_ret; intros d ->; exact (proj2 S8)].
      + apply dT_ret. intros d ->. exact (proj2 S7).
    - intros _. apply dT_at. intros d9 S9. apply dT_ret. intros d ->. exact S9.
  Qed.

   
  

   
  Definition keeps_sysok_40_stmt : Prop :=
    GzRdDinvS.gzfread_run_stmt ->
    keeps_sokA A PSOK
      (@GzRdArmsS.op_gz_fread PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h) LK DC).

  Lemma keeps_sysok_40 : keeps_sysok_40_stmt.
  Proof.
    unfold keeps_sysok_40_stmt. intros HRUN. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D & R & Hp) & HA).
    pose proof (DPRE_okg d0 Hp) as O.
    pose proof (DPRE_wq d0 Hp) as WQ0. pose proof (DPRE_ui d0 Hp) as UI0. pose proof (DPRE_wb d0 Hp) as WB0.
    assert (S0 : sokA A (zt_sys (d_t d0))) by (split; [exact (DPRE_sys d0 Hp)| exact HA]).
    unfold GzRdArmsS.op_gz_fread.
    eapply (DinvKeepH.stepWK_at _ _ 0 0 d0 d0 _ _ (DinvKeepZ.WK_start d0 D O R) ltac:(lia)
              (GzRdDinvS.hget_rd_at d0 D O WQ0 UI0 WB0) (DinvKeepS.KB_hget K_GZ)).
    intros w d2 Vw WK2.
    eapply (DinvKeepZ.stepWK _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (choice_J 17) (DinvKeepS.KB_choice 17)).
    intros size0 d3 _ WK3.
    eapply (DinvKeepZ.stepWK _ _ 0 (0 + 0 + 0) d0 d3 _ _ WK3 ltac:(lia) (bounded_J 4096) (DinvKeepZ.KB_bounded 4096)).
    intros nitems0 d4 _ WK4.
    eapply (DinvKeepZ.stepWK _ _ 0 (0 + 0 + 0 + 0) d0 d4 _ _ WK4 ltac:(lia) flag_J DinvKeepS.KB_flag).
    intros ov d5 _ WK5.
    assert (S5 : sokA A (zt_sys (d_t d5))) by (pose proof (proj2 WK5) as E5; injection E5 as _ E5; rewrite E5; exact S0).
    unfold GzRdArmsS.gz_of.
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S5].
    destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
    destruct (h_p e) as [o|] eqn:Ep; cbv beta iota; [| apply dT_ret; intros d ->; exact S5].
    destruct o as [bs|bs|z ds|z st|g|fd]; cbv beta iota; try (apply dT_ret; intros d ->; exact S5).
    pose proof (Hok g eq_refl) as HE.
    cbv zeta.
    assert (Hs : 0 <= (if ov then 4294967297 else Z.of_N size0)) by (destruct ov; cbv iota; lia).
    match goal with |- context [GzRdOpsM.gzfread_m _ _ _ _ _ _ _ _ _ ?ni _] =>
      assert (Hni : 0 <= ni)
        by (destruct ov; cbv iota; [lia|];
            match goal with |- context [if ?b then _ else _] =>
              destruct b eqn:Ec; cbv iota; [| lia];
              apply andb_true_iff in Ec; destruct Ec as [E1 _]; apply negb_true_iff, Z.eqb_neq in E1;
              apply Z.div_pos; lia
            end);
      destruct (HRUN g _ ni HE Hs Hni) as [j RUN]
    end.
    eapply dT_bind; [exact (zliftS_sokA A _ _ d5 (run_sokA_L A _ _ _ _ _ _ RUN (K40_A g _ _ (proj1 HE))) S5)|].
    intros [[r bytes] g']. apply dT_at. intros d6 S6. cbv beta iota zeta.
    apply (TK_close _ d6); [tk_tail| exact S6].
  Qed.

  Definition keeps_sysok_41_stmt : Prop :=
    GzRdDinvS.gzgetc_run_stmt ->
    keeps_sokA A PSOK
      (@GzRdArmsS.op_gz_getc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h) LK DC).

  Lemma keeps_sysok_41 : keeps_sysok_41_stmt.
  Proof.
    unfold keeps_sysok_41_stmt. intros HRUN. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D & R & Hp) & HA).
    pose proof (DPRE_okg d0 Hp) as O.
    pose proof (DPRE_wq d0 Hp) as WQ0. pose proof (DPRE_ui d0 Hp) as UI0. pose proof (DPRE_wb d0 Hp) as WB0.
    assert (S0 : sokA A (zt_sys (d_t d0))) by (split; [exact (DPRE_sys d0 Hp)| exact HA]).
    unfold GzRdArmsS.op_gz_getc.
    eapply (DinvKeepH.stepWK_at _ _ 0 0 d0 d0 _ _ (DinvKeepZ.WK_start d0 D O R) ltac:(lia)
              (GzRdDinvS.hget_rd_at d0 D O WQ0 UI0 WB0) (DinvKeepS.KB_hget K_GZ)).
    intros w d2 Vw WK2.
    eapply (DinvKeepZ.stepWK _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (choice_J 2) (DinvKeepS.KB_choice 2)).
    intros v d3 _ WK3.
    assert (S3 : sokA A (zt_sys (d_t d3))) by (pose proof (proj2 WK3) as E3; injection E3 as _ E3; rewrite E3; exact S0).
    unfold GzRdArmsS.gz_of.
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S3].
    destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
    destruct (h_p e) as [o|] eqn:Ep; cbv beta iota; [| apply dT_ret; intros d ->; exact S3].
    destruct o as [bs|bs|z ds|z st|g|fd]; cbv beta iota; try (apply dT_ret; intros d ->; exact S3).
    pose proof (Hok g eq_refl) as HE.
    assert (RUN : exists j, GzRunFacts.gz_runL GzRdDinvS.GZGETC_RUN_TICKS j ZHooksD.G0
                    (fun hk => if (v =? 0)%N
                               then GzRdOpsM.gzgetc_macro_m strerr (@GzErrorS.gz_error_h) LK DC hk fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g
                               else GzRdOpsM.gzgetc_m strerr (@GzErrorS.gz_error_h) LK DC hk fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g)
                    (GzStateS.gz_blks g) (fun _ _ => True)).
    { destruct (v =? 0)%N; [exact (GzRdDinvS.gzgetc_macro_run HRUN g HE)| exact (HRUN g HE)]. }
    destruct RUN as [j RUN].
    eapply dT_bind; [refine (zliftS_sokA A _ _ d3 (run_sokA_L A _ _ _ _ _ _ RUN _) S3)|].
    { intros gh a gh' A0 E. cbv beta in E. destruct (v =? 0)%N; [| exact (K41_A g (proj1 HE) gh a gh' A0 E)].
      unfold GzRdOpsM.gzgetc_macro_m in E. destruct (GzStateS.gz_have g =? 0); cbn [negb] in E;
        [exact (K41_A g (proj1 HE) gh a gh' A0 E)| unfold ZIface.sret in E; inversion E; subst; exact A0]. }
    intros [c g']. apply dT_at. intros d4 S4. cbv beta iota zeta.
    apply (TK_close _ d4); [tk_tail| exact S4].
  Qed.

  Definition keeps_sysok_42_stmt : Prop :=
    GzRdDinvS.gzungetc_run_stmt ->
    keeps_sokA A PSOK
      (@GzRdArmsS.op_gz_ungetc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h) LK DC).

  Lemma keeps_sysok_42 : keeps_sysok_42_stmt.
  Proof.
    unfold keeps_sysok_42_stmt. intros HRUN. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D & R & Hp) & HA).
    pose proof (DPRE_okg d0 Hp) as O.
    pose proof (DPRE_wq d0 Hp) as WQ0. pose proof (DPRE_ui d0 Hp) as UI0. pose proof (DPRE_wb d0 Hp) as WB0.
    assert (S0 : sokA A (zt_sys (d_t d0))) by (split; [exact (DPRE_sys d0 Hp)| exact HA]).
    unfold GzRdArmsS.op_gz_ungetc.
    eapply (DinvKeepH.stepWK_at _ _ 0 0 d0 d0 _ _ (DinvKeepZ.WK_start d0 D O R) ltac:(lia)
              (GzRdDinvS.hget_rd_at d0 D O WQ0 UI0 WB0) (DinvKeepS.KB_hget K_GZ)).
    intros w d2 Vw WK2.
    eapply (DinvKeepZ.stepWK _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (bounded_J 257) (DinvKeepZ.KB_bounded 257)).
    intros b d3 _ WK3.
    assert (S3 : sokA A (zt_sys (d_t d3))) by (pose proof (proj2 WK3) as E3; injection E3 as _ E3; rewrite E3; exact S0).
    cbv zeta. unfold GzRdArmsS.gz_of.
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S3].
    destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
    destruct (h_p e) as [o|] eqn:Ep; cbv beta iota; [| apply dT_ret; intros d ->; exact S3].
    destruct o as [bs|bs|z ds|z st|g|fd]; cbv beta iota; try (apply dT_ret; intros d ->; exact S3).
    pose proof (Hok g eq_refl) as HE.
    destruct (HRUN g (Z.of_N b - 1) HE) as [j RUN].
    eapply dT_bind; [exact (zliftS_sokA A _ _ d3 (run_sokA_L A _ _ _ _ _ _ RUN (K42_A g _ (proj1 HE))) S3)|].
    intros [r g']. apply dT_at. intros d4 S4. cbv beta iota zeta.
    apply (TK_close _ d4); [tk_tail| exact S4].
  Qed.

  Definition keeps_sysok_43_stmt : Prop :=
    GzGetsDinv43S.gzgets_run_stmt ->
    keeps_sokA A PSOK (GzGetsArmS.op_gz_gets raw_malloc raw_free ps_so set_so_ps).

  Lemma keeps_sysok_43 : keeps_sysok_43_stmt.
  Proof.
    unfold keeps_sysok_43_stmt. intros HRUN. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D & R & Hp) & HA).
    pose proof (DPRE_okg d0 Hp) as O.
    pose proof (DPRE_wq d0 Hp) as WQ0. pose proof (DPRE_ui d0 Hp) as UI0. pose proof (DPRE_wb d0 Hp) as WB0.
    assert (S0 : sokA A (zt_sys (d_t d0))) by (split; [exact (DPRE_sys d0 Hp)| exact HA]).
    unfold GzGetsArmS.op_gz_gets.
    eapply (DinvKeepH.stepWK_at _ _ 0 0 d0 d0 _ _ (DinvKeepZ.WK_start d0 D O R) ltac:(lia)
              (GzGetsDinv43S.hget_rd_at d0 D O WQ0 UI0 WB0) (DinvKeepS.KB_hget K_GZ)).
    intros w d2 Vw WK2.
    eapply (DinvKeepZ.stepWK _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (bounded_J SC_IO) (DinvKeepZ.KB_bounded SC_IO)).
    intros b d3 Vb WK3.
    assert (S3 : sokA A (zt_sys (d_t d3))) by (pose proof (proj2 WK3) as E3; injection E3 as _ E3; rewrite E3; exact S0).
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S3].
    destruct (Vw slot e eq_refl) as (Hn & Hb & Hok).
    destruct (h_p e) as [o|] eqn:Ep; cbv beta iota; [| apply dT_ret; intros d ->; exact S3].
    destruct o as [bs|bs|z ds|z st|g|fd]; cbv beta iota; try (apply dT_ret; intros d ->; exact S3).
    destruct (Hok g eq_refl) as (Hc & Hwq & Hui & Hwb).
    destruct (HRUN g (Z.of_N b) Hc Hwq Hui Hwb ltac:(lia)) as [j RUN].
    cbv zeta.
    eapply dT_bind; [exact (zliftS_sokA A _ _ d3 (run_sokA_L A _ _ _ _ _ _ RUN (K43_A g _ Hc)) S3)|].
    intros [out g']. apply dT_at. intros d4 S4. cbv beta iota zeta.
    apply (TK_close _ d4); [tk_tail| exact S4].
  Qed.

   
  

   
  Definition keeps_sysok_44_stmt : Prop :=
    GzWriteRun.gzwrite_run_stmt -> forall sc_io_addr : Z,
    keeps_sokA A PSOK
      (@GzWriteArmS.op_gz_write PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc_io_addr).

  Lemma keeps_sysok_44 : keeps_sysok_44_stmt.
  Proof.
    unfold keeps_sysok_44_stmt. intros HRUN sc_io_addr. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D0 & R0 & HPRE) & HA).
    pose proof (DPRE_okg d0 HPRE) as O0.
    assert (S0 : sokA A (zt_sys (d_t d0))) by (split; [exact (DPRE_sys d0 HPRE)| exact HA]).
    pose proof (DinvKeepZ.WK_start d0 D0 O0 R0) as WK0.
    unfold GzWriteArmS.op_gz_write, DslPrimD.ret, DslZlibDS.znote, GzWriteArmS.gzw_of.
    eapply (DinvKeepZ.stepWK _ _ 0 0 d0 d0 _ _ WK0 ltac:(lia) (DinvKeepH.hgetok_J K_GZ) (DinvKeepS.KB_hget K_GZ)).
    intros w d1 Hw WK1.
    eapply (DinvKeepZ.stepWK _ _ 0 (0 + 0) d0 d1 _ _ WK1 ltac:(lia) (GzWriteDinvS.stage_len_J44 SC_IO K_RAW)
              (DinvKeepZ.KB_stage SC_IO K_RAW)).
    intros bs d2 [Hbs Hlen] WK2.
    eapply (DinvKeepZ.stepWK _ _ 0 (0 + 0 + 0) d0 d2 _ _ WK2 ltac:(lia) flag_J DinvKeepS.KB_flag). intros sent d3 _ WK3.
    assert (S3 : sokA A (zt_sys (d_t d3))) by (pose proof (proj2 WK3) as E3; injection E3 as _ E3; rewrite E3; exact S0).
    cbv zeta.
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S3].
    destruct (Hw slot e eq_refl) as (HN & _ & HOK).
    destruct (h_p e) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:HP; cbv beta iota; try (apply dT_ret; intros d ->; exact S3).
    pose proof (GzWriteDinvS.wok_of_ok44 g (HOK g eq_refl)) as WOK.
    assert (HL : 0 <= Z.of_nat (length bs) <= 32768) by (unfold SC_IO in Hlen; lia).
    eapply dT_bind.
    { refine (zliftS_sokA A _ _ d3 (run_sokA_S A _ _ _ _ _ _ (HRUN g sc_io_addr bs _ WOK _ _) (K44_A g _ _ _ (HOK g eq_refl))) S3).
      - destruct sent; unfold GzWriteArmS.GZW_SENT_LEN; lia.
      - destruct sent; unfold GzWriteArmS.GZW_SENT_LEN; [lia|]. intros _.
        split; [unfold GzWrite_m.zlen; lia | exact Hbs]. }
    intros [r g']. apply dT_at. intros d4 S4. cbv beta iota.
    unfold GzWriteArmS.gzw_hstore, DslPrimD.modify. apply dT_modify_bind.
    eapply dT_bind; [exact (TK_at _ _ (TK_note _))|]. intros u. apply dT_at. intros d6 E6.
    apply dT_ret. intros d ->. rewrite E6. destruct d4. exact S4.
  Qed.

  Definition keeps_sysok_45_stmt : Prop :=
    GzPutRun.gzfwrite_run_stmt -> forall sc_io_addr : Z,
    keeps_sokA A PSOK
      (@GzPutArmsS.op_gz_fwrite PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc_io_addr).

  Lemma keeps_sysok_45 : keeps_sysok_45_stmt.
  Proof.
    unfold keeps_sysok_45_stmt. intros HRUN sc_io_addr. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D0 & R0 & HPRE) & HA).
    pose proof (DPRE_okg d0 HPRE) as O0.
    assert (S0 : sokA A (zt_sys (d_t d0))) by (split; [exact (DPRE_sys d0 HPRE)| exact HA]).
    pose proof (DinvKeepZ.WK_start d0 D0 O0 R0) as WK0.
    unfold GzPutArmsS.op_gz_fwrite, DslPrimD.ret, DslZlibDS.znote, GzPutArmsS.gz_of.
    eapply (DinvKeepZ.stepWK _ _ 0 0 d0 d0 _ _ WK0 ltac:(lia) (DinvKeepH.hgetok_J K_GZ) (DinvKeepS.KB_hget K_GZ)).
    intros w d1 Hw WK1.
    eapply (DinvKeepZ.stepWK _ _ 0 (0 + 0) d0 d1 _ _ WK1 ltac:(lia) (GzPutDinvS.stage_len_J SC_IO K_RAW)
              (DinvKeepZ.KB_stage SC_IO K_RAW)).
    intros bs d2 [Hbs Hlen] WK2.
    eapply (DinvKeepZ.stepWK _ _ 0 (0 + 0 + 0) d0 d2 _ _ WK2 ltac:(lia) (choice_J 17) (DinvKeepS.KB_choice 17)).
    intros size0 d3 Hsz WK3. cbv beta in Hsz.
    eapply (DinvKeepZ.stepWK _ _ 0 (0 + 0 + 0 + 0) d0 d3 _ _ WK3 ltac:(lia) flag_J DinvKeepS.KB_flag). intros ov d4 _ WK4.
    assert (S4 : sokA A (zt_sys (d_t d4))) by (pose proof (proj2 WK4) as E4; injection E4 as _ E4; rewrite E4; exact S0).
    cbv zeta.
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S4].
    destruct (Hw slot e eq_refl) as (HN & _ & HOK).
    destruct (h_p e) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:HP; cbv beta iota; try (apply dT_ret; intros d ->; exact S4).
    pose proof (GzPutDinvS.wok_of_ok g (HOK g eq_refl)) as WOK.
    assert (HL : 0 <= Z.of_nat (length bs) <= 32768) by (unfold SC_IO in Hlen; lia).
    assert (HS : (size0 < 17)%N) by (apply Hsz; discriminate).
    eapply dT_bind.
    { refine (zliftS_sokA A _ _ d4
                (run_sokA_S A _ _ _ _ _ _ (HRUN g sc_io_addr bs _ _ WOK _ _ _ _) (K45_A g _ _ _ _ (HOK g eq_refl))) S4).
      - destruct ov; lia.
      - destruct ov; [lia|]. destruct (Z.eqb_spec (Z.of_N size0) 0) as [E0|E0]; [lia|].
        pose proof (Z.div_pos (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia) ltac:(lia)).
        pose proof (Z.mul_div_le (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia)). nia.
      - destruct ov; [right; left; lia|]. destruct (Z.eqb_spec (Z.of_N size0) 0) as [E0|E0]; [left; exact E0|].
        right; right. pose proof (Z.mul_div_le (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia)). lia.
      - destruct ov; [lia|]. destruct (Z.eqb_spec (Z.of_N size0) 0) as [E0|E0]; [lia|].
        intros _. pose proof (Z.mul_div_le (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia)).
        split; [unfold GzWrite_m.zlen; lia| exact Hbs]. }
    intros [r g']. apply dT_at. intros d5 S5. cbv beta iota.
    unfold GzPutArmsS.gz_hstore, DslPrimD.modify. apply dT_modify_bind.
    eapply dT_bind; [exact (TK_at _ _ (TK_note _))|]. intros u. apply dT_at. intros d6 E6.
    apply dT_ret. intros d ->. rewrite E6. destruct d5. exact S5.
  Qed.

  Definition keeps_sysok_46_stmt : Prop :=
    GzPutRun.gzputc_run_stmt ->
    keeps_sokA A PSOK (@GzPutArmsS.op_gz_putc PState bptr raw_malloc raw_free ps_so set_so_ps).

  Lemma keeps_sysok_46 : keeps_sysok_46_stmt.
  Proof.
    unfold keeps_sysok_46_stmt. intros HRUN. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D0 & R0 & HPRE) & HA).
    pose proof (DPRE_okg d0 HPRE) as O0.
    assert (S0 : sokA A (zt_sys (d_t d0))) by (split; [exact (DPRE_sys d0 HPRE)| exact HA]).
    pose proof (DinvKeepZ.WK_start d0 D0 O0 R0) as WK0.
    unfold GzPutArmsS.op_gz_putc, DslPrimD.ret, DslZlibDS.znote, GzPutArmsS.gz_of.
    eapply (DinvKeepZ.stepWK _ _ 0 0 d0 d0 _ _ WK0 ltac:(lia) (DinvKeepH.hgetok_J K_GZ) (DinvKeepS.KB_hget K_GZ)).
    intros w d1 Hw WK1.
    eapply (DinvKeepZ.stepWK _ _ 0 (0 + 0) d0 d1 _ _ WK1 ltac:(lia) u16_J DinvKeepS.KB_u16). intros c d2 _ WK2.
    assert (S2 : sokA A (zt_sys (d_t d2))) by (pose proof (proj2 WK2) as E2; injection E2 as _ E2; rewrite E2; exact S0).
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S2].
    destruct (Hw slot e eq_refl) as (HN & _ & HOK).
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:HP; cbv beta iota; try (apply dT_ret; intros d ->; exact S2).
    pose proof (HRUN g GzPutArmsS.GZ_ADDR_ANY c (GzPutDinvS.wok_of_ok g (HOK g eq_refl))) as RUN.
    eapply dT_bind; [exact (zliftS_sokA A _ _ d2 (run_sokA_S A _ _ _ _ _ _ RUN (K46_A g _ _ (HOK g eq_refl))) S2)|].
    intros [r g']. apply dT_at. intros d3 S3. cbv beta iota.
    unfold GzPutArmsS.gz_hstore, DslPrimD.modify. apply dT_modify_bind.
    eapply dT_bind; [exact (TK_at _ _ (TK_note _))|]. intros u. apply dT_at. intros d6 E6.
    apply dT_ret. intros d ->. rewrite E6. destruct d3. exact S3.
  Qed.

   
  

   
  Theorem keeps_sysok_35_46 :
    GzSetparamsRun.gzsetparams_run_stmt -> GzRdRun39.gzread_run_stmt -> GzRdDinvS.gzfread_run_stmt ->
    GzRdDinvS.gzgetc_run_stmt -> GzRdDinvS.gzungetc_run_stmt -> GzGetsDinv43S.gzgets_run_stmt ->
    GzWriteRun.gzwrite_run_stmt -> GzPutRun.gzfwrite_run_stmt -> GzPutRun.gzputc_run_stmt ->
    forall sc k, (35 <= k <= 46)%N -> keeps_sokA A PSOK (ZArmsGenS48.z_stepS_fin sc k).
  Proof.
    intros SP RD FR GC UG GS WR FW PC sc k Hk.
    assert (E : k = 35%N \/ k = 36%N \/ k = 37%N \/ k = 38%N \/ k = 39%N \/ k = 40%N \/ k = 41%N \/ k = 42%N \/ k = 43%N
                \/ k = 44%N \/ k = 45%N \/ k = 46%N) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]].
    - exact keeps_sysok_35.
    - exact keeps_sysok_36.
    - exact keeps_sysok_37.
    - exact (keeps_sysok_38 SP).
    - exact (keeps_sysok_39 RD).
    - exact (keeps_sysok_40 FR).
    - exact (keeps_sysok_41 GC).
    - exact (keeps_sysok_42 UG).
    - exact (keeps_sysok_43 GS).
    - exact (keeps_sysok_44 WR sc).
    - exact (keeps_sysok_45 FW sc).
    - exact (keeps_sysok_46 PC).
  Qed.
End GzA.
