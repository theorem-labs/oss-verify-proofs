(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState SysAbsentOk SysReach.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzOpenM GzDopenM GzCloseRunS GzCloseM GzSetparamsM GzErrorS
     StrError GzReadM GzReadFuel GzRdOpsM GzGetsM GzWrite_m GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSysKeep GzSysKeepW GzReadKeepS GzRdOpsKeepS GzGetsKeepS
     GzParamsKeepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsRun GzWriteRun GzPutRun GzPrintfRun GzReadRun
     GzCloseRunNoWf GzqS GzqM GzFlushM GzSeekM GzPrintf_m GzSeekKeepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysOkGzA SysOkGzB GzRdRun39 GzRdDinvS GzGetsDinv43S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD ZArmsModelS ZArmsGenS48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP ZArmsD BudKeepD DinvLift DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GHK := (ZHooksS.gzhooks ZHooksS.zgS).

 
 
 
Definition gz_pk (P : SysState.sysS -> Prop) {X} (garb : Z -> Z -> Z) (m : GHK -> ZIface.SM ZHooksS.zgS X) : Prop :=
  forall gh a gh', P (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> P (ZHooksS.gs_sys gh').

Section Pk.
  Variable P : SysState.sysS -> Prop.

  Lemma gz_pk_ret : forall {X} garb (a : X), gz_pk P garb (fun _ => ZIface.sret a).
  Proof. intros X garb a gh a' gh' W E. unfold ZIface.sret in E. inversion E; subst. exact W. Qed.

  Lemma gz_pk_bind : forall {X Y} garb (m : GHK -> ZIface.SM ZHooksS.zgS X) (k : X -> GHK -> ZIface.SM ZHooksS.zgS Y),
    gz_pk P garb m -> (forall a, gz_pk P garb (k a)) -> gz_pk P garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)).
  Proof.
    intros X Y garb m k Hm Hk gh b gh2 W E. unfold ZIface.sbind in E.
    destruct (m (ZHooksS.hooksS garb) gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [Prog.mbind fst snd] in E; try discriminate.
    exact (Hk a gh1 b gh2 (Hm gh a gh1 W E1) E).
  Qed.

  Lemma gz_pk_malloc : forall garb size, gz_pk P garb (fun hk => ZHooksS.gh_malloc hk size).
  Proof.
    intros garb size gh a gh' W E. cbn [ZHooksS.hooksS ZHooksS.gh_malloc] in E. unfold ZHooksS.tramp_alloc in E.
    cbv beta zeta in E. match type of E with context [if ?c then _ else _] => destruct c end; inversion E; subst; exact W.
  Qed.

  Lemma gz_pk_free : forall garb b, gz_pk P garb (fun hk => ZHooksS.gh_free hk b).
  Proof.
    intros garb b gh a gh' W E. cbn [ZHooksS.hooksS ZHooksS.gh_free] in E. unfold ZHooksS.tramp_free in E.
    inversion E; subst. exact W.
  Qed.

  Lemma gz_pk_errno : forall garb, gz_pk P garb (fun hk => ZHooksS.gh_errno hk).
  Proof. intros garb gh a gh' W E. cbn [ZHooksS.hooksS ZHooksS.gh_errno] in E. inversion E; subst. exact W. Qed.

  Lemma gz_pk_set_errno : forall garb v, gz_pk P garb (fun hk => ZHooksS.gh_set_errno hk v).
  Proof. intros garb v gh a gh' W E. cbn [ZHooksS.hooksS ZHooksS.gh_set_errno] in E. inversion E; subst. exact W. Qed.

   
  Lemma gz_pk_sys_step : forall {X} garb (f : SysState.sysS -> Z -> X * Z * SysState.sysS),
    (forall s e r e' s', f s e = (r, e', s') -> P s -> P s') -> gz_pk P garb (fun _ => ZHooksS.sys_step f).
  Proof.
    intros X garb f Hf gh a gh' W E. unfold ZHooksS.sys_step in E.
    destruct (f (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh)) as [[r e'] s'] eqn:Ef. inversion E; subst.
    exact (Hf _ _ _ _ _ Ef W).
  Qed.
End Pk.

 
 
 
#[local] Abbreviation AOK := SysAbsentOk.sys_absent_ok.

Lemma gz_ak_open : forall garb path fl md, gz_pk AOK garb (fun hk => ZHooksS.gh_open hk path fl md).
Proof.
  intros garb path fl md gh a gh' W E. cbn [ZHooksS.hooksS ZHooksS.gh_open] in E.
  exact (gz_pk_sys_step AOK garb (fun s e => SysState.sys_open s e fl)
           (fun s e r e' s' Ef Hs => SysAbsentOk.sys_open_absent_ok s e fl r e' s' Ef Hs) gh a gh' W E).
Qed.

Lemma gz_ak_lseek : forall garb fd off wh, gz_pk AOK garb (fun hk => ZHooksS.gh_lseek hk fd off wh).
Proof.
  intros garb fd off wh gh a gh' W E. cbn [ZHooksS.hooksS ZHooksS.gh_lseek] in E.
  exact (gz_pk_sys_step AOK garb (fun s e => SysState.sys_lseek s e fd off wh)
           (fun s e r e' s' Ef Hs => SysAbsentOk.sys_lseek_absent_ok s e fd off wh r e' s' Ef Hs) gh a gh' W E).
Qed.

Lemma gz_ak_close : forall garb fd, gz_pk AOK garb (fun hk => ZHooksS.gh_close hk fd).
Proof.
  intros garb fd gh a gh' W E. cbn [ZHooksS.hooksS ZHooksS.gh_close] in E.
  exact (gz_pk_sys_step AOK garb (fun s e => SysState.sys_close s e fd)
           (fun s e r e' s' Ef Hs => SysAbsentOk.sys_close_absent_ok s e fd r e' s' Ef Hs) gh a gh' W E).
Qed.

Lemma gz_ak_fcntl : forall garb fd cmd arg, gz_pk AOK garb (fun hk => ZHooksS.gh_fcntl hk fd cmd arg).
Proof.
  intros garb fd cmd arg gh a gh' W E. cbn [ZHooksS.hooksS ZHooksS.gh_fcntl] in E.
  exact (gz_pk_sys_step AOK garb (fun s e => SysState.sys_fcntl s e fd cmd arg)
           (fun s e r e' s' Ef Hs => SysAbsentOk.sys_fcntl_absent_ok s e fd cmd arg r e' s' Ef Hs) gh a gh' W E).
Qed.

 
 
 
Lemma step1_absent_ok : forall s s', SysReach.sys_step1 s s' -> AOK s -> AOK s'.
Proof.
  intros s s' [(e & fl & r & e' & E)|[(e & fd & n & r & e' & bs & E)|[(e & fd & src & n & r & e' & E)|
              [(e & fd & off & wh & r & e' & E)|[(e & fd & r & e' & E)|(e & fd & cmd & arg & r & e' & E)]]]]] H.
  - eapply SysAbsentOk.sys_open_absent_ok; [exact E| exact H].
  - eapply SysAbsentOk.sys_read_absent_ok; [exact E| exact H].
  - eapply SysAbsentOk.sys_write_absent_ok; [exact E| exact H].
  - eapply SysAbsentOk.sys_lseek_absent_ok; [exact E| exact H].
  - eapply SysAbsentOk.sys_close_absent_ok; [exact E| exact H].
  - eapply SysAbsentOk.sys_fcntl_absent_ok; [exact E| exact H].
Qed.

 
Lemma aok_of_sysreach : forall {X} (m : GHK -> ZIface.SM ZHooksS.zgS X), SysReach.gz_sysreach m ->
  forall gh a gh', AOK (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (a, gh') ->
    AOK (ZHooksS.gs_sys gh').
Proof.
  intros X m R gh a gh' H E. exact (SysReach.gz_sysreach_keep m AOK ZHooksD.G0 gh a gh' R step1_absent_ok E H).
Qed.

 
 
 
Lemma gz_fd_flags_ak : forall garb gm fd, gz_pk AOK garb (fun hk => GzOpenM.gz_fd_flags hk gm fd).
Proof.
  intros garb gm fd. unfold GzOpenM.gz_fd_flags.
  apply (gz_pk_bind AOK).
  - destruct (gm_nonblock gm); cbv beta iota; [| apply gz_pk_ret].
    apply (gz_pk_bind AOK); [apply gz_ak_fcntl| intros r]. apply (gz_pk_bind AOK); [apply gz_ak_fcntl| intros r'].
    apply gz_pk_ret.
  - intros u. destruct (gm_cloexec gm); cbv beta iota; [| apply gz_pk_ret].
    apply (gz_pk_bind AOK); [apply gz_ak_fcntl| intros r]. apply (gz_pk_bind AOK); [apply gz_ak_fcntl| intros r'].
    apply gz_pk_ret.
Qed.

Lemma gz_open_tail_ak : forall garb self pblk path gm fd,
  gz_pk AOK garb (fun hk => GzOpenM.gz_open_tail hk self pblk path gm fd).
Proof.
  intros garb self pblk path gm fd. unfold GzOpenM.gz_open_tail.
  lazymatch goal with |- context [if ?c then _ else _] => destruct c end; cbv beta iota.
  { apply (gz_pk_bind AOK); [apply gz_ak_lseek| intros r]. apply gz_pk_ret. }
  lazymatch goal with |- context [if ?c then _ else _] => destruct c end; cbv beta iota.
  { apply (gz_pk_bind AOK); [apply gz_ak_lseek| intros st]. apply gz_pk_ret. }
  apply gz_pk_ret.
Qed.

Lemma gz_open_m_ak : forall garb path fd mode, gz_pk AOK garb (fun hk => GzOpenM.gz_open_m hk path fd mode).
Proof.
  intros garb path fd mode. unfold GzOpenM.gz_open_m.
  apply (gz_pk_bind AOK); [apply gz_pk_malloc| intros r].
  destruct r as [[self x]|]; cbv beta iota; [| apply gz_pk_ret].
  destruct (gz_mode_of mode) as [gm|]; cbv beta iota.
  2: { apply (gz_pk_bind AOK); [apply gz_pk_free| intros u]. apply gz_pk_ret. }
  apply (gz_pk_bind AOK); [apply gz_pk_malloc| intros r2].
  destruct r2 as [[pblk y]|]; cbv beta iota.
  2: { apply (gz_pk_bind AOK); [apply gz_pk_free| intros u]. apply gz_pk_ret. }
  destruct (fd =? -1); cbv beta iota.
  - apply (gz_pk_bind AOK); [apply gz_ak_open| intros fd'].
    destruct (fd' =? -1); cbv beta iota.
    + apply (gz_pk_bind AOK); [apply gz_pk_free| intros u]. apply (gz_pk_bind AOK); [apply gz_pk_free| intros u'].
      apply gz_pk_ret.
    + apply gz_open_tail_ak.
  - apply (gz_pk_bind AOK); [apply gz_fd_flags_ak| intros u]. apply gz_open_tail_ak.
Qed.

Lemma gzopen_m_ak : forall garb path mode, gz_pk AOK garb (fun hk => GzOpenM.gzopen_m hk path mode).
Proof. intros garb path mode. exact (gz_open_m_ak garb path (-1) mode). Qed.

Lemma gzdopen_m_ak : forall garb fd mode, gz_pk AOK garb (fun hk => GzDopenM.gzdopen_m hk fd mode).
Proof.
  intros garb fd mode. unfold GzDopenM.gzdopen_m.
  destruct (fd <? 0); cbv beta iota; [apply gz_pk_ret|].
  apply (gz_pk_bind AOK); [apply gz_pk_malloc| intros r].
  destruct r as [[pb x]|]; cbv beta iota; [| apply gz_pk_ret].
  apply (gz_pk_bind AOK); [apply gz_open_m_ak| intros g].
  apply (gz_pk_bind AOK); [apply gz_pk_free| intros u]. apply gz_pk_ret.
Qed.

 
 
 
Lemma aok_of_runkeep : forall {X} md (out : X -> gzst) (m : GHK -> ZIface.SM ZHooksS.zgS X), SysReach.gz_runkeep md out m ->
  forall gh a gh', AOK (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (a, gh') ->
    AOK (ZHooksS.gs_sys gh').
Proof. intros X md out m R. exact (aok_of_sysreach m (SysReach.gz_runkeep_sysreach md out m R)). Qed.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation fuelS := GzReadM.GZ_RD_FUEL.
#[local] Abbreviation LK := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
#[local] Abbreviation DC := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).
 
#[local] Abbreviation RO_ER := SysReach.gz_runkeep_gz_error_h.
#[local] Abbreviation RO_LK := (GzReadKeepS.rd_look_runkeep StrError.strerror_m).
#[local] Abbreviation RO_RD := (GzReadKeepS.gz_read_m_runkeep_rd StrError.strerror_m GzReadM.GZ_RD_FUEL).
#[local] Abbreviation RO_SK := (GzReadKeepS.gz_skip_m_runkeep_rd StrError.strerror_m GzReadM.GZ_RD_FUEL).

Lemma KGZ_AOK : forall g gh a gh', GzCloseRunS.gzclose_ok g -> AOK (ZHooksS.gs_sys gh) ->
  GzCloseM.gzclose_m (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof. intros g gh a gh' _ H E. exact (aok_of_sysreach _ (GzSysKeep.gz_sysreach_gzclose g) gh a gh' H E). Qed.

Lemma K35_AOK : forall path mode gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzOpenM.gzopen_m (ZHooksS.hooksS ZHooksD.G0) path mode gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof. intros path mode gh a gh' H E. exact (gzopen_m_ak ZHooksD.G0 path mode gh a gh' H E). Qed.

Lemma K36_AOK : forall fd mode gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzDopenM.gzdopen_m (ZHooksS.hooksS ZHooksD.G0) fd mode gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof. intros fd mode gh a gh' H E. exact (gzdopen_m_ak ZHooksD.G0 fd mode gh a gh' H E). Qed.

Lemma K38_AOK : forall g level strategy, GzCloseRunS.gzclose_ok g -> forall gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzSetparamsM.gzsetparams_m (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0))
    StrError.strerror_m g level strategy gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof.
  intros g level strategy _ gh a gh' H E.
  exact (aok_of_runkeep _ _ _
           (GzParamsKeepS.gzsetparams_m_runkeep_of (fun g0 => GzSysKeep.gz_runkeep_gz_zero_m StrError.strerror_m g0)
              (fun g0 fl => GzSysKeep.gz_runkeep_gz_comp_m StrError.strerror_m g0 fl) g level strategy) gh a gh' H E).
Qed.

Lemma K39_AOK : forall g len, GzCloseRunS.gzclose_ok g -> forall gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzReadM.gzread_m strerr (@GzErrorS.gz_error_h) LK DC (ZHooksS.hooksS ZHooksD.G0) fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g gh
    = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof.
  intros g len _ gh a gh' H E.
  exact (aok_of_runkeep _ _ _ (GzReadKeepS.gzread_m_runkeep_rd strerr fuelS fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g) gh a gh' H E).
Qed.

Lemma K40_AOK : forall g size nitems, GzCloseRunS.gzclose_ok g -> forall gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzRdOpsM.gzfread_m strerr (@GzErrorS.gz_error_h) LK DC (ZHooksS.hooksS ZHooksD.G0) fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS size nitems g gh
    = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof.
  intros g size nitems _ gh a gh' H E.
  exact (aok_of_runkeep _ _ _
           (GzRdOpsKeepS.gzfread_m_runkeep strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
              (@GzReadFuel.rd_decomp strerr fuelS) RO_ER RO_LK RO_RD RO_SK fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS size nitems g) gh a gh' H E).
Qed.

Lemma K41_AOK : forall g, GzCloseRunS.gzclose_ok g -> forall gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzRdOpsM.gzgetc_m strerr (@GzErrorS.gz_error_h) LK DC (ZHooksS.hooksS ZHooksD.G0) fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g gh
    = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof.
  intros g _ gh a gh' H E.
  exact (aok_of_runkeep _ _ _
           (GzRdOpsKeepS.gzgetc_m_runkeep strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
              (@GzReadFuel.rd_decomp strerr fuelS) RO_ER RO_LK RO_RD RO_SK fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g) gh a gh' H E).
Qed.

Lemma K42_AOK : forall g c, GzCloseRunS.gzclose_ok g -> forall gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzRdOpsM.gzungetc_m strerr (@GzErrorS.gz_error_h) LK DC (ZHooksS.hooksS ZHooksD.G0) (GzRdSFuel.GZ_RD_SFUEL g) fuelS c g gh
    = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof.
  intros g c _ gh a gh' H E.
  exact (aok_of_runkeep _ _ _
           (GzRdOpsKeepS.gzungetc_m_runkeep strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
              (@GzReadFuel.rd_decomp strerr fuelS) RO_ER RO_LK RO_RD RO_SK (GzRdSFuel.GZ_RD_SFUEL g) fuelS c g) gh a gh' H E).
Qed.

Lemma K43_AOK : forall g len, GzCloseRunS.gzclose_ok g -> forall gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzGetsM.gzgets_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr fuelS)
    (ZHooksS.hooksS ZHooksD.G0) (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof.
  intros g len _ gh a gh' H E.
  exact (aok_of_runkeep _ _ _ (GzGetsKeepS.gzgets_m_runkeep_rd strerr fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g) gh a gh' H E).
Qed.

Lemma K44_AOK : forall g addr src len, GzCloseRunS.gzclose_ok g -> forall gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzWrite_m.gzwrite_m (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0)) StrError.strerror_m
    g addr src len gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof.
  intros g addr src len _ gh a gh' H E.
  exact (aok_of_runkeep _ _ _ (GzSysKeep.gz_runkeep_gzwrite_m strerr g addr src len) gh a gh' H E).
Qed.

Lemma K45_AOK : forall g addr src size nitems, GzCloseRunS.gzclose_ok g -> forall gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzPut_m.gzfwrite_m (ZHooksS.hooksS ZHooksD.G0) g addr src size nitems gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof.
  intros g addr src size nitems _ gh a gh' H E.
  exact (aok_of_runkeep _ _ _ (GzSysKeepW.gz_runkeep_gzfwrite_m g addr src size nitems) gh a gh' H E).
Qed.

Lemma K46_AOK : forall g addr c, GzCloseRunS.gzclose_ok g -> forall gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzPut_m.gzputc_m (ZHooksS.hooksS ZHooksD.G0) g addr c gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof.
  intros g addr c _ gh a gh' H E.
  exact (aok_of_runkeep _ _ _ (GzSysKeepW.gz_runkeep_gzputc_m g addr c) gh a gh' H E).
Qed.

 
 
 
Lemma keeps_sysok_35_46_ok :
  GzSetparamsRun.gzsetparams_run_stmt -> GzRdRun39.gzread_run_stmt -> GzRdDinvS.gzfread_run_stmt ->
  GzRdDinvS.gzgetc_run_stmt -> GzRdDinvS.gzungetc_run_stmt -> GzGetsDinv43S.gzgets_run_stmt ->
  GzWriteRun.gzwrite_run_stmt -> GzPutRun.gzfwrite_run_stmt -> GzPutRun.gzputc_run_stmt ->
  forall sc k, (35 <= k <= 46)%N ->
    SysOkD.keeps_sysok (fun d => (dinv d /\ arm_room d /\ DPRE d) /\ SysOkD.sys_ok (zt_sys (d_t d)))
      (ZArmsModelS.ZSTEPS sc k).
Proof.
  intros SP RD FR GC UG GS WR FW PC sc k Hk.
  apply (SysOkD.keeps_sysok_mono (fun d => (dinv d /\ arm_room d /\ DPRE d) /\ AOK (zt_sys (d_t d)))).
  - exact (SysOkGzA.keeps_sysok_35_46 AOK KGZ_AOK K35_AOK K36_AOK K38_AOK K39_AOK K40_AOK K41_AOK K42_AOK K43_AOK
             K44_AOK K45_AOK K46_AOK SP RD FR GC UG GS WR FW PC sc k Hk).
  - intros d [H [_ HA]]. exact (conj H HA).
Qed.

 
 
 
Lemma K53_AOK : forall (g : GzStateS.gzst) gh a gh', AOK (ZHooksS.gs_sys gh) ->
  ZIface.sbind (ZHooksS.gh_lseek (ZHooksS.hooksS ZHooksD.G0) (GzStateS.gz_fd g) 0 1)
               (fun o => ZIface.sret (GzqS.gzoffset_m g o)) gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof.
  intros g gh a gh' H E.
  exact (aok_of_sysreach
           (fun hk => ZIface.sbind (ZHooksS.gh_lseek hk (GzStateS.gz_fd g) 0 1) (fun o => ZIface.sret (GzqS.gzoffset_m g o)))
           (SysReach.gz_sysreach_bind _ (fun o _ => ZIface.sret (GzqS.gzoffset_m g o))
              (SysReach.gz_sysreach_lseek (GzStateS.gz_fd g) 0 1) (fun o => SysReach.gz_sysreach_ret _))
           gh a gh' H E).
Qed.

Lemma K56_AOK : forall (g : GzStateS.gzst) gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzqM.gzclearerr_hm (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof. intros g gh a gh' H E. exact (aok_of_runkeep _ _ _ (GzSysKeepW.gz_runkeep_gzclearerr_hm g) gh a gh' H E). Qed.

Lemma K55_AOK : forall (g : GzStateS.gzst) gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzqM.gzdirect_hm (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof. intros g gh a gh' H E. exact (aok_of_runkeep _ _ _ (GzSysKeepW.gz_runkeep_gzdirect_hm g) gh a gh' H E). Qed.

Lemma K49_AOK : forall (g : GzStateS.gzst) fl gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzFlushM.gzflush_m (ZHooksS.hooksS ZHooksD.G0) g fl gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof. intros g fl gh a gh' H E. exact (aok_of_runkeep _ _ _ (GzSysKeepW.gz_runkeep_gzflush_m g fl) gh a gh' H E). Qed.

Lemma K50_AOK : forall (g : GzStateS.gzst) off wh gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzSeekM.gzseek_m (ZHooksS.hooksS ZHooksD.G0) g off wh gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof. intros g off wh gh a gh' H E. exact (aok_of_runkeep _ _ _ (GzSeekKeepS.gzseek_m_runkeep g off wh) gh a gh' H E). Qed.

Lemma K51_AOK : forall (g : GzStateS.gzst) gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzSeekM.gzrewind_m (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof. intros g gh a gh' H E. exact (aok_of_runkeep _ _ _ (GzSeekKeepS.gzrewind_m_runkeep g) gh a gh' H E). Qed.

Lemma K47_AOK : forall (g : GzStateS.gzst) addr cs gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzPut_m.gzputs_m (ZHooksS.hooksS ZHooksD.G0) g addr cs gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof. intros g addr cs gh a gh' H E. exact (aok_of_runkeep _ _ _ (GzSysKeepW.gz_runkeep_gzputs_m g addr cs) gh a gh' H E). Qed.

Lemma K48_AOK : forall (g : GzStateS.gzst) fmt args gh a gh', AOK (ZHooksS.gs_sys gh) ->
  GzPrintf_m.gzprintf_x (ZHooksS.hooksS ZHooksD.G0) g fmt args gh = Prog.MRet (a, gh') -> AOK (ZHooksS.gs_sys gh').
Proof.
  intros g fmt args gh a gh' H E. exact (aok_of_runkeep _ _ _ (GzSysKeepW.gz_runkeep_gzprintf_x g fmt args) gh a gh' H E).
Qed.

 
 
 
Lemma keeps_sysok_47_58_ok :
  GzPutRun.gzputs_run_stmt -> GzPrintfRun.gzprintf_run_stmt -> GzWriteRun.gz_comp_run_L_stmt ->
  GzWriteRun.gz_zero_run_fine_stmt -> GzReadRun.gz_look_runB_stmt -> GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc k, (47 <= k <= 58)%N ->
    SysOkD.keeps_sysok (fun d => (dinv d /\ arm_room d /\ DPRE d) /\ SysOkD.sys_ok (zt_sys (d_t d)))
      (ZArmsModelS.ZSTEPS sc k).
Proof.
  intros PUTS PRINTF COMP ZERO LOOK CLOSE sc k Hk.
  apply (SysOkD.keeps_sysok_mono (fun d => (dinv d /\ arm_room d /\ DPRE d) /\ AOK (zt_sys (d_t d)))).
  - refine (SysOkGzB.keeps_sysok_47_58 AOK _ _ _ _ _ _ _ _ _ PUTS PRINTF COMP ZERO LOOK CLOSE sc k Hk).
    all: first [ exact K53_AOK | exact K56_AOK | exact K55_AOK | exact K49_AOK | exact K50_AOK | exact K51_AOK
               | exact KGZ_AOK | exact K47_AOK | exact K48_AOK ].
  - intros d [H [_ HA]]. exact (conj H HA).
Qed.

 
 
 
Definition keeps_sysok_35_58_stmt : Prop :=
  forall sc k, (35 <= k <= 58)%N ->
    SysOkD.keeps_sysok (fun d => (dinv d /\ arm_room d /\ DPRE d) /\ SysOkD.sys_ok (zt_sys (d_t d)))
      (ZArmsModelS.ZSTEPS sc k).

Theorem keeps_sysok_35_58 :
  GzSetparamsRun.gzsetparams_run_stmt -> GzRdRun39.gzread_run_stmt -> GzRdDinvS.gzfread_run_stmt ->
  GzRdDinvS.gzgetc_run_stmt -> GzRdDinvS.gzungetc_run_stmt -> GzGetsDinv43S.gzgets_run_stmt ->
  GzWriteRun.gzwrite_run_stmt -> GzPutRun.gzfwrite_run_stmt -> GzPutRun.gzputc_run_stmt ->
  GzPutRun.gzputs_run_stmt -> GzPrintfRun.gzprintf_run_stmt -> GzWriteRun.gz_comp_run_L_stmt ->
  GzWriteRun.gz_zero_run_fine_stmt -> GzReadRun.gz_look_runB_stmt -> GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  keeps_sysok_35_58_stmt.
Proof.
  intros SP RD FR GC UG GS WR FW PC PUTS PRINTF COMP ZERO LOOK CLOSE sc k Hk.
  destruct (N.leb_spec k 46) as [L|L].
  - exact (keeps_sysok_35_46_ok SP RD FR GC UG GS WR FW PC sc k ltac:(lia)).
  - exact (keeps_sysok_47_58_ok PUTS PRINTF COMP ZERO LOOK CLOSE sc k ltac:(lia)).
Qed.
