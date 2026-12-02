(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk GzStateS GzRunS GzRunFacts GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD SysWfKeepD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD SysWfKillD SysOkKillD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BudKeepC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysWfSysSA ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokCapsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require FileCalls FileLeaves DriverWalk RepeatSystem.
Local Open Scope Z_scope.
#[local] Abbreviation ds := (dstate aptr zt zobj).
#[local] Abbreviation md := (MD PStateA aptr zt zobj).
Definition file (d : ds) := SysOkD.sys_ok (zt_sys (d_t d)).
Definition entry (d : ds) := file d /\ okg d.
Definition last {A} (m : md A) := dT entry m (fun _ => file).
Lemma from_KW {A} (m : md A) : KW SysOkD.sys_ok m -> last m.
Proof. intros W. eapply dT_conseq; [exact W|intros; assumption|intros x d [S _]; exact S]. Qed.
Lemma fixed {A} (m : md A) : SysWfSysSA.TKA m -> dT file m (fun _ => file).
Proof. intros T d st W. eapply Keeps.tall_mono; [exact (T (d_t d) d st eq_refl)|].
  intros [[a d'] st'] E. cbn [fst snd] in *. unfold file in *. now rewrite E. Qed.
Lemma keep {A B} (m : md A) (f : A -> md B) : KW SysOkD.sys_ok m -> (forall x, last (f x)) -> last (bindD m f).
Proof. intros M F. exact (dT_bind m f entry (fun _ => entry) (fun _ => file) M F). Qed.
Lemma stable : BudKeepC.tri entry.
Proof. intros d d' [W O] Eh Et _. split; [unfold file in *; now rewrite Et|exact (okg_eqh _ _ Eh O)]. Qed.
Lemma hget kind : dT entry (@dsl_hget PStateA aptr zt zobj Lz kind)
  (fun w d => entry d /\ forall i e g, w=Some(i,e) -> h_p e=Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g).
Proof. eapply dT_conseq; [apply (BudKeepC.dT_hget_e entry kind stable)|auto|].
  intros w d [S Eq]. split; [exact S|]. intros i e g -> O. apply (proj2 S i). now rewrite Eq. Qed.
Lemma handle : dT entry (@ArmsGzqS.gzq_handle PStateA aptr)
  (fun h d => entry d /\ forall i n g, h=Some(i,n,g) -> GzCloseRunS.gzclose_ok g).
Proof. unfold ArmsGzqS.gzq_handle. eapply dT_bind; [apply hget|intros [[i e]|]].
  - destruct (h_p e) as [o|] eqn:E; [destruct o|].
    all: apply dT_ret; intros d [S K]; split; [exact S|].
    all: intros s n g' P; try discriminate. injection P as <- <- <-. eapply K; [reflexivity|exact E].
  - apply dT_ret. intros d [S _]. split; [exact S|discriminate].
Qed.
Section Files.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation dm := (amallocD resv).
  #[local] Abbreviation ko := (KW SysOkD.sys_ok (St:=PStateA) (ptr:=aptr)).
  #[local] Abbreviation KILL := (z_killS (zkillD_def dm afreeD) (zkillD_inf dm afreeD) (zkillD_gz dm afreeD)).
  Lemma leaf sc k : last (DriverWalk.arm resv sc k) -> FileLeaves.keeps_file resv sc k.
  Proof. intros H X. eapply dT_conseq; [exact H|intros d (C & _ & S & _)|auto].
    split; [exact S|apply RepeatSystem.closable; exact (MokCapsSA.cp_okh _ _ _ C)]. Qed.
  Lemma install kind p n : last (dsl_hput Lz KILL kind p n).
  Proof.
    unfold dsl_hput, DslPrimD.ret, DslPrimD.modify. apply keep; [apply KW_of_KHS, KHS_choice|intros i].
    apply keep; [apply SysWfKillD.KW_hclear, SysOkKillD.KW_zkill_gz_okD|intros].
    eapply dT_bind with (R:=fun _ => file); [apply dT_modify; intros d [W O]; exact W|intros; apply dT_ret; auto].
  Qed.
  Lemma runL {A} n j m own (P : A -> list N -> Prop) :
    GzRunFacts.gz_runL n j ZHooksD.G0 m own P ->
    (forall gh a gh', SysAbsentOk.sys_absent_ok (ZHooksS.gs_sys gh) ->
       m (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (a,gh') -> SysAbsentOk.sys_absent_ok (ZHooksS.gs_sys gh')) ->
    ko (ZHooksS.zliftS dm afreeD ZHooksD.G0 m).
  Proof.
    intros R Abs. apply SysWfKillD.KW_zliftS. intros gh a gh' L [W S] E.
    destruct (GzRunFacts.gz_runS_of_runL _ _ _ _ _ _ R gh L W) as (a0 & gh0 & E0 & _ & _ & _ & _ & _ & _ & _ & W0 & _).
    rewrite E in E0. injection E0 as <- <-. exact (conj W0 (Abs _ _ _ S E)).
  Qed.
End Files.
Ltac read H := eapply keep; [apply KW_of_KHS, H|intros ?].
Ltac skip := apply from_KW, KW_ret.
Ltac note := unfold znote; read (@KHS_note PStateA aptr).
