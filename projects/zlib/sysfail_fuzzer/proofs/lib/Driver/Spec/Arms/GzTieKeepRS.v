(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzOpenM GzDopenM GzBufferS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzModeTie GzTieD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzOpenArmS GzCfgArmsS ArmsGz4951S ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadArmS GzRdArmsS GzGetsArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSeekM GzSetparamsM GzReadM GzReadFuel GzErrorS GzRdOpsM GzGetsM StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysReach GzSeekKeepS GzReadKeepS GzParamsKeepS GzSysKeep GzRdOpsKeepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsKeepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require Import GzModeTieKeepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export BudKeepD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
 
 
 
Definition mrel (m rw : Z) : Prop :=
  (m = GzStateS.GZ_NONE /\ rw = 0) \/ (m = GzStateS.GZ_READ /\ rw = GZ_R)
  \/ ((m = GzStateS.GZ_WRITE \/ m = GzStateS.GZ_APPEND) /\ rw = GZ_W).

Lemma scan_rel : forall s g gm rw, GzStateS.gz_scan s g = Some gm -> mrel (GzStateS.gm_mode g) rw ->
  mrel (GzStateS.gm_mode gm)
       (fold_left (fun rw ch => if ch =? 114 then GZ_R else if (ch =? 119) || (ch =? 97) then GZ_W else rw) s rw).
Proof.
  induction s as [|c s IH]; intros g gm rw E R; cbn [GzStateS.gz_scan fold_left] in E |- *.
  - injection E as E1. subst gm. exact R.
  - destruct ((48 <=? c) && (c <=? 57)) eqn:D.
    + apply andb_prop in D as [D1 D2]. apply Z.leb_le in D1. apply Z.leb_le in D2.
      rewrite (proj2 (Z.eqb_neq c 114) ltac:(lia)), (proj2 (Z.eqb_neq c 119) ltac:(lia)), (proj2 (Z.eqb_neq c 97) ltac:(lia)).
      cbn [orb]. exact (IH _ _ _ E R).
    + destruct (c =? 114) eqn:R1.
      { apply (IH _ _ _ E). right. left. split; reflexivity. }
      destruct (c =? 119) eqn:R2.
      { apply (IH _ _ _ E). right. right. split; [left; reflexivity| reflexivity]. }
      destruct (c =? 97) eqn:R3.
      { apply (IH _ _ _ E). right. right. split; [right; reflexivity| reflexivity]. }
      cbn [orb]. destruct (c =? 43); [discriminate E|].
      repeat match type of E with
             | context [if (c =? ?k) then _ else _] => destruct (c =? k)
             end; exact (IH _ _ _ E R).
Qed.

 
Lemma mode_of_rel : forall s gm, GzStateS.gz_mode_of s = Some gm ->
  (GzStateS.gm_mode gm = GzStateS.GZ_READ /\ ZArmsD.gz_rw s = GZ_R)
  \/ (GzStateS.gm_mode gm <> GzStateS.GZ_READ /\ ZArmsD.gz_rw s = GZ_W).
Proof.
  intros s gm E. unfold GzStateS.gz_mode_of in E. destruct (GzStateS.gz_scan s GzStateS.gm_init) as [g|] eqn:Es; [| discriminate E].
  pose proof (scan_rel s GzStateS.gm_init g 0 Es (or_introl (conj eq_refl eq_refl))) as Rg.
  unfold ZArmsD.gz_rw.
  destruct (GzStateS.gm_mode g =? GzStateS.GZ_NONE) eqn:N; [discriminate E|]. apply Z.eqb_neq in N.
  destruct (GzStateS.gm_mode g =? GzStateS.GZ_READ) eqn:Rd.
  - apply Z.eqb_eq in Rd.
    destruct Rg as [[M W]|[[M W]|[M W]]]; [exfalso; exact (N M)| | destruct M as [M|M]; rewrite Rd in M; discriminate M].
    destruct (GzStateS.gm_direct g =? 1); [discriminate E|].
    destruct (GzStateS.gm_direct g =? 0); injection E as E1; subst gm; left; split; [reflexivity| exact W| exact Rd| exact W].
  - apply Z.eqb_neq in Rd.
    destruct Rg as [[M W]|[[M W]|[M W]]]; [exfalso; exact (N M)| exfalso; exact (Rd M)|].
    destruct (GzStateS.gm_direct g =? -1); [discriminate E|]. injection E as E1. subst gm. right. split; [exact Rd| exact W].
Qed.

 
Definition n_of (mode : list Z) : Z := let rw := ZArmsD.gz_rw mode in if rw =? 0 then GZ_R else rw.

Lemma n_of_ok : forall mode gm self pblk path fd st, GzStateS.gz_mode_of mode = Some gm ->
  ZtInvGzU.gz_mode_n (GzStateS.gz_opened self pblk path gm fd st) (n_of mode).
Proof.
  intros mode gm self pblk path fd st E. unfold ZtInvGzU.gz_mode_n, n_of, GzStateS.gz_opened. cbn [GzStateS.gz_mode].
  destruct (mode_of_rel mode gm E) as [[M W]|[M W]]; rewrite W.
  - rewrite M. left. split; reflexivity.
  - rewrite (proj2 (Z.eqb_neq _ _) M). right. split; reflexivity.
Qed.

 
 
 
Lemma sbind_inv : forall {St A B} (m : ZIface.SM St A) (f : A -> ZIface.SM St B) s b s',
  ZIface.sbind m f s = Prog.MRet (b, s') -> exists a s1, m s = Prog.MRet (a, s1) /\ f a s1 = Prog.MRet (b, s').
Proof.
  intros St A B m f s b s' H. unfold ZIface.sbind in H.
  destruct (m s) as [[a s1]|bs k|c|k]; cbn in H; try discriminate H. exists a, s1. split; [reflexivity| exact H].
Qed.

 
Definition OKR (n : Z) (r : option GzStateS.gzst) : Prop := forall g, r = Some g -> ZtInvGzU.gz_mode_n g n.

Lemma sret_none_OKR : forall {St} n (s : St) r s', ZIface.sret None s = Prog.MRet (r, s') -> OKR n r.
Proof. intros St n s r s' E. unfold ZIface.sret in E. injection E as Er Es. subst r. intros g Eg. discriminate Eg. Qed.

Lemma free_none_OKR : forall {G} (hk : ZHooksS.gzhooks G) b n s r s',
  ZIface.sbind (ZHooksS.gh_free hk b) (fun _ => ZIface.sret None) s = Prog.MRet (r, s') -> OKR n r.
Proof.
  intros G hk b n s r s' E. destruct (sbind_inv _ _ _ _ _ E) as (u & s1 & _ & E1). exact (sret_none_OKR n s1 r s' E1).
Qed.

Lemma gz_open_tail_ok : forall {G} (hk : ZHooksS.gzhooks G) self pblk path gm fd s r s' (P : option GzStateS.gzst -> Prop),
  (forall st, P (Some (GzStateS.gz_opened self pblk path gm fd st))) ->
  GzOpenM.gz_open_tail hk self pblk path gm fd s = Prog.MRet (r, s') -> P r.
Proof.
  intros G hk self pblk path gm fd s r s' P HP E. unfold GzOpenM.gz_open_tail in E.
  destruct (GzStateS.gm_mode gm =? GzStateS.GZ_APPEND).
  - destruct (sbind_inv _ _ _ _ _ E) as (u & s1 & _ & E1). unfold ZIface.sret in E1. injection E1 as Er Es. subst r. apply HP.
  - destruct (GzStateS.gm_mode gm =? GzStateS.GZ_READ).
    + destruct (sbind_inv _ _ _ _ _ E) as (u & s1 & _ & E1). unfold ZIface.sret in E1. injection E1 as Er Es. subst r. apply HP.
    + unfold ZIface.sret in E. injection E as Er Es. subst r. apply HP.
Qed.

Lemma gz_open_m_ok : forall {G} (hk : ZHooksS.gzhooks G) path fd mode s r s',
  GzOpenM.gz_open_m hk path fd mode s = Prog.MRet (r, s') -> OKR (n_of mode) r.
Proof.
  intros G hk path fd mode s r s' E. unfold GzOpenM.gz_open_m in E.
  destruct (sbind_inv _ _ _ _ _ E) as (r1 & s1 & _ & E1). clear E. cbv beta in E1.
  destruct r1 as [[self x]|]; [| exact (sret_none_OKR _ s1 r s' E1)].
  destruct (GzStateS.gz_mode_of mode) as [gm|] eqn:Em; [| exact (free_none_OKR hk self _ s1 r s' E1)].
  destruct (sbind_inv _ _ _ _ _ E1) as (r2 & s2 & _ & E2). clear E1. cbv beta in E2.
  destruct r2 as [[pblk y]|]; [| exact (free_none_OKR hk self _ s2 r s' E2)].
  assert (HP : forall fd0 st, OKR (n_of mode) (Some (GzStateS.gz_opened self pblk path gm fd0 st))).
  { intros fd0 st g Eg. injection Eg as Eg. subst g. exact (n_of_ok mode gm self pblk path fd0 st Em). }
  destruct (fd =? -1).
  - destruct (sbind_inv _ _ _ _ _ E2) as (fd' & s3 & _ & E3). cbv beta in E3.
    destruct (fd' =? -1).
    + destruct (sbind_inv _ _ _ _ _ E3) as (u & s4 & _ & E4). exact (free_none_OKR hk self _ s4 r s' E4).
    + exact (gz_open_tail_ok hk self pblk path gm fd' s3 r s' _ (HP fd') E3).
  - destruct (sbind_inv _ _ _ _ _ E2) as (u & s3 & _ & E3).
    exact (gz_open_tail_ok hk self pblk path gm fd s3 r s' _ (HP fd) E3).
Qed.

Lemma gzopen_m_ok : forall {G} (hk : ZHooksS.gzhooks G) path mode s r s',
  GzOpenM.gzopen_m hk path mode s = Prog.MRet (r, s') -> OKR (n_of mode) r.
Proof. intros G hk path mode s r s' E. exact (gz_open_m_ok hk path (-1) mode s r s' E). Qed.

Lemma gzdopen_m_ok : forall {G} (hk : ZHooksS.gzhooks G) fd mode s r s',
  GzDopenM.gzdopen_m hk fd mode s = Prog.MRet (r, s') -> OKR (n_of mode) r.
Proof.
  intros G hk fd mode s r s' E. unfold GzDopenM.gzdopen_m in E.
  destruct (fd <? 0); [exact (sret_none_OKR _ s r s' E)|].
  destruct (sbind_inv _ _ _ _ _ E) as (r1 & s1 & _ & E1). clear E. cbv beta in E1.
  destruct r1 as [[pb x]|]; [| exact (sret_none_OKR _ s1 r s' E1)].
  destruct (sbind_inv _ _ _ _ _ E1) as (g0 & s2 & E2 & E3). cbv beta in E3.
  destruct (sbind_inv _ _ _ _ _ E3) as (u & s3 & _ & E4). unfold ZIface.sret in E4. injection E4 as Er Es. subst r.
  exact (gz_open_m_ok hk _ fd mode s1 g0 s2 E2).
Qed.

 
 
 
Section TieF.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variable L : dsl_limits.
  #[local] Abbreviation KILL := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).

   
  Lemma dT_and_pure : forall {A} (C : Prop) (P : DS -> Prop) (m : MD A) Q, (C -> dT P m Q) -> dT (fun d => P d /\ C) m Q.
  Proof. intros A C P m Q H d s [Hp Hc]. exact (H Hc d s Hp). Qed.

  Lemma KG_extras : forall k, KG (ZArmsD.gz_extrasD (St:=St) (ptr:=ptr) k).
  Proof.
    induction k as [|k IH]; cbn [ZArmsD.gz_extrasD]; [kg_tac|].
    apply KG_bind; [apply KH_KG, KH_choice| intros c]. apply KG_bind; [exact IH| intros t]. kg_tac.
  Qed.

   
  Lemma dT_gz_modeD : dT TIE (ZArmsD.gz_modeD (St:=St) (ptr:=ptr)) (fun mr d => TIE d /\ snd mr = ZArmsD.gz_rw (fst mr)).
  Proof.
    unfold ZArmsD.gz_modeD.
    eapply dT_bind; [apply KG_T; kg_tac| intros b]. eapply dT_bind; [apply KG_T; kg_tac| intros nx].
    eapply dT_bind; [apply KG_T, KG_extras| intros xs]. cbv zeta. unfold DslPrimD.ret.
    apply dT_ret. intros d T. split; [exact T| reflexivity].
  Qed.

   
  Lemma dT_zliftS_TIE : forall {A} garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (V : A -> Prop),
    (forall (d : DS) a gh, m (ZHooksS.hooksS garb) (ZHooksS.gs0 d) = Prog.MRet (a, gh) -> V a) ->
    dT TIE (ZHooksS.zliftS dmalloc dfree garb m) (fun a d => TIE d /\ V a).
  Proof.
    intros A garb m V HV. unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify.
    eapply dT_bind with (R := fun a d => a = d /\ TIE d); [apply dT_get; intros d T; split; [reflexivity| exact T]| intros d1].
    destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1)) as [[a gh]|? ?|?|?] eqn:Em; try apply dT_unr.
    apply dT_at. intros d0 [<- T1]. pose proof (HV d1 a gh Em) as Va.
    eapply dT_bind with (R := fun _ => TIE);
      [eapply dT_conseq; [apply KG_T, KH_KG, KH_replay| intros d ->; exact T1| intros u d T; exact T]| intros u].
    eapply dT_bind with (R := fun _ => TIE); [apply dT_modify; intros d T; destruct d; exact T| intros w].
    apply dT_ret. intros d T. split; [exact T| exact Va].
  Qed.

   
  Lemma KG_hput_gz : forall g n, ZtInvGzU.gz_mode_n g n -> KG (dsl_hput (St:=St) L KILL K_GZ (Some (ZO_gz g)) n).
  Proof.
    intros g n Hn. unfold dsl_hput, DslPrimD.ret, DslPrimD.modify.
    apply KG_bind; [apply KH_KG, KH_choice| intros slot].
    apply KG_bind; [apply KG_hclear| intros _].
    apply KG_bind; [apply (KG_modify_set slot (fun _ => {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := n |})); intros _;
                    exact (ZtInvGzU.gz_slot_mode_ok_new {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := n |} g eq_refl Hn)|
                    intros _].
    apply KH_KG, KH_ret.
  Qed.
End TieF.

 
 
 
Section ArmsF.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  Lemma T_op35 : dT TIE (@GzOpenArmS.op_gz_open St ptr dmalloc dfree get_so set_so) (fun _ => TIE).
  Proof.
    unfold GzOpenArmS.op_gz_open.
    eapply dT_bind; [apply KG_T; kg_tac| intros pc]. destruct pc as [l|]; [| apply KG_T; kg_tac]. cbv zeta.
    eapply dT_bind; [apply dT_gz_modeD| intros [mode rw]]. cbv beta iota.
    apply dT_and_pure. intros Erw. cbn [fst snd] in Erw. subst rw.
    eapply dT_bind; [apply (dT_zliftS_TIE dmalloc dfree _ _ (OKR (n_of mode)));
                     intros d a gh E; exact (gzopen_m_ok _ _ _ _ a gh E)| intros r].
    apply dT_and_pure. intros Vr.
    eapply dT_bind; [apply KG_T; kg_tac| intros t]. eapply dT_bind; [apply KG_T; kg_tac| intros u].
    destruct r as [g|]; [| apply KG_T; kg_tac].
    eapply dT_bind; [apply KG_T, KG_hput_gz, (Vr g eq_refl)| intros w]. apply KG_T; kg_tac.
  Qed.

  Lemma T_op36 : dT TIE (@GzCfgArmsS.op_gz_dopen St ptr dmalloc dfree get_so set_so) (fun _ => TIE).
  Proof.
    unfold GzCfgArmsS.op_gz_dopen.
    eapply dT_bind; [apply KG_T; kg_tac| intros src]. eapply dT_bind; [apply KG_T; kg_tac| intros fdo].
    destruct fdo as [fd|]; [| apply KG_T; kg_tac].
    eapply dT_bind; [apply dT_gz_modeD| intros [mode rw]]. cbv beta iota.
    apply dT_and_pure. intros Erw. cbn [fst snd] in Erw. subst rw.
    eapply dT_bind; [apply (dT_zliftS_TIE dmalloc dfree _ _ (OKR (n_of mode)));
                     intros d a gh E; exact (gzdopen_m_ok _ _ _ _ a gh E)| intros r].
    apply dT_and_pure. intros Vr.
    eapply dT_bind; [apply KG_T; kg_tac| intros u].
    destruct r as [g|]; [| apply KG_T; kg_tac].
    eapply dT_bind; [apply KG_T, KG_hput_gz, (Vr g eq_refl)| intros w]. apply KG_T; kg_tac.
  Qed.
End ArmsF.

 
 
 
 
Ltac k_nongz := solve [eapply dT_conseq; [apply KG_T; kg_tac| intros ? S; exact (TS_TIE _ _ _ S)| intros ? ? T; exact T]].

 
Definition MKEEP {X : Type} (md : Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (X * GzStateS.gzst)) : Prop :=
  forall garb gh a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> GzStateS.gz_mode (snd a) = md.

Lemma gzbuffer_m_mode : forall g sz, GzStateS.gz_mode (snd (GzBufferS.gzbuffer_m g sz)) = GzStateS.gz_mode g.
Proof. intros g sz. unfold GzBufferS.gzbuffer_m. cbn [snd]. destruct (_ =? 0); reflexivity. Qed.

Section ArmsK.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  Lemma T_op37 : dT TIE (@GzCfgArmsS.op_gz_buffer St ptr get_so set_so) (fun _ => TIE).
  Proof.
    unfold GzCfgArmsS.op_gz_buffer.
    eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]]; cbv beta iota; [| apply KG_T; kg_tac].
    eapply dT_bind; [apply KH_TS, KH_choice| intros sel].
    destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; try k_nongz.
    cbv zeta. pose proof (gzbuffer_m_mode g (nthN sel GzCfgArmsS.GZ_BUFFER_SIZES 0)) as Mg.
    destruct (GzBufferS.gzbuffer_m g (nthN sel GzCfgArmsS.GZ_BUFFER_SIZES 0)) as [r g'] eqn:Eb. cbn [snd] in Mg.
    unfold DslPrimD.modify.
    eapply dT_bind; [apply (dT_refile_TS slot e g g' K_GZ Ep Mg)| intros u]. apply KG_T; kg_tac.
  Qed.

   
  Ltac k_lift HK g :=
    eapply dT_bind;
      [apply (dT_zliftS_TS dmalloc dfree _ _ _ _ (fun a => GzStateS.gz_mode (snd a) = GzStateS.gz_mode g));
       intros ? ? ? _ E; eapply HK; exact E| ].
  Ltac k_tail :=
    cbv beta iota; apply dT_and_pure; intros ?Mg; cbn [snd] in Mg;
    unfold ZArmsGen.hstore, DslPrimD.modify;
    eapply dT_bind; [apply (dT_refile_TS _ _ _ _ K_GZ ltac:(eassumption) Mg)| intros ?]; apply KG_T; kg_tac.
   
  Ltac k_lift_refile HK g := k_lift HK g; intros [? ?]; k_tail.
  Ltac k_lift_refile2 HK g := k_lift HK g; intros [[? ?] ?]; k_tail.

  Lemma T_op50_of : (forall g off whence, MKEEP (GzStateS.gz_mode g) (fun hk => GzSeekM.gzseek_m hk g off whence)) ->
    dT TIE (@ArmsGz4951S.op_gz_seek St ptr dmalloc dfree get_so set_so) (fun _ => TIE).
  Proof.
    intros HK. unfold ArmsGz4951S.op_gz_seek.
    eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]]; cbv beta iota; [| apply KG_T; kg_tac].
    eapply dT_bind; [apply KH_TS, KH_choice| intros wh]. eapply dT_bind; [apply KH_TS, KH_choice| intros offsel].
    eapply dT_bind; [apply KH_TS, KH_u16| intros mag]. cbv zeta.
    destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; try k_nongz.
    k_lift_refile HK g.
  Qed.

  Lemma T_op51_of : (forall g, MKEEP (GzStateS.gz_mode g) (fun hk => GzSeekM.gzrewind_m hk g)) ->
    dT TIE (@ArmsGz4951S.op_gz_rewind St ptr dmalloc dfree get_so set_so) (fun _ => TIE).
  Proof.
    intros HK. unfold ArmsGz4951S.op_gz_rewind.
    eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]]; cbv beta iota; [| apply KG_T; kg_tac].
    destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; try k_nongz.
    k_lift_refile HK g.
  Qed.

  Lemma T_op38_of : forall (strerror_m : Z -> list Z)
      (gz_error_h : forall {G : Type}, ZHooksS.gzhooks G -> GzStateS.gzst -> Z -> option (list Z) -> ZIface.SM G GzStateS.gzst),
    (forall g level strategy, MKEEP (GzStateS.gz_mode g)
       (fun hk => GzSetparamsM.gzsetparams_m hk (gz_error_h hk) strerror_m g level strategy)) ->
    dT TIE (@GzCfgArmsS.op_gz_setparams St ptr dmalloc dfree get_so set_so strerror_m (@gz_error_h)) (fun _ => TIE).
  Proof.
    intros strerror_m gz_error_h HK. unfold GzCfgArmsS.op_gz_setparams.
    eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]]; cbv beta iota; [| apply KG_T; kg_tac].
    eapply dT_bind; [apply KH_TS, KH_choice| intros lv]. eapply dT_bind; [apply KH_TS, KH_choice| intros sv]. cbv zeta.
    destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; try k_nongz.
    k_lift_refile HK g.
  Qed.

  Lemma T_op39_of :
    (forall len g, MKEEP (GzStateS.gz_mode g)
       (fun hk => GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
                    (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
                    GzReadM.GZ_RD_FUEL len g)) ->
    dT TIE (@GzReadArmS.op_gz_read St ptr dmalloc dfree get_so set_so) (fun _ => TIE).
  Proof.
    intros HK. unfold GzReadArmS.op_gz_read.
    eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]]; cbv beta iota; [| apply KG_T; kg_tac].
    eapply dT_bind; [apply KH_TS, KH_bounded| intros b]. eapply dT_bind; [apply KH_TS, KH_flag| intros keepit].
    destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; try k_nongz. cbv zeta.
    k_lift_refile2 HK g.
  Qed.

  Section RdOps.
    Variable strerror_m : Z -> list Z.
    Variable gz_error_h :
      forall {G : Type}, ZHooksS.gzhooks G -> GzStateS.gzst -> Z -> option (list Z) -> ZIface.SM G GzStateS.gzst.
    Variable gz_look_m : forall {G : Type}, ZHooksS.gzhooks G -> GzStateS.gzst -> ZIface.SM G (Z * GzStateS.gzst).
    Variable gz_decomp_m : forall {G : Type}, ZHooksS.gzhooks G -> GzStateS.gzst -> GzReadM.gz_target -> Z ->
                                              ZIface.SM G (Z * list Z * GzStateS.gzst).

    Lemma T_op40_of :
      (forall size nitems g, MKEEP (GzStateS.gz_mode g)
         (fun hk => GzRdOpsM.gzfread_m strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m) hk
                      GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL size nitems g)) ->
      dT TIE (@GzRdArmsS.op_gz_fread St ptr dmalloc dfree get_so set_so strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m))
         (fun _ => TIE).
    Proof.
      intros HK. unfold GzRdArmsS.op_gz_fread, GzRdArmsS.gz_of.
      eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]]; cbv beta iota; [| apply KG_T; kg_tac].
      eapply dT_bind; [apply KH_TS, KH_choice| intros size0]. eapply dT_bind; [apply KH_TS, KH_bounded| intros nitems0].
      eapply dT_bind; [apply KH_TS, KH_flag| intros ov].
      destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; try k_nongz. cbv beta iota zeta.
      k_lift_refile2 HK g.
    Qed.

    Lemma T_op41_of :
      (forall (v : N) g, MKEEP (GzStateS.gz_mode g)
         (fun hk => if (v =? 0)%N
                    then GzRdOpsM.gzgetc_macro_m strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m) hk
                           GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL g
                    else GzRdOpsM.gzgetc_m strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m) hk
                           GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL g)) ->
      dT TIE (@GzRdArmsS.op_gz_getc St ptr dmalloc dfree get_so set_so strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m))
         (fun _ => TIE).
    Proof.
      intros HK. unfold GzRdArmsS.op_gz_getc, GzRdArmsS.gz_of.
      eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]]; cbv beta iota; [| apply KG_T; kg_tac].
      eapply dT_bind; [apply KH_TS, KH_choice| intros v].
      destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; try k_nongz. cbv beta iota zeta.
      k_lift_refile HK g.
    Qed.

    Lemma T_op42_of :
      (forall c g, MKEEP (GzStateS.gz_mode g)
         (fun hk => GzRdOpsM.gzungetc_m strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m) hk
                      (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL c g)) ->
      dT TIE (@GzRdArmsS.op_gz_ungetc St ptr dmalloc dfree get_so set_so strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m))
         (fun _ => TIE).
    Proof.
      intros HK. unfold GzRdArmsS.op_gz_ungetc, GzRdArmsS.gz_of.
      eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]]; cbv beta iota zeta; [| apply KG_T; kg_tac].
      eapply dT_bind; [apply KH_TS, KH_bounded| intros b]. cbv zeta.
      destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; try k_nongz. cbv beta iota zeta.
      k_lift_refile HK g.
    Qed.
  End RdOps.

  Lemma T_op43_of :
    (forall len g, MKEEP (GzStateS.gz_mode g)
       (fun hk => GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
                    (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL
                    len g)) ->
    dT TIE (@GzGetsArmS.op_gz_gets St ptr dmalloc dfree get_so set_so) (fun _ => TIE).
  Proof.
    intros HK. unfold GzGetsArmS.op_gz_gets.
    eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]]; cbv beta iota; [| apply KG_T; kg_tac].
    eapply dT_bind; [apply KH_TS, KH_bounded| intros b].
    destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; try k_nongz. cbv zeta.
    k_lift_refile HK g.
  Qed.

   
  Lemma KG_op52 : KG (@ArmsGzqS.op_gz_tell St ptr get_so set_so).
  Proof. unfold ArmsGzqS.op_gz_tell, ArmsGzqS.gzq_handle. kg_tac. Qed.
  Lemma KG_op53 : KG (@ArmsGzqS.op_gz_offset St ptr dmalloc dfree get_so set_so).
  Proof. unfold ArmsGzqS.op_gz_offset, ArmsGzqS.gzq_handle. kg_tac. Qed.
  Lemma KG_op54 : KG (@ArmsGzqS.op_gz_eof St ptr get_so set_so).
  Proof. unfold ArmsGzqS.op_gz_eof, ArmsGzqS.gzq_handle. kg_tac. Qed.
End ArmsK.

 
Lemma MKEEP_of_runkeep : forall {X : Type} md (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (X * GzStateS.gzst)),
  SysReach.gz_runkeep md snd m -> MKEEP md m.
Proof. intros X md m H garb gh a gh' E. exact (proj2 (H garb gh a gh' E)). Qed.

Definition keeps_tie_39_stmt : Prop := GzTieD.keeps_tie PT (@GzReadArmS.op_gz_read PState bptr raw_malloc raw_free ps_so set_so_ps).
Definition keeps_tie_50_stmt : Prop := GzTieD.keeps_tie PT (@ArmsGz4951S.op_gz_seek PState bptr raw_malloc raw_free ps_so set_so_ps).
Definition keeps_tie_51_stmt : Prop := GzTieD.keeps_tie PT (@ArmsGz4951S.op_gz_rewind PState bptr raw_malloc raw_free ps_so set_so_ps).

Definition keeps_tie_38_stmt : Prop :=
  GzTieD.keeps_tie PT
    (@GzCfgArmsS.op_gz_setparams PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)).

Lemma keeps_tie_38 : keeps_tie_38_stmt.
Proof.
  apply dT_TIE_PT. eapply T_op38_of. intros g level strategy. apply MKEEP_of_runkeep.
  exact (GzParamsKeepS.gzsetparams_m_runkeep_of (GzSysKeep.gz_runkeep_gz_zero_m StrError.strerror_m)
           (GzSysKeep.gz_runkeep_gz_comp_m StrError.strerror_m) g level strategy).
Qed.

Lemma keeps_tie_39 : keeps_tie_39_stmt.
Proof.
  apply dT_TIE_PT, T_op39_of. intros len g. apply MKEEP_of_runkeep.
  exact (GzReadKeepS.gzread_m_runkeep_rd StrError.strerror_m GzReadM.GZ_RD_FUEL _ _ _ len g).
Qed.
 
#[local] Abbreviation RD_LOOK := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
#[local] Abbreviation RD_DECOMP := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).

Ltac rd_premises :=
  intros; first [ apply SysReach.gz_runkeep_gz_error_h | apply GzReadKeepS.rd_look_runkeep
                | apply GzReadKeepS.gz_read_m_runkeep_rd | apply GzReadKeepS.gz_skip_m_runkeep_rd ].

Definition keeps_tie_40_stmt : Prop :=
  GzTieD.keeps_tie PT (@GzRdArmsS.op_gz_fread PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m
                         (@GzErrorS.gz_error_h) RD_LOOK RD_DECOMP).
Definition keeps_tie_41_stmt : Prop :=
  GzTieD.keeps_tie PT (@GzRdArmsS.op_gz_getc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m
                         (@GzErrorS.gz_error_h) RD_LOOK RD_DECOMP).
Definition keeps_tie_42_stmt : Prop :=
  GzTieD.keeps_tie PT (@GzRdArmsS.op_gz_ungetc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m
                         (@GzErrorS.gz_error_h) RD_LOOK RD_DECOMP).

Lemma keeps_tie_40 : keeps_tie_40_stmt.
Proof.
  apply dT_TIE_PT. eapply T_op40_of. intros size nitems g. apply MKEEP_of_runkeep.
  eapply GzRdOpsKeepS.gzfread_m_runkeep; rd_premises.
Qed.
Lemma keeps_tie_41 : keeps_tie_41_stmt.
Proof.
  apply dT_TIE_PT. eapply T_op41_of. intros v g. destruct (v =? 0)%N; apply MKEEP_of_runkeep;
    [eapply GzRdOpsKeepS.gzgetc_macro_m_runkeep| eapply GzRdOpsKeepS.gzgetc_m_runkeep]; rd_premises.
Qed.
Lemma keeps_tie_42 : keeps_tie_42_stmt.
Proof.
  apply dT_TIE_PT. eapply T_op42_of. intros c g. apply MKEEP_of_runkeep.
  eapply GzRdOpsKeepS.gzungetc_m_runkeep; rd_premises.
Qed.

Definition keeps_tie_43_stmt : Prop := GzTieD.keeps_tie PT (@GzGetsArmS.op_gz_gets PState bptr raw_malloc raw_free ps_so set_so_ps).

Lemma keeps_tie_43 : keeps_tie_43_stmt.
Proof.
  apply dT_TIE_PT, T_op43_of. intros len g. apply MKEEP_of_runkeep.
  exact (GzGetsKeepS.gzgets_m_runkeep_rd StrError.strerror_m _ _ _ len g).
Qed.

Lemma keeps_tie_50 : keeps_tie_50_stmt.
Proof. apply dT_TIE_PT, T_op50_of. intros g off whence. apply MKEEP_of_runkeep, GzSeekKeepS.gzseek_m_runkeep. Qed.
Lemma keeps_tie_51 : keeps_tie_51_stmt.
Proof. apply dT_TIE_PT, T_op51_of. intros g. apply MKEEP_of_runkeep, GzSeekKeepS.gzrewind_m_runkeep. Qed.

Definition keeps_tie_52_stmt : Prop := GzTieD.keeps_tie PT (@ArmsGzqS.op_gz_tell PState bptr ps_so set_so_ps).
Definition keeps_tie_53_stmt : Prop := GzTieD.keeps_tie PT (@ArmsGzqS.op_gz_offset PState bptr raw_malloc raw_free ps_so set_so_ps).
Definition keeps_tie_54_stmt : Prop := GzTieD.keeps_tie PT (@ArmsGzqS.op_gz_eof PState bptr ps_so set_so_ps).
Lemma keeps_tie_52 : keeps_tie_52_stmt. Proof. apply KG_PT, KG_op52. Qed.
Lemma keeps_tie_53 : keeps_tie_53_stmt. Proof. apply KG_PT, KG_op53. Qed.
Lemma keeps_tie_54 : keeps_tie_54_stmt. Proof. apply KG_PT, KG_op54. Qed.

Definition keeps_tie_37_stmt : Prop := GzTieD.keeps_tie PT (@GzCfgArmsS.op_gz_buffer PState bptr ps_so set_so_ps).
Lemma keeps_tie_37 : keeps_tie_37_stmt. Proof. apply dT_TIE_PT, T_op37. Qed.

Definition keeps_tie_35_stmt : Prop := GzTieD.keeps_tie PT (@GzOpenArmS.op_gz_open PState bptr raw_malloc raw_free ps_so set_so_ps).
Definition keeps_tie_36_stmt : Prop := GzTieD.keeps_tie PT (@GzCfgArmsS.op_gz_dopen PState bptr raw_malloc raw_free ps_so set_so_ps).

Lemma keeps_tie_35 : keeps_tie_35_stmt. Proof. apply dT_TIE_PT, T_op35. Qed.
Lemma keeps_tie_36 : keeps_tie_36_stmt. Proof. apply dT_TIE_PT, T_op36. Qed.
