(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA RTlsA ArmStmtSA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmKitM1SA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetsOperandsA GzipGetsOneCallA GzipGetsOneSiteA.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsOneEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA ZArmsGen.
Module Entry := GzipGetsOneEntryA.
Module Calc := ArmKitM1SA.
Module Op := SA_A43_proof.
Module W := SA_A43_walk.
Module Input := GzipGetsOperandsA.
Module One := GzipGetsOneSiteA.
#[local] Abbreviation lr := LibRepFullA.librepFullA.
#[local] Abbreviation hp := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDA := (MD PStateA AsanCtrl.aptr zt zobj).

Lemma select_range fuel i start (hs:list (handle zobj)) j :
  hscan Lz fuel i start K_GZ hs=Some j -> (j<16)%N.
Proof.
  revert i. induction fuel as [|k IH];intros i pick;cbn [hscan] in pick;[discriminate|].
  destruct (h_kind (nthN _ hs h_empty)=?K_GZ);[injection pick as <-;apply N.mod_lt;discriminate|eapply IH;exact pick].
Qed.
Lemma selector (d:DS) :
  let selected:=Calc.hgetDA K_GZ d in
  snd selected=Input.next d /\
  match fst selected with None=>True | Some (idx,e)=>(idx<16)%N /\ nthN idx (d_h d) h_empty=e end.
Proof.
  unfold Calc.hgetDA. set (choice:=A_hsiteSA.choiceDA (DSL_HANDLES Lz) d).
  assert (eqd:snd choice=Input.next d).
  { unfold choice,A_hsiteSA.choiceDA,A_hsiteS.u8DA,Input.next.
    destruct (d_fe d<=?d_pc d) eqn:e.
    - apply Z.leb_le in e. rewrite (proj2 (Z.ltb_ge _ _) e). destruct d;reflexivity.
    - apply Z.leb_gt in e. rewrite (proj2 (Z.ltb_lt _ _) e);reflexivity. }
  destruct choice as [start dx]. cbn [snd] in eqd. subst dx.
  destruct (hscan _ _ _ _ _ _) eqn:pick;cbn [fst snd];[split;[reflexivity|split;[eapply select_range;exact pick|reflexivity]]|auto].
Qed.

Definition accepted_selection (d:DS) := forall i e g, fst (Calc.hgetDA K_GZ d)=Some (i,e) ->
  h_p e=Some (ZO_gz g) -> GzipGetsOneCallA.accepted g.

Lemma selected_kind d i e : fst (Calc.hgetDA K_GZ d)=Some (i,e) -> h_kind e=K_GZ.
Proof.
  assert (scan:forall fuel start j (hs:list (handle zobj)) n, hscan Lz fuel j start K_GZ hs=Some n ->
     h_kind (nthN n hs h_empty)=K_GZ).
  { induction fuel as [|k IH];intros start j hs n found;cbn [hscan] in found;[discriminate|].
    destruct (Z.eqb_spec (h_kind (nthN ((start+j) mod DSL_HANDLES Lz)%N hs h_empty)) K_GZ) as [matches|];[injection found as <-;exact matches|eapply IH;exact found]. }
  unfold Calc.hgetDA. destruct (A_hsiteSA.choiceDA _ d) as [start dx]. destruct (hscan _ _ _ _ _ _) eqn:pick;[|discriminate].
  cbn [fst]. intro found. injection found as <- <-. eapply scan;exact pick.
Qed.
Lemma ordinary d : accepted_selection d -> Entry.ordinary d.
Proof. intros accept i e g chosen payload. split;[exact (accept i e g chosen payload)|exact (selected_kind d i e chosen)]. Qed.

Definition tail (item:Entry.result) : MDA Z := match item with
  | Some (idx,e,(out,g)) => bindD (ZArmsGen.hstore idx K_GZ (ZO_gz g) (h_n e)) (fun _=>
      bindD (Op.mNT43 1 (match out with None=>1|Some _=>0 end) (GzqS.gz_errnum g) (GzqS.gzeof_m g)) (fun _=>
      match out with None=>retD DSL_LIBERR | Some line=>bindD (Op.mRP43 line) (fun _=>retD DSL_OK) end))
  | None=>retD DSL_SKIP end.

Theorem operation {rc:runConstT} resv d s :
  fst (Input.length_arg d)=1%N -> Entry.ordinary d ->
  ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io 43%N d s=bindD (Entry.prefix resv) tail d s.
Proof.
  intros capacity accepted.
  change (GzGetsArmS.op_gz_gets (amallocD resv) afreeD psa_so set_so_psa d s=bindD (Entry.prefix resv) tail d s).
  unfold GzGetsArmS.op_gz_gets,Entry.prefix. fold Op.mHG43 Op.mBD43.
  unfold bindD,mbind,Op.mHG43,Op.mBD43. rewrite !Calc.dsl_hget_runA. cbn [mret ITree.ebind ITree.bind fst snd].
  pose proof (selector d) as [after slots].
  destruct (Calc.hgetDA K_GZ d) as [picked first] eqn:choice. cbn [fst snd] in *. subst first.
  rewrite !Calc.dsl_bounded_runA. cbn [mret ITree.ebind ITree.bind fst snd]. fold (Input.length_arg d).
  destruct (Input.length_arg d) as [bound dx]. cbn [fst snd] in capacity |- *. subst bound.
  destruct picked as [[i e]|];cbn [fst snd tail retD mret ITree.ebind ITree.bind];[|reflexivity].
  destruct (h_p e) as [obj|] eqn:pay;[destruct obj|];try reflexivity.
  assert (chosen:fst (Calc.hgetDA K_GZ d)=Some (i,e)) by now rewrite choice.
  pose proof (proj1 (accepted i e g chosen pay)) as normal.
  pose proof (One.model resv g dx s normal) as value.
  rewrite value. unfold Op.mGG43 in value;rewrite value. reflexivity.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Pf Require A_A04_cur.
Lemma same_slot dx i e g : dinv dx -> (i<16)%N -> nthN i (d_h dx) h_empty=e ->
  h_p e=Some (ZO_gz g) -> h_kind e=K_GZ -> Op.hs43 dx i g (h_n e)=dx.
Proof.
  intros inv index selected payload kind.
  assert (entry:{|h_kind:=K_GZ;h_p:=Some (ZO_gz g);h_n:=h_n e|}=e)
    by (destruct e as [k v n];cbn in *;congruence).
  unfold Op.hs43. rewrite entry,<-selected,A_A04_cur.set_nthN_nthN_id4c by (rewrite (vw_h_len _ (di_wf _ inv));lia).
  destruct dx;reflexivity.
Qed.
