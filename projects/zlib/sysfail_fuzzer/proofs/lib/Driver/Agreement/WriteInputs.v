(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA PairA OwnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.J3 Require Import PhiPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS ZHooksS GzOIPre GzqM GzDirectRunOI SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef ZArmsGen DinvKeepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import J3CapSitesSA J3CapLawsSA RunDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require ZArmsAInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require FrameInput ReadLog ReadArms SanitizedDispatch.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require MainCode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_mut PA_stageS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_mut_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec DinvKeepZ ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFactsR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import MPaths.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
Import ListNotations.
Open Scope Z_scope.

Import -(notations) DslBytes DslRun.
Lemma stage_bytes : forall cap kind d, FrameInput.frame_input d -> KitFacts.bytes_ok (fst (stageDf cap kind d)).
Proof.
  intros cap kind d (_ & HB & PB). unfold stageDf.
  pose proof (choiceD_prstep 3 d) as (p0 & r0 & E0 & _). destruct (choiceD 3 d) as [pick d1]. cbn [snd] in E0.
  assert (PB1 : KitFacts.bytes_ok (d_prog d1)) by (rewrite E0, upd_pr_prog; exact PB).
  assert (TL : forall d2, KitFacts.bytes_ok (d_prog d2) ->
    KitFacts.bytes_ok (fst (if (pick =? 1)%N then takeD cap d2 else let '(n, d3) := boundedD cap d2 in if (n =? 0)%N then ([], d3) else fillD n d3))).
  { intros d2 PB2. destruct (pick =? 1)%N; [apply takeD_bytes; exact PB2|].
    destruct (boundedD cap d2) as [n d3]. destruct (n =? 0)%N; cbn [fst]; [apply bytes_ok_nil| apply fillD_bytes]. }
  destruct ((pick =? 0)%N && negb (kind =? 0))%bool; [| apply TL; exact PB1].
  pose proof (hgetD_prstep kind d1) as (p2 & r2 & E2 & _).
  unfold hgetD in E2 |- *. destruct (choiceD (DSL_HANDLES Lz) d1) as [start d1'] eqn:EC. cbn [fst snd] in E2 |- *.
  pose proof (choiceD_prstep (DSL_HANDLES Lz) d1) as (p3 & r3 & E3 & _). rewrite EC in E3. cbn [snd] in E3.
  assert (EH : d_h d1' = d_h d) by (rewrite E3, upd_pr_h, E0, upd_pr_h; reflexivity).
  assert (PB1' : KitFacts.bytes_ok (d_prog d1')) by (rewrite E3, upd_pr_prog; exact PB1).
  destruct (hscan Lz _ 0 start kind (d_h d1')) as [slot|]; cbn [fst snd]; [| apply TL; exact PB1'].
  destruct (h_p (nthN slot (d_h d1') h_empty)) as [o|] eqn:EO; cbn [fst]; [| apply TL; exact PB1'].
  unfold zfirstn. apply bytes_ok_firstn. rewrite EH in EO.
  rewrite nthN_nth in EO. destruct (nth_in_or_default (N.to_nat slot) (d_h d) h_empty) as [HIN|HE]; [| rewrite HE in EO; discriminate EO].
  pose proof (proj1 (Forall_forall _ _) HB _ HIN) as HO. unfold hbytes_ok in HO. rewrite EO in HO.
  destruct o; cbn [DslZlibS.zobj_bytes]; try apply bytes_ok_nil; apply HO; [left| right]; reflexivity.
Qed.

Lemma bounded_le cap d : (fst (boundedD cap d) <= cap)%N.
Proof.
  unfold boundedD. destruct (u16D d) as [x d1]. cbn [fst].
  destruct (N.ltb_spec (DslState.DSL_BUF_MAX Lz) cap);
    match goal with |- (?a mod ?b <= _)%N => pose proof (N.mod_lt a b ltac:(lia)) end; lia.
Qed.

Lemma stage_length cap kind d : (length (fst (stageDf cap kind d)) <= N.to_nat cap)%nat.
Proof.
  unfold stageDf. destruct (choiceD 3 d) as [pick d1].
  assert (tail : forall d2, (length (fst (if (pick =? 1)%N then takeD cap d2 else
      let '(n,d3) := boundedD cap d2 in if (n =? 0)%N then ([],d3) else fillD n d3)) <= N.to_nat cap)%nat).
  { intro d2. destruct (pick =? 1)%N; [unfold takeD|]; pose proof (bounded_le cap d2) as B;
      destruct (boundedD cap d2) as [want d3]; cbn [fst] in B |- *.
    - unfold zslice. rewrite length_firstn. destruct (Z.ltb_spec (d_fe d3 - d_pc d3) (Z.of_N want));
        cbv beta iota; match goal with |- context [?a <? 0] => destruct (Z.ltb_spec a 0) end; cbv beta iota; lia.
    - destruct (want =? 0)%N; [cbn; lia|]. unfold fillD.
      pose proof (P_mut_model.fill_bytes_length (N.to_nat want) (d_rng d3)) as L.
      destruct (fill_bytes (N.to_nat want) (d_rng d3) []) as [bs x]. cbn [fst] in *. rewrite L. apply Nat2Z.inj_le. rewrite !N_nat_Z. apply N2Z.inj_le. exact B. }
  destruct ((pick =? 0)%N && negb (kind =? 0))%bool; [|apply tail].
  destruct (hgetD kind d1) as [[[slot e]|] d2]; [|apply tail].
  destruct (h_p e) as [o|]; [|apply tail].
  cbn [fst]. unfold zfirstn. rewrite length_firstn. destruct (Z.ltb_spec (Z.of_N cap) (h_n e)); cbv beta iota; lia.
Qed.

Section Inputs.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation RX := (RXP_A (OWN_A resv PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A)).
  #[local] Abbreviation RW := (RSimD.RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RX).

  Lemma hget_input E w : LROOM_A (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) -> FrameInput.frame_input w ->
    RW E w (dsl_hget (St:=PState) (ptr:=bptr) Lz K_GZ) (dsl_hget (St:=PStateA) (ptr:=aptr) Lz K_GZ)
      (fun w' x y => x = y /\ LROOM_A (length (d_blocks w')) ARM_ROOM /\
        match x with Some (_,e) => GzOIPre.oiE e | None => True end /\ FrameInput.frame_input w').
  Proof.
    intros HR HO FI. eapply RSDat_post.
    - eapply RSDat_conj1 with (I:=fun v d' => FrameInput.frame_input d').
      + exact (ReadArms.read_hget resv E w HR HO (proj1 FI)).
      + intros s mo s2 m2 _ G tr v d' s' mo' HP. rewrite A26D.dsl_hget_run in HP.
        apply (tpath_mret (st:=nstep)) in HP as [Eq _]. pose proof (hgetD_prstep K_GZ (dmap fst w)) as [p [r [Epr _]]].
        assert (Ed : d' = snd (hgetD K_GZ (dmap fst w))) by (injection Eq as Et _; rewrite <- Et; reflexivity).
        rewrite Ed, Epr. destruct w. exact FI.
    - intros w' x y [[(Ex & Hr & Hh) _] F]. exact (conj Ex (conj Hr (conj Hh F))).
  Qed.

  Lemma stage_input cap kind E w : LROOM_A (length (d_blocks w)) ARM_ROOM -> FrameInput.frame_input w ->
    RW E w (ZArmsD.stageD (St:=PState) (ptr:=bptr) cap kind) (ZArmsD.stageD (St:=PStateA) (ptr:=aptr) cap kind)
      (fun w' x y => x=y /\ KitFacts.bytes_ok x /\ (length x <= N.to_nat cap)%nat /\
        LROOM_A (length (d_blocks w')) ARM_ROOM /\ SysState.sys_wf (zt_sys (d_t w'))).
  Proof.
    intros HR FI. eapply RSDat_post.
    - eapply RSDat_conj1 with (I:=fun v _ => KitFacts.bytes_ok v /\ (length v <= N.to_nat cap)%nat).
      + eapply ReadArms.read_operand; [apply DinvKeepZ.KB_stage|exact HR|exact (proj1 FI)|apply ZArmsFactsR.stageD_R].
      + intros s mo s2 m2 _ G tr v d' s' mo' HP. rewrite A26D.stageD_run in HP.
        apply (tpath_mret (st:=nstep)) in HP as [Eq _]. assert (Ev : v = fst (stageDf cap kind (dmap fst w)))
          by (injection Eq as Et _; rewrite <- Et; reflexivity).
        rewrite Ev. split; [apply stage_bytes; exact FI|apply stage_length].
    - intros w' v y [[Ex H] [B L]]. auto.
  Qed.

  Lemma choice17 E (w : dstate (bptr * aptr) zt zobj) : LROOM_A (length (d_blocks w)) ARM_ROOM -> SysState.sys_wf (zt_sys (d_t w)) ->
    RW E w (dsl_choice (St:=PState) (ptr:=bptr) 17) (dsl_choice (St:=PStateA) (ptr:=aptr) 17)
      (fun w' x y => x=y /\ (x < 17)%N /\ LROOM_A (length (d_blocks w')) ARM_ROOM /\ SysState.sys_wf (zt_sys (d_t w'))).
  Proof.
    intros HR HW. eapply RSDat_post.
    - eapply RSDat_conj1 with (I:=fun v _ => (v < 17)%N).
      + eapply ReadArms.read_operand; [apply DinvKeepS.KB_choice|exact HR|exact HW|apply dsl_choice_R].
      + intros s mo s2 m2 _ G tr v d' s' mo' HP. rewrite A26D.dsl_choice_run in HP.
        unfold choiceD in HP. destruct (u8D (dmap fst w)) as [b d1].
        apply (tpath_mret (st:=nstep)) in HP as [Eq _]. injection Eq as -> _ _. apply N.mod_lt. discriminate.
    - intros w' v y [[Ex H] L]. auto.
  Qed.
End Inputs.
