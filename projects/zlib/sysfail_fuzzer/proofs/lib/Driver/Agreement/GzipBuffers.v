(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DState DslPrimD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysWfKeepD SysWfOpsD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BudKeepC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA MokTickSA MokCapsSA MokRoomSA MokRulesSA MokReqSA MokInvSA MokTickKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require FrameState GzipInputs GzipGrant SlotBudget WalkRules.
Local Open Scope Z_scope.
Section Buffers.
  Context {rc : runConstT}.
  Variables (resv : list (Z*Z)) (B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  #[local] Abbreviation nm := MokRoomSA.NMAX_A.
  #[local] Abbreviation ks := MokPrimSA.K_SEC_SA.
  #[local] Abbreviation h := MokRoomSA.H_A.
  #[local] Abbreviation own := (MokRulesSA.OWNA_A MokRoomSA.LIM_A).
  #[local] Abbreviation db := (MokPrimSA.DB nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own).
  #[local] Abbreviation ds := (dstate aptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation row X ceiling j w d := (GzipGrant.account X ceiling j d /\ GzipInputs.location w d).
  Local Opaque MokRoomSA.NMAX_A.
  Lemma stage cap kind X kb c ceiling j w :
    MokLogicSA.dspecT nm (db X kb c (fun d => row X ceiling j w d))
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD PStateA aptr cap kind)
      (fun bs d s mo R ar n => (GzWrite_m.byte_list bs /\ (length bs <= N.to_nat cap)%nat) /\ db X kb c (fun d => row X ceiling j w d) d s mo R ar n).
  Proof.
    intros d s mo R ar n B.
    pose proof (GzipInputs.simple B6 L6 B8 NL0 NA0 N0 Y0 _ (MokPrimSA.VMP_stage nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own cap kind)
                 (SysWfOpsD.KHS_stage cap kind) X kb c _ (GzipInputs.and_stable _ _ (GzipInputs.account_stable X ceiling j) (GzipInputs.location_stable w)) d s mo R ar n B) as Safe.
    destruct B as (D & [[Cap T] L] & N).
    assert (FI : BudKeepC.SB d) by (exact (conj (MokCapsSA.cp_bytes _ _ _ Cap) (MokCapsSA.cp_prog _ _ _ Cap))).
    pose proof (BudKeepC.dT_stage_val (St:=PStateA) cap kind (fun _ : ds => True) (fun _ _ _ _ _ _ => I) d s (conj I FI)) as Holds.
    eapply tsafeQ_epost_mono; [eapply MokTickSA.tsafeQ_tall; [exact Safe|exact Holds]|].
    intros [[bs d'] s'] R' ar' mo' _ [(n' & J & B') [_ [Bytes Len]]]. exact (ex_intro _ n' (conj J (conj (conj Bytes Len) B'))).
  Qed.
  Lemma choice cap X kb c F : cap <> 0%N -> FrameState.stable F ->
    MokLogicSA.dspecT nm (db X kb c F) (dsl_choice cap)
      (fun b d s mo R ar n => (b < cap)%N /\ db X kb c F d s mo R ar n).
  Proof.
    intros C S. unfold dsl_choice. rewrite (proj2 (N.eqb_neq _ _) C).
    eapply MokLogicSA.dspecT_bind; [eapply GzipInputs.simple; [apply MokPrimSA.VMP_u8|apply SysWfKeepD.KHS_u8|exact S]|].
    intros b. apply MokLogicSA.dspecT_ret. intros d s mo R ar n B.
    split; [eapply MokPrimSA.DB_acct; exact B|split; [apply N.mod_lt, C|exact B]].
  Qed.
  Hypothesis room : MokInvSA.ROOM_MAX nm NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A MokRoomSA.PTR_MAX_A MokRoomSA.SEC_MAX_A
      ks MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A.
  Lemma dup p extra X kb c ceiling j w : 0<=c ->
    MokLogicSA.dspecT nm (db X kb (c+1) (fun d => row X ceiling j w d))
      (dsl_dup (amallocD resv) DslZlib.Lz p extra)
      (fun r d s mo R ar n => (forall bs, r = Some bs -> GzWrite_m.byte_list bs) /\ db X kb c (fun d => row X ceiling j w d) d s mo R ar n).
  Proof.
    intros C d s mo R ar n (D & [[Cap [Tick S]] Loc] & N).
    set (F:=fun d : ds => MokCapsSA.CAPS X d /\ SlotBudget.remaining ceiling j d).
    assert (Law : MokPrimSA.alaws MokReqSA.REQOK_A X F).
    { constructor.
      - intros v v' [P T] E. split; [exact (MokTickKitSA.CAPS_vstable _ _ _ P E)|].
        destruct E as (_ & _ & _ & _ & Hn & _). unfold SlotBudget.remaining in *. now rewrite Hn.
      - intros sz ptr d0 ranges [P T] Rel Size Bound. destruct (MokPrimSA.fl_arena _ _ _ _ (WalkRules.frame_laws X) sz ptr d0 ranges P Rel Size Bound) as [Q P'].
        exact (conj Q (conj P' T)). }
    assert (Safe : MokLogicSA.dspecT nm (db X kb (c+1) F) (dsl_dup (amallocD resv) DslZlib.Lz p extra)
       (fun r d s mo R ar n => db X kb c F d s mo R ar n /\ forall bs, r=Some bs -> KitFacts.bytes_ok bs)).
    { eapply MokPrimSA.dup_resa with (REQOK:=MokReqSA.REQOK_A); first [apply WalkRules.malloc, room|exact C|exact Law]. }
    pose proof (SysWfKeepD.KHS_dup (amallocD resv) DslZlib.Lz p extra (d_h d) (DslZlibS.zt_sys (d_t d)) d s (conj eq_refl eq_refl)) as V.
    eapply tsafeQ_epost_mono; [eapply MokTickSA.tsafeQ_tall; [exact (Safe d s mo R ar n (conj D (conj (conj Cap Tick) N)))|exact V]|].
    intros [[r d'] s'] R' ar' mo' _ [(n' & J & (D' & [P T] & K) & Bytes) [Eh Es]]. cbn [fst snd] in *.
    exists n'. split; [exact J|]. split; [exact Bytes|]. split; [exact D'|].
    split; [split; [split; [exact P|split; [exact T|now rewrite Es]]|]|exact K].
    destruct w as [[i e]|]; cbn [GzipInputs.location] in *; [now rewrite Eh|exact I].
  Qed.
  Lemma cstr cap X kb c ceiling j w : 0<=c ->
    MokLogicSA.dspecT nm (db X kb (c+1) (fun d => row X ceiling j w d))
      (dsl_cstr (amallocD resv) DslZlib.Lz cap)
      (fun r d s mo R ar n => (forall bs, r = Some bs -> GzWrite_m.byte_list bs) /\ db X kb c (fun d => row X ceiling j w d) d s mo R ar n).
  Proof.
    intros C. unfold dsl_cstr. eapply MokLogicSA.dspecT_bind;
      [eapply GzipInputs.simple; [apply MokPrimSA.VMP_take|apply SysWfKeepD.KHS_take|apply GzipInputs.and_stable; [apply GzipInputs.account_stable|apply GzipInputs.location_stable]]|].
    intros p. apply dup, C.
  Qed.
End Buffers.
