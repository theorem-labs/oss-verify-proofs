(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge RunConst Frame Image Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_vop_libA ASegKitA A_u16f ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA DASImg ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A05_walk_0 SA_A05_walk_1 SA_A05_proof_0.
Import ListNotations.
Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).

Section CursorModel.
  Variable hp : option zobj -> Z -> Prop.
  Lemma cursor16_model05 : forall pay cfg (d : DS) c,
    vm_rel hp pay cfg d c -> vm_wf d ->
    let P := to_bytes (d_prog d) in
    u16DSA d = (u16_val c P, sd_pc d (u16_pc c P)) /\
    d_pc d <= u16_pc c P <= d_fe d /\ 0 <= u16_val c P < 2^16.
  Proof.
    intros pay cfg d c (_ & _ & PC & _ & FE & _) WF P.
    pose proof (vw_cur _ WF) as CUR. unfold u16_pc, u16_val. rewrite PC, FE.
    split.
    - apply u16DSA_fun; [apply (vw_prog _ WF)|lia].
    - destruct (u16_bounds (d_fe d) P (d_pc d) ltac:(lia)) as [R B]. auto.
  Qed.
  Lemma cursor8_model05 : forall pay cfg (d : DS) c,
    vm_rel hp pay cfg d c -> vm_wf d ->
    let P := to_bytes (d_prog d) in
    u8DSA d = (u8_val c P, sd_pc d (u8_pc c)) /\ d_pc d <= u8_pc c <= d_fe d.
  Proof.
    intros pay cfg d c (_ & _ & PC & _ & FE & _) WF P.
    pose proof (vw_cur _ WF) as CUR. split.
    - rewrite (u8DSA_fun d (vw_prog _ WF) ltac:(lia)).
      rewrite <- PC, <- FE. fold P. rewrite <- (u8_val_obyte c P), <- (u8_pc_obyte c P). reflexivity.
    - unfold u8_pc. rewrite PC, FE. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia.
  Qed.
End CursorModel.

Definition join05 (F : actxA) (FB pv g l n b : Z) (s9 s10 : word)
    (fc : bv 32) (m : mem) (ms : machine_state) : Prop :=
  exists (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR : bvmap 5 word),
    ms = MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
      (wz n) (wz b) a2 a3 a4 a5 a6 a7 (wz pv) (wz g) (wz l) s9 s10 (wz SHB)
      t3 t4 t5 t6) FR (wz SA5_CHOICE_JOIN) fc None m (seg_rom psegsAS).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A05_proof_1.

Section CursorWalk.
  Context {rc : runConstT}.

  Local Ltac open_reader R REL WF :=
    destruct R as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?
                    & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & REL & WF).

  Local Ltac advance_reader A S R H PR :=
    repeat lazymatch type of A with
    | ?P -> _ =>
        let p := constr:((ltac:(first [eassumption |
          apply read_choice_writes05; eassumption])) : P) in
        specialize (A p)
    end;
    destruct A as (S & R & H & PR).

  Lemma cursor05 : forall RESV librep hp AI LR_FRAME05 LR_VM05 GS_FRAME05 ACI_FILE05 ACI_BUF05,
    let ADV := read_advance05 RESV librep hp AI LR_FRAME05 LR_VM05 GS_FRAME05 ACI_FILE05 ACI_BUF05 in
    forall F FB RNG d0 k d s m c sv w pv s6 s7 s8 s9 s10 fc ms Q,
    ctx05 RESV F FB sv -> state05 librep hp AI F FB RNG d s m c sv ->
    room05 d0 k d -> handle05 w pv d c ->
    ret05 F FB (wz 2) SA5_RET_WD (wz pv) s6 s7 s8 s9 s10 (wz SHB) fc m ms ->
    (forall g d1 l d2 n d3 b d4,
      u16DSA d = (g,d1) -> u16DSA d1 = (l,d2) -> u16DSA d2 = (n,d3) -> u8DSA d3 = (b,d4) ->
      0 <= g < 2^16 -> 0 <= l < 2^16 -> 0 <= n < 2^16 -> 0 <= b < 256 ->
      forall m' c' ms', join05 F FB pv g l n b s9 s10 fc m' ms' ->
      state05 librep hp AI F FB RNG d4 s m' c' sv -> room05 d0 k d4 -> handle05 w pv d4 c' ->
      presFA AI (arm_ctxA F FB) (winArmSA F FB) m m' -> ExecF.evtF psegsAS RNG Q ms') ->
    ExecF.evtF psegsAS RNG Q ms.
  Proof.
    intros RESV librep hp AI LR_FRAME05 LR_VM05 GS_FRAME05 ACI_FILE05 ACI_BUF05 ADV
      F FB RNG d0 k d s m c sv w pv s6 s7 s8 s9 s10 fc ms Q CX ST RM HD RET K.
    destruct RET as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ->).
    unfold arm_regsSA.
    Local Ltac reader16 CX ST RM HD ADV cut ME B S' R' H' PR :=
      lazymatch type of CX with ctx05 ?RESV ?F ?FB ?sv =>
      lazymatch type of ST with state05 ?librep ?hp ?AI _ _ ?RNG ?d ?s ?m ?c _ =>
      lazymatch type of RM with room05 ?d0 ?k _ =>
      lazymatch type of HD with handle05 ?w ?pv _ _ =>
      let FCT := fresh in let REL := fresh "REL" in let WF := fresh "WF" in
      pose proof (read_pre05 RESV librep hp AI F FB RNG d0 k d s m c sv CX ST RM) as FCT;
      open_reader FCT REL WF;
      let PC := fresh in
      destruct (cursor16_model05 hp _ _ d c REL WF) as (ME & PC & B);
      clear REL WF;
      eapply cut; eapply ExecF.evtF_cut;
      [eapply (dsl_u16_specA RNG (ac_s1 F) (V_A F) c (to_bytes (d_prog d)) (ac_lo F)); assumption|];
      let m' := fresh "mread" in
      intros ? (? & ? & ? & ? & ? & ? & ? & ? & m' & -> & ? & ? & ? & ? & _);
      let A := fresh in
      pose proof (ADV F FB RNG d0 k d s m m' c sv w pv (u16_pc c (to_bytes (d_prog d)))) as A;
      advance_reader A S' R' H' PR
      end end end end.
    reader16 CX ST RM HD ADV sa5_s1 E1 BG S1 R1 Handle1 P1.
    rewrite (MState.ret_pc_even SA5_RET_U16A) by (vm_compute; intuition congruence).
    reader16 CX S1 R1 Handle1 ADV sa5_s2 E2 BL S2 R2 Handle2 P2.
    rewrite (MState.ret_pc_even SA5_RET_U16B) by (vm_compute; intuition congruence).
    reader16 CX S2 R2 Handle2 ADV sa5_s3 E3 BN S3 R3 Handle3 P3.
    rewrite (MState.ret_pc_even SA5_RET_U16C) by (vm_compute; intuition congruence).
    lazymatch type of S3 with
    | state05 _ _ _ _ _ _ ?d3 _ ?m3 ?c3 _ =>
      pose proof (read_pre05 RESV librep hp AI F FB RNG d0 k d3 s m3 c3 sv CX S3 R3) as FCT;
      open_reader FCT REL WF;
      destruct (cursor8_model05 hp _ _ d3 c3 REL WF) as [E4 PC4];
      pose proof (u8_val_range c3 (to_bytes (d_prog d3))) as BB;
      eapply (sa5_choice Q RNG (V_A F) c3 (to_bytes (d_prog d3))); try assumption;
      intros m4 y12 y13 y14 V4 PB4 MI4 SZV4 SZP4 MU4 WM4;
      pose proof (ADV F FB RNG d0 k d3 s m3 m4 c3 sv w pv (u8_pc c3)) as A;
      advance_reader A S4 R4 Handle4 P4
    end.
    eapply K; [exact E1|exact E2|exact E3|exact E4|exact BG|exact BL|exact BN|exact BB|
      unfold join05; repeat eexists|exact S4|exact R4|exact Handle4|].
    eapply ASpPresSA.presFA_trans; [exact P1|].
    eapply ASpPresSA.presFA_trans; [exact P2|].
    eapply ASpPresSA.presFA_trans; [exact P3|exact P4].
  Qed.
End CursorWalk.
