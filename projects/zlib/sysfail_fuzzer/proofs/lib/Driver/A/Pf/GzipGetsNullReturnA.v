(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsOneQueriesA GzipGetsOneOutputA GzipGetsRejectedModelA.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Module Op := SA_A43_proof.
Module W := SA_A43_walk.

Definition post {rc:runConstT} F FB R d m sv r sx Rx ms :=
  Zone.fpk (ac_L F) R Rx /\ arm_postSA lr hp AI F FB 43%N d m sv (wz (ac_gp F)) (wz RATP_A) r sx Rx ms.

Theorem finish {rc:runConstT} F FB R0 R d0 dx sx m0 mx sv k fc a0 s6 s7 s8 s9 s10 s11 ms :
  Zone.fpk (ac_L F) R0 R -> Op.st43 lr hp AI F FB R dx sx mx sv -> frm0 fc ->
  presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 mx -> Op.room43 d0 k dx -> 0<=k<=64 ->
  Op.ret43 F FB (wz 0) W.SA43_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc mx ms ->
  evtF psegsAS R (post F FB R0 d0 m0 sv (DSL_LIBERR,dx) sx R) ms.
Proof.
  intros grow state form keep room bound
    (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->).
  unfold arm_regsSA. eapply (W.sa43_s6 _ R 0 mx fr fc);[lia| |lia].
  intro zero;apply evtF_done. unfold post.
  eapply (Op.post43 lr hp AI F FB R0 R d0 dx sx m0 mx sv _ _ DSL_LIBERR k);
    first [eassumption|unfold DSL_LIBERR;lia].
Qed.

 
Theorem returned {rc:runConstT} resv F FB R0 R d0 dx sx m0 mx c sv k len g idx p s9 s10 s11 fc ms :
  Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB R dx sx mx c sv -> Op.room43 d0 k dx ->
  0<=k<=60 -> 0<=len<=32768 -> Zone.fpk (ac_L F) R0 R ->
  presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 mx -> Op.gzslot43 dx c idx g p ->
  (gz_mode g=GZ_READ \/ gz_mode g=GZ_WRITE) -> frm0 fc ->
  Op.ret43 F FB (wz 2) W.SA43_RET_GETS (wz 0) (wz p) (wz (FB+208)) (wz len) s9 s10 s11 fc mx ms ->
  implMDA R (GzipGetsRejectedModelA.status len g dx) sx (post F FB R0 d0 m0 sv) ms.
Proof.
  intros ctx state room ticks width grow keep slot mode form
    (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->).
  apply Op.implMDA_prefix43.
  eapply (GzipGetsOneQueriesA.query resv F FB R dx sx mx c sv idx g p len 0);
    try solve [eassumption|exact (proj2 (proj2 (proj2 room)))|lia].
  intros m2 b1 b2 b3 b4 b5 b6 state2 queries writes err eof.
  unfold arm_regsSA. eapply (W.sa43_s5 _ R (V_A F) (wz (GzqS.gzeof_m g)) (wz (GzqS.gz_errnum g)) (wz len) (wz 1) m2 fr fc),evtF_done.
  unfold GzipGetsRejectedModelA.status. eapply Op.implMDA_bindD43.
  { eapply (GzipGetsOneOutputA.note_at resv F FB R d0 dx sx m2 c sv k len 1 0 None
      (GzqS.gz_errnum g) (GzqS.gzeof_m g) p);first [eassumption|exact I|lia]. }
  intros [] dy sy Ry next (more & a0 & fy & my & ret & frm & statey & noted & roomy & _).
  apply implMDA_ret. eapply (finish F FB R0 Ry d0 dy sy m0 my sv (k+1));first [eassumption|lia|idtac].
  - eapply Zone.fpk_trans;eassumption.
  - eapply Op.presFA_trans43;[exact keep|]. eapply Op.presFA_trans43;eassumption.
Qed.
