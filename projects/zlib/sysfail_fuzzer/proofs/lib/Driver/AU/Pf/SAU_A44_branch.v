(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_defs SAU_A44_io.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AFpZone AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DispatchSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA A_hsiteSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
Open Scope Z_scope.
Import ListNotations.
Section Branch44.
  Context {rc : runConstT}.
  Variable RESV : list (Z*Z).
  Variable librep : lr44.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.

  Lemma sa44_skip : forall F FB R0 R d0 d s m0 m c sv n f fc s8 s9 s10 s11 ms,
    ctx53 RESV F FB sv -> st53c librep hp AI F FB R d s m c sv -> room53 d0 0 d -> frm0 fc ->
    AFpZone.fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m ->
    0 <= n <= 2^15 -> 0 <= f <= 1 ->
    ret53 F FB (w44 2) SA44_RET_FLAG (w44 f) (w44 n) (w44 0) s8 s9 s10 s11 fc m ms ->
    ImplA.implMDA R (retD DSL_SKIP d) s
      (fun res s' R' ms' => AFpZone.fpk (ac_L F) R0 R' /\
       arm_postSAU librep hp AI F FB 44%N d0 m0 sv (w44 (ac_gp F)) (w44 RATP_A) res s' R' ms') ms.
  Proof.
    intros F FB R0 R d0 d s m0 m c sv n f fc s8 s9 s10 s11 ms CTX ST RM FC FK PR NR BF RT.
    destruct CTX as (_ & _ & BK & _).
    change (ABase.ablk FB (FB+1024)) in BK. pose proof (ABase.ablk_lin _ _ BK) as (_ & FB0 & _ & FB1).
    destruct RT as (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR & ->).
    apply (A_hsiteSA.implMDA_run R _ (fun dx : ds44 => (DSL_SKIP,dx))); [intros; reflexivity|].
    unfold arm_regsSAU. eapply (sa44_flag _ R FB 0 f n); [lia|lia|lia|exact BF|exact NR| |intros NZ; contradiction].
    intros _. apply ExecF.evtF_done. eapply (post53 librep hp AI F FB R0 R d0 d s m0 m sv _ _ DSL_SKIP 0);
      [exact FK|exists c; exact ST|exact FC|unfold DSL_SKIP; lia|exact PR|exact RM|lia].
  Qed.

  Lemma sa44_gz_room : forall d0 d, room53 d0 0 d -> d_h d = d_h d0 -> gz_roomSAU d.
  Proof.
    intros d0 d (_ & GZ & MF & _) EH. unfold gz_roomSAU in *.
    rewrite (ArmKitPA.mf_stepsA _ _ _ MF), EH. exact GZ.
  Qed.

End Branch44.
