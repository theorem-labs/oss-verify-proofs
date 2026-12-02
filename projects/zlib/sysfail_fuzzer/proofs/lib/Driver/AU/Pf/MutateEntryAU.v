(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FlagOperandA InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverSlotsA DriverCallerFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel MutateModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU DriverAstrRepAU GzipPrintfPreservationAU.
Import ListNotations.
Local Open Scope Z_scope.
Section Entry.
Context {rc : runConstT} (resv : list (Z*Z)).
Local Notation mutate := (ZArmsGen.op_mutate (amallocD resv) afreeD psa_so set_so_psa).
Local Lemma at_run (x y:Monad.M PStateA (Z*DS)) s R Q ms :
  x s=y s -> implMDA R y s Q ms -> implMDA R x s Q ms.
Proof. intros same run. unfold implMDA in *. rewrite same. exact run. Qed.
Local Lemma run_flag R d s Q ms :
  implMDA R (MutateModel.after_flag resv (fst (FlagModel.flagD d)) (snd (FlagModel.flagD d))) s Q ms ->
  implMDA R (mutate d) s Q ms.
Proof. apply at_run. apply MutateModel.flag. Qed.

Definition flag_return : Z := addr! (AddrAUS.f_dsl_step + 0x818).
Local Notation final F FB R d m sv :=
  (fun r s' R' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R'
     /\ arm_postSAU LR HP AI F FB 27 d m sv (wz (ac_gp F)) (wz RATP_A) r s' R' ms').

Definition remaining : Prop :=
  forall F FB R d s (m mx:word->option byte) c lo mid sv
    ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc,
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
    fpA F R -> length sv=13%nat -> arm_roomA d -> gz_roomSAU d -> dinv d -> d_nbits d=0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
    DriverRuntimeKitA.kit m -> DriverSlotsA.slot F -> DriverCallerFrameA.at_arm F sv m -> SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) ->
    MemInvAc LR HP AI (arm_ctxA F FB) R (snd (FlagModel.flagD d)) s mx (flag_vmc c (to_bytes (d_prog d))) ->
    dframeA F FB lo mid sv mx -> dfkA FB mx -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
    munch (FlagOperandA.changes F) m mx -> wmono psegsAUS m mx -> frm0 fc ->
    implMDA R (MutateModel.after_flag resv (fst (FlagModel.flagD d)) (snd (FlagModel.flagD d))) s (final F FB R d m sv)
      (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
             (wz (Z.b2z (fst (FlagModel.flagD d)))) a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
        fr (wz flag_return) fc None mx (seg_rom psegsAUS)).
Theorem through : remaining -> DriverAstrOperationsAU.at_dispatch resv 27%N.
Proof.
  intros next F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9
    t3 t4 t5 t6 fr fc m ctx top block fp (c & inv) len frame fake valid room bits reserve -> -> round files gz kits.
  destruct frame as (frame & slot & caller). destruct gz as [gz extra]. rename kits into kit.
  apply DriverAstrRepAU.cells in inv as [inv astr].
  lazymatch goal with |- _ _ _ _ _ ?ms =>
    change (implMDA R (mutate d) s (final F FB R d m sv) ms) end.
  apply (run_flag R d s (final F FB R d m sv)).
  apply (InflateCopyBodyA.implMDA_prefix23 R (MutateModel.after_flag resv (fst (FlagModel.flagD d)) (snd (FlagModel.flagD d))) s (final F FB R d m sv)).
  change (SAU_ARM_ENTRY 27) with (addr! (AddrAUS.f_dsl_step + 0x810)).
  unfold arm_regsSAU. do 2 zstep. eapply ExecF.evtF_cut.
  { eapply (FlagOperandA.call F FB R d s m c sv lo mid);first [eassumption|exact (proj2 room)]. }
  intros ms (link & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & mx & -> & current & frame' & fake' & kept & writes & mono).
  replace (ret_pc _) with (wz flag_return) by (apply bv_eq;vm_compute;reflexivity).
  apply ExecF.evtF_done.
  eapply next;try eassumption.
  apply DriverAstrRepAU.cells. split;[exact current|].
      eapply GzipPrintfPreservationAU.outside_writes;[exact writes|exact mono| |exact astr].
      assert (vm : AddrAUS.img_hi <= V_A F) by (unfold actx_okA in ctx;tauto).
      assert (image_end : GzipPrintfPreservationAU.end_address <= AddrAUS.img_hi)
        by (apply Z.leb_le;vm_compute;reflexivity).
      pose proof ctx as (_ & low & depth & _). pose proof (@ATOP_lo rc) as floor.
      assert (GzipPrintfPreservationAU.end_address <= ATOP_MIN) by (apply Z.leb_le;vm_compute;reflexivity).
      unfold FlagOperandA.changes. cbn [disjoint_from fst snd].
      unfold GzipPrintfPreservationAU.end_address, ARM_STACK_A, SAU_DS_FRAME, ATOP_MIN in *.
      repeat split;try exact I;left;lia.
Qed.
End Entry.
