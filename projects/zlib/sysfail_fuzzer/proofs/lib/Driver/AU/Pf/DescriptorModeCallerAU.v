(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Step Walk Arr Cells Mem Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require DescriptorModel GzipOpenModeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA DriverCloseSiteA DriverRuntimeKitA DriverStackOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DescriptorMemoryAU DescriptorEndsAU
  DescriptorModeEntryAU DescriptorOperationAU BuildModeDescriptorAU
  GzipOpenArmAU GzipOpenModeResultAU GzipOpenCarryAU GzipOpenReportedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU GzipOpenModeAstrAU
  DriverAstrRepAU DriverAstrOpenArmAU DriverAstrOpenFrameAU DriverAstrSerializationFrameAU DriverAstrDescriptorOpenAU DriverAstrOperationsAU.
#[local] Abbreviation library := DriverAstrRepAU.rep.
#[local] Abbreviation open_call := DriverAstrOpenArmAU.descriptor.
#[local] Abbreviation prefix := BufferContractAU.implMDA_prefix37.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).
Local Notation segs := psegsAUS.
Local Notation link := (wz (addr! (AddrAUS.f_dsl_step+0x31a4))).

Section Open.
Context {rc:runConstT} (resv:list (Z*Z)) (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv).
Context (F:actxA) (fb:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
  (lo mid:list byte) (sv:list word) (la lbl:list (AsanCtrl.aptr*Z*Z)) (err:word)
  (entry:DescriptorEndsAU.context resv F fb R d s m c lo mid sv la lbl err).
Local Notation regs := (arm_regsSAU F fb).
Local Notation last := (wz (V_A F)).
Definition after_selection src fd q ms := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R
  (DescriptorModel.after_fd resv src (Some fd) (sd_pc d q)) s
  (fun r st rng out=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R rng /\ arm_postSAU library HP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA
    F fb 36%N d m sv (wz (ac_gp F)) (wz RATP_A) r st rng out) ms.

Lemma open_mode src fd q mode final tail mx s7 s9 s10 fr fc :
  (src<4)%N -> -2^31<=fd<2^31 -> d_pc d<=q<=d_fe d -> frm0 fc ->
  KeepDefsSAU.astr_okSAU m ->
  GzipOpenModeResultAU.ready true F fb R d s m c sv la lbl err q (DescriptorMemoryAU.windows F fb) mode final tail mx ->
  forall t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  evtF segs R (after_selection src fd q)
    (MS (regs (wz (Z.of_N src)) link (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (wz fd) s7 (wz (fb+800)) s9 s10 last t3 t4 t5 t6) fr link fc None mx (seg_rom segs)).
Proof.
  intros small bound cursor form.
  intro buffer.
  intros [decode inv slot preserved valid model bytes rw short chars shade moved mono locations].
  intros t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
  pose proof entry as [ok stack fake align fp old saves frame fk di room bits reserve size absent gzip runtime caller].
  pose proof (vw_cur _ (di_wf _ di)) as pc.
  unfold arm_regsSAU. eapply BuildModeDescriptorAU.open_call;[exact (proj1 (proj2 (proj2 fp)))|].
  apply evtF_done. unfold after_selection.
  rewrite (GzipOpenModeModel.descriptor resv src fd d q mode final (vw_prog _ (di_wf _ di)) ltac:(lia) decode).
  set (cl:=[CB 16 (map (Z_to_bv 8) mode++Z_to_bv 8 0::tail)]) in *.
  pose proof (GzipOpenCarryAU.runtime F fb sv 100 cl _ R (sd_pc d final) s m mx (set_pc c final) _ runtime preserved slot) as kit.
  assert (signed:bv_signed (wz fd)=fd).
  { rewrite Z_to_bv_signed,bv_swrap_small;[reflexivity|change (-2^63<=fd<2^63);lia]. }
  pose proof (GzipOpenModeAstrAU.keep F fb 100 _ m mx ok stack fake (or_intror eq_refl) locations moved mono buffer) as kept.
  pose proof (DriverAstrOpenFrameAU.slot None 0 0 [] HP F fb R (sd_pc d final) s mx (set_pc c final) sv 800 100 cl
    [Z_to_bv 8 0;Z_to_bv 8 0] slot kept) as scoped.
  eapply (open_call resv close F fb R R d (sd_pc d final) s m mx (set_pc c final) sv cl la lbl err 0 mode).
  all: first [eassumption|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|reflexivity|exact I|lia].
Qed.
End Open.

Theorem supplied {rc:runConstT} resv (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) :
  DriverAstrDescriptorOpenAU.supplied resv.
Proof.
  intros F fb R d s m c lo mid sv la lbl err ok stack fake aligned fp inv saves frame fk di room bits
    reserve size absent gzip kit caller src fd q me small bound cursor [vm good writes mono] cleared
    t0 t1 t2 a3 a4 a5 a6 a7 s7 s9 s10 t3 t4 t5 t6 fr fc form.
  apply DriverAstrSerializationFrameAU.opened in inv as [inv buffer].
  assert (entry:DescriptorEndsAU.context resv F fb R d s m c lo mid sv la lbl err) by (constructor;assumption).
  destruct (DescriptorMemoryAU.bounds F fb R d s m c la lbl err ok stack fake inv)
    as (classified & apart & _).
  apply prefix. eapply evtF_mono.
  - unfold arm_regsSAU.
    eapply (GzipOpenModeResultAU.run true F fb R d s m c sv la lbl err q (DescriptorMemoryAU.windows F fb)
      ok stack fake aligned classified); first [eassumption|exact (proj2 room)].
  - intros ms (mode & final & tail & mx & v0 & v1 & v2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 &
      v3 & v4 & v5 & v6 & ready & ->).
    replace (ret_pc link) with link by (apply bv_eq;vm_compute;reflexivity).
    apply prefix.
    exact (open_mode resv close F fb R d s m c lo mid sv la lbl err entry src fd q mode final tail mx s7 s9 s10 fr fc
      small bound cursor form
      buffer
      ready v0 v1 v2 b0 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6).
Qed.

Theorem operation {rc:runConstT} resv (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) :
  DriverAstrOperationsAU.at_dispatch resv 36%N.
Proof. exact (DriverAstrDescriptorOpenAU.operation resv (supplied resv close)). Qed.
