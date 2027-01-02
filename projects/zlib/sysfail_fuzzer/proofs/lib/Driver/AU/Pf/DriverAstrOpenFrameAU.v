(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzOpenSAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_fr_RK KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCallAstrAU GzipOpenCarryAU GzipOpenInsertAU
  DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require RuntimeInsertionA ArmLocalKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
Local Open Scope Z_scope.
Section Open.
Context {rc : runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
Lemma at_return D sp L R lb lbl fk lo m s d mx labels fc B Rx :
  post D sp (Z_to_bv 64 RATP_A) L R lb lbl fk (fun _ => False) lo m s d mx labels fc B Rx ->
  SAU_fr_RK.astr_keepSAU m mx.
Proof.
  intros [(_ & _ & _ & _ & _ & _ & keeps & _) _].
  eapply GzipCallAstrAU.keep; [exact keeps|intros x inside changed;exact changed].
Qed.
Definition pending g n p nb := DriverAstrSerializationFrameAU.with_string (GzipOpenInsertAU.view g n p nb).
Definition view r n p nb := match r with None => DriverAstrRepAU.rep | Some g => pending g n p nb end.

Lemma slot r n p nb hp F fb R d s m c sv off j cl shadows :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA (GzipOpenCarryAU.view r n p nb) hp AI F fb R d s m c sv off j cl shadows ->
  KeepDefsSAU.astr_okSAU m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA (view r n p nb) hp AI F fb R d s m c sv off j cl shadows.
Proof.
  assert (strengthen : forall lib,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA lib hp AI F fb R d s m c sv off j cl shadows ->
    KeepDefsSAU.astr_okSAU m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA
      (DriverAstrSerializationFrameAU.with_string lib) hp AI F fb R d s m c sv off j cl shadows).
  { intro lib. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA.
    rewrite DriverAstrStreamLawsAU.closed. tauto. }
  destruct r; apply strengthen.
Qed.

Lemma laws kit D I G hp depth resv library kind object p n :
  RuntimeInsertionA.pend_lawsA kit D I G OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI depth resv library kind object p n ->
  (forall F d i victim, RuntimeInsertionA.kill_at kit D I G hp AI depth resv
    (DriverAstrSerializationFrameAU.with_string library) victim F i d) ->
  RuntimeInsertionA.pend_lawsA kit D I G DriverAstrRepAU.rep hp AI depth resv
    (DriverAstrSerializationFrameAU.with_string library) kind object p n.
Proof.
  intros [range frame vm kinds streams clear kill file] evict. constructor.
  - exact range.
  - intros m mx d ps la lbl [old valid] same arena. split.
    + exact (frame _ _ _ _ _ _ old same arena).
    + apply (DriverAstrStreamLawsAU.frame_buffer m mx); [|exact valid].
      intros a within static. apply same; [exact within|right;right;now left].
  - intros m d dx ps la lbl [old valid] h t b a. split; [eapply vm;eassumption|exact valid].
  - intros m d ps la lbl e [old valid] listed. exact (kinds _ _ _ _ _ _ old listed).
  - intros m d ps la lbl i o [old valid] small found stream. eapply streams;eassumption.
  - intros m d ps la lbl i [old valid] no_object. split; [eapply clear;eassumption|exact valid].
  - exact evict.
  - intros m d ps la lbl i [old valid] small empty. split; [eapply file;eassumption|exact valid].
Qed.
End Open.
