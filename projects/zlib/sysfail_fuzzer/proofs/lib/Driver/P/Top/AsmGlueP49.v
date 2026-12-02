(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS GzRepsC DPSImg AddrPS SchedRepS GzFlushPS5K GzFlDisP GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface RMallocTree RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCompAtPBind.
Open Scope Z_scope.

 
Definition DF49_P : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZCOMP_DEPTH_P + 80.

Lemma hdf_49_P : 0 <= DF49_P <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.ARM_STACK_S.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.

Lemma gzfl_49_P : forall rc : runConstT,
  @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzFlushPS5K.gzflush_spec_s5K_stmt rc
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzflush
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC
    DF49_P.
Proof.
  intros rc.
  exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzFlDisP.gzflush_atK_c rc DF49_P
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZCOMP_DEPTH_P
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZCOMP_TICKS_D
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZINIT_DEPTH_P
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZINIT_TICKS_D
           (48 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RFREE_STACK)
           (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompAtPBind.zcomp_at5_P rc)
           (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompAtPBind.zinit_at5_P_closed rc)
           ltac:(apply Z.leb_le; vm_compute; reflexivity) ltac:(apply Z.leb_le; vm_compute; reflexivity)
           ltac:(apply Z.leb_le; vm_compute; reflexivity) ltac:(apply Z.leb_le; vm_compute; reflexivity)
           ltac:(apply Z.leb_le; vm_compute; reflexivity) ltac:(apply Z.leb_le; vm_compute; reflexivity)
           ltac:(apply Z.leb_le; vm_compute; reflexivity) ltac:(apply Z.leb_le; vm_compute; reflexivity)
           ltac:(apply Z.leb_le; vm_compute; reflexivity) ltac:(apply Z.leb_le; vm_compute; reflexivity)
           ltac:(apply Z.leb_le; vm_compute; reflexivity)).
Qed.
