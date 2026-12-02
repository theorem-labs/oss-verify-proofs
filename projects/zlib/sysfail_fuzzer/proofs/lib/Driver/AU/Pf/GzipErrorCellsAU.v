(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step Nodes InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg StrErrorStmtSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU ACntKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInterceptorPointerAU.
Import ListNotations.
Local Open Scope Z_scope.
Section ErrorCells.
  Context {rc : runConstT}.
  Local Notation AI := (@AInstanceFSAU.AI_SA rc).
  Lemma error_cells L R st blocks m :
    GzCallInstSAU.gzc_AHEAPA AI L R st blocks m -> GzCallInstSAU.gzc_rt_cellsA m -> GzipInterceptorPointerAU.pointer m ->
    StrErrorStmtSAU.strerror_cellsSAU m (Z_to_bv 64 ABase.ATP) (Z_to_bv 64 0) /\
    rw_cells DAUSImg.psegsAUS m AddrAUS.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)].
  Proof.
    intros heap rt ptr. split; [|pose proof (AMalloc_iface.AI_rtcells AI _ _ _ _ _ heap) as cells;
      destruct cells as (_ & _ & _ & _ & _ & _ & init & _); exact init].
    split; [exact ptr|]. split.
    - set (off := AddrAUS.a__ZN6__lsan19DisableInThisThreadEv_1).
      set (cs := [C8 (Z_to_bv 64 16)]).
      apply (rw_cells_recast DAUSImg.psegsAUS m off [CB (length (cells_bytes cs)) (cells_bytes cs)] cs).
      + apply rw_cells_image0.
        * intros a inside. rewrite <- (Nodes.wa_unsigned_id a).
          apply (AMalloc_iface.AI_relro AI L R st blocks m heap).
          change (off <= bv_unsigned a < off + 8) in inside.
          unfold off, ABase.ARELRO_LO, ABase.ARELRO_HI in *. lia.
        * vm_compute. reflexivity.
        * vm_compute. discriminate.
        * vm_compute. discriminate.
      + cbn. repeat split; exact I.
      + cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
      + reflexivity.
    - split; [exact (ACntKeepSAU.AI_SA_tp16 L R st blocks m heap)|apply Z.ltb_lt; reflexivity].
  Qed.
  Lemma keep_pointer bs q (X : Z -> Prop) m m' :
    (forall a, GzipInterceptorPointerAU.byte_at a -> ~ X a) ->
    GzCallInstSAU.gzc_apresA AI bs q
      (fun a => X a \/ GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA (Z_to_bv 64 GzCallInstSAU.gzc_RATPA) a) m m' ->
    GzipInterceptorPointerAU.pointer m -> GzipInterceptorPointerAU.pointer m'.
  Proof.
    intros outside frame ptr. eapply GzipInterceptorPointerAU.across_call; [exact (GzipInterceptorPointerAU.client bs q)|exact ptr|exact frame|].
    intros a at_slot [written|sys]; [exact (outside a at_slot written)|exact (GzipInterceptorPointerAU.controls a at_slot sys)].
  Qed.
End ErrorCells.
