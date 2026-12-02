(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateParamsSlotAU DeflateParamsNativeA DeflateParamsAfterA
  DeflateParamsRefileA DeflateParamsHandleStateA DeflateParamsBufferA
  DeflateParamsScratchA CallerHeapFrameA ZlibCallerInvariantA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz.
Module Q := DeflateParamsSlotAU.
Module N := DeflateParamsNativeA.
Module A := DeflateParamsAfterA.

Theorem restore {rc:runConstT} : forall (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m m':mem) (c:vmc)
  (LA LBL:list (aptrA*Z*Z)) (er:word) (HA:Z->option Z) (slot:N) (pv so oc sp hn lvl stg:Z) z ds ds' zr,
  actx_siteA F -> MemInvAo LR HP AI F R d s m c LA LBL er ->
  LibRepFullA.librepFullAH HA m d (pws c) LA LBL -> dinv d ->
  Q.held04 d slot z ds (Z.lor hn 256) -> nthN slot (pws c) 0=pv ->
  0<so<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] -> 0<=oc<=16384 -> ac_lo F<=sp<=ac_sp F ->
  DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl stg=(ds',zr) ->
  munch (A.writes F d LBL pv so oc sp ds) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' -> stk psegsAUS m' (ac_lo F) sp -> N.returned F R d s m LA LBL HA pv so oc ds ds' zr m' ->
  MemInvAc LR HP AI F R (Q.hsd04 slot (zr_strm zr) ds' (Z.lor hn 256) d) s m' c.
Proof.
  intros F R d s m m' c LA LBL er HA idx pv so oc sp hn lvl stg z ds ds' zr
    site opened rep di held ptr positive global capacity stack model writes mono inv rt stk returned.
  pose proof held as [small slot].
  pose proof opened as (_ & _ & _ & _ & scratch_before & heap & _ & aef & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & errno & _).
  pose proof rep as (_ & (_ & slots) & _).
  pose proof (slots (N.to_nat idx) ltac:(lia)) as selected.
  rewrite <-!KitFacts.nthN_nth,slot,ptr in selected. destruct selected as (_ & _ & (b & arena & address & size) & _).
  assert (member:In b LA) by (apply In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact arena).
  assert (base:ab3_addr b+16<=pv) by lia.
  assert (span:pv+112<=ab3_addr b+ab3_size b) by lia.
  destruct (DeflateParamsBufferA.buffer F R d s m c LA LBL er so oc opened positive global capacity)
    as (op & _ & _ & scratch & _ & _ & above & _).
  destruct returned as (stream & _ & _ & _ & _ & header & heap_after & fake).
  pose proof (A.located d LA LBL pv so oc ds b op member base span scratch capacity) as located.
  pose proof (A.kept F R d s m m' LA LBL pv so oc sp ds site heap stack writes mono fake) as outside.
  pose proof (A.image_cells F R d s m m' LA LBL pv so oc sp ds b op site heap member base span scratch capacity
    stack writes mono) as image_cells.
  destruct (CallerHeapFrameA.regions F R s m m' LA LBL sp _ site (proj1 stack) heap located outside)
    as (stack_bytes & image_bytes & shadow & vm & input & headers).
  set (n:=Z.lor hn 256) in *.
  set (next:=Q.hsd04 idx (zr_strm zr) ds' n d).
  assert (used:Z.land n DslZlib.DEF_USED<>0).
  { change (Z.land (Z.lor hn 256) 256<>0).
    intro bad. apply (f_equal (fun w => Z.testbit w 8)) in bad.
    cbv beta in bad;rewrite Z.land_spec,Z.lor_spec in bad.
    change ((Z.testbit hn 8 || true) && true = false)%bool in bad.
    now destruct (Z.testbit hn 8). }
  pose proof (DeflateParamsRefileA.refile_with_output F R d s m m' c LA LBL er HA idx z ds n pv sp
    so oc op _ lvl stg ds' zr opened rep di small slot ptr scratch capacity above heap_after outside model used header stream) as table.
  destruct (DeflateParamsHandleStateA.state F R d s m c LA LBL er idx z ds n (zr_strm zr) ds' opened di held)
    as (rel & wf & gzip).
  pose proof (DeflateParamsScratchA.scratch F R s m m' d next LA LBL heap_after scratch_before eq_refl image_cells) as scratch_after.
  assert (schedule:aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' next).
  { destruct aef as (active & count & length & data & tail & bytes).
    split;[apply image_cells;[vm_compute;easy|exact active]|].
    split;[apply image_cells;[vm_compute;easy|exact count]|].
    split;[apply image_cells;[vm_compute;easy|exact length]|].
    exists data;split;[exact tail|]. apply image_cells;[vm_compute;easy|exact bytes]. }
  assert (errno_cell:rw_cells psegsAUS m' RERRNO_A [C4 er]).
  { apply image_cells;[vm_compute;easy|].
    destruct opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & cell & _).
    exact cell. }
  apply (proj2 (MemInvAc_iff LR HP AI F R next s m' c));exists LA,LBL,er.
  eapply (ZlibCallerInvariantA.opened_with_gzip F R R d next s s m m' c LA LBL er er sp);
    first [exact site|exact opened|exact (proj1 stack)|exact (proj2 stack)|apply AFpZone.fpk_refl
      |exact stack_bytes|exact image_bytes|exact shadow|exact vm|exact input|exact headers|exact heap_after
      |exact schedule|exact inv|exact rt|exact stk|exact rel|exact wf|exact gzip|exact scratch_after
      |exact (ex_intro _ HA table)|reflexivity|exact errno|exact errno_cell].
Qed.
