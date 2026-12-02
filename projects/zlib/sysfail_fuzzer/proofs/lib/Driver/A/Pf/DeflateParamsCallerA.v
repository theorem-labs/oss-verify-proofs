(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBodyA DeflateParamsEntryA
  DeflateParamsByteA DeflateParamsScopeA DeflateParamsSelectA DeflateParamsSlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA DriverDispatchA DriverCloseSiteA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.

Section Caller.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.

 
Definition enter (close : DriverCloseSiteA.close_spec resv) :=
  DeflateParamsBodyA.head04 resv LR HP AI DriverRuntimeKitA.kit
    (DeflateParamsEntryA.store resv) (DeflateParamsEntryA.want resv close)
    (DeflateParamsByteA.byte resv) DriverDispatchA.exit_kit_keep.

 
Definition select :=
  DeflateParamsBodyA.mid04 resv LR HP AI DeflateParamsScopeA.frame
    (DeflateParamsScopeA.close_scope resv) (DeflateParamsScopeA.open_scope resv)
    (DeflateParamsSelectA.output_pointer resv).
Definition mark_used :=
  DeflateParamsBodyA.hset04 resv AI DeflateParamsScopeA.frame (DeflateParamsSlotA.set_used resv).
End Caller.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A04_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsOperationA DeflateParamsBodyA DeflateParamsBoundA
  DeflateParamsScopeA DeflateParamsStreamA DeflateParamsNativeA DeflateParamsUpdateA DeflateParamsAfterA DeflateParamsBufferA
  DeflateParamsFrameA DeflateParamsRepresentationA PrimeUpdateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmHsetSA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflateParamsBodyA.
Module A:=DeflateParamsAfterA.
Module N:=DeflateParamsNativeA.
Section Caller.
Context {rc:runConstT}.
Theorem params_call resv : DeflateParamsOperationA.params_call resv.
Proof.
  intros F FB R d0 d s m sv hw slot pv so oc w40 w56 rcw k hn lvl stg z ds ds' zr
    t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc ctx bounded room block held cap level strategy f0 model.
  destruct bounded as (c & z0 & ds0 & n0 & frame & _ & ptr & positive & global & _ & _ & cursors & _ & saved & _).
  pose proof frame as (fp & inv & _). pose proof held as (small & at_slot).
  pose proof ctx as (ok & top & fake & len & reserved).
  pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
  set (G:=arm_ctxA F FB) in *.
  destruct (DeflateParamsStreamA.stream G R d s m c slot z ds (Z.lor hn 256) pv inv small at_slot ptr)
    as (la & lb & er & ha & p & a & sz & opened & lib & _ & member & base & span & _).
  pose proof opened as (_ & _ & _ & _ & _ & heap & _).
  assert (capacity:0<=Z.of_N oc<=16384) by (change (oc<=16384)%N in cap;lia).
  destruct (DeflateParamsBufferA.buffer G R d s m c la lb er so (Z.of_N oc) opened positive global capacity)
    as (op & j & tail & scratch & _).
  pose proof (PrimeUpdateA.stack F ok top) as (hi & aligned & _).
  pose proof ok as (_ & floor & depth & ceil & upper & _). pose proof (@ATOP_lo rc) as lowtop.
  assert (high:ac_s1 F<=ac_sp G-32) by exact hi.
  assert (enough:ac_sp G-ARM_STACK_A+65536<=ac_s1 F) by (change (ac_sp F-ARM_STACK_A+65536<=ac_s1 F);unfold ARM_STACK_A,SA_DS_FRAME in *;lia).
  assert (stack:ac_lo G<=ac_s1 F<=ac_sp G) by (change (ac_lo F<=ac_s1 F<=ac_sp F);unfold ARM_STACK_A,SA_DS_FRAME in *;lia).
  assert (unsigned:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply MState.unsigned_lit;unfold ARM_STACK_A,SA_DS_FRAME in *;lia).
  assert (even:bv_unsigned (wz SA4_RET_PAR) mod 2=0) by (vm_compute;reflexivity).
  change (DeflateParamsBoundA.Native.zs_cursorsA m pv 0 0 (so+0) (Z.of_N oc-0)) in cursors.
  rewrite Z.add_0_r,Z.sub_0_r in cursors.
  unfold arm_regsSA. eapply ExecF.evtF_mono.
  - eapply (N.run G R d s m c la lb er ha slot pv so (Z.of_N oc) (Z.lor hn 256) lvl stg z ds ds' zr);
    first [exact site|exact fp|exact opened|exact lib|exact block|exact small|exact at_slot|exact ptr|exact positive|exact global
          |exact capacity|exact cursors|exact level|exact strategy|exact high|exact aligned|exact enough|exact even|exact f0|exact model].
  - intros ms (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & fc' & m' & -> & f1 & rc_ok &
      mu & mono & mi & rt & stk & _ & returned).
    rewrite unsigned in mu,stk. rewrite app_assoc in mu.
    change (munch (A.writes G d lb pv so (Z.of_N oc) (ac_s1 F) ds) m m') in mu.
    pose proof (DeflateParamsRepresentationA.restore G R d s m m' c la lb er ha slot pv so (Z.of_N oc) (ac_s1 F) hn lvl stg z ds ds' zr
      site opened lib (proj2 (proj2 (proj2 room))) held ptr positive global capacity stack model mu mono mi rt stk returned) as newinv.
    destruct returned as (newstream & cursor & (junk & bytes) & length & typed & hdr & post & fk).
    assert (b0:ab3_addr (p,a,sz)+16<=pv) by (change (a+16<=pv);lia).
    assert (b1:pv+112<=ab3_addr (p,a,sz)+ab3_size (p,a,sz)) by (change (pv+112<=a+sz);lia).
    pose proof (A.frame G R d s m m' la lb pv so (Z.of_N oc) (ac_s1 F) ds (p,a,sz) op site heap member b0 b1 scratch capacity stack mu mono post fk) as keep.
    pose proof (A.real_stack G R d s m m' la lb pv so (Z.of_N oc) (ac_s1 F) ds (p,a,sz) op site heap member b0 b1 scratch capacity stack mu) as real.
    pose proof (DeflateParamsFrameA.vm_after resv _ F FB R R d _ s s m m' c c sv hw (wz 0) (wz 0) ctx frame fp newinv keep real) as newframe.
    destruct (DeflateParamsUpdateA.state G R d d0 s m c la lb er ha slot pv (Z.of_N oc) (Z.lor hn 256) lvl stg k z ds ds' zr
      opened lib held ptr ltac:(lia) room block model) as (room' & block' & held').
    exists fc',m'. split.
    + unfold Q.ret04. rewrite (MState.ret_pc_even SA4_RET_PAR) by (vm_compute;intuition congruence). do 16 eexists;reflexivity.
    + split;[exact f1|]. split;[exact rc_ok|]. split.
      * exists c,(zr_strm zr),ds',(Z.lor hn 256). split;[exact newframe|]. split;[exact held'|]. split;[exact ptr|]. split;[exact positive|]. split.
        -- eapply (A.image_cells G R d s m m' la lb pv so (Z.of_N oc) (ac_s1 F) ds (p,a,sz) op site heap member b0 b1 scratch capacity stack mu mono);
          [vm_compute;easy|exact global].
        -- split;[exact cap|]. split;[unfold zlength in *;lia|]. split;[exact cursor|]. split.
           ++ exact (proj1 (proj1 (ABytes.rw_cells_app psegsAS m' so [CB (List.length (zr_output zr)) (to_bytes (zr_output zr))] _) bytes)).
           ++ split;[eapply (A.stack_cells G R d s m m' la lb pv so (Z.of_N oc) (ac_s1 F) ds (p,a,sz) op site heap member b0 b1 scratch capacity stack mu mono);[lia|exact saved]|exact typed].
      * split;[apply ArmHsetSA.presFA_winArmHS;exact keep|exact (conj room' (conj block' held'))].
Qed.
End Caller.
