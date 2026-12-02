(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushReportOutputA PushStatusWalkA PushVolumesA MessageHeapAU DeflateParamsBufferA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Output:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportOutputA. Module Heap:=Output.Heap. Module Note:=Output.Note. Module Base:=Output.Base.
Module Walk:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushStatusWalkA.
Section Payload.
Context {rc:runConstT} (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (mx:mem) (c:vmc).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let vm:=V_A F. Let W:=Note.noteWA G sp.
Lemma status resv sv pv inp outp bytes cap zr m1 mn :
 B.ctx13 resv F FB sv -> MemInvAc LR HP AI G R d s mx c -> 0<outp<2^64 -> zlength (zr_output zr)<=16384 ->
 Forall (fun b=>0<=b<256) (zr_output zr) -> PushVolumesA.fields mx pv inp outp bytes cap zr ->
 munch (Walk.writes F) mx m1 -> wmono psegsAUS mx m1 -> munch W m1 mn -> wmono psegsAUS m1 mn ->
 Output.payload W mn outp (zr_output zr).
Proof.
 intros (ctx & top & fake & _) (la & lbl & er & opened) positive size typed (_ & front & global) spill writable noted mono.
 pose proof opened as (_ & _ & _ & _ & _ & heap & _).
 pose proof ctx as (aligned & floor & depth & height & ceiling & _ & _ & layout_top & fake_range & _).
 pose proof (@ATOP_lo rc) as bottom. pose proof (@ATOP_hi rc) as upper. unfold ATOP_MIN in bottom;unfold ATOP_MAX in upper.
 set (used:=zlength (zr_output zr)). assert (bound:0<=used<=16384) by (unfold used,zlength in *;lia).
 destruct (DeflateParamsBufferA.buffer G R d s mx c la lbl er outp used opened positive global bound) as (op & _ & _ & scratch & _ & _ & above & end_out & _).
 assert (present:In (op,outp-16,16400) (ac_lb G++la++lbl)) by (apply in_or_app;right;apply in_or_app;left;now apply Heap.In_scr_tailA).
 pose proof (MessageHeapAU.note_apart F FB R (psa_m s) la lbl mx op (outp-16) 16400 top ctx heap (Heap.In_LBa_l _ _ _ _ present)) as disjoint.
 assert (away:disjoint_from W outp used) by (eapply ASpKitSAU.disjoint_from_sub;[exact disjoint|lia|change (outp+used<=outp-16+16400);lia]).
 assert (static:disjoint_from W AddrAUS.d_sc_out 8).
 { pose proof (Base.ablk_lin _ _ fake_range) as (fake_low & fake_pos & fake_end & _).
   assert (vm_low:AddrAUS.img_hi<=vm) by (unfold vm,actx_okA in *;tauto).
   unfold W,Note.noteWA,sp,shadow_of,SHB,Base.AIMG_HI in *; cbn [disjoint_from];unfold G.
   change (ac_lo (arm_ctxA F FB)) with (ac_lo F). change (ac_L (arm_ctxA F FB)) with (ac_L F). change (V_A (arm_ctxA F FB)) with vm.
   repeat split;first [exact I|left;lia|right;lia|left;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia]. }
 eapply Output.payload_keep;[|exact noted|exact mono]. split;[split;[exact positive|]|].
 - eapply rw_cells_transport;[exact global|exact spill|exact writable|].
   change (disjoint_from (Walk.writes F) AddrAUS.d_sc_out 8).
   unfold Walk.writes,sp,ARM_STACK_A,SAU_DS_FRAME in *;cbn [disjoint_from];split;[left;lia|exact I].
 - pose proof (SysStep.rw_cells_bytes_at _ _ _ _ front) as raw;cbn [cells_bytes cbytes] in raw;rewrite app_nil_r in raw.
   split;[|exact (conj typed (conj size (conj away static)))].
   eapply bytes_at_transport;[exact raw|exact spill|]. unfold Stdio.to_bytes;rewrite length_map.
   change (disjoint_from (Walk.writes F) outp used).
   unfold Walk.writes,sp,ARM_STACK_A,SAU_DS_FRAME in *;cbn [disjoint_from];intuition lia.
Qed.
End Payload.
