(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushReportAU DriverAstrPushFirstAU DriverAstrPushArmAU PushVolumesA PushReadyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushReportModel PushModel DeflateNewModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz.
Import ListNotations. Local Open Scope Z_scope.
Module First:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushFirstAU.
Section Driver.
Context {rc:runConstT} (resv:list(Z*Z)).
Definition remaining := forall F FB R0 d0 m0 sv slot hn z ds pv inp outp R dy d s m c bytes cap fl,
 let G:=arm_ctxA F FB in let sp:=ac_s1 F in let fs:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushCursorLayoutA.writes F pv inp outp bytes cap in let dst:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.write_fields fs m in
 B.ctx13 resv F FB sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> B.st13c LR HP AI F FB R d s m c sv (wz hn) -> B.room13 d0 21 d -> B.src13 d c slot hn z ds pv (wz hn) ->
 DriverAstrPushFlushAU.spills F cap m -> MemInvAc LR HP AI G R d s dst c -> DriverAstrInflatePushInputAU.buffers F dst inp outp bytes -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.stores fs m dst -> DriverRuntimeKitA.kit dst ->
 presFA AI G (winArmSAU F FB) m0 dst -> PushModel.public_result dy slot hn z ds bytes -> PushModel.operands dy=((cap,fl),d) ->
 forall la lbl er ha, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA HP AI G R d s dst c la lbl er ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha dst d (pws c) la lbl -> forall ds' zr,
 DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall bytes (Z.of_N cap) z) (ZArmsGen.def_flushes fl)=(ds',zr) ->
 DeflatePushFiling.outcome d slot hn ds ds' zr -> forall mr,
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushNativeA.effects G R d s dst la lbl ha pv inp outp (Z.of_N cap) bytes ds ds' zr sp mr ->
 forall mx (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) fc,
 let filed:=PushReportModel.filed slot hn ds' zr d in let cx:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.hsc_HS slot pv (Z.lor hn 256) c in
 frm0 fc -> -2^31<=zr_rc zr<2^31 -> MemInvAc LR HP AI G R filed s mx cx -> presFA AI G (winVA G) dst mr -> presFA AI G (winVA G) mr mx ->
 (forall a cs,(a+Z.of_nat (cells_size cs)<=AddrAUS.img_hi \/ sp<=a) -> rw_cells psegsAUS dst a cs -> rw_cells psegsAUS mr a cs) ->
 munch [(V_A F+192,V_A F+576);(sp-16,sp)] mr mx -> wmono psegsAUS mr mx -> True ->
 PushVolumesA.fields mx pv inp outp bytes cap zr -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushSpillsA.slots F pv bytes mx ->
 forall dn sn Rn mn, First.post F FB R filed s mx cx hn pv bytes cap fl zr (tt,dn) sn Rn mn ->
 implMDA Rn (PushReportModel.output resv zr dn) sn (DriverAstrPushArmAU.returned F FB R0 d0 m0 sv) mn.
Theorem through : remaining -> DriverAstrPushReportAU.remaining resv.
Proof.
 intros next F FB R0 d0 m0 sv slot hn z ds pv inp outp R dy d s m c bytes cap fl G sp fs dst ctx growth state room source spill closed buffers trace kit kept facts draw
   la lbl er ha opened lib ds' zr call outcome mr effects mx ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc filed cx rounding rc_bound represented before after saved changes mono loaded.
 pose proof ctx as (ok & top & fake & _). pose proof (actx_site_pushA F FB ok fake) as site. fold G in site.
 pose proof state as (fp & _ & (_ & oldhn) & _). pose proof source as (positive & _ & small & number & held & ptr).
 pose proof room as (((pc & initial_alloc & initial_out) & prog) & _ & progress & _).
 pose proof buffers as (_ & op & _ & _ & _ & _ & global & size_ok & typed & _).
 assert (choice:(fl<7)%N).
 { unfold PushModel.operands,DeflateNewModel.choice in draw. destruct (DeflateNewModel.draw dy) as [lo d1],(DeflateNewModel.draw d1) as [hi d2],(DeflateNewModel.draw d2) as [b dc].
   injection draw as _ <- _. apply N.mod_lt;discriminate. }
 pose proof facts as guards;unfold PushModel.public_result in guards;rewrite draw in guards. destruct guards as (_ & _ & capacity & flag & _).
 pose proof ok as (_ & floor & reserve & _). assert (depth:ac_lo G<=sp-16 /\ sp<=ac_sp G) by
   (change (ac_lo F<=ac_s1 F-16 /\ ac_s1 F<=ac_sp F);unfold SAU_DS_FRAME in top;unfold ARM_STACK_A in reserve;lia).
 assert (globalr:rw_cells psegsAUS mr AddrAUS.d_sc_out [C8 (wz outp)]) by (apply saved;[left;vm_compute;easy|exact global]).
 pose proof (PushVolumesA.marked F FB R d s dst mr mx c la lbl er ha slot hn pv inp outp bytes cap z ds ds' zr site (proj1 depth) opened lib small held ptr op global capacity effects globalr changes mono) as fields.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushSpillsA.marked_stack F slot mr mx ok ltac:(change (ac_lo G<=sp);lia) small changes mono) as marked_stack.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushSpillsA.marked_pointer F slot dst c (Z.lor hn 256) pv (proj1 opened) small) as pointed. fold cx in pointed.
 pose proof outcome as (row & _). assert (selected:h_p (nthN slot (d_h filed) h_empty)=Some (ZO_def (zr_strm zr) ds')) by now rewrite row.
 assert (ordinary:MemInvAc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA HP AI G R d s dst c) by now exists la,lbl,er.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushCursorAccessA.stream G R d s dst c slot ds z pv ordinary small ltac:(now rewrite held) ptr) as (blk & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ blk) as (_ & _ & atop & _). assert (below:pv+112<=sp) by (change (ac_lo F<=sp-16 /\ sp<=ac_sp F) in depth;lia).
 assert (upper:forall a val,sp<=a -> rw_cells psegsAUS dst a [C8 val] -> rw_cells psegsAUS mx a [C8 val]) by
   (intros a val high cell;apply marked_stack;[exact high|apply saved;[now right|exact cell]]).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushSpillsA.transport F pv bytes cap dst mx upper (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushSpillsA.written F pv inp outp bytes cap m dst below trace)) as slots.
 pose proof effects as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & consumed & volume & _).
 assert (registered:rw_cells psegsAUS mx (sp+112) [C8 (wz hn)] /\ rw_cells psegsAUS mx (sp+80) [C8 (wz (Z.of_N cap))] /\ rw_cells psegsAUS mx (sp+88) [C8 (wz (V_A F))]).
 { destruct spill as [cap_cell vm_cell]. split;[|split];apply upper;try lia.
   - exact (PushReadyA.upper F pv inp outp bytes cap m dst (sp+112) (wz hn) below ltac:(unfold sp;lia) trace oldhn).
   - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushSpillsA.capacity_spill F pv inp outp bytes cap m dst below trace cap_cell).
   - exact (PushReadyA.upper F pv inp outp bytes cap m dst (sp+88) (wz (V_A F)) below ltac:(unfold sp;lia) trace vm_cell). }
 assert (budget:d_out_bytes filed+239<2^63) by (change (d_out_bytes d+239<2^63);pose proof (ArmKitPA.mf_out_bytesA _ _ _ progress);unfold ARM_OUT_MAX,ARM_NOTES_MAX in initial_out;lia).
 unfold PushReportModel.report. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.implMDA_bindD23 with (Q1:=First.post F FB R filed s mx cx hn pv bytes cap fl zr).
 - eapply (First.note resv F FB sv R filed s mx cx slot hn pv inp outp bytes cap fl ds' zr);
   first [exact ctx|exact fp|exact represented|exact small|exact selected|exact pointed|exact number|exact choice|exact flag|exact (proj2 capacity)|exact size_ok|exact rc_bound|exact consumed|exact volume|exact budget|exact rounding|exact fields|exact slots|exact registered|exact loaded].
 - intros [] dn sn Rn mn note. exact (next F FB R0 d0 m0 sv slot hn z ds pv inp outp R dy d s m c bytes cap fl ctx growth state room source spill closed buffers trace kit kept facts draw
   la lbl er ha opened lib ds' zr call outcome mr effects mx ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc rounding rc_bound represented before after saved changes mono loaded fields slots dn sn Rn mn note).
Qed.
End Driver.
