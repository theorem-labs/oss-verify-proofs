(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushBandsA PushReadyA PushRepresentationA PushNativeFrameA DriverAstrPushCloseAU DriverAstrPushInvokeAU DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ZArmsDef2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Invoke:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushInvokeAU.
Module Ready:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushReadyA. Module Mark:=Ready.Mark. Module HS:=Mark.HS.
Module Restore:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushRepresentationA. Module Q:=Restore.Q.
Module Native:=Invoke.Native. Module Frame:=Invoke.Frame. Module Layout:=Invoke.Layout.
Module Bands:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushBandsA. Module Foot:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushNativeFrameA.
Section Return.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:footprint) (d0 d:DS) (s:PStateA) (m:mem) (c:vmc) (sv:list word)
 (slot:N) (hn:Z) (z:zstrm) (ds:deflate_state) (pv inp outp:Z) (bytes:list Z) (cap fl:N).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let dst:=Frame.write_fields (Layout.writes F pv inp outp bytes cap) m.
Variables (la lbl:list (aptrA*Z*Z)) (er:word) (ha:Z->option Z) (ds':deflate_state) (zr:ZRet) (mr:mem).
Let used:=Z.lor hn 256. Let pending:=Q.hsd04 slot (zr_strm zr) ds' hn d. Let filed:=Q.hsd04 slot (zr_strm zr) ds' used d.
Let oldrep:mem->DS->list Z->list (aptrA*Z*Z)->list (aptrA*Z*Z)->Prop:=fun mx _ ps la lbl=>LR mx filed ps la lbl.
Let cx:=HS.hsc_HS slot pv used c.
Theorem record  q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fr fc K :
 B.ctx13 resv F FB sv -> B.st13c LR HP AI F FB R d s m c sv (wz hn) -> B.room13 d0 21 d -> B.src13 d c slot hn z ds pv (wz hn) ->
 Invoke.Reads.Flush.spills F cap m -> MemInvAc LR HP AI G R d s dst c -> Invoke.Input.buffers F dst inp outp bytes -> Frame.stores (Layout.writes F pv inp outp bytes cap) m dst ->
 Native.H.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA HP AI G R d s dst c la lbl er ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha dst d (pws c) la lbl -> 0<=Z.of_N cap<=16384 ->
 Invoke.Filing.outcome d slot hn ds ds' zr -> Native.effects G R d s dst la lbl ha pv inp outp (Z.of_N cap) bytes ds ds' zr sp mr ->
 (forall mx ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
   MemInvAc LR HP AI G R filed s mx cx -> presFA AI G (winVA G) dst mr -> presFA AI G (winVA G) mr mx ->
   (forall a cs, (a+Z.of_nat(cells_size cs)<=AddrAUS.img_hi \/ sp<=a) -> rw_cells psegsAUS dst a cs -> rw_cells psegsAUS mr a cs) ->
   munch [(V_A F+192,V_A F+576);(sp-16,sp)] mr mx -> wmono psegsAUS mr mx -> True ->
   evtFA psegsAUS R K (Mark.after F FB pv  fl (zr_rc zr) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mx)) ->
 evtFA psegsAUS R K (Invoke.returned F FB pv cap fl  (zr_rc zr) q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fr fc mr).
Proof.
 intros ctx state room source spill closed buffers trace opened lib cap_ok outcome effects next.
 pose proof ctx as (ok & top & fake & _). pose proof (actx_site_pushA F FB ok fake) as site. fold G in site.
 pose proof state as (fp & _ & (_ & saved_hn) & _). pose proof source as (ptr_range & _ & small & number & held & ptr).
 pose proof room as (room0 & _ & progress & good). pose proof ok as (_ & floor & reserve & _). unfold SAU_DS_FRAME in top.
 assert (depth:ac_lo G+Native.Foot.DEFL_STACK_A<=sp<=ac_sp G) by (change (ac_lo F+45056<=ac_s1 F<=ac_sp F);unfold ARM_STACK_A in reserve;lia).
 assert (stack:ac_lo G<=sp<=ac_sp G) by (change Native.Foot.DEFL_STACK_A with 45056 in depth;lia).
 pose proof buffers as (_ & pos & _ & _ & _ & _ & global & _).
 pose proof (Foot.modifications G R d s dst mr la lbl ha pv inp outp (Z.of_N cap) sp bytes ds ds' zr effects (proj1 depth)) as (writes & mono).
 pose proof (Bands.bands G R d s dst c la lbl er ha slot hn pv outp (Z.of_N cap) sp z ds site opened lib small held ptr pos global cap_ok depth) as (below & bands).
 pose proof (Bands.cells G R d s dst mr la lbl ha pv inp outp (Z.of_N cap) sp bytes ds ds' zr effects bands (proj1 depth)) as saved.
 pose proof (Foot.frame G R d s dst mr c la lbl er ha slot hn pv inp outp (Z.of_N cap) sp bytes z ds ds' zr effects site opened lib small held ptr pos global cap_ok depth) as (native_kept & _).
 pose proof effects as (_ & _ & _ & valid & runtime & stack_bytes & _).
 pose proof (Restore.restore G R d s dst mr c la lbl er ha slot pv outp (Z.of_N cap) sp hn inp bytes z ds ds' zr site opened lib good (conj small held) ptr pos global cap_ok stack outcome writes mono valid runtime stack_bytes effects) as restored.
 assert (partial:MemInvAc oldrep HP AI G R pending s mr c).
 { apply (proj2 (Native.H.MemInvAc_iff oldrep HP AI G R pending s mr c));exists la,lbl,er. pose proof (proj2 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) closed)) as (astr & data & typed).
   destruct restored as (vat & rel & wf & chain & scratch & heap & obj & rest).
   refine (conj vat (conj rel (conj wf (conj chain (conj scratch (conj heap (conj (conj obj _) rest))))))).
   exists astr;split;[eapply saved;[left;vm_compute;easy|exact data]|exact typed]. }
 assert (ordinary:MemInvAc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA HP AI G R d s dst c).
 { apply (proj2 (Native.H.MemInvAc_iff _ HP AI G R d s dst c));now exists la,lbl,er. }
 assert (live:0<zlength(d_prog pending)).
 { change (0<zlength (d_prog d));rewrite (ArmKitPA.mf_progA _ _ _ progress);exact (proj2 room0). }
 assert (transport:forall p value,sp+88<=p -> rw_cells psegsAUS m p [C8 value] -> rw_cells psegsAUS mr p [C8 value]).
 { intros p value ge cell. apply saved;[right;lia|]. exact (Ready.upper F pv inp outp bytes cap m dst p value below ge trace cell). }
 pose proof (Ready.from_return resv F FB R d s dst mr c sv slot hn z ds pv oldrep pending ctx fp ordinary source partial live
   (transport (sp+112) (wz hn) ltac:(lia) saved_hn) (transport (sp+88) (wz (V_A F)) ltac:(lia) (proj2 spill))) as ready.
 assert (row: nthN slot (d_h pending) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def (zr_strm zr) ds');h_n:=hn|}).
 { unfold pending,Q.hsd04;rewrite A_hinsPfA.d_h_sd_hA. apply HS.nthN_setHS_same.
   pose proof opened as (_ & _ & wf & _);rewrite (vw_h_len _ wf);lia. }
 assert (file:HS.def_slot_setHS pending slot (zr_strm zr) ds' used=filed).
 { unfold HS.def_slot_setHS,pending,filed,Q.hsd04;rewrite A_hinsPfA.d_h_sd_hA,A_hinsPfA.set_nthN_twiceA,A_hinsPfA.sd_h_sd_hA;reflexivity. }
 eapply (Mark.call F FB R mr c slot hn pv cap fl (zr_rc zr)  q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fr fc K ready).
 intros mx ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 changed grows inv vat loaded.
 assert (marked:MemInvAc LR HP AI G R filed s mx cx /\ presFA AI G (winVA G) mr mx).
 { unfold cx;rewrite <-ptr,<-file. eapply (DriverAstrPushCloseAU.close oldrep G R pending s mr c slot (zr_strm zr) ds' hn used mx sp);
   first [exact site|exact partial|exact small|exact row|exact (ZArmsDef2S.lor_DEF_USED_u64 hn number)|intros ? ? h;now rewrite file|
     exact changed|exact grows|exact inv|now rewrite ptr|change Native.Foot.DEFL_STACK_A with 45056 in depth;change (ac_lo F+45056<=sp<=ac_sp F) in depth;change (ac_lo F+4096<=sp-16);lia|change (ac_s1 F<=ac_sp F-32);lia]. }
 exact (next mx ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (proj1 marked) native_kept (proj2 marked) saved changed grows loaded).
Qed.
End Return.
