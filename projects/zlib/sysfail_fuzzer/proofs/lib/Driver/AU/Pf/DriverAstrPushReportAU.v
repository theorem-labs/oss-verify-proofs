(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushPostAU DriverAstrPushArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushReportModel PushModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Import ListNotations. Local Open Scope Z_scope.
Module Post:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushPostAU. Module I:=Post.Invoke. Module M:=PushReportModel.
Section Report.
Context {rc:runConstT} (resv:list(Z*Z)).
Definition remaining := forall F FB R0 d0 m0 sv slot hn z ds pv inp outp R dy d s m c bytes cap fl,
 let G:=arm_ctxA F FB in let sp:=ac_s1 F in let fs:=I.Layout.writes F pv inp outp bytes cap in let dst:=I.Frame.write_fields fs m in
 B.ctx13 resv F FB sv -> I.Input.Zone.fpk (ac_L F) R0 R -> B.st13c LR HP AI F FB R d s m c sv (wz hn) -> B.room13 d0 21 d -> B.src13 d c slot hn z ds pv (wz hn) ->
 I.Reads.Flush.spills F cap m -> MemInvAc LR HP AI G R d s dst c -> I.Input.buffers F dst inp outp bytes -> I.Frame.stores fs m dst -> DriverRuntimeKitA.kit dst ->
 presFA AI G (winArmSAU F FB) m0 dst -> PushModel.public_result dy slot hn z ds bytes -> PushModel.operands dy=((cap,fl),d) ->
 forall la lbl er ha, I.Native.H.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA HP AI G R d s dst c la lbl er ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha dst d (pws c) la lbl -> forall ds' zr,
 DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall bytes (Z.of_N cap) z) (ZArmsGen.def_flushes fl)=(ds',zr) ->
 I.Filing.outcome d slot hn ds ds' zr -> forall mr,
 I.Native.effects G R d s dst la lbl ha pv inp outp (Z.of_N cap) bytes ds ds' zr sp mr ->
 forall mx ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc,
 let filed:=M.filed slot hn ds' zr d in let cx:=Post.HS.hsc_HS slot pv (Z.lor hn 256) c in
 frm0 fc -> -2^31<=zr_rc zr<2^31 -> MemInvAc LR HP AI G R filed s mx cx -> presFA AI G (winVA G) dst mr -> presFA AI G (winVA G) mr mx ->
 (forall a cs,(a+Z.of_nat (cells_size cs)<=AddrAUS.img_hi \/ sp<=a) -> rw_cells psegsAUS dst a cs -> rw_cells psegsAUS mr a cs) ->
 munch [(V_A F+192,V_A F+576);(sp-16,sp)] mr mx -> wmono psegsAUS mr mx -> True ->
 implMDA R (M.report resv hn bytes cap fl zr filed) s (DriverAstrPushArmAU.returned F FB R0 d0 m0 sv)
   (Post.Mark.after F FB pv  fl (zr_rc zr) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mx).
Theorem through : remaining -> I.remaining resv.
Proof.
 intros next F FB R0 d0 m0 sv slot hn z ds pv inp outp R dy d s m c bytes cap fl  fs dst ctx growth state room source spill closed buffers trace kit kept facts draw
   la lbl er ha opened lib ds' zr call outcome mr fc q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fr rounding rc_bound effects.
 pose proof facts as bounds;unfold PushModel.public_result in bounds;rewrite draw in bounds. destruct bounds as (_ & _ & cap_ok & _).
 apply I.C.implMDA_prefix23. eapply (Post.record resv F FB R d0 d s m c sv slot hn z ds pv inp outp bytes cap fl la lbl er ha ds' zr mr 
   q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fr fc _ ctx state room source spill closed buffers trace opened lib cap_ok outcome effects).
 intros mx ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 represented before after saved changes mono loaded. apply ExecF.evtF_done.
 unfold implMDA. rewrite (M.after_native resv slot hn z ds bytes cap fl d s ds' zr call).
 exact (next F FB R0 d0 m0 sv slot hn z ds pv inp outp R dy d s m c bytes cap fl ctx growth state room source spill closed buffers trace kit kept facts draw
   la lbl er ha opened lib ds' zr call outcome mr effects mx ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc rounding rc_bound represented before after saved changes mono loaded).
Qed.
End Report.
