(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushRunA PushArmA PushNativeA .
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflatePushFiling.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Import ListNotations. Local Open Scope Z_scope.
Module Flag:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushFlagA.
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition returned F FB pv (cap fl:N)  rcw q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fr fc m :=
 MS (arm_regsSAU F FB (wz (ZArmsGen.def_flushes fl)) (wz Flag.native_return) (wz (ac_gp F)) (wz RATP_A) q5 q6 q7
 (wz rcw) q11 q12 q13 q14 q15 q16 q17 (wz pv) (wz (pv+8)) (wz (Flag.Table.element fl)) (wz Flag.Guard.output_page) (wz SHB) (wz (V_A F)) q28 q29 q30 q31) fr (ret_pc (wz Flag.native_return)) fc None m (seg_rom psegsAUS).
Definition remaining := forall F FB R0 d0 m0 sv slot hn z ds pv inp outp R dy d s m c bytes cap fl ,
 let fs:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushCursorLayoutA.writes F pv inp outp bytes cap in let dst:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.write_fields fs m in
 B.ctx13 resv F FB sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> B.st13c LR HP AI F FB R d s m c sv (wz hn) -> B.room13 d0 21 d ->
 B.src13 d c slot hn z ds pv (wz hn) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushFlushA.spills F cap m -> MemInvAc LR HP AI (arm_ctxA F FB) R d s dst c ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushInputA.buffers F dst inp outp bytes -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.stores fs m dst -> DriverRuntimeKitA.kit dst -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 dst ->
 PushModel.public_result dy slot hn z ds bytes -> PushModel.operands dy=((cap,fl),d) ->
 forall la lbl er ha,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA HP AI (arm_ctxA F FB) R d s dst c la lbl er ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha dst d (pws c) la lbl -> forall ds' zr,
 DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall bytes (Z.of_N cap) z) (ZArmsGen.def_flushes fl)=(ds',zr) ->
 DeflatePushFiling.outcome d slot hn ds ds' zr -> forall mr fc q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fr,
 frm0 fc -> -2^31<=zr_rc zr<2^31 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushNativeA.effects (arm_ctxA F FB) R d s dst la lbl ha pv inp outp (Z.of_N cap) bytes ds ds' zr (ac_s1 F) mr ->
 implMDA R (PushModel.after_operands resv slot hn z ds bytes cap fl d) s (PushArmA.returned F FB R0 d0 m0 sv)
   (returned F FB pv cap fl  (zr_rc zr) q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fr fc mr).
Theorem through : remaining -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushRunA.remaining resv.
Proof.
 intros next F FB R0 d0 m0 sv slot hn z ds pv inp outp R dy d s m c bytes cap fl  t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 fr fc y2 y3 y4
  fs dst ctx growth rounding facts drawn state room source spill closed buffers trace mono changed inputs outputs kit kept.
 pose proof facts as guards;unfold PushModel.public_result in guards;rewrite drawn in guards.
 destruct guards as (member & model_facts & cap_ok & flush_ok & good & model_post).
 pose proof ctx as (ok & top & fake & _). pose proof ok as (aligned & floor & depth & upper & _). unfold SAU_DS_FRAME in top.
 pose proof state as (fp & _). pose proof source as (positive & hw & small & hn_range & held & ptr).
 pose proof buffers as (ip & op & _ & _ & _ & in_word & out_word & count & typed & contents).
 assert (ordinary:MemInvAc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA HP AI (arm_ctxA F FB) R d s dst c) by (exact closed).
 destruct ordinary as (la & lbl & er & opened). pose proof opened as (_ & _ & _ & _ & _ & _ & (ha & lib) & _).
 destruct (DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall bytes (Z.of_N cap) z) (ZArmsGen.def_flushes fl)) as [ds' zr] eqn:call.
 change (let '(st,r):=DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall bytes (Z.of_N cap) z) (ZArmsGen.def_flushes fl) in DeflatePushFiling.outcome d slot hn ds st r) in model_post.
 rewrite call in model_post.
 assert (even:bv_unsigned (wz Flag.native_return) mod 2=0) by (vm_compute;reflexivity).
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.implMDA_prefix23. unfold Flag.native,arm_regsSAU.
 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushNativeA.run (arm_ctxA F FB) R d s dst c la lbl er ha slot pv inp outp (Z.of_N cap) hn (ZArmsGen.def_flushes fl) bytes z ds ds' zr) with (sp:=ac_s1 F);
   first [exact (actx_site_pushA F FB ok fake)|exact fp|exact opened|exact lib|exact small|exact held|exact ptr|exact ip|exact op|exact in_word|exact out_word|
   exact cap_ok|change (0<=zlength bytes<=8192);unfold zlength in *;lia|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.fields _ _ _ _ _ _ inputs outputs)|exact contents|exact typed|
   change (ac_s1 F<=ac_sp F-32);lia|change (ac_s1 F mod 16=0);clear -top aligned;Z.div_mod_to_equations;lia|
   change (ac_sp F-ARM_STACK_A+65536<=ac_s1 F);unfold ARM_STACK_A in *;lia|exact even|exact rounding|exact flush_ok|exact good|exact call|idtac].
 intros mr fc' q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 round' rc_bound effects.
 exact (next F FB R0 d0 m0 sv slot hn z ds pv inp outp R dy d s m c bytes cap fl 
   ctx growth state room source spill closed buffers trace kit kept facts drawn la lbl er ha opened lib ds' zr call model_post
   mr fc' q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fr round' rc_bound effects).
Qed.
End Driver.
