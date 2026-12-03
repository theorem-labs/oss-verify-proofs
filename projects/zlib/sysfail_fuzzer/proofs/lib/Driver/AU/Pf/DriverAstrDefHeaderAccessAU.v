(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Access.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(p:aptrA)(hb:Z)
 (pre tail lb:list(aptrA*Z*Z))(er:word).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F.
Hypotheses (ctx:actx_okA F)(top:ac_sp F=sp+SAU_DS_FRAME)
 (opened:MemInvAo LR HP AI G R d s m c (pre++(p,hb-16,96)::tail) lb er).
Lemma field (off size:Z) : 0<=off -> 0<size -> off+size<=80 ->
 let ptr:=hb+off in let sh:=shadow_of ptr in
 0<hb /\ hb+80<=sp /\ hb mod 8=0 /\ sp+120<=2^64 /\ sp mod 8=0 /\
 0<=sh<sp /\ (sh<hb \/ hb+80<=sh) /\
 ov_read_bytes psegsAUS m (wa sh) 1=Some [Z_to_bv 8 0] /\ rng R sh 1 /\ rng R ptr size /\ mem_inv psegsAUS m.
Proof.
 intros lo used endp ptr sh. pose proof opened as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderHeapA.geometry G R s m p hb pre tail lb heap) as (pos & upper & aligned & zero & shlow & shhigh & apart & shend & fr & fs).
 pose proof (@ATOP_hi rc) as ceiling. pose proof ctx as (sp16 & floor & depth & high & bound & _).
 assert (subsh:shadow_of hb<=sh<shadow_of hb+10) by (unfold sh,ptr;rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m hb 80 ptr 1 ltac:(lia) ltac:(unfold ptr;lia) ltac:(lia) ltac:(unfold ptr;lia) ltac:(lia) zero) as one.
 unfold shz0 in one. replace (nshz ptr 1) with 1%nat in one by (unfold nshz;replace (ptr+1-1) with ptr by lia;rewrite Z.sub_diag;reflexivity).
 pose proof (u8ro_read psegsAUS m (shadow_of ptr) [Z_to_bv 8 0] 0 (Z_to_bv 8 0) (wa sh) one eq_refl ltac:(lia) ltac:(rewrite Z.add_0_r;reflexivity)) as val.
 unfold sp,SAU_DS_FRAME,ARM_STACK_A in *. split;[exact pos|]. split;[lia|]. split;[exact aligned|]. split;[lia|].
 split;[Z.div_mod_to_equations;lia|]. split;[lia|]. split;[intuition lia|]. split;[exact val|]. split.
 - eapply ExecF.rng_sub';[exact fs|lia].
 - split;[eapply ExecF.rng_sub';[exact fr|unfold ptr;lia]|exact mi].
Qed.
End Access.
