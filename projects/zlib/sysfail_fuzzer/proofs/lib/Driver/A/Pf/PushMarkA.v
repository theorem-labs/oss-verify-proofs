(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PushInvokeA PushScanA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmHsetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsDef2S.

Import ListNotations. Local Open Scope Z_scope.
Module Flag:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushFlagA.
Module HS:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmHsetSA.
Definition join_pc:=addr! (AddrAS.f_dsl_step+0x4bb0).
Section Record.
Context {rc:runConstT} (F:actxA) (FB:Z) (R:footprint) (m:mem) (c:vmc) (slot:N) (hn pv:Z) (cap fl:N) (rcw:Z).
Let v:=V_A F. Let sp:=ac_s1 F. Let used:=Z.lor hn 256. Let cx:=HS.hsc_HS slot pv used c.
Definition after ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mx := MS
 (arm_regsSA F FB (wz (ZArmsGen.def_flushes fl)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
 a0 a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz Flag.Guard.output_page) (wz (pv+8)) (wz (Z.of_N cap)) (wz rcw) (wz SHB) t3 t4 t5 t6) fr (wz join_pc) fc None mx (seg_rom psegsAS).
Definition ready := VAT psegsAS m v c /\ vmc_wf c /\ shz0 psegsAS m v VSIZE /\ mem_inv psegsAS m /\ 0<v /\ v+VSIZE<=2^47 /\
 v mod 8=0 /\ amem_rng v VSIZE /\ rng R v VSIZE /\ rng R (shadow_of v) (Z.of_nat (nshz v VSIZE)) /\ 0<pv<2^64 /\ 0<=hn<2^64 /\ (slot<16)%N /\
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.hset_findA (mv_h c) 0 16 pv=Some (Z.of_N slot) /\ nth_error (mv_h c) (Z.to_nat (Z.of_N slot))=Some (3,pv,hn) /\
 rng R sp 120 /\ rw_cells psegsAS m (sp+112) [C8 (wz hn)] .
Theorem call s10 q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fr fc Q : ready ->
 (forall mx ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  munch [(v+24*Z.of_N slot+208,v+24*Z.of_N slot+216)] m mx -> wmono psegsAS m mx -> mem_inv psegsAS mx -> VAT psegsAS mx v cx ->
  a1=wz hn -> evtFA psegsAS R Q (after ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mx)) ->
 evtFA psegsAS R Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushInvokeA.returned F FB pv cap fl s10 rcw q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fr fc m).
Proof.
 intros (vat & wf & shzero & valid & pos & upper & align & region & vmrange & shrange & ptr & number & small & found & physical & frame_range & saved) next.
 pose proof (ZArmsDef2S.lor_DEF_USED_u64 hn number) as used_range.
 unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushInvokeA.returned,after,arm_regsSA,join_pc,Flag.native_return. fold sp v in next|-*.
 assert (handle_range:rng R (sp+112) 8) by (eapply ExecF.rng_sub;[exact frame_range|lia|lia]).
 assert (spill_range:rng R (sp+88) 8) by (eapply ExecF.rng_sub;[exact frame_range|lia|lia]).
 rewrite MState.ret_pc_even by (vm_compute;easy).
 zstep. zstep. zstep. zstep. zstep. zstep.
 eapply (PushScanA.scan fr fc v 16%nat Q R 0 pv used c m);[exact vat|exact wf|lia|exact upper|exact shzero|exact vmrange|exact shrange|lia|reflexivity|lia|lia| |].
 - intros none. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.hset_findA (mv_h c) 0 16 pv=None) in none. rewrite found in none;discriminate.
 - intros j y10 y13 y17 hit;rewrite found in hit;injection hit as <-.
   eapply (PushScanA.store fr fc v Q R m (Z.of_N slot) pv hn used c);first [exact vat|exact wf|exact valid|exact shzero|exact vmrange|exact shrange|exact physical|exact used_range|unfold VSIZE in *;lia|idtac].
   intros mx local mono valid' vat' y0 y3. eapply next;first [exact local|exact mono|exact valid'|exact vat'|reflexivity].
Qed.
End Record.
