(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushInvokeA FoundHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmHsetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsDef2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_hset_specA_r2_proof.
Import ListNotations. Local Open Scope Z_scope.
Module Invoke:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushInvokeA.
Module Flag:=Invoke.Flag.
Module HS:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.
Definition join_pc:=addr! (AddrAUS.f_dsl_step+0x1f7c).
Section Record.
Context {rc:runConstT} (F:actxA) (FB:Z) (R:footprint) (m:mem) (c:vmc) (slot:N) (hn pv:Z) (cap fl:N) (rcw:Z).
Let v:=V_A F. Let sp:=ac_s1 F. Let used:=Z.lor hn 256. Let cx:=HS.hsc_HS slot pv used c.
Definition after ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mx := MS
 (arm_regsSAU F FB (wz (ZArmsGen.def_flushes fl)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
 a0 a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz (pv+8)) (wz (Flag.Table.element fl)) (wz Flag.Guard.output_page) (wz SHB) (wz rcw) t3 t4 t5 t6) fr (wz join_pc) fc None mx (seg_rom psegsAUS).
Definition ready := VAT psegsAUS m v c /\ vmc_wf c /\ shz0 psegsAUS m v VSIZE /\ mem_inv psegsAUS m /\ 0<v /\ v+VSIZE<=2^47 /\
 v mod 8=0 /\ amem_rng v VSIZE /\ rng R v VSIZE /\ rng R (shadow_of v) (Z.of_nat (nshz v VSIZE)) /\ 0<pv<2^64 /\ 0<=hn<2^64 /\ (slot<16)%N /\
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.hset_findA (mv_h c) 0 16 pv=Some (Z.of_N slot) /\ nth_error (mv_h c) (Z.to_nat (Z.of_N slot))=Some (3,pv,hn) /\
 rng R sp 120 /\ rw_cells psegsAUS m (sp+112) [C8 (wz hn)] /\ rw_cells psegsAUS m (sp+88) [C8 (wz v)] /\ stk psegsAUS m (ac_lo F) sp /\ ac_lo F+16<=sp /\ ATOP<=ac_lo F /\
 (sp<=v \/ v+VSIZE<=sp-16) /\ shbase_ok psegsAUS m /\ AddrAUS.img_hi<=v /\ rng R (ac_lo F) (sp-ac_lo F) /\ rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo).
Theorem call  q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fr fc Q : ready ->
 (forall mx ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  munch [(v+192,v+576);(sp-16,sp)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx -> VAT psegsAUS mx v cx ->
  True -> evtFA psegsAUS R Q (after ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mx)) ->
 evtFA psegsAUS R Q (Invoke.returned F FB pv cap fl  rcw q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fr fc m).
Proof.
 intros (vat & wf & shzero & valid & pos & upper & align & region & vmrange & shrange & ptr & number & small & found & physical & frame_range & saved & vm_cell & stack & depth & floor & separate & shadow & img & stack_range & image_range) next.
 pose proof (ZArmsDef2S.lor_DEF_USED_u64 hn number) as used_range.
 unfold Invoke.returned,after,arm_regsSAU,join_pc,Flag.native_return. fold sp v in next|-*.
 assert (handle_range:rng R (sp+112) 8) by (eapply ExecF.rng_sub;[exact frame_range|lia|lia]).
 assert (spill_range:rng R (sp+88) 8) by (eapply ExecF.rng_sub;[exact frame_range|lia|lia]).
 rewrite MState.ret_pc_even by (vm_compute;easy).
 eapply ExecF.evtF_cut.
 { zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. eapply (dsl_hset_specA_r2_proof.dsl_hset_specA_r2_proof R sp v c 3 pv pv used (ac_lo F) m fr fc);
   first [exact vat|exact wf|exact align|exact pos|exact valid|exact stack|exact depth|exact floor|exact separate|exact shadow|exact shzero|exact region|exact img|exact stack_range|exact image_range|exact vmrange|exact shrange|exact used_range|unfold zu64;lia]. }
 intros ms (y1 & y5 & y6 & y7 & y10 & y11 & y15 & y16 & y17 & y28 & y29 & mx & -> & changed & mono & valid' & vat' & _).
 rewrite (FoundHandleAU.selected c slot pv used found) in vat'. rewrite MState.ret_pc_even by (vm_compute;easy). eapply next;first [eassumption|exact I].
Qed.
End Record.
