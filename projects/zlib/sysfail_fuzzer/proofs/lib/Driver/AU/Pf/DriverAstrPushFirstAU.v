(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushLocalAU DriverAstrPushStatusAU PushVolumesA PushSpillsA PushCursorAccessA PushCursorPrefixA InflatePushReportEntryA InflateCopyBodyA DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushReportModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module LocalFrame:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushLocalAU. Module Walk:=LocalFrame.Walk. Module Mark:=Walk.Mark.
Module Access:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushCursorAccessA. Module Saved:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushSpillsA.
Module Note:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS. Module M:=PushReportModel.
Module Zone:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Section Note.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (FB:Z) (sv:list word) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
 (slot:N) (hn pv inp outp:Z) (bs:list Z) (cap fl:N) (ds':deflate_state) (zr:ZRet).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let v:=V_A F. Let count:=Z.of_N cap. Let produced:=zlength(zr_output zr).
Let size:=zlength bs. Let left:=size-zr_consumed zr. Let flush:=ZArmsGen.def_flushes fl. Let code:=zr_rc zr. Let line:=M.status hn bs cap fl zr.
Definition post (r:unit*DS) sn Rn ms:=exists m1,
 munch (Walk.writes F) m m1 /\ wmono psegsAUS m m1 /\ rw_cells psegsAUS m1 (sp+16) [C8 (wz (pv+8))] /\
 MemInvAc LR HP AI G R d s m1 c /\ presFA AI G (winVA G) m m1 /\ Zone.fpk (ac_L G) R Rn /\
 Note.note_postA LR HP AI G d c line m1 sp (wz Walk.note_return) (wz (ac_sp F)) (wz sp) (wz FB) (wz (shadow_of FB)) (wz FB) (wz flush) (wz pv) (wz v) (wz produced) (wz Mark.Flag.Guard.output_page) (wz SHB) (wz code) r sn Rn ms.
Theorem note ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc : B.ctx13 resv F FB sv -> fpA F R -> MemInvAc LR HP AI G R d s m c ->
 (slot<16)%N -> h_p (nthN slot (d_h d) h_empty)=Some (ZO_def (zr_strm zr) ds') -> nthN slot (pws c) 0=pv ->
 0<=hn<2^64 -> (fl<7)%N -> Z_NO_FLUSH<=flush<=Z_TREES -> count<=16384 -> size<=8192 -> -2^31<=code<2^31 ->
 0<=zr_consumed zr<=size -> produced<=count -> d_out_bytes d+239<2^63 -> frm0 fc ->
 PushVolumesA.fields m pv inp outp bs cap zr -> Saved.slots F pv bs m -> rw_cells psegsAUS m (sp+112) [C8 (wz hn)] /\ rw_cells psegsAUS m (sp+80) [C8 (wz count)] /\ rw_cells psegsAUS m (sp+88) [C8 (wz v)] ->
 implMDA R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote psa_so set_so_psa line d) s post
   (Mark.after F FB pv  fl code ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
 intros ctx fp closed small selected pointer number fl_small flag cap_ok staged code_ok consumed volume budget round fields slots registered.
 pose proof ctx as (ok & top & fake & _). pose proof ok as (aligned & floor & reserve & high & limit & _ & _ & stack_ceiling & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & free0 & free3 & _).
 assert (ordinary:MemInvAc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA HP AI G R d s m c) by (exact (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) closed))).
 pose proof (Access.stream G R d s m c slot ds' (zr_strm zr) pv ordinary small selected pointer) as (block & align & stream & _ & shadows).
 pose proof (Access.Block.ablk_lin _ _ block) as (image & positive & atop & top47).
 assert (depth:ac_lo F<=sp /\ sp+152<=ac_sp F) by (unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia).
 pose proof (@ATOP_lo rc);pose proof (@ATOP_hi rc);unfold ATOP_MIN,ATOP_MAX in *. assert (below:pv+112<=sp) by lia.
 pose proof fp as (space & _). assert (frame:rng R sp 120) by (eapply ExecF.rng_sub;[exact space|lia|lia]).
 pose proof ordinary as (la & lbl & er & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & valid & stack & _).
 change (stk psegsAUS m (ac_lo F) (ac_sp F)) in stack.
 destruct (PushCursorPrefixA.stack_word m (ac_lo F) (ac_sp F) (sp+16) stack ltac:(lia) ltac:(lia)) as [old old_cell].
 destruct (shadows 8 ltac:(lia) eq_refl) as [ri hi]. destruct (shadows 32 ltac:(lia) eq_refl) as [ro ho].
 assert (shadow_bound:forall k,0<=k<=32 -> 0<=shadow_of (pv+k)<sp) by
   (intros k limits;unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
 pose proof (shadow_bound 8 ltac:(lia));pose proof (shadow_bound 32 ltac:(lia)).
 destruct fields as ((_ & ai & _ & ao) & _). destruct slots as (size_cell & shi & sho & av & _).
 change (rw_cells psegsAUS m (pv+8) [C4 (wz left)]) in ai. change (rw_cells psegsAUS m (pv+32) [C4 (wz (count-produced))]) in ao.
 assert (produced_range:0<=produced<=count) by (unfold produced,zlength in *;lia). destruct registered as (number_cell & cap_cell & vm_cell).
   apply InflatePushReportEntryA.handle_low_byte in number_cell. change 255 with (Z.ones 8) in number_cell;rewrite Z.land_ones in number_cell by lia.
   assert (table:0<bv_unsigned (wz (Mark.Flag.Table.element fl))) by
    (unfold Mark.Flag.Table.element,Mark.Flag.Table.table;rewrite MState.unsigned_lit by lia;lia).
 apply InflateCopyBodyA.implMDA_prefix23.
 eapply (Walk.run F FB R pv hn size left produced code cap fl ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m old);
   first [eassumption|unfold left;lia|idtac].
 intros m1 changed mono valid' link. apply ExecF.evtF_done.
 destruct (LocalFrame.stored resv F FB sv R d s m c m1 ctx closed changed mono valid') as [now_open preserved].
 unfold Walk.at_note,arm_regsSAU. replace (hn mod 256-64) with (DslZlib.WB_OF hn) by
   (unfold DslZlib.WB_OF,DslZlib.WB_BIAS;change 255 with (Z.ones 8);rewrite Z.land_ones by lia;reflexivity).
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - eapply (DriverAstrPushStatusAU.note hn fl cap bs zr cap_ok flag staged code_ok consumed G R d s m1 c sp (wz Walk.note_return)).
   all: first [exact site|exact fp|exact now_open|exact free0|exact free3|exact budget|exact round|
     change (ac_sp G) with (ac_sp F);unfold sp,ARM_STACK_A,Note.NOTE_STACK_A,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia|
     unfold sp,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia].
 - intros r sn Rn ms [growth returned]. exists m1;exact (conj changed (conj mono (conj link (conj now_open (conj preserved (conj growth returned)))))).
Qed.
End Note.
