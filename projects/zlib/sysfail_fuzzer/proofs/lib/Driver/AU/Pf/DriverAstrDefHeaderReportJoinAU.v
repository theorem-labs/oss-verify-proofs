(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderByteDriverAU DriverAstrDefHeaderCrcAU DriverAstrDefHeaderReportExitAU DriverAstrDefHeaderReportFrameAU DriverAstrDefHeaderReportNoteAU DriverAstrDefHeaderReportSlotsAU DriverAstrDefHeaderScalarAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderByteDriverAU DriverAstrDefHeaderScalarAU DriverAstrDefHeaderCrcAU DefHeaderLayoutA
 DefHeaderReportLoadA DefHeaderReportSpillA DriverAstrDefHeaderReportFrameAU DriverAstrDefHeaderReportNoteAU DriverAstrDefHeaderReportExitAU DriverAstrDefHeaderReportSlotsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A08_T.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope. Local Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module M:=DefHeaderModel.
Section Report.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R0 R:footprint)(d0 d:DS)(s:PStateA)(m0 m:mem)(c:vmc)(sv:list word)
 (r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(la lb:list(aptrA*Z*Z)).
Variables (text:bool)(time:Z)(os xf:N)(crc:bool)(code:Z).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let low:=M.original r mod 256. Let wb:=low-64. Let rw:=M.rewound r.
Let hw:=wz(M.original r).
Let field_line xl np cp:=SU_A08_T.dheader_line8T wb xl (Z.b2z(0<?np)) (Z.b2z(0<?cp)) (Z.b2z crc) rw code.
Let line:=field_line 0 0 0.
Variables (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Lemma fields ex xl np cp :
 0<=xl<=256 -> 0<=np<2^47 -> 0<=cp<2^47 ->
 B.ctx13 resv F FB sv -> B.st13c LR HP AI F FB R d s m c sv hw ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 presFA AI G (winArmSAU F FB) m0 m -> B.room13 d0 21 d -> frm0 fc -> -2^31<=code<2^31 ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G ((key,hb-16,96)::la) lb) m ->
 rw_cells psegsAUS m hb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderLayoutA.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) ex xl np cp (Z.b2z crc)) ->
 rw_cells psegsAUS m (sp+80) [C8(wz(hb+32))] ->
 rw_cells psegsAUS m (sp+DriverAstrDefHeaderCrcAU.shadow_slot) [C8(wz(shadow_of(hb+68)))] ->
 DriverAstrDefHeaderScalarAU.saved F m -> DriverAstrDefHeaderByteDriverAU.saved_mark F r m ->
 implMDA R ((DslMonad.bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote psa_so set_so_psa (field_line xl np cp))
     (fun _=>DslMonad.retD (ZArmsD.rc_okZ code))) d) s (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv)
   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderReportLoadA.start F FB m hb code pv t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
 intros xl_range np_range cp_range ctx state grow history room f0 rc_range heap layout extra crc_shadow pin mark.
 pose proof ctx as (ok & top & fake & len & reserve). pose proof state as (fp & inv & (_ & handle) & _).
 pose proof (B.minvc_meminv13 LR HP AI G R d s m c inv) as valid.
 destruct (DriverAstrDefHeaderReportSlotsAU.spill F FB R d s m c ok top fp inv) as ((old & slot) & zone & locals).
 pose proof (DriverAstrDefHeaderReportSlotsAU.handle _ _ _ handle) as byte.
 pose proof (Z.mod_pos_bound (M.original r) 256 ltac:(lia)) as low_range. fold low in byte,low_range.
 pose proof (M.rewound_range r) as rewind. fold rw in rewind.
 pose proof ok as (aligned & floor & depth & upper & bound & _).
 assert (s8:sp mod 8=0) by (unfold SAU_DS_FRAME in top;unfold sp;Z.div_mod_to_equations;lia).
 assert (bounds:16<=sp /\ sp+120<2^64) by (pose proof (@ATOP_lo rc);unfold ATOP_MIN,SAU_DS_FRAME,ARM_STACK_A,sp in *;lia).
 pose proof room as (base & gz & mf & inv_d).
 assert (bytes:d_out_bytes d+239<2^63).
 { pose proof (ArmKitPA.mf_out_bytesA _ _ _ mf) as out.
   pose proof base as ((_ & _ & amount) & _). unfold ARM_OUT_MAX,ARM_NOTES_MAX in *;lia. }
 apply B.implMDA_prefix13. eapply ExecF.evtF_cut.
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderReportLoadA.read_fields F FB R s m key hb la lb text crc time os xf low code pv) with (ex:=ex) (xl:=xl) (np:=np) (cp:=cp);
     [exact xl_range|exact np_range|exact cp_range|exact ok|exact top|exact valid|exact heap|exact layout|exact extra|exact crc_shadow|exact low_range|exact byte|exact locals].
 - intros ms ->. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderReportSpillA.enter_fields F FB hb m r crc low code) with (xl:=xl) (np:=np) (nm:=Z.b2z(0<?np)) (cm:=Z.b2z(0<?cp));
     [exact (proj1 bounds)|exact (proj2 bounds)|exact s8|exact valid|exact slot|exact zone|exact pin|exact mark|exact locals|].
   intros mx writes mono good result.
   destruct (DriverAstrDefHeaderReportFrameAU.store F FB R d s m mx c sv hw ok top fake len state writes mono good) as (next & keep).
   pose proof (B.presFA_trans13 AI G _ _ _ _ history keep) as prior.
   pose proof next as (fp' & inv' & _). apply ExecF.evtF_done.
   unfold DslMonad.bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
   + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderReportSpillA.note_fields. eapply (DriverAstrDefHeaderReportNoteAU.call F FB R d s mx c wb xl (Z.b2z(0<?np)) (Z.b2z(0<?cp)) (Z.b2z crc) rw code).
     all:first [exact ok|exact top|exact fake|exact fp'|exact inv'|exact f0|exact result|exact rc_range|exact xl_range|exact bytes|exact rewind|unfold wb;lia|destruct (0<?np);cbn;lia|destruct (0<?cp);cbn;lia|destruct crc;cbn;lia].
   + intros [[] dx] sx Rx last reported. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
     eapply (DriverAstrDefHeaderReportExitAU.finish resv F FB R0 R d0 d s m0 mx c sv hw hb wb xl (Z.b2z(0<?np)) (Z.b2z(0<?cp)) (Z.b2z crc) rw code);
       [exact ctx|exact next|exact grow|exact prior|exact room|exact rc_range|exact reported].
Qed.
Lemma close :
 B.ctx13 resv F FB sv -> B.st13c LR HP AI F FB R d s m c sv hw ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 presFA AI G (winArmSAU F FB) m0 m -> B.room13 d0 21 d -> frm0 fc -> -2^31<=code<2^31 ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G ((key,hb-16,96)::la) lb) m ->
 rw_cells psegsAUS m hb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderLayoutA.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 (Z.b2z crc)) ->
 rw_cells psegsAUS m (sp+80) [C8(wz(hb+32))] ->
 rw_cells psegsAUS m (sp+DriverAstrDefHeaderCrcAU.shadow_slot) [C8(wz(shadow_of(hb+68)))] ->
 DriverAstrDefHeaderScalarAU.saved F m -> DriverAstrDefHeaderByteDriverAU.saved_mark F r m ->
 implMDA R ((DslMonad.bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote psa_so set_so_psa line)
     (fun _=>DslMonad.retD (ZArmsD.rc_okZ code))) d) s (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv)
   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderReportLoadA.start F FB m hb code pv t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof. exact (fields 0 0 0 0 ltac:(lia) ltac:(lia) ltac:(lia)). Qed.
End Report.
