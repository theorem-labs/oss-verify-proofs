(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateResetJoinAU DriverAstrInflateResetReadAU DriverAstrInflateResetReturnAU DriverAstrInputAU DriverAstrResetEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA InflateResetLabelsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetBaseAU DriverAstrInflateResetJoinAU InflateResetWalkAU InflateResetWidthAU DriverAstrInflateResetReadAU DriverAstrInflateResetReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=InflateResetBaseAU. Module J:=DriverAstrInflateResetJoinAU. Module RR:=DriverAstrInflateResetReturnAU.
Module G:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module ZA:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.
Lemma advance d c idx n z st pv hw pc :
 Q.src15 d c idx n z st pv hw -> Q.src15 (sd_pc d pc) (VmCells.set_pc c pc) idx n z st pv hw.
Proof. exact (fun h=>h). Qed.
Section Window.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R0 R:footprint)(d0 d:DS)(s:PStateA)(m0 m:mem)(c:vmc)(sv:list word)
 (hw:word)(idx:N)(n:Z)(z:zstrm)(st:inflate_state)(pv:Z).
Definition window:= bindD (DslPrimD.dsl_choice 8) (fun bs=> bindD (DslPrimD.dsl_choice 5)
 (fun md=>RR.changed resv n z st (ZA.iwb_of (8+Z.of_N bs) md))).
Lemma read t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6 fr fc :
 Q.ctx15 resv F FB sv -> Q.st15c DriverAstrRepAU.rep HP AI F FB R d s m c sv hw -> Q.room15 d0 21 d -> Q.src15 d c idx n z st pv hw ->
 G.fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> frm0 fc ->
 implMDA R (window d) s (J.ready F FB R0 d0 m0 sv idx 1 pv)
 (MS (arm_regsSAU F FB (wz 1) (wz BASE) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(V_A F)) a1 a2 a3 a4 a5 a6 a7
   (wz pv) (wz(DslZlib.WB_OF n)) s8 s9 (wz SHB) (wz(V_A F)) t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx state room src grow keep f0. unfold window;eapply B.implMDA_bindD13.
 { eapply (DriverAstrInflateResetReadAU.choice resv F FB R d0 d s m c sv hw);[exact ctx|exact state|exact room|exact f0|vm_compute;intuition congruence|reflexivity|discriminate]. }
 intros bs db sb Rb msb (-> & -> & bits & cursor & byte & mb & ret & stateb & kb & roomb).
 cbn [fst snd] in bits,cursor;subst bs db.
 set (b:=U_u8.u8_val c (to_bytes(d_prog d))) in *. set (cb:=VmCells.set_pc c (U_u8.u8_pc c)) in *.
 set (db:=sd_pc d (U_u8.u8_pc c)) in *. assert (srcb:Q.src15 db cb idx n z st pv hw) by (apply advance;exact src).
 destruct ret as (rb & v0 & v1 & v2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & frb & ->).
 apply B.implMDA_prefix13;unfold arm_regsSAU;eapply InflateResetWalkAU.mode_read;[exact byte|]. apply ExecF.evtF_done.
 eapply B.implMDA_bindD13.
 { eapply (DriverAstrInflateResetReadAU.choice resv F FB R d0 db s mb cb sv hw);[exact ctx|exact stateb|exact roomb|exact f0|vm_compute;intuition congruence|reflexivity|discriminate]. }
 intros md dm sm Rm msm (-> & -> & bits & cursor & modebyte & mm & ret & statem & km & roomm).
 cbn [fst snd] in bits,cursor;subst md dm.
 set (mode:=U_u8.u8_val cb (to_bytes(d_prog db))) in *. set (cm:=VmCells.set_pc cb (U_u8.u8_pc cb)) in *.
 set (dm:=sd_pc db (U_u8.u8_pc cb)) in *. assert (srcm:Q.src15 dm cm idx n z st pv hw) by (apply advance;exact srcb).
 destruct ret as (rm & w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & w3 & w4 & w5 & w6 & frm & ->).
 apply B.implMDA_prefix13;unfold arm_regsSAU;eapply (InflateResetWidthAU.window _ _ _ _ b mode);[exact byte|exact modebyte|].
 intros temp arg ->;apply ExecF.evtF_done.
 change (0<=b<256) in byte. change (0<=mode<256) in modebyte.
 assert (width:SA_A15_lib.nwbSA b mode=ZA.iwb_of (8+Z.of_N(Z.to_N b mod 8)) (Z.to_N mode mod 5)%N)
   by (apply SA_A15_lib.nwbSA_of;lia).
 rewrite <-width. eapply (RR.alternate resv F FB R0 R d0 dm s m0 mm cm sv hw idx n z st pv ctx statem roomm srcm grow).
 - exact (B.presFA_trans13 AI _ _ _ _ _ (B.presFA_trans13 AI _ _ _ _ _ keep kb) km).
 - exact f0.
 - apply SA_A15_lib.nwbSA_range;lia.
Qed.
End Window.
