(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushCarryAU PushStatusWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushReportModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Carry:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushCarryAU. Module Note:=Carry.Note. Module Zone:=Carry.Zone.
Module Walk:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushStatusWalkA. Module Mark:=Walk.Mark. Module M:=PushReportModel.
Section Return.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (FB:Z) (sv:list word) (R0:footprint) (d0:DS) (m0:mem)
 (slot:N) (pv outp:Z) (ds:deflate_state) (cap fl:N) (zr:ZRet).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let v:=V_A F. Let count:=Z.of_N cap. Let flush:=M.Arm.def_flushes fl.
Let produced:=zlength (zr_output zr). Let code:=zr_rc zr.
Let state:=Carry.state F FB sv R0 d0 m0 slot pv outp ds zr.
Definition at_pc link m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc:=
 MS (arm_regsSAU F FB (wz flush) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz v) (wz produced) (wz Mark.Flag.Guard.output_page) (wz SHB) (wz code) t3 t4 t5 t6)
 fr link fc None m (seg_rom psegsAUS).
Lemma step k R d s m c line dn sn Rn mn link (P:machine_state->Prop) :
 B.ctx13 resv F FB sv -> arm_roomA d0 -> 0<=k<49 -> zlength line<=239 -> MState.ret_pc link=link ->
 state k R d s m c -> Zone.fpk (ac_L G) R Rn ->
 Note.note_postA LR HP AI G d c line m sp link (wz (ac_sp F)) (wz sp) (wz FB) (wz (shadow_of FB)) (wz FB) (wz flush) (wz pv) (wz v) (wz produced) (wz Mark.Flag.Guard.output_page) (wz SHB) (wz code) (tt,dn) sn Rn mn ->
 (forall mx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc,frm0 fc -> state (k+1) Rn dn sn mx (Carry.vm_after c line) ->
 P (at_pc link mx link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc)) -> P mn.
Proof.
 intros ctx room bound size aligned current growth (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & mx & machine & round & update & closed & preserve & moved & mono & _) next.
 rewrite machine,aligned. apply next;[exact round|]. eapply (Carry.step resv F FB sv R0 d0 m0 slot pv outp ds zr k R d s m c line dn sn Rn mx);eassumption.
Qed.
End Return.
