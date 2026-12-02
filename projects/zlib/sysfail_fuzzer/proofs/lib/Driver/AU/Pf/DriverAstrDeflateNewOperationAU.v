(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewAllocateAU DriverAstrDeflateNewInputAU DriverAstrDeflateNewSpillAU DriverAstrDeflateNewStateAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA DriverRuntimeKitA DriverCloseSiteA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateNewWalkA DriverAstrDeflateNewStateAU DeflateNewSpillWalkAU DriverAstrDeflateNewInputAU DriverAstrDeflateNewSpillAU DeflateNewWidthAU DriverAstrDeflateNewAllocateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewModel DeflateNewOperands DeflateNewSelect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval ZBridge InitMem.
Import ListNotations. Local Open Scope Z_scope.
Module H := DriverAstrDeflateNewStateAU. Module O := DeflateNewOperands.
Module I := DriverAstrDeflateNewInputAU. Module Slots := DriverAstrDeflateNewSpillAU.
Local Ltac byte_step i fetch ok stage room m next kept :=
 eapply fetch; eapply I.byte_at with (n:=i);[exact ok|exact stage|exact room|];
 let r1:=fresh "ra" in let r11:=fresh "a1" in let r12:=fresh "a2" in let r13:=fresh "a3" in
 let r14:=fresh "a4" in let r15:=fresh "a5" in let r16:=fresh "a6" in let r17:=fresh "a7" in
 intros m r1 r11 r12 r13 r14 r15 r16 r17 next kept; rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
Local Ltac spill site ok st off val newm next cell keep :=
 lazymatch type of st with I.stage ?f ?fb ?r ?d0 ?s ?m0 ?sv ?d ?m ?c =>
   let low:=fresh in let aligned:=fresh in let mi:=fresh in let wr:=fresh in let inside:=fresh in
   destruct (Slots.cell f fb r d s m c sv off ok (proj1 st) ltac:(lia)) as (low & aligned & mi & wr & inside & _);
   destruct (I.store f fb r d0 s m0 sv d m c off val ok st ltac:(lia)) as (next & cell & keep);
   eapply site;[exact low|exact aligned|exact mi|exact wr|exact inside|];
   set (newm:=write_to_mem m (wa (ac_s1 f+off)) (le8 val)) in *
 end.
Theorem operation_3 {rc:runConstT} resv (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) : DriverAstrOperationsAU.operation resv 3%N.
Proof.
 unfold DriverAstrOperationsAU.operation,arm_stmtSAUx.
 intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
   ctx top fake fp (c & inv) len df fk di room _ reserved -> -> f0 _ _ kit.
 pose proof inv as (la & lbl & er & vat & rel & wf & _).
 pose proof rel as (_ & _ & pc & _).
 assert (same:sd_pc d (mv_pc c)=d) by (rewrite pc;destruct d;reflexivity).
 pose proof room as ((cur & ticks & bytes) & prog).
 assert (ok:Slots.ctx F FB sv) by exact (conj ctx (conj top (conj fake len))).
 assert (s0:I.stage F FB R d s m sv d m c).
 { split;[exact (conj fp (conj inv (conj (ex_intro _ lo (ex_intro _ mid df)) fk)))|].
   exact (conj di (conj (H.start F FB R d m cur) kit)). }
 match goal with |- implMDA _ _ _ ?q ?ms =>
   change (implMDA R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_new (amallocD resv) afreeD psa_so set_so_psa d) s q ms) end.
 rewrite (DeflateNewModel.program resv d).
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. unfold arm_regsSAU.
 set (bs:=to_bytes (d_prog d)).
 set (b0:=O.value 0 c bs). set (b1:=O.value 1 c bs). set (b2:=O.value 2 c bs). set (b3:=O.value 3 c bs). set (b4:=O.value 4 c bs).
 assert (s0':I.stage F FB R d s m sv (sd_pc d (mv_pc (O.after 0 c))) m (O.after 0 c)).
 { cbn [O.after]. rewrite same. exact s0. }
 byte_step 0%nat OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.first_byte ok s0' room m1 r1 k1. change (U_u8.u8_val c (to_bytes (d_prog d))) with b0.
 spill OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewSpillWalkAU.save_level ok r1 72 (wz b0) m1s s1 c72_1 keep1.
 byte_step 1%nat OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.second_byte ok s1 room m2 r2 k2.
 pose proof (k2 (ac_s1 F+72) _ ltac:(lia) c72_1) as c72_2.
 byte_step 2%nat OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.third_byte ok r2 room m3 r3 k3.
 pose proof (k3 (ac_s1 F+72) _ ltac:(lia) c72_2) as c72_3.
 byte_step 3%nat OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.fourth_byte ok r3 room m4 r4 k4.
 pose proof (k4 (ac_s1 F+72) _ ltac:(lia) c72_3) as c72_4.
 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWidthAU.base_width _ _ _ _ _ b3);[apply O.bounds|].
 spill OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewSpillWalkAU.save_vm ok r4 88 (wz (V_A F)) m4s s4 c88_4 keep4.
 pose proof (keep4 (ac_s1 F+72) _ ltac:(left;lia) c72_4) as c72_4s.
 byte_step 4%nat OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.last_byte ok s4 room m5 r5 k5.
 pose proof (k5 (ac_s1 F+72) _ ltac:(lia) c72_4s) as c72_5. pose proof (k5 (ac_s1 F+88) _ ltac:(lia) c88_4) as c88_5.
 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWidthAU.wrap_mode _ _ _ _ _ b4);[apply O.bounds|]. intros u11 u12.
 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWidthAU.select_width _ _ _ _ _ (b3 mod 8) (b4 mod 3));[apply Z.mod_pos_bound;lia|apply Z.mod_pos_bound;lia|]. intro p11.
 set (c5:=O.after 5 c) in *. set (d5:=sd_pc d (mv_pc c5)) in *.
 change (I.stage F FB R d s m sv d5 m5 c5) in r5.
 destruct (Slots.cell F FB R d5 s m5 c5 sv 88 ok (proj1 r5) ltac:(lia)) as (sp_low & align & mi & _ & rg88 & _).
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewSpillWalkAU.read_vm;[exact sp_low|exact align|exact mi|exact c88_5|exact rg88|].
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.flag. apply ExecF.evtF_done.
 destruct (O.read5 _ _ _ d c rel wf) as (read & _).
 change (DeflateNewModel.read5 d=((b0 mod 12-2,b1 mod 11,b2 mod 6,DeflateNewModel.width (b3 mod 8) (b4 mod 3)),d5)) in read.
 unfold implMDA. rewrite (DeflateNewModel.run_reads resv d s _ _ _ _ d5 read),DeflateNewSelect.select_run.
 set (width:=DeflateNewModel.width (b3 mod 8) (b4 mod 3)) in *.
 set (pl:=fst (FlagModel.flagD d5)). set (d6:=snd (FlagModel.flagD d5)).
 match goal with |- ?pr ?ms => change (implMDA R (DeflateNewModel.allocate resv (b0 mod 12-2) (b1 mod 11) (b2 mod 6) width pl d6) s (H.post F FB R d m sv) ms) end.
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
 eapply I.flag;[exact ok|exact r5|exact room|]. intros m6 w1 w5 w11 w12 w13 w14 w15 w16 w17 r6 k6.
 rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
 pose proof (k6 (ac_s1 F+72) _ ltac:(lia) c72_5) as c72_6. pose proof (k6 (ac_s1 F+88) _ ltac:(lia) c88_5) as c88_6.
 spill OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewSpillWalkAU.save_flag ok r6 80 (wz (Z.b2z pl)) m6s s6 c80 keep6.
 pose proof (keep6 (ac_s1 F+72) _ ltac:(left;lia) c72_6) as c72. pose proof (keep6 (ac_s1 F+88) _ ltac:(right;lia) c88_6) as c88.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateNewWalkA.allocate. apply ExecF.evtF_done.
 destruct s6 as ((fp6 & inv6 & (lo6 & mid6 & df6) & fk6) & di6 & h6 & kit6).
 eapply (DriverAstrDeflateNewAllocateAU.run resv F FB R R d d6 s m m6s _ lo6 mid6 sv b0 b1 b2 width pl);
     first [exact close|exact ctx|exact top|exact fake|exact len|exact fp|exact h6|exact room|exact reserved|exact inv6|exact df6|exact fk6|exact di6|exact kit6|exact c72|exact c88|exact c80|exact f0|apply O.bounds|idtac].
 unfold width,DeflateNewModel.width. pose proof (Z.mod_pos_bound b3 8 ltac:(lia)). destruct (b4 mod 3 =? 0),(b4 mod 3 =? 1);lia.
Qed.
