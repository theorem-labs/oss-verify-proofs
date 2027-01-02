(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hinsPfA DriverOperationsA DriverRuntimeKitA DriverCloseSiteA ProgramInputA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateNewWalkA DeflateNewStateA DeflateNewCursorA DeflateNewAllocateA FlagOperandA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewModel DeflateNewOperands DeflateNewSelect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval ZBridge.
Import ListNotations. Local Open Scope Z_scope.
Module H := DeflateNewStateA. Module O := DeflateNewOperands.
Theorem operation_3 {rc:runConstT} resv (close:DriverCloseSiteA.close_spec resv) : DriverOperationsA.operation resv 3%N.
Proof.
 unfold DriverOperationsA.operation,arm_stmtSAx.
 intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
   ctx top fake fp (c & inv) len df fk di room _ reserved -> -> f0 _ _ kit.
 pose proof room as ((cur & ticks & bytes) & prog).
 match goal with |- implMDA _ _ _ ?q ?ms =>
   change (implMDA R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_new (amallocD resv) afreeD psa_so set_so_psa d) s q ms) end.
 rewrite (DeflateNewModel.program resv d).
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix. unfold arm_regsSA.
 eapply (DeflateNewCursorA.run _ F FB R d s m c sv lo mid);first [exact ctx|exact top|exact fake|exact fp|exact len|exact inv|exact df|exact fk|exact prog|idtac].
 cbv zeta. intros m5 z10 z11 z12 z13 z14 z15 inv5 df5 fk5 pr5 read.
 set (bs:=to_bytes (d_prog d)) in *. set (c5:=O.after 5 c) in *. set (d5:=sd_pc d (mv_pc c5)) in *.
 set (lv:=O.value 0 c bs mod 12-2) in *. set (ml:=O.value 1 c bs mod 11) in *. set (st:=O.value 2 c bs mod 6) in *.
 set (wb:=DeflateNewModel.width (O.value 3 c bs mod 8) (O.value 4 c bs mod 3)) in *.
 change (DeflateNewModel.read5 d=((lv,ml,st,wb),d5)) in read.
 pose proof (H.start F FB R d m cur) as h0.
 destruct (ProgramInputA.available LR HP AI F FB R d s m c ctx top fake fp inv prog) as (vat & payload & mi & pre & stack & depth & atop & sep & pe & plen & shb & shv & shp & vr & pr & img & sr & ir & vf & vs & pf & ps & rel & wf).
 pose proof rel as (_ & _ & pc & _ & fe & _).
 pose proof (O.cursor_bounds 5 c ltac:(lia)) as bounds.
 destruct (H.advance d (mv_pc c5) di ltac:(unfold c5;lia)) as (di5 & mf5).
 pose proof (H.grow F FB R d m 0 0 R d m R d5 m5 h0 (H.Zone.fpk_refl _ _) pr5 mf5 ltac:(lia) ltac:(lia)) as h5.
 pose proof (H.keep_kit _ _ _ _ _ _ _ _ _ kit pr5 inv5) as kit5.
 eapply DeflateNewWalkA.flag. apply ExecF.evtF_done.
 unfold implMDA. rewrite (DeflateNewModel.run_reads resv d s lv ml st wb d5 read).
 rewrite DeflateNewSelect.select_run.
 match goal with |- ?pr ?ms => change (implMDA R (DeflateNewModel.allocate resv lv ml st wb (fst (FlagModel.flagD d5)) (snd (FlagModel.flagD d5))) s (H.post F FB R d m sv) ms) end.
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
 eapply ExecF.evtF_cut;[eapply (FlagOperandA.call F FB R d5 s m5 c5 sv lo mid fr fc);first [exact ctx|exact top|exact fake|exact fp|exact len|exact inv5|exact df5|exact fk5|exact prog]|].
 intros ms (y1 & y5 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m6 & -> & inv6 & df6 & fk6 & pr6 & _).
 set (d6:=snd (FlagModel.flagD d5)) in *. set (pl:=fst (FlagModel.flagD d5)) in *.
 pose proof (FlagModel.flagD_dinv d5 di5) as di6. pose proof (FlagModel.flagD_mf d5 ltac:(change (mv_pc c5<=d_fe d);unfold c5;lia)) as mf6.
 pose proof (H.grow F FB R d m 0 0 R d5 m5 R d6 m6 h5 (H.Zone.fpk_refl _ _) pr6 mf6 ltac:(lia) ltac:(lia)) as h6.
 pose proof (H.keep_kit _ _ _ _ _ _ _ _ _ kit5 pr6 inv6) as kit6.
 rewrite MState.ret_pc_even by (vm_compute;intuition congruence). eapply DeflateNewWalkA.flag_return. apply ExecF.evtF_done.
 eapply DeflateNewAllocateA.run;first [exact close|exact ctx|exact top|exact fake|exact len|exact fp|exact h6|exact room|exact reserved|exact inv6|exact df6|exact fk6|exact di6|exact kit6|exact f0|idtac].
 - unfold lv;pose proof (Z.mod_pos_bound (O.value 0 c bs) 12 ltac:(lia));lia.
 - unfold wb,DeflateNewModel.width;pose proof (Z.mod_pos_bound (O.value 3 c bs) 8 ltac:(lia));destruct (O.value 4 c bs mod 3 =? 0), (O.value 4 c bs mod 3 =? 1);lia.
 - unfold ml;pose proof (Z.mod_pos_bound (O.value 1 c bs) 11 ltac:(lia));lia.
 - unfold st;pose proof (Z.mod_pos_bound (O.value 2 c bs) 6 ltac:(lia));lia.
Qed.
