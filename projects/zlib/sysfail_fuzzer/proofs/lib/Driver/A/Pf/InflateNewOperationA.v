(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflateNewReadBaseA InflateNewReadModeA InflateNewFlagA InflateNewExitA DeflateNewStateA SA_A15_lib CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require InfChoicesA A_wantinfWA A_zallocA LocalCursorA ProgramInputA DriverOperationsA DriverCloseSiteA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewOperands.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module B:=InflateNewFlagA. Module O:=DeflateNewOperands. Module E:=InflateNewExitA.
Lemma wb_two c data :
 A_wantinfWA.wiA_wb c data=SA_A15_lib.nwbSA (u8_val c data) (u8_val (set_pc c (u8_pc c)) data).
Proof.
 unfold A_wantinfWA.wiA_wb,SA_A15_lib.nwbSA.
 set (mode:=u8_val (set_pc c (u8_pc c)) data mod 5).
 assert (m:mode=0 \/ mode=1 \/ mode=2 \/ mode=3 \/ mode=4) by (unfold mode;pose proof (Z.mod_pos_bound (u8_val (set_pc c (u8_pc c)) data) 5 ltac:(lia));lia).
 destruct m as [->|[->|[->|[->| ->]]]];reflexivity.
Qed.
Theorem operation_14 {rc:runConstT} resv : DriverCloseSiteA.close_spec resv -> DriverOperationsA.operation resv 14%N.
Proof.
 intro close. unfold DriverOperationsA.operation,arm_stmtSAx.
 intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m ctx top fake fp (c & inv) len df fk di room _ reserve -> -> f0 _ _ kit.
 match goal with |- implMDA _ _ _ _ ?ms => change (implMDA R (InfChoicesA.draws (B.model resv) d) s (E.result F FB R d m sv) ms) end.
 destruct (ProgramInputA.available LR HP AI F FB R d s m c ctx top fake fp inv (proj2 room)) as
  (vat & payload & mi & pre & stk & depth & high & apart & pend & plen & shb & shv & shp & vr & pr & img & sr & ir & vf & vs & pf & ps & rel & wf).
 set (data:=to_bytes (d_prog d)) in *. set (c1:=set_pc c (u8_pc c)).
 set (c2:=set_pc c1 (u8_pc c1)). set (p:=mv_pc c2).
 set (base:=u8_val c data). set (mode:=u8_val c1 data).
 pose proof (InfChoicesA.two HP _ _ d c rel wf) as read. rewrite wb_two in read.
 change (InfChoicesA.read2 d=(SA_A15_lib.nwbSA base mode,sd_pc d p)) in read.
 apply (InfChoicesA.run (B.model resv) R d s _ _ _ _ read).
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix. unfold arm_regsSA.
 assert (sh16:Z.shiftr (V_A F+16) 3+SHB=Z.shiftr (V_A F) 3+SHB+2) by (rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
 eapply (InflateNewReadBaseA.read _ R m (V_A F) c data);first [assumption|idtac].
 intros m1 y11 y14 y15 y30 vat1 pb1 mi1 zv1 zp1 mu1 mono1.
 pose proof (u8_pre_next (V_A F) c data pre) as pre1. fold c1 in vat1,pre1. fold base. rewrite <-sh16.
 eapply (InflateNewReadModeA.read _ R m1 (V_A F) c1 data);first [assumption|idtac].
 all:intros branch mx z11 z12 z13 z14 z15 z30 vat2 pb2 mi2 zv2 zp2 mu2 mono2;fold c2 in vat2;fold mode.
 all:pose proof (O.state_after 2 c) as cell;change (c2=set_pc c p) in cell.
 all:pose proof rel as (_ & _ & pc0 & _ & end0 & _);pose proof (vw_cur _ wf) as cur;pose proof (O.cursor_bounds 2 c ltac:(lia)) as bd;change (mv_pc c<=p<=mv_frame_end c) in bd.
 all:assert (wide:munch (LocalCursorA.writes F 0) m mx) by
   (intros u outside_;eapply (munch_trans _ _ _ _ mu1 mu2);cbn [LocalCursorA.writes outside] in *;intuition lia).
 all:destruct (LocalCursorA.advance LR HP AI ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
    ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) F FB R d s m mx c sv lo mid p 0 ctx top fake len inv df fk ltac:(lia) ltac:(lia)
    ltac:(rewrite <-cell;exact vat2) wide (wmono_trans _ _ _ _ mono1 mono2) mi2) as (inv' & df' & fk' & kept).
 all:rewrite <-cell in inv'. all:destruct (DeflateNewStateA.advance d p di ltac:(lia)) as (valid & mf).
 all:assert (hist:E.history F FB R d m 0 R (sd_pc d p) mx) by (split;[apply E.P.fpk_refl|exact (conj kept mf)]).
 all:apply ExecF.evtF_done.
 - eapply (B.run resv F FB R d (sd_pc d p) s m mx c2 lo mid sv base mode false);first [exact close|exact ctx|exact top|exact fake|exact len|exact reserve|exact room|exact kit|exact hist|exact valid|exact fp|exact inv'|exact df'|exact fk'|exact f0|apply u8_val_range|discriminate].
 - eapply (B.run resv F FB R d (sd_pc d p) s m mx c2 lo mid sv base mode true);first [exact close|exact ctx|exact top|exact fake|exact len|exact reserve|exact room|exact kit|exact hist|exact valid|exact fp|exact inv'|exact df'|exact fk'|exact f0|apply u8_val_range|idtac].
   intros _;unfold mode,u8_val;rewrite (proj2 (Z.ltb_ge _ _) branch);reflexivity.
Unshelve. all:exact (wz 0).
Qed.
