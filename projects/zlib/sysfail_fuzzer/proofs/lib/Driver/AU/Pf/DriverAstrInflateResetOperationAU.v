(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateResetChangedAU DriverAstrInflateResetEntryAU DriverAstrInflateResetJoinAU DriverAstrInflateResetReadAU DriverAstrInflateResetReturnAU DriverAstrInputAU DriverAstrOperationsAU DriverAstrResetEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA InflateResetLabelsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetBaseAU DriverAstrInflateResetJoinAU InflateResetWalkAU DriverAstrInflateResetEntryAU DriverAstrInflateResetReadAU DriverAstrInflateResetReturnAU DriverAstrInflateResetChangedAU DeflateResetEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA DriverOperationsA DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=InflateResetBaseAU. Module J:=DriverAstrInflateResetJoinAU. Module RR:=DriverAstrInflateResetReturnAU.
Module ZA:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.
Lemma choice_bit x k : 0<=x -> x mod 2=k -> (Z.to_N x mod 2=Z.to_N k)%N.
Proof. intros bound <-. rewrite Z2N.inj_mod by lia;reflexivity. Qed.
Section Operation.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Theorem operation_15 (close:DriverCloseSiteA.close_spec resv) : DriverAstrOperationsAU.operation resv 15%N.
Proof.
 unfold DriverAstrOperationsAU.operation, arm_stmtSAUx.
 intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m
  ok top bk fp inv len df fk di room nb reserved -> -> f0 _ gz kit.
 lazymatch goal with |- _ _ ?stage _ _ _ => change stage with
  (ZA.op_inf_reset_r2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD resv) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD psa_so set_so_psa d)
 end.
 unfold ZA.op_inf_reset_r2. rewrite <-InflateResetLabelsAU.entry.
 assert (ctx:Q.ctx15 resv F FB sv) by exact (conj ok (conj top (conj bk (conj len reserved)))).
 pose proof (B.hn_num13 resv F FB sv ctx) as (sl & sh & sa).
 pose proof (B.rng_hn13 resv F FB sv R ctx fp) as stack.
 assert (ceiling:ac_s1 F+128<=2^64) by (pose proof ok as (_ & _ & _ & h & bound & _);unfold SAU_DS_FRAME in top;lia).
 assert (mi:mem_inv psegsAUS m) by (destruct inv as (c & iv);exact (B.minvc_meminv13 DriverAstrRepAU.rep HP AI _ _ _ _ _ _ iv)).
 destruct (DriverAstrResetEntryAU.store resv F FB R d s m lo mid sv ctx fp inv df fk) as (w0 & cell & restore).
 assert (r0:Q.room15 d 0 d).
 { pose proof room as ((pc & _) & _);exact (conj room (conj gz (conj (ArmKitPA.mf_reflA 0 d ltac:(lia) pc) di))). }
 apply B.implMDA_prefix13;unfold arm_regsSAU;eapply (InflateResetWalkAU.initialize fr fc (ac_s1 F) _ R w0 m);
 [exact sl|exact sh|exact sa|exact mi|exact cell|exact stack|].
 intros m1 mu mono mi1 zero. apply ExecF.evtF_done.
 destruct (restore m1 mu mono mi1 zero) as [s1 keep1]. pose proof s1 as (c1 & _ & iv1 & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep (arm_ctxA F FB) (winArmSAU F FB) m m1 kit keep1
  (B.minvc_glob13 DriverAstrRepAU.rep HP AI _ _ _ _ _ _ iv1)) as kit1.
 eapply B.implMDA_bindD13.
 { eapply (DriverAstrInflateResetEntryAU.want resv close F FB R d s m1 sv);[exact ctx|exact s1|exact r0|exact kit1|exact f0]. }
 intros w d2 s2 R2 ms2 (grow & pv & hw & f2 & m2 & c2 & ret & f02 & state2 & keep2 & room2 & result).
 cbn [fst snd] in result.
 destruct ret as (ra2 & u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & fr2 & ->).
 pose proof (B.presFA_trans13 AI _ _ _ _ _ keep1 keep2) as keep02.
 assert (pr:0<=pv<2^64).
 { destruct w as [[[[idx n] z] st]|];[destruct result as (pr & _);lia|rewrite result;lia]. }
 apply B.implMDA_prefix13;unfold arm_regsSAU;eapply InflateResetWalkAU.which_read;apply ExecF.evtF_done.
 eapply B.implMDA_bindD13.
 { eapply (DriverAstrInflateResetReadAU.choice resv F FB R2 d d2 s2 m2 c2 sv hw);[exact ctx|exact state2|exact room2|exact f02|vm_compute;intuition congruence|reflexivity|discriminate]. }
 intros which dw sw Rw msw (-> & -> & choice & cursor & byte & mw & ret & statew & keepw & roomw).
 cbn [fst snd] in cursor,choice;subst dw which.
 set (b:=U_u8.u8_val c2 (to_bytes(d_prog d2))) in *. set (dw:=sd_pc d2 (U_u8.u8_pc c2)) in *.
 set (cw:=VmCells.set_pc c2 (U_u8.u8_pc c2)) in *. change (0<=b<256) in byte.
 destruct ret as (ra3 & v0 & v1 & v2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & v3 & v4 & v5 & v6 & fr3 & ->).
 pose proof (B.presFA_trans13 AI _ _ _ _ _ keep02 keepw) as keep03.
 pose proof statew as (fpw & iw & (_ & cellw) & _).
 apply B.implMDA_prefix13;unfold arm_regsSAU;eapply (InflateResetWalkAU.dispatch fr3 f2 _ R2 (ac_s1 F) (V_A F) pv (bv_unsigned hw) b mw);
 [exact sl|exact ceiling|exact sa|exact pr|exact byte|exact (B.minvc_meminv13 DriverAstrRepAU.rep HP AI _ _ _ _ _ _ iw)
 |rewrite Z_to_bv_bv_unsigned;exact cellw|exact (B.rng_hn13 resv F FB sv R2 ctx fpw)| | |].
 - intros null;destruct w as [[[[idx n] z] st]|];[destruct result as (p & _);exfalso;lia|].
   apply ExecF.evtF_done. apply (B.implMDA_run13 R2 _ (fun d:DS=>(DSL_SKIP,d)));[intros;reflexivity|].
   apply ExecF.evtF_done. eapply (B.post13 DriverAstrRepAU.rep HP AI F FB R R2 d dw s2 m mw sv hw _ _ DSL_SKIP 21);
   [exact grow|exists cw;exact statew|exact f02|unfold DSL_SKIP;lia|exact keep03|exact roomw|lia].
 - intros arg nz bit;destruct w as [[[[idx n] z] st]|];[|exfalso;exact (nz result)].
   apply ExecF.evtF_done. cbv beta iota zeta. rewrite (choice_bit _ _ (proj1 byte) bit).
   pose proof (DriverAstrInflateResetChangedAU.advance _ _ _ _ _ _ _ _ (U_u8.u8_pc c2) result) as srcw.
   pose proof result as (_ & cellval & _ & nr & _). assert (nval:bv_unsigned hw=n) by (rewrite cellval;apply unsigned_lit;lia).
   rewrite nval. eapply B.implMDA_bindD13.
   { eapply (RR.plain resv F FB R R2 d dw s2 m mw cw sv hw idx n z st pv ctx statew roomw srcw grow keep03);exact f02. }
   intros [[[[st' z'] v] wb] hn] raw s' R' ms' ready.
   eapply (J.tail F FB R d m sv idx 0 pv resv);[exact ctx|lia|exact ready].
 - intros arg nz bit;destruct w as [[[[idx n] z] st]|];[|exfalso;exact (nz result)].
   apply ExecF.evtF_done. cbv beta iota zeta. rewrite (choice_bit _ _ (proj1 byte) bit).
   pose proof (DriverAstrInflateResetChangedAU.advance _ _ _ _ _ _ _ _ (U_u8.u8_pc c2) result) as srcw.
   pose proof result as (_ & cellval & _ & nr & _). assert (nval:bv_unsigned hw=n) by (rewrite cellval;apply unsigned_lit;lia).
   rewrite nval. eapply B.implMDA_bindD13.
   { eapply (DriverAstrInflateResetChangedAU.read resv F FB R R2 d dw s2 m mw cw sv hw idx n z st pv);
     [exact ctx|exact statew|exact roomw|exact srcw|exact grow|exact keep03|exact f02]. }
   intros [[[[st' z'] v] wb] hn] raw s' R' ms' ready.
   eapply (J.tail F FB R d m sv idx 1 pv resv);[exact ctx|lia|exact ready].
Qed.
End Operation.
