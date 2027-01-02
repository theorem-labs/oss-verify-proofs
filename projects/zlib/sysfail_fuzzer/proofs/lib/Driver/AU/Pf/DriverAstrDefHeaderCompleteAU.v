(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderExtraFlagAU DriverAstrDefHeaderExtraKeepAU DriverAstrDefHeaderExtraSelectedAU DriverAstrDefHeaderExtraStoreAU DriverAstrDefHeaderFileDataAU DriverAstrDefHeaderNoExtraAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefHeaderExtraCopyA DriverAstrDefHeaderExtraStoreAU DriverAstrDefHeaderExtraKeepAU DriverAstrDefHeaderExtraSelectedAU DriverAstrDefHeaderExtraFlagAU DriverAstrDefHeaderNoExtraAU DriverAstrDefHeaderFileDataAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Copy:=DefHeaderExtraCopyA. Module Store:= DriverAstrDefHeaderExtraStoreAU. Module Data:= DriverAstrDefHeaderFileDataAU.
Section Complete.
Context {rc:runConstT} (resv:list(Z*Z)).
Lemma copying : DriverAstrDefHeaderExtraSelectedAU.copying resv.
Proof.
 intros F FB R0 d0 m0 sv r pv key hb before la lb er text time os xf crc d c src lit fr fc ctx f0 clock osR xfR cap bytes from_input
   sx Rx dx m p a t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 positive grow owned grant zero cells locals save width.
 set (w:=zlength lit) in *. set (sp:=ac_s1 F). set (G:=arm_ctxA F FB). set (node:=(key,hb-16,96)). set (cx:=set_arena c a (mv_live c+(16+w))) in *.
 pose proof ctx as (ok & top & fake & len & reserve). pose proof ok as (_ & low & depth & ceiling & max & _).
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
 pose proof owned as (opened & _ & _ & _ & _ & _ & _ & _ & fp & _).
 destruct (from_input positive) as (off & addr & nonneg & end0 & slice).
 assert (program:d_prog dx=d_prog d) by (destruct grant as (q & base & -> & _);reflexivity).
 assert (count:length lit=Z.to_nat w) by (unfold w,zlength;rewrite Nat2Z.id;reflexivity).
 apply B.implMDA_prefix13. unfold Store.point. eapply ExecF.evtF_cut.
 - eapply (Copy.call G Rx dx sx m cx p a (node::la) lb er lit src off sp) with (rho:=LR);
     first [exact site|exact fp|exact positive|exact opened|exact addr|exact nonneg|rewrite program;exact end0|rewrite program;exact slice|rewrite count;exact zero|idtac].
   all:change (ac_lo F+4096<=sp<=ac_sp F-32) || change (ac_sp F-ARM_STACK_A+4096<=sp);unfold ARM_STACK_A,SAU_DS_FRAME,sp in *;lia.
 - intros ms (nt0 & nt1 & nt2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & nt3 & nt4 & nt5 & nt6 & mx & -> & mu & mono & mi & data & _).
   rewrite MState.ret_pc_even by (vm_compute;intuition congruence). apply ExecF.evtF_done.
   destruct (DriverAstrDefHeaderExtraKeepAU.keep resv F FB d0 m0 sv r pv key hb before la lb er Rx d dx sx c m mx p a lit ctx positive owned grant mu mono mi)
      as (kept & above & header).
   assert (stack:Data.preserves_stack_cells F m mx).
   { intros j z range old. eapply above;[unfold sp;lia|unfold SAU_DS_FRAME in top;cbn;lia|exact old]. }
   eapply (Store.write resv F FB R0 d0 m0 sv r pv key hb before la lb er text time os xf crc Rx dx sx mx cx src p a lit);
     [exact ctx|exact clock|exact osR|exact xfR|exact grow|exact f0|exact kept|exact cap|exact bytes|exact data|
      apply header;[change (80<=80);lia|exact cells]|exact (Data.preserve_slots F r hb m mx locals stack)|
      apply stack;[unfold Store.restore_slot;lia|exact save]|apply stack;[lia|exact width]].
Qed.
Theorem selected : DriverAstrDefHeaderExtraFlagAU.selected resv.
Proof. apply DriverAstrDefHeaderNoExtraAU.cases,DriverAstrDefHeaderExtraSelectedAU.selected,copying. Qed.
End Complete.
