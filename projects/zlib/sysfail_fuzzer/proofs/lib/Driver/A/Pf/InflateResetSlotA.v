(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamSourceA DeflateResetCallA SA_A05_proof_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ASpPresSA ArmFrameKitSA A_hsiteS LibRepAP BlkFactsKA ShadowKitA ShzArithA ArmHsetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflateReset_siteSA deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StreamFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA ModelFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA LibLawsSlotA LibLawsSlotSetA A_nsiteS AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require minvc_reframe_hSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A13_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A15_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflateResetBodyA SA_A15_lib.
Module Q := InflateResetBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A15_hwalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflateSlotA InflateSlotCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hinsPfA LibLawsSlotA LibLawsSlotSetA ArmReadKitSA ShzArithA.
Section Site. Context {rc:runConstT}. Variable resv:list (Z*Z).
  Theorem refile : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) (hnv : Z) (z : zstrm) (st : inflate_state) (pv n' : Z),
    (Q.ctx15 resv) F FB sv -> (Q.st15c LR HP AI) F FB RNG (Q.hrefile15 d slot hnv z st) s m c sv hw -> (slot < 16)%N -> 0 < pv < 2^64 ->
    0 <= hnv < 2^64 -> nthN slot (pws c) 0 = pv -> 0 <= n' < 2^64 ->
    0 < V_A F /\ V_A F + 648 <= 2^47
    /\ rw_cells psegsAS m (V_A F + 192) (hcells (mv_h c)) /\ length (mv_h c) = 16%nat /\ Forall h_wf (mv_h c)
    /\ u8ro psegsAS m (Z.shiftr (V_A F) 3 + SHB) (repeat (Z_to_bv 8 0) 81) /\ 0 <= Z.shiftr (V_A F) 3 + SHB
    /\ rng RNG (V_A F) 648 /\ rng RNG (Z.shiftr (V_A F) 3 + SHB) 81
    /\ hfind4 (mv_h c) pv = Some (N.to_nat slot)
    /\ rw_cells psegsAS m (V_A F + 24 * Z.of_N slot + 208) [C8 (wz hnv)]
    /\ (forall m' : mem, munch [(V_A F + 24 * Z.of_N slot + 208, V_A F + 24 * Z.of_N slot + 216)] m m' ->
          wmono psegsAS m m' -> mem_inv psegsAS m' ->
          rw_cells psegsAS m' (V_A F + 24 * Z.of_N slot + 208) [C8 (wz n')] ->
          (Q.st15 LR HP AI) F FB RNG (Q.hrefile15 d slot n' z st) s m' sv hw /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m').

Proof.
 intros F FB R d s m c sv hw slot n z st ptr num (ok & top & bk & len & reserved)
  (fp & inv & ((lo & mid & df) & out) & fk) small pos nr <- numr.
 set (old:=Q.hrefile15 d slot n z st) in *. set (ptr:=nthN slot (pws c) 0) in *.
 pose proof (ArmFrameKitSA.arm_site_ofSA F FB ok bk) as (site & _).
 assert (sl:(N.to_nat slot < length (d_h d))%nat).
 { pose proof inv as (la & lb & er & _ & _ & wf & _). pose proof (vw_h_len _ wf) as hl.
   unfold old,Q.hrefile15 in hl. rewrite A_hinsPfA.d_h_sd_hA,KitFacts.length_set_nthN in hl;lia. }
 assert (at_slot:nthN slot (d_h old) h_empty={|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z st);h_n:=n|}).
 { unfold old,Q.hrefile15;rewrite A_hinsPfA.d_h_sd_hA;apply ArmHsetSA.nthN_setHS_same;exact sl. }
 destruct (InflateSlotA.hset_openSA LR HP AI ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
   ltac:(apply LibLawsSlotA.LR_WORDS_APART_lawA_ok) (arm_ctxA F FB) R old s m c slot z st n site fp inv small at_slot)
   as (vat & wf & vsh & mi & vpos & vu & va & vmem & vr & vsr & pr & hn & found & physical).
 change (V_A (arm_ctxA F FB)) with (V_A F) in *. fold ptr in found,physical.
 pose proof (wf_h_len _ wf) as hl. change (length (mv_h c)=16%nat) in hl.
 pose proof (proj1 (VAT_hsplit psegsAS m _ c hl) vat) as (_ & hc & _).
 assert (zn:Z.to_nat (Z.of_N slot)=N.to_nat slot) by lia. rewrite zn in physical.
 pose proof (InflateSlotCellsA.vat_hn15 m (V_A F) c _ _ _ _ vat hl physical) as oldcell.
 assert (np:Z.of_nat (N.to_nat slot)=Z.of_N slot) by lia. rewrite np in oldcell.
 replace (V_A F+208+24*Z.of_N slot) with (V_A F+24*Z.of_N slot+208) in oldcell by lia.
 assert (ns:nshz (V_A F) SA_V_SIZE=81%nat).
 { apply Nat2Z.inj. rewrite ShzArithA.nshz_val by (unfold SA_V_SIZE;lia). change (Z.of_nat 81) with 81;unfold SA_V_SIZE;Z.div_mod_to_equations;lia. }
 unfold shz0 in vsh. rewrite ns in vsh,vsr. change (Z.of_nat 81) with 81 in vsr.
 split;[exact vpos|]. split;[exact vu|]. split;[exact hc|]. split;[exact hl|]. split;[exact (wf_h _ wf)|].
 split;[exact vsh|]. split;[unfold SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia|].
 split;[exact vr|]. split;[exact vsr|]. split;[exact found|]. split;[exact oldcell|].
 intros m1 mu mono mi1 newcell.
 assert (nn:=InflateSlotCellsA.vat_hset15 m m1 (V_A F) c (N.to_nat slot) 4 ptr n num vat hl physical).
 rewrite np in nn. replace (V_A F+208+24*Z.of_N slot+8) with (V_A F+24*Z.of_N slot+216) in nn by lia.
 replace (V_A F+208+24*Z.of_N slot) with (V_A F+24*Z.of_N slot+208) in nn by lia.
 assert (vnew:VAT psegsAS m1 (V_A F) (InflateSlotA.inf_record slot ptr num c)).
 { unfold InflateSlotA.inf_record;rewrite zn;apply nn;assumption. }
 set (next:=Q.hrefile15 d slot num z st).
 destruct (InflateSlotA.hset_close_genSA LR HP AI
   ltac:(apply minvc_reframe_hSA_proof.minvc_reframe_hSA_ok;CoreCallsA.operation_frame)
   (arm_ctxA F FB) R old s m c slot z st n num m1 site inv small at_slot numr
   ltac:(intros LA LBL h; eapply LibLawsSlotSetA.LR_INF_HN_SET_lawA_ok;first [exact LibRepFullA.rep_lawsA_full|eassumption])
   mu mono mi1 vnew) as (inv' & pr').
 assert (sameSlot:InflateSlotA.inf_slot old slot z st num=next).
 { unfold InflateSlotA.inf_slot,old,next,Q.hrefile15. rewrite A_hinsPfA.d_h_sd_hA,A_hinsPfA.sd_h_sd_hA,A_hinsPfA.set_nthN_twiceA. reflexivity. }
 rewrite sameSlot in inv'.
  assert (apart:FB+1024<=V_A F \/ V_A F+SA_V_SIZE<=FB).
  { destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (LA & LBL & er & opened).
    exact (proj2 (ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R old s m c LA LBL er ok opened)). }
  assert (lo0:0<=ac_s1 F).
  { pose proof ok as (_ & a & b & _). pose proof (@ATOP_lo rc). unfold SA_DS_FRAME,ARM_STACK_A in *;lia. }
  assert (same:forall a, ac_s1 F<=a<2^64 -> m1 (Mem.wa a)=m (Mem.wa a)).
  { intros a ha. apply mu. cbn [outside fst snd]. unfold Mem.wa. rewrite unsigned_lit by lia.
    pose proof (ArmReadKitSA.v_belowA (arm_ctxA F FB) site) as bound. change (V_A F+SA_V_SIZE<=ac_lo F) in bound.
    pose proof ok as (_ & _ & floor & _). unfold ARM_STACK_A,SA_DS_FRAME,SA_V_SIZE in *;split;[lia|exact I]. }
  destruct (SA_A05_proof_3.tune_frames05 AI F FB lo mid sv m m1 apart pr' same df fk) as (df' & fk').
  assert (out':rw_cells psegsAS m1 (ac_s1 F+112) [C8 hw]).
  { eapply A_hinsPfA.rw_cells_agreeA;[exact out|]. pose proof (rw_cells_bound _ _ _ _ out) as bound. intros a ha;apply same;lia. }
  split;[eexists;exact (conj fp (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid df')) out') fk')))|].
  apply ArmHsetSA.presFA_winArmHS;exact pr'.
Qed.
End Site.
