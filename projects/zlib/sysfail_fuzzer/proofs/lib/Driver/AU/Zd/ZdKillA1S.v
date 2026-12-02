(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate RefDeflateEnd1.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a DS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP KillKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmtS A_deStmtS ZdEndStmtAS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
#[local] Abbreviation memU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem.

Lemma rw_cons : forall (m : memU) A c cs,
  rw_cells psegsAUS m A [c] -> rw_cells psegsAUS m (A + Z.of_nat (csize c)) cs -> rw_cells psegsAUS m A (c :: cs).
Proof.
  intros m A c cs H1 H2.
  apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS m A [c] cs)).
  cbn [cells_size]. rewrite Nat.add_0_r. split; assumption.
Qed.

Lemma rw_at_eq : forall (m : memU) A B cs, A = B -> rw_cells psegsAUS m A cs -> rw_cells psegsAUS m B cs.
Proof. intros m A B cs E H. subst B. exact H. Qed.

Lemma wr_at_of_mapped : forall (m : memU) a n, MemRel.mapped m a n -> 0 <= a -> a + n <= 2 ^ 64 ->
  Mem.wr_at psegsAUS m a n.
Proof.
  intros m a n H H0 H1. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  assert (Hm : m (Mem.wa (a + i)) <> None) by (apply H; rewrite Mem.wa_unsigned by lia; lia).
  unfold wview. destruct (m (Mem.wa (a + i))); [discriminate | contradiction].
Qed.

Lemma rw_of_cell8 : forall (m : memU) a v, MemRel.cell Segs6a.s6a_segs m a 8 v -> MemRel.mapped m a 8 -> 0 <= a ->
  a + 8 <= 2 ^ 64 -> rw_cells psegsAUS m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v H M H0 H1.
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.CellBridge.cell_ro_cells_C8 psegsAUS m a v H H0 H1)|].
  cbn [cells_size csize]. apply wr_at_of_mapped; [exact M | lia | lia].
Qed.

Lemma rw_of_cell4 : forall (m : memU) a v, MemRel.cell Segs6a.s6a_segs m a 4 v -> MemRel.mapped m a 4 -> 0 <= a ->
  a + 4 <= 2 ^ 64 -> rw_cells psegsAUS m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v H M H0 H1.
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.CellBridge.cell_ro_cells_C4 psegsAUS m a v H H0 H1)|].
  cbn [cells_size csize]. apply wr_at_of_mapped; [exact M | lia | lia].
Qed.

Lemma mapped_sub' : forall (m : memU) a n a' n', MemRel.mapped m a n -> a <= a' -> a' + n' <= a + n ->
  MemRel.mapped m a' n'.
Proof. intros m a n a' n' H H1 H2 x Hx. apply H. lia. Qed.

Lemma drk_status_of_checkA : forall ds, Deflate.deflateStateCheck ds = false -> drk_status_ok (ds_status ds).
Proof.
  intros ds C. apply (RefDeflateEnd1.deflateStateCheck_ok ds) in C. unfold RefDeflateEnd1.dstatus_ok in C.
  unfold drk_status_ok. cbn [In]. intuition congruence.
Qed.

Lemma kd_entryA : forall (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (HA : Z -> option Z) (pv : Z)
    (z : zstrm) (ds : deflate_state),
  ZdRepA.srep_defA m (bmapA bl LBL) HA pv z ds ->
  exists (kP kH kR kW kS : ablk3) (iP iH iR iW : N),
    ds_pending_buf_blk ds = Some iP /\ ds_head_blk ds = Some iH /\ ds_prev_blk ds = Some iR /\ ds_window_blk ds = Some iW
    /\ bmapA bl LBL (ds_self_blk ds) = Some kS /\ bmapA bl LBL iP = Some kP /\ bmapA bl LBL iH = Some kH
    /\ bmapA bl LBL iR = Some kR /\ bmapA bl LBL iW = Some kW
    /\ ab3_addr kS + 32 + 128 <= ab3_addr kS + ab3_size kS
    /\ ade_cellsA m pv (ab3_addr kS + 32) 0 (ds_status ds) (ab3_addr kP + 32) (ab3_addr kH + 32) (ab3_addr kR + 32)
                  (ab3_addr kW + 32)
    /\ Deflate.deflateStateCheck ds = false /\ drk_status_ok (ds_status ds) /\ pv mod 8 = 0.
Proof.
  intros m bl LBL HA pv z ds (ds' & DQ & (S & p & gh & SAt) & R4 & LEG & SYM).
  destruct SAt as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  destruct ZS as (CST & CZA & CZF & COP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  destruct BL as ((kS & LS & ES & RS) & (iW & EWi & (kW & LW & EWa & RW)) & (iR & ERi & (kR & LR & ERa & RR))
                  & (iH & EHi & (kH & LH & EHa & RH)) & (iP & EPi & (kP & LP & EPa & RP)) & BOUT).
  unfold ZRepA.HKA_FA in *. cbn [ZRepA.hka_za ZRepA.hka_zf ZRepA.hka_hdr] in *. unfold HOOK_HDR_A in *.
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & S16 & SIH & S47 & SAM & _).
  destruct WR as (WRS & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in RS, WRS, S47.
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (EST : ds_status ds' = ds_status ds) by ZdTwinU.deq_eq DQ.
  assert (ESF : ds_self_blk ds' = ds_self_blk ds) by ZdTwinU.deq_eq DQ.
  assert (EW : ds_window_blk ds' = ds_window_blk ds) by ZdTwinU.deq_eq DQ.
  assert (EP : ds_prev_blk ds' = ds_prev_blk ds) by ZdTwinU.deq_eq DQ.
  assert (EH : ds_head_blk ds' = ds_head_blk ds) by ZdTwinU.deq_eq DQ.
  assert (EB : ds_pending_buf_blk ds' = ds_pending_buf_blk ds) by ZdTwinU.deq_eq DQ.
  rewrite ESF in LS. rewrite EW in EWi. rewrite EP in ERi. rewrite EH in EHi. rewrite EB in EPi.
  pose proof (DS6a.ds6a_strm _ _ _ _ SC) as C0. pose proof (DS6a.ds6a_status _ _ _ _ SC) as C8.
  pose proof (DS6a.ds6a_pending_buf _ _ _ _ SC) as C16. pose proof (DS6a.ds6a_window _ _ _ _ SC) as C96.
  pose proof (DS6a.ds6a_prev _ _ _ _ SC) as C112. pose proof (DS6a.ds6a_head _ _ _ _ SC) as C120.
  cbn [ds_status set_gzhead] in C8. rewrite EST in C8. rewrite PS in C0.
  rewrite EPa in C16. rewrite EWa in C96. rewrite ERa in C112. rewrite EHa in C120.
  assert (SB : 0 <= S /\ S + 5968 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  exists kP, kH, kR, kW, kS, iP, iH, iR, iW.
  split; [exact EPi|]. split; [exact EHi|]. split; [exact ERi|]. split; [exact EWi|].
  split; [exact LS|]. split; [exact LP|]. split; [exact LH|]. split; [exact LR|]. split; [exact LW|].
  unfold ab3_addr, ab3_size. split; [lia|].
  split.
  { unfold ade_cellsA, ade_strm. rewrite <- ES.
    split.
    { apply rw_cons; [exact CST|]. cbn [csize].
      apply rw_cons; [eapply rw_at_eq; [| exact CZA]; lia|]. cbn [csize].
      apply rw_cons; [eapply rw_at_eq; [| exact CZF]; lia|]. cbn [csize].
      eapply rw_at_eq; [| exact COP]; lia. }
    split.
    { apply rw_cons.
      - rewrite <- (Z.add_0_r S) at 1.
        apply rw_of_cell8; [exact C0 | eapply mapped_sub'; [exact MS | lia | lia] | lia | lia].
      - cbn [csize]. eapply rw_at_eq; [| apply rw_of_cell4;
          [exact C8 | eapply mapped_sub'; [exact MS | lia | lia] | lia | lia]]; lia. }
    split; [apply rw_of_cell8; [exact C16 | eapply mapped_sub'; [exact MS | lia | lia] | lia | lia]|].
    split; [apply rw_of_cell8; [exact C96 | eapply mapped_sub'; [exact MS | lia | lia] | lia | lia]|].
    split; [apply rw_of_cell8; [exact C112 | eapply mapped_sub'; [exact MS | lia | lia] | lia | lia]|].
    apply rw_of_cell8; [exact C120 | eapply mapped_sub'; [exact MS | lia | lia] | lia | lia]. }
  destruct LEG as (CHK & _).
  split; [exact CHK|]. split; [exact (drk_status_of_checkA ds CHK)|]. exact PV8.
Qed.
