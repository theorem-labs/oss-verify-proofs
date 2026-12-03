(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_hookStmt A_iendStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem CellBridge.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.

Lemma rw_cons : forall (m : mem) A c cs,
  rw_cells psegsAUS m A [c] -> rw_cells psegsAUS m (A + Z.of_nat (csize c)) cs -> rw_cells psegsAUS m A (c :: cs).
Proof.
  intros m A c cs H1 H2. apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS m A [c] cs)). cbn [cells_size]. rewrite Nat.add_0_r.
  split; assumption.
Qed.
Lemma rw_at_eq : forall (m : mem) A B cs, A = B -> rw_cells psegsAUS m A cs -> rw_cells psegsAUS m B cs.
Proof. intros m A B cs E H. subst B. exact H. Qed.
Lemma rw_split1 : forall (m : mem) A c cs,
  rw_cells psegsAUS m A (c :: cs) -> rw_cells psegsAUS m A [c] /\ rw_cells psegsAUS m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS m A [c] cs)) in H. cbn [cells_size] in H.
  rewrite Nat.add_0_r in H. exact H.
Qed.

Lemma wr_at_of_mapped : forall (m : mem) a n, MemRel.mapped m a n -> 0 <= a -> a + n <= 2 ^ 64 ->
  Mem.wr_at psegsAUS m a n.
Proof.
  intros m a n H H0 H1. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  assert (Hm : m (Mem.wa (a + i)) <> None) by (apply H; rewrite Mem.wa_unsigned by lia; lia).
  unfold wview. destruct (m (Mem.wa (a + i))); [discriminate | contradiction].
Qed.

Lemma rw_of_cell8 : forall (m : mem) a v, MemRel.cell Segs6a.s6a_segs m a 8 v -> MemRel.mapped m a 8 -> 0 <= a ->
  a + 8 <= 2 ^ 64 -> rw_cells psegsAUS m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v H M H0 H1. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.CellBridge.cell_ro_cells_C8 psegsAUS m a v H H0 H1)|].
  cbn [cells_size csize]. apply wr_at_of_mapped; [exact M | lia | lia].
Qed.
Lemma rw_of_cell4 : forall (m : mem) a v, MemRel.cell Segs6a.s6a_segs m a 4 v -> MemRel.mapped m a 4 -> 0 <= a ->
  a + 4 <= 2 ^ 64 -> rw_cells psegsAUS m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v H M H0 H1. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.CellBridge.cell_ro_cells_C4 psegsAUS m a v H H0 H1)|].
  cbn [cells_size csize]. apply wr_at_of_mapped; [exact M | lia | lia].
Qed.

Lemma mapped_sub' : forall (m : mem) a n a' n', MemRel.mapped m a n -> a <= a' -> a' + n' <= a + n ->
  MemRel.mapped m a' n'.
Proof. intros m a n a' n' H H1 H2 x Hx. apply H. lia. Qed.

Lemma seq_core3A : forall s s', InflateIeq.SEQ s s' ->
  is_mode s' = is_mode s /\ is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s.
Proof. intros s s' (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.

Lemma ki_entryA : forall (m : mem) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (HA : Z -> option Z) (pv : Z)
    (z : zstrm) (st : inflate_state),
  ZiRepA.srep_infA m (bmapA bl LBL) HA pv z st ->
  exists (kS : ablk3) (W : Z),
    bmapA bl LBL (is_self_blk st) = Some kS /\ ab3_addr kS + 32 + 96 <= ab3_addr kS + ab3_size kS
    /\ match is_window_blk st with
       | Some iW => exists kW, bmapA bl LBL iW = Some kW /\ W = ab3_addr kW + 32
       | None => W = 0
       end
    /\ rw_cells psegsAUS m (pv + 56) (aie_strm (ab3_addr kS + 32) AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0)
    /\ rw_cells psegsAUS m (ab3_addr kS + 32) [C8 (wz pv); C4 (wz (is_mode st))]
    /\ rw_cells psegsAUS m (ab3_addr kS + 32 + 88) [C8 (wz W)]
    /\ IE_HEAD <= is_mode st <= IE_SYNC /\ Inflate.inflateStateCheck st = false /\ pv mod 8 = 0.
Proof.
  intros m bl LBL HA pv z st (st' & SQ & S & W & h & SAt).

  destruct (seq_core3A st st' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi.ZiSeqR.seqr_seq _ _ SQ)) as (EMD & ESF & EWB).
  destruct SAt as (ZS & GZ & SC & LENS & WORK & CODES & WIN & RG & BLK & WR & APT & IV & SH).
  destruct ZS as (CST & CZA & CZF & COP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  unfold ZRepA.HKA_FA in *. cbn [ZRepA.hka_za ZRepA.hka_zf ZRepA.hka_hdr] in *. unfold HOOK_HDR_A in *.
  destruct BLK as ((kS & LS & ES & RS) & GW).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in RS.
  destruct WR as (WRS & _). unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in WRS.
  pose proof IV as (S16 & SIH & S47 & SAM & _).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in S47, SAM.
  destruct RG as (MR & _). unfold HEAD, SYNC in MR.
  rewrite ESF in LS. rewrite EWB in GW. rewrite EMD in MR.
  assert (MS : MemRel.mapped m S 7176) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  pose proof (ISLayout.isl_strm _ _ _ _ _ _ _ SC) as C0.
  pose proof (ISLayout.isl_mode _ _ _ _ _ _ _ SC) as C8.
  pose proof (ISLayout.isl_window _ _ _ _ _ _ _ SC) as C72.
  cbn [ISLayout.q_strm ISLayout.q_window is_mode iset_head] in C0, C8, C72. rewrite EMD in C8.
  assert (SB : 0 <= S /\ S + 7176 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  exists kS, W.
  split; [exact LS|]. unfold ab3_addr, ab3_size. split; [lia|].
  split.
  { destruct (is_window_blk st) as [iW|]; cbn [ZRepA.ogrant_atA] in GW; [| exact GW].
    destruct GW as (kW & LW & EW' & _). exists kW. split; [exact LW| unfold ab3_addr; exact EW']. }
  rewrite <- ES.
  split.
  { unfold aie_strm.
    apply rw_cons; [exact CST|]. cbn [csize].
    apply rw_cons; [eapply rw_at_eq; [| exact CZA]; lia|]. cbn [csize].
    apply rw_cons; [eapply rw_at_eq; [| exact CZF]; lia|]. cbn [csize].
    eapply rw_at_eq; [| exact COP]; lia. }
  split.
  { apply rw_cons.
    - rewrite <- (Z.add_0_r S) at 1.
      apply rw_of_cell8; [exact C0 | eapply mapped_sub'; [exact MS | lia | lia] | lia | lia].
    - cbn [csize]. eapply rw_at_eq; [| apply rw_of_cell4;
        [exact C8 | eapply mapped_sub'; [exact MS | lia | lia] | lia | lia]]; lia. }
  split; [apply rw_of_cell8; [exact C72 | eapply mapped_sub'; [exact MS | lia | lia] | lia | lia]|].
  split; [unfold IE_HEAD, IE_SYNC; lia|].
  split; [| exact PV8].
  unfold Inflate.inflateStateCheck. unfold HEAD, SYNC. apply orb_false_iff. split; apply Z.ltb_ge; lia.
Qed.
