(*                  , zlib 1.4: the U twins of DP/Zi/ZiSyncFinP's three image lemmas, on ZiRepU / J6U's IS6 / the
   ZiResetU kit: the representation after the tail of the HOOKED inflateSync row (the six stores that follow the
   call of inflateReset: total_in / total_out put back, the old flags, the masked wrap, wbits 15 when the reset
   left 0, mode TYPE). The states of the cut (sync14_fin ..) and the twins' SEQ lemmas are image-free and are
   cited from ZiSyncFinP by name. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq InflateSync InflateInvW.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiStmt2DU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU ZiEndWalkU ZiEndWalkUProof ZiLawsU ZiUpdU ZiResetU ZiReset2Rep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem ZiApiU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiSyncLemP ZiSyncFinP.   (* the image-free lemmas, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiSyncLemU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*                step 3, text-local (    ): LiaFastL ed.4 *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma isk_ranges_finU : forall s fl, ZiRepU.isk_ranges s -> -2^31 <= fl < 2^31 ->
  ZiRepU.isk_ranges (ZiSyncFinP.sync14_fin fl s).
Proof.
  intros s fl RG FLR. pose proof RG as RG0. unfold ZiRepU.isk_ranges in RG0.
  destruct RG0 as (_ & _ & RW & _ & _ & _ & _ & _ & RB & _).
  assert (WRR : -2^31 <= ZiSyncFinP.sync14_w fl s < 2^31).
  { unfold ZiSyncFinP.sync14_w. destruct (fl =? -1); [lia|]. apply ZiUpdU.land_signed32; [exact RW| reflexivity]. }
  assert (W15 : 0 <= ZiSyncLemP.w15 (is_wbits s) < 2^32) by (unfold ZiSyncLemP.w15; destruct (is_wbits s =? 0); lia).
  unfold ZiRepU.isk_ranges in *. unfold ZiSyncFinP.sync14_fin. ZiReset2Rep.ir2p.
  unfold HEAD, SYNC, TYPE. ZiResetU.conj_map2 RG.
Qed.

Lemma isk_inv_finU : forall s fl S W, ZiRepU.isk_inv s S W -> (W <> 0 -> is_wbits s <> 0) ->
  ZiRepU.isk_inv (ZiSyncFinP.sync14_fin fl s) S W.
Proof.
  intros s fl S W (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8) KW. unfold ZiRepU.isk_inv, ZiSyncFinP.sync14_fin. ZiReset2Rep.ir2p.
  split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|].
  split; [intros WNZ; unfold ZiSyncLemP.w15; rewrite (proj2 (Z.eqb_neq _ _) (KW WNZ)); exact (I5 WNZ)|].
  split; [exact I6|]. split; [exact I7| exact I8].
Qed.

(** srep_inf_at after the tail's six stores, from the cells as the stepper leaves them *)
Lemma srep_at_finU : forall (m3 mF : mem) L HA pv z3 s S W h (fl tin tout : Z) (a16 : word),
  ZiRepU.srep_inf_at m3 L HA pv z3 s S W h ->
  munch [(S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32); (S + 68, S + 72); (pv + 16, pv + 24); (pv + 40, pv + 48)] m3 mF ->
  wmono psegs m3 mF ->
  (W <> 0 -> is_wbits s <> 0) ->
  -2^31 <= fl < 2^31 -> 0 <= tin < 2^64 -> 0 <= tout < 2^64 ->
  bv_unsigned a16 mod 2^32 = ZiSyncFinP.sync14_w fl s mod 2^32 ->
  rw_cells psegs mF (S + 8) [C4 (Z_to_bv 64 16191)] -> rw_cells psegs mF (S + 16) [C4 a16] ->
  rw_cells psegs mF (S + 28) [C4 (Z_to_bv 64 fl)] -> rw_cells psegs mF (S + 68) [C4 (Z_to_bv 64 (ZiSyncLemP.w15 (is_wbits s)))] ->
  rw_cells psegs mF (pv + 16) [C8 (Z_to_bv 64 tin)] -> rw_cells psegs mF (pv + 40) [C8 (Z_to_bv 64 tout)] ->
  ZiRepU.srep_inf_at mF L HA pv (ZIface.zs_set_total_in tin (ZIface.zs_set_total_out tout z3)) (ZiSyncFinP.sync14_fin fl s) S W h.
Proof.
  intros m3 mF L HA pv z3 s S W h fl tin tout a16 SAt MU WM KW FLR TIR TOR EA C8 C16 C28 C68 T16 T40.
  pose proof SAt as (ZS & GZ & SC & _ & _ & RG & _ & _ & APt & IV).
  pose proof IV as (S8 & (S0 & _) & SHI & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SHI.
  pose proof ZS as (_ & _ & _ & _ & _ & _ & DT3 & AD3 & (ma & EMA & MS3) & _ & _ & _ & RAD & RDT & PV0 & _ & PVH).
  destruct APt as (APS & APW). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in APS, APW.
  pose proof (munch_agU _ m3 mF MU) as AGm.
  assert (W15R : 0 <= ZiSyncLemP.w15 (is_wbits s) < 2^32).
  { pose proof RG as RG0. unfold ZiRepU.isk_ranges in RG0. destruct RG0 as (_ & _ & _ & _ & _ & _ & _ & _ & RB & _).
    unfold ZiSyncLemP.w15. destruct (is_wbits s =? 0); lia. }
  (* the struct's new scalars as cells *)
  pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ C8) as K8.
  pose proof (cell4_recastU mF _ _ (ZiSyncFinP.sync14_w fl s) C16 EA) as K16.
  assert (K28 : MemRel.cell psegs mF (S + 28) 4 fl).
  { apply (cell4_recastU mF _ _ fl C28). rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2^32 * 2^32). rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_mod. lia. }
  pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ C68) as K68.
  rewrite !unsigned_lit in K8, K68 by (first [lia| (vm_compute; split; first [discriminate| reflexivity])]).
  (* the z_stream's cells the tail leaves: msg, adler *)
  assert (TRZ : forall A cs, rw_cells psegs m3 A cs -> pv + 48 <= A -> A + Z.of_nat (cells_size cs) <= pv + 112 ->
                  rw_cells psegs mF A cs).
  { intros A cs C HA1 HA2. eapply rw_cells_transport; [exact C| exact MU| exact WM|]. cbn [disjoint_from]. lia. }
  eapply ZiResetU.srep_inf_at_updW with (Wr := [(S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32); (S + 68, S + 72);
                                                 (pv + 16, pv + 24); (pv + 40, pv + 48)]);
    [exact SAt| exact AGm| exact WM| | | | | | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
    | reflexivity| apply isk_ranges_finU; [exact RG| exact FLR]| apply isk_inv_finU; [exact IV| exact KW]].
  - intros x Hx. cbn [outside]. repeat split; lia.
  - intros WNZ x Hx. destruct (APW WNZ) as (APWP & APWS). cbn [outside]. repeat split; lia.
  - eapply (ZiResetU.zsrep_upd m3 mF pv S z3 _ _ ZS AGm).
    + intros x Hx. cbn [outside]. repeat split; lia.
    + exact T16.
    + exact T40.
    + exists ma. split; [exact EMA| apply TRZ; [exact MS3| lia| cbn [cells_size csize Nat.add]; lia]].
    + apply TRZ; [exact DT3| lia| cbn [cells_size csize Nat.add]; lia].
    + apply TRZ; [exact AD3| lia| cbn [cells_size csize Nat.add]; lia].
    + exact TIR.
    + exact TOR.
    + exact RAD.
    + exact RDT.
  - exact GZ.
  - unfold ZiSyncFinP.sync14_fin.
    eapply ZiResetU.is6_fupdW; [exact SC| lia| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; lia
                                  | intros x Hx Ho; apply AGm; [unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in Hx; lia| exact Ho]|].
    unfold IS6.is6_layout, IS6.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [ZiResetU.fupdW].
    ZiResetU.fupdW_go ltac:(first [exact K8| exact K16| exact K28| exact K68]).
Qed.
