(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiSetdictRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ZRepU ZiRepU.    
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma zsrep_agreeH : forall {hk : hook_kind} (m m' : mem) pv S z, zsrep_h hk m pv S z ->
  (forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)) -> zsrep_h hk m' pv S z.
Proof.
  intros hk m m' pv S z ZS AGS. unfold zsrep_h, zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegsUS m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 rw_cells psegsUS m' (pv + off) cs).
  { intros off cs H O1 O2. eapply ZdLawsU.rw_cells_agree; [exact H|]. intros x Hx. apply AGS. lia. }
  split; [apply T; [exact C1| lia| cbn; lia]|]. split; [apply T; [exact C2| lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia]|]. split; [apply T; [exact C4| lia| cbn; lia]|].
  split; [apply T; [exact C5| lia| cbn; lia]|]. split; [apply T; [exact C6| lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia]|]. split; [apply T; [exact C8| lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end; apply T; first [eassumption | lia | cbn; lia]|].
  exact R.
Qed.

 
Lemma zsrep_updH : forall {hk : hook_kind} (m m' : mem) pv S z z'' Wr,
  zsrep_h hk m pv S z ->
  (forall x, 0 <= x < 2^64 -> outside Wr x -> m' (wa x) = m (wa x)) ->
  (forall x, pv <= x < pv + 16 \/ pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 88 \/ pv + 104 <= x < pv + 112 -> outside Wr x) ->
  rw_cells psegsUS m' (pv + 16) [C8 (Z_to_bv 64 (zs_total_in z''))] ->
  rw_cells psegsUS m' (pv + 40) [C8 (Z_to_bv 64 (zs_total_out z''))] ->
  (exists ma, ZRepU.zmsgU (zs_msg z'') = Some ma /\ rw_cells psegsUS m' (pv + 48) [C8 (Z_to_bv 64 ma)]) ->
  rw_cells psegsUS m' (pv + 88) [C4 (Z_to_bv 64 (zs_data_type z''))] ->
  rw_cells psegsUS m' (pv + 96) [C8 (Z_to_bv 64 (zs_adler z''))] ->
  0 <= zs_total_in z'' < 2^64 -> 0 <= zs_total_out z'' < 2^64 -> 0 <= zs_adler z'' < 2^64 ->
  -2^31 <= zs_data_type z'' < 2^31 ->
  zsrep_h hk m' pv S z''.
Proof.
  intros hk m m' pv S z z'' Wr ZS AG OUT TI TO MS DTC AD R1 R2 R3 R4.
  unfold zsrep_h, zsrep_hz in ZS.
  destruct ZS as (CST & CZA & CZF & COP & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & CNI & CAI & CNO & CAO & CRS)
                  & _ & _ & _ & _ & PV0 & PV8 & PVH).
  assert (AGR : forall A n cs, rw_cells psegsUS m A cs -> Z.of_nat (cells_size cs) = n -> 0 <= A -> A + n <= 2^64 ->
                  (forall x, A <= x < A + n -> outside Wr x) -> rw_cells psegsUS m' A cs).
  { intros A n cs H En A0 A1 HO. eapply ZdLawsU.rw_cells_agree; [exact H|]. intros x Hx. apply AG; [lia| apply HO; lia]. }
  unfold zsrep_h, zsrep_hz.
  split; [eapply AGR; [exact CST| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [eapply AGR; [exact CZA| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [eapply AGR; [exact CZF| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [eapply AGR; [exact COP| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [exact TI|]. split; [exact TO|].
  split; [exact DTC|].
  split; [exact AD|]. split; [exact MS|].
  split.
  { exists ni, ai, no, ao, rs.
    split; [eapply AGR; [exact CNI| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
    split; [eapply AGR; [exact CAI| cbn; reflexivity| lia| lia| intros x Hx; cbn in Hx; apply OUT; lia]|].
    split; [eapply AGR; [exact CNO| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
    split; [eapply AGR; [exact CAO| cbn; reflexivity| lia| lia| intros x Hx; cbn in Hx; apply OUT; lia]|].
    eapply AGR; [exact CRS| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]. }
  repeat split; lia.
Qed.



Lemma srep_inf_at_updWH : forall {hk : hook_kind} (m m' : mem) L HA pv z z' s s2 S W h h' Wr,
  srep_inf_at_h hk m L HA pv z s S W h ->
  (forall x, 0 <= x < 2^64 -> outside Wr x -> m' (wa x) = m (wa x)) -> wmono psegsUS m m' ->
  (forall x, S + 168 <= x < S + 7160 -> outside Wr x) ->
  (W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> outside Wr x) ->
  zsrep_h hk m' pv S z' -> gzh_addr HA (is_head s2) h' ->
  IS6.is6_scalars m' S (ISLayout.ISP pv W) (iset_head s2 h') ->
  is_lens s2 = is_lens s -> is_work s2 = is_work s -> is_codes s2 = is_codes s -> is_window s2 = is_window s ->
  is_self_blk s2 = is_self_blk s -> is_window_blk s2 = is_window_blk s ->
  isk_ranges s2 -> isk_inv s2 S W ->
  srep_inf_at_h hk m' L HA pv z' s2 S W h'.
Proof.
  intros hk m m' L HA pv z z' s s2 S W h h' Wr SAt AG WM OA OW ZS' GZ SC2 ELN EWK ECD EWN ESB EWB RG2 IV2.
  unfold srep_inf_at_h, srep_inf_at_hz in SAt.
  destruct SAt as (ZS & _ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
  pose proof IV as (S8 & SLO & SHI & WE & WP & _).
  unfold IS6.is6_arrays, IS6.is6_lensA, IS6.is6_workA, IS6.is6_codesA, Segs6u.s6u_segs in ARR, WN.
  destruct ARR as (LN & WK & CD).
  unfold isk_apart in APt. unfold IS_SIZE, ISLayout.isl_SIZE in *.
  assert (AGA : forall x, S + 168 <= x < S + 168 + 6992 -> m' (wa x) = m (wa x)) by (intros x Hx; apply AG; [lia| apply OA; lia]).
  pose proof WRb as (WS & WW & WZ).
  unfold srep_inf_at_h, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact ZS'.
  - exact GZ.
  - exact SC2.
  - unfold IS6.is6_arrays, IS6.is6_lensA, IS6.is6_workA, IS6.is6_codesA, Segs6u.s6u_segs.
    rewrite ELN, EWK, ECD. split; [|split].
    + eapply ZdLawsU.cells_agree_in; [exact LN | exact AGA | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZdLawsU.cells_agree_in; [exact WK | exact AGA | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZdLawsU.cells_agree_in; [exact CD | exact AGA | lia | lia | lia | lia | right; cbn; lia].
  - unfold Segs6u.s6u_segs. rewrite EWN. intros WNZ. destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
    eapply ZdLawsU.cells_agree_in with (lo := W) (len := arr_len (is_window s));
      [exact (WN WNZ) | intros x Hx; apply AG; [lia| apply (OW WNZ); lia] | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (is_window s)) 0); [left; lia| right; cbn; lia].
  - exact RG2.
  - unfold isk_blocks_hz. rewrite ESB, EWB, EWN. exact BLK.
  - unfold isk_wr. rewrite EWN. split; [| split].
    + eapply wr_at_transport; [exact WS| exact WM].
    + intros WNZ. eapply wr_at_transport; [exact (WW WNZ)| exact WM].
    + eapply wr_at_transport; [exact WZ| exact WM].
  - unfold isk_apart. rewrite EWN. exact APt.
  - exact IV2.
Qed.

 
Lemma srep_inf_at_agreeH : forall {hk : hook_kind} (m m' : mem) L HA pv z s S W h,
  srep_inf_at_h hk m L HA pv z s S W h ->
  (forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)) ->
  (forall x, S <= x < S + IS_SIZE -> m' (wa x) = m (wa x)) ->
  (W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> m' (wa x) = m (wa x)) ->
  srep_inf_at_h hk m' L HA pv z s S W h.
Proof.
  intros hk m m' L HA pv z s S W h SAt AP AS AW.
  unfold srep_inf_at_h, srep_inf_at_hz in SAt.
  destruct SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
  pose proof IV as (S8 & SLO & SHI & WE & WP & _).
  unfold IS_SIZE, ISLayout.isl_SIZE in *.
  pose proof WRb as (WS & WW & WZ).
  unfold srep_inf_at_h, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact (@zsrep_agreeH hk m m' pv S z ZS AP).
  - exact GZ.
  - unfold IS6.is6_scalars, Segs6u.s6u_segs in *.
    eapply ZdLawsU.fields_agree_in; [exact SC| exact IS6.is6_layout_within| | |];
      [intros x Hx; apply AS; unfold IS6.is6_SIZE in Hx; cbn in Hx; lia| lia| unfold IS6.is6_SIZE; cbn; lia].
  - eapply ZiSetdictRep.is6_arrays_agree; [exact ARR| intros x Hx; apply AS; lia| lia| lia].
  - intros WNZ. destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
    eapply ZiSetdictRep.win_agree; [exact (WN WNZ)| exact (AW WNZ)| lia| lia].
  - exact RG.
  - exact BLK.
  - unfold isk_wr. split; [| split].
    + eapply ZdLawsU.wr_at_agree; [exact WS| intros x Hx; apply AS; unfold IS_SIZE, ISLayout.isl_SIZE in *; lia].
    + intros WNZ. eapply ZdLawsU.wr_at_agree; [exact (WW WNZ)| exact (AW WNZ)].
    + eapply ZdLawsU.wr_at_agree; [exact WZ| exact AP].
  - exact APt.
  - exact IV.
Qed.
