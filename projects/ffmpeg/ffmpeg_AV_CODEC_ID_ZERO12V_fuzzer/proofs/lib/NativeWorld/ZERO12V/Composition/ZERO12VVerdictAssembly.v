(* SPDX-License-Identifier: MIT *)
(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Composition/Aura2VerdictAssembly.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
(* Layer D (composition).  ZERO12V-SKEL5 SCRATCH (runs/zero12v-skel5, job zero12v-skel5, B109 link 5, 2026-11-28; PLAYBOOK
   rule 9: built in a scratch root, unreviewed, not a checked result).
   ZERO12VVerdictAssembly: ZERO12V's top theorem over exactly 43 closed verdict statements, one per certificate.
   For a data module D : Z12Data (ZERO12VVerdictDefs), the functor ZERO12VAssembly D binds every premise of
   ZERO12VZeroedSkel.zero12v_top_all to D's named constants and the concrete stop lists XS_E / XS_B / XS_0:
     - the head lists HS (positive), HT (tail), HQ (small) and HZ i (zeroed) are DEFINED from D's head constants, so the
       three head-list equalities and HZ's shape hold by reflexivity;
     - every KLR bound is discharged by computation (D's K constants are manifest numerals in Z12Data);
     - every walk verdict and its side condition form one hypothesis V_<name> := v_<shape> ... (ZERO12VVerdictDefs).
   zero12v_top_of_verdicts : V_POS_FIRST -> ... -> V_ZB32 -> plain_halts /\ exact per-call statement, and nothing else
   (Print Assumptions inside the functor lists only D's parameters and the root's usual axioms).
   Native-first (PLAYBOOK stage 11): no V_ is proved; each is accepted natively (runs/zero12v-skel4 logs) with its kernel
   verdict pending; the queue is runs/zero12v-skel5/VERDICT-QUEUE.md. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YM05 YK14 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvUDefs DrvWDefs DrvPDefs DrvJ2Defs DrvJ2LDefs DrvJCDefs DrvJCGDefs DrvLRDefs DrvBDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VNetStart.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import ZERO12VTop ZERO12VClasses ZERO12VOpenCond ZERO12VSkel ZERO12VShortSkel.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import ZERO12VFullSkel ZERO12VZeroedDefs ZERO12VZeroedSkel ZERO12VVerdictDefs.
Import ListNotations. Open Scope Z_scope.

Section ZERO12VAssembly.
(* zero12v-pipe4: section over the data record (was Module ZERO12VAssembly (D : Z12Data)). *)
Variable D : Z12Data.

(** Heads, defined from the data constants. *)
Definition HS_POS : list walk_head := [(D.(POS_P0), POS_K0, D.(POS_G0)); (D.(POS_P1), POS_K1, D.(POS_G1)); (D.(POS_P2), POS_K2, D.(POS_G2))].
Definition HS_TAIL : list walk_head := [(D.(TAIL_P0), TAIL_K0, D.(TAIL_G0)); (D.(TAIL_P1), TAIL_K1, D.(TAIL_G1)); (D.(TAIL_P2), TAIL_K2, D.(TAIL_G2))].
Definition HS_SMALL : list walk_head := [(D.(SM_Q), SM_KQ, D.(SM_GQ))].
Definition HZ (i : nat) : list walk_head :=
  match i with
  | O => [(D.(ZP00), ZK_0, D.(ZG00)); (D.(ZP01), ZK_1, D.(ZG01)); (D.(ZP02), ZK_2, D.(ZG02))]
  | 1%nat => [(D.(ZP10), ZK_0, D.(ZG10)); (D.(ZP11), ZK_1, D.(ZG11)); (D.(ZP12), ZK_2, D.(ZG12))]
  | 2%nat => [(D.(ZP20), ZK_0, D.(ZG20)); (D.(ZP21), ZK_1, D.(ZG21)); (D.(ZP22), ZK_2, D.(ZG22))]
  | _ => [(D.(ZP30), ZK_0, D.(ZG30)); (D.(ZP31), ZK_1, D.(ZG31)); (D.(ZP32), ZK_2, D.(ZG32))]
  end.
Definition ZF (i : nat) : certC := match i with O => D.(ZF0) | 1%nat => D.(ZF1) | 2%nat => D.(ZF2) | _ => D.(ZF3) end.
Definition ZL (i : nat) : certC := match i with O => D.(ZL0) | 1%nat => D.(ZL1) | 2%nat => D.(ZL2) | _ => D.(ZL3) end.
Definition ZB (i j : nat) : certC :=
  match i, j with
  | O, O => D.(ZB00) | O, 1%nat => D.(ZB01) | O, _ => D.(ZB02)
  | 1%nat, O => D.(ZB10) | 1%nat, 1%nat => D.(ZB11) | 1%nat, _ => D.(ZB12)
  | 2%nat, O => D.(ZB20) | 2%nat, 1%nat => D.(ZB21) | 2%nat, _ => D.(ZB22)
  | _, O => D.(ZB30) | _, 1%nat => D.(ZB31) | _, _ => D.(ZB32)
  end.

(** The 43 verdict statements (one per certificate). *)
Definition V_POS_FIRST := v_entry XS_E HS_POS D.(POS_FIRST) (first_startA 1025 268435449 z12_pos_cs).
Definition V_POS_LATER := v_entry XS_E HS_POS D.(POS_LATER) (later_startA 1025 268435449 z12_pos_cs).
Definition V_HL0 := v_held XS_B D.(HL0_NEST) D.(POS_P0) POS_K0 D.(POS_G0).
Definition V_HL1 := v_held XS_B D.(HL1_NEST) D.(POS_P1) POS_K1 D.(POS_G1).
Definition V_HL2 := v_held XS_B D.(HL2_NEST) D.(POS_P2) POS_K2 D.(POS_G2).
Definition V_SM_FIRST := v_short_entry XS_E HS_SMALL D.(SM_FIRST) (first_startA 0 1024 z12_small_cs).
Definition V_SM_LATER := v_short_entry XS_E HS_SMALL D.(SM_LATER) (later_startA 0 1024 z12_small_cs).
Definition V_SM_BODY := v_short_body XS_B D.(SM_BODY) D.(SM_Q) SM_KQ D.(SM_GQ).
Definition V_EM_FIRST := v_empty XS_0 D.(EM_FIRST) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.v_first0.
Definition V_EM_LATER := v_empty XS_0 D.(EM_LATER) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.v_later0.
Definition V_DIMS_FIRST := v_entry XS_E [] D.(DIMS_FIRST) (first_startA 1025 268435449 z12_dims_cs).
Definition V_DIMS_LATER := v_entry XS_E [] D.(DIMS_LATER) (later_startA 1025 268435449 z12_dims_cs).
Definition V_DIMST_FIRST := v_entry XS_E [] D.(DIMST_FIRST) (first_startA z12_tail_lo z12_tail_hi z12_dims_cs).
Definition V_DIMST_LATER := v_entry XS_E [] D.(DIMST_LATER) (later_startA z12_tail_lo z12_tail_hi z12_dims_cs).
Definition V_BPCS_FIRST := v_entry XS_E [] D.(BPCS_FIRST) (first_startA 1025 268435449 z12_bpcs_cs).
Definition V_BPCS_LATER := v_entry XS_E [] D.(BPCS_LATER) (later_startA 1025 268435449 z12_bpcs_cs).
Definition V_BPCST_FIRST := v_entry XS_E [] D.(BPCST_FIRST) (first_startA z12_tail_lo z12_tail_hi z12_bpcs_cs).
Definition V_BPCST_LATER := v_entry XS_E [] D.(BPCST_LATER) (later_startA z12_tail_lo z12_tail_hi z12_bpcs_cs).
Definition V_TAIL_FIRST := v_entry XS_E HS_TAIL D.(TAIL_FIRST) (first_startA z12_tail_lo z12_tail_hi z12_pos_cs).
Definition V_TAIL_LATER := v_entry XS_E HS_TAIL D.(TAIL_LATER) (later_startA z12_tail_lo z12_tail_hi z12_pos_cs).
Definition V_HT0 := v_held XS_B D.(HT0_NEST) D.(TAIL_P0) TAIL_K0 D.(TAIL_G0).
Definition V_HT1 := v_held XS_B D.(HT1_NEST) D.(TAIL_P1) TAIL_K1 D.(TAIL_G1).
Definition V_HT2 := v_held XS_B D.(HT2_NEST) D.(TAIL_P2) TAIL_K2 D.(TAIL_G2).
Definition V_ZF (i : nat) := v_entry XS_E (HZ i) (ZF i) (first_startA z12_zw_lo z12_zw_hi (z12_zero_conds i)).
Definition V_ZL (i : nat) := v_entry XS_E (HZ i) (ZL i) (later_startA z12_zw_lo z12_zw_hi (z12_zero_conds i)).
Definition V_ZF0 := V_ZF 0%nat. Definition V_ZF1 := V_ZF 1%nat. Definition V_ZF2 := V_ZF 2%nat. Definition V_ZF3 := V_ZF 3%nat.
Definition V_ZL0 := V_ZL 0%nat. Definition V_ZL1 := V_ZL 1%nat. Definition V_ZL2 := V_ZL 2%nat. Definition V_ZL3 := V_ZL 3%nat.
Definition V_ZB00 := v_held XS_B D.(ZB00) D.(ZP00) ZK_0 D.(ZG00).
Definition V_ZB01 := v_held XS_B D.(ZB01) D.(ZP01) ZK_1 D.(ZG01).
Definition V_ZB02 := v_held XS_B D.(ZB02) D.(ZP02) ZK_2 D.(ZG02).
Definition V_ZB10 := v_held XS_B D.(ZB10) D.(ZP10) ZK_0 D.(ZG10).
Definition V_ZB11 := v_held XS_B D.(ZB11) D.(ZP11) ZK_1 D.(ZG11).
Definition V_ZB12 := v_held XS_B D.(ZB12) D.(ZP12) ZK_2 D.(ZG12).
Definition V_ZB20 := v_held XS_B D.(ZB20) D.(ZP20) ZK_0 D.(ZG20).
Definition V_ZB21 := v_held XS_B D.(ZB21) D.(ZP21) ZK_1 D.(ZG21).
Definition V_ZB22 := v_held XS_B D.(ZB22) D.(ZP22) ZK_2 D.(ZG22).
Definition V_ZB30 := v_held XS_B D.(ZB30) D.(ZP30) ZK_0 D.(ZG30).
Definition V_ZB31 := v_held XS_B D.(ZB31) D.(ZP31) ZK_1 D.(ZG31).
Definition V_ZB32 := v_held XS_B D.(ZB32) D.(ZP32) ZK_2 D.(ZG32).

(** KLR bounds: computation on the manifest head bounds. *)
Lemma klr_ok : forall k, Nat.leb KLR k = true -> (KLR <= k)%nat.
Proof. intros k H. apply Nat.leb_le. exact H. Qed.
Lemma klr_pos : (KLR <= POS_K0)%nat /\ (KLR <= POS_K1)%nat /\ (KLR <= POS_K2)%nat.
Proof. split; [|split]; apply klr_ok; vm_compute; reflexivity. Qed.
Lemma klr_tail : (KLR <= TAIL_K0)%nat /\ (KLR <= TAIL_K1)%nat /\ (KLR <= TAIL_K2)%nat.
Proof. split; [|split]; apply klr_ok; vm_compute; reflexivity. Qed.
Lemma klr_small : (KLR <= SM_KQ)%nat.
Proof. apply klr_ok; vm_compute; reflexivity. Qed.
Lemma klr_zero : (KLR <= ZK_0)%nat /\ (KLR <= ZK_1)%nat /\ (KLR <= ZK_2)%nat.
Proof. split; [|split]; apply klr_ok; vm_compute; reflexivity. Qed.

(** The zeroed premises of zero12v_top_all from the twenty zeroed verdicts. *)
Section Zeroed.
Hypotheses (F0 : V_ZF0) (F1 : V_ZF1) (F2 : V_ZF2) (F3 : V_ZF3) (L0 : V_ZL0) (L1 : V_ZL1) (L2 : V_ZL2) (L3 : V_ZL3).
Hypotheses (B00 : V_ZB00) (B01 : V_ZB01) (B02 : V_ZB02) (B10 : V_ZB10) (B11 : V_ZB11) (B12 : V_ZB12)
  (B20 : V_ZB20) (B21 : V_ZB21) (B22 : V_ZB22) (B30 : V_ZB30) (B31 : V_ZB31) (B32 : V_ZB32).

Lemma zf_all : forall i, (i < 4)%nat -> V_ZF i.
Proof. intros i Hi. destruct i as [|[|[|[|i]]]]; [exact F0|exact F1|exact F2|exact F3|exfalso; clear - Hi; lia]. Qed.
Lemma zl_all : forall i, (i < 4)%nat -> V_ZL i.
Proof. intros i Hi. destruct i as [|[|[|[|i]]]]; [exact L0|exact L1|exact L2|exact L3|exfalso; clear - Hi; lia]. Qed.
(* the body verdict and the KLR bound of every head of every branch *)
Lemma zb_all : forall i j P k g, (i < 4)%nat -> nth_error (HZ i) j = Some (P, k, g) ->
  v_held XS_B (ZB i j) P k g /\ (KLR <= k)%nat.
Proof.
intros i j P k g Hi H. destruct klr_zero as [K0 [K1 K2]].
destruct i as [|[|[|[|i]]]]; [| | | |exfalso; clear - Hi; lia];
  (destruct j as [|[|[|j]]]; cbn [HZ nth_error] in H; [| | |destruct j; discriminate H]; injection H as <- <- <-);
  split; first [exact B00|exact B01|exact B02|exact B10|exact B11|exact B12|exact B20|exact B21|exact B22
               |exact B30|exact B31|exact B32|exact K0|exact K1|exact K2].
Qed.
End Zeroed.

(** The top theorem over the 43 verdict statements. *)
Theorem zero12v_top_of_verdicts :
  V_POS_FIRST -> V_POS_LATER -> V_HL0 -> V_HL1 -> V_HL2 ->
  V_SM_FIRST -> V_SM_LATER -> V_SM_BODY ->
  V_EM_FIRST -> V_EM_LATER ->
  V_DIMS_FIRST -> V_DIMS_LATER -> V_DIMST_FIRST -> V_DIMST_LATER ->
  V_BPCS_FIRST -> V_BPCS_LATER -> V_BPCST_FIRST -> V_BPCST_LATER ->
  V_TAIL_FIRST -> V_TAIL_LATER -> V_HT0 -> V_HT1 -> V_HT2 ->
  V_ZF0 -> V_ZF1 -> V_ZF2 -> V_ZF3 -> V_ZL0 -> V_ZL1 -> V_ZL2 -> V_ZL3 ->
  V_ZB00 -> V_ZB01 -> V_ZB02 -> V_ZB10 -> V_ZB11 -> V_ZB12 ->
  V_ZB20 -> V_ZB21 -> V_ZB22 -> V_ZB30 -> V_ZB31 -> V_ZB32 ->
  Statements.plain_halts /\
  (forall image : NativeRunImage, @zero12v_contract_exact_on image RIa BdA (fun _ => True)).
Proof.
intros [VF SF] [VL SL] [V0 S0] [V1 S1] [V2 S2] [WF TF] [WL TL] [WB TB] [EF ZF_] [EL ZL_]
  [DF SDF] [DL SDL] [DTF SDTF] [DTL SDTL] [BF SBF] [BL SBL] [BTF SBTF] [BTL SBTL]
  [OF SOF] [OL SOL] [O0 SO0] [O1 SO1] [O2 SO2]
  F0 F1 F2 F3 L0 L1 L2 L3 B00 B01 B02 B10 B11 B12 B20 B21 B22 B30 B31 B32.
pose proof (zf_all F0 F1 F2 F3) as ZFA. pose proof (zl_all L0 L1 L2 L3) as ZLA.
pose proof (zb_all B00 B01 B02 B10 B11 B12 B20 B21 B22 B30 B31 B32) as ZBA.
exact (zero12v_top_all XS_E XS_B HS_POS D.(POS_FIRST) D.(POS_LATER) D.(POS_P0) D.(POS_P1) D.(POS_P2) POS_K0 POS_K1 POS_K2
  D.(POS_G0) D.(POS_G1) D.(POS_G2) D.(HL0_NEST) D.(HL1_NEST) D.(HL2_NEST)
  XS_E XS_B D.(SM_FIRST) D.(SM_LATER) D.(SM_BODY) D.(SM_Q) SM_KQ D.(SM_GQ) HS_SMALL XS_0 D.(EM_FIRST) D.(EM_LATER)
  XS_E XS_E D.(DIMS_FIRST) D.(DIMS_LATER) D.(DIMST_FIRST) D.(DIMST_LATER) XS_E XS_E D.(BPCS_FIRST) D.(BPCS_LATER) D.(BPCST_FIRST) D.(BPCST_LATER)
  XS_E XS_B HS_TAIL D.(TAIL_FIRST) D.(TAIL_LATER) D.(TAIL_P0) D.(TAIL_P1) D.(TAIL_P2) TAIL_K0 TAIL_K1 TAIL_K2
  D.(TAIL_G0) D.(TAIL_G1) D.(TAIL_G2) D.(HT0_NEST) D.(HT1_NEST) D.(HT2_NEST)
  XS_E XS_B HZ ZF ZL ZB
  eq_refl klr_pos VF VL V0 V1 V2 SF SL S0 S1 S2
  eq_refl klr_small WF WL WB TF TL TB EF EL ZF_ ZL_
  DF DL DTF DTL SDF SDL SDTF SDTL BF BL BTF BTL SBF SBL SBTF SBTL
  eq_refl klr_tail OF OL O0 O1 O2 SOF SOL SO0 SO1 SO2
  (fun i Hi => proj1 (ZFA i Hi)) (fun i Hi => proj1 (ZLA i Hi))
  (fun i j P k g Hi H => proj1 (proj1 (ZBA i j P k g Hi H)))
  (fun i Hi => proj2 (ZFA i Hi)) (fun i Hi => proj2 (ZLA i Hi))
  (fun i j P k g Hi H => proj2 (proj1 (ZBA i j P k g Hi H)))
  (fun i j P k g Hi H => proj2 (ZBA i j P k g Hi H))).
Qed.

End ZERO12VAssembly.
Print Assumptions zero12v_top_of_verdicts.
