(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtHalts14U —                      NEW.  The round trip's UBSan halts row at 1.4 (exits [0; 2]), the UBSan
    twin of                +                , with no premise:
    - [rtu_halts_of_RT14]: RtExitU02M.rtu_halts_core_of_model02 (RtWireU's machine half) with RtWireTopU.rt_whole_fo
      (S2), from RT_MODEL at 1.4 (RtWireHarn.RT_MODEL_txt), the driver's open premise (RtWireTopU.LC_RT_prop) and
      the UBSan driver main at every fuel ([ZTOPU]);
    - [ztopuI]: ZTOPU, from RtTopUProof.ztopu_of_instance (W5U/UR/Drv_rt_closed's main) and m3 at the instance
      ([m3_instU]: RtM3UInstD.m3u_inst_stmt_d with RtM3UInstC's three callee contracts and the settings decode);
    - [halts_ubsan_row14_p] / [halts_ubsan_row14_exits02_p]: the graded row's form, with RT_MODEL from
      RtModel14.rt_model14 and the open premise from the four launch clauses (RtLaunchRA.LC_RT_of_clauses) that
      RtHalts14C.lc4 reads off lps's Run.valid_image (image-free, reused).
    RtWireMain's three small lemmas (BUD2_ok, NLIVE2_ok, FOKr_mono) are restated here (RtWireMain names the plain
    image). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.MSafeFORt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtHeapInst2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtWireU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtWireTopU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtWireHarn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtWireHarnB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtExitU02M.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtMainUStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtModel14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtLaunchRA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtHalts14C.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtGlueFuel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtCuSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtStkInstU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtTopUStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtTopUProof.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtM3UInstD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtM3UInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.UU_rt_settings_decode_pf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  ubsan_halts.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.
Import ListNotations.
Local Open Scope Z_scope.


(** RtWireMain's three lemmas (image-free) *)
Lemma BUD2_okU : 2 ^ 31 <= RtHeapInst2.BUD2. Proof. unfold RtHeapInst2.BUD2. lia. Qed.
Lemma NLIVE2_okU : 18 <= RtHeapInst2.NLIVE2. Proof. unfold RtHeapInst2.NLIVE2. lia. Qed.
Lemma FOKr_monoU : forall F f1 f2 d, (f1 <= f2)%nat -> Ubsan.ZL2W.RtWireHarn.FOKr F f1 d -> Ubsan.ZL2W.RtWireHarn.FOKr F
  f2 d.
Proof.
  intros F f1 f2 d Hle H ino. destruct (H ino) as [tr E]. exists tr.
  apply (RtGlueFuel.rtl_entry_more _ _ f1); [lia| exact E].
Qed.

Section Row.
(** RtWireU's one premise, word for word *)
Hypothesis ZTOPU : forall (CE : Ceiling) (RN : RunRnd) (fuel : nat),
  @RtMainUStmt.rmain_stmtU CE RN (UbsanAgrees.ZL2W.RtWireU.rtu_run (CE__ := CE) fuel).

(** THE WIRING at 1.4 and the list: RT_MODEL (its text), the open premise and ZTOPU give the UBSan image's halting
    with status 0 or 2 *)
Theorem rtu_halts_of_RT14 : Ubsan.ZL2W.RtWireHarn.RT_MODEL_txt -> UbsanAgrees.ZL2W.RtWireTopU.LC_RT_prop ->
  forall S : list word, In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S ->
  halts_core forced_only_cfg ShippedBudgets.lim_source S
    (mkImage ubsan_halts.ZL2W.RtImageU.rtu_psegs Tgt_compress_roundtrip_full_fuzzer_ubsan.M.init_pc
       Tgt_compress_roundtrip_full_fuzzer_ubsan.M.phdrs).
Proof using ZTOPU.
  intros HRTM HLC S H0 H2. apply (UbsanAgrees.ZL2W.RtExitU02M.rtu_halts_core_of_model02 ZTOPU S H0 H2). intros en inp
    Hve Hvi.
  destruct (UbsanAgrees.ZL2W.RtWireTopU.rt_whole_fo RtHeapInst2.BUD2 RtHeapInst2.NLIVE2 BUD2_okU NLIVE2_okU (fun CE =>
    @RtHeapInst2.rt_heap2 CE) Ubsan.ZL2W.RtWireHarn.FOKr
              (fun CE F fuel Y d A1 A2 A3 A4 A5 => @Ubsan.ZL2W.RtWireHarnB.HFZ_rt CE RtHeapInst2.BUD2 RtHeapInst2.NLIVE2
                (@RtHeapInst2.rt_heap2 CE) F fuel Y d A1 A2 A3 A4 A5)
              (Ubsan.ZL2W.RtWireHarn.HRT_of_RT HRTM) FOKr_monoU HLC ShippedBudgets.lim_source en inp
                UbsanAgrees.ZL2W.RtWireTopU.lim2_source_ok Hve Hvi)
    as [fuel Hw].
  exists fuel. apply etwf_fo_leaves. exact (Hw _ _ (conj eq_refl eq_refl)).
Qed.
End Row.

(** m3 at the instance (RtM3UInstD with RtM3UInstC's callee contracts and the settings decode) *)
Lemma m3_instU : forall (CE : Ceiling) (RN : RunRnd),
  @UbsanAgrees.ZL2W.RtTopUStmt.m3u_inst_stmt CE RN RtCuSpec.cu_spec RtCuSpec.u2win_spec
    UbsanAgrees.ZL2W.RtStkInstU.cstk_instU UbsanAgrees.ZL2W.RtStkInstU.hstk_instU
    UbsanAgrees.ZL2W.RtStkInstU.fcstk_instU.
Proof.
  intros CE RN. eapply UbsanAgrees.ZL2W.RtM3UInstD.m3u_inst_stmt_d;
    first [ exact UbsanAgrees.ZL2W.RtM3UInstC.bound_zU | exact UbsanAgrees.ZL2W.RtM3UInstC.compress2_zU | exact
      UbsanAgrees.ZL2W.RtM3UInstC.uncompress2_zU
          | exact UU_rt_settings_decode_pf.rtu_settings_decode_proof_h ].
Qed.

(** ZTOPU from the UBSan driver chain and the instance *)
Theorem ztopuI : forall (CE : Ceiling) (RN : RunRnd) (fuel : nat),
  @RtMainUStmt.rmain_stmtU CE RN (UbsanAgrees.ZL2W.RtWireU.rtu_run (CE__ := CE) fuel).
Proof.
  intros CE RN fuel. pose proof (UbsanAgrees.ZL2W.RtTopUProof.ztopu_of_instance m3_instU CE RN fuel) as H. exact H.
Qed.

(** the image as the graded row's text names it *)
Definition row_imgU : Image :=
  mkImage Tgt_compress_roundtrip_full_fuzzer_ubsan.M.loaded_segments
    Tgt_compress_roundtrip_full_fuzzer_ubsan.M.init_pc Tgt_compress_roundtrip_full_fuzzer_ubsan.M.phdrs.

(** the open premise from the four launch clauses (RtLaunchRA, at RtWireTop's text; RtWireTopU's is its twin) *)
Lemma lc_rtU : UbsanAgrees.ZL2W.RtWireTopU.LC_RT_prop.
Proof.
  destruct Ubsan.ZL2W.RtHalts14C.lc4 as (H1 & H2 & H3 & H4).
  pose proof (Ubsan.ZL2W.RtLaunchRA.LC_RT_of_clauses H1 H2 H3 H4) as H. exact H.
Qed.

(** the graded row at a list holding 0 and 2, with no premise *)
Theorem halts_ubsan_row14_p :
  forall S : list word, In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S ->
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source S row_imgU.
Proof.
  intros S H0 H2. apply halts_allowed_T_scfg_budgets_of_core.
  exact (rtu_halts_of_RT14 ztopuI Ubsan.ZL2W.RtModel14.rt_model14 lc_rtU S H0 H2).
Qed.

(** the graded row's exit list [0; 2], with no premise *)
Theorem halts_ubsan_row14_exits02_p :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source [Z_to_bv 64 0; Z_to_bv 64 2] row_imgU.
Proof. apply halts_ubsan_row14_p; [left; reflexivity| right; left; reflexivity]. Qed.
