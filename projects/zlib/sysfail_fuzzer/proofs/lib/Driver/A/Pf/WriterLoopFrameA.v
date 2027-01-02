(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Cells Mem Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzWritePfA GzWritePf2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
Import ListNotations. Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section LoopFrame.
  Variables (p put:Z) (j:list byte) (v8 v16 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
  Definition loop_frame := GzWritePf2A.gzw_frameC j v8 v16 (wz SHB) (wz put) (wz (p+40)) (wz (shadow_of p+5))
                            ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
  Lemma slices m sp :
    rw_cells psegsAS m (sp-160) loop_frame ->
    rw_cells psegsAS m (sp-136) [c8 SHB] /\ rw_cells psegsAS m (sp-128) [c8 put] /\
    rw_cells psegsAS m (sp-120) [c8 (p+40)] /\ rw_cells psegsAS m (sp-112) [c8 (shadow_of p+5)].
  Proof.
    intro H. split;[|split;[|split]].
    all: match goal with |- rw_cells _ ?mm (?spz-?off) ?cs =>
      let ii := eval compute in (Z.to_nat ((160-off)/8)) in
      pose proof (GzqRepCellsP.rw_cells_slice psegsAS mm (spz-160) loop_frame ii 1 H) as S;
      change (rw_cells psegsAS mm (spz-160+(160-off)) cs) in S; replace (spz-160+(160-off)) with (spz-off) in S by lia;exact S end.
  Qed.

  Lemma epilogue m a : rw_cells psegsAS m a loop_frame ->
    exists scratch,rw_cells psegsAS m a (GzWritePfA.gzw_frame0 scratch ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  Proof.
    intros H. set (pre:=[CB 8 j;C8 v8;C8 v16;c8 SHB;c8 put;c8 (p+40);c8 (shadow_of p+5)]).
    exists (cells_bytes pre). destruct H as ((WF & BY) & WR). split;[split|].
    - cbn [GzWritePfA.gzw_frame0 cells_wf cell_wf]. unfold loop_frame,GzWritePf2A.gzw_frameC in WF.
      cbn [cells_wf cell_wf] in WF. split;[|tauto].
      change (length (cells_bytes pre)=cells_size pre). apply cells_bytes_length.
      unfold pre. cbn [cells_wf cell_wf c8]. tauto.
    - set (tail:=[C8 s11;C8 s10;C8 s9;C8 s8;C8 s7;C8 s6;C8 s5;C8 s4;C8 s3;C8 s2;C8 s1;C8 s0;C8 ra]).
      change (bytes_at psegsAS m a (cells_bytes pre ++ cells_bytes tail)).
      change (bytes_at psegsAS m a (cells_bytes (pre++tail))) in BY.
      rewrite cells_bytes_app in BY. exact BY.
    - exact WR.
  Qed.
End LoopFrame.
