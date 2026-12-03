(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk RunConst Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzUngetcFrameA GzUngetcCellsA GzUngetcCutsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcSkipInvokeA GzSkipWalkA
  GzipUngetcNegativeA GzUngetcWalkA GzUngetcWalkSkipDoneA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module W := GzSkipWalkA.
Module I := GzipUngetcSkipInvokeA.
Section Return.
Context {rc:runConstT}.
Theorem reject Q R top lo p ch code h last gp tp j0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  let regs:=[C8 s11;C8 s10;C8 s9;C8 s8;C8 s7;C8 s6;C8 s5;C8 s4;C8 s3;C8 s2;C8 s1;C8 s0;C8 ra] in
  -1<=ch<=256 -> ch<0 \/ code=(-1) -> 0<=top<2^64 -> tp=wz RATP_A ->
  W.sk_midA 192 (ms_mem last) R top lo (W.gua_spillA j0 p (wz ch)++regs) ->
  I.pc_result p top gp (wz 0) (wz 0) code h last ->
  (forall t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
    evtF psegsAS R Q (MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz(-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (ret_pc ra) (ms_fcsr last) None (ms_mem last) (seg_rom psegsAS))) ->
  evtF psegsAS R Q last.
Proof.
  intros regs range reject width -> (cells & below & valid & geo & foot) pc finish.
  unfold I.pc_result in pc. remember (ms_mem last) as m in *;remember (ms_fcsr last) as fc in *.
  set (spill:=W.gua_spillA j0 p (wz ch)) in cells.
  pose proof (gzua_cells_take _ _ _ spill regs cells) as prefix.
  pose proof (gzua_cells_drop _ _ _ spill regs cells) as suffix.
  assert (restored:rw_cells psegsAS m (top + -192)
    (GzUngetcWalkA.gzua_frame0 (cells_bytes spill) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { apply (gzua_cells_join _ _ _ [CB 88 (cells_bytes spill)] regs);
      [exact (gzua_cells_flat _ _ _ _ prefix)|exact suffix]. }
  destruct (code=?0) eqn:zero.
  - apply Z.eqb_eq in zero;subst code. assert (neg:ch<0) by lia.
    destruct pc as (_ & rs & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & _ & ->).
    unfold W.sk_msA. eapply GzUngetcWalkSkipDoneA.gzua_skipdone with (c:=ch)(p:=p)(lo:=lo);
      [exact width|lia|exact valid|exact geo|exact foot|exact cells|intros;lia|].
    intros _. eapply GzipUngetcNegativeA.rejected;[exact width|exact valid|exact below|exact geo|exact foot|exact restored|intros _;apply finish].
  - destruct pc as (_ & _ & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fcy & physical).
    rewrite physical in Heqfc. cbn [W.sk_msA MS ms_fcsr] in Heqfc;subst fcy. rewrite physical. unfold W.sk_msA.
    eapply GzipUngetcNegativeA.rejected;[exact width|exact valid|exact below|exact geo|exact foot|exact restored|intros _;apply finish].
Qed.

Theorem buffered Q R top lo p ch h last gp j0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  let regs:=[C8 s11;C8 s10;C8 s9;C8 s8;C8 s7;C8 s6;C8 s5;C8 s4;C8 s3;C8 s2;C8 s1;C8 s0;C8 ra] in
  let spill:=W.gua_spillA j0 p (wz ch) in
  0<=ch<2^31 -> 0<=top<2^64 -> W.sk_midA 192 (ms_mem last) R top lo (spill++regs) ->
  I.pc_result p top gp (wz 0) (wz 0) 0 h last ->
  (forall link t0 t1 t2 u0 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 fr,
    rw_cells psegsAS (ms_mem last) (top + -192) (GzUngetcWalkA.gzua_frame0 (cells_bytes spill) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    rw_cells psegsAS (ms_mem last) (top + -112) [C8 (wz(p+120))] ->
    evtF psegsAS R Q (MS (mkR link (wz(top + -192)) gp (wz RATP_A) t0 t1 t2 u0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7
      (wz SHB) (wz(Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 (wz ch))
      fr (wz GZUA_MAIN) (ms_fcsr last) None (ms_mem last) (seg_rom psegsAS))) ->
  evtF psegsAS R Q last.
Proof.
  intros regs spill range width (cells & below & valid & geo & foot) pc next.
  pose proof (gzua_cells_take _ _ _ spill regs cells) as prefix.
  pose proof (gzua_cells_drop _ _ _ spill regs cells) as suffix.
  assert (saved:rw_cells psegsAS (ms_mem last) (top + -192)
    (GzUngetcWalkA.gzua_frame0 (cells_bytes spill) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { apply (gzua_cells_join _ _ _ [CB 88 (cells_bytes spill)] regs);[exact (gzua_cells_flat _ _ _ _ prefix)|exact suffix]. }
  assert (at80:cell_at spill 80=Some (C8(wz(p+120)))) by reflexivity.
  destruct (cell_at_split _ _ _ (C8(wz(p+120))) at80) as (before & after & shape & offset & _).
  rewrite shape in prefix. pose proof (gzua_cells_drop _ _ _ _ _ prefix) as remaining.
  rewrite offset in remaining. change (rw_cells psegsAS (ms_mem last) (top + -192 + 80) (C8(wz(p+120))::after)) in remaining.
  replace (top + -192 + 80) with (top + -112) in remaining by lia.
  pose proof (gzua_cells_take _ _ _ [C8(wz(p+120))] after remaining) as shadow_slot.
  unfold I.pc_result in pc;cbn [Z.eqb] in pc.
  destruct pc as (_ & rs & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & rspec & actual).
  remember (ms_mem last) as mm in *;remember (ms_fcsr last) as fcx in *;rewrite actual. unfold W.sk_msA.
  eapply GzUngetcWalkSkipDoneA.gzua_skipdone with (c:=ch)(p:=p)(lo:=lo);
    [exact width|lia|exact valid|exact geo|exact foot|exact cells| |intros;lia].
  intros _. destruct rspec as [->| ->];eapply next; eassumption.
Qed.
End Return.
