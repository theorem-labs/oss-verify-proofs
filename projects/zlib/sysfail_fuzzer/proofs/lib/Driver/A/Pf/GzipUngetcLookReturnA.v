(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk RunConst Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzUngetcFrameA GzUngetcCellsA GzUngetcCutsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcNegativeA GzUngetcWalkA GzUngetcWalkChkA GzUngetcWalkSeekA GzipUngetcReadyWalkA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcLookStatus.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA.
Section Exit.
Context {rc:runConstT}.
Lemma reject Q R top lo p ch h m low ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  -1<=ch<=256 -> GzipUngetcLookStatus.stopped ch h -> 0<p -> 0<=top<2^64 -> p+248<=top-192 ->
  mem_inv psegsAS m -> stk psegsAS m lo (top + -192) -> nrl_geoA 192 top lo -> nrl_fpA R 192 top ->
  shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA R p ->
  rw_cells psegsAS m (p+112) [C8(wz(gz_skip h))] -> rw_cells psegsAS m (p+120) [C4(wz(gz_err h))] ->
  rw_cells psegsAS m (p+76) [C4(wz(gz_again h))] -> rw_cells psegsAS m (p+40) [C4(wz(gz_size h))] ->
  -2^31<=gz_err h<2^31 -> 0<=gz_again h<=1 -> 0<=gz_size h<2^31 ->
  rw_cells psegsAS m (top + -192) (GzUngetcWalkA.gzua_frame0 low ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) ->
  (forall final b1 b2 b4 u6,munch [(top + -192,top)] m final -> wmono psegsAS m final -> mem_inv psegsAS final -> stk psegsAS final lo top ->
    evtF psegsAS R Q (MS (mkR ra (wz top) gp tp t0 t1 t2 x0 x1 (wz(-1)) b1 b2 a3 b4 a5 a6 a7
      x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 u6) fr (ret_pc ra) fc None final (seg_rom psegsAS))) ->
  evtF psegsAS R Q (MS (mkR link (wz(top + -192)) gp tp t0 t1 t2 (wz ch) (wz p) a0 a1 a2 a3 a4 a5 a6 a7
    (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz GZUA_RET_LOOK) fc None m (seg_rom psegsAS)).
Proof.
  intros range [clear stopped] ptr width apart valid below geo foot shadow block area skip err again size er ar sz saved finish.
  assert (kept:forall mx,munch [(top + -192,top)] m mx -> wmono psegsAS m mx -> gz_blkA mx p /\
    rw_cells psegsAS mx (p+76) [C4(wz(gz_again h))] /\ rw_cells psegsAS mx (p+112) [C8(wz(gz_skip h))]).
  { intros mx writes wm. split.
    - eapply gz_blkA_munch;[lia| |exact block|exact writes]. intros a hit.
      pose proof geo as (_ & _ & _ & floor & _). change (~(top + -192<=a<top) /\ True);split;[lia|exact I].
    - split;eapply rw_cells_transport;[exact again|exact writes|exact wm| |exact skip|exact writes|exact wm|];
        cbn [disjoint_from cells_size csize Nat.add];intuition lia. }
  eapply GzUngetcWalkChkA.gzua_chk with (er:=gz_err h)(w76:=gz_again h)(sz:=gz_size h)(lo:=lo);
    [exact width|exact ptr|exact er|lia|exact sz|exact valid|exact below|exact saved|exact geo|exact foot|
     left;exact apart|exact shadow|exact block|exact area|exact err|exact again|exact size| |].
  - intros _ _ _ _ mx l64 l16 b1 b2 edits writes mi st cells.
    set (spill:=[CB 64 l64;C8(wz(Z.shiftr p 3+SHB+15));CB 16 l16]).
    set (regs:=[C8 x11;C8 x10;C8 x9;C8 x8;C8 x7;C8 x6;C8 x5;C8 x4;C8 x3;C8 x2;C8 x1;C8 x0;C8 ra]).
    change (rw_cells psegsAS mx (top + -192) (spill++regs)) in cells.
    assert (flat:rw_cells psegsAS mx (top + -192) (GzUngetcWalkA.gzua_frame0 (cells_bytes spill) ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11)).
    { apply (gzua_cells_join _ _ _ [CB 88 (cells_bytes spill)] regs);
        [exact (gzua_cells_flat _ _ _ spill (gzua_cells_take _ _ _ spill regs cells))|exact (gzua_cells_drop _ _ _ spill regs cells)]. }
    eapply GzipUngetcNegativeA.rejected;[exact width|exact mi|exact st|exact geo|exact foot|exact flat|intros roof;apply finish;assumption].
  - intros resumed mx l64 l16 b1 b2 edits writes mi st cells. assert (rest:gz_skip h=0 /\ ch<0) by tauto. destruct rest as [zero neg].
    destruct (kept mx edits writes) as (blk & ag & _). rewrite clear in ag.
    eapply GzipUngetcReadyWalkA.clear_both with (lo:=lo); [exact width|exact ptr|exact mi|exact st|exact cells|exact geo|exact foot|
      left;exact apart|exact blk|exact area|exact ag|].
    intros final low2 edits2 writes2 mi2 st2 cells2 saved_addr saved_shadow.
    pose proof (munch_trans _ _ _ _ edits edits2) as all_edits. pose proof (wmono_trans _ _ _ _ writes writes2) as all_writes.
    destruct (kept final all_edits all_writes) as (blk2 & _ & sk). rewrite zero in sk.
    eapply GzUngetcWalkSeekA.gzua_seekt with (sk:=0);[exact ptr|lia|exact mi2|exact (proj1 foot)|exact blk2|exact area|exact sk| |intros;lia].
    intros _. eapply GzUngetcWalkSeekA.gzua_noseek with (c:=ch);[lia|intros;lia|].
    intros _. eapply GzipUngetcNegativeA.rejected;[exact width|exact mi2|exact st2|exact geo|exact foot|exact cells2|intros roof;apply finish;assumption].
Qed.
End Exit.
