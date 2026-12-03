(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_V2_SUB0_walk.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SnapshotModelA SnapshotNoteA SnapshotMessagesA SnapshotFrameA SnapshotKeepA CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_ser_callS SnapshotPrivateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD DslRunD KitFacts.
Module W := SA_V2_SUB0_walk.
Module N := SnapshotNoteA.
Module MD := SnapshotModelA.
Module M := SnapshotMessagesA.
Local Open Scope Z_scope.
Local Opaque Z.to_nat MD.message MD.refused.
Ltac widen MU :=
  eapply munch_weaken; [|exact MU]; unfold sub_fp,SnapshotPrivateA.writes;
    intros x; cbn [outside fst snd];unfold SA_TR_SER;lia.
Section Slot.
Context {rc : runConstT}.
Lemma after F K SPE R (d : DS) st c m k slots sv m0 i kd r
    x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc :
  spctx_okSA F K SPE -> fpA F R -> MemInvAc LR HP AI F R d st m c -> sprivSA F SPE k slots sv m ->
  slots_invSA F K k -> dconstSA K d -> dinv d -> d_out_bytes d+239 < 2^63 -> frm0 fc ->
  0 <= i < 16 -> kd = h_kind (MD.object i d) -> 0 <= kd <= 64 -> kd <> 0 ->
  presFA AI F (winFSA F SPE) m0 m ->
  let val := MD.value d (h_p (MD.object i d)) (h_n (MD.object i d)) in
  (match val with
   | None => r = 1
   | Some stream => r = 0 /\ True /\
       rw_cells psegsAS m (ac_sp F+SA_TR_SER) (SA_ser_callS.serSA_cells (fnv64 (MD.accepted stream))
           (zlength (MD.accepted stream)) (MD.bit stream)) end) ->
  let line := match val with None => MD.refused i kd | Some stream => MD.message i kd stream end in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line d) st
    (M.slot_post F K SPE R k slots sv m0 i (d_out_bytes d))
    (MS (N.regs F SPE (ac_sp F) (wz W.SA_WS_R_SER) x5 x6 x7 (wz r) x11 x12 x13 x14 x15 x16 x17
       (wz W.SA_STR_TRUNC_S) (wz i) (wz (V_A F+192+24*i)) (wz W.SA_STR_EMPTY_S) x28 x29 x30 x31) FR (wz W.SA_WS_R_SER) fc None m (seg_rom psegsAS)).
Proof.
  intros SP FP MC SPR SI DC DI OB FRM IR E KR NZ PR val CASE line.
  destruct (SnapshotFrameA.frame F K SPE R d st m c k slots sv SP FP MC SPR)
    as (V & WF & REL & MI & ST & SEP & DEP & VR & RS & prime & oh & on & ot & pad & tail).
  pose proof (rw_cells_skipSA _ _ _ 3 tail) as endpad. change (rw_cells psegsAS m (ac_sp F+SA_TR_SER+20) [CB 4 pad]) in endpad.
  destruct (MD.lookup F R d st m c i MC IR) as (p & n & E' & _). rewrite <- E in E'.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
  destruct val as [stream|] eqn:VAL; unfold line; clear line.
  - destruct CASE as (-> & _ & cells).
    assert (H : 0 <= fnv64 (MD.accepted stream) < 2^64) by (unfold fnv64;apply KitFacts.fnv_fold_range;unfold fnv_basis;lia).
    assert (N' : 0 <= zlength (MD.accepted stream) <= 4194304) by (unfold MD.accepted,zlength;rewrite length_firstn;lia).
    assert (T : MD.bit stream = 0 \/ MD.bit stream = 1) by (unfold MD.bit;destruct (zlength stream <=? 4194304);auto).
    assert (whole : rw_cells psegsAS m (ac_sp F+SA_TR_SER)
             ([C8 (wz (fnv64 (MD.accepted stream)));C8 (wz (zlength (MD.accepted stream)));C4 (wz (MD.bit stream))]++[CB 4 pad])).
    { apply Stdio_pure.rw_cells_app;split;[exact cells|exact endpad]. }
    eapply (W.trSA_S4 R _ F SPE i 0 kd p n (fnv64 (MD.accepted stream)) (zlength (MD.accepted stream)) (MD.bit stream) pad c);
      try eassumption;try solve [unfold SA_TR_SER;apply RS;lia|apply RS;lia|unfold SA_TR_SER,VSIZE in *;right;lia|intros;repeat split;assumption|lia].
    + intros _. split;[exact whole|]. split;[exact H|]. split;[lia|exact T].
    + intros _ mw cellsw MU WM MIw Vw.
      destruct (SnapshotKeepA.keep F K SPE R d st m mw c k slots sv None SP MC SPR ltac:(widen MU) WM MIw Vw I) as (MCw & SPRw & PRw).
      destruct (M.success i kd stream x17 IR KR) as (FMT & ARGS & REN & CALL & LEN & BY).
      apply evtF_done.
      lazymatch type of REN with M.LN.renders ?fmt ?args ?line =>
        pose proof (M.note F K SPE R d st c mw k slots sv m0 i AddrAS.d___str__34 fmt args line W.SA_WS_NEXT
          x5 x6 x7 (wz i) (wz kd) (wz (zlength (MD.accepted stream))) (wz (MD.closed stream)) (wz (W.sfx_strSA (negb (MD.bit stream =? 0)))) x17 x28 x29 x30 x31 FR fc
          SP FP MCw SPRw (presFA_trans AI F _ _ _ _ PR PRw) DC DI OB FRM (or_introl eq_refl) FMT ARGS REN CALL LEN BY) as Ready
      end. fold (MD.closed stream). exact Ready.
  - subst r. eapply (W.trSA_S4 R _ F SPE i 1 kd p n 0 0 0 pad c);
      try eassumption;try solve [apply RS;lia|unfold SA_TR_SER;apply RS;lia|unfold SA_TR_SER,VSIZE in *;right;lia|intros BAD;lia|lia].
    + intros _. destruct (M.failed i kd x14 x15 x16 x17 IR KR) as (FMT & ARGS & REN & CALL & LEN & BY).
      apply evtF_done. lazymatch type of REN with M.LN.renders ?fmt ?args ?line =>
        eapply (M.note F K SPE R d st c m k slots sv m0 i AddrAS.d___str__33 fmt args line W.SA_WS_R_NOSER
          x5 x6 x7 (wz i) (wz kd) x14 x15 x16 x17 x28 x29 x30 x31 FR fc)
      end; first [exact SP|exact FP|exact MC|exact SPR|exact PR|exact DC|exact DI|exact OB|exact FRM|exact FMT|exact ARGS|exact REN|exact CALL|exact LEN|exact BY|right;reflexivity].
Qed.
End Slot.
