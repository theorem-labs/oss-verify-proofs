(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_ser_callS SA_V6_SUB6_walk SnapshotFrameA SnapshotKeepA SnapshotReturnA SnapshotNoteA ObjectModelA ObjectRenderA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
Import ListNotations.
Local Open Scope Z_scope.
Module O := SA_V6_SUB6_walk.
Module B := ObjectModelA.
Module D := B.MD.
Module N := ObjectRenderA.N.
Module S := SnapshotNoteA.
Module T := B.T.
Local Opaque Z.to_nat.
Definition count_word s : Z.of_N (B.count s)=zlength (D.accepted s).
Proof. unfold B.count,zlength;lia. Qed.
Definition trunc_word s : negb (D.bit s=?0)=D.truncated s.
Proof. unfold D.truncated,D.bit;destruct (zlength s<=?4194304);reflexivity. Qed.
Lemma match_count stream wn : 0<=wn -> (Z.to_N wn =? B.count stream)%N = (zlength (D.accepted stream)=?wn).
Proof.
  intros. pose proof (count_word stream).
  destruct (N.eqb_spec (Z.to_N wn) (B.count stream)), (Z.eqb_spec (zlength (D.accepted stream)) wn);try reflexivity;lia.
Qed.
Section Return.
Context {rc:runConstT}.
Lemma after F K SPE R d st c m k slots sv m0 i kw wh b2 b3 b4 b5 r val
    x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc :
  spctx_okSA F K SPE -> fpA F R -> MemInvAc LR HP AI F R d st m c -> sprivSA F SPE k slots sv m -> presFA AI F (winFSA F SPE) m0 m ->
  dconstSA K d -> d_out_bytes d+239<2^63 -> d_n_fail d+2<2^63 -> frm0 fc ->
  0<=i<256 -> 0<=kw<256 -> 0<=wh<2^64 -> 0<=b2<256 -> 0<=b3<256 -> 0<=b4<256 -> 0<=b5<256 ->
  rw_cells psegsAS m (ac_sp F+8) [C8 (wz wh);C8 (wz kw)] ->
  rw_cells psegsAS m (ac_sp F+24) [C8 (wz (256*b3));C8 (wz b2)] -> rw_cells psegsAS m (ac_sp F+56) [C8 (wz i)] ->
  (match val with None=>r=1 | Some stream=>r=0 /\ rw_cells psegsAS m (ac_sp F+SA_TR_SER)
    (SA_ser_callS.serSA_cells (fnv64 (D.accepted stream)) (zlength (D.accepted stream)) (D.bit stream)) end) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (B.result d i kw (b2+256*b3+65536*b4+16777216*b5) wh val) st (N.post F K SPE R k slots sv m0)
    (MS (S.regs F SPE (ac_sp F) (wz O.SA_WO_R_SER) x5 x6 x7 (wz r) x11 x12 x13 x14 x15 x16 x17
      (wz kw) (wz (256*b5)) (wz 1) (wz b4) x28 x29 x30 x31) FR (wz O.SA_WO_R_SER) fc None m (seg_rom psegsAS)).
Proof.
  intros SP FP MC PRIV PR DC OB NF FRM I K' H B2 B3 B4 B5 Z8 Z24 Z56 CASE.
  destruct (SnapshotFrameA.frame F K SPE R d st m c k slots sv SP FP MC PRIV)
    as (V & WF & REL & MI & ST & SEP & DEP & VR & RS & prime & a & b & t & pad & endwords).
  pose proof (rw_cells_skipSA _ _ _ 3 endwords) as lastword.
  change (rw_cells psegsAS m (ac_sp F+SA_TR_SER+20) [CB 4 pad]) in lastword.
  set (wn:=b2+256*b3+65536*b4+16777216*b5) in *.
  assert (WN:0<=wn<2^32) by (unfold wn;lia).
  assert (stack_rng:rng R (ac_sp F) 408) by (replace (ac_sp F) with (ac_sp F+0) by lia;apply RS;lia).
  assert (low_rng:rng R (ac_sp F-16) 16) by (replace (ac_sp F-16) with (ac_sp F+(-16)) by lia;apply RS;lia).
  destruct val as [stream|];cbn [B.result].
  - destruct CASE as (-> & cells).
    pose proof (count_word stream) as COUNT. pose proof (trunc_word stream) as TR.
    assert (HR : 0<=fnv64 (D.accepted stream)<2^64) by (unfold fnv64;apply KitFacts.fnv_fold_range;unfold fnv_basis;lia).
    assert (CR : 0<=D.closed stream<2^64) by (unfold D.closed,T.W.ser_hSA;apply Z.mod_pos_bound;lia).
    assert (NR : 0<=zlength (D.accepted stream)<=4194304) by (unfold D.accepted,zlength;rewrite length_firstn;lia).
    assert (TRB : D.bit stream=0 \/ D.bit stream=1) by (unfold D.bit;destruct (zlength stream<=?4194304);auto).
    assert (whole : rw_cells psegsAS m (ac_sp F+SA_TR_SER)
      ([C8 (wz (fnv64 (D.accepted stream)));C8 (wz (zlength (D.accepted stream)));C4 (wz (D.bit stream))]++[CB 4 pad])).
    { apply Stdio_pure.rw_cells_app;split;[exact cells|exact lastword]. }
    unfold B.test;rewrite match_count by lia.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix. eapply (O.trSA_O3 R _ F SPE (ac_lo F) 0 i kw wh b2 b3 b4 b5 (fnv64 (D.accepted stream))
      (zlength (D.accepted stream)) (D.bit stream) c m FR fc pad); try eassumption;try solve [right;lia|lia].
    + intros _. split;[exact whole|]. split;[exact HR|]. split;[lia|exact TRB].
    + intros _ NE mw _ stack MU WM MIw Vw STw.
      destruct (SnapshotKeepA.keep F K SPE R d st m mw c k slots sv None SP MC PRIV ltac:(SnapshotReturnA.widen MU) WM MIw Vw Logic.I)
        as (MCw & SPRw & PRw). fold wn in NE |- *. rewrite (proj2 (Z.eqb_neq _ _) NE);cbn [andb].
      apply evtF_done. change (T.W.ser_hSA (fnv64 (D.accepted stream)) (D.bit stream)) with (D.closed stream) in stack |- *;rewrite TR in stack. rewrite <- COUNT.
      eapply (ObjectRenderA.full F K SPE R d st c mw k slots sv m0 i kw wn wh (B.count stream) (D.closed stream) (D.truncated stream) false O.SA_WO_R_LINEF);
        first [eassumption|eapply presFA_trans;[exact PR|exact PRw]|left;auto|lia].
    + intros _ EQ mw _ stack MU WM MIw Vw STw. fold wn in EQ |- *.
      destruct (SnapshotKeepA.keep F K SPE R d st m mw c k slots sv None SP MC PRIV ltac:(SnapshotReturnA.widen MU) WM MIw Vw Logic.I)
        as (MCw & SPRw & PRw). rewrite (proj2 (Z.eqb_eq _ _) EQ);cbn [andb].
      apply evtF_done. change (T.W.ser_hSA (fnv64 (D.accepted stream)) (D.bit stream)) with (D.closed stream) in stack |- *;rewrite TR in stack. replace (wz wn) with (wz (Z.of_N (B.count stream))) at 2 by (f_equal;lia).
      eapply (ObjectRenderA.full F K SPE R d st c mw k slots sv m0 i kw wn wh (B.count stream) (D.closed stream) (D.truncated stream)
        (D.closed stream=?wh) O.SA_WO_R_LINE);first [eassumption|eapply presFA_trans;[exact PR|exact PRw]|right;repeat split;reflexivity|lia].
  - subst r. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix. eapply (O.trSA_O3 R _ F SPE (ac_lo F) 1 i kw wh b2 b3 b4 b5 0 0 0 c m FR fc pad);
      try eassumption;try solve [right;lia|intros;lia|lia].
    intros _. apply evtF_done. eapply (ObjectRenderA.negative F K SPE R d st c m k slots sv m0 AddrAS.d___str__25 _ _ _ O.SA_WO_R_NOSER);
      first [eassumption|apply T.unsupported_cert;assumption|right;right;right;reflexivity].
Qed.
End Return.
