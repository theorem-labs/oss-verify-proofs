(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ObjectCallA ObjectFrameA SnapshotFrameA SnapshotKeepA SnapshotReturnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
Import ListNotations.
Module C := ObjectCallA.
Module D := C.D.
Module O := C.O.
Module N := C.N.
Module S := C.S.
Module B := C.B.
Module T := B.T.
Local Open Scope Z_scope.
Section Read.
Context {rc:runConstT}.
Lemma compare (call:D.serialize) F K SPE R d st c m k slots sv m0 i kw wh b2 b3 b4 b5
    x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc :
  spctx_okSA F K SPE -> fpA F R -> MemInvAc LR HP AI F R d st m c -> sprivSA F SPE k slots sv m -> presFA AI F (winFSA F SPE) m0 m ->
  dinv d -> dconstSA K d -> d_out_bytes d+239<2^63 -> d_n_fail d+2<2^63 -> frm0 fc ->
  0<=i<256 -> 0<=kw<256 -> 0<=wh<2^64 -> 0<=b2<256 -> 0<=b3<256 -> 0<=b4<256 -> 0<=b5<256 ->
  rw_cells psegsAS m (ac_sp F+24) [C8 (wz (256*b3));C8 (wz b2)] -> rw_cells psegsAS m (ac_sp F+56) [C8 (wz i)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (B.compare d i kw (b2+256*b3+65536*b4+16777216*b5) wh) st (N.post F K SPE R k slots sv m0)
    (MS (S.regs F SPE (ac_sp F) (wz O.SA_WO_R_VOP) x5 x6 x7 (wz wh) x11 x12 x13 x14 x15 x16 x17
      (wz kw) (wz (256*b5)) (wz 1) (wz b4) x28 x29 x30 x31) FR (wz O.SA_WO_R_VOP) fc None m (seg_rom psegsAS)).
Proof.
  intros SP FP MC PRIV PR DI DC OB NF FRM IR KR WR B2 B3 B4 B5 Z24 Z56.
  destruct (SnapshotFrameA.frame F K SPE R d st m c k slots sv SP FP MC PRIV)
    as (V & WF & REL & MI & ST & SEP & DEP & VR & RS & prime & a & b & t & pad & tail).
  destruct (ObjectFrameA.saved_slots F SPE k slots sv m PRIV) as (v8 & v16 & v24 & v32 & v56 & Z8 & _).
  pose proof FP as (_ & _ & _ & _ & _ & _ & SHRG & _).
  pose proof MC as Minv. apply MemInvAc_iff in Minv. destruct Minv as (la & lbl & er & MO).
  pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SHZ & _).
  assert (SRG:rng R (ac_sp F) 408) by (replace (ac_sp F) with (ac_sp F+0) by lia;apply RS;lia).
  assert (SHSEP:shadow_of (V_A F)+Z.of_nat (nshz (V_A F) VSIZE)<=ac_sp F).
  { close_ctxSA F K SPE SP. unfold VSIZE. pose proof (div8_bounds (V_A F+648-1)).
    rewrite nshz_val,shadow_of_div by (unfold V_A,SA_V_OFF;lia). unfold SHB,ATOP_MIN in *;unfold V_A,SA_V_OFF,SA_V_SIZE,ARM_STACK_A in *;lia. }
  assert (row : forall kd p n, i<16 -> nth_error (mv_h c) (Z.to_nat i)=Some (kd,p,n) ->
    h_kind (D.object i d)=kd /\ 0<=kd<=64).
  { intros kd p n IROW LOOK. destruct (D.lookup F R d st m c i MC ltac:(lia)) as (p' & n' & LOOK' & NN & KD).
    rewrite LOOK in LOOK'. inversion LOOK';auto. }
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
  eapply (O.trSA_O2 R _ F SPE i kw wh c m FR fc a b t v8 v16 pad);try eassumption;try solve [right;lia].
  - intros RANGE. apply evtF_done. unfold B.compare. rewrite (proj2 (Z.leb_le _ _) RANGE).
    eapply (ObjectRenderA.negative F K SPE R d st c m k slots sv m0 AddrAS.d___str__22 _ _ _ SA_FAIL_TAIL);
      first [eassumption|apply T.range_cert;assumption|right;left;reflexivity].
  - intros p n SML LOOK. destruct (row 0 p n SML LOOK) as (HK & KD). apply evtF_done. unfold B.compare.
    rewrite (proj2 (Z.leb_gt _ _) SML),HK,Z.eqb_refl.
    eapply (ObjectRenderA.negative F K SPE R d st c m k slots sv m0 AddrAS.d___str__23 _ _ _ SA_FAIL_TAIL);
      first [eassumption|apply T.dead_cert;assumption|right;left;reflexivity].
  - intros kd p n SML LOOK NZ NE. destruct (row kd p n SML LOOK) as (HK & KD).
    apply evtF_done. unfold B.compare. rewrite (proj2 (Z.leb_gt _ _) SML),HK,(proj2 (Z.eqb_neq _ _) NZ),(B.small_kind kd kw KD),(proj2 (Z.eqb_neq _ _) NE);cbn [negb].
    eapply (ObjectRenderA.negative F K SPE R d st c m k slots sv m0 AddrAS.d___str__24 _ _ _ O.SA_WO_R_KIND);
      first [eassumption|apply T.kind_cert;assumption|right;right;left;reflexivity].
  - intros p n m' SML LOOK NZ raw pair MU WM MI' V' SHZ'. destruct (row kw p n SML LOOK) as (HK & KD).
    destruct (SnapshotKeepA.keep F K SPE R d st m m' c k slots sv None SP MC PRIV ltac:(SnapshotReturnA.widen MU) WM MI' V' Logic.I)
      as (MC' & PRIV' & PR').
    apply evtF_done. unfold B.compare. rewrite (proj2 (Z.leb_gt _ _) SML),HK,(proj2 (Z.eqb_neq _ _) NZ),(B.small_kind kw kw KD),Z.eqb_refl;cbn [negb].
    eapply (C.live call F K SPE R d st c m' k slots sv m0 i kw p n wh b2 b3 b4 b5);
      first [eassumption|eapply presFA_trans;[exact PR|exact PR']|solve [lia]|
        exact (rw_cells_takeSA _ _ _ 3 raw)|eapply rw_cells_munchD;[eassumption|exact MU|cbn [disjoint_from fst snd cells_size csize];unfold SA_TR_SER;lia]].
Qed.
End Read.
