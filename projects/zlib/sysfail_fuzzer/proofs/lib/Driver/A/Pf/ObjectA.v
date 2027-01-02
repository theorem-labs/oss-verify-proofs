(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ObjectStageA ObjectWordsA SnapshotKeepA SnapshotReturnA SnapshotFrameA ObjectFrameA SA_Vnote SA_Vchk_lib CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require CompareNotesA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
Module G := ObjectStageA.
Module B := G.B.
Module D := G.D.
Module O := G.O.
Module N := G.N.
Module T := G.T.
Module XA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.
Local Open Scope Z_scope.
Lemma modeled {rc:runConstT} {X:Type} rng (step wanted:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA X) st post ms :
  step st=wanted st -> XA.implMDA rng wanted st post ms -> XA.implMDA rng step st post ms.
Proof. unfold XA.implMDA. intros -> H;exact H. Qed.
Theorem object {rc:runConstT} (call:D.serialize) resv : CompareNotesA.check resv 6.
Proof.
  unfold CompareNotesA.check,SA_V_stmts.V_check_stmtSA.
  intros F K SPE R d st m k slots sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
    SP FP (c & MC) PRIV SI DC DI (AR1 & AR2 & AR3) FRM PC0 SUB -> -> -> ->.
  pose proof (di_wf _ DI) as WF. pose proof (vw_cur _ WF) as CUR.
  destruct (vop_ctx_ofSA LR HP AI F K SPE R d st m c SP FP MC ltac:(lia)) as (CTX & REL & WF').
  destruct (SnapshotFrameA.frame F K SPE R d st m c k slots sv SP FP MC PRIV)
    as (V & CWF & _ & MI & ST & SEP & DEP & VR & RS & prime & a & b & t & pad & tail).
  destruct (ObjectFrameA.saved_slots F SPE k slots sv m PRIV) as (v8 & v16 & v24 & v32 & v56 & Z8 & Z24 & Z56).
  pose proof REL as (PAY & _ & PC & _ & FE & _). pose proof FP as (_ & _ & RIMG & _).
  close_ctxSA F K SPE SP.
  assert (SRG:rng R (ac_sp F) 408) by (replace (ac_sp F) with (ac_sp F+0) by lia;apply RS;lia).
  eapply (SA_Vnote.implMDA_bindDnSA _ _ _ d st (N.post F K SPE R k slots sv m)).
  2: { intros ok d' st' R' ms' (MID & DC'). eapply SA_Vchk_lib.chk_finishSA;first [eassumption|CoreCallsA.operation_frame]. }
  fold (D.target resv).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix. unfold SA_V_stmts.SA_V_ENTRY;cbn [Z.eqb Pos.eqb].
  rewrite <-PAY,<-FE,<-PC.
  eapply (O.trSA_O1 R _ F SPE c (to_bytes (d_prog d)) m FR fc v24 v32 v56);try eassumption;try solve [right;lia|lia].
  - intros y short. eapply trSA_Nfail. apply evtF_done. eapply modeled;[exact (B.short resv d st ltac:(lia))|].
    eapply (ObjectRenderA.negative F K SPE R d st c m k slots sv m AddrAS.d___str__21 _ _ _ SA_K_R_SHORT);
      first [eassumption|apply presFA_refl|lia|apply T.short_cert|left;reflexivity].
  - intros y11 y12 y13 y14 y15 y16 y17 m' long MU WM MI' V' PAY' ST' BASE SHV Z24' Z56'.
    apply evtF_done. eapply modeled;[exact (B.long resv d st c WF PC FE ltac:(lia))|].
    set (bs:=to_bytes (d_prog d)) in *.
    destruct (ObjectWordsA.operands c bs ltac:(lia)) as (vpc & _ & _ & WNH & WH).
    rewrite vpc,PC in V'.
    destruct (SnapshotKeepA.keep F K SPE R d st m m' c k slots sv (Some (d_pc d+14))
      SP MC PRIV ltac:(SnapshotReturnA.widen MU) WM MI' V' ltac:(cbn;lia)) as (MC' & PRIV' & PR).
    set (dn:=sd_pc d (d_pc d+14)) in *. set (cn:=set_pc c (d_pc d+14)) in *.
    change (MemInvAc LR HP AI F R dn st m' cn) in MC'.
    assert (DIn:dinv dn).
    { destruct DI as [_ H1 H2 H3 H4 H5]. constructor;try assumption. pose proof MC' as M. apply MemInvAc_iff in M. destruct M as (? & ? & ? & _ & _ & WF'' & _);exact WF''. }
    eapply (G.compare call F K SPE R dn st cn m' k slots sv m (O.ob_SA c bs 0) (O.ob_SA c bs 1) (O.wh_SA c bs)
       (O.ob_SA c bs 2) (O.ob_SA c bs 3) (O.ob_SA c bs 4) (O.ob_SA c bs 5));
       first [eassumption|exact DC|unfold dn;cbn [d_out_bytes d_n_fail sd_pc];lia|apply USpTac.zbyte_at_range].
Qed.
