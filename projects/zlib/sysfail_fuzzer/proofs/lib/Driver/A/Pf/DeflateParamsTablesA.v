(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBufferA DeflateParamsWriteA
  DeflateDictionaryCallA DeflateDictionaryCallPreA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepAP ZtRepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZtRepA ZtRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module D:=DeflateDictionaryCallA.
Module R:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.
Module H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module DriverTable:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.
Module NativeTable:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZtRepSA.
Lemma table_eq : DriverTable.trepA=NativeTable.trepA.
Proof.
  cbv delta [
    DriverTable.trepA NativeTable.trepA
    DriverTable.ihdr_repA NativeTable.ihdr_repA
    DriverTable.win_repA NativeTable.win_repA
    DriverTable.head_repA NativeTable.head_repA
    DriverTable.view_repA NativeTable.view_repA
    DriverTable.hviewA NativeTable.hviewA
    DriverTable.hkeyA NativeTable.hkeyA
    DriverTable.zbytesA NativeTable.zbytesA
    DriverTable.obuf_ptrA NativeTable.obuf_ptrA
    DriverTable.obuf_cellsA NativeTable.obuf_cellsA
    DriverTable.obuf_rangeA NativeTable.obuf_rangeA
    DriverTable.gzh_cellsA NativeTable.gzh_cellsA
    DriverTable.clearedA NativeTable.clearedA
    DriverTable.sc_win_blkA NativeTable.sc_win_blkA
    DriverTable.win_bytesA NativeTable.win_bytesA
    DriverTable.ranges_apartA NativeTable.ranges_apartA
    DriverTable.trep_rangesA NativeTable.trep_rangesA
    DriverTable.view_rangesA NativeTable.view_rangesA
    DriverTable.head_rangesA NativeTable.head_rangesA
]. reflexivity.
Qed.
Section Tables.
Context {rc:runConstT}.
Variables (F:actxA) (rng:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (LA LBL:list (aptrA*Z*Z))
          (er:word) (HA:Z->option Z) (slot:N) (pv so oc hn:Z) (z:zstrm) (ds:deflate_state).
Let L:=R.bmapA (d_blocks d) LBL.
Hypotheses (open0:H.MemInvAo LR HP AI F rng d s m c LA LBL er)
  (rep:LibRepFullA.librepFullAH HA m d (pws c) LA LBL)
  (small:(slot<16)%N) (held:nthN slot (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some(ZO_def z ds);h_n:=hn|})
  (pointer:nthN slot (pws c) 0=pv).
Lemma keep op sp m' :
  In (op,so-16,16400) (H.scr_tailA LA) -> 0<=oc<=16384 ->
  AddrAS.img_hi<=pv -> AddrAS.img_hi<=so-16 -> ATOP<=ac_lo F ->
  munch (ZdStmtA.strm_ivlsA L pv ds ++ [(so-1,so+oc);(ac_lo F,sp)]) m m' ->
  wmono psegsAS m m' -> ZtRepSA.trepA m' (d_t d) LA HA.
Proof.
  intros scratch capacity stream_base out_base floor writes mono.
  pose proof open0 as (_ & _ & _ & _ & _ & heap & _).
  pose proof rep as (_ & (table & _) & _ & _ & stream_apart & _).
  assert (all_lib: forall b,In b (H.lib_arenaA LA) -> In b (ac_lb F++LA++LBL)).
  { intros b hb;apply in_or_app;right;apply in_or_app;left;exact (H.In_lib_arenaA _ _ hb). }
  assert (all_blocks:forall i b,L i=Some b -> In b (ac_lb F++LA++LBL)).
  { intros i b hit;apply in_or_app;right;apply in_or_app;right;exact (LibRepAP.bmapA_In _ _ _ _ hit). }
  assert (img_end:AddrAS.d_ihdr+48<=AddrAS.img_hi) by (vm_compute;easy).
  assert (below: AddrAS.img_hi<=ATOP) by apply D.img_hi_atopDS.
  rewrite <-table_eq.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepLawsA.trepA_frame m m' (d_t d) LA HA table).
  intros x xu t. split;[|apply mono]. apply writes. rewrite Mem.wa_unsigned by lia.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepLawsA.trepA_fp m (d_t d) LA HA x table t) as [image|(b & hb & range)].
  - unfold R.ihdr_rangeA in image. apply D.outside_appDS.
    + cbn [ZdStmtA.strm_ivlsA outside]. split;[lia|].
      apply D.outside_blk_ivlsDS. intros (i & block & _ & hit & rx).
      pose proof (H.blkA_range AI _ _ _ F LA LBL m block heap (all_blocks i block hit)) as (placed & _).
      pose proof (ABase.ablk_lin _ _ placed) as (above & _). change (AddrAS.img_hi<=ab3_addr block) in above. lia.
    + cbn [outside];repeat split;try exact I;lia.
  - apply D.outside_appDS.
    + cbn [ZdStmtA.strm_ivlsA outside]. split.
      * intros overlap. apply (stream_apart (N.to_nat slot) x ltac:(lia)).
        -- left;exists z,ds;rewrite <-KitFacts.nthN_nth,held;reflexivity.
        -- rewrite <-KitFacts.nthN_nth,pointer;exact overlap.
        -- exact t.
      * apply D.outside_blk_ivlsDS. intros (i & block & _ & hit & rx).
        eapply (D.heap_apartDS AI _ _ _ F LA LBL m b block x heap (all_lib b hb) (all_blocks i block hit));
          [apply (DeflateParamsWriteA.la_lbl_neq4 _ _ _ F LA LBL m b block heap (H.In_lib_arenaA _ _ hb)
                   (LibRepAP.bmapA_In _ _ _ _ hit))|exact range|exact rx].
    + pose proof (DeflateParamsBufferA.apart F rng d s m c LA LBL er so op open0 scratch b
          (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl hb))))) as disjoint.
      pose proof (H.blkA_range AI _ _ _ F LA LBL m b heap (all_lib b hb)) as (_ & _ & bound).
      cbn [outside];repeat split;try exact I;lia.
Qed.
End Tables.
