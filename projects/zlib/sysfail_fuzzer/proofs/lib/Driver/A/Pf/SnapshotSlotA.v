(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_V2_SUB0_walk.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SnapshotModelA SnapshotNoteA SnapshotMessagesA SnapshotFrameA SnapshotReturnA SnapshotKeepA SnapshotPrivateA CoreCallsA SA_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
Module W := SA_V2_SUB0_walk.
Module N := SnapshotNoteA.
Module MD := SnapshotModelA.
Module M := SnapshotMessagesA.
Local Open Scope Z_scope.
Local Opaque Z.to_nat.
Section Iteration.
Context {rc : runConstT}.
Lemma slot (call : MD.serialize) resv F K SPE R (d : DS) st c m k slots sv i
   x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc :
  spctx_okSA F K SPE -> fpA F R -> MemInvAc LR HP AI F R d st m c -> sprivSA F SPE k slots sv m ->
  slots_invSA F K k -> dconstSA K d -> dinv d -> d_out_bytes d+239 < 2^63 -> frm0 fc -> 0 <= i < 16 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (DslRunD.snap_slotD psa_so set_so_psa (MD.target resv) (Z.to_N i) d) st
    (M.slot_post F K SPE R k slots sv m i (d_out_bytes d))
    (MS (N.regs F SPE (ac_sp F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz W.SA_STR_TRUNC_S) (wz i)
         (wz (V_A F+192+24*i)) (wz W.SA_STR_EMPTY_S) x28 x29 x30 x31) FR (wz W.SA_WS_ITER) fc None m (seg_rom psegsAS)).
Proof.
  intros SP FP MC SPR SI DC DI OB FRM IR.
  destruct (SnapshotFrameA.frame F K SPE R d st m c k slots sv SP FP MC SPR)
      as (V & WF & REL & MI & ST & SEP & DEP & VR & RS & prime & u0 & u1 & u2 & pad & tail).
  destruct (MD.lookup F R d st m c i MC IR) as (p & n & NTH & EN & KR).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
  eapply (W.trSA_S3 R _ F SPE i (h_kind (MD.object i d)) p n u0 u1 u2 pad c); try eassumption;
    try solve [unfold SA_TR_SER;apply RS;lia|unfold SA_TR_SER,VSIZE in *;right;lia].
  - intros E0. apply evtF_done.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA. rewrite (MD.slot resv i d st). cbv beta zeta. rewrite E0; cbv beta iota zeta delta [Z.eqb].
    apply ITreeAU2.implF_ret_ok. apply evtF_done. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|].
    do 19 eexists. split; [reflexivity|]. cbn [fst snd].
    split; [exact FRM|]. split; [exists c;exact MC|]. split; [exact SPR|].
    split; [apply presFA_refl|]. repeat first [assumption|split|lia].
  - intros NZ m1 cells MU WM MI1 V1.
    destruct (SnapshotKeepA.keep F K SPE R d st m m1 c k slots sv None SP MC SPR ltac:(SnapshotReturnA.widen MU) WM MI1 V1 I)
      as (MC1 & SPR1 & PR1).
    pose proof (rw_cells_takeSA _ _ _ 3 cells) as start.
    eapply evtF_cut.
    { eapply (call F K SPE R d st m1 k slots sv c i (h_kind (MD.object i d)) p n); try eassumption.
      left;reflexivity. }
    intros ms (r & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr' & fc' & m2 & -> & FCTL & (c2 & MC2) & SPR2 & PR2 & CASE).
    rewrite ret_pc_even by (vm_compute;first [split;congruence|reflexivity]). apply evtF_done.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA. rewrite (MD.slot resv i d st). cbv beta zeta. rewrite (proj2 (Z.eqb_neq _ _) NZ).
    fold (MD.object i d) in CASE |- *. fold MD.value in CASE |- *.
    set (e := MD.object i d) in *. fold e.
    set (v := MD.value d (h_p e) (h_n e)) in *.
    pose proof (SnapshotReturnA.after F K SPE R d st c2 m2 k slots sv m i (h_kind e) r t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr' fc'
                SP FP MC2 SPR2 SI DC DI OB FCTL IR eq_refl KR NZ (presFA_trans AI F _ _ _ _ PR1 PR2)) as H.
    fold (MD.object i d) in H. fold e v in H. destruct v as [stream|] eqn:stream_value; cbv beta zeta in H.
    + destruct CASE as (-> & _ & words). apply (H (conj eq_refl (conj I words))).
    + apply (H (proj1 CASE)).
Qed.
End Iteration.
