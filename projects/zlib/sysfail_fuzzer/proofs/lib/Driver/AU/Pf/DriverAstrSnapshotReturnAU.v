(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SnapshotContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU DriverAstrSnapshotFactsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SnapshotWalkAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SnapshotModelAU DriverAstrSnapshotNoteAU DriverAstrSnapshotMessagesAU SnapshotFrameAU SerializerFrameAU CoreCallsAU DriverAstrObjectAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD DslRunD KitFacts.
Module W := SnapshotWalkAU.
Module N := DriverAstrSnapshotNoteAU.
Module MD := SnapshotModelAU.
Module M := DriverAstrSnapshotMessagesAU.
Local Open Scope Z_scope.
Local Opaque Z.to_nat MD.message MD.refused.
Section Slot.
Context {rc : runConstT}.
Lemma keep F K SPE R d st m m' c slots sv sz :
  spctx_okSAU F K SPE -> fpA F R -> MemInvAc DriverAstrRepAU.rep HP AI F R d st m c -> sprivSAU F SPE slots sv m ->
  0 <= sz <= 24 -> munch [(ac_sp F+320,ac_sp F+320+sz)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  MemInvAc DriverAstrRepAU.rep HP AI F R d st m' c /\ sprivSAU F SPE slots sv m' /\ presFA AI F (winFSAU F SPE) m m'.
Proof.
  intros SP FP MC PR size MU WM MI.
  eapply SerializerFrameAU.ser_push_keepSAU with (K:=K); first [eassumption|DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell|idtac].
  eapply munch_weaken; [|exact MU]. unfold sub_fp,SAU_S_OFF. intros x. cbn [outside fst snd]. lia.
Qed.
Lemma after F K SPE R (d : DS) st c m slots sv m0 i kd r
    x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 extra x28 x29 x30 x31 FR fc :
  spctx_okSAU F K SPE -> fpA F R -> MemInvAc DriverAstrRepAU.rep HP AI F R d st m c -> sprivSAU F SPE slots sv m ->
  slots_invSAU F K slots -> dconstSAU K d -> dinv d -> d_out_bytes d+239 < 2^63 -> frm0 fc ->
  0 <= i < 16 -> kd = h_kind (MD.object i d) -> 0 <= kd <= 64 -> kd <> 0 ->
  presFA AI F (winFSAU F SPE) m0 m ->
  let val := MD.value d (h_p (MD.object i d)) (h_n (MD.object i d)) in
  (match val with
   | None => r = 1
   | Some stream => r = 0 /\ True /\
       rw_cells psegsAUS m (ac_sp F+320) (SAUSpFrame.serSAU_cells (fnv64 (MD.accepted stream))
           (zlength (MD.accepted stream)) (MD.bit stream)) end) ->
  let line := match val with None => MD.refused i kd | Some stream => MD.message i kd stream end in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line d) st
    (M.slot_post F K SPE R slots sv m0 i (d_out_bytes d))
    (MS (N.regs F SPE (ac_sp F) (wz W.AU_TR_VSNS) x5 x6 x7 (wz r) x11 x12 x13 x14 x15 x16 x17
       (wz i) (wz (V_A F+192+24*i)) extra x28 x29 x30 x31) FR (wz W.AU_TR_VSNS) fc None m (seg_rom psegsAUS)).
Proof.
  intros SP FP MC SPR SI DC DI OB FRM IR E KR NZ PR val CASE line.
  destruct (DriverAstrSnapshotFactsAU.frame F K SPE R d st m c slots sv SP FP MC SPR SI)
    as (V & WF & REL & MI & ST & LO & HI & DEP & TOP & VR & RS & fmtc & trunc & prime & basis & rest).
  destruct (DriverAstrSnapshotFactsAU.lookup F R d st m c i MC IR) as (p & n & E' & _). rewrite <- E in E'.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  destruct val as [stream|] eqn:VAL; unfold line; clear line.
  - destruct CASE as (-> & _ & cells).
    assert (H : 0 <= fnv64 (MD.accepted stream) < 2^64) by (unfold fnv64;apply KitFacts.fnv_fold_range;unfold fnv_basis;lia).
    assert (N' : 0 <= zlength (MD.accepted stream) <= 4194304) by (unfold MD.accepted,zlength;rewrite length_firstn;lia).
    assert (T : MD.bit stream = 0 \/ MD.bit stream = 1) by (unfold MD.bit;destruct (zlength stream <=? 4194304);auto).
    eapply (W.AU_tr_VSNA R _ (ac_sp F) (ac_gp F) SPE (ac_sp F) SHB (shadow_of (ac_fr F)) (V_A F)
      i kd (fnv64 (MD.accepted stream)) (zlength (MD.accepted stream)) (MD.bit stream) 0 c); try eassumption;
      try solve [lia|eapply RS;lia|exists p,n;exact E'|intros;exact cells].
    + intros mw _ MU WM MIw Vw cellsw.
      replace (ac_sp F+328) with (ac_sp F+320+8) in MU by lia.
      destruct (keep F K SPE R d st m mw c slots sv 8 SP FP MC SPR ltac:(lia) MU WM MIw) as (MCw & SPRw & PRw).
      destruct (M.success i kd stream x17 IR KR) as (FMT & ARGS & REN & CALL & LEN & BY).
      apply evtF_done.
      lazymatch type of REN with M.LN.renders ?fmt ?args ?line =>
        pose proof (M.note F K SPE R d st c mw slots sv m0 i AddrAUS.d___str__34 fmt args line W.AU_TR_VSNX
          x5 x6 x7 (wz i) (wz kd) (wz (zlength (MD.accepted stream))) (wz (MD.closed stream)) (wz (W.au_sfx_str (MD.bit stream))) x17 extra x28 x29 x30 x31 FR fc
          SP FP MCw SPRw (presFA_trans AI F _ _ _ _ PR PRw) DC DI OB FRM (or_introl eq_refl) FMT ARGS REN CALL LEN BY) as Ready
      end. fold (MD.closed stream). exact Ready.
  - subst r. eapply (W.AU_tr_VSNA R _ (ac_sp F) (ac_gp F) SPE (ac_sp F) SHB (shadow_of (ac_fr F)) (V_A F)
      i kd 0 0 0 1 c); try eassumption; try solve [lia|eapply RS;lia|exists p,n;exact E'|left;reflexivity|intros BAD;lia].
    + intros _. destruct (M.failed i kd x14 x15 x16 x17 IR KR) as (FMT & ARGS & REN & CALL & LEN & BY).
      apply evtF_done. lazymatch type of REN with M.LN.renders ?fmt ?args ?line =>
        eapply (M.note F K SPE R d st c m slots sv m0 i AddrAUS.d___str__33 fmt args line W.AU_TR_VSNU
          x5 x6 x7 (wz i) (wz kd) x14 x15 x16 x17 extra x28 x29 x30 x31 FR fc)
      end; first [exact SP|exact FP|exact MC|exact SPR|exact PR|exact DC|exact DI|exact OB|exact FRM|exact FMT|exact ARGS|exact REN|exact CALL|exact LEN|exact BY|right;reflexivity].
Qed.
End Slot.
