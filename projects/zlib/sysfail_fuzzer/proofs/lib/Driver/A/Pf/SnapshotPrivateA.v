(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
Import ListNotations.
Local Open Scope Z_scope.
Section Scratch.
Context {rc : runConstT}.
Definition writes F := [(V_A F+16,V_A F+24); (ac_sp F-48,ac_sp F+40);
                        (ac_sp F+56,ac_sp F+64); (ac_sp F+384,ac_sp F+404)].
Lemma word8 m lo hi off : stk psegsAS m lo hi -> lo<=off -> off+8<=hi ->
  exists w, rw_cells psegsAS m off [C8 w].
Proof.
  intros ST A B. destruct (stk_split _ m lo (off+8) hi ST ltac:(lia)) as (slice & _).
  destruct (stk_carve _ m lo (off+8) 8 slice ltac:(simpl;lia)) as (_ & bs & cell).
  change (Z.of_nat 8) with 8 in cell. replace (off+8-8) with off in cell by lia.
  destruct (ABytes.c8_of_CB m off bs cell) as (w & C & _). eauto.
Qed.
Lemma word4 m lo hi off : stk psegsAS m lo hi -> lo<=off -> off+4<=hi ->
  exists w, rw_cells psegsAS m off [C4 w].
Proof.
  intros ST A B. destruct (stk_split _ m lo (off+4) hi ST ltac:(lia)) as (slice & _).
  destruct (stk_carve _ m lo (off+4) 4 slice ltac:(simpl;lia)) as (_ & bs & cell).
  change (Z.of_nat 4) with 4 in cell. replace (off+4-4) with off in cell by lia.
  pose proof cell as [[[len _] _] _]. cbn in len. exists (le_bytes_to_word bs).
  eapply Stdio_pure.rw_cells_recast; [exact cell|cbn;tauto| |reflexivity].
  cbn [cells_bytes cbytes app]. rewrite ABytes.le4_of_bytes by exact len. reflexivity.
Qed.
Lemma cells F K SPE k slots sv m m' :
  spctx_okSA F K SPE -> sprivSA F SPE k slots sv m ->
  munch (writes F) m m' -> wmono psegsAS m m' -> sprivSA F SPE k slots sv m'.
Proof.
  intros SP ((X & oh & on & ot & pad & orig) & (padc & EP & saves) & FK & SZ & SW) MU WM.
  close_ctxSA F K SPE SP. unfold SA_V_SIZE in VLO. unfold ARM_STACK_A in ALS.
  set (old := sa_tr_slot_cells (ac_fr F) (shadow_of (ac_fr F)) (ac_fr F) k (ps_af slots) (ps_rep slots) X oh on ot pad) in orig.
  pose proof (stk_of_rw_cells _ _ _ _ orig) as stack. change (Z.of_nat (cells_size old)) with 408 in stack.
  pose proof (A_vnvA.vnv_stk_wmono m m' (ac_sp F) (ac_sp F+408) stack WM ltac:(lia)) as stack'.
  pose proof (div8_bounds (ac_fr F)) as DFR. pose proof (div8_bounds (ac_sp F)) as DSP.
  assert (zsize : forall c, Z.of_nat (cells_size [c]) = Z.of_nat (csize c)) by (intros;cbn [cells_size];lia).
  assert (D : forall a n, a+n <= V_A F+16 \/ (V_A F+24<=a /\ a+n<=ac_sp F-48) \/
    (ac_sp F+40<=a /\ a+n<=ac_sp F+56) \/ (ac_sp F+64<=a /\ a+n<=ac_sp F+384) \/ ac_sp F+404<=a ->
    disjoint_from (writes F) a n).
  { intros a n H. unfold writes. cbn [disjoint_from fst snd]. lia. }
  assert (keep : forall a cs, rw_cells psegsAS m a cs -> disjoint_from (writes F) a (Z.of_nat (cells_size cs)) -> rw_cells psegsAS m' a cs).
  { intros. eapply rw_cells_munchD; eassumption. }
  pose proof (rw_cells_takeSA _ _ _ 2 (rw_cells_skipSA _ _ _ 5 orig)) as mid1.
  pose proof (rw_cells_takeSA _ _ _ 40 (rw_cells_skipSA _ _ _ 8 orig)) as mid2.
  pose proof (rw_cells_skipSA _ _ _ 51 orig) as endpad.
  set (piece1 := firstn 2 (skipn 5 old)).
  set (piece2 := firstn 40 (skipn 8 old)).
  change (rw_cells psegsAS m (ac_sp F+40) piece1) in mid1.
  change (rw_cells psegsAS m (ac_sp F+64) piece2) in mid2.
  change (rw_cells psegsAS m (ac_sp F+404) [CB 4 pad]) in endpad.
  assert (mid1' : rw_cells psegsAS m' (ac_sp F+40) piece1).
  { apply keep; [exact mid1|]. apply D. change (Z.of_nat (cells_size piece1)) with 16; lia. }
  assert (mid2' : rw_cells psegsAS m' (ac_sp F+64) piece2).
  { apply keep; [exact mid2|]. apply D. change (Z.of_nat (cells_size piece2)) with 320; lia. }
  assert (pad' : rw_cells psegsAS m' (ac_sp F+404) [CB 4 pad]).
  { apply keep; [exact endpad|]. apply D;lia. }
  destruct (word8 _ _ _ (ac_sp F) stack' ltac:(lia) ltac:(lia)) as (v0 & C0).
  destruct (word8 _ _ _ (ac_sp F+8) stack' ltac:(lia) ltac:(lia)) as (v8 & CELL8).
  destruct (word8 _ _ _ (ac_sp F+16) stack' ltac:(lia) ltac:(lia)) as (v16 & C16).
  destruct (word8 _ _ _ (ac_sp F+24) stack' ltac:(lia) ltac:(lia)) as (v24 & C24).
  destruct (word8 _ _ _ (ac_sp F+32) stack' ltac:(lia) ltac:(lia)) as (v32 & C32).
  destruct (word8 _ _ _ (ac_sp F+56) stack' ltac:(lia) ltac:(lia)) as (v56 & C56).
  destruct (word8 _ _ _ (ac_sp F+384) stack' ltac:(lia) ltac:(lia)) as (v384 & C384).
  destruct (word8 _ _ _ (ac_sp F+392) stack' ltac:(lia) ltac:(lia)) as (v392 & C392).
  destruct (word4 _ _ _ (ac_sp F+400) stack' ltac:(lia) ltac:(lia)) as (v400 & C400).
  split.
  - exists (SASCR v0 v8 v16 v24 v32 v56 (sx_352 X) (sx_360 X) (sx_368 X)),v384,v392,v400,pad.
    change (rw_cells psegsAS m' (ac_sp F)
      ([C8 v0] ++ ([C8 v8] ++ ([C8 v16] ++ ([C8 v24] ++ ([C8 v32] ++
       (piece1 ++ ([C8 v56] ++ (piece2 ++ ([C8 v384] ++ ([C8 v392] ++ ([C4 v400] ++ [CB 4 pad])))))))))))).
    repeat match goal with |- rw_cells _ _ _ (_ ++ _) =>
      apply Stdio_pure.rw_cells_app; split; [match goal with H : rw_cells _ _ ?a ?cs |- rw_cells _ _ ?b ?cs =>
        replace b with a by (change (Z.of_nat (cells_size piece1)) with 16; change (Z.of_nat (cells_size piece2)) with 320; cbn;lia);exact H end|] end.
    match goal with |- rw_cells _ _ ?a _ => replace a with (ac_sp F+404) by
      (change (Z.of_nat (cells_size piece1)) with 16;change (Z.of_nat (cells_size piece2)) with 320;cbn;lia) end;exact pad'.
  - split.
    + exists padc;split;[exact EP|]. apply keep;[exact saves|]. apply D. unfold SA_TR_FRAME, SA_TR_SAVES. lia.
    + pose proof fk_fsize_trSA as FS. destruct FK as (H1 & (b2 & H2) & (b3 & H3) & (b4 & H4) & (b5 & H5) & H6 & H7 & H8).
      split.
      * unfold fkprivSA. rewrite FS in *.
        unfold SA_V_OFF, SA_V_SIZE, SA_TR_LINE, SA_TR_LINE_SZ, SA_TR_SH_TL, SA_TR_SH_V in *.
        Ltac transfer KEEP DJ H := apply KEEP; [exact H|]; apply DJ; unfold V_A, SA_V_OFF, shadow_of in *;
          repeat match goal with |- context [Z.of_nat (cells_size ?cs)] => let z := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with z end;
          unfold amem_rng in *; unfold SHB,HIGHMEM_LO,ATOP_MIN in *; try rewrite ?Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia.
        split;[transfer keep D H1|]. split;[exists b2;transfer keep D H2|]. split;[exists b3;transfer keep D H3|].
        split;[exists b4;transfer keep D H4|]. split;[exists b5;transfer keep D H5|]. split;[transfer keep D H6|].
        split;[transfer keep D H7|transfer keep D H8].
      * split;[|unfold shw in *;eapply wr_at_transport;eassumption].
        eapply shz0_munch_band;[exact SZ|exact MU| | | |];try (destruct CS;lia).
        unfold writes,win_amem. constructor.
        { cbn [fst snd]. unfold amem_rng,SA_V_SIZE in *. lia. }
        do 3 (constructor;[cbn [fst snd];right;unfold HIGHMEM_LO,ATOP_MIN in *;destruct CS;lia|]).
        constructor.
Qed.
End Scratch.
