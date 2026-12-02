(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                       md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                     md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_max.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_max.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_max.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 423ba8a393054b49b741665b3765ae14 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.P.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_itab_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_ldefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_max.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ItableModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.ItableModel2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_itab_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_ldefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_cnt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation bsegs := RtImageB.rtb_psegs.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Definition mx_regs (X : itxA) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB) (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X)) (wz (ity_code (tx_ty X))) (wz (tx_Fr X + 32)) (wz (tx_codes X))
      (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31.

Definition PC_IT_MAX14 : Z := 0xa7e70.
Definition PC_IT_MINJ : Z := 0xa7f74.
Definition PC_IT_MINX : Z := 0xa7f68.

Section MaxMin.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.
Variables (X : itxA) (loc ofsc : list cell) (cnt wk tb : arr) (m : mem).

Definition kraft_K : Prop :=
  forall (max min root : Z) (x1 x5 x6 x7 x10 x16 x17 x28 x29 x30 x31 : word),
  itm_max cnt = max -> itm_min cnt max = min -> itm_root (tx_bits X) max min = root -> 1 <= max <= 15 -> 1 <= min <= 15 -> 1 <= root <= 15 ->
  evt bsegs (itab_postA X)
    (MS (mx_regs X x1 x5 x6 x7 x10 (wz (if max =? 1 then 1 else 0)) (wz min) (wz (tx_bitsSh X)) (wz root) (wz max) x16 x17 x28 x29 x30 x31)
        (tx_F X) (wz PC_IT_KRAFT) (Fcsr0.fcv (tx_fc X)) None m (seg_rom bsegs)).

Definition nosym_K : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  itm_max cnt = 0 ->
  evt bsegs (itab_postA X)
    (MS (mx_regs X x1 x5 x6 x7 x10 x11 x12 (wz (tx_bitsSh X)) x14 x15 x16 x17 x28 x29 x30 x31) (tx_F X) (wz PC_IT_NOSYM) (Fcsr0.fcv (tx_fc X)) None m (seg_rom bsegs)).

Hypothesis CM : ITCM X loc ofsc cnt wk tb m.
Hypothesis XO : itx_okA X.
Hypothesis XR : itx_rtA RT Σ X.
Hypothesis IST0 : IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X).
Hypothesis TYC : ty16 cnt.
Hypothesis LC : arr_len cnt = 16.
Hypothesis Rb : 0 <= tx_bits X <= 15.
Hypothesis KR : kraft_K.
Hypothesis KN : nosym_K.

Lemma itab_minloop : forall n (max mn root0 : Z) (x1 x5 x6 x7 x16 x17 x28 x29 x30 x31 : word),
  itm_max cnt = max -> 2 <= max <= 15 -> 1 <= mn < max -> max - mn <= Z.of_nat n ->
  itm_min cnt max = find_min_rec cnt max n mn -> root0 = (if max <? tx_bits X then max else tx_bits X) ->
  evt bsegs (itab_postA X)
    (MS (mx_regs X x1 x5 x6 x7 (wz (tx_Fr X + 32 + 2 * mn)) (wz (max - mn)) (wz mn) (wz (tx_bitsSh X)) (wz root0) (wz max) x16 x17 x28 x29 x30 x31)
        (tx_F X) (wz PC_IT_MINL) (Fcsr0.fcv (tx_fc X)) None m (seg_rom bsegs)).
Proof using CM XO TYC LC Rb KR.
  induction n as [|n IH]; intros until x31; intros EM Rmax Rmn Rn FM ER0; [lia|].
  pose proof XO as XO'. destruct XO' as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. unfold mx_regs.
  pose proof CM as [LOC OFS CNT Gw Gc Gl ZC ZO MI MU WM].
  pose proof (av16_zlength cnt 16 ltac:(lia)) as L16c. pose proof (TYC mn) as Rc.
  assert (Rr0 : 0 <= root0 <= 15) by (rewrite ER0; destruct (Z.ltb_spec max (tx_bits X)); lia).

  assert (JOIN : forall (min : Z) (y10 y11 y16 : word), itm_min cnt max = min -> 1 <= min <= max ->
    evt bsegs (itab_postA X)
      (MS (mx_regs X x1 x5 x6 x7 y10 y11 (wz min) (wz (tx_bitsSh X)) (wz root0) (wz max) y16 x17 x28 x29 x30 x31)
          (tx_F X) (wz PC_IT_MINJ) (Fcsr0.fcv (tx_fc X)) None m (seg_rom bsegs))).
  { intros min y10 y11 y16 EMIN Rmin. unfold PC_IT_MINJ, mx_regs. zs. zs. br_cases K.
    - eapply evt_eq; [| apply (KR max min root0); try assumption; try lia; unfold itm_root; rewrite <- ER0;
                         replace (root0 <? min) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity].
      unfold mx_regs, PC_IT_KRAFT. replace (max =? 1) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    - zs. eapply evt_eq; [| apply (KR max min min); try assumption; try lia; unfold itm_root; rewrite <- ER0; destruct (Z.ltb_spec root0 min); lia].
      unfold mx_regs, PC_IT_KRAFT. replace (max =? 1) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  unfold PC_IT_MINL.
  pose proof (u16arr_read bsegs _ (tx_Fr X + 32) (av16 cnt 16) mn _ (wa (tx_Fr X + 32 + 2 * mn)) CNT
                (av16_nth cnt 16 mn ltac:(lia)) ltac:(lia) eq_refl) as RD.
  zs. rewrite zx16_small by lia. clear RD. zs. br_cases K.
  -
    apply (JOIN mn); [| lia]. exact (fm_stop _ cnt max n mn FM K).
  - pose proof (fm_next _ cnt max n mn (mn + 1) FM ltac:(lia) eq_refl K) as FM'. clear FM.
    zs. zs. zs. zs. br_cases Kb2.
    +
      replace (tx_Fr X + 32 + 2 * mn + 2) with (tx_Fr X + 32 + 2 * (mn + 1)) by lia.
      replace (max - mn + -1) with (max - (mn + 1)) by lia.
      eapply evt_eq; [| eapply (IH max (mn + 1) root0); [exact EM| lia| lia| lia| exact FM'| exact ER0]]. unfold mx_regs. repeat f_equal; treg.
    +
      zs. replace (mn + 1) with max in FM' by lia. pose proof (fm_end _ cnt max n FM') as EMIN.
      zs. br_cases Kr; [| exfalso; rewrite ER0 in Kr; destruct (Z.ltb_spec max (tx_bits X)); lia].
      zs. eapply evt_eq; [| apply (KR max max max); try assumption; try lia; unfold itm_root; rewrite <- ER0; destruct (Z.ltb_spec root0 max); lia].
      unfold mx_regs, PC_IT_KRAFT. replace (max =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (max - mn + -1) with 0 by lia. reflexivity.
Qed.

Lemma itab_maxj : forall (max : Z) (x1 x5 x6 x7 x10 x11 x12 x16 x17 x28 x29 x30 x31 : word),
  itm_max cnt = max -> 2 <= max <= 15 ->
  evt bsegs (itab_postA X)
    (MS (mx_regs X x1 x5 x6 x7 x10 x11 x12 (wz (tx_bitsSh X)) (wz (tx_bits X)) (wz max) x16 x17 x28 x29 x30 x31)
        (tx_F X) (wz PC_IT_MAXJ) (Fcsr0.fcv (tx_fc X)) None m (seg_rom bsegs)).
Proof using CM XO TYC LC Rb KR.
  intros until x31; intros EM Rmax.
  pose proof XO as XO'. destruct XO' as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. unfold mx_regs.
  pose proof (itm_min_rec cnt max ltac:(lia)) as FM.
  unfold PC_IT_MAXJ. zs. br_cases K.
  - zs. zs. zs.
    replace (wz (tx_Fr X + 34)) with (wz (tx_Fr X + 32 + 2 * 1)) by (f_equal; lia). try replace (wz (max + -1)) with (wz (max - 1)) by (f_equal; lia).
    eapply (itab_minloop 16 max 1 (tx_bits X)); [exact EM| lia| lia| lia| exact FM|].
    replace (max <? tx_bits X) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
  - zs. zs. zs. zs.
    replace (wz (tx_Fr X + 34)) with (wz (tx_Fr X + 32 + 2 * 1)) by (f_equal; lia). try replace (wz (max + -1)) with (wz (max - 1)) by (f_equal; lia).
    eapply (itab_minloop 16 max 1 max); [exact EM| lia| lia| lia| exact FM|].
    destruct (Z.ltb_spec max (tx_bits X)); lia.
Qed.

Ltac mxblk MX cnt k k' :=
  zs; rewrite zx16_small by lia; zs; let K := fresh "K" in br_cases K;
  [ let M := fresh "MX" in pose proof (mx_next _ cnt _ k k' MX ltac:(lia) ltac:(lia) K) as M; clear MX; rename M into MX
  | zs; zs; apply (itab_maxj k); [exact (mx_stop _ cnt _ k MX ltac:(lia) K)| lia] ].

Lemma itab_cascade : forall (x1 x5 x6 x7 x10 x11 x12 x15 x16 x17 x28 x29 x30 x31 : word),
  itm_max cnt = find_max_rec cnt 15 14 -> arr_get cnt 15 = 0 ->
  evt bsegs (itab_postA X)
    (MS (mx_regs X x1 x5 x6 x7 x10 x11 x12 (wz (tx_bitsSh X)) (wz (tx_bits X)) x15 x16 x17 x28 x29 x30 x31)
        (tx_F X) (wz PC_IT_MAX14) (Fcsr0.fcv (tx_fc X)) None m (seg_rom bsegs)).
Proof using CM XO TYC LC Rb KR KN.
  intros until x31; intros MX Z15.
  pose proof XO as XO'. destruct XO' as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. unfold mx_regs.
  pose proof CM as [LOC OFS CNT Gw Gc Gl ZC ZO MI MU WM].
  pose proof (cnt_cells_of_arr _ _ _ CNT) as CC. unfold cnt_cells in CC.
  pose proof (TYC 1) as R1. pose proof (TYC 2) as R2. pose proof (TYC 3) as R3. pose proof (TYC 4) as R4. pose proof (TYC 5) as R5.
  pose proof (TYC 6) as R6. pose proof (TYC 7) as R7. pose proof (TYC 8) as R8. pose proof (TYC 9) as R9. pose proof (TYC 10) as R10.
  pose proof (TYC 11) as R11. pose proof (TYC 12) as R12. pose proof (TYC 13) as R13. pose proof (TYC 14) as R14. pose proof (TYC 15) as R15.
  unfold PC_IT_MAX14.
  mxblk MX cnt 14 13. mxblk MX cnt 13 12. mxblk MX cnt 12 11. mxblk MX cnt 11 10. mxblk MX cnt 10 9.
  mxblk MX cnt 9 8. mxblk MX cnt 8 7. mxblk MX cnt 7 6. mxblk MX cnt 6 5. mxblk MX cnt 5 4.
  mxblk MX cnt 4 3. mxblk MX cnt 3 2.

  zs. rewrite zx16_small by lia. zs. br_cases Kb2.
  2:{ zs. apply (itab_maxj 2); [exact (mx_stop _ cnt _ 2 MX ltac:(lia) Kb2)| lia]. }
  pose proof (mx_next _ cnt _ 2 1 MX ltac:(lia) ltac:(lia) Kb2) as MX1. clear MX.

  zs. rewrite zx16_small by lia. zs. br_cases Kb1.
  {   apply KN. exact (mx_zero _ cnt _ (mx_next _ cnt _ 1 0 MX1 ltac:(lia) ltac:(lia) Kb1)). }
  pose proof (mx_stop _ cnt _ 1 MX1 ltac:(lia) Kb1) as EM. clear MX1.
  zs. zs. zs. zs. zs. br_cases Kb3.
  2:{ exfalso. destruct (0 <? tx_bits X); cbn in Kb3; lia. }
  zs. eapply evt_eq; [| eapply (KR 1 1 1); [exact EM| | | lia| lia| lia]].
  - unfold PC_IT_KRAFT, mx_regs. reflexivity.
  - rewrite itm_min_rec by lia. cbn [find_min_rec]. rewrite Z.ltb_irrefl. reflexivity.
  - unfold itm_root. destruct (Z.ltb_spec 1 (tx_bits X)); [reflexivity|]. destruct (Z.ltb_spec (tx_bits X) 1); lia.
Qed.

Lemma itab_ldbits : forall Q (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  isA haII bsegs m (tx_L X) (tx_s X) ->
  evt bsegs Q (MS (mx_regs X x1 x5 x6 x7 x10 x11 x12 x13 (wz (tx_bits X)) x15 x16 x17 x28 x29 x30 x31) (tx_F X) (wz 0xa7e64) (Fcsr0.fcv (tx_fc X)) None m (seg_rom bsegs)) ->
  evt bsegs Q (MS (mx_regs X x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) (tx_F X) (wz 0xa7e60) (Fcsr0.fcv (tx_fc X)) None m (seg_rom bsegs)).
Proof using XO Rb.
  intros until x31; intros GA H. unfold isA, isA_cells in GA. unfold mx_regs in *.
  pose proof XO as XO'. destruct XO' as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  assert (E19 : wz (tx_bitsA X) = wz (il_As (tx_L X) + (if tx_dsel X then 140 else 136))) by reflexivity.
  assert (E14 : tx_bits X = (if tx_dsel X then is_distbits (tx_s X) else is_lenbits (tx_s X))) by reflexivity.
  rewrite E14 in H, Rb. revert H. rewrite E19. destruct (tx_dsel X); intros H; zs; exact H.
Qed.

Lemma itab_max0 : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  evt bsegs (itab_postA X)
    (MS (mx_regs X x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) (tx_F X) (wz PC_IT_MAX0) (Fcsr0.fcv (tx_fc X)) None m (seg_rom bsegs)).
Proof using AF CM XO XR IST0 TYC LC Rb KR KN.
  intros until x31.
  pose proof XO as XO'. destruct XO' as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. unfold mx_regs.
  pose proof CM as [LOC OFS CNT Gw Gc Gl ZC ZO MI MU WM]. unfold tx_W1 in MU. itx_am AF XR.
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  assert (EBA : il_As (tx_L X) + 136 <= tx_bitsA X <= il_As (tx_L X) + 140) by (unfold tx_bitsA; destruct (tx_dsel X); lia).
  assert (RBA : 0 < tx_bitsA X /\ tx_bitsA X + 4 < 2 ^ 62 /\ tx_bitsA X mod 4 = 0) by (unfold tx_bitsA; destruct (tx_dsel X); Z.div_mod_to_equations; lia).
  pose proof (cnt_cells_of_arr _ _ _ CNT) as CC. unfold cnt_cells in CC. pose proof (TYC 15) as R15.
  pose proof (itm_max_rec cnt) as MX.
  pose proof (isA_munch haII bsegs (tx_m0 X) m _ _ _ (ist_A _ _ _ _ _ IST0) MU (W1_apart_A X XO)) as GA.
  unfold PC_IT_MAX0. ustep PC_IT_TRAP. zs. al4 (tx_bitsA X). ustep PC_IT_TRAP.
  zs. zs. zs. zs. if_false.
  zs. rewrite zx16_small by lia.
  apply itab_ldbits; [exact GA|]. unfold mx_regs. zs. br_cases K.
  - apply itab_cascade; [| exact K]. exact (mx_next _ cnt _ 15 14 MX ltac:(lia) ltac:(lia) K).
  - zs. zs. apply (itab_maxj 15); [exact (mx_stop _ cnt _ 15 MX ltac:(lia) K)| lia].
Qed.
End MaxMin.
