(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                        md5                                  *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                      md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_sort.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_sort.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_sort.v, source md5                                  *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_sort.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_next.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.   (* [N4a]         P4: as the W5A twin (l.45); MS's fcsr is fcsr0 *)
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

Lemma mul32_shr32 : forall x, 0 <= x -> (x * 4294967296) ≫ 32 = x.
Proof. intros x Hx. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 32) with 4294967296. rewrite Z.div_mul by lia. reflexivity. Qed.
Lemma shl1 : forall x, x ≪ 1 = 2 * x.
Proof. intros. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

Record ITSM (X : itxA) (loc : list cell) (cnt o w tb : arr) (m : mem) : Prop := mkITSM {
  sm_loc : rw_cells bsegs m (tx_spa X + 16) loc;   (* [B14]             the frame record starts at 16 at 1.4 (Z_itabA_defs it_loc) *)
  sm_ofs : u8arr bsegs m (tx_Fr X + 98) (u16s (av16s o 1 15));
  sm_cnt : u8arr bsegs m (tx_Fr X + 32) (u16s (av16 cnt 16));
  sm_work : u8arr bsegs m (il_As (tx_L X) + 808) (u16s (av16 w 288));
  sm_codes : u32arr bsegs m (il_As (tx_L X) + 1384) (av32 tb 1444);
  sm_lens : u8arr bsegs m (il_As (tx_L X) + 168) (u16s (av16 (tx_lens X) 320));
  sm_zc : zsh bsegs m (tx_Fr X + 32) 4;
  sm_zo : zsh bsegs m (tx_Fr X + 96) 4;
  sm_mi : mem_inv bsegs m;
  sm_mu : munch (tx_W1 X) (tx_m0 X) m;
  sm_wm : wmono bsegs (tx_m0 X) m }.

Lemma ITSM_ITM : forall X loc cnt o w tb m, ITSM X loc cnt o w tb m -> ITM X loc cnt o w tb m.
Proof. intros X loc cnt o w tb m [A B C D E F G H I J K]. split; try assumption. Qed.

Definition sort_post (X : itxA) (loc : list cell) (cnt o w tb : arr) (root max min : Z) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x6 x7 x10 x11 x16 x17 x25 x28 x29 x30 x31 m',
    ms' = MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) x10 x11 (wz min) (wz (tx_bitsSh X)) (wz root) (wz max) x16 x17
                 (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB) (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X)) (wz (ity_code (tx_ty X))) (wz (tx_Fr X + 32)) x25
                 (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31) (tx_F X) (wz PC_IT_TYPE) (tx_fc X) None m' (seg_rom bsegs)
    /\ ITSM X loc cnt o w tb m'.

Section SORT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Lemma itab_sort_loop : forall n X loc cnt o0 w0 tb (m : mem) (sym root max min : Z)
    (x1 x10 x11 x25 x31 : word),
  let o := fst (itm_sort_k (tx_lens X) (tx_lofs X) sym o0 w0) in
  let w := snd (itm_sort_k (tx_lens X) (tx_lofs X) sym o0 w0) in
  ITSM X loc cnt o w tb m -> Z.of_nat (cells_size loc) = 112 ->   (* [B14]             14 cells at 1.4 (it_loc gains c16) *)
  itx_okA X -> itx_rtA RT Σ X -> 0 <= sym < tx_codes X -> tx_codes X - sym <= Z.of_nat n ->
  (forall i, 0 <= arr_get o0 i < 65536) -> arr_len o0 = 16 -> ty16 w0 -> arr_len w0 = 288 -> ty16 (tx_lens X) ->
  (forall i, 0 <= i < tx_codes X -> arr_get (tx_lens X) (tx_lofs X + i) <= 15) ->
  snd (itm_sort_ok_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 288) = true ->
  evt bsegs (sort_post X loc cnt (fst (itm_sort_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 w0)) (snd (itm_sort_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 w0)) tb root max min)
    (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) (wz (18446744073709551615 - (tx_Fr X + 96))) (wz 0) (wz (18446744073709551615 - tx_lensA X)) (wz (tx_usp X)) (wz (tx_spa X)) x10 x11
             (wz min) (wz (tx_bitsSh X)) (wz root) (wz max) (wz (tx_Fr X + 96)) (wz sym)
             (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB) (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X)) (wz (ity_code (tx_ty X))) (wz (tx_Fr X + 32)) x25
             (wz (shad (tx_Fr X))) (wz (tx_Fr X)) (wz 16) (wz (tx_codes X)) (wz 1) x31) (tx_F X) (wz PC_IT_SORT) (tx_fc X) None m (seg_rom bsegs)).
Proof using AF.
  induction n as [|n IH]; intros until x31; intros o w SM SZ XO XR Rsym Rn TYO0 LO0 TYW0 LW0 TYL L15 SOK; [lia|].
  pose proof XO as XO'. destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  destruct SM as [LOC OFS CNT Gw Gc Gl ZC ZO MI MU WM]. unfold tx_W1 in MU. itx_am AF XR.
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  assert (ELA : tx_lensA X = il_As (tx_L X) + 168 + 2 * tx_lofs X) by reflexivity.
  pose proof (av16s_zlength o 1 15 ltac:(lia)) as L16o. pose proof (av16_zlength cnt 16 ltac:(lia)) as L16c; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av16_zlength cnt 16 ltac:(lia)) as LP.
  pose proof (av16_zlength w 288 ltac:(lia)) as L16w; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av16_zlength w 288 ltac:(lia)) as LP. pose proof (av32_zlength tb 1444 ltac:(lia)) as L32; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av32_zlength tb 1444 ltac:(lia)) as LP. pose proof (av16_zlength (tx_lens X) 320 ltac:(lia)) as L16l; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av16_zlength (tx_lens X) 320 ltac:(lia)) as LP.
  pose proof (itm_sort_k_len (tx_lens X) (tx_lofs X) sym o0 w0) as [LO LW]. fold o in LO. fold w in LW.
  pose proof (itm_sort_k_offs_ty (tx_lens X) (tx_lofs X) sym o0 w0 TYO0) as TYO. fold o in TYO.
  pose proof (itm_sort_k_work_range (tx_lens X) (tx_lofs X) sym o0 w0 TYW0) as TYW. fold w in TYW.
  set (l := arr_get (tx_lens X) (tx_lofs X + sym)). pose proof (TYL (tx_lofs X + sym)) as Rl. pose proof (L15 sym ltac:(lia)) as Rl15. fold l in Rl, Rl15.

  assert (TAIL : forall (m1 : mem) (y10 y11 y31 : word),
    ITSM X loc cnt (fst (itm_sort_k (tx_lens X) (tx_lofs X) (sym + 1) o0 w0)) (snd (itm_sort_k (tx_lens X) (tx_lofs X) (sym + 1) o0 w0)) tb m1 ->
    evt bsegs (sort_post X loc cnt (fst (itm_sort_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 w0)) (snd (itm_sort_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 w0)) tb root max min)
      (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) (wz (18446744073709551615 - (tx_Fr X + 96))) (wz 0) (wz (18446744073709551615 - tx_lensA X)) (wz (tx_usp X)) (wz (tx_spa X)) y10 y11
               (wz min) (wz (tx_bitsSh X)) (wz root) (wz max) (wz (tx_Fr X + 96)) (wz sym)
               (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB) (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X)) (wz (ity_code (tx_ty X))) (wz (tx_Fr X + 32)) x25
               (wz (shad (tx_Fr X))) (wz (tx_Fr X)) (wz 16) (wz (tx_codes X)) (wz 1) y31) (tx_F X) (wz PC_IT_SORTN) (tx_fc X) None m1 (seg_rom bsegs))).
  { intros m1 y10 y11 y31 SM1. pose proof SM1 as [LOC1 OFS1 CNT1 Gw1 Gc1 Gl1 ZC1 ZO1 MI1 MU1 WM1].
    unfold PC_IT_SORTN. zs. zs. br_cases KE.
    -
      replace (sym + 1) with (tx_codes X) in SM1 by lia.
      apply evt_done. unfold sort_post, PC_IT_TYPE. do 14 eexists. split; [reflexivity| exact SM1].
    - eapply (IH X loc cnt o0 w0 tb m1 (sym + 1)); [exact SM1| exact SZ| exact XO'| exact XR| lia| lia| exact TYO0| exact LO0| exact TYW0| exact LW0| exact TYL| exact L15| exact SOK]. }
  rewrite itm_sort_k_step in TAIL by lia. unfold sort_body in TAIL.
  rewrite (surjective_pairing (itm_sort_k (tx_lens X) (tx_lofs X) sym o0 w0)) in TAIL. fold o w l in TAIL.
  unfold PC_IT_SORT.

  zs. rewrite (shl1 sym). ustep PC_IT_TRAP. ustep PC_IT_TRAP. zs.
  zs. zs. zs. zs. if_false.
  pose proof (u16arr_read bsegs _ (il_As (tx_L X) + 168) (av16 (tx_lens X) 320) (tx_lofs X + sym) _ (wa (tx_lensA X + 2 * sym)) Gl
                (av16_nth (tx_lens X) 320 (tx_lofs X + sym) ltac:(lia)) ltac:(lia) ltac:(unfold tx_lensA; f_equal; lia)) as RD.
  zs. rewrite zx16_small by lia. clear RD. fold l. zs. br_cases K.
  -
    replace (l =? 0) with true in TAIL by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in TAIL.
    apply TAIL. split; assumption.
  - replace (l =? 0) with false in TAIL by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in TAIL.
    pose proof (TYO l) as Rol. set (ol := arr_get o l) in *.
    assert (Rol2 : ol < 288).
    { pose proof (itm_sort_ok_k_inv (tx_lens X) (tx_lofs X) o0 w0 288 sym ltac:(lia)
                    (itm_sort_ok_k_le (tx_lens X) (tx_lofs X) o0 288 (tx_codes X) (sym + 1) ltac:(lia) SOK)) as [_ B].
      fold o l in B. specialize (B ltac:(lia)). lia. }

    ustep PC_IT_TRAP. zs. rewrite (shl1 l). ustep PC_IT_TRAP. zs.
    zs. zs. zs. zs. if_false.
    pose proof (u16arr_read bsegs _ (tx_Fr X + 98) (av16s o 1 15) (l - 1) _ (wa (tx_Fr X + 96 + 2 * l)) OFS
                  (av16s_nth o 1 15 (l - 1) ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RD.
    replace (1 + (l - 1)) with l in RD by lia. fold ol in RD.
    zs. rewrite zx16_small by lia. clear RD. zs. zs. rewrite (shl1 ol). zs.

    pose proof (u16arr_store_ok bsegs _ (tx_Fr X + 98) (av16s o 1 15) (l - 1) (wa (tx_Fr X + 98 + 2 * (l - 1))) OFS
                  ltac:(rewrite av16s_length; lia) eq_refl) as SOK0.
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?wv)) _) =>
      let E := addr_expr a0 in
      pose proof (av16s_write m0 (tx_Fr X + 98) o 1 15 (l - 1) wv (wrap16 (ol + 1)) OFS ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(apply le2_wz_wrap16)) as OFS';
      unfold u16arr in OFS'; replace (tx_Fr X + 98 + 2 * (l - 1)) with E in OFS' by lia end.
    replace (1 + (l - 1)) with l in OFS' by lia.
    pose proof (av16s_zlength (arr_set o l (wrap16 (ol + 1))) 1 15 ltac:(lia)) as L16o'.
    clear OFS L16o. store_done. rename OFS' into OFS. try clear SOK0.

    ustep PC_IT_TRAP. zs. zs. rewrite xor_guard1 by lia. ustep PC_IT_TRAP. ustep PC_IT_TRAP. ustep PC_IT_TRAP. ustep PC_IT_TRAP.
    zs. zs. zs. zs. if_true.
    unfold PC_IT_SORTS.
    st16 Gw w 288 (il_As (tx_L X) + 808) ol (wrap16 sym) ltac:(apply le2_wz_wrap16).
    apply TAIL. split; try assumption.
Qed.

Lemma itab_sort : forall X loc cnt o0 w0 tb (m : mem) (root max min : Z)
    (x1 x5 x6 x7 x10 x11 x17 x28 x29 x30 x31 : word),
  ITSM X loc cnt o0 w0 tb m -> Z.of_nat (cells_size loc) = 112 ->   (* [B14]             14 cells at 1.4 (it_loc gains c16) *)
  itx_okA X -> itx_rtA RT Σ X -> (forall i, 0 <= arr_get o0 i < 65536) -> arr_len o0 = 16 -> ty16 w0 -> arr_len w0 = 288 -> ty16 (tx_lens X) ->
  (forall i, 0 <= i < tx_codes X -> arr_get (tx_lens X) (tx_lofs X + i) <= 15) ->
  snd (itm_sort_ok_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 288) = true ->
  evt bsegs (sort_post X loc cnt (fst (itm_sort_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 w0)) (snd (itm_sort_k (tx_lens X) (tx_lofs X) (tx_codes X) o0 w0)) tb root max min)
    (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) x10 x11
             (wz min) (wz (tx_bitsSh X)) (wz root) (wz max) (wz (tx_Fr X + 96)) x17
             (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB) (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X)) (wz (ity_code (tx_ty X))) (wz (tx_Fr X + 32)) (wz (tx_codes X))
             (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31) (tx_F X) (wz PC_IT_SORT0) (tx_fc X) None m (seg_rom bsegs)).
Proof using AF.
  intros until x31; intros SM SZ XO XR TYO0 LO0 TYW0 LW0 TYL L15 SOK.
  pose proof XO as XO'. destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  pose proof SM as [LOC OFS CNT Gw Gc Gl ZC ZO MI MU WM].
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  assert (ELA : tx_lensA X = il_As (tx_L X) + 168 + 2 * tx_lofs X) by reflexivity.
  assert (RLA : 0 < tx_lensA X /\ tx_lensA X + 2 * 320 < 2 ^ 62 /\ tx_lensA X mod 2 = 0) by (rewrite ELA; Z.div_mod_to_equations; lia).
  unfold PC_IT_SORT0. zs. br_cases K.
  -
    rewrite !itm_sort_k_0 by lia. cbn [fst snd].
    apply evt_done. unfold sort_post, PC_IT_TYPE. do 14 eexists. split; [reflexivity| exact SM].
  - ustep PC_IT_TRAP. zs. zs. rewrite (zb_lxor_ones (tx_Fr X + 96)) by lia. zs. al2 (tx_lensA X). zs. rewrite shl_32. zs. rewrite (zb_lxor_ones (tx_lensA X)) by lia. zs.
    zs. rewrite mul32_shr32 by lia. zs. replace (0 <? il_As (tx_L X) + 808) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z]. zs.
    eapply (itab_sort_loop (Z.to_nat (tx_codes X)) X loc cnt o0 w0 tb m 0);
      [cbv zeta; rewrite !itm_sort_k_0 by lia; cbn [fst snd]; exact SM| exact SZ| exact XO'| exact XR| lia| lia| exact TYO0| exact LO0| exact TYW0| exact LW0| exact TYL| exact L15| exact SOK].
Qed.
End SORT.
