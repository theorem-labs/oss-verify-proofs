(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                        md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                      md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_trip.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_trip.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_trip.v, source md5                                  *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_head.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_next.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_trip.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_exit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_head.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_fill.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_next.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_sub.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5A.A.ZA_itab_safe29.   (* [B14]             the lext (B) step bound, as the ASan 1.4 trip *)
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

Section TRIP.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Lemma itab_incr0 : forall X root max cnt wk tb ms (len : Z) x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104,
  ITL X root max PC_IT_INCR0 (mkLS x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104) cnt wk tb ms ->
  x25 = wz len -> itx_okA X -> 1 <= len <= 15 ->
  evt bsegs (ITL X root max PC_IT_INCR (mkLS x1 x5 x6 x7 (wz (2 ^ (len - 1))) (wz 1) x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104) cnt wk tb) ms.
Proof.
  intros until s104; intros HL E25 XO Rlen.
  itl_open HL; subst x25; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  pose proof (pow2_le15 (len - 1) ltac:(lia)) as Pl1.
  unfold PC_IT_INCR0 at 1. zs. zs. ustep PC_IT_TRAP. zs. zs. rewrite sllw_1 by lia. apply evt_done. unfold PC_IT_INCR. itl_close.
Qed.

Definition TREGS (X : itxA) (st : ItSt) (q : lscr) : Prop :=
  l25 q = wz (t_len st) /\ u96 q = wz (t_curr st) /\ l1 q = wz (il_As (tx_L X) + 1384 + 4 * t_next st) /\ l28 q = wz (t_huff st) /\
  l17 q = wz (t_drop st) /\ u88 q = wz (lowx (t_low st)) /\ u40 q = wz (t_used st) /\ u104 q = wz (t_sym st) /\
  l10 q = wz (il_As (tx_L X) + 808 + 2 * t_sym st) /\ l12 q = wz (t_len st - t_drop st).
Definition DREGS (X : itxA) (st : ItSt) (q : lscr) : Prop :=
  l1 q = wz (il_As (tx_L X) + 1384 + 4 * t_next st) /\ l28 q = wz (t_huff st) /\ u56 q = wz ((t_len st - t_drop st) * 256) /\ u40 q = wz (t_used st).

Definition LINV (X : itxA) (root : Z) (st : ItSt) : Prop :=
  (if t_drop st =? 0 then root else t_drop st) = root /\ 0 <= t_drop st <= 15 /\ (t_low st = 4294967295 \/ 0 <= t_low st < 65536) /\
  0 <= tx_table X <= t_next st /\
  ty16 (t_count st) /\ arr_len (t_count st) = 16 /\ ty32 (t_tbl st) /\ arr_len (t_tbl st) = 1444 /\ ty16 (t_work st) /\ arr_len (t_work st) = 288.

Definition trip_post (X : itxA) (root max : Z) (r : ItStep) : machine_state -> Prop :=
  fun ms' => match r with
  | ItCont st' => exists q', ITL X root max PC_IT_TRIP q' (t_count st') (t_work st') (t_tbl st') ms' /\ TREGS X st' q' /\ LINV X root st'
  | ItBreak st' => exists q', ITL X root max PC_IT_DONE q' (t_count st') (t_work st') (t_tbl st') ms' /\ DREGS X st' q' /\ LINV X root st'
                   /\ 0 <= t_huff st' < 65536 /\ 0 <= t_len st' - t_drop st' <= 15 /\ 0 <= t_used st' < 65536 /\ 0 <= t_next st' < 1444
  | ItFail st' => exists q', ITL X root max PC_IT_EPI q' (t_count st') (t_work st') (t_tbl st') ms' /\ l10 q' = wz 1 /\ LINV X root st'
  end.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- ty16 _ => fail | |- ty32 _ => fail end).

Lemma itab_trip : forall X root max st q ms,
  ITL X root max PC_IT_TRIP q (t_count st) (t_work st) (t_tbl st) ms -> TREGS X st q -> LINV X root st ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) -> 1 <= root <= 15 -> 1 <= max <= 15 ->
  it_trip_ok (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) 288 320 1444 st = true ->
  (forall st', it_step (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) st = ItCont st' ->
     it_trip_ok (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) 288 320 1444 st' = true) ->
  (* [B14]            (as g-residue's ASan 1.4 trip, lext ruling (B)): the LENS / CODES bound of this step *)
  ZA_itab_safe29.it_w29 (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) st = true ->
  evt bsegs (trip_post X root max (it_step (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) st)) ms.
Proof using AF.
  intros X root max st q ms HL HR HI XO XR IST0 Rroot Rmax TOK TOK2 W29.
  unfold ZA_itab_safe29.it_w29 in W29. cbn [x_ty itm_ctx] in W29.
  set (x := itm_ctx _ _ _ _ _ _) in *.
  pose proof (trip_ok_basic x _ _ _ st TOK) as (Bsym & Blen & Bdrop & Bcurr & Bhuff & Bnext & Bused & Bmin).
  pose proof (trip_ok_work x _ _ _ st TOK) as Bw. cbv zeta in Bw. destruct Bw as [Bw Bw3].
  pose proof (trip_ok_fill x _ _ _ st TOK) as Bfill. rewrite !Z.shiftl_1_l in Bfill.
  pose proof (trip_ok_next x _ _ _ st TOK) as Bnx. cbv zeta in Bnx.
  pose proof (trip_ok_sub x _ _ _ st TOK) as Bsub.
  destruct HR as (E25 & E96 & E1 & E28 & E17 & E88 & E40 & E104 & E10 & E12).
  destruct HI as (Hdp & Rdrop & Rlow & Rtab & TYC & LC & TYT & LT & TYW & LW).
  destruct st as [huff sym len next curr drop low used min count tbl work].
  destruct q as [x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104].
  cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_min t_count t_tbl t_work l1 l5 l6 l7 l10 l11 l12 l16 l17 l25 l28 l29 l30 l31 u40 u56 u88 u96 u104] in *.
  subst x. cbn [x_ty x_lens x_lens_ofs x_table x_root x_max x_mask itm_ctx] in *.
  pose proof (pow2_le15 (len - drop) ltac:(lia)) as Pld. pose proof (pow2_le15 curr ltac:(lia)) as Pcu.
  assert (Hhs : 0 <= huff ≫ drop <= huff) by (apply shiftr_le'; lia).
  assert (Hic : 2 ^ (len - drop) <= 2 ^ curr) by (apply Z.pow_le_mono_r; lia).
  assert (Rn1444 : next <= 1444) by lia.

  eapply evt_cut.
  { eapply (itab_head RT AF Σ); [exact HL| exact E12| exact E10| exact E1| exact E28| exact E17| exact E96| exact XO| exact XR| lia| lia| lia| lia| lia| lia| exact TYW| | |].
    - cbv zeta. intros Hm. apply Bw3; [apply Z.ltb_ge; lia| apply Z.leb_le; lia].
    - cbv zeta. intros ELN Hm. rewrite ELN in W29, Hm |- *. cbn [codetype_eqb it_match] in W29, Hm |- *.
      apply Bool.orb_prop in W29 as [W|W]; apply Z.ltb_lt in W; lia.
    - (* [B14] the CODES bound of this step (it_w29), for 1.4's zero CODES base / extra *)
      intros EC. rewrite EC in W29. cbn [codetype_eqb] in W29. apply Z.ltb_lt in W29. lia. }
  cbv beta. intros ms1 (y10 & y12 & y16 & HL1). clear HL.

  set (incr := 2 ^ (len - drop)) in *.
  set (j := Z.to_nat (2 ^ (curr - (len - drop)))).
  assert (Hj : Z.of_nat j * incr = 2 ^ curr).
  { subst j incr. rewrite Z2Nat.id by (apply Z.pow_nonneg; lia). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  assert (Hj1 : (1 <= j)%nat).
  { subst j. pose proof (Z.pow_le_mono_r 2 0 (curr - (len - drop)) ltac:(lia) ltac:(lia)) as P. change (2 ^ 0) with 1 in P. lia. }
  set (w := arr_get work sym) in *.
  set (here := code_pack (it_here_op (tx_ty X) work w) (len - drop) (it_here_val (tx_ty X) work w)).
  pose proof (it_here_op_range (tx_ty X) work w) as Rop.
  pose proof (it_here_val_range (tx_ty X) work w TYW Bw ltac:(intros Hm; apply Bw3; [apply Z.ltb_ge; lia| apply Z.leb_le; lia])) as Rval.
  eapply evt_cut.
  { eapply (itab_fill RT AF Σ j) with (hs := huff ≫ drop); [exact HL1| reflexivity| subst incr; reflexivity| subst incr; rewrite Hj; reflexivity| rewrite Hj; reflexivity| reflexivity| exact E1
     | exact XO| exact XR| exact Hj1| subst incr; reflexivity| lia| lia| lia| lia| lia| exact LT| exact TYT| exact Rop| exact Rval| reflexivity]. }
  cbv beta. intros ms2 (z6 & z7 & z10 & z12 & z16 & HL2). clear HL1. fold here in HL2.

  eapply evt_cut. { eapply itab_incr0; [exact HL2| exact E25| exact XO| lia]. }
  cbv beta. intros ms3 HL3. clear HL2.
  pose proof (pow2_le15 (len - 1) ltac:(lia)) as Pl1.
  eapply evt_cut.
  { eapply (itab_incr_loop 32); [exact HL3| exact E28| reflexivity| exact XO| lia| lia|].
    apply (Z.le_lt_trans _ (2 ^ 15)); [lia|]. apply Z.pow_lt_mono_r; cbn; lia. }
  cbv beta. intros ms4 HL4. clear HL3.
  rewrite <- (shl32_pow2' (len - 1)), <- it_incr_back_rec in HL4 by lia.

  pose proof (it_huff_next_range huff len Bhuff Blen) as Rh'.
  eapply evt_cut.
  { eapply (itab_nextsym RT AF Σ); [exact HL4| exact E25| exact E28| reflexivity| exact E104| exact XO| exact XR| exact IST0| reflexivity| lia| lia| lia| lia| exact TYW| exact TYC| exact LC|].
    cbv zeta. intros Hc Hm. exact (Bnx Hc Hm). }
  cbv beta. intros ms5 (v6 & v10 & v11 & v12 & v16 & HL5). clear HL4. cbv zeta in HL5.

  set (c := wrap16 (arr_get count len - 1)) in *.
  set (huff' := it_huff_next huff len) in *.
  set (tbl' := fill_iter here (huff ≫ drop) next incr j tbl) in *.
  set (len' := if (c =? 0) && negb (len =? max) then arr_get (tx_lens X) (tx_lofs X + arr_get work (sym + 1)) else len) in *.
  set (x := itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) in *.
  set (st0 := {| t_huff := huff; t_sym := sym; t_len := len; t_next := next; t_curr := curr; t_drop := drop; t_low := low; t_used := used;
                 t_min := min; t_count := count; t_tbl := tbl; t_work := work |}) in *.
  set (s1 := {| t_huff := huff'; t_sym := sym + 1; t_len := len'; t_next := next; t_curr := curr; t_drop := drop; t_low := low; t_used := used;
                t_min := 2 ^ curr; t_count := arr_set count len c; t_tbl := tbl'; t_work := work |}).
  assert (Ebrk : it_brk x st0 = (c =? 0) && (len =? max)) by reflexivity.
  assert (Est1 : it_st1 x st0 = s1).
  { subst s1 st0 x. unfold it_st1. cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_min t_count t_tbl t_work x_ty x_lens x_lens_ofs x_table x_root x_max x_mask itm_ctx].
    rewrite !shl32_pow2' by lia. fold incr. rewrite <- Hj. rewrite (it_fill_spec _ incr huff drop next j tbl Hj1 ltac:(lia) ltac:(lia)).
    rewrite Hj. subst here tbl'. fold w. rewrite code_pack_wrap8_bits. rewrite (wrap32_id (sym + 1)) by lia. reflexivity. }
  assert (Hlen' : 1 <= len' <= 15).
  { subst len'. destruct (Z.eqb_spec c 0) as [Ec|Ec]; cbn [andb]; [|lia]. destruct (Z.eqb_spec len max) as [Em|Em]; cbn [negb]; [lia|].
    destruct (Bnx Ec Em) as (_ & _ & _ & W4). exact W4. }
  assert (TYC' : ty16 (arr_set count len c)) by (apply ty16_set; [exact TYC| apply wrap16_ty]).
  assert (TYT' : ty32 tbl') by (apply fill_iter_ty; [apply code_pack_ty| exact TYT]).
  assert (LT' : arr_len tbl' = 1444) by (subst tbl'; rewrite fill_iter_len; exact LT).
  pose proof (pow2_root_bounds root Rroot) as Pr.
  assert (Emask : x_mask x = 2 ^ root - 1) by (subst x; cbn [x_mask itm_ctx]; rewrite itm_used_pow2 by lia; reflexivity).
  destruct (Sumbool.sumbool_of_bool ((c =? 0) && (len =? max))) as [EB|EB]; rewrite EB in Ebrk.
  -
    rewrite (it_step_brk x st0 s1 Est1 Ebrk).
    apply andb_prop in EB as [E1' E2']. rewrite E1', E2' in HL5. cbn [andb negb] in HL5.
    assert (El : len' = len) by (subst len'; rewrite E1', E2'; reflexivity).
    apply evt_done. subst s1. cbn [trip_post t_count t_work t_tbl t_huff t_len t_drop t_used t_next]. eexists. split; [exact HL5|]. split; [|split].
    + unfold DREGS. cbn [t_next t_huff t_len t_drop t_used l1 l28 u56 u40]. rewrite <- El in *. splits; assumption || reflexivity.
    + unfold LINV. cbn [t_drop t_low t_next t_count t_tbl t_work]. rewrite arr_len_set. splits; try assumption; lia.
    + rewrite El. splits; lia.
  - rewrite EB in HL5.
    eapply evt_mono.
    { eapply (itab_sub RT AF Σ); [exact HL5| reflexivity| exact E96| reflexivity| exact E1| reflexivity| exact E17| exact E88| exact E40| reflexivity| reflexivity| exact XO| exact XR| exact IST0
        | lia| lia| exact Hlen'| lia| exact Rh'| lia| lia| exact Hdp| lia| exact Rlow| lia| lia| exact TYC'| rewrite arr_len_set; exact LC| exact LT'| exact TYT'|].
      intros Hrl NEL ENT.
      assert (COND : (x_root x <? t_len s1) && negb (Z.land (t_huff s1) (x_mask x) =? t_low s1) = true).
      { rewrite Emask. subst x s1. cbn [x_root itm_ctx t_len t_huff t_low]. apply andb_true_intro. split; [apply Z.ltb_lt; exact Hrl| apply Bool.negb_true_iff, Z.eqb_neq; exact NEL]. }
      pose proof (it_step_sub x st0 s1 Est1 Ebrk COND) as ES. cbv zeta in ES. rewrite Emask in ES.
      subst s1. cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_min t_count t_tbl t_work] in ES. rewrite Hdp in ES.
      replace (x_max x) with max in ES by (subst x; reflexivity). replace (x_ty x) with (tx_ty X) in ES by (subst x; reflexivity).
      rewrite Z.shiftl_1_l, wrap32_id, ENT in ES.
      2:{ pose proof (curr_rec_bound (arr_set count len c) root max 16 (len' - root) (2 ^ (len' - root)) ltac:(lia) ltac:(lia) ltac:(lia)) as CB.
          rewrite <- it_subtable_curr_eq in CB by lia. pose proof (pow2_le15 (it_subtable_curr (arr_set count len c) len' root max) ltac:(lia)). lia. }
      destruct (Bsub _ ES ltac:(cbn [t_low]; left; exact NEL)) as (B1 & _ & _). cbn [t_low] in B1. replace (x_table x) with (tx_table X) in B1 by (subst x; reflexivity). exact B1. }
    cbv beta. intros ms6 P6. fold tbl' in P6. unfold sub_post in P6. cbv zeta in P6.
    destruct (Sumbool.sumbool_of_bool ((root <? len') && negb (Z.land huff' (2 ^ root - 1) =? low))) as [ES|ES]; rewrite ES in P6.
    +
      assert (COND : (x_root x <? t_len s1) && negb (Z.land (t_huff s1) (x_mask x) =? t_low s1) = true) by (rewrite Emask; subst x s1; exact ES).
      pose proof (it_step_sub x st0 s1 Est1 Ebrk COND) as EST. cbv zeta in EST. rewrite Emask in EST.
      subst s1. cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_min t_count t_tbl t_work] in EST. rewrite Hdp in EST.
      replace (x_max x) with max in EST by (subst x; reflexivity). replace (x_ty x) with (tx_ty X) in EST by (subst x; reflexivity).
      replace (x_table x) with (tx_table X) in EST by (subst x; reflexivity).
      set (curr' := it_subtable_curr (arr_set count len c) len' root max) in *.
      assert (Rc' : 1 <= curr' <= 15).
      { pose proof (curr_rec_bound (arr_set count len c) root max 16 (len' - root) (2 ^ (len' - root)) ltac:(lia) ltac:(lia) ltac:(lia)) as CB.
        rewrite <- it_subtable_curr_eq in CB by lia. apply andb_prop in ES as [ES1 _]. apply Z.ltb_lt in ES1. lia. }
      pose proof (pow2_le15 curr' ltac:(lia)) as Pc'.
      rewrite Z.shiftl_1_l, wrap32_id in EST by lia. rewrite EST. unfold used_post in P6. cbv zeta in P6.
      destruct (it_not_enough (tx_ty X) (used + 2 ^ curr')).
      *
        destruct P6 as (q' & HL6 & E10'). cbn [trip_post t_count t_work t_tbl]. exists q'. split; [exact HL6|]. split; [exact E10'|].
        unfold LINV. cbn [t_drop t_low t_next t_count t_tbl t_work]. rewrite arr_len_set.
        splits; try assumption; try lia. destruct (root =? 0); reflexivity.
      * destruct P6 as (w5 & w11 & w16 & w30 & w31 & HL6). cbn [trip_post t_count t_work t_tbl]. eexists. split; [exact HL6|]. split.
        -- unfold TREGS. cbn [t_len t_curr t_next t_huff t_drop t_low t_used t_sym l25 u96 l1 l28 l17 u88 u40 u104 l10 l12].
           pose proof (land_le_r huff' (2 ^ root - 1) ltac:(lia)).
           splits; try reflexivity. unfold lowx. replace (Z.land huff' (2 ^ root - 1) =? 4294967295) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
        -- unfold LINV. cbn [t_drop t_low t_next t_count t_tbl t_work]. rewrite !arr_len_set.
           pose proof (land_le_r huff' (2 ^ root - 1) ltac:(lia)).
           splits; try assumption; try lia. { destruct (root =? 0); reflexivity. } apply ty32_set; [exact TYT'| apply code_pack_ty].
    +
      assert (COND : (x_root x <? t_len s1) && negb (Z.land (t_huff s1) (x_mask x) =? t_low s1) = false) by (rewrite Emask; subst x s1; exact ES).
      rewrite (it_step_nosub x st0 s1 Est1 Ebrk COND). subst s1.
      destruct P6 as (w11 & w16 & HL6). cbn [trip_post t_count t_work t_tbl]. eexists. split; [exact HL6|]. split.
      * unfold TREGS. cbn [t_len t_curr t_next t_huff t_drop t_low t_used t_sym l25 u96 l1 l28 l17 u88 u40 u104 l10 l12]. splits; assumption || reflexivity.
      * unfold LINV. cbn [t_drop t_low t_next t_count t_tbl t_work]. rewrite !arr_len_set. splits; try assumption; lia.
Qed.

Lemma itab_loop : forall k X root max st q ms,
  ITL X root max PC_IT_TRIP q (t_count st) (t_work st) (t_tbl st) ms -> TREGS X st q -> LINV X root st ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) -> 1 <= root <= 15 -> 1 <= max <= 15 ->
  it_loop_ok k (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) 288 320 1444 st = true ->
  ZA_itab_safe29.it_loop29 k (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) st = true ->   (* [B14] lext (B) *)
  tx_call X = it_fin (tx_table X) root (tx_bits X) (it_loop_n (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) (Z.of_nat k) st) ->
  evt bsegs (itab_postA X) ms.
Proof using AF.
  induction k as [|k IH]; intros X root max st q ms HL HR HI XO XR IST0 Rroot Rmax OK L29 CALL; [discriminate OK|].
  set (x := itm_ctx _ _ _ _ _ _) in *.
  rewrite it_loop_ok_S in OK. apply andb_prop in OK as [TOK OK].
  rewrite ZA_itab_safe29.it_loop29_S in L29. apply andb_prop in L29 as [W29 L29].
  rewrite it_loop_n_step in CALL by lia. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) in CALL by lia.
  eapply evt_cut.
  { eapply itab_trip; [exact HL| exact HR| exact HI| exact XO| exact XR| exact IST0| exact Rroot| exact Rmax| exact TOK| | exact W29].
    intros st' ES. fold x in ES. rewrite ES in OK. destruct k as [|k']; [discriminate OK|]. rewrite it_loop_ok_S in OK. apply andb_prop in OK as [TOK' _]. exact TOK'. }
  cbv beta. intros ms1 TP. fold x in TP.
  pose proof (trip_ok_basic x _ _ _ st TOK) as (Bsym & Blen & Bdrop & Bcurr & Bhuff & Bnext & Bused & Bmin).
  pose proof (trip_ok_fill x _ _ _ st TOK) as Bfill. rewrite !Z.shiftl_1_l in Bfill.
  destruct (it_step x st) as [st'|st'|st'].
  -
    destruct TP as (q' & HL' & HR' & HI'). eapply IH; [exact HL'| exact HR'| exact HI'| exact XO| exact XR| exact IST0| exact Rroot| exact Rmax| exact OK| exact L29| exact CALL].
  -
    destruct TP as (q' & HL' & HR' & HI' & Rh & Rb & Ru & Rn). destruct q' as [x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104].
    destruct HR' as (E1 & E28 & E56 & E40). cbn [l1 l28 u56 u40] in E1, E28, E56, E40.
    destruct HI' as (_ & _ & _ & Rtab & _ & _ & TYT & LT & _ & LW).
    cbn [it_fin] in CALL.
    eapply (itab_done RT AF Σ); [exact HL'| exact E1| exact E28| exact E56| exact E40| exact XO| exact XR| exact IST0| exact Rroot| lia| lia| lia| lia| lia| | exact LW| exact LT| exact TYT| exact CALL].
    intros NE. revert OK. replace (t_huff st' =? 0) with false by (symmetry; apply Z.eqb_neq; exact NE). cbn [negb]. intros OK.
    apply andb_prop in OK as [_ OK]. apply Z.ltb_lt in OK. exact OK.
  -
    destruct TP as (q' & HL' & E10 & HI'). destruct HI' as (_ & _ & _ & _ & _ & _ & _ & LT & _ & LW).
    cbn [it_fin] in CALL.
    eapply itab_fail_exit; [exact HL'| exact E10| exact XO| exact IST0| exact LW| exact LT| exact CALL].
Qed.
End TRIP.
