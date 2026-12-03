(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                        md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                      md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_head.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_head.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_head.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 3fc659825a65c4a5ff6d46940439948c *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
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

Definition PC_IT_HX : Z := 0xa7c80.
Definition PC_IT_HV : Z := 0xa8438.

Lemma shb_rd : forall (m : mem) E (b : byte) (a : word),
  bytes_at bsegs m (shad (E + 1)) [b] -> E mod 2 = 0 -> 0 <= E -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes bsegs m a 1 = Some [b].
Proof.
  intros m E b a HB HE E0 ->.
  apply (u8ro_read bsegs m (shad (E + 1)) [b] 0 b); [exact HB| reflexivity| lia|].
  unfold wa, shad. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. f_equal. Z.div_mod_to_equations. lia.
Qed.
Lemma land7_even1 : forall E, E mod 2 = 0 -> 0 <= E -> Z.land E 7 + 1 = (E + 1) mod 8 /\ 0 <= Z.land E 7 <= 6.
Proof.
  intros E HE E0. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.
Lemma hd_land32 : forall x, 0 <= x < 4294967296 -> Z.land x 4294967295 = x.
Proof. intros x Hx. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma hd_shl1 : forall x, x ≪ 1 = 2 * x.
Proof. intros. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.
Lemma shl8 : forall x, x ≪ 8 = x * 256.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256. lia. Qed.
Lemma shl16 : forall x, x ≪ 16 = x * 65536.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 16) with 65536. lia. Qed.
Lemma lor_op_bits : forall op b, 0 <= op < 256 -> 0 <= b -> Z.lor op (b * 256) = b * 256 + op.
Proof. intros op b Ho Hb. rewrite Z.lor_comm. change 256 with (2 ^ 8). rewrite lor_hi_lo by lia. lia. Qed.
Lemma lor_val_lo : forall v lo, 0 <= lo < 65536 -> 0 <= v -> Z.lor (v * 65536) lo = v * 65536 + lo.
Proof. intros v lo Hl Hv. change 65536 with (2 ^ 16). apply lor_hi_lo; lia. Qed.

Section HEAD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

(* [B14]                       (as g-residue's ASan 1.4 head): 1.4 stores base = extra = 0 for CODES, so the table
   facts hold for LENS / DISTS only; the walk reaches the reads only when w >= match, which a CODES table never does *)
Lemma acc_extra : forall X (m : mem), ART RT Σ m -> In (il_As (tx_L X), ZI_SIZE) (rt_live RT Σ) -> tx_ty X <> CODES ->
  acc bsegs m (tx_extraA X) (2 * it_ext_len (tx_ty X) 288).
Proof using AF.
  intros X m HA IN NC. unfold tx_extraA, it_ext_len. pose proof (af_acc_lits RT AF Σ m HA) as L. unfold ACC_LITS in L.
  rewrite Forall_forall in L. revert NC. destruct (tx_ty X); intros NC.
  - exfalso; apply NC; reflexivity.
  - exact (L (Z_LEXT, 62) ltac:(unfold Z_LEXT; cbn; tauto)).
  - exact (L (Z_DEXT, 64) ltac:(unfold Z_DEXT; cbn; tauto)).
Qed.
Lemma acc_base : forall X (m : mem), ART RT Σ m -> In (il_As (tx_L X), ZI_SIZE) (rt_live RT Σ) -> tx_ty X <> CODES ->
  acc bsegs m (tx_baseA X) (2 * it_ext_len (tx_ty X) 288).
Proof using AF.
  intros X m HA IN NC. unfold tx_baseA, it_ext_len. pose proof (af_acc_lits RT AF Σ m HA) as L. unfold ACC_LITS in L.
  rewrite Forall_forall in L. revert NC. destruct (tx_ty X); intros NC.
  - exfalso; apply NC; reflexivity.
  - exact (L (Z_LBASE, 62) ltac:(unfold Z_LBASE; cbn; tauto)).
  - exact (L (Z_DBASE, 64) ltac:(unfold Z_DBASE; cbn; tauto)).
Qed.
Lemma tables_even : forall X, itx_okA X -> tx_ty X <> CODES -> tx_extraA X mod 2 = 0 /\ tx_baseA X mod 2 = 0 /\ 0 < tx_extraA X /\ 0 < tx_baseA X
  /\ tx_extraA X + 640 < 2 ^ 47 /\ tx_baseA X + 640 < 2 ^ 47.
Proof.
  intros X XO NC. pose proof (xo_As X XO) as (A0 & A16 & _ & A47). unfold tx_extraA, tx_baseA, Z_LEXT, Z_DEXT, Z_LBASE, Z_DBASE.
  revert NC. destruct (tx_ty X); intros NC; [exfalso; apply NC; reflexivity| |]; (split; [| split; [| split; [| split; [| split]]]]); try lia; Z.div_mod_to_equations; lia.
Qed.

Lemma itab_here : forall X root max cnt wk tb ms (huff len curr drop next opv val : Z)
    x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104,
  ITL X root max PC_IT_JOIN (mkLS x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104) cnt wk tb ms ->
  x12 = wz (len - drop) -> x6 = wz opv -> x10 = wz val -> x1 = wz (il_As (tx_L X) + 1384 + 4 * next) -> x28 = wz huff ->
  x17 = wz drop -> s96 = wz curr ->
  itx_okA X -> 1 <= len <= 15 -> 0 <= drop <= len -> 0 <= huff < 65536 -> 0 <= curr <= 15 -> 0 <= next <= 1444 -> 0 <= opv < 256 -> 0 <= val < 65536 ->
  evt bsegs (fun ms' => exists x10' x12' x16',
    ITL X root max PC_IT_FILL
        (mkLS x1 (wz (2 ^ curr)) (wz (huff ≫ drop + 2 ^ curr - 2 ^ (len - drop))) x7 x10' (wz (2 ^ curr)) x12' x16' x17 x25 x28
              (wz (val * 65536 + ((len - drop) * 256 + opv))) (wz 1) (wz (- 2 ^ (len - drop))) s40 (wz ((len - drop) * 256)) s88 s96 s104) cnt wk tb ms') ms.
Proof.
  intros until s104. intros HL E12 E6 E10 E1 E28 E17 E96 XO Rlen Rdrop Rhuff Rcurr Rnext Ropv Rval.
  itl_open HL. subst x12 x6 x10 x1 x28 x17 s96.
  destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  pose proof (pow2_le15 (len - drop) ltac:(lia)) as Hp2. pose proof (pow2_le15 curr ltac:(lia)) as Hpc.
  assert (Hhs : 0 <= huff ≫ drop <= huff) by (apply shiftr_le'; lia).
  unfold PC_IT_JOIN. zs. ustep PC_IT_TRAP. zs. zs. rewrite sllw_m1 by lia. zs. zs. zs. rewrite sllw_1 by lia. zs. rewrite srlw_small' by lia.
  zs. rewrite shl16. zs. rewrite shl8. zs. zs. rewrite lor_op_bits by lia. zs. zs. rewrite lor_val_lo by lia. zs. zs.
  replace (0 <? il_As (tx_L X) + 1384 + 4 * next) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
  zs. apply evt_done. do 3 eexists. unfold PC_IT_FILL. itl_close.
Qed.

Ltac chkA OK EVN :=
  let H0 := fresh "Hz" in let H1 := fresh "Hnz" in let H2 := fresh "Hroom" in
  destruct OK as [H0 | (H1 & H2)];
  [ rewrite H0; if_false
  | ifT; zs; zs; zs;
    (* [B14]             take E from EVN, not from the goal: at 1.4 the first slow path leaves (E1 & 7) + 1 in a7, which
       the second check does not overwrite, so the goal's first Z.land is the wrong one *)
    lazymatch type of EVN with ?E mod 2 = 0 =>
      let L7 := fresh "L7" in pose proof (land7_even1 E EVN ltac:(lia)) as L7; ifT_s end ].

Lemma itab_head : forall X root max cnt wk tb ms (huff sym len curr drop next : Z)
    x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104,
  ITL X root max PC_IT_TRIP (mkLS x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104) cnt wk tb ms ->
  x12 = wz (len - drop) -> x10 = wz (il_As (tx_L X) + 808 + 2 * sym) -> x1 = wz (il_As (tx_L X) + 1384 + 4 * next) -> x28 = wz huff ->
  x17 = wz drop -> s96 = wz curr ->
  itx_okA X -> itx_rtA RT Σ X -> 0 <= sym < 288 -> 1 <= len <= 15 -> 0 <= drop <= len -> 0 <= huff < 65536 -> 0 <= curr <= 15 -> 0 <= next <= 1444 -> ty16 wk ->
  (let w := arr_get wk sym in it_match (tx_ty X) <= w -> w - it_match (tx_ty X) < it_ext_len (tx_ty X) 288) ->
  (* [B14]            (as g-residue's ASan 1.4 head, lext ruling (B)): for LENS the extra-table index is below 29
     (ZA_itab_safe29.it_w29), and a CODES symbol is below match = 20, so 1.4's zero base / extra are never read *)
  (tx_ty X = LENS -> let w := arr_get wk sym in it_match (tx_ty X) <= w -> w - it_match (tx_ty X) < 29) ->
  (tx_ty X = CODES -> arr_get wk sym + 1 < 20) ->
  evt bsegs (fun ms' => exists x10' x12' x16',
    ITL X root max PC_IT_FILL
        (mkLS x1 (wz (2 ^ curr)) (wz (huff ≫ drop + 2 ^ curr - 2 ^ (len - drop))) x7 x10' (wz (2 ^ curr)) x12' x16' x17 x25 x28
              (wz (it_here_val (tx_ty X) wk (arr_get wk sym) * 65536 + ((len - drop) * 256 + it_here_op (tx_ty X) wk (arr_get wk sym))))
              (wz 1) (wz (- 2 ^ (len - drop))) s40 (wz ((len - drop) * 256)) s88 s96 s104) cnt wk tb ms') ms.
Proof using AF.
  intros until s104. intros HL E12 E10 E1 E28 E17 E96 XO XR Rsym Rlen Rdrop Rhuff Rcurr Rnext TYW Rext R29 R20. pose proof XO as XO'.
  cbv zeta in R29.
  itl_open HL. subst x10. destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. itx_am AF XR.
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  pose proof (TYW sym) as Rw. cbv zeta in Rext.
  assert (Rmt : 0 <= tx_match X <= 257) by (unfold tx_match; destruct (tx_ty X); cbn; lia).
  assert (Emt : tx_match X = it_match (tx_ty X)) by reflexivity.
  assert (REL : it_ext_len (tx_ty X) 288 <= 288) by (unfold it_ext_len; destruct (tx_ty X); lia).
  unfold PC_IT_TRIP. zs. ustep PC_IT_TRAP.

  zs. zs. zs. zs. if_false.
  ld16 Gw wk 288 (il_As (tx_L X) + 808) sym ltac:(lia).
  set (w := arr_get wk sym) in *.
  zs. zs. zs. br_cases K.
  -   zs. br_cases K2.
    +
      assert (NC : tx_ty X <> CODES).
      { intros EC. specialize (R20 EC). unfold tx_match in K2. rewrite EC in K2. cbn [it_match] in K2. lia. }
      pose proof (tables_even X XO' NC) as (EVe & EVb & Pe & Pb & He & Hb).
      specialize (Rext ltac:(unfold tx_match in K2; lia)).
      zs. zs. zs. rewrite zext32_x2 by lia.
      (* [B14]             1.4        ..       : extra from slot 16 (overflow check), the slot-56 flag for its null
         checks, then base from slot 48 (overflow, null); 1.4 has no alignment checks here. The flag is 1 off CODES. *)
      assert (FLD : tx_fLD X = 1) by (unfold tx_fLD; revert NC; destruct (tx_ty X); intros NC; [exfalso; apply NC; reflexivity| reflexivity| reflexivity]).
      (* the flag goes to 1 in the loaded registers only; LOC keeps tx_fLD X, which itl_close matches at the end *)
      zs. zs. ustep PC_IT_TRAP. zs. zs. rewrite ?FLD. zs. ustep PC_IT_TRAP. zs. rewrite ?FLD. ustep PC_IT_TRAP.
      zs. zs. ustep PC_IT_TRAP. ustep PC_IT_TRAP.

      pose proof (acc_extra X m (AM m MU WM) IN NC) as ACe.
      destruct (ACe (2 * (w - tx_match X) + 1) ltac:(lia)) as (b1 & HB1 & OK1). clear ACe.
      replace (tx_extraA X + (2 * (w - tx_match X) + 1)) with (tx_extraA X + 2 * (w - tx_match X) + 1) in HB1, OK1 by lia.
      assert (BB1 : bv_unsigned b1 < 8) by (destruct OK1 as [H|H]; lia).
      assert (EV1 : (tx_extraA X + 2 * (w - tx_match X)) mod 2 = 0) by (clear - EVe Rmt K2; Z.div_mod_to_equations; lia).
      pose proof (shb_rd m (tx_extraA X + 2 * (w - tx_match X)) b1 _ HB1 EV1 ltac:(lia) eq_refl) as RD.
      zs. zs. zs. rewrite (sxb_small b1) by lia. clear RD. zs.
      chkA OK1 EV1.

      all: zs; rewrite (hd_land32 (w - tx_match X)) by lia; zs; rewrite (hd_shl1 (w - tx_match X)); zs; zs.
      all: at_pc 0xa8424.

      all: pose proof (acc_base X m (AM m MU WM) IN NC) as ACb;
           destruct (ACb (2 * (w - tx_match X) + 1) ltac:(lia)) as (b2 & HB2 & OK2); clear ACb;
           replace (tx_baseA X + (2 * (w - tx_match X) + 1)) with (tx_baseA X + 2 * (w - tx_match X) + 1) in HB2, OK2 by lia;
           assert (BB2 : bv_unsigned b2 < 8) by (destruct OK2 as [H|H]; lia);
           assert (EV2 : (tx_baseA X + 2 * (w - tx_match X)) mod 2 = 0) by (clear - EVb Rmt K2; Z.div_mod_to_equations; lia);
           pose proof (shb_rd m (tx_baseA X + 2 * (w - tx_match X)) b2 _ HB2 EV2 ltac:(lia) eq_refl) as RD;
           zs; zs; zs; rewrite (sxb_small b2) by lia; clear RD.
      all: pose proof (extra_read X m wk (w - tx_match X) MI Gw ltac:(lia) ltac:(intros ELN; rewrite Emt; apply (R29 ELN); unfold tx_match in K2; lia) NC) as RD1;
           pose proof (it_extra_range (tx_ty X) wk (w - tx_match X) TYW ltac:(lia)) as Rxe;
           zs; cbv beta; rewrite bv8_unsigned_wrap; clear RD1; zs.
      all: chkA OK2 EV2.
      all: at_pc 0xa8438.
      all: pose proof (base_read X m wk (w - tx_match X) MI Gw ltac:(lia) NC) as RD2;
           zs; rewrite (zx16_small (it_base (tx_ty X) wk (w - tx_match X))) by (apply it_base_range; [exact TYW| lia]); clear RD2.
      all: pose proof (it_here_op_range (tx_ty X) wk w) as Rop; pose proof (it_here_val_range (tx_ty X) wk w TYW Rw ltac:(intros; lia)) as Rval.
      all: eapply (itab_here X root max cnt wk tb _ huff len curr drop next (it_here_op (tx_ty X) wk w) (it_here_val (tx_ty X) wk w));
        [unfold PC_IT_JOIN; itl_close| exact E12| | | exact E1| exact E28| exact E17| exact E96| exact XO'| lia| lia| lia| lia| lia| exact Rop| exact Rval];
        unfold it_here_val, it_here_op; unfold tx_match in K, K2;
        replace (w + 1 <? it_match (tx_ty X)) with false by (symmetry; apply Z.ltb_ge; lia);
        replace (it_match (tx_ty X) <=? w) with true by (symmetry; apply Z.leb_le; lia); [rewrite wrap8_mod; reflexivity| reflexivity].
    +
      zs. zs. zs.
      pose proof (it_here_op_range (tx_ty X) wk w) as Rop. pose proof (it_here_val_range (tx_ty X) wk w TYW Rw ltac:(unfold tx_match in K2; intros; lia)) as Rval.
      eapply (itab_here X root max cnt wk tb _ huff len curr drop next (it_here_op (tx_ty X) wk w) (it_here_val (tx_ty X) wk w));
        [unfold PC_IT_JOIN; itl_close| exact E12| | | exact E1| exact E28| exact E17| exact E96| exact XO'| lia| lia| lia| lia| lia| exact Rop| exact Rval];
        unfold it_here_val, it_here_op; unfold tx_match in K, K2;
        replace (w + 1 <? it_match (tx_ty X)) with false by (symmetry; apply Z.ltb_ge; lia);
        replace (it_match (tx_ty X) <=? w) with false by (symmetry; apply Z.leb_gt; lia); reflexivity.
  -
    zs. zs.
    pose proof (it_here_op_range (tx_ty X) wk w) as Rop. pose proof (it_here_val_range (tx_ty X) wk w TYW Rw ltac:(unfold tx_match in K; intros; lia)) as Rval.
    eapply (itab_here X root max cnt wk tb _ huff len curr drop next (it_here_op (tx_ty X) wk w) (it_here_val (tx_ty X) wk w));
      [unfold PC_IT_JOIN; itl_close| exact E12| | | exact E1| exact E28| exact E17| exact E96| exact XO'| lia| lia| lia| lia| lia| exact Rop| exact Rval];
      unfold it_here_val, it_here_op; unfold tx_match in K;
      replace (w + 1 <? it_match (tx_ty X)) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity.
Qed.

Lemma itab_incr_loop : forall n X root max cnt wk tb ms (huff c : Z)
    x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104,
  ITL X root max PC_IT_INCR (mkLS x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104) cnt wk tb ms ->
  x28 = wz huff -> x10 = wz c -> itx_okA X -> 0 <= huff < 65536 -> 0 <= c < 65536 -> c < 2 ^ Z.of_nat n ->
  evt bsegs (ITL X root max PC_IT_HUFF
               (mkLS x1 x5 x6 x7 (wz (incr_rec huff n c ≫ 1)) (wz (incr_rec huff n c)) (wz 0) x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104) cnt wk tb) ms.
Proof.
  induction n as [|n IH]; intros until s104; intros HL E28 E10 XO Rhuff Rc Rcn.
  all: itl_open HL; subst x28 x10; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  all: pose proof (land_range c huff ltac:(lia) ltac:(lia)) as Rl; pose proof (shiftr_le' c 1 ltac:(lia) ltac:(lia)) as Rs.
  all: unfold PC_IT_INCR at 1; zs; zs; zs; zs; rewrite srliw_small by lia; zs; br_cases K.
  - exfalso. cbn [Z.of_nat Z.pow_pos Z.pow] in Rcn. assert (c = 0) by lia. subst c. rewrite Z.land_0_l in K. lia.
  - cbn [Z.of_nat Z.pow_pos Z.pow] in Rcn. assert (c = 0) by lia. subst c. cbn [incr_rec]. change (0 ≫ 1) with 0.
    rewrite Z.land_0_l. apply evt_done. unfold PC_IT_HUFF. itl_close.
  -
    cbn [incr_rec]. rewrite (Z.land_comm huff c). replace (Z.land c huff =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    eapply IH; [unfold PC_IT_INCR; itl_close| reflexivity| reflexivity| split; assumption| lia| lia|].
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Rcn by lia. lia.
  - cbn [incr_rec]. rewrite (Z.land_comm huff c). replace (Z.land c huff =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb].
    rewrite K. apply evt_done. unfold PC_IT_HUFF. itl_close.
Qed.
End HEAD.
