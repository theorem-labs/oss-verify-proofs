(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* TWIN at zlib's DEFAULT allocator words, V class (                                , a copy of pc-inflate                        ): from                      md5                                 ; global table                     (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_itabA_head.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_itabA_head.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta b4bfc3d4cfcd2addcccd7066f2b7dafe *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.P.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_itab_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_itab_ldefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_itab_head.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ItableModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.ItableModel2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_itab_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_itabA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_itabA_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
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
Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Definition PC_IT_H1 : Z := 0xa5a8c.
Definition PC_IT_H2 : Z := 0xa5ab0.
Definition PC_IT_H3 : Z := 0xa5ab4.

Definition it_here_opA (ty : codetype) (work : arr) (w : Z) : Z :=
  if w + 1 <? it_match ty then 0 else if it_match ty <=? w then it_extra ty work (w - it_match ty) else 96.
Lemma code_pack_opA : forall ty wk w b v, code_pack (it_here_opA ty wk w) b v = code_pack (it_here_op ty wk w) b v.
Proof.
  intros. unfold it_here_opA, it_here_op, code_pack. destruct (_ <? _); [reflexivity|]. destruct (_ <=? _); [|reflexivity].
  rewrite !wrap8_mod, Z.mod_mod by lia. reflexivity.
Qed.
Lemma it_here_opA_range : forall ty wk w, ty16 wk -> 0 <= w < 65536 ->
  (it_match ty <= w -> w - it_match ty < it_ext_len ty 288) -> 0 <= it_here_opA ty wk w < 65536.
Proof.
  intros ty wk w TY Hw Hx. unfold it_here_opA. destruct (Z.ltb_spec (w + 1) (it_match ty)); [lia|].
  destruct (Z.leb_spec (it_match ty) w); [|lia]. apply it_extra_range; [exact TY| lia].
Qed.

Lemma shb_rd : forall (m : mem) E (b : byte) (a : word),
  bytes_at asegs m (shad (E + 1)) [b] -> E mod 2 = 0 -> 0 <= E -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes asegs m a 1 = Some [b].
Proof.
  intros m E b a HB HE E0 ->.
  apply (u8ro_read asegs m (shad (E + 1)) [b] 0 b); [exact HB| reflexivity| lia|].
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

Section HEAD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

(* [A14] g-residue 11-11: 1.4 stores base = extra = 0 for CODES, so the table facts hold for LENS / DISTS only; the
   walk reaches the reads only when w >= match, which a CODES table never does (    below) *)
Lemma acc_extra : forall X (m : mem), ART RT Σ m -> In (il_As (tx_L X), ZI_SIZE) (rt_live RT Σ) -> tx_ty X <> CODES ->
  acc asegs m (tx_extraA X) (2 * it_ext_len (tx_ty X) 288).
Proof using AF.
  intros X m HA IN NC. unfold tx_extraA, it_ext_len. pose proof (af_acc_lits RT AF Σ m HA) as L. unfold ACC_LITS in L.
  rewrite Forall_forall in L. revert NC. destruct (tx_ty X); intros NC.
  - exfalso; apply NC; reflexivity.
  - exact (L (Z_LEXT, 62) ltac:(unfold Z_LEXT; cbn; tauto)).
  - exact (L (Z_DEXT, 64) ltac:(unfold Z_DEXT; cbn; tauto)).
Qed.
Lemma acc_base : forall X (m : mem), ART RT Σ m -> In (il_As (tx_L X), ZI_SIZE) (rt_live RT Σ) -> tx_ty X <> CODES ->
  acc asegs m (tx_baseA X) (2 * it_ext_len (tx_ty X) 288).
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
  revert NC. destruct (tx_ty X); intros NC; [exfalso; apply NC; reflexivity| |].
  all: (split; [| split; [| split; [| split; [| split]]]]); try lia; Z.div_mod_to_equations; lia.
Qed.

Lemma itab_h3 : forall X root max cnt wk tb ms (huff len curr drop : Z)
    x22 x5 x6 x1 x10 x11 x15 x16 x17 x27 x21 x31 x28 x29 x7 s32 s64 s80,
  (* [A14] g-residue 11-11: 1.4 registers (l5 <-> l17, l6 <-> l7 against 1.3.1): drop in a7, len - drop in t1,
     huff >> drop - incr in t2 *)
  ITL X root max PC_IT_H3 (mkLS x22 x17 x1 x6 x10 x11 x15 x16 x5 x27 x21 x31 x28 x29 x7 s32 s64 s80) cnt wk tb ms ->
  x15 = wz len -> s80 = wz (2 ^ curr) -> x27 = wz huff -> x5 = wz drop ->
  itx_okA X -> 1 <= len <= 15 -> 0 <= drop <= len -> 0 <= huff < 65536 -> 0 <= curr <= 15 ->
  evt asegs (ITL X root max PC_IT_FILL
               (mkLS x22 x17 (wz (len - drop)) (wz (huff ≫ drop - 2 ^ (len - drop))) (wz (-1)) x11 x15 x16 x5 x27 (wz (- 2 ^ (len - drop)))
                     x31 (wz (2 ^ curr)) x29 x7 s32 s64 s80) cnt wk tb) ms.
Proof.
  intros until s80. intros HL E15 E80 E27 E5 XO Rlen Rdrop Rhuff Rcurr.
  itl_open HL. subst x15 s80 x27 x5. destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  pose proof (pow2_le15 (len - drop) ltac:(lia)) as Hp2. pose proof (pow2_le15 curr ltac:(lia)) as Hpc.
  pose proof (shiftr_le' huff drop ltac:(lia) ltac:(lia)) as Hs.
  unfold PC_IT_H3 at 1. zs. zs. zs. rewrite sllw_m1 by lia. zs. rewrite srlw_small' by lia. zs. zs.
  apply evt_done. unfold PC_IT_FILL. itl_close.
Qed.

Lemma itab_h2 : forall X root max cnt wk tb ms (huff sym len curr drop : Z)
    x22 x5 x6 x1 x10 x11 x15 x16 x17 x27 x21 x31 x28 x29 x7 s32 s64 s80,
  ITL X root max PC_IT_H2 (mkLS x22 x17 x1 x6 x10 x11 x15 x16 x5 x27 x21 x31 x28 x29 x7 s32 s64 s80) cnt wk tb ms ->
  x15 = wz len -> s80 = wz (2 ^ curr) -> x27 = wz huff -> x5 = wz drop -> x11 = wz (tx_baseA X + 2 * (arr_get wk sym - tx_match X)) ->
  itx_okA X -> 1 <= len <= 15 -> 0 <= drop <= len -> 0 <= huff < 65536 -> 0 <= curr <= 15 -> ty16 wk -> 0 <= sym < 288 ->
  tx_match X <= arr_get wk sym -> arr_get wk sym - tx_match X < it_ext_len (tx_ty X) 288 -> tx_ty X <> CODES ->
  evt asegs (fun ms' => exists x6',
    ITL X root max PC_IT_FILL
         (mkLS x22 x17 (wz (len - drop)) x6' (wz (-1)) x11 x15 x16 x5 x27 (wz (- 2 ^ (len - drop)))
               (wz (it_base (tx_ty X) wk (arr_get wk sym - tx_match X))) (wz (2 ^ curr)) x29 x7 s32 s64 s80) cnt wk tb ms'
    /\ x6' = wz (huff ≫ drop - 2 ^ (len - drop))) ms.
Proof.
  intros until s80. intros HL E15 E80 E27 E5 E11 XO Rlen Rdrop Rhuff Rcurr TYW Rsym M1 M2 NC. pose proof XO as XO'.
  itl_open HL. subst x11. destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  pose proof (base_read X m wk (arr_get wk sym - tx_match X) MI Gw ltac:(lia) NC) as RD.
  pose proof (it_base_range (tx_ty X) wk (arr_get wk sym - tx_match X) TYW ltac:(lia)) as Rb.
  unfold PC_IT_H2 at 1. zs. rewrite (zx16_small (it_base (tx_ty X) wk (arr_get wk sym - tx_match X))) by lia. clear RD.
  eapply evt_mono; [eapply itab_h3; [unfold PC_IT_H3; itl_close| exact E15| exact E80| exact E27| exact E5| exact XO'| lia| lia| lia| lia]|].
  cbv beta. intros ms' HL'. eexists. split; [exact HL'| reflexivity].
Qed.

Ltac chkA OK EVN :=
  let H0 := fresh "Hz" in let H1 := fresh "Hnz" in let H2 := fresh "Hroom" in
  destruct OK as [H0 | (H1 & H2)];
  [ rewrite H0; if_false
  | ifT; zs; zs; zs;
    lazymatch goal with |- context [Z.land ?E 7] =>
      let L7 := fresh "L7" in pose proof (land7_even1 E EVN ltac:(lia)) as L7; ifT_s end ].

Lemma itab_head : forall X root max cnt wk tb ms (huff sym len curr drop : Z)
    x22 x5 x6 x1 x10 x11 x15 x16 x17 x27 x21 x31 x28 x29 x7 s32 s64 s80,
  (* [A14] g-residue 11-11: 1.4 registers (l5 <-> l17, l6 <-> l7 against 1.3.1); t4 (l29, named x28 here) holds match
     at TRIP, so 1.4 has no ld a1,72(s1) before the compare *)
  ITL X root max PC_IT_TRIP (mkLS x22 x17 x1 x6 x10 x11 x15 x16 x5 x27 x21 x31 x28 x29 x7 s32 s64 s80) cnt wk tb ms ->
  x15 = wz len -> s80 = wz (2 ^ curr) -> x27 = wz huff -> x5 = wz drop -> x7 = wz sym -> x28 = wz (tx_match X) ->
  itx_okA X -> itx_rtA RT Σ X -> 0 <= sym < 288 -> 1 <= len <= 15 -> 0 <= drop <= len -> 0 <= huff < 65536 -> 0 <= curr <= 15 -> ty16 wk ->
  (let w := arr_get wk sym in it_match (tx_ty X) <= w -> w - it_match (tx_ty X) < it_ext_len (tx_ty X) 288) ->
  (* [A14] g-residue 11-11 (lext ruling (B)): for LENS the extra-table index is below 29 (ZA_itab_safe29.it_w29) *)
  (tx_ty X = LENS -> let w := arr_get wk sym in it_match (tx_ty X) <= w -> w - it_match (tx_ty X) < 29) ->
  (* [A14] ... and a CODES symbol is below match = 20, so 1.4's zero base / extra are never read *)
  (tx_ty X = CODES -> arr_get wk sym + 1 < 20) ->
  evt asegs (fun ms' => exists x6' x10' x11' x16' x17',
    ITL X root max PC_IT_FILL
        (mkLS (wz (it_here_opA (tx_ty X) wk (arr_get wk sym))) x17' (wz (len - drop)) x6' x10' x11' x15 x16' x5 x27 (wz (- 2 ^ (len - drop)))
              (wz (it_here_val (tx_ty X) wk (arr_get wk sym))) (wz (2 ^ curr)) x29 x7 s32 s64 s80) cnt wk tb ms'
    /\ x6' = wz (huff ≫ drop - 2 ^ (len - drop))) ms.
Proof using AF.
  intros until s80. intros HL E15 E80 E27 E5 E7 E28 XO XR Rsym Rlen Rdrop Rhuff Rcurr TYW Rext R29 R20. pose proof XO as XO'.
  cbv zeta in R29.
  itl_open HL. subst x7 x28. destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. itx_am AF XR.
  pose proof (TYW sym) as Rw. cbv zeta in Rext.
  assert (Rmt : 0 <= tx_match X <= 257) by (unfold tx_match; destruct (tx_ty X); cbn; lia).
  assert (Emt : tx_match X = it_match (tx_ty X)) by reflexivity.
  assert (REL : it_ext_len (tx_ty X) 288 <= 288) by (unfold it_ext_len; destruct (tx_ty X); lia).
  unfold PC_IT_TRIP. zs. zs. rewrite zext32_x2 by lia. zs.

  zs. zs. zs. zs. if_false.
  ld16 Gw wk 288 (il_As (tx_L X) + 808) sym ltac:(lia).
  set (w := arr_get wk sym) in *.
  zs. zs. br_cases K.
  -   zs. br_cases K2.
    +
      assert (NC : tx_ty X <> CODES).
      { intros EC. specialize (R20 EC). unfold tx_match in K2. rewrite EC in K2. cbn [it_match] in K2. lia. }
      pose proof (tables_even X XO' NC) as (EVe & EVb & Pe & Pb & He & Hb).
      specialize (Rext ltac:(unfold tx_match in K2; lia)).
      zs. zs. zs. rewrite zext32_x2 by lia. zs. zs.

      pose proof (acc_extra X m (AM m MU WM) IN NC) as ACe.
      destruct (ACe (2 * (w - tx_match X) + 1) ltac:(lia)) as (b1 & HB1 & OK1). clear ACe.
      replace (tx_extraA X + (2 * (w - tx_match X) + 1)) with (tx_extraA X + 2 * (w - tx_match X) + 1) in HB1, OK1 by lia.
      assert (BB1 : bv_unsigned b1 < 8) by (destruct OK1 as [H|H]; lia).
      assert (EV1 : (tx_extraA X + 2 * (w - tx_match X)) mod 2 = 0) by (clear - EVe Rmt K2; Z.div_mod_to_equations; lia).
      pose proof (shb_rd m (tx_extraA X + 2 * (w - tx_match X)) b1 _ HB1 EV1 ltac:(lia) eq_refl) as RD.
      zs. zs. zs. rewrite (sxb_small b1) by lia. clear RD. zs.
      chkA OK1 EV1.
      all: zs; zs; zs; zs; rewrite (hd_land32 (w - tx_match X)) by lia; rewrite (hd_shl1 (w - tx_match X)); rewrite ?land_ones64 by lia.

      all: pose proof (acc_base X m (AM m MU WM) IN NC) as ACb;
           destruct (ACb (2 * (w - tx_match X) + 1) ltac:(lia)) as (b2 & HB2 & OK2); clear ACb;
           replace (tx_baseA X + (2 * (w - tx_match X) + 1)) with (tx_baseA X + 2 * (w - tx_match X) + 1) in HB2, OK2 by lia;
           assert (BB2 : bv_unsigned b2 < 8) by (destruct OK2 as [H|H]; lia);
           assert (EV2 : (tx_baseA X + 2 * (w - tx_match X)) mod 2 = 0) by (clear - EVb Rmt K2; Z.div_mod_to_equations; lia);
           pose proof (shb_rd m (tx_baseA X + 2 * (w - tx_match X)) b2 _ HB2 EV2 ltac:(lia) eq_refl) as RD;
           zs; zs; zs; rewrite (sxb_small b2) by lia; clear RD.
      all: pose proof (extra_read X m wk (w - tx_match X) MI Gw ltac:(lia) ltac:(intros ELN; rewrite Emt; apply (R29 ELN); unfold tx_match in K2; lia) NC) as RD;
           pose proof (it_extra_range (tx_ty X) wk (w - tx_match X) TYW ltac:(lia)) as Rxe;
           zs; rewrite (zx16_small (it_extra (tx_ty X) wk (w - tx_match X))) by lia; clear RD; zs.
      all: chkA OK2 EV2.
      all: eapply evt_mono; [eapply itab_h2; [unfold PC_IT_H2; itl_close| exact E15| exact E80| exact E27| exact E5| reflexivity| exact XO'| lia| lia| lia| lia| exact TYW| lia| unfold tx_match in K2; lia| exact Rext| exact NC]|];
           cbv beta; intros ms' (x6' & HL' & E6'); do 5 eexists; split; [| exact E6'];
           unfold it_here_val, it_here_opA; fold w; unfold tx_match in K, K2;
           replace (w + 1 <? it_match (tx_ty X)) with false by (symmetry; apply Z.ltb_ge; lia);
           replace (it_match (tx_ty X) <=? w) with true by (symmetry; apply Z.leb_le; lia); exact HL'.
    +
      zs. zs. zs.
      eapply evt_mono; [eapply itab_h3; [unfold PC_IT_H3; itl_close| exact E15| exact E80| exact E27| exact E5| exact XO'| lia| lia| lia| lia]|].
      cbv beta. intros ms' HL'. do 5 eexists. split; [| reflexivity].
      unfold it_here_val, it_here_opA. fold w. unfold tx_match in K, K2.
      replace (w + 1 <? it_match (tx_ty X)) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (it_match (tx_ty X) <=? w) with false by (symmetry; apply Z.leb_gt; lia). exact HL'.
  -
    zs. zs.
    eapply evt_mono; [eapply itab_h3; [unfold PC_IT_H3; itl_close| exact E15| exact E80| exact E27| exact E5| exact XO'| lia| lia| lia| lia]|].
    cbv beta. intros ms' HL'. do 5 eexists. split; [| reflexivity].
    unfold it_here_val, it_here_opA. fold w. unfold tx_match in K.
    replace (w + 1 <? it_match (tx_ty X)) with true by (symmetry; apply Z.ltb_lt; lia). exact HL'.
Qed.

Lemma itab_incr_loop : forall n X root max cnt wk tb ms (huff c : Z)
    x22 x5 x6 x1 x10 x11 x15 x16 x17 x27 x21 x31 x28 x29 x7 s32 s64 s80,
  ITL X root max PC_IT_INCR (mkLS x22 x5 x6 x1 x10 x11 x15 x16 x17 x27 x21 x31 x28 x29 x7 s32 s64 s80) cnt wk tb ms ->
  x27 = wz huff -> x10 = wz c -> itx_okA X -> 0 <= huff < 65536 -> 0 <= c < 65536 -> c < 2 ^ Z.of_nat n ->
  evt asegs (ITL X root max PC_IT_HUFF
               (mkLS x22 x5 x6 x1 (wz (incr_rec huff n c ≫ 1)) (wz (incr_rec huff n c)) x15 (wz 0) x17 x27 x21 x31 x28 x29 x7 s32 s64 s80) cnt wk tb) ms.
Proof.
  induction n as [|n IH]; intros until s80; intros HL E27 E10 XO Rhuff Rc Rcn.
  all: itl_open HL; subst x27 x10; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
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
