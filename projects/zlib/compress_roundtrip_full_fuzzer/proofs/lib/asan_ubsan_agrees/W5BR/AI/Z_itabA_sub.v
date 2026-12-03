(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                       md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                     md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_sub.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_sub.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_sub.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_sub.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb c005aad47feff7f4b8a23583f075bb5a *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_sub.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_head.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_next.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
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

Lemma shr30_small : forall a, 0 <= a < 1073741824 -> a ≫ 30 = 0.
Proof. intros a Ha. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. change (2 ^ 30) with 1073741824. lia. Qed.
Lemma shl1 : forall x, x ≪ 1 = 2 * x.
Proof. intros. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.
Lemma shl2 : forall x, x ≪ 2 = 4 * x.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4. lia. Qed.
Lemma shl_32 : forall x, x ≪ 32 = x * 4294967296.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.
Lemma mul32_shr31 : forall x, 0 <= x -> (x * 4294967296) ≫ 31 = 2 * x.
Proof. intros x Hx. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 31) with 2147483648. Z.div_mod_to_equations. lia. Qed.
Lemma mul32_shr30 : forall x, 0 <= x -> (x * 4294967296) ≫ 30 = 4 * x.
Proof. intros x Hx. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 30) with 1073741824. Z.div_mod_to_equations. lia. Qed.
Lemma lor1_b2z : forall b, Z.lor 1 (Z.b2z b) = 1.
Proof. intros [|]; reflexivity. Qed.
Lemma lor0_b2z : forall b, Z.lor 0 (Z.b2z b) = Z.b2z b.
Proof. intros [|]; reflexivity. Qed.
Lemma ity_code_cases : forall ty, (ity_code ty = 0 /\ ty = CODES) \/ (ity_code ty = 1 /\ ty = LENS) \/ (ity_code ty = 2 /\ ty = DISTS).
Proof. intros [| |]; cbn; tauto. Qed.

Lemma sext_lowx : forall low, (low = 4294967295 \/ 0 <= low < 65536) -> bv_swrap 32 (Z.land (lowx low) 18446744073709551615 + 0) = lowx low.
Proof.
  intros low Hl. unfold lowx. destruct Hl as [-> | Hl].
  - rewrite Z.eqb_refl. reflexivity.
  - replace (low =? 4294967295) with false by (symmetry; apply Z.eqb_neq; lia). rewrite land_ones64 by lia. rewrite Z.add_0_r.
    apply bv_swrap32_id. change (2^31) with 2147483648. lia.
Qed.

Section SUB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Lemma itab_left : forall n X root max cnt wk tb ms (k dp lft : Z)
    x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104,
  ITL X root max PC_IT_LEFT (mkLS x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104) cnt wk tb ms ->
  x5 = wz lft -> x30 = wz (max - dp) -> x16 = wz dp -> x11 = wz k ->
  itx_okA X -> itx_rtA RT Σ X -> 0 <= dp <= k -> k < max -> max <= 15 -> 0 < lft <= 2 ^ k -> ty16 cnt -> arr_len cnt = 16 -> max - k <= Z.of_nat n ->
  evt bsegs (fun ms' => exists x5' x10' x11' x17',
    let c := fst (curr_rec cnt dp max n (k - dp) lft) in
    ITL X root max PC_IT_USED (mkLS x1 x5' x6 x7 x10' x11' x12 x16 x17' x25 x28 x29 (wz c) x31 s40 s56 s88 (wz c) s104) cnt wk tb ms') ms.
Proof using AF.
  induction n as [|n IH]; intros until s104; intros HL E17 E30 E16 E11 XO XR Rdp Rk Rmax Rlft TYC LC Rn; [lia|].
  (* [B14]             both versions keep lft in a7 through this block (                /                ), and a7
     is field l5's home at 1.4 (the a7 <-> t0 swap of ldefs' ITL), so lft is x5 here, not 1.3.1's x17 *)
  itl_open HL; subst x5 x30 x16 x11; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. itx_am AF XR.
  pose proof (TYC k) as Rck. pose proof (pow2_le15 k ltac:(lia)) as Pk.
  cbn [curr_rec]. rewrite curr_step_small' by lia. replace (k - dp + dp) with k by lia.
  replace (k <? max) with true by (symmetry; apply Z.ltb_lt; lia).
  unfold PC_IT_LEFT at 1. unfold cpl in LOC. zs. rewrite (shl1 k). zs. ustep PC_IT_TRAP. zs.
  zs. zs. zs. zs. if_false.
  ld16 CNT cnt 16 (tx_Fr X + 32) k ltac:(lia).
  zs. zs. br_sgtz KL.
  -
    replace (lft - arr_get cnt k <=? 0) with true by (symmetry; apply Z.leb_le; lia). cbn [fst].
    zs. zs. zs. ustep PC_IT_TRAP.
    apply evt_done. do 4 eexists. unfold PC_IT_USED, cpl. itl_close.
  -
    replace (lft - arr_get cnt k <=? 0) with false by (symmetry; apply Z.leb_gt; lia). cbn [fst snd].
    zs. rewrite srliw_small, shr30_small by lia. ustep PC_IT_TRAP. zs. zs. zs. br_cases KM.
    +
      replace ((lft - arr_get cnt k) ≪ 1) with (2 * (lft - arr_get cnt k)) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
      replace (k - dp + 1) with (k + 1 - dp) by lia.
      eapply IH; [unfold PC_IT_LEFT, cpl; itl_close| reflexivity| reflexivity| reflexivity| reflexivity| split; assumption| exact XR| lia| lia| lia| | exact TYC| exact LC| lia].
      rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia.
    +
      zs. zs. zs. ustep PC_IT_TRAP.
      replace (fst (curr_rec cnt dp max n (k - dp + 1) ((lft - arr_get cnt k) ≪ 1))) with (max - dp).
      2:{ destruct n as [|n']; cbn [curr_rec]; [cbn [fst]; lia|]. rewrite curr_step_small' by lia.
          replace (k - dp + 1 + dp <? max) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst]. lia. }
      apply evt_done. do 4 eexists. unfold PC_IT_USED, cpl. itl_close.
Qed.

Definition used_post (X : itxA) (root max : Z) (cnt wk tb : arr) (huff sym len next curr used low' c : Z) (x7 s56 : word) : machine_state -> Prop :=
  fun ms' =>
      let next' := next + 2 ^ curr in
      let used' := used + 2 ^ c in
      if it_not_enough (tx_ty X) used' then exists q', ITL X root max PC_IT_EPI q' cnt wk tb ms' /\ l10 q' = wz 1
      else exists x5' x11' x16' x30' x31',
        ITL X root max PC_IT_TRIP (mkLS (wz (il_As (tx_L X) + 1384 + 4 * next')) x5' (wz low') x7 (wz (il_As (tx_L X) + 808 + 2 * sym)) x11' (wz (len - root)) x16'
                                         (wz root) (wz len) (wz huff) (wz (sym * 4294967296)) x30' x31' (wz used') s56 (wz low') (wz c) (wz sym)) cnt wk
            (arr_set tb (tx_table X + low') (code_pack c root (next' - tx_table X))) ms'.

Lemma itab_used : forall X root max cnt wk tb ms (huff sym len next curr used low' c : Z)
    x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104,
  ITL X root max PC_IT_USED (mkLS x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104) cnt wk tb ms ->
  x16 = wz root -> x12 = wz (il_As (tx_L X) + 1384 + 4 * (next + 2 ^ curr)) -> x6 = wz low' -> s96 = wz c -> x25 = wz len -> s104 = wz sym ->
  x29 = wz (sym * 4294967296) -> s40 = wz used -> x28 = wz huff ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) ->
  1 <= root <= 15 -> 1 <= len <= 15 -> 0 <= curr <= 15 -> 0 <= c <= 15 -> 0 <= huff < 65536 -> 0 <= used < 65536 -> 0 <= sym <= 288 ->
  0 <= low' < 65536 -> 0 <= tx_table X <= next -> next <= 1444 -> arr_len tb = 1444 -> ty32 tb ->
  (it_not_enough (tx_ty X) (used + 2 ^ c) = false -> 0 <= tx_table X + low' < 1444) ->
  evt bsegs (used_post X root max cnt wk tb huff sym len next curr used low' c x7 s56) ms.
Proof using AF.
  intros until s104; intros HL E16 E12 E6 E96 E25 E104 E29 E40 E28 XO XR IST0 Rroot Rlen Rcurr Rc Rhuff Rused Rsym Rlow Rtab Rroom LT TYT ENT.
  pose proof XO as XO'.
  itl_open HL; subst x16 x12 x6 s96 x25 s104 x29 s40 x28; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. itx_am AF XR.
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  pose proof (pow2_le15 c ltac:(lia)) as Pc. pose proof (pow2_le15 curr ltac:(lia)) as Pcu.
  unfold used_post. cbv zeta.

  assert (STEP1 : forall (P : Prop),
    (it_not_enough (tx_ty X) (used + 2 ^ c) = false -> P) -> True) by (intros; exact I). clear STEP1.
  unfold PC_IT_USED at 1. destruct (ity_code_cases (tx_ty X)) as [[EC TY]|[[EC TY]|[EC TY]]]; rewrite EC.
  -
    assert (EN : it_not_enough (tx_ty X) (used + 2 ^ c) = false) by (rewrite TY; reflexivity). rewrite EN in *.
    zs. zs. zs. replace (0 <? 18446744073709551615) with true by reflexivity.
    zs. zs. rewrite sllw_1 by lia. zs. zs. rewrite (Z.add_comm (2 ^ c) used). zs. zs. rewrite lor1_b2z.
    zs. br_false. zs. zs. zs. zs. zs. replace (18446744073709551614 <? 1) with false by reflexivity. cbn [Z.b2z Z.land].
    zs. br_false. specialize (ENT eq_refl).

    all: pose proof (isA_munch haII bsegs (tx_m0 X) m _ _ _ (ist_A _ _ _ _ _ IST0) MU (W1_apart_A X XO')) as GA;
         unfold isA, isA_cells in GA; change (is_next (tx_s X)) with (tx_table X) in GA.
    all: zs; zs; zs; zs; if_false; zs; zs; zs; rewrite shl2; zs; ustep PC_IT_TRAP; zs; zs; zs; ustep PC_IT_TRAP; ustep PC_IT_TRAP; zs; ustep PC_IT_TRAP.
    all: set (idx := tx_table X + low'); set (A := il_As (tx_L X) + 1384) in *;
         pose proof (TYT idx) as Rc0; pose proof (av32_zlength tb 1444 ltac:(lia)) as L32; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av32_zlength tb 1444 ltac:(lia)) as LP.

    all: zs; zs; zs; zs; if_false; zs.
    all: pose proof (u32arr_store_ok_part _ A (av32 tb 1444) idx 0 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
    all: zstep.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
        let E := addr_expr a0 in
        pose proof (av32_put_b0 m0 A tb 1444 idx w c Gc ltac:(lia) ltac:(lia) Rc0 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
        replace (A + 4 * idx) with E in Gc' by lia end.
    all: clear Gc L32; store_done; try clear SOK; rename Gc' into Gc.
    all: pose proof (av32_zlength (arr_set tb idx (put_b0 (arr_get tb idx) c)) 1444 ltac:(lia)) as L32; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av32_zlength (arr_set tb idx (put_b0 (arr_get tb idx) c)) 1444 ltac:(lia)) as LP;
         pose proof (put_b0_range (arr_get tb idx) c Rc0) as Rc1.

    all: ustep PC_IT_TRAP; zs; zs; zs; zs; zs; if_false.
    all: pose proof (u32arr_store_ok_part _ A _ idx 1 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
    all: zstep.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
        let E := addr_expr a0 in
        pose proof (av32_put_b1 m0 A tb 1444 idx _ w root Gc ltac:(lia) ltac:(lia) Rc1 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
        replace (A + 4 * idx + 1) with E in Gc' by lia end.
    all: clear Gc L32; store_done; try clear SOK; rename Gc' into Gc.
    all: pose proof (av32_zlength (arr_set tb idx (put_b1 (put_b0 (arr_get tb idx) c) root)) 1444 ltac:(lia)) as L32; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av32_zlength (arr_set tb idx (put_b1 (put_b0 (arr_get tb idx) c) root)) 1444 ltac:(lia)) as LP;
         pose proof (put_b1_range _ root Rc1) as Rc2.

    all: zs; zs; zs; zs; zs; if_false; zs; zs.
    all: match goal with |- context [wz (?d ≫ 2)] =>
      replace (d ≫ 2) with (next + 2 ^ curr - tx_table X) by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; Z.div_mod_to_equations; lia) end.
    all: pose proof (u32arr_store_ok_part _ A _ idx 2 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
    all: zstep.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
        let E := addr_expr a0 in
        pose proof (av32_put_h1 m0 A tb 1444 idx _ w (next + 2 ^ curr - tx_table X) Gc ltac:(lia) ltac:(lia) Rc2 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
        replace (A + 4 * idx + 2) with E in Gc' by lia end.
    all: clear Gc L32; store_done; try clear SOK; rename Gc' into Gc.
    all: rewrite put3_pack in Gc; clear Rc0 Rc1 Rc2.
    all: pose proof (av32_zlength (arr_set tb idx (code_pack c root (next + 2 ^ curr - tx_table X))) 1444 ltac:(lia)) as L32; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av32_zlength (arr_set tb idx (code_pack c root (next + 2 ^ curr - tx_table X))) 1444 ltac:(lia)) as LP.

    all: zs; zs; zs; zs; rewrite mul32_shr31 by lia; zs; zs; zs; zs; unfold cpl in *; ustep PC_IT_TRAP.
    all: apply evt_done; do 5 eexists; unfold PC_IT_TRIP; subst idx A; itl_close.
  -
    assert (EN : it_not_enough (tx_ty X) (used + 2 ^ c) = (852 <? used + 2 ^ c)) by (rewrite TY; reflexivity). rewrite EN in *.
    zs. zs. zs. replace (0 <? 0) with false by reflexivity.
    zs. zs. rewrite sllw_1 by lia. zs. zs. rewrite (Z.add_comm (2 ^ c) used). zs. zs. rewrite lor0_b2z.
    zs. br_cases K5.
    {
      replace (852 <? used + 2 ^ c) with true by (symmetry; apply Z.ltb_lt; lia).
      apply evt_done. cbv beta. eexists (mkLS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). split; [unfold PC_IT_EPI; itl_close| reflexivity]. }
    replace (852 <? used + 2 ^ c) with false in * by (symmetry; apply Z.ltb_ge; lia).
    zs. zs. zs. replace (18446744073709551615 <? 1) with false by reflexivity. zs. zs. cbn [Z.b2z Z.land].
    zs. br_false. specialize (ENT eq_refl).

    all: pose proof (isA_munch haII bsegs (tx_m0 X) m _ _ _ (ist_A _ _ _ _ _ IST0) MU (W1_apart_A X XO')) as GA;
         unfold isA, isA_cells in GA; change (is_next (tx_s X)) with (tx_table X) in GA.
    all: zs; zs; zs; zs; if_false; zs; zs; zs; rewrite shl2; zs; ustep PC_IT_TRAP; zs; zs; zs; ustep PC_IT_TRAP; ustep PC_IT_TRAP; zs; ustep PC_IT_TRAP.
    all: set (idx := tx_table X + low'); set (A := il_As (tx_L X) + 1384) in *;
         pose proof (TYT idx) as Rc0; pose proof (av32_zlength tb 1444 ltac:(lia)) as L32; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av32_zlength tb 1444 ltac:(lia)) as LP.

    all: zs; zs; zs; zs; if_false; zs.
    all: pose proof (u32arr_store_ok_part _ A (av32 tb 1444) idx 0 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
    all: zstep.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
        let E := addr_expr a0 in
        pose proof (av32_put_b0 m0 A tb 1444 idx w c Gc ltac:(lia) ltac:(lia) Rc0 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
        replace (A + 4 * idx) with E in Gc' by lia end.
    all: clear Gc L32; store_done; try clear SOK; rename Gc' into Gc.
    all: pose proof (av32_zlength (arr_set tb idx (put_b0 (arr_get tb idx) c)) 1444 ltac:(lia)) as L32; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av32_zlength (arr_set tb idx (put_b0 (arr_get tb idx) c)) 1444 ltac:(lia)) as LP;
         pose proof (put_b0_range (arr_get tb idx) c Rc0) as Rc1.

    all: ustep PC_IT_TRAP; zs; zs; zs; zs; zs; if_false.
    all: pose proof (u32arr_store_ok_part _ A _ idx 1 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
    all: zstep.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
        let E := addr_expr a0 in
        pose proof (av32_put_b1 m0 A tb 1444 idx _ w root Gc ltac:(lia) ltac:(lia) Rc1 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
        replace (A + 4 * idx + 1) with E in Gc' by lia end.
    all: clear Gc L32; store_done; try clear SOK; rename Gc' into Gc.
    all: pose proof (av32_zlength (arr_set tb idx (put_b1 (put_b0 (arr_get tb idx) c) root)) 1444 ltac:(lia)) as L32; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av32_zlength (arr_set tb idx (put_b1 (put_b0 (arr_get tb idx) c) root)) 1444 ltac:(lia)) as LP;
         pose proof (put_b1_range _ root Rc1) as Rc2.

    all: zs; zs; zs; zs; zs; if_false; zs; zs.
    all: match goal with |- context [wz (?d ≫ 2)] =>
      replace (d ≫ 2) with (next + 2 ^ curr - tx_table X) by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; Z.div_mod_to_equations; lia) end.
    all: pose proof (u32arr_store_ok_part _ A _ idx 2 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
    all: zstep.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
        let E := addr_expr a0 in
        pose proof (av32_put_h1 m0 A tb 1444 idx _ w (next + 2 ^ curr - tx_table X) Gc ltac:(lia) ltac:(lia) Rc2 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
        replace (A + 4 * idx + 2) with E in Gc' by lia end.
    all: clear Gc L32; store_done; try clear SOK; rename Gc' into Gc.
    all: rewrite put3_pack in Gc; clear Rc0 Rc1 Rc2.
    all: pose proof (av32_zlength (arr_set tb idx (code_pack c root (next + 2 ^ curr - tx_table X))) 1444 ltac:(lia)) as L32; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av32_zlength (arr_set tb idx (code_pack c root (next + 2 ^ curr - tx_table X))) 1444 ltac:(lia)) as LP.

    all: zs; zs; zs; zs; rewrite mul32_shr31 by lia; zs; zs; zs; zs; unfold cpl in *; ustep PC_IT_TRAP.
    all: apply evt_done; do 5 eexists; unfold PC_IT_TRIP; subst idx A; itl_close.
  -
    assert (EN : it_not_enough (tx_ty X) (used + 2 ^ c) = (592 <? used + 2 ^ c)) by (rewrite TY; reflexivity). rewrite EN in *.
    zs. zs. zs. replace (0 <? 1) with true by reflexivity.
    zs. zs. rewrite sllw_1 by lia. zs. zs. rewrite (Z.add_comm (2 ^ c) used). zs. zs. rewrite lor1_b2z.
    zs. br_false. zs. zs. zs. replace (0 <? 1) with true by reflexivity. zs. zs.
    destruct (Z.ltb_spec (used + 2 ^ c) 593) as [K6|K6].
    2:{
      replace (used + 2 ^ c <? 593) with false by (symmetry; apply Z.ltb_ge; lia). change (Z.land (Z.b2z true) (Z.lxor (Z.b2z false) 1)) with 1. zs. br_true.
      replace (592 <? used + 2 ^ c) with true by (symmetry; apply Z.ltb_lt; lia).
      apply evt_done. cbv beta. eexists (mkLS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). split; [unfold PC_IT_EPI; itl_close| reflexivity]. }
    replace (used + 2 ^ c <? 593) with true by (symmetry; apply Z.ltb_lt; lia). change (Z.land (Z.b2z true) (Z.lxor (Z.b2z true) 1)) with 0. zs. br_false.
    replace (592 <? used + 2 ^ c) with false in * by (symmetry; apply Z.ltb_ge; lia). specialize (ENT eq_refl).

    all: pose proof (isA_munch haII bsegs (tx_m0 X) m _ _ _ (ist_A _ _ _ _ _ IST0) MU (W1_apart_A X XO')) as GA;
         unfold isA, isA_cells in GA; change (is_next (tx_s X)) with (tx_table X) in GA.
    all: zs; zs; zs; zs; if_false; zs; zs; zs; rewrite shl2; zs; ustep PC_IT_TRAP; zs; zs; zs; ustep PC_IT_TRAP; ustep PC_IT_TRAP; zs; ustep PC_IT_TRAP.
    all: set (idx := tx_table X + low'); set (A := il_As (tx_L X) + 1384) in *;
         pose proof (TYT idx) as Rc0; pose proof (av32_zlength tb 1444 ltac:(lia)) as L32; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av32_zlength tb 1444 ltac:(lia)) as LP.

    all: zs; zs; zs; zs; if_false; zs.
    all: pose proof (u32arr_store_ok_part _ A (av32 tb 1444) idx 0 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
    all: zstep.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
        let E := addr_expr a0 in
        pose proof (av32_put_b0 m0 A tb 1444 idx w c Gc ltac:(lia) ltac:(lia) Rc0 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
        replace (A + 4 * idx) with E in Gc' by lia end.
    all: clear Gc L32; store_done; try clear SOK; rename Gc' into Gc.
    all: pose proof (av32_zlength (arr_set tb idx (put_b0 (arr_get tb idx) c)) 1444 ltac:(lia)) as L32; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av32_zlength (arr_set tb idx (put_b0 (arr_get tb idx) c)) 1444 ltac:(lia)) as LP;
         pose proof (put_b0_range (arr_get tb idx) c Rc0) as Rc1.

    all: ustep PC_IT_TRAP; zs; zs; zs; zs; zs; if_false.
    all: pose proof (u32arr_store_ok_part _ A _ idx 1 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
    all: zstep.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
        let E := addr_expr a0 in
        pose proof (av32_put_b1 m0 A tb 1444 idx _ w root Gc ltac:(lia) ltac:(lia) Rc1 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
        replace (A + 4 * idx + 1) with E in Gc' by lia end.
    all: clear Gc L32; store_done; try clear SOK; rename Gc' into Gc.
    all: pose proof (av32_zlength (arr_set tb idx (put_b1 (put_b0 (arr_get tb idx) c) root)) 1444 ltac:(lia)) as L32; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av32_zlength (arr_set tb idx (put_b1 (put_b0 (arr_get tb idx) c) root)) 1444 ltac:(lia)) as LP;
         pose proof (put_b1_range _ root Rc1) as Rc2.

    all: zs; zs; zs; zs; zs; if_false; zs; zs.
    all: match goal with |- context [wz (?d ≫ 2)] =>
      replace (d ≫ 2) with (next + 2 ^ curr - tx_table X) by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; Z.div_mod_to_equations; lia) end.
    all: pose proof (u32arr_store_ok_part _ A _ idx 2 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
    all: zstep.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
        let E := addr_expr a0 in
        pose proof (av32_put_h1 m0 A tb 1444 idx _ w (next + 2 ^ curr - tx_table X) Gc ltac:(lia) ltac:(lia) Rc2 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
        replace (A + 4 * idx + 2) with E in Gc' by lia end.
    all: clear Gc L32; store_done; try clear SOK; rename Gc' into Gc.
    all: rewrite put3_pack in Gc; clear Rc0 Rc1 Rc2.
    all: pose proof (av32_zlength (arr_set tb idx (code_pack c root (next + 2 ^ curr - tx_table X))) 1444 ltac:(lia)) as L32; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av32_zlength (arr_set tb idx (code_pack c root (next + 2 ^ curr - tx_table X))) 1444 ltac:(lia)) as LP.

    all: zs; zs; zs; zs; rewrite mul32_shr31 by lia; zs; zs; zs; zs; unfold cpl in *; ustep PC_IT_TRAP.
    all: apply evt_done; do 5 eexists; unfold PC_IT_TRIP; subst idx A; itl_close.
Qed.

Definition PC_IT_SUB2 : Z := 0xa8628.

Lemma itab_sub2 : forall X root max cnt wk tb ms (huff sym len next curr used low' : Z)
    x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104,
  ITL X root max PC_IT_SUB2 (mkLS x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104) cnt wk tb ms ->
  x16 = wz root -> x25 = wz len -> x5 = wz (2 ^ curr) -> x1 = wz (il_As (tx_L X) + 1384 + 4 * next) -> x28 = wz huff -> x6 = wz low' ->
  s40 = wz used -> s104 = wz sym -> x29 = wz (sym * 4294967296) ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) ->
  1 <= root <= 15 -> 1 <= max <= 15 -> root < len <= 15 -> 0 <= curr <= 15 -> 0 <= huff < 65536 -> 0 <= used < 65536 -> 0 <= sym <= 288 ->
  0 <= low' < 65536 -> 0 <= tx_table X <= next -> next <= 1444 -> ty16 cnt -> arr_len cnt = 16 -> arr_len tb = 1444 -> ty32 tb ->
  (it_not_enough (tx_ty X) (used + 2 ^ it_subtable_curr cnt len root max) = false -> 0 <= tx_table X + low' < 1444) ->
  evt bsegs (used_post X root max cnt wk tb huff sym len next curr used low' (it_subtable_curr cnt len root max) x7 s56) ms.
Proof using AF.
  intros until s104; intros HL E16 E25 E5 E1 E28 E6 E40 E104 E29 XO XR IST0 Rroot Rmax Rlen Rcurr Rhuff Rused Rsym Rlow Rtab Rroom TYC LC LT TYT SUBOK.
  pose proof XO as XO'.
  itl_open HL; subst x16 x25 x5 x1 x28 x6 s40 s104 x29; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  pose proof (pow2_le15 (len - root) ltac:(lia)) as Plr. pose proof (pow2_le15 curr ltac:(lia)) as Pcu.
  rewrite it_subtable_curr_eq in * by lia.
  pose proof (curr_rec_bound cnt root max 16 (len - root) (2 ^ (len - root)) ltac:(lia) ltac:(lia) ltac:(lia)) as CB.
  unfold PC_IT_SUB2 at 1. ustep PC_IT_TRAP. zs. rewrite shl_32. zs. rewrite mul32_shr30 by lia. zs. ustep PC_IT_TRAP. ustep PC_IT_TRAP.
  zs. zs. zs. ustep PC_IT_TRAP. zs. br_cases K4.
  -
    revert CB SUBOK. cbn [curr_rec]. rewrite curr_step_small' by lia. replace (len - root + root <? max) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst].
    intros CB SUBOK.
    eapply itab_used; [unfold PC_IT_USED; itl_close| treg..| exact XO'| exact XR| exact IST0| | | | | | | | | | | exact LT| exact TYT| exact SUBOK]; lia.
  -
    zs. zs. zs. rewrite sllw_1 by lia. zs. zs.
    eapply evt_cut.
    { eapply (itab_left 16); [unfold PC_IT_LEFT; itl_close| reflexivity| treg| reflexivity| reflexivity| exact XO'| exact XR| lia| lia| lia| | exact TYC| exact LC| cbn; lia].
      pose proof (pow2_le15 len ltac:(lia)). split; [lia|]. apply Z.pow_le_mono_r; lia. }
    cbv beta. intros ms1 (x5' & x10' & x11' & x17' & HL1). cbv zeta in HL1.
    eapply itab_used; [exact HL1| treg..| exact XO'| exact XR| exact IST0| | | | | | | | | | | exact LT| exact TYT| exact SUBOK]; lia.
Qed.

Lemma itab_reent : forall X root max cnt wk tb ms (sym len drop low : Z) x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104,
  ITL X root max PC_IT_REENT (mkLS x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104) cnt wk tb ms ->
  x17 = wz drop -> x11 = wz (lowx low) -> x25 = wz len -> x29 = wz (sym * 4294967296) -> s88 = wz (lowx low) ->
  itx_okA X -> 0 <= sym <= 288 -> 1 <= len <= 15 -> 0 <= drop <= 15 -> (low = 4294967295 \/ 0 <= low < 65536) ->
  evt bsegs (fun ms' => exists x11' x16', ITL X root max PC_IT_TRIP (mkLS x1 x5 (wz (lowx low)) x7 (wz (il_As (tx_L X) + 808 + 2 * sym)) x11' (wz (len - drop)) x16' (wz drop)
                                               x25 x28 x29 x30 x31 s40 s56 (wz (lowx low)) s96 s104) cnt wk tb ms') ms.
Proof.
  intros until s104; intros HL E17 E11 E25 E29 E88 XO Rsym Rlen Rdrop Rlow.
  itl_open HL; subst x17 x11 x25 x29 s88; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  assert (Rlx : lowx low = -1 \/ 0 <= lowx low < 65536) by (unfold lowx; destruct Rlow as [->|R]; [left; reflexivity| right; replace (low =? 4294967295) with false by (symmetry; apply Z.eqb_neq; lia); lia]).
  unfold PC_IT_REENT at 1. unfold cpl in LOC. zs. zs. zs. zs. rewrite mul32_shr31 by lia. zs. zs. zs. zs. ustep PC_IT_TRAP.
  apply evt_done. do 2 eexists. unfold PC_IT_TRIP, cpl. itl_close.
Qed.

Definition sub_post (X : itxA) (root max : Z) (cnt wk tb : arr) (huff sym len next curr drop low used : Z) (x1 x5 x7 x28 x29 x30 x31 s56 s96 : word)
    : machine_state -> Prop :=
  fun ms' =>
    let mask := 2 ^ root - 1 in
    if (root <? len) && negb (Z.land huff mask =? low)
    then used_post X root max cnt wk tb huff sym len next curr used (Z.land huff mask) (it_subtable_curr cnt len root max) x7 s56 ms'
    else exists x11' x16',
        ITL X root max PC_IT_TRIP (mkLS x1 x5 (wz (lowx low)) x7 (wz (il_As (tx_L X) + 808 + 2 * sym)) x11' (wz (len - drop)) x16' (wz drop)
                                         (wz len) x28 x29 x30 x31 (wz used) s56 (wz (lowx low)) s96 (wz sym)) cnt wk tb ms'.

Lemma itab_sub : forall X root max cnt wk tb ms (huff sym len next curr drop low used : Z)
    x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104,
  ITL X root max PC_IT_NEXT (mkLS x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104) cnt wk tb ms ->
  x25 = wz len -> s96 = wz curr -> x5 = wz (2 ^ curr) -> x1 = wz (il_As (tx_L X) + 1384 + 4 * next) -> x28 = wz huff -> x17 = wz drop ->
  s88 = wz (lowx low) -> s40 = wz used -> s104 = wz sym -> x29 = wz (sym * 4294967296) ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) ->
  1 <= root <= 15 -> 1 <= max <= 15 -> 1 <= len <= 15 -> 0 <= curr <= 15 -> 0 <= huff < 65536 -> 0 <= used < 65536 -> 0 <= sym <= 288 ->
  (if drop =? 0 then root else drop) = root -> 0 <= drop <= 15 -> (low = 4294967295 \/ 0 <= low < 65536) ->
  0 <= tx_table X <= next -> next <= 1444 -> ty16 cnt -> arr_len cnt = 16 -> arr_len tb = 1444 -> ty32 tb ->
  (root < len -> Z.land huff (2 ^ root - 1) <> low -> it_not_enough (tx_ty X) (used + 2 ^ it_subtable_curr cnt len root max) = false ->
   0 <= tx_table X + Z.land huff (2 ^ root - 1) < 1444) ->
  evt bsegs (sub_post X root max cnt wk tb huff sym len next curr drop low used x1 x5 x7 x28 x29 x30 x31 s56 s96) ms.
Proof using AF.
  intros until s104; intros HL E25 E96 E5 E1 E28 E17 E88 E40 E104 E29 XO XR IST0 Rroot Rmax Rlen Rcurr Rhuff Rused Rsym Hdp Rdrop Rlow Rtab Rroom TYC LC LT TYT SUBOK.
  pose proof XO as XO'.
  itl_open HL; subst x25 s96 x5 x1 x28 x17 s88 s40 s104 x29; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  pose proof (pow2_root_bounds root Rroot) as Pr. pose proof (land_le_r huff (2 ^ root - 1) ltac:(lia)) as Rlm. pose proof (pow2_le15 curr ltac:(lia)) as Pcu.
  assert (Rlx : lowx low = -1 \/ 0 <= lowx low < 65536) by (unfold lowx; destruct Rlow as [->|R]; [left; reflexivity| right; replace (low =? 4294967295) with false by (symmetry; apply Z.eqb_neq; lia); lia]).
  unfold sub_post. cbv zeta.
  unfold PC_IT_NEXT at 1. zs. zs. br_cases K1.
  {
    replace (root <? len) with false by (symmetry; apply Z.ltb_ge; lia). cbn [andb].
    eapply itab_reent; [unfold PC_IT_REENT; itl_close| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| exact XO'| lia| lia| lia| exact Rlow]. }
  replace (root <? len) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
  zs. zs. zs. rewrite sext_lowx by exact Rlow. zs. br_cases K2.
  {
    apply (proj1 (lowx_test (Z.land huff (2 ^ root - 1)) low ltac:(lia) Rlow)) in K2.
    replace (Z.land huff (2 ^ root - 1) =? low) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb].
    eapply itab_reent; [unfold PC_IT_REENT; itl_close| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| exact XO'| lia| lia| lia| exact Rlow]. }
  assert (NEL : Z.land huff (2 ^ root - 1) <> low) by (intros E; apply K2, (proj2 (lowx_test (Z.land huff (2 ^ root - 1)) low ltac:(lia) Rlow)), E). clear K2.
  replace (Z.land huff (2 ^ root - 1) =? low) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
  specialize (SUBOK ltac:(lia) NEL).

  zs. zs. br_cases K3.
  - eapply itab_sub2; [unfold PC_IT_SUB2; itl_close| treg..| exact XO'| exact XR| exact IST0| | | | | | | | | | | exact TYC| exact LC| exact LT| exact TYT| exact SUBOK]; lia.
  - zs. replace drop with root by (rewrite <- Hdp; replace (drop =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    eapply itab_sub2; [unfold PC_IT_SUB2; itl_close| treg..| exact XO'| exact XR| exact IST0| | | | | | | | | | | exact TYC| exact LC| exact LT| exact TYT| exact SUBOK]; lia.
Qed.
End SUB.
