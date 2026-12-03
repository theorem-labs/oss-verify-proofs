(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode SysStep ImageA RzCPS NodesA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Canon PrintfModel PrintfFormats ProgDetDriver ZHarness.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Printf_pieces Printf_bridge Zh_pieces.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_small R_m2s I_consts I_qck RT_iface D_iface D_defs D_kit D_clx. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import X_bridge X_bridge2. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import I_iodefs I_lift F_achk F_printf_iface Printf_stdio_iface F_stdio_write F_fwritex_stderr F_stdio_flush F_fprintf I_pck I_pcbits I_pchead I_pcfmt I_vprintfw I_fprintfw I_fpbridge I_vprintf F_fwrite FX_lib F_pop_arg F_pkit X_open I_read I_fprintf N_zfpc Zf_needs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* the zero slack after a what-string's NUL, to the next multiple of 8 *)
Definition zf_slack (wa : Z) (w : list Z) : list Z := repeat 0 (Z.to_nat ((- (wa + zlength w + 1)) mod 8)).

Definition zf_what_okb (e : Z * list Z) : bool :=
  let '(wa, w) := e in
  ro_bytes_b bsegs wa (zb8 (w ++ 0 :: zf_slack wa w)) && forallb (fun c => (0 <? c) && (c <? 256)) w
  && (0x10000 <=? wa) && (wa + zlength w + 1 + zlength (zf_slack wa w) <=? 0x211e0) && (1 <=? zlength w) && (zlength w <=? 64)
  && existsb (fun r => (fst r =? wa) && (snd r =? zlength w + 1)) ACC_LITS.

Lemma zf_whats_okb : forallb zf_what_okb zhf_whats = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zf_what_facts : forall wa w, In (wa, w) zhf_whats ->
  ro_bytes_b bsegs wa (zb8 (w ++ 0 :: zf_slack wa w)) = true /\ forallb (fun c => (0 <? c) && (c <? 256)) w = true
  /\ 0x10000 <= wa /\ wa + zlength w + 1 + zlength (zf_slack wa w) <= 0x211e0 /\ 1 <= zlength w <= 64
  /\ In (wa, zlength w + 1) ACC_LITS.
Proof.
  intros wa w HIN. pose proof zf_whats_okb as H. rewrite forallb_forall in H. specialize (H _ HIN). cbn [zf_what_okb] in H.
  apply andb_prop in H as [H H7]. apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5].
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H3. apply Z.leb_le in H4. apply Z.leb_le in H5. apply Z.leb_le in H6.
  apply existsb_exists in H7. destruct H7 as ([r1 r2] & HR & E). cbn [fst snd] in E. apply andb_prop in E as [E1 E2].
  apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst r1 r2.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [lia| exact HR].
Qed.

Lemma zf_slack_len : forall wa w, zlength (zf_slack wa w) = (- (wa + zlength w + 1)) mod 8.
Proof.
  intros wa w. unfold zf_slack, zlength. rewrite repeat_length. rewrite Z2Nat.id; [reflexivity|].
  apply Z.mod_pos_bound. lia.
Qed.

Lemma zb8_app_nul : forall w sl, zb8 (w ++ 0 :: sl) = zb8 w ++ z8 :: zb8 sl.
Proof. intros w sl. unfold zb8. rewrite map_app. reflexivity. Qed.

Definition ZF_L2 : list Z := [101; 114; 114; 111; 114; 58; 32].

Lemma zf_fmt_split : FMT_err = ([] ++ [37; 115] ++ (32 :: ZF_L2) ++ [37; 100] ++ [10]) ++ [0].
Proof. reflexivity. Qed.

Lemma zf_fmt_img : ro_bytes_b bsegs ZHF_FMT_ERR (zb8 FMT_err) = true.
Proof. vm_compute. reflexivity. Qed.

Section XFprintfZh.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis RIP : rip_stmt.
Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.
Hypothesis AF_PF : forall Σ m, ART RT Σ m -> pf_consts m.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, kHighShadowEnd in *; lia.

Lemma pcom_err_spec : forall (lo : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (ap S : Z) (str : list byte),
  a1 = Z_to_bv 64 ZHF_FMT_ERR -> a2 = Z_to_bv 64 ap ->
  ro_cells bsegs m ap [C8 (Z_to_bv 64 S)] -> bv_unsigned sp <= ap -> ap + 16 < 2^63 ->
  cstr_at m S str -> 0 < S -> (S + Z.of_nat (length str) + 1 <= lo \/ bv_unsigned sp <= S) -> S + Z.of_nat (length str) + 1 < 2^47 ->
  chk_ok m S (Z.of_nat (length str) + 1) ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - PCOM_DEPTH -> kHighShadowEnd + 8 <= lo -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 -> chk_ok m ZHF_FMT_ERR 14 -> pctx m -> mem_inv bsegs m ->
  evt bsegs (pcom_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x48adc) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros lo; intros until str; intros E1 E2 SLOT QAP APH CSS S0 SSEP SH CHKS ST LO LOLO SPH S16 CHK PCX MI.
  eapply (pcom_fstrint_spec RIP ZHF_FMT_ERR [] 32 ZF_L2 100 10 []);
    [ exact E1 | exact E2 | reflexivity | reflexivity | reflexivity | left; reflexivity
    | apply cstr_image; [exact MI| unfold ZHF_FMT_ERR; lia| unfold ZHF_FMT_ERR, ZF_L2; cbn [length app Z.of_nat]; lia| reflexivity
                        | exact zf_fmt_img]
    | unfold kHighShadowEnd, ZHF_FMT_ERR in *; unfold ZF_L2; cbn [length Z.of_nat]; lia
    | exact SLOT | exact QAP | exact APH | exact CSS | exact S0 | exact SSEP | exact SH | exact CHKS
    | exact ST | exact LO | exact LOLO | exact SPH | exact S16 | exact CHK | exact PCX | exact MI ].
Qed.

Lemma fp_ps_err_out : forall what rc, zlength what <= 64 -> - 2^31 <= rc < 2^31 ->
  Forall (fun p => zlength p <= OUT_MAX) (pieces_err what rc).
Proof.
  intros what rc HW HRC. pose proof (pieces_d_len rc HRC) as DL. unfold pieces_err.
  apply Forall_app. split; [repeat constructor; unfold OUT_MAX, zlength in *; cbn; lia|].
  apply Forall_app. split; [| repeat constructor; unfold OUT_MAX, zlength; cbn; lia].
  apply Forall_forall. intros p Hp.
  assert (zlength p <= zlength (concat (pieces_d rc))).
  { unfold zlength. apply inj_le. clear - Hp. induction (pieces_d rc) as [|q l IH]; [destruct Hp|].
    cbn [concat]. rewrite length_app. destruct Hp as [<-|Hp]; [lia| specialize (IH Hp); lia]. }
  unfold OUT_MAX. lia.
Qed.

Theorem fprintf_zhf_ok : fprintf_zhf_icontract RT OUT_repA ERR_repA IO_FPA.
Proof using AF RIP AF_SHW AF_PF.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m wa what rc lo
    Ha0 Ha1 Ha2 Ha3 HIN HRC HFD ERR0 (g & SG1 & SG2) ART0 MI0 CALL.
  subst a0 a1 a2 a3. intros T c' Hc Hk.
  destruct (zf_what_facts wa what HIN) as (WRO & WNZ & WA0 & WA1 & WL & WACC).
  set (slk := zf_slack wa what) in *.
  pose proof (zf_slack_len wa what) as SLL. fold slk in SLL.
  assert (SLL0 : 0 <= zlength slk) by (unfold zlength; lia).
  assert (WL0 : 0 <= zlength what) by (unfold zlength; lia).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  rewrite ESP in Hc.
  destruct (AF_PF Σ m ART0) as (PFC & IC & ACCF & ACCP & ACCX & ACCN & ACCU & ACCO & ACCR & ACCT).
  assert (LO0 : 0x7fff7f800000 <= lo) by ul.
  assert (L3 : usp <= 2^47) by ul.
  assert (PCX : pctx m).
  { destruct IC as ((G2 & G1 & RM & SHC & RI) & _ & _ & M2S). split; [exact M2S| split; assumption]. }
  (* the what-string and its slack, off the image *)
  assert (LW : Z.of_nat (length what) = zlength what) by reflexivity.
  assert (BYW : bytes_at bsegs m wa (zb8 what ++ z8 :: zb8 slk)).
  { rewrite <- zb8_app_nul. apply img_bytes; [exact MI0| lia| rewrite length_app; cbn [length]; unfold zlength in *; lia| exact WRO]. }
  assert (CSW : cstr_at m wa (zb8 what)).
  { split; [| exact (zb8_nonul what WNZ)].
    assert (E : zb8 what ++ z8 :: zb8 slk = (zb8 what ++ [z8]) ++ zb8 slk) by (rewrite <- app_assoc; reflexivity).
    pose proof BYW as BYW'. rewrite E in BYW'. exact (proj1 (proj1 (bytes_at_app bsegs m wa _ _) BYW')). }
  assert (LZW : Z.of_nat (length (zb8 what)) = zlength what) by (unfold zb8, zlength; rewrite length_map; reflexivity).
  pose proof (af_acc_lits RT AF Σ m ART0) as AL. rewrite Forall_forall in AL.
  pose proof (AL _ WACC) as ACW. cbn [fst snd] in ACW.
  assert (HLF : In (ZHF_FMT_ERR, 14) ACC_LITS) by (unfold ACC_LITS, ZHF_FMT_ERR; repeat (first [left; reflexivity | right])).
  pose proof (AL _ HLF) as ACF2. cbn [fst snd] in ACF2. clear AL.
  assert (CHKS : chk_ok m wa (Z.of_nat (length (zb8 what)) + 1)).
  { rewrite LZW. apply (chk_ok_of RT AF_SHW Σ m _ _ ART0); [lia|]. intros _. split; [exact ACW| right; right; right; ul]. }
  set (ps := pieces_err what rc).
  set (Qfin := fp_Qfin ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 usp lo m).
  assert (IMPL : impl bsegs (at_node bsegs) (stderr_prog [] ps tt) (epost Qfin)
                   (entry_st ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 STDERR_FILE) (Z_to_bv 64 ZHF_FMT_ERR)
                      (Z_to_bv 64 wa) (Z_to_bv 64 (rc mod 2^64)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fprintf m)).
  { eapply impl_evt with (P := fun ms' => impl bsegs (at_node bsegs) (stderr_prog [] ps tt) (epost Qfin) ms');
      [| intros ms' H; exact H].
    eapply evt_cut; [exact (fprintf_walkA1 usp lo ra gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 STDERR_FILE) (Z_to_bv 64 ZHF_FMT_ERR)
                               (Z_to_bv 64 wa) (Z_to_bv 64 (rc mod 2^64)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                               ST ltac:(ul) ltac:(ul) L3 PFC MI0)|].
    intros ms1 (m1 & t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & junk & -> & MU1 & WM1 & MI1 & ST1 & FRp1 & FRva).
    assert (AG1 : agree_on (fun x => x < usp - 128 \/ usp <= x) m m1).
    { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [lia| exact I]. }
    assert (EU112 : bv_unsigned (Z_to_bv 64 (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
    assert (PCX1 : pctx m1) by (apply (pctx_munch _ m m1 PCX MU1 WM1); intros ?x ?Hx; unfold in_PCR in Hx; cbn [outside]; ul).
    assert (CHM : forall p n, chk_ok m p n -> 0 <= p -> p + n <= 2^47 -> chk_ok m1 p n).
    { intros p n H Hp1 Hp2. apply (chk_ok_agree m m1 p n H Hp1 Hp2). apply (agree_sub _ _ _ _ AG1). intros x Hx. ul. }
    pose proof (munch_weaken [(usp - 128, usp)] [(usp - 2432, usp)] m m1 ltac:(unfold sub_fp; cbn [outside]; intros; lia) MU1) as MUacc.
    clear MU1.
    assert (ERR1 : stderr_wfile0 m1) by (apply (stderr_wfile0_agree m m1); [apply (agree_sub _ _ _ _ AG1); intros x Hx; ul| exact WM1| exact ERR0]).
    assert (SSP1 : ssp_cells m1 g).
    { split.
      - apply (ro_cells_agree bsegs m m1 _ _ SG1). apply (agree_sub _ _ _ _ AG1). intros x Hx. cbn in Hx. ul.
      - apply (ro_cells_agree bsegs m m1 _ _ SG2). apply (agree_sub _ _ _ _ AG1). intros x Hx. cbn in Hx. ul. }
    assert (IC1 : ictx m1) by (apply (ictx_munch _ m m1 IC MUacc WM1); intros ?x ?Hx; cbn [in_rl ICR outside] in *; ul).
    assert (PFC1 : pfcells m1) by (apply (pfcells_munch _ m m1 PFC MUacc WM1); intros ?x ?Hx; unfold in_PFR in Hx; cbn [outside]; ul).
    assert (CS1 : cstr_at m1 wa (zb8 what)).
    { apply (cstr_agree m m1 wa _ CSW). apply (agree_sub _ _ _ _ AG1). intros x Hx. rewrite LZW in Hx. ul. }
    assert (SLOT1 : ro_cells bsegs m1 (usp + -48) [C8 (Z_to_bv 64 wa)]).
    { pose proof (proj1 (F_fwritex.rw_cells_app bsegs _ _ [_] _) FRva) as (H & _). exact (proj1 H). }
    call (pcom_err_spec lo);
      [ reflexivity | reflexivity | exact SLOT1 | rewrite EU112; lia | ul | exact CS1 | lia | left; rewrite LZW; ul | rewrite LZW; ul
      | apply CHM; [exact CHKS| lia| rewrite LZW; ul] | rewrite EU112; exact ST1 | rewrite EU112; ul | unfold kHighShadowEnd; ul
      | rewrite EU112; ul | rewrite EU112; Z.div_mod_to_equations; lia
      | apply CHM; [apply (chk_ok_of RT AF_SHW Σ m _ _ ART0); [lia| intros _; split; [exact ACF2| right; right; right; unfold ZHF_FMT_ERR; ul]]
                    | unfold ZHF_FMT_ERR; lia| unfold ZHF_FMT_ERR; ul]
      | exact PCX1 | exact MI1 | ].
    rename POST into ST2. rewrite EU112 in ST2.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (PFC2 : pfcells mm) by (apply (pfcells_munch _ m mm PFC MUacc ltac:(assumption)); intros ?x ?Hx; unfold in_PFR in Hx; cbn [outside]; ul) end.
    destruct PFC2 as (_ & _ & _ & _ & RVF2).
    eapply evt_cut; [apply (fprintf_walkA2 usp junk ra s0 s1 s2); [exact FRp1| exact RVF2| exact L3| ul| assumption]|].
    intros ms2 (a3'' & ->).
    apply evt_done.
    lazymatch goal with |- impl _ _ _ _ (MS _ _ _ _ _ ?mm _) => set (m2 := mm) in * end.
    assert (CHR : forall p n, chkr m p n -> chkr m2 p n).
    { intros p n H. apply (chkr_munch _ m m2 p n H MUacc). intros y Hy. cbn [outside]. unfold SHADOW_LO, SHADOW_HI in Hy. ul. }
    assert (AG2 : agree_on (fun x => x < usp - 2432 \/ usp <= x) m m2).
    { apply (agree_of_munch _ _ _ _ MUacc). intros y Hy. cbn. split; [lia| exact I]. }
    eapply (fp_tail RIP m m2 usp lo g ZHF_FMT_ERR FMT_err [PA_s what; PA_i rc] ps (zlength (msg_err what rc))).
    + exact MUacc.
    + assumption.
    + assumption.
    + exact ST2.
    + exact LO0.
    + ul.
    + exact L3.
    + exact FRp1.
    + exact FRva.
    + apply (stderr_wfile0_agree m m2); [apply (agree_sub _ _ _ _ AG2); intros y Hy; ul| assumption| exact ERR0].
    + split.
      * apply (ro_cells_agree bsegs m m2 _ _ SG1). apply (agree_sub _ _ _ _ AG2). intros y Hy. cbn in Hy. ul.
      * apply (ro_cells_agree bsegs m m2 _ _ SG2). apply (agree_sub _ _ _ _ AG2). intros y Hy. cbn in Hy. ul.
    + apply (ictx_munch _ m m2 IC MUacc ltac:(assumption)); intros ?y ?Hy; cbn [in_rl ICR outside] in *; ul.
    + intros p n H1 H2. apply CHR. destruct (Z_lt_le_dec 0 n) as [NP|NN].
      * apply (chkr_of RT AF_SHW Σ m p n ART0); [ul| | ].
        -- apply (af_acc_stack RT AF Σ m p n ART0); ul.
        -- right; right; left. ul.
      * split; [intros i Hi; lia| split; [intros i Hi; lia|]]. split; [| lia]. unfold region_in_mem, kLowMemEnd, kHighMemEnd. right. ul.
    + replace (zlength FMT_err) with 14 by reflexivity.
      apply CHR. apply (chkr_of RT AF_SHW Σ m _ _ ART0); [lia| exact ACF2| right; right; right; unfold ZHF_FMT_ERR; ul].
    + split; [| split]; apply CHR; (apply (chkr_of RT AF_SHW Σ m _ _ ART0); [lia| assumption| right; right; right; unfold PFX_A, XDIG_A, NULLS_A; ul]).
    + apply img_bytes; [assumption | unfold ZHF_FMT_ERR; lia | cbn; unfold ZHF_FMT_ERR; lia | exact zf_fmt_img].
    + apply Forall_byte_of_forallb. vm_compute. reflexivity.
    + exact pass1_ok_err.
    + cbn [args_ok arg_ok]. split; [| split; [| exact I]].
      * exists (zb8 slk).
        rewrite (unsigned_lit wa) by lia.
        assert (EZS : zlength (zb8 slk) = zlength slk) by (unfold zb8, zlength; rewrite length_map; reflexivity).
        rewrite EZS.
        split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]].
        -- apply (bytes_at_agree bsegs m m2 _ _ BYW). apply (agree_sub _ _ _ _ AG2). intros y Hy.
           rewrite length_app in Hy. cbn [length] in Hy. unfold zb8 in Hy. rewrite !length_map in Hy. unfold zlength in *. ul.
        -- apply Forall_forall. intros zc Hzc. rewrite forallb_forall in WNZ. specialize (WNZ zc Hzc).
           apply andb_prop in WNZ as [W1 W2]. apply Z.ltb_lt in W1. apply Z.ltb_lt in W2. lia.
        -- rewrite SLL. lia.
        -- lia.
        -- left. ul.
        -- left. lia.
        -- left. ul.
        -- left. unfold VF_FRAME. ul.
        -- apply CHR. apply (chkr_of RT AF_SHW Σ m _ _ ART0); [lia| exact ACW| right; right; right; ul].
      * split; [exact HRC|]. rewrite unsigned_lit by (apply Z.mod_pos_bound; lia).
        apply Z.mod_mod_divide. exists (2^32). reflexivity.
    + apply printf_pieces_err; [unfold zlength in *; lia| exact HRC].
    + apply fp_calls_err.
    + unfold ZHF_FMT_ERR. lia.
    + unfold zlength, STATIC_SPLIT, ZHF_FMT_ERR; cbn; lia.
    + apply fp_ps_err_out; [lia| exact HRC]. }
  assert (MSGB : zlength (msg_err what rc) <= 2^26).
  { pose proof (pieces_d_len rc HRC) as DL. rewrite (pieces_d_concat rc HRC) in DL.
    unfold msg_err, zlength in *. rewrite !length_app.
    match goal with |- context [length (str ?s)] => change (length (str s)) with 8%nat end. cbn [length]. lia. }
  assert (TOK : tok [2] (stderr_prog [] ps tt)).
  { apply tok_stderr_fprintf. cbn [app]. unfold ps. rewrite (pieces_err_concat what rc HRC). exact MSGB. }
  assert (RZ : rz bsegs c' (TT (stderr_prog [] ps tt) (fun _ => t_emit [] T))).
  { apply (impl_realizes bsegs SEGTOP_A asegs_wx asegs_below [2] _ (rt_allow RT Σ) (fun mo => ARTM RT Σ mo /\ PMfd F0 fs0 mo)
             Qfin (fun _ => t_emit [] T)
             (entry_st ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 STDERR_FILE) (Z_to_bv 64 ZHF_FMT_ERR)
                (Z_to_bv 64 wa) (Z_to_bv 64 (rc mod 2^64)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fprintf m) c'
             (ASTA_PM_mat_stable RT AF Σ F0 fs0)); [| exact TOK| exact Hc| exact IMPL|].
    - intros mo fd (HAR & HF & _) Hin. cbn in Hin. destruct Hin as [<-|[]]. rewrite HF. exact HFD.
    - intros x ms' c2 HQ Hc2.
      assert (R : rz bsegs c2 T).
      { apply Hk. eapply ASTA_conseq; [exact Hc2|]. intros ms <-.
        destruct HQ as (m3 & (v & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->)
                        & MU3 & WM3 & MI3 & ST3 & ERR3).
        exists v, m3. split.
        { rewrite ESP. do 16 eexists. reflexivity. }
        split; [split; [| split; [exact MI3| split; [exact WM3| exact ST3]]]|].
        - apply (af_frame RT AF Σ m m3 lo ART0); [ul| | exact WM3].
          intros a Ha. apply MU3. cbn. split; [intros Hin; apply Ha; left; ul|].
          split; [intros Hin; apply Ha; right; left; apply client_static_intro; lia| exact I].
        - split; [| split].
          + intros a Ha Hout. apply MU3. cbn in Hout |- *. destruct Hout as (O1 & O2 & O3 & _). split; [| split; [lia| exact I]].
            destruct (aclient_split RT AF Σ m usp _ ART0 Ha); ul.
          + exact ERR3.
          + intros so OUT0. apply (stdout_file_agree so m m3); [| exact WM3| exact OUT0].
            apply (agree_of_munch _ _ _ _ MU3). intros y Hy. cbn. split; [ul| split; [lia| exact I]]. }
      eapply rz_conseq'; [exact R|]. apply t_eq_sym, t_emit_nil_eq. exact (rz_nonempty bsegs _ _ R). }
  eapply rz_conseq'; [exact RZ|].
  eapply t_eq_trans; [apply (TT_stderr_fprintf ps [] tt (fun _ => t_emit [] T));
                      [cbn [app]; unfold ps; rewrite (pieces_err_concat what rc HRC); exact MSGB| apply t_emit_has_nil]|].
  cbn [app]. unfold ps. rewrite (pieces_err_concat what rc HRC).
  eapply t_eq_trans; [apply t_eq_sym, t_emit_app|]. rewrite app_nil_r. apply t_eq_refl.
Qed.
End XFprintfZh.
