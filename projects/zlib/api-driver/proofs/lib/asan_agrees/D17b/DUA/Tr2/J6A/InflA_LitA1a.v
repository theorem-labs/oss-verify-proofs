(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, mechanical part: ivar_ref -> ivar_16 (1) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LitA1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): the LIT arm statement (InflA_LenWa.arm_stmtA_L LIT, hence
   InflCtx6a.arm_stmtA LIT), the twin of              's arm_LIT_sim, over InflA_Lit1a's walks:
   - left = 0: ialit_leave to inf_leave, nothing stored (arm_postA's ALeave);
   - left <> 0: ialit_go stores the literal (the lw sign-extends: the byte is szwrap 32 length's, which is the model's
     wrap8 length), put + 1 to frame 448, mode := LEN, to the dispatch head; then ia_head_entryN (arm_postA's ARun).
   lmemA_lit: LMEMA across the output byte and frame 448's store, from        's InflMemS6a.lmemA_rgen. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflArms6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Lit1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Lit.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.

  (** every range LMEMA reads but the output and the VAR cells is apart from the output byte and put's slot *)
  Lemma ia_rd_r_lit : ictxA v -> forall p, 0 <= p < NO -> forall a n, ia_rd_r v a n ->
    disj_franges [(P0 + p, 1); (FA + 424, 8)] a n.
  Proof.
    intros C p Hp. pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_o_P v C ltac:(lia)) as OP.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _ & _ & _ & Am_P & _). specialize (Am_P ltac:(lia)).
    assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    intros a n H x Hx Hin. cbn [in_franges] in Hin.
    destruct Hin as [Hin|[Hin|[]]].
    - assert (Ho : P0 <= x < P0 + NO) by lia. clear Hin.
      unfold ia_rd_r, ia_frd_v in H.
      destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
      + lia.
      + exact (proj1 (proj2 (ia_d_sP v C x Ho)) ltac:(lia)).
      + pose proof (ia_d_ZO v C) as D. unfold sep in D. lia.
      + pose proof (ia_d_SP v C ltac:(lia)) as D. unfold sep in D. lia.
      + pose proof (ia_d_IP v C) as D. unfold sep in D. lia.
      + destruct H.
      + pose proof (ia_d_PW v C ltac:(lia)) as D. unfold sep in D. lia.
      + destruct H as (P & len & HinP & HL & -> & ->).
        exact (no_shadow_inS P0 NO P len x Am_P (ia_shz_am v C P len HinP HL) HL Ho Hx).
      + destruct H as [-> ->].
        exact (no_shadow_inS P0 NO NF IA_NFR x Am_P Am_N ltac:(unfold IA_NFR; lia) Ho
                 ltac:(rewrite (ia_nfr8 v C); exact Hx)).
    - assert (Hf : FA <= x < sp /\ FA + 424 <= x < FA + 432) by lia. clear Hin.
      unfold ia_rd_r, ia_frd_v in H.
      destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
      + lia.
      + lia.
      + exact (proj1 (proj2 (ia_d_sZ v C x ltac:(lia))) ltac:(lia)).
      + exact (proj1 (proj2 (ia_d_sS v C x ltac:(lia))) ltac:(lia)).
      + exact (proj1 (proj2 (ia_d_sI v C x ltac:(lia))) ltac:(lia)).
      + destruct H.
      + exact (proj1 (proj2 (ia_d_sW v C x ltac:(lia))) ltac:(lia)).
      + destruct H as (P & len & HinP & HL & -> & ->).
        exact (no_shadow_inS FA (sp - FA) P len x Am_F' (ia_shz_am v C P len HinP HL) HL ltac:(lia) Hx).
      + destruct H as [-> ->].
        exact (no_shadow_inS FA (sp - FA) NF IA_NFR x Am_F' Am_N ltac:(unfold IA_NFR; lia) ltac:(lia)
                 ltac:(rewrite (ia_nfr8 v C); exact Hx)).
  Qed.

  (** the literal byte at put, put + 1 to frame 448 *)
  Lemma lmemA_lit : forall s c r M (b : Z), ictxA v -> LMEMA v (mkW s c r) M ->
    0 <= ir_put r < NO -> arr_len (ic_outbuf c) = NO ->
    let c' := icset_outbuf c (arr_set (ic_outbuf c) (ir_put r) (wrap8 b)) in
    let r1 := irset_left (irset_put r (ir_put r + 1)) (wrap32 (ir_left r - 1)) in
    LMEMA v (mkW s c' r1)
      (wbytes (wbytes M (zw (P0 + ir_put r)) (Z_to_le_bytes 1 (szwrap 32 b))) (zw (FA + 424))
              (Z_to_le_bytes 8 (P0 + ir_put r + 1))).
  Proof.
    intros s c r M b C HM Hput Hol. cbv zeta.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (Am_C & Am_F & _ & _ & _ & _ & Am_P & _). specialize (Am_P ltac:(lia)).
    assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    assert (P47 : P0 + NO <= 2 ^ 47) by (clear - Am_P; unfold amem_rng, SHB, HIGHMEM_LO in Am_P; lia).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    set (M2 := wbytes (wbytes M (zw (P0 + ir_put r)) (Z_to_le_bytes 1 (szwrap 32 b))) (zw (FA + 424))
                      (Z_to_le_bytes 8 (P0 + ir_put r + 1))).
    assert (HA : agree_out [(P0 + ir_put r, 1); (FA + 424, 8)] M M2).
    { subst M2.
      apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; zg
                              | intros ?y ?Hy; rewrite length_Z_to_le_bytes in Hy; cbn [in_franges];
                                cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].
      apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; zg
                              | intros ?y ?Hy; rewrite length_Z_to_le_bytes in Hy; cbn [in_franges];
                                cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia]. }
    assert (HG : forall x : word, M x <> None -> M2 x <> None) by (intros x Hx; subst M2; apply wbytes_grows, wbytes_grows, Hx).
    assert (DPF : P0 + NO <= FA \/ sp <= P0).
    { pose proof (ptw_iv P0 NO FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx Hc => proj1 (proj2 (ia_d_sP v C x Hx)) ltac:(clear - Hc; lia))) as X. clear - X. lia. }
    apply (lmemA_rgen v (mkW s c r) _ M M2 _ C HM HA HG); cbn [w_s w_c w_r].
    - subst M2. apply mem_inv_wbytes; [| lia | rewrite length_Z_to_le_bytes; zg |].
      + apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; zg |].
        intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply (la_map_P _ _ _ HM).
        cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
      + intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply wbytes_grows, (la_map_f _ _ _ HM).
        cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
    - exact (ia_rd_r_lit C (ir_put r) Hput).
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]].
      + exact (no_shadow_inS P0 NO CS IA_CSTK y Am_P Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) Hy).
      + exact (no_shadow_inS FA (sp - FA) CS IA_CSTK y Am_F' Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) Hy).
    - reflexivity.
    - destruct c; reflexivity.
    - intros M0 H. destruct c; exact H.
    - cbn [ir_put irset_left irset_put]. intros i Hi.
      pose proof (InflArmLib6.icset_outbuf_facts c (arr_set (ic_outbuf c) (ir_put r) (wrap8 b)))
        as (_ & _ & _ & _ & _ & Eob & _).
      rewrite Eob.
      destruct (Z.eq_dec i (ir_put r)) as [->|Hne].
      + rewrite arr_get_set_same by lia.
        replace (P0 + 1 * ir_put r) with (P0 + ir_put r) by lia.
        apply (cell_mod s6a_segs M2 (P0 + ir_put r) 1 (szwrap 32 b)).
        * subst M2. apply cell_write_other; [apply cell_write_same; [lia | zg] | lia | zg | lia
                                            | rewrite length_Z_to_le_bytes; zg | rewrite length_Z_to_le_bytes; zg].
        * rewrite wrap8_mod. change (8 * Z.of_nat 1) with 8. unfold szwrap.
          change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 32) with 4294967296. change (2 ^ 8) with 256.
          clear - b. Z.to_euclidean_division_equations. lia.
      + rewrite arr_get_set_other by lia.
        pose proof (la_out _ _ _ HM i ltac:(cbn [w_r]; lia)) as X. cbn [w_c] in X.
        eapply cell_agree_out; [exact HA | | lia | zg | exact X].
        intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
        destruct Hin as [Hin|[Hin|[]]]; [lia|].
        exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)).
    - cbn [ir_put irset_left irset_put]. subst M2. replace (P0 + (ir_put r + 1)) with (P0 + ir_put r + 1) by lia.
      apply cell_write_same; [lia | zg].
    - cbn [ir_next irset_left irset_put]. subst M2.
      apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg | rewrite length_Z_to_le_bytes; zg].
      apply cell_write_other; [exact (la_nextc _ _ _ HM) | lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                              | rewrite length_Z_to_le_bytes; zg].
    - cbn [ir_out irset_left irset_put]. subst M2.
      apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg | rewrite length_Z_to_le_bytes; zg].
      apply cell_write_other; [exact (la_outc _ _ _ HM) | lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                              | rewrite length_Z_to_le_bytes; zg].
    - cbn [ir_ret irset_left irset_put]. subst M2.
      apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg | rewrite length_Z_to_le_bytes; zg].
      apply cell_write_other; [exact (la_retc _ _ _ HM) | lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                              | rewrite length_Z_to_le_bytes; zg].
  Qed.
End Lit.

Local Ltac fsl FS := apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac mfw := apply MFRAMEAN_w; [lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?length_Z_to_le_bytes in Hy;
                  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].

Theorem lit_armA_L : arm_stmtA_L LIT.
Proof.
  intros v RNG w R M C FP Hm HE HP. destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (InflArmLib6.arm_for ivar_16 (ca_flush v) LIT) with arm_LIT.
  rewrite InflArms6.InflA_LIT.arm_LIT_eq.
  destruct HE as (HM & HX & HF & HV & C504).
  pose proof (ia_open v RNG _ M C FP HM) as OP.
  destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
  pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
  pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
  pose proof HP as HP0. InflArmLib6.open_pinv HP0. InflArmLib6.open_rinv RI. InflArmLib6.open_cinv CI.
  pose proof SR as X. unfold SRNGq in X. destruct X as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Slen & _).
  clear PS PX PB PC WI CR SR.
  pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
  pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
  pose proof (isl_length s6a_segs IA_LENFIX IA_DISTFIX M (ca_S v) _ _ Msc) as CL. cbn [iset_head is_length] in CL.
  pose proof (la_putc _ _ _ HM) as C448. cbn [w_r] in C448.
  assert (C296 : cell s6a_segs M (fa_ofA (ca_sp v) + 288) 8 (ir_ret r mod 2 ^ 64)).
  { apply (cell_mod s6a_segs M _ 8 (ir_ret r)); [exact (la_retc _ _ _ HM) |].
    change (8 * Z.of_nat 8) with 64. apply Z.mod_mod. lia. }
  assert (H22' : getr R 30 = zw ((ca_S v + 8) / 2 ^ 3 + 2147450880)) by (rewrite F22, shadow_of_div; reflexivity).
  assert (Hl : 0 <= ir_left r < 2 ^ 31) by lia.
  assert (Hret : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  destruct (Z.eq_dec (ir_left r) 0) as [L0|L0].
  - (* left = 0: to inf_leave *)
    rewrite (proj2 (Z.eqb_eq _ _) L0).
    destruct (ialit_leave M R (fa_ofA (ca_sp v)) (ca_S v) (ca_ZP v) (ca_P0 v) (ca_NO v) (ir_put r) (ir_left r)
                (is_length s) (ir_ret r mod 2 ^ 64) RNG F9 V30 F28 H22' F7 F25 FA0 ltac:(lia) ltac:(lia) CP1
                ltac:(lia) Rpt0 Hl Rpl Slen Hret DSF AmF AmS AmZ ZS ZZ C448 C504 ltac:(fsl FS) C296 ltac:(fsl FS) CL
                ltac:(intros x Hx; apply WW; left; lia) ltac:(intros x Hx; apply WW; right; left; lia)
                Rf Rs Rsh Rz Rzsh L0)
      as (R' & Ms & G27 & Gf).
    exists R', M, pca_leave. split; [exact Ms|].
    split.
    + cbn [arm_postA]. split; [reflexivity|]. split.
      * unfold loop_postA. split; [exact (LMEMAN_of v _ _ HM)|]. split; [exact HX|].
        split; [exact (same_blocksA_refl s)|].
        unfold LREGA_leave. split; [apply LFIXLA_of; unfold LFIXA; rewrite !Gf by reflexivity; exact HF|].
        split; [unfold LVARSA; cbn [w_r]; rewrite !Gf by reflexivity; exact HV|].
        cbn [w_r]. rewrite G27. apply zw_neg_mod.
      * exact (MFRAMEA_refl v _ M).
    + cbn [res_frameN]. exact (MFRAMEAN_refl v _ M).
  - (* left <> 0: the literal, mode := LEN, the head *)
    rewrite (proj2 (Z.eqb_neq _ _) L0).
    assert (HNO : 0 < ca_NO v) by lia.
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & _ & Am_P & _). specialize (Am_P HNO).
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & ShP & _). specialize (ShP HNO).
    assert (DPF : ca_P0 v + ca_NO v <= fa_ofA (ca_sp v) \/ fa_ofA (ca_sp v) + 512 <= ca_P0 v).
    { pose proof (ptw_iv (ca_P0 v) (ca_NO v) (fa_ofA (ca_sp v)) 512 HNO ltac:(lia)
                    (fun x Hx Hc => proj1 (proj2 (ia_d_sP v C x Hx)) ltac:(clear - Hc FA1; lia))) as X.
      clear - X. lia. }
    assert (DPS : ca_P0 v + ca_NO v <= ca_S v \/ ca_S v + 7176 <= ca_P0 v)
      by (pose proof (ia_d_SP v C HNO) as D; unfold sep in D; lia).
    pose proof (sh_rng_div RNG (ca_P0 v) (ca_NO v) (fa_sh v RNG FP _ _ ltac:(right; right; left; split;
                                                                              [reflexivity | exact HNO]))) as Rpsh.
    unfold shlo, shln in Rpsh.
    destruct (ialit_go M R (fa_ofA (ca_sp v)) (ca_S v) (ca_ZP v) (ca_P0 v) (ca_NO v) (ir_put r) (ir_left r)
                (is_length s) (ir_ret r mod 2 ^ 64) RNG F9 V30 F28 H22' F7 F25 FA0 ltac:(lia) ltac:(lia) CP1
                ltac:(clear - Am_P; unfold amem_rng, SHB, HIGHMEM_LO in Am_P; lia) Rpt0 Hl Rpl Slen Hret DSF DPF DPS
                AmF AmS AmZ ZS ZZ C448 C504 ltac:(fsl FS) C296 ltac:(fsl FS) CL
                ltac:(intros x Hx; apply WW; left; lia) ltac:(intros x Hx; apply WW; right; left; lia)
                Rf Rs Rsh Rz Rzsh Am_P ShP (la_map_P _ _ _ HM) (fa_out v RNG FP HNO) Rpsh L0)
      as (R1 & Ms1 & G30 & Gf).
    unfold lit_mem in Ms1. replace (BAD + -9) with LEN in Ms1 by (unfold LEN, BAD; reflexivity).
    set (c' := icset_outbuf c (arr_set (ic_outbuf c) (ir_put r) (wrap8 (is_length s)))) in *.
    set (r1 := irset_left (irset_put r (ir_put r + 1)) (wrap32 (ir_left r - 1))) in *.
    pose proof (lmemA_lit v s c r M (is_length s) C HM ltac:(lia) Col) as HM2. cbv zeta in HM2. fold c' r1 in HM2.
    pose proof (lmemA_upd_mode v (mkW s c' r1) _ LEN C HM2 ltac:(cbn [w_r]; subst r1; cbn [ir_put irset_left irset_put];
                                                               lia)) as HM3.
    cbn [wset_s w_s w_c w_r] in HM3.
    set (M3 := wbytes (wbytes (wbytes M (zw (ca_P0 v + ir_put r)) (Z_to_le_bytes 1 (szwrap 32 (is_length s))))
                              (zw (fa_ofA (ca_sp v) + 424)) (Z_to_le_bytes 8 (ca_P0 v + ir_put r + 1)))
                      (zw (ca_S v + 8)) (Z_to_le_bytes 4 LEN)) in *.
    assert (El1 : wrap32 (ir_left r - 1) = ir_left r - 1) by (apply wrap32_id; lia).
    pose proof (proj1 (LXA_U v _) HX) as HXu. InflArmLib6.open_lx HXu.
    assert (HX3 : LXA v (mkW (iset_mode s LEN) c' r1)).
    { apply LXA_U.
      apply (InflArmLib6.LX_step0 (iaU v) s c r _ c' r1 HXu); subst c' r1;
        cbn [is_mode iset_mode is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret irset_left irset_put];
        try reflexivity; rewrite ?Hm.
      all: first [ reflexivity | exact Xret | exact Xmsg | unfold LIT, HEAD; discriminate | unfold LIT, BAD; discriminate
                 | unfold InflCtx6.live_mode, LEN, SYNC; discriminate
                 | unfold InflCtx6.bk_ok, LEN, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
    assert (HF3 : LFIXA v R1) by (unfold LFIXA; rewrite !Gf by reflexivity; exact HF).
    destruct (ia_head_entryN v C RNG (mkW (iset_mode s LEN) c' r1) R1 M3 FP HM3 HX3 HF3
                ltac:(cbn [w_r]; subst r1; cbn [ir_have irset_left irset_put]; rewrite Gf by reflexivity; exact V24)
                ltac:(cbn [w_r]; subst r1; cbn [ir_hold irset_left irset_put]; rewrite Gf by reflexivity; exact V26)
                ltac:(cbn [w_r]; subst r1; cbn [ir_bits irset_left irset_put]; rewrite Gf by reflexivity; exact V19)
                ltac:(cbn [w_r]; subst r1; cbn [ir_left irset_left irset_put]; rewrite El1; exact G30)
                ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, LEN, MEM; lia)
                ltac:(cbn [w_r]; subst r1; cbn [ir_put irset_left irset_put]; lia)
                ltac:(cbn [w_r]; subst r1; cbn [ir_next irset_left irset_put]; lia))
      as (R' & M' & Ms2 & HE & MF2).
    assert (MFN : MFRAMEAN v (ir_put r) (ir_put r + 1) M M').
    { eapply MFRAMEAN_trans; [| exact MF2]. cbn [w_r]. subst r1. cbn [ir_put irset_left irset_put]. subst M3.
      apply (MFRAMEAN_trans v _ (ir_put r + 1) _ _ (wbytes (wbytes M (zw (ca_P0 v + ir_put r))
               (Z_to_le_bytes 1 (szwrap 32 (is_length s)))) (zw (fa_ofA (ca_sp v) + 424))
               (Z_to_le_bytes 8 (ca_P0 v + ir_put r + 1)))); [| mfw].
      apply (MFRAMEAN_trans v _ (ir_put r + 1) _ _ (wbytes M (zw (ca_P0 v + ir_put r))
               (Z_to_le_bytes 1 (szwrap 32 (is_length s))))); [| mfw].
      pose proof (MFRAMEAN_out v (ir_put r) M (Z_to_le_bytes 1 (szwrap 32 (is_length s))) ltac:(lia)
                    ltac:(rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia) ltac:(lia)) as X.
      rewrite length_Z_to_le_bytes in X. exact X. }
    exists R', M', (pca_arm (is_mode (w_s (mkW (iset_mode s LEN) c' r1)))).
    split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
    split.
    + cbn [arm_postA]. split; [reflexivity|]. split; [exact HE|].
      split; [cbn [w_s]; split; [reflexivity | split; reflexivity]|].
      cbn [w_r]. subst r1. cbn [ir_put irset_left irset_put]. exact (MFRAMEAN_of v _ _ _ _ MFN).
    + cbn [res_frameN w_r]. subst r1. cbn [ir_put irset_left irset_put]. exact MFN.
Qed.

Theorem lit_armA : arm_stmtA LIT.
Proof. exact (arm_stmtA_of_L LIT lit_armA_L). Qed.
End FXG.
