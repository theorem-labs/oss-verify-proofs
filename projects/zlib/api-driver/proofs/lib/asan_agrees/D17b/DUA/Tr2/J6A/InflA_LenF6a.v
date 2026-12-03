(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver world, the hard NU chain: len_fastA loses HNE-2 A7's NUv premise (the driver's InflA_LenF5a.iaf_call keeps its contract at the driver's own record and takes none) *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (2) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenF6a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): LEN's fast path over the walk relation (the twin of               's
   lf_ret and lenF_core): InflA_LenF1a's RESTORE leg, InflA_LenF5a's call (       's contract, Section hypothesis IFF),
   InflA_LenF2a / F3a's LOAD leg back to the dispatch head (TYPE also sets back := -1), then InflHead6a.ia_head_entryN
   to the next mode's arm: arm_postA's ARun against J6U/InflA_LenF.arm_LEN_fast, with the frame without the runtime's
   scratch ranges (res_frameN). lmemA_load: LOAD's two frame stores (put, next) give LMEMA for LOAD's walk state. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout IfShape.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflA_Len3 InflA_LenF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpeca.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF Require Import IfSpecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenF1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenF2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenF3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenF5a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import IvA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Load.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.

  (** every range LMEMA reads but the output and the VAR cells is apart from put's and next's slots *)
  Lemma ia_rd_r_fvar : ictxA v -> forall a n, ia_rd_r v a n -> disj_franges [(FA + 424, 8); (FA + 496, 8)] a n.
  Proof.
    intros C. pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _).
    assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    intros a n H x Hx Hin. cbn [in_franges] in Hin.
    assert (Hf : FA <= x < sp /\ ((FA + 424 <= x < FA + 432) \/ (FA + 496 <= x < FA + 504)))
      by (destruct Hin as [Hin|[Hin|[]]]; lia).
    clear Hin. unfold ia_rd_r, ia_frd_v in H.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - lia.
    - lia.
    - exact (proj1 (proj2 (ia_d_sZ v C x ltac:(lia))) ltac:(lia)).
    - exact (proj1 (proj2 (ia_d_sS v C x ltac:(lia))) ltac:(lia)).
    - exact (proj1 (proj2 (ia_d_sI v C x ltac:(lia))) ltac:(lia)).
    - destruct H.
    - exact (proj1 (proj2 (ia_d_sW v C x ltac:(lia))) ltac:(lia)).
    - destruct H as (P & len & HinP & HL & -> & ->).
      exact (no_shadow_inS FA (sp - FA) P len x Am_F' (ia_shz_am v C P len HinP HL) HL ltac:(lia) Hx).
    - destruct H as [-> ->].
      exact (no_shadow_inS FA (sp - FA) NF IA_NFR x Am_F' Am_N ltac:(unfold IA_NFR; lia) ltac:(lia)
               ltac:(rewrite (ia_nfr8 v C); exact Hx)).
  Qed.

  (** LOAD's stores: put to frame 448, next to frame 496 *)
  Lemma lmemA_load : forall s1 c1 r M, ictxA v -> LMEMA v (mkW s1 c1 r) M ->
    cells s6a_segs M P0 1 1 (ic_next_out c1) (arr_get (ic_outbuf c1)) ->
    0 <= ic_next_out c1 <= NO -> 0 <= ic_next_in c1 <= NI ->
    LMEMA v (LOAD (mkW s1 c1 r)) (iaf_mem2 M FA (P0 + ic_next_out c1) (I0 + ic_next_in c1)).
  Proof.
    intros s1 c1 r M C HM Co Hpo Hni.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_am v C) as (Am_C & Am_F & _).
    assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    assert (HA : agree_out [(FA + 424, 8); (FA + 496, 8)] M (iaf_mem2 M FA (P0 + ic_next_out c1) (I0 + ic_next_in c1))).
    { unfold iaf_mem2.
      apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; zg
                              | intros ?y ?Hy; rewrite length_Z_to_le_bytes in Hy; cbn [in_franges];
                                cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].
      apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; zg
                              | intros ?y ?Hy; rewrite length_Z_to_le_bytes in Hy; cbn [in_franges];
                                cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia]. }
    assert (HG : forall x : word, M x <> None -> iaf_mem2 M FA (P0 + ic_next_out c1) (I0 + ic_next_in c1) x <> None)
      by (intros x Hx; unfold iaf_mem2; apply wbytes_grows, wbytes_grows, Hx).
    apply (lmemA_rgen v (mkW s1 c1 r) (LOAD (mkW s1 c1 r)) M _ _ C HM HA HG);
      unfold LOAD, wset_r; cbn [w_s w_c w_r ir_put ir_next ir_out ir_ret].
    - unfold iaf_mem2. apply mem_inv_wbytes; [| lia | rewrite length_Z_to_le_bytes; zg |].
      + apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; zg |].
        intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply (la_map_f _ _ _ HM).
        cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
      + intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply wbytes_grows, (la_map_f _ _ _ HM).
        cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
    - exact (ia_rd_r_fvar C).
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin.
      assert (Hf : FA <= y < FA + (sp - FA)) by (destruct Hin as [H|[H|[]]]; lia).
      exact (no_shadow_inS FA (sp - FA) CS IA_CSTK y Am_F' Am_C ltac:(unfold IA_CSTK; lia) Hf Hy).
    - reflexivity.
    - reflexivity.
    - intros M0 H. exact H.
    - eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Co].
      intros x Hx Hin. cbn [in_franges] in Hin.
      exact (proj1 (proj2 (ia_d_sP v C x ltac:(lia))) ltac:(destruct Hin as [H|[H|[]]]; lia)).
    (*            1.4: iaf_mem2 writes frame 496 first and frame 424 last, so put's cell is the outer write *)
    - unfold iaf_mem2. apply cell_write_same; [lia | zg].
    - unfold iaf_mem2. apply cell_write_other; [apply cell_write_same; [lia | zg] | lia | zg | lia
                                               | rewrite length_Z_to_le_bytes; zg | rewrite length_Z_to_le_bytes; zg].
    - unfold iaf_mem2. apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                                               | rewrite length_Z_to_le_bytes; zg].
      apply cell_write_other; [exact (la_outc _ _ _ HM) | lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                              | rewrite length_Z_to_le_bytes; zg].
    - unfold iaf_mem2. apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                                               | rewrite length_Z_to_le_bytes; zg].
      apply cell_write_other; [exact (la_retc _ _ _ HM) | lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                              | rewrite length_Z_to_le_bytes; zg].
  Qed.
End Load.

Section Fast.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Hypothesis IFF : inflate_fast_spec6aF RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Local Ltac fsl FS := apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
  Local Ltac mfw := apply MFRAMEAN_w; [lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                    let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?length_Z_to_le_bytes in Hy;
                    cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].
  Local Ltac bk3 s1 Hmd :=
    unfold InflCtx6.bk_ok; clear - Hmd; destruct s1; cbn in Hmd |- *; split; intros EQ; exfalso;
    destruct Hmd as [E|[E|E]]; rewrite E in EQ; discriminate.

  (*            1.4: the fast path also needs bits < 8 *)
  Lemma len_fastA : forall s c r R M,
    is_mode s = LEN -> 6 <= ir_have r -> 258 <= ir_left r -> ir_bits r < 8 ->
    pinvc NI NO WN TOT0 (mkW s c r) -> LMEMA v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA7 v R ->
    LVARSA v (mkW s c r) R ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm LEN)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_LEN ivar_16 (mkW s c r)) R' M' pc'
      /\ res_frameN v (mkW s c r) M (arm_LEN ivar_16 (mkW s c r)) M'.
  Proof using C FP IFF.
    intros s c r R M Hmode Hh6 Hl258 Hb8r HP HM HX HF HV.
    pose proof (InflA_Len3.len_facts_of_pinv (iaU v) s c r Hmode HP) as HD.
    iv16; rewrite (InflA_LenF.arm_LEN_fast s c r Hh6 Hl258 Hb8r). cbv zeta.
    pose proof HP as HP0. InflArmLib6.open_pinv HP0. InflArmLib6.open_rinv RI. clear PS PX PB PC WI CR SR CI.
    pose proof (proj1 (LXA_U v _) HX) as HXu. InflArmLib6.open_lx HXu.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_FK v C) as HFK.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF; hide DZF; hide DZS.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    (* RESTORE, then the call *)
    (*     (         ): iaf_pre applied in stages, the same arguments in the same order (was one 2.5 s sentence) *)
    pose proof (iaf_pre M R FA ZP S (ir_have r) (ir_hold r) (ir_bits r) (ir_left r) (P0 + ir_put r) (I0 + ir_next r)
                (ir_out r) RNG F9 V24 V30 V21 V26 V19 F18 F25) as IPR.
    specialize (IPR ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Rhold64).
    specialize (IPR ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DZF DSF DZS AmF AmZ AmS ZZ ZS).
    specialize (IPR ltac:(fsl FS) ltac:(fsl FS) ltac:(fsl FS) (la_putc _ _ _ HM) ltac:(fsl FS) ltac:(fsl FS)).
    specialize (IPR ltac:(fsl FS) ltac:(fsl FS) ltac:(fsl FS) ltac:(fsl FS) ltac:(fsl FS) (la_outc _ _ _ HM)).
    destruct (IPR (la_map_Z _ _ _ HM) (la_map_S _ _ _ HM) Rf Rz Rs Rzsh Rsh)
      as (R1 & Ms1 & P1 & P10 & P11 & PL1 & Pf1).
    destruct (iaf_call v C RNG FP IFF s c r M R1 HP Hmode Hh6 Hl258 Hb8r HD HM P1
                ltac:(rewrite Pf1 by reflexivity; exact F2) P10 P11)
      as (R2 & m' & Ms2 & B2 & Bkept & HM2 & MF & Hout & HPr & Hmd & Hb8 & Hhold & HPI1
          & (Hsb & Ewr & Ewb & Efl & Ehd & Hmsg)).
    remember (inflate_fast (RESTORE (mkW s c r))) as w1 eqn:Ew1 in *.
    destruct w1 as [s1 c1 r1]. cbn [w_s w_c w_r] in *. subst r1.
    unfold LOAD, wset_r in HPI1 |- *. cbn [w_s w_c w_r] in HPI1 |- *.
    set (r' := mkIR (ic_next_in c1) (ic_avail_in c1) (ic_next_out c1) (ic_avail_out c1) (is_hold s1) (is_bits s1)
                    (ir_in r) (ir_out r) (ir_ret r)) in *.
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) (proj1 (proj2 HPI1))) as (_ & _ & RI1 & _ & _).
    destruct RI1 as (Qnx0 & Qhv0 & Qnh & Qpt0 & Qlf0 & Qpl & Qin & Qout & Qoutp & Qbits & Qhold).
    cbn [w_r] in Qnx0, Qhv0, Qnh, Qpt0, Qlf0, Qpl, Qin, Qout, Qoutp, Qbits, Qhold.
    subst r'. cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret]
      in Qnx0, Qhv0, Qnh, Qpt0, Qlf0, Qpl, Qin, Qout, Qoutp, Qbits, Qhold.
    (* the registers the LOAD leg starts from *)
    (*            1.4: InflA_LenF1a.iaf_pre frame list at 1.4 *)
    assert (KR : forall k : reg, In k if_kept -> reg_in k [1; 10; 11; 12; 13; 20; 22; 23; 26]%bv = false ->
                 getr R2 k = getr R k) by (intros k Hk Hk'; rewrite (Bkept k Hk); exact (Pf1 k Hk')).
    assert (Q9 : getr R2 9 = zw FA) by (rewrite KR; [exact F9 | cbn; clear; tauto | reflexivity]).
    assert (Q18 : getr R2 18 = zw ZP) by (rewrite KR; [exact F18 | cbn; clear; tauto | reflexivity]).
    assert (Q25 : getr R2 21 = zw SHB) by (rewrite KR; [exact F25 | cbn; clear; tauto | reflexivity]).
    assert (QL : LFREGSA ZP S R2).
    { destruct PL1 as (L22 & L21 & L27 & L26). unfold LFREGSA.
      rewrite !Bkept by (cbn; clear; tauto). split; [exact L22|]. split; [exact L21|]. split; [exact L27 | exact L26]. }
    pose proof (ia_open v RNG _ m' C FP HM2) as OP2.
    destruct OP2 as [_ _ _ _ _ _ _ _ _ ZS2 ZZ2 FS2 _ _ _ _ _ _].
    pose proof (la_zs _ _ _ HM2) as (Y0 & Y8 & _ & Y24 & Y32 & _). cbn [w_c] in Y0, Y8, Y24, Y32.
    rewrite Z.add_0_r in Y0.
    pose proof (la_sc _ _ _ HM2) as Ysc. cbn [w_s] in Ysc.
    pose proof (isl_mode s6a_segs IA_LENFIX IA_DISTFIX m' S _ _ Ysc) as YS8.
    pose proof (isl_hold s6a_segs IA_LENFIX IA_DISTFIX m' S _ _ Ysc) as YS80.
    pose proof (isl_bits s6a_segs IA_LENFIX IA_DISTFIX m' S _ _ Ysc) as YS88.
    cbn [iset_head is_mode is_hold is_bits] in YS8, YS80, YS88.
    assert (Hmd' : 0 <= is_mode s1 < 2 ^ 31) by (destruct Hmd as [E|[E|E]]; rewrite E; unfold LEN, TYPE, BAD; lia).
    assert (Hh8 : 0 <= is_hold s1 < 2 ^ 64).
    { assert (2 ^ is_bits s1 <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia). lia. }
    assert (WF2 : forall x : word, (FA + 424 <= bv_unsigned x < FA + 432) \/ (FA + 496 <= bv_unsigned x < FA + 504) ->
                  m' x <> None) by (intros x Hx; apply (la_map_f _ _ _ HM2); lia).
    (* LMEMA for LOAD's walk state, the model's side conditions, the frame so far *)
    pose proof (lmemA_load v s1 c1 r m' C HM2 Hout ltac:(lia) ltac:(lia)) as HML.
    unfold LOAD, wset_r in HML. cbn [w_s w_c w_r] in HML.
    assert (Hmsg' : -1 <= ic_msg c1 <= 27).
    { destruct Hmsg as [E | [E|[E|[E|E]]]]; [rewrite E; exact Xmsg | discriminate E | injection E as E | injection E as E
                                             | injection E as E]; rewrite E; cbv; split; discriminate. }
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hlive : InflCtx6.live_mode (is_mode s1))
      by (unfold InflCtx6.live_mode; destruct Hmd as [E|[E|E]]; rewrite E; unfold LEN, TYPE, BAD, SYNC; discriminate).
    assert (MFL : MFRAMEAN v (ir_put r) (ic_next_out c1) M (iaf_mem2 m' FA (P0 + ic_next_out c1) (I0 + ic_next_in c1))).
    { eapply MFRAMEAN_trans; [exact MF|]. unfold iaf_mem2.
      (*            1.4: iaf_mem2 stores frame 496 (next) first, then frame 424 (put) *)
      apply (MFRAMEAN_trans v _ (ic_next_out c1) _ _ (wbytes m' (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ic_next_in c1))));
        mfw. }
    assert (HF3g : forall R3, getr R3 1 = zw (S + 8) -> getr R3 30 = zw (shadow_of (S + 8)) -> getr R3 31 = zw (S + 108)
                   -> getr R3 28 = zw (S + 28) -> getr R3 7 = zw (S + 56) -> getr R3 10 = zw (ca_FK v) ->
                   (forall q, reg_in q [1; 10; 11; 12; 13; 14; 19; 30; 27; 20; 31; 28; 29; 7]%bv = false ->
                              getr R3 q = getr R2 q) ->
                   LFIXA v R3).
    { intros R3 G7 G22 G28 G29 G31 G10 Gf.
      assert (KQ : forall k : reg, In k if_kept -> reg_in k [1; 10; 11; 12; 13; 20; 22; 23; 26]%bv = false ->
                   reg_in k [1; 10; 11; 12; 13; 14; 19; 30; 27; 20; 31; 28; 29; 7]%bv = false -> getr R3 k = getr R k)
        by (intros k Hk Hk' Hk''; rewrite (Gf k Hk''); exact (KR k Hk Hk')).
      unfold LFIXA.
      split; [rewrite Gf by reflexivity; exact B2|].
      split; [rewrite KQ by (first [cbn; clear; tauto | reflexivity]); exact F8|].
      split; [rewrite KQ by (first [cbn; clear; tauto | reflexivity]); exact F9|].
      split; [rewrite KQ by (first [cbn; clear; tauto | reflexivity]); exact F18|].
      split; [rewrite KQ by (first [cbn; clear; tauto | reflexivity]); exact F25|].
      split; [rewrite KQ by (first [cbn; clear; tauto | reflexivity]); exact F23|].
      split; [rewrite KQ by (first [cbn; clear; tauto | reflexivity]); exact F20|].
      split; [exact G7|]. split; [exact G22|]. split; [exact G28|]. split; [exact G29|]. split; [exact G31|].
      split; [rewrite KQ by (first [cbn; clear; tauto | reflexivity]); exact F3|].
      split; [rewrite KQ by (first [cbn; clear; tauto | reflexivity]); exact F4 | exact G10]. }
    destruct (Z.eqb_spec (is_mode s1) TYPE) as [ET|ET].
    - (* TYPE: back := -1 *)
      (*     (         ): iaf_post_t applied in stages, the same arguments in the same order (was one 4.4 s sentence) *)
      pose proof (iaf_post_t m' R2 FA ZP S (P0 + ic_next_out c1) (ca_FK v) (I0 + ic_next_in c1) (ic_avail_out c1)
                  (ic_avail_in c1) (is_hold s1) (is_bits s1) (is_mode s1) RNG Q9 QL Q18 Q25) as IPT.
      specialize (IPT ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HFK).
      specialize (IPT ltac:(lia) ltac:(lia) ltac:(lia) Hh8 ltac:(lia) Hmd' DZF DSF DZS AmF AmZ AmS ZZ2 ZS2).
      specialize (IPT ltac:(fsl FS2) ltac:(fsl FS2) ltac:(fsl FS2) ltac:(fsl FS2) ltac:(fsl FS2)).
      specialize (IPT ltac:(fsl FS2) ltac:(fsl FS2) ltac:(fsl FS2) ltac:(fsl FS2)).
      specialize (IPT ltac:(fsl FS2) ltac:(fsl FS2) ltac:(fsl FS2) ltac:(fsl FS2)).
      destruct (IPT Y24 Y0 Y32 Y8 YS80 YS88 YS8 ltac:(fsl FS2)
                  ltac:(intros x Hx; apply (la_map_S _ _ _ HM2); lia) WF2 Rf Rz Rs Rzsh Rsh ET)
        as (R3 & Ms3 & G30 & G24 & G26 & G19 & G7 & G22 & G29 & G28 & G31 & G10 & Gf).
      set (s1' := iset_back s1 (-1)).
      set (w' := mkW s1' c1 (mkIR (ic_next_in c1) (ic_avail_in c1) (ic_next_out c1) (ic_avail_out c1) (is_hold s1)
                                  (is_bits s1) (ir_in r) (ir_out r) (ir_ret r))).
      set (M3 := wbytes (iaf_mem2 m' FA (P0 + ic_next_out c1) (I0 + ic_next_in c1)) (zw (S + 7164)) (Z_to_le_bytes 4 (-1))).
      pose proof (lmemA_upd_back v _ _ (-1) C HML ltac:(cbn [w_r ir_put]; lia)) as HM3.
      cbn [wset_s w_s w_c w_r] in HM3. fold s1' w' M3 in HM3.
      assert (HX3 : LXA v w').
      { apply LXA_U. subst w' s1'.
        apply (InflArmLib6.LX_step0 (iaU v) s c r _ c1 _ HXu NH NB); cbn [ir_in ir_ret];
          [ destruct s1; exact Ewr | destruct s1; exact Ewb | destruct s1; exact Efl
          | replace (is_mode (iset_back s1 (-1))) with (is_mode s1) by (destruct s1; reflexivity); exact Hlive
          | replace (is_mode (iset_back s1 (-1))) with (is_mode s1) by (destruct s1; reflexivity);
            destruct Hmd as [E|[E|E]]; rewrite E; reflexivity
          | reflexivity | exact Xret | exact Hmsg' | destruct s1; exact Ehd | bk3 s1 Hmd ]. }
      pose proof (HF3g R3 G7 G22 G28 G29 G31 G10 Gf) as HF3.
      assert (Em : is_mode s1' = TYPE) by (subst s1'; destruct s1; cbn in ET |- *; exact ET).
      destruct (ia_head_entryN v C RNG w' R3 M3 FP HM3 HX3 HF3 G24 G26 G19 G30
                  ltac:(subst w'; cbn [w_s]; rewrite Em; unfold HEAD, TYPE, MEM; lia)
                  ltac:(subst w'; cbn [w_r ir_put]; lia) ltac:(subst w'; cbn [w_r ir_next]; lia))
        as (R' & M' & Ms4 & HE & MF4).
      assert (MFN : MFRAMEAN v (ir_put r) (ic_next_out c1) M M').
      { eapply MFRAMEAN_trans; [| exact MF4]. subst M3.
        apply (MFRAMEAN_trans v _ (ic_next_out c1) _ _ (iaf_mem2 m' FA (P0 + ic_next_out c1) (I0 + ic_next_in c1)));
          [exact MFL | mfw]. }
      cbv iota. fold s1' w'.
      exists R', M', (pca_arm (is_mode (w_s w'))).
      split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 |
                eapply mstepsF_trans; [exact Ms3 | exact Ms4]]]|].
      split.
      + cbn [arm_postA]. split; [reflexivity|]. split; [exact HE|].
        split; [subst w' s1'; destruct Hsb as (Sb1 & Sb2 & Sb3); destruct s1; cbn in Sb1, Sb2, Sb3 |- *;
                split; [exact Sb1 | split; [exact Sb2 | exact Sb3]]|].
        subst w'. cbn [w_r ir_put]. exact (MFRAMEAN_of v _ _ _ _ MFN).
      + cbn [res_frameN]. subst w'. cbn [w_r ir_put]. exact MFN.
    - (* LEN or BAD: straight back *)
      (*     (         ): iaf_post_n applied in stages, the same arguments in the same order (was one 4.3 s sentence) *)
      pose proof (iaf_post_n m' R2 FA ZP S (P0 + ic_next_out c1) (ca_FK v) (I0 + ic_next_in c1) (ic_avail_out c1)
                  (ic_avail_in c1) (is_hold s1) (is_bits s1) (is_mode s1) RNG Q9 QL Q18 Q25) as IPN.
      specialize (IPN ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HFK).
      specialize (IPN ltac:(lia) ltac:(lia) ltac:(lia) Hh8 ltac:(lia) Hmd' DZF DSF DZS AmF AmZ AmS ZZ2 ZS2).
      specialize (IPN ltac:(fsl FS2) ltac:(fsl FS2) ltac:(fsl FS2) ltac:(fsl FS2) ltac:(fsl FS2)).
      specialize (IPN ltac:(fsl FS2) ltac:(fsl FS2) ltac:(fsl FS2) ltac:(fsl FS2)).
      specialize (IPN ltac:(fsl FS2) ltac:(fsl FS2) ltac:(fsl FS2) ltac:(fsl FS2)).
      destruct (IPN Y24 Y0 Y32 Y8 YS80 YS88 YS8 WF2 Rf Rz Rs Rzsh Rsh ET)
        as (R3 & Ms3 & G30 & G24 & G26 & G19 & G7 & G22 & G29 & G28 & G31 & G10 & Gf).
      set (w' := mkW s1 c1 (mkIR (ic_next_in c1) (ic_avail_in c1) (ic_next_out c1) (ic_avail_out c1) (is_hold s1)
                                 (is_bits s1) (ir_in r) (ir_out r) (ir_ret r))).
      set (M3 := iaf_mem2 m' FA (P0 + ic_next_out c1) (I0 + ic_next_in c1)) in *.
      fold w' in HML.
      assert (HX3 : LXA v w').
      { apply LXA_U. subst w'.
        apply (InflArmLib6.LX_step0 (iaU v) s c r _ c1 _ HXu NH NB); cbn [ir_in ir_ret];
          [ exact Ewr | exact Ewb | exact Efl | exact Hlive | destruct Hmd as [E|[E|E]]; rewrite E; reflexivity
          | reflexivity | exact Xret | exact Hmsg' | exact Ehd | bk3 s1 Hmd ]. }
      pose proof (HF3g R3 G7 G22 G28 G29 G31 G10 Gf) as HF3.
      destruct (ia_head_entryN v C RNG w' R3 M3 FP HML HX3 HF3 G24 G26 G19 G30
                  ltac:(subst w'; cbn [w_s]; destruct Hmd as [E|[E|E]]; rewrite E; unfold HEAD, LEN, TYPE, BAD, MEM; lia)
                  ltac:(subst w'; cbn [w_r ir_put]; lia) ltac:(subst w'; cbn [w_r ir_next]; lia))
        as (R' & M' & Ms4 & HE & MF4).
      assert (MFN : MFRAMEAN v (ir_put r) (ic_next_out c1) M M') by (eapply MFRAMEAN_trans; [exact MFL | exact MF4]).
      cbv iota. fold w'.
      exists R', M', (pca_arm (is_mode (w_s w'))).
      split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 |
                eapply mstepsF_trans; [exact Ms3 | exact Ms4]]]|].
      split.
      + cbn [arm_postA]. split; [reflexivity|]. split; [exact HE|].
        split; [subst w'; cbn [w_s]; exact Hsb|].
        subst w'. cbn [w_r ir_put]. exact (MFRAMEAN_of v _ _ _ _ MFN).
      + cbn [res_frameN]. subst w'. cbn [w_r ir_put]. exact MFN.
  Qed.
End Fast.
End FXG.
