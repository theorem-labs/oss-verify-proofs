(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver world, the N-forms back: 1 `proj1 NPw` (the driver's NPA is the bound itself); 1 theorem(s) renamed _N with the lead's statements given back: dist_armA *)
(*                    driver (unpadded) world, fifth pass: the input guard 4 < NI -> 0 < NI *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (2 next, 0 index) *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (4) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_DiA4a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5's distance half (       ,           ;          ): the DIST arm statement
  (InflA_LenWa.arm_stmtA_L
   DIST, hence InflCtx6a.arm_stmtA DIST), the twin of                              
   - dist_coreA: from DIST's arm with LMEMAN (LENEXT's tail falls in here), against J6U's arm_DIST_dec1: the first
     level (InflA_DiA1a.dist1A) to here's decode point or the leave; a terminal `here` (InflA_Di2a.idterm) or a link
     (idlink, the second level's loop InflA_DiA2a.id_dist2_loop or its leave through iddry2, then idend2) into the
     common tail, InflA_DiA3a.dist_tailA (dist_res: DISTEXT's body or BAD);
   - dist_armA_N: the arm. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateArms Inflate
  InflateInv InflateInvC InflateInvRun InflateInvTab InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym2p.   (*                  , driver world: the      tree's J6BP text again (J6S/IbA_LenSym2_free is absent there) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflNeed6 InflDec6 InflA_Dist3 InflA_Dist6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflTab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflTab6b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_DeA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Di1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Di2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_DiA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_DiA2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_DiA3a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import IvA.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module DF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflA_Dist3.
Module DD := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflA_Dist6.InflA_Dist5.

(* a fact hidden from lia *)
Local Definition mhd (P : Prop) : Prop := P.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Abbreviation pull1 := InflNeed6.pull1.
Local Ltac fsl FS := apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac mfw := apply MFRAMEAN_w; [lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?length_Z_to_le_bytes in Hy;
                  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].

(** a distance code's terminal entry has op >= 16 *)
Lemma term_dists_op16 : forall m e, term_ok DISTS m e = true -> is_linkop (code_op e) = false -> 16 <= code_op e.
Proof.
  intros m e T NL. apply is_linkop_false in NL. pose proof (code_op_range e) as Ro.
  destruct (Z.eq_dec (code_op e) 0) as [E0|E0]; [|lia].
  exfalso. unfold term_ok in T. cbv beta iota zeta in T. rewrite E0 in T.
  apply andb_prop in T as [_ T]. apply orb_prop in T as [T|T]; cbn in T; [discriminate T|].
  apply andb_prop in T as [T _]. apply andb_prop in T as [T _]. discriminate T.
Qed.

(** term_ok with a smaller bits bound holds with 15 *)
Lemma term_ok_15 : forall ty m e, m <= 15 -> term_ok ty m e = true -> term_ok ty 15 e = true.
Proof.
  intros ty m e Hm T. unfold term_ok in *. cbv beta zeta in *.
  apply andb_prop in T as [T1 T2]. apply andb_prop in T1 as [T1a T1b].
  rewrite T1a, T2. apply Z.leb_le in T1b. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity.
Qed.

Section DCore.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WN := (ca_WN v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Lemma dist_coreA : forall s c r R M,
    is_mode s = DIST -> DF.dist_facts (iaU v) s c -> RINV NI NO r ->
    LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm DIST)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_DIST ivar_16 (mkW s c r)) R' M' pc'
      /\ res_frameN v (mkW s c r) M (arm_DIST ivar_16 (mkW s c r)) M'.
  Proof using C FP.
    intros s c r R M Hm HD RI HMN HX HF HV C504 N4.
    pose proof HD as HD0.
    destruct HD0 as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & (extD & TD & HextD) & Hdofs).
    cbn [InflCtx6.cv_NI InflCtx6.cv_NO InflCtx6.cv_WN iaU] in CI, Hwl, Hws, Hwb.
    iv16; rewrite (DD.arm_DIST_dec1 s c r).
    pose proof (dist1A v C RNG FP s c r R M Hm HD RI HMN HX HF HV N4) as D1.
    destruct (DECODE1 (is_distcode s) (is_distbits s) (mkW s c r)) as [lc w1 | w1 | rc w1]; [| | contradiction].
    2: { (* the input ran out in the first level *)
      destruct D1 as (R1 & Ms1 & LP & Ep). exists R1, M, pca_leave. split; [exact Ms1|].
      split.
      - cbn [arm_postA]. split; [reflexivity|]. split; [exact LP|]. rewrite Ep. exact (MFRAMEA_refl v _ M).
      - cbn [res_frameN]. rewrite Ep. exact (MFRAMEAN_refl v _ M). }
    destruct D1 as (r1 & R1 & -> & Ms1 & DR & Elc & Hcb & RI1 & S5 & T5 & N41).
    destruct DR as (Q11 & Q16 & Q17 & Q5 & Q14 & Q26 & Q15 & Q1 & Q27 & Q28 & Qf).
    pose proof S5 as (S5a & S5b & S5c & S5d & S5e).
    pose proof RI1 as RI1'. InflArmLib6.open_rinv RI1'.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
    assert (HI47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    pose proof HMN as (n0 & HM0).
    assert (HM : LMEMA v (mkW s c (irset_next r n0)) M) by exact HM0. clear HM0.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DSF; hide DZF; hide DZS.
    pose proof (tab_ok_root _ _ _ _ TD) as (Rt1 & Rt2 & Rt3).
    assert (Hn0 : 0 < cext (is_distcode s))
      by (pose proof (Z.pow_pos_nonneg 2 (is_distbits s) ltac:(lia) ltac:(lia)); lia).
    pose proof (ctab6a_cells v _ M (is_distcode s) HM Hdofs) as TAB. cbn [w_s] in TAB.
    pose proof (ia_tab_sh v C RNG _ M (is_distcode s) FP HM Hdofs Hn0)
      as (A0 & An & AmA & ZA & RA & RAsh & DAF & DAB).
    assert (TABc : cells s6a_segs M (ctab6a v (is_distcode s)) 4 4 (cext (is_distcode s)) (code_at s (is_distcode s)))
      by (intros i Hi; rewrite code_at_cat; exact (TAB i Hi)).
    assert (C248 : cell s6a_segs M (FA + 240) 8 (S + 7164)) by fsl FS.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (split; [lia|]; apply (Z.lt_le_trans _ (2 ^ ir_bits r1)); [lia | apply Z.pow_le_mono_r; lia]).
    set (idx := BITSv (ir_hold r1) (is_distbits s)) in *.
    assert (Hidx : 0 <= idx < 2 ^ is_distbits s) by (subst idx; apply BITSv_bound; lia).
    pose proof (code_bits_range lc) as Rbl. pose proof (code_op_range lc) as Rol. pose proof (code_val_range lc) as Rvl.
    assert (HX1 : LXA v (mkW s c r1)) by exact (LXA_rset v (mkW s c r) r1 HX S5c S5e S5d S5b).
    assert (G30 : getr R1 29 = zw (ir_left r1)) by (rewrite Qf by reflexivity; rewrite S5b; exact V30).
    assert (G9 : getr R1 9 = zw FA) by (rewrite Qf by reflexivity; exact F9).
    assert (G25 : getr R1 21 = zw SHB) by (rewrite Qf by reflexivity; exact F25).
    pose proof (tab_root_entry DISTS _ _ _ idx TD Hidx) as (Bb & _ & Bext & ENT).
    rewrite <- code_at_cat in Bb, ENT. rewrite <- Elc in Bb, ENT.
    destruct ENT as [(NL & TM) | (Lop & Lb & Lv & Lx & SUB)].
    - (* here is a terminal *)
      assert (Hop16 : 16 <= code_op lc) by exact (term_dists_op16 _ _ TM NL).
      assert (E240 : (Z.land (code_op lc) 240 =? 0) = false)
        by (rewrite <- DF.op_lt16_240 by lia; apply Z.ltb_ge; lia).
      rewrite (DD.dist_after1_term s lc c r1 E240).
      destruct (idterm M R1 FA S (ctab6a v (is_distcode s)) (cext (is_distcode s)) idx (ir_hold r1) (ir_bits r1)
                  (I0 + ir_next r1) (ir_have r1) (ir_left r1) (code_at s (is_distcode s)) RNG
                  Q11 ltac:(rewrite Q16, Elc; reflexivity) Q26 Q14 Q15 Q17 Q5 G30 G9 G25 FA0 ltac:(lia) A0 An
                  ltac:(lia) Hh64 ltac:(rewrite <- Elc; lia) ltac:(lia) ltac:(lia) ltac:(lia) AmF AmA ZA TABc C248 Rf RA
                    RAsh
                  ltac:(rewrite <- Elc; lia))
        as (R2 & Ms2 & T21 & T24 & T13 & T17 & T6 & T12 & Tfr).
      rewrite <- Elc in T13, T6, T12.
      assert (HMN1 : LMEMAN v (mkW (iset_back s (swrap32 (is_back s))) c r1) M).
      { rewrite (DF.swrap32_smallv (is_back s)) by lia. rewrite DF.iset_back_self.
        exact (lmemAN_rsetD v s c r r1 M HMN S5a S5d S5e). }
      destruct (dist_tailA v C RNG FP s c r1 R2 R M (is_back s) lc Hm HD RI1 (term_ok_15 DISTS (is_distbits s) lc
        ltac:(lia) TM) Hcb
                  HMN1 HX1 HF
                  ltac:(intros q Hq; rewrite Tfr by (eapply reg_in_sub; [| exact Hq]; reflexivity);
                        apply Qf; eapply reg_in_sub; [| exact Hq]; reflexivity)
                  C504 T13 ltac:(rewrite Tfr by reflexivity; exact Q14) ltac:(rewrite Tfr by reflexivity; exact Q26)
                  T12 T6 T21 T24 T17 ltac:(rewrite Tfr by reflexivity; exact Q1)
                  ltac:(rewrite Tfr by reflexivity; exact Q27) ltac:(rewrite Tfr by reflexivity; exact G30)
                  ltac:(rewrite Tfr by reflexivity; exact Q28)
                  ltac:(rewrite Tfr by reflexivity; rewrite Qf by reflexivity; exact F29)
                  ltac:(rewrite Tfr by reflexivity; rewrite Qf by reflexivity; exact F31) N41)
        as (R' & M' & pc' & Ms3 & HPOST & HFR).
      exists R', M', pc'.
      split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]|].
      split.
      + apply (arm_postA_chainD v (mkW s c r) (mkW s c r1) M M _ R' M' pc' HPOST);
          [exact (same_blocksA_refl s) | cbn [w_r]; rewrite S5a; exact (MFRAMEA_refl v _ M)].
      + apply (res_frameN_chain v (mkW s c r) (mkW s c r1) M M _ M' HFR).
        cbn [w_r]. rewrite S5a. exact (MFRAMEAN_refl v _ M).
    - (* here is a link: the second level *)
      rewrite ?Z.shiftl_1_l in Lv, Lx.
      assert (Hop : 1 <= code_op lc <= 15) by lia.
      assert (E240 : (Z.land (code_op lc) 240 =? 0) = true)
        by (rewrite <- DF.op_lt16_240 by lia; apply Z.ltb_lt; lia).
      assert (HNEED2 : forall h, 0 <= h -> code_bits (code_at s (is_distcode s) (ls_idx2 lc h)) <= 15).
      { intros h Hh. unfold ls_idx2. rewrite Lb.
        pose proof (shiftr_BITSv_sub h (is_distbits s) (code_op lc) ltac:(lia) ltac:(lia)) as J.
        destruct (SUB (Z.shiftr (BITSv h (is_distbits s + code_op lc)) (is_distbits s)) J) as (_ & TS).
        rewrite <- code_at_cat in TS. unfold term_ok in TS. cbv beta zeta in TS.
        apply andb_prop in TS as [TS _]. apply andb_prop in TS as [_ TS]. apply Z.leb_le in TS. lia. }
      assert (HIX2 : forall h, 0 <= h -> ls_idx2 lc h < cext (is_distcode s)).
      { intros h Hh. unfold ls_idx2. rewrite Lb.
        pose proof (shiftr_BITSv_sub h (is_distbits s) (code_op lc) ltac:(lia) ltac:(lia)) as J. lia. }
      assert (TERM2 : forall h, 0 <= h -> term_ok DISTS 15 (code_at s (is_distcode s) (ls_idx2 lc h)) = true
                                 /\ is_linkop (code_op (code_at s (is_distcode s) (ls_idx2 lc h))) = false).
      { intros h Hh. unfold ls_idx2. rewrite Lb.
        pose proof (shiftr_BITSv_sub h (is_distbits s) (code_op lc) ltac:(lia) ltac:(lia)) as J.
        destruct (SUB (Z.shiftr (BITSv h (is_distbits s + code_op lc)) (is_distbits s)) J) as (NL2 & TS).
        rewrite <- code_at_cat in NL2, TS. split; [exact (term_ok_15 DISTS (15 - is_distbits s) _ ltac:(lia) TS) | exact
          NL2]. }
      assert (Hbo : 1 <= code_bits lc + code_op lc <= 15) by lia.
      assert (Hix1 : ls_idx2 lc (ir_hold r1) < cext (is_distcode s)) by (apply HIX2; lia).
      pose proof (ls_idx2_nonneg lc (ir_hold r1)) as Hix0.
      assert (Hrb : 0 <= ir_bits r1 < 64) by lia.
      assert (C440 : cell s6a_segs M (FA + 456) 8 (S + 28)) by fsl FS.
      assert (C472 : cell s6a_segs M (FA + 464) 8 (S + 108)) by fsl FS.
      assert (C480 : cell s6a_segs M (FA + 480) 8 (S + 56)) by fsl FS.
      assert (C448 : cell s6a_segs M (FA + 448) 8 (shadow_of (S + 8))) by fsl FS.
      pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
      pose proof (isl_back s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CBK. cbn [iset_head is_back] in CBK.
      assert (CBK' : cell s6a_segs M (S + 7164) 4 (is_back s mod 2 ^ 32)).
      { apply (cell_mod s6a_segs M _ 4 (is_back s)); [exact CBK|]. change (8 * Z.of_nat 4) with 32. apply Z.mod_mod.
        lia. }
      assert (Hbm : 0 <= is_back s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
      assert (WBK : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> M x <> None)
        by (intros x Hx; apply WW; right; left; lia).
      assert (DSF' : S + 7176 <= FA \/ FA + 512 <= S) by exact DSF.
      (* the back store of the second level's end, on the model's side *)
      set (bk1 := swrap32 (is_back s + code_bits lc)).
      pose proof (lmemA_upd_back v (mkW s c (irset_next r n0)) M bk1 C HM ltac:(cbn [w_r ir_put irset_next]; lia)) as
        KB.
      cbn [wset_s w_s w_c w_r] in KB.
      assert (EMb : idend2_mem M S (code_bits lc) (is_back s mod 2 ^ 32)
                    = wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk1)).
      { unfold idend2_mem. rewrite InflArmLib6.szwrap32_of_mod32 by lia. subst bk1.
        rewrite (DX.le4_swrap32 (is_back s + code_bits lc)). reflexivity. }
      assert (C504b : cell s6a_segs (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk1)) (FA + 488) 8 (Z.shiftr (S + 108)
        3)).
      { apply cell_write_other; [exact C504 | lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; cbn; lia
                                | rewrite length_Z_to_le_bytes; cbn; lia]. }
      assert (MFb : MFRAMEAN v (ir_put r) (ir_put r) M (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk1))) by mfw.
      (* from the second level's end with the C locals r2 (the link's entry from r1's hold), on to the tail *)
      assert (END : forall r2 R3, RINV NI NO r2 -> same5 r1 r2 ->
                code_bits lc + code_bits (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2))) <= ir_bits r2 ->
                getr R3 11 = zw (ctab6a v (is_distcode s) + 4 * ls_idx2 lc (ir_hold r2)) ->
                getr R3 13 = zw (code_bits (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2)))) ->
                (*            1.4 (InflA_Di2a.idend2): bits in t2 (x7), np in s10 (x26), left in s6 (x22), t6 (x31)
                   = S + 108, ra (x1) = S + 8; the second loop also writes t5 (x30), which idend2 restores *)
                getr R3 16 = zw (code_bits lc) -> getr R3 7 = zw (ir_bits r2) -> getr R3 26 = zw (I0 + ir_next r2) ->
                getr R3 22 = zw (ir_left r1) -> getr R3 20 = zw (ir_hold r2) -> getr R3 27 = zw (ir_have r2) ->
                getr R3 31 = zw (S + 108) -> getr R3 9 = zw FA -> getr R3 21 = zw SHB ->
                (forall q, reg_in q [30; 22; 5; 6; 1; 11; 12; 13; 14; 15; 16; 17; 19; 26; 27; 20; 23; 31; 28; 29; 7]%bv
                  = false ->
                   getr R3 q = getr R q) ->
                getr R3 1 = zw (S + 8) -> getr R3 23 = zw (S + 116) ->
                0 <= ir_next r2 ->   (* HNE-2 A7 *)
                exists R' M' pc', mstepsF s6a_segs RNG (mkst R3 (zw idi_C2) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
                  /\ arm_postA v (mkW s c r) M (DF.dist_res (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2)))
                                                  (is_back s + code_bits lc) s c (DF.rdrop r2 (code_bits lc))) R' M' pc'
                  /\ res_frameN v (mkW s c r) M (DF.dist_res (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2)))
                                                  (is_back s + code_bits lc) s c (DF.rdrop r2 (code_bits lc))) M').
      { intros r2 R3 RI2 S52 HIT2 H11 H13 H16 H7 H19 H21 H26 H24 H31 H9 H25 Hfr3 H1 H27 N42.
        pose proof S52 as (S2a & S2b & S2c & S2d & S2e).
        pose proof RI2 as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11).
        assert (Hh2 : 0 <= ir_hold r2 < 2 ^ 64)
          by (clear - W10 W11; pose proof (Z.pow_lt_mono_r 2 (ir_bits r2) 64 ltac:(lia) ltac:(lia)); lia).
        pose proof (TERM2 (ir_hold r2) ltac:(lia)) as (TM2 & NL2).
        pose proof (code_bits_range (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2)))) as Rb2.
        pose proof (HIX2 (ir_hold r2) ltac:(lia)) as Hix2. pose proof (ls_idx2_nonneg lc (ir_hold r2)) as Hix20.
        destruct (idend2 M R3 FA S (ctab6a v (is_distcode s)) (cext (is_distcode s)) (ls_idx2 lc (ir_hold r2))
                    (code_bits lc) (ir_hold r2) (ir_bits r2) (I0 + ir_next r2) (ir_left r1) (is_back s mod 2 ^ 32)
                    (code_at s (is_distcode s)) RNG H11 H16 H7 H19 H21 H31 C448 C480 H26 H9 H25 FA0 ltac:(lia) A0 An
                    ltac:(lia) ltac:(lia) Hh2 ltac:(lia) ltac:(lia) Hbm DSF' AmF AmS AmA ZS ZA TABc C440 C472 C248
                    CBK' WBK Rf Rs Rsh RA RAsh)
          as (R4 & Ms4 & E6 & E28 & E31 & E17 & E12 & E26 & E14 & E29 & E19 & E30 & E7 & Efr).
        rewrite EMb in Ms4.
        set (r' := DF.rdrop r2 (code_bits lc)).
        destruct (InflateInvRun.RINV_drop NI NO ltac:(lia) ltac:(lia) r2 (code_bits lc) RI2 ltac:(lia)) as (EW & RId).
        assert (RI' : RINV NI NO r') by (subst r'; unfold DF.rdrop; rewrite EW; exact RId).
        assert (HMN' : LMEMAN v (mkW (iset_back s (swrap32 (is_back s + code_bits lc))) c r')
                         (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk1))).
        { exists n0. exact (lmemA_rset v (mkW (iset_back s bk1) c (irset_next r n0)) (irset_next r' n0) _ KB eq_refl
                              ltac:(subst r'; cbn; lia) ltac:(subst r'; cbn; lia) ltac:(subst r'; cbn; lia)). }
        assert (HX' : LXA v (mkW s c r'))
          by (exact (LXA_rset v (mkW s c r) r' HX ltac:(subst r'; cbn; lia) ltac:(subst r'; cbn; lia)
                       ltac:(subst r'; cbn; lia) ltac:(subst r'; cbn; lia))).
        destruct (dist_tailA v C RNG FP s c r' R4 R (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk1))
                    (is_back s + code_bits lc) (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2))) Hm HD RI' TM2
                    ltac:(subst r'; cbn [DF.rdrop ir_bits irset_bits irset_hold]; rewrite EW; lia)
                    HMN' HX' HF
                    ltac:(apply (ida_frame_restore1 R4 R (30%bv : reg)); [rewrite E30, F22; reflexivity|];
                          intros q Hq; rewrite Efr by (eapply reg_in_sub; [| exact Hq]; reflexivity); exact (Hfr3 q Hq))
                    C504b ltac:(rewrite Efr by reflexivity; exact H13)
                    ltac:(rewrite E14; subst r'; cbn [DF.rdrop ir_bits irset_bits irset_hold]; rewrite EW; reflexivity)
                    ltac:(rewrite E26; subst r'; cbn [DF.rdrop ir_hold irset_bits irset_hold];
                          rewrite Z.shiftr_div_pow2 by lia; reflexivity)
                    E12 E6 E19 ltac:(rewrite Efr by reflexivity; exact H24) E17
                    ltac:(rewrite Efr by reflexivity; exact H1) ltac:(rewrite Efr by reflexivity; exact H27)
                    ltac:(rewrite E29; subst r'; cbn [DF.rdrop ir_left irset_bits irset_hold]; rewrite S2b; reflexivity)
                    E31 E28 E7
                    ltac:(subst r'; cbn [DF.rdrop ir_next irset_bits irset_hold]; lia))
          as (R' & M' & pc' & Ms5 & HPOST & HFR).
        exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms4 | exact Ms5]|].
        split.
        - apply (arm_postA_chainD v (mkW s c r) (mkW s c r') M _ _ R' M' pc' HPOST);
            [exact (same_blocksA_refl s) |].
          cbn [w_r]. subst r'. cbn [DF.rdrop ir_put irset_bits irset_hold]. rewrite S2a, S5a.
          exact (MFRAMEAN_of v _ _ _ _ MFb).
        - apply (res_frameN_chain v (mkW s c r) (mkW s c r') M _ _ M' HFR).
          cbn [w_r]. subst r'. cbn [DF.rdrop ir_put irset_bits irset_hold]. rewrite S2a, S5a. exact MFb. }
      (* the model's second-level lookup *)
      pose proof (code_bits_range (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r1)))) as Rb2.
      pose proof (HNEED2 (ir_hold r1) ltac:(lia)) as N2.
      assert (EDEC : DECODE2 (is_distcode s) lc (mkW s c r1)
                     = if code_bits lc + code_bits (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r1))) <=? ir_bits r1
                       then ARun (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r1))) (mkW s c r1)
                       else (PULLBYTE ;; DECODE_k 7 (is_distcode s) (ls_idx2 lc)
                               (fun here => wrap32 (code_bits lc + code_bits here)))%am (mkW s c r1)).
      { unfold DECODE2. rewrite InflDec6.DECODE_k_S. cbv beta.
        change (code_val lc + Z.shiftr (BITSv (ir_hold r1) (code_bits lc + code_op lc)) (code_bits lc))
          with (ls_idx2 lc (ir_hold r1)).
        rewrite wrap32_id by lia. reflexivity. }
      assert (Hop' : 0 <= code_op (code_at s (is_distcode s) idx) <= 15) by (rewrite <- Elc; lia).
      assert (Hbo' : 1 <= code_bits (code_at s (is_distcode s) idx) + code_op (code_at s (is_distcode s) idx) <= 15)
        by (rewrite <- Elc; lia).
      assert (Hix' : ls_idx2 (code_at s (is_distcode s) idx) (ir_hold r1) < cext (is_distcode s)) by (rewrite <- Elc;
        lia).
      destruct (Z.leb_spec (code_bits lc + code_bits (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r1)))) (ir_bits
        r1))
        as [HIT|MISS].
      + (* the link's entry needs no byte *)
        assert (HD2 : DECODE2 (is_distcode s) lc (mkW s c r1)
                      = ARun (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r1))) (mkW s c r1))
          by (rewrite EDEC; try rewrite (proj2 (Z.leb_le _ _) HIT); reflexivity).
        rewrite (DD.dist_after1_link s lc c r1 _ r1 E240 HD2).
        destruct (idlink M R1 FA S (ctab6a v (is_distcode s)) (cext (is_distcode s)) idx (ir_hold r1) (ir_bits r1)
                    (I0 + ir_next r1) (ir_have r1) (ir_left r1) (code_at s (is_distcode s)) RNG
                    Q11 ltac:(rewrite Q16, Elc; reflexivity) Q26 Q14 Q15 Q17 Q5 G30 G9 G25 FA0 ltac:(lia) A0 An
                    ltac:(lia) Hh64 ltac:(rewrite <- Elc; lia) ltac:(lia) ltac:(lia) ltac:(lia) AmF AmA ZA TABc C248 Rf
                      RA
                    RAsh Hop' Hbo' Hix' true ltac:(rewrite <- Elc; exact HIT))
          as (R2 & Ms2 & L11 & L13 & L28 & L6 & L21 & L19 & L24 & L7 & _ & Lfr).
        rewrite <- Elc in L11, L13.
        destruct (END r1 R2 RI1 (same5_refl r1) HIT L11 L13 ltac:(rewrite Lfr by reflexivity; exact Q16) L7 L19
                    L21 ltac:(rewrite Lfr by reflexivity; exact Q26) L24
                    ltac:(rewrite Lfr by reflexivity; exact Q28)
                    ltac:(rewrite Lfr by reflexivity; exact G9) ltac:(rewrite Lfr by reflexivity; exact G25)
                    ltac:(intros q Hq; rewrite Lfr by (eapply reg_in_sub; [| exact Hq]; reflexivity);
                          apply Qf; eapply reg_in_sub; [| exact Hq]; reflexivity)
                    ltac:(rewrite Lfr by reflexivity; exact Q1) ltac:(rewrite Lfr by reflexivity; exact Q27) N41)
          as (R' & M' & pc' & Ms3 & HPOST & HFR).
        exists R', M', pc'.
        split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]|].
        split; [exact HPOST | exact HFR].
      + (* the second loop *)
        destruct (idlink M R1 FA S (ctab6a v (is_distcode s)) (cext (is_distcode s)) idx (ir_hold r1) (ir_bits r1)
                    (I0 + ir_next r1) (ir_have r1) (ir_left r1) (code_at s (is_distcode s)) RNG
                    Q11 ltac:(rewrite Q16, Elc; reflexivity) Q26 Q14 Q15 Q17 Q5 G30 G9 G25 FA0 ltac:(lia) A0 An
                    ltac:(lia) Hh64 ltac:(rewrite <- Elc; lia) ltac:(lia) ltac:(lia) ltac:(lia) AmF AmA ZA TABc C248 Rf
                      RA
                    RAsh Hop' Hbo' Hix' false ltac:(rewrite <- Elc; lia))
          as (R2 & Ms2 & L11 & L13 & L28 & L6 & L21 & L19 & L24 & L7 & L12_29 & Lfr).
        destruct (L12_29 eq_refl) as (L12 & L29).
        pose proof (la_in _ _ _ HM) as IN. cbn [w_c] in IN.
        pose proof (la_sh _ _ _ HM) as (_ & _ & ZI & _).
        pose proof (fun H4 : 0 < NI => ia_fpI4 v RNG FP C H4) as RIn.    (* A7 *)
        pose proof (fun H4 : 0 < NI => ia_fpIs4 v RNG FP C H4) as RIs.
        assert (IJS0 : IDJS2 R2 S I0 r1 R2).
        { unfold IDJS2, id2_frame. split; [exact N41|]. split; [exact L12|]. split; [exact L19|]. split; [exact L7|]. split; [exact L29|].
          split; [exact L24|]. split; [rewrite Lfr by reflexivity; exact Q26|].
          split; [rewrite Lfr by reflexivity; exact Q28|]. intros q _. reflexivity. }
        pose proof (id_dist2_loop M RNG R2 FA S (ctab6a v (is_distcode s)) (cext (is_distcode s)) idx I0 NI NO s
                      (is_distcode s) c ltac:(rewrite Lfr by reflexivity; rewrite Q16, Elc; reflexivity) L6 L28
                      ltac:(rewrite Lfr by reflexivity; exact Q15) ltac:(rewrite Lfr by reflexivity; exact G9)
                      ltac:(rewrite Lfr by reflexivity; exact G25) FA0 ltac:(lia) A0 An ltac:(rewrite <- Elc; lia)
                      ltac:(rewrite <- Elc; lia) ltac:(lia) ltac:(lia) ltac:(lia) CI
                      ltac:(intros h Hh; rewrite <- Elc; exact (HNEED2 h Hh))
                      ltac:(intros h Hh; rewrite <- Elc; exact (HIX2 h Hh)) AmF AmA ZA TABc IN ZI C472 Rf
                      RIn RIs RA RAsh 7%nat r1 R2 IJS0 RI1
                      ltac:(cbv beta; rewrite <- Elc; rewrite wrap32_id by lia; lia)
                      ltac:(cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia)) as LP.
        rewrite <- Elc in LP.
        destruct ((PULLBYTE ;; DECODE_k 7 (is_distcode s) (ls_idx2 lc)
                     (fun here => wrap32 (code_bits lc + code_bits here)))%am (mkW s c r1)) as [here w2 | w2 | rc w2]
          eqn:EL; [| | contradiction].
        * destruct LP as (r2 & R3 & -> & Ms3 & JE & RI2 & S52 & T52 & Eh2 & B2).
          destruct JE as (N42 & J11 & J13 & J19 & J7 & J24 & J26 & J31 & JF). unfold id2_frame in JF. rewrite <- Elc in J11,
            J13.
          assert (HD2 : DECODE2 (is_distcode s) lc (mkW s c r1) = ARun here (mkW s c r2)).
          { rewrite EDEC; try rewrite (proj2 (Z.leb_gt _ _) MISS); first [exact EL | reflexivity]. }
          rewrite (DD.dist_after1_link s lc c r1 here r2 E240 HD2). subst here.
          pose proof S52 as (S2a & S2b & S2c & S2d & S2e).
          cbv beta in B2. rewrite wrap32_id in B2
            by (pose proof (code_bits_range (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2)))); lia).
          destruct (END r2 R3 RI2 S52 ltac:(lia) J11 J13
                      ltac:(rewrite JF by reflexivity; rewrite Lfr by reflexivity; exact Q16) J7 J19
                      ltac:(rewrite JF by reflexivity; exact L21) J26 J24 J31
                      ltac:(rewrite JF by reflexivity; rewrite Lfr by reflexivity; exact G9)
                      ltac:(rewrite JF by reflexivity; rewrite Lfr by reflexivity; exact G25)
                      ltac:(intros q Hq; rewrite JF by (eapply reg_in_sub; [| exact Hq]; reflexivity);
                            rewrite Lfr by (eapply reg_in_sub; [| exact Hq]; reflexivity);
                            apply Qf; eapply reg_in_sub; [| exact Hq]; reflexivity)
                      ltac:(rewrite JF by reflexivity; rewrite Lfr by reflexivity; exact Q1)
                      ltac:(rewrite JF by reflexivity; rewrite Lfr by reflexivity; exact Q27) N42)
            as (R' & M' & pc' & Ms4 & HPOST & HFR).
          exists R', M', pc'.
          split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 |
                    eapply mstepsF_trans; [exact Ms3 | exact Ms4]]]|].
          split; [exact HPOST | exact HFR].
        * (* the input ran out in the second level *)
          destruct LP as (r2 & R3 & -> & Ms3 & JS & RI2 & S52 & T52 & Hz & B2).
          destruct JS as (_ & J12 & J19 & J7 & J29 & J24 & J26 & J31 & JF). unfold id2_frame in JF.
          assert (HD2 : DECODE2 (is_distcode s) lc (mkW s c r1) = ALeave (mkW s c r2)).
          { rewrite EDEC; try rewrite (proj2 (Z.leb_gt _ _) MISS); first [exact EL | reflexivity]. }
          rewrite (DD.dist_after1_leave2 s lc c r1 _ E240 HD2).
          pose proof S52 as (S2a & S2b & S2c & S2d & S2e). unfold tcons in T52.
          pose proof RI2 as (U1 & U2 & U3 & _).
          assert (C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880))
            by (rewrite <- shadow_of_div; fsl FS).
          assert (C296 : cell s6a_segs M (FA + 288) 8 (ir_ret r mod 2 ^ 64)).
          { apply (cell_mod s6a_segs M _ 8 (ir_ret r)); [exact (la_retc _ _ _ HM) |].
            change (8 * Z.of_nat 8) with 64. apply Z.mod_mod. lia. }
          destruct (iddry2 M R3 FA S ZP (ir_have r1) (ir_bits r1) (I0 + ir_next r1) (ir_left r1) (ir_ret r mod 2 ^ 64)
                      RNG ltac:(rewrite J24, Hz; reflexivity)
                      ltac:(rewrite JF by reflexivity; rewrite Lfr by reflexivity; exact Q5)
                      ltac:(rewrite JF by reflexivity; rewrite Lfr by reflexivity; exact Q14)
                      ltac:(rewrite JF by reflexivity; rewrite Lfr by reflexivity; exact Q17)
                      ltac:(rewrite JF by reflexivity; exact L21)
                      ltac:(rewrite JF by reflexivity; rewrite Lfr by reflexivity; exact Q1) C448
                      ltac:(rewrite JF by reflexivity; rewrite Lfr by reflexivity; exact G9)
                      FA0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(apply Z.mod_pos_bound; lia) AmF AmZ ZZ C296 C368 C440 Rf Rz Rzsh)
            as (R4 & Ms4 & D19 & D26 & D23 & D29 & D28 & D1 & D30 & Dfr).
          destruct (de_leaveA v s c r r2 R4 M (lmemAN_rsetD v s c r r2 M HMN ltac:(congruence) ltac:(congruence)
                                                ltac:(congruence))
                      (LXA_rset v (mkW s c r) r2 HX ltac:(cbn [w_r]; congruence) ltac:(cbn [w_r]; congruence)
                         ltac:(cbn [w_r]; congruence) ltac:(cbn [w_r]; congruence))
                      ltac:(unfold LFIXLA; repeat split;
                            first [ exact D1 | exact D30 | exact D28
                                  | rewrite Dfr, JF, Lfr, Qf by reflexivity; assumption ])
                      ltac:(unfold LVARSA; cbn [w_r];
                            split; [rewrite D26; f_equal; lia|];
                            split; [rewrite Dfr by reflexivity; rewrite J24; reflexivity|];
                            split; [rewrite Dfr by reflexivity; exact J26|];
                            split; [rewrite D19; f_equal; lia|];
                            rewrite D29; rewrite S2b, S5b; reflexivity)
                      ltac:(rewrite D23; rewrite S2e, S5e; reflexivity) ltac:(congruence))
            as (HPOST & HFR).
          exists R4, M, pca_leave.
          split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 |
                    eapply mstepsF_trans; [exact Ms3 | exact Ms4]]]|].
          split; [exact HPOST | exact HFR].
  Qed.
End DCore.

Theorem dist_armA_L : arm_stmtA_LN DIST.   (* HNE-2 A7: the N-form *)
Proof.
  intros v RNG w R M NPw C FP Hm HE HP.
  pose proof (NPw : 0 <= ir_next (w_r w)) as N4.
  destruct w as [s c r]. cbn [w_s] in Hm. cbn [w_r] in N4.
  rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (InflArmLib6.arm_for ivar_16 (ca_flush v) DIST) with (arm_DIST ivar_16).
  pose proof (DF.dist_facts_of_pinv (iaU v) s c r Hm HP) as HD.
  pose proof HP as HP0. InflArmLib6.open_pinv HP0.
  destruct HE as (HM & HX & HF & HV & C504).
  exact (dist_coreA v C RNG FP s c r R M Hm HD RI (LMEMAN_of v _ _ HM) HX HF HV C504 N4).
Qed.

Theorem dist_armA_N : InflArmN6a.arm_stmtAN DIST.   (* HNE-2 A7: the N-form *)
Proof. exact (arm_stmtAN_of_LN DIST dist_armA_L). Qed.
(*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
Theorem dist_armA : InflCtx6a.arm_stmtA DIST.
Proof. exact (InflArmN6a.arm_stmtA_of_N DIST dist_armA_N). Qed.
End FXG.
