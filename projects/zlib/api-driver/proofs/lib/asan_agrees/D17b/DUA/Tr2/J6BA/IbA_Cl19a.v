(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 the tables after CODELENS, second
   part: "missing end-of-block" (tl_eob) and "invalid literal/lengths set" (tl_bad) to the dispatch; LENS built: distcode
   = next, distbits = 6 and inflate_table(DISTS) (td_call, through itcall_ib) to its return tab_DR (drel); refused is
   "invalid distances set" (td_bad); built is mode = LEN, falling into LEN's arm at pcb_arm LEN (td_ok, lenpost); and
   the composition against back_tables_am (cl_tables).
   zlib 1.4 (                       ): every BAD end also stores left back to frame 392 (badpost states the cell, as
   unit-d's IbA_FrSa.ib_arm_postS does); LEN's arm is entered with s4 = (S + 108) >> 3 and s10 = in() (lenpost, as
   IbA_FrSa.ib_arm_postLS's LEN branch). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms InfBack InflateGarbBase InflateInv InflateInvTab InflateInvDec InfBackClinv InfBackTabs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbA_Sto6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_TabMa IbA_Tab1a IbA_Tab3a IbA_Tab6a IbA_Tab7a IbA_Tab8a IbA_Tab9a IbA_Tab11a IbA_Tab12a IbA_TabFa IbA_TabIa IbA_FrSa IbA_Tab13a IbA_Tab16a IbA_Cl2a IbA_ClMa IbA_ClM3a IbA_Cl9a IbA_Cl12a IbA_Cl18a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

Local Ltac ckz := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section ClTabD.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> ib_mframe v M M' -> HP M'.
  Context {SCR : franges}.
  Hypothesis ITC : itcall_ib v HP RNG SCR.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation CP := (bc_CP v).
  Local Abbreviation ZP := (bc_ZP v).

  (** a BAD end at the dispatch *)
  Definition badpost (b' : ibst) (R' : bvmap 5 word) (M' : word -> option byte) : Prop :=
    (exists I1, IBMEM v b' I1 M') /\ HP M' /\ IBHEAD v (b_w b') R' /\ IBVARS v (b_w b') R'
    /\ cell s6a_segs M' (FA + 392) 8 (ir_left (w_r (b_w b'))).

  (** LEN's arm entered from TABLE (pcb_arm LEN, mode = LEN stored): what holds there *)
  Definition lenpost (b' : ibst) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let w := b_w b' in let r := w_r w in
    (exists I1, IBMEM v b' I1 M) /\ HP M /\ IBFIX v R /\ IBVARS v w R /\ is_mode (w_s w) = LEN
    /\ getr R 20 = zw (Z.shiftr (S + 108) 3) /\ getr R 26 = zw AddrA.f_ib_in
    /\ cell s6a_segs M (FA + 392) 8 (ir_left r) /\ 0 <= ir_left r < 2 ^ 63
    /\ 0 <= ir_bits r < 64 /\ 0 <= ir_hold r < 2 ^ ir_bits r
    /\ (forall j, 0 <= j < ir_have r -> 0 <= arr_get (ic_input (w_c w)) (ir_next r + j) < 256).

  (** lens[256] = 0: "invalid code -- missing end-of-block" *)
  Lemma tl_eob : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    cle v HP bx I0 R M -> arr_get (is_lens (w_s (b_w bx))) 256 = 0 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw cl_E) M s6a_rom) (mkst R' (zw pcb_disp) M' s6a_rom)
      /\ ib_mframe v M M' /\ badpost (bset_w bx (gobadw MSG_invalid_code_missing_end_of_block (b_w bx))) R' M'.
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M HE He0.
    destruct HE as (HM & HPM & HF & HV & TK & T2 & TC & G20 & G26 & C104 & C120 & C144 & Hnx & HI & Hm & Hn & Hz).
    clA_ctx v C HM.
    pose proof (bm_arrs _ _ _ _ HM) as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & _).
    pose proof (bm_mode _ _ _ _ HM) as Cmd.
    assert (C16 : cell s6a_segs M (FA + 8) 8 (S + 680)) by tb_fs.
    assert (C401 : cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in) by tb_fs.
    assert (W392 : forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None)
      by (intros y Hy; apply (bm_map_f _ _ _ _ HM); lia).
    assert (C384 : cell s6a_segs M (FA + 80) 8 (S + 1384)) by tb_fs.
    assert (C184 : cell s6a_segs M (FA + 192) 8 (shadow_of (ZP + 48))) by tb_fs.
    assert (C192 : cell s6a_segs M (FA + 200) 8 (ZP + 48)) by tb_fs.
    assert (C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8))) by tb_fs.
    assert (C376 : cell s6a_segs M (FA + 368) 8 (S + 8)) by tb_fs.
    assert (Cbad : cell s6a_segs M (FA + 272) 8 BAD) by tb_fs.
    assert (ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0)
      by (apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]).
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (WZ : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None)
      by (intros y Hy; apply (bm_map_Z _ _ _ _ HM); lia).
    assert (W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F22). pose proof HV as (V26 & V18 & V21).
    pose proof TK as (T22 & CL & TF & Hlf & CPt & Hb & Hh & Hin).
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    assert (HZ : 0 < ZP < 2 ^ 47) by lia. assert (HFN : 472 <= bc_sp v - FA) by lia.
    set (w := b_w bx) in *. set (s := w_s w) in *.
    rewrite Hm in Cmd.
    pose proof (Cl 256 ltac:(lia)) as C664. cbv beta in C664. replace (S + 168 + 2 * 256) with (S + 680) in C664 by lia.
    rewrite He0 in C664.
    assert (HTab : 0 <= TABLE < 2 ^ 31) by (unfold TABLE; lia). assert (HTab2 : TABLE <> 16209) by (unfold TABLE; lia).
    pose proof (tab_e_eob M R FA S ZP (bc_sp v - FA) (ir_left (w_r w)) (bc_W v + ir_put (w_r w))) as W. clA_feed W.
    specialize (W TABLE). clA_feed W.
    destruct W as (R1 & MS1 & R1_19 & R1_12 & R1_26 & FR1).
    destruct (ibmem_bad v C bx I0 M (gobadw MSG_invalid_code_missing_end_of_block w) tab_msg_eob HM
                ltac:(unfold tab_msg_eob; lia) eq_refl eq_refl eq_refl eq_refl eq_refl) as (HM1 & MF1).
    exists R1. eexists. split; [exact MS1|].
    split; [apply (ib_mframe_trans v _ _ _ MF1); clA_mfr 0|].
    unfold badpost. rewrite b_w_bset.
    split; [exists I0; exact (ibmem_f400 v _ _ _ _ C HM1)|].
    split; [refine (HP_mf M _ HPM _); apply (ib_mframe_trans v _ _ _ MF1); clA_mfr 0|].
    split; [unfold IBHEAD; split; [unfold IBFIX; clA_keepr; exact HF|]; split; [exact R1_26 | exact R1_19]|].
    split.
    { unfold IBVARS. cbv zeta. cbn [gobadw w_r wset_s wset_c]. clA_keepr.
      split; [exact V26|]. split; [exact V18|]. split; [exact V21 | exact R1_12]. }
    change (ir_left (w_r (gobadw MSG_invalid_code_missing_end_of_block w))) with (ir_left (w_r w)).
    apply cell_write_same; lia.
  Qed.

  (** IBMEM for LENS's model state (lt_itw) from the call's (codes and work only; mode TABLE, so the rest is free) *)
  Lemma ibmem_ltw : forall (bx : ibst) (I0 : Z) (M : word -> option byte) (rt nx lb : Z) (tbl wk : arr),
    is_mode (w_s (b_w bx)) = TABLE ->
    IBMEM v (bset_w bx (wset_s (b_w bx) (iset_work (iset_codes (w_s (b_w bx)) tbl) wk))) I0 M ->
    IBMEM v (bset_w bx (lt_itw (b_w bx) (rt, tbl, nx, lb, wk))) I0 M.
  Proof.
    intros bx I0 M rt nx lb tbl wk Hm HM.
    pose proof (ibmem_ws v C _ (lt_itw (b_w bx) (rt, tbl, nx, lb, wk)) I0 M HM) as P.
    rewrite bset_w_twice in P. apply P; try reflexivity.
    apply (sf_same_nolen v _ _ _ (ibmem_sf v _ _ _ HM)); try reflexivity.
    rewrite b_w_bset. cbn [w_s wset_s is_mode iset_work iset_codes]. rewrite Hm. unfold TABLE, LEN. lia.
  Qed.

  (** LENS refused: "invalid literal/lengths set" *)
  Lemma tl_bad : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    lrel v HP bx I0 R M -> is_mode (w_s (b_w bx)) = TABLE -> Callee6i.it_ret (lt_itr (b_w bx)) <> 0 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw tab_LR) M s6a_rom) (mkst R' (zw pcb_disp) M' s6a_rom)
      /\ ib_mframe v M M'
      /\ badpost (bset_w bx (gobadw MSG_invalid_literal_lengths_set (lt_itw (b_w bx) (lt_itr (b_w bx))))) R' M'.
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M HL Hm Hr1.
    destruct HL as (HM & HPM & HF & HV & TK & T2 & TC & G10 & G20 & G19 & G26 & Hrt & C144 & C120 & C104 & Hok).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    pose proof (bx_d_ZS v C) as DZS.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (DS : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : ZP + 112 <= FA \/ FA + (bc_sp v - FA) <= ZP).
    { assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      exact (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). }
    pose proof (bm_fr _ _ _ _ HM) as Hfr. pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F22). pose proof HV as (V26 & V18 & V21).
    pose proof TK as (CL & TF & Hlf & CPt & Hb & Hh & Hin).
    assert (C401 : cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in) by tb_fs.
    assert (W392 : forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None)
      by (intros y Hy; apply (bm_map_f _ _ _ _ HM); lia).
    assert (C184 : cell s6a_segs M (FA + 192) 8 (shadow_of (ZP + 48))) by tb_fs.
    assert (C192 : cell s6a_segs M (FA + 200) 8 (ZP + 48)) by tb_fs.
    assert (C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8))) by tb_fs.
    assert (C376 : cell s6a_segs M (FA + 368) 8 (S + 8)) by tb_fs.
    assert (Cbad : cell s6a_segs M (FA + 272) 8 BAD) by tb_fs.
    assert (ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0)
      by (apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]).
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (WZ : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None)
      by (intros y Hy; apply (bm_map_Z _ _ _ _ HM); lia).
    assert (W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    assert (HZ : 0 < ZP < 2 ^ 47) by lia. assert (HFN : 472 <= bc_sp v - FA) by lia.
    set (w := b_w bx) in *.
    destruct (lt_itr w) as [[[[rt tbl] nx] lb] wk] eqn:Er.
    cbn [Callee6i.it_ret Callee6i.it_tbl Callee6i.it_table Callee6i.it_bits Callee6i.it_work fst snd] in *.
    assert (Hrt1 : rt = 1 \/ rt = -1) by lia.
    assert (E10 : getr R 10 = zw (rt mod 2 ^ 64))
      by (rewrite G10; destruct Hrt1 as [-> | ->]; apply bv_eq; vm_compute; reflexivity).
    assert (Rr : rt mod 2 ^ 64 <> 0 /\ 0 <= rt mod 2 ^ 64 < 2 ^ 64)
      by (split; [|split]; destruct Hrt1 as [-> | ->]; vm_compute; first [reflexivity | intros Hq; discriminate Hq]).
    destruct Rr as (Rr1 & Rr2).
    pose proof (tab_lens_bad M R FA S ZP (bc_sp v - FA) (ir_left (w_r w)) (bc_W v + ir_put (w_r w))) as W. clA_feed W.
    specialize (W (rt mod 2 ^ 64)). clA_feed W.
    destruct W as (R1 & MS1 & R1_19 & R1_12 & FR1).
    pose proof (ibmem_ltw bx I0 M rt nx lb tbl wk Hm HM) as HMl. fold w in HMl.
    destruct (ibmem_bad v C (bset_w bx (lt_itw w (rt, tbl, nx, lb, wk))) I0 M
                (gobadw MSG_invalid_literal_lengths_set (lt_itw w (rt, tbl, nx, lb, wk))) tab_msg_lens HMl
                ltac:(unfold tab_msg_lens; lia) eq_refl eq_refl eq_refl eq_refl eq_refl) as (HM1 & MF1).
    rewrite bset_w_twice in HM1.
    exists R1. eexists. split; [exact MS1|].
    split; [apply (ib_mframe_trans v _ _ _ MF1); clA_mfr 0|].
    unfold badpost. rewrite b_w_bset.
    split; [exists I0; exact (ibmem_f400 v _ _ _ _ C HM1)|].
    split; [refine (HP_mf M _ HPM _); apply (ib_mframe_trans v _ _ _ MF1); clA_mfr 0|].
    split; [unfold IBHEAD; split; [unfold IBFIX; clA_keepr; exact HF|]; split; [clA_keepr; exact G26 | exact R1_19]|].
    split.
    { unfold IBVARS. cbv zeta. cbn [gobadw lt_itw w_r wset_s wset_c wset_r ir_hold ir_bits ir_have irset_ret].
      clA_keepr. split; [exact V26|]. split; [exact V18|]. split; [exact V21 | exact R1_12]. }
    change (ir_left (w_r (gobadw MSG_invalid_literal_lengths_set (lt_itw w (rt, tbl, nx, lb, wk)))))
      with (ir_left (w_r w)).
    apply cell_write_same; lia.
  Qed.
End ClTabD.
End FXG.
