(* ZIB_P, IbA_Cl19p (mmap-port): the P twin of              (       ): the tables after CODELENS, second part
   (cl_tab_d): from +0x5a8 with the lengths table built (lpost): distcode = next, distbits = 6, inflate_table(DISTS)
   (ITABLE): refused is "invalid distances set" (-> dispatch, a0 = mode); built is mode = LEN, falling into LEN's arm
   at +0x8ec (not through the dispatch) with s8 = 24 again, so IBFIX holds there. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateArms InfBack InflateInv InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbMem8p IbMem9p IbA_Tab7p IbA_Cl1p IbA_Cl7p
  IbA_Cl8p IbA_ClM3p IbA_Cl18p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].
(* the state's field projections through the setters, and nothing else (inflate_table's results stay folded) *)
Local Ltac fldr :=
  cbn [b_w bset_w w_s w_c w_r wset_s wset_c wset_r iset_work iset_lenbits iset_next iset_lencode iset_codes iset_distbits
       iset_distcode iset_mode irset_ret is_mode is_last is_wsize is_whave is_window is_lens is_wnext is_sane is_work
       is_codes is_nlen is_ndist is_next is_lencode is_lenbits is_distcode is_distbits ir_next ir_have ir_hold ir_bits
       ir_put ir_left ic_input ic_msg].

(** the two table calls' states, field by field (no conversion ever has to see through inflate_table's result) *)
Lemma lt_itw_s : forall w r, w_s (lt_itw w r)
  = iset_work (iset_lenbits (iset_next (iset_lencode (iset_codes (w_s w) (it_tbl r)) (CDyn 0)) (it_table r)) (it_bits r))
      (it_work r).
Proof. intros w [[[[a b] c] d] e]. reflexivity. Qed.
Lemma lt_itw_r : forall w r, w_r (lt_itw w r) = irset_ret (w_r w) (it_ret r).
Proof. intros w [[[[a b] c] d] e]. reflexivity. Qed.
Lemma lt_itw_c : forall w r, w_c (lt_itw w r) = w_c w.
Proof. intros w [[[[a b] c] d] e]. reflexivity. Qed.
Lemma dt_itw_s : forall w r, w_s (dt_itw w r)
  = iset_work (iset_distbits (iset_next (iset_distcode (iset_codes (w_s w) (it_tbl r)) (CDyn (is_next (w_s w))))
                                        (it_table r)) (it_bits r)) (it_work r).
Proof. intros w [[[[a b] c] d] e]. reflexivity. Qed.
Lemma dt_itw_r : forall w r, w_r (dt_itw w r) = irset_ret (w_r w) (it_ret r).
Proof. intros w [[[[a b] c] d] e]. reflexivity. Qed.
Lemma dt_itw_c : forall w r, w_c (dt_itw w r) = w_c w.
Proof. intros w [[[[a b] c] d] e]. reflexivity. Qed.
(* field by field, each proved on a tuple: a conversion between a setter's field and it_tbl / it_work / .. of an
   inflate_table result may unfold inflate_table (in the kernel too), so the arms only ever rewrite with these *)
Lemma lt_itw_f : forall w r,
  is_lens (w_s (lt_itw w r)) = is_lens (w_s w) /\ is_nlen (w_s (lt_itw w r)) = is_nlen (w_s w)
  /\ is_ndist (w_s (lt_itw w r)) = is_ndist (w_s w) /\ is_codes (w_s (lt_itw w r)) = it_tbl r
  /\ is_work (w_s (lt_itw w r)) = it_work r /\ is_next (w_s (lt_itw w r)) = it_table r
  /\ is_mode (w_s (lt_itw w r)) = is_mode (w_s w) /\ is_lencode (w_s (lt_itw w r)) = CDyn 0
  /\ is_lenbits (w_s (lt_itw w r)) = it_bits r.
Proof. intros w [[[[a b] c] d] e]. repeat split. Qed.
Lemma dt_itw_f : forall w r,
  is_mode (w_s (dt_itw w r)) = is_mode (w_s w) /\ is_last (w_s (dt_itw w r)) = is_last (w_s w)
  /\ is_wsize (w_s (dt_itw w r)) = is_wsize (w_s w) /\ is_whave (w_s (dt_itw w r)) = is_whave (w_s w)
  /\ is_window (w_s (dt_itw w r)) = is_window (w_s w) /\ is_lens (w_s (dt_itw w r)) = is_lens (w_s w)
  /\ is_wnext (w_s (dt_itw w r)) = is_wnext (w_s w) /\ is_sane (w_s (dt_itw w r)) = is_sane (w_s w)
  /\ is_work (w_s (dt_itw w r)) = it_work r /\ is_codes (w_s (dt_itw w r)) = it_tbl r
  /\ is_lencode (w_s (dt_itw w r)) = is_lencode (w_s w) /\ is_distcode (w_s (dt_itw w r)) = CDyn (is_next (w_s w))
  /\ is_lenbits (w_s (dt_itw w r)) = is_lenbits (w_s w) /\ is_distbits (w_s (dt_itw w r)) = it_bits r.
Proof. intros w [[[[a b] c] d] e]. repeat split. Qed.

Section ClTabD.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis ITABLE : itable_run6p.
  Local Abbreviation SB := (bc_S v).
  Local Abbreviation FR := (bc_sp v - 240).

  Lemma cl_tab_d : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    lpost v bx I0 R M -> it_ret (lt_itr (b_w bx)) = 0 -> arr_get (is_lens (w_s (b_w bx))) 256 <> 0 ->
    mapped M (bc_sp v - IB_FRAME - 4096) 4096 ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw cl_LR) M s6p_rom) (mkst R' (zw pc') M' s6p_rom) /\ ib_mframe v M M'
      /\ exists w', back_tables_am (b_w bx) = ARun tt w' /\ IBMEM v (bset_w bx w') I0 M' /\ IBFIX v R' /\ IBVARS v w' R'
         /\ ((pc' = pcb_disp /\ getr R' 10 = zw (is_mode (w_s w'))) \/ (pc' = pcb_arm LEN /\ is_mode (w_s w') = LEN)).
  Proof.
    intros bx I0 R M HL Hr0 He1 Hcs.
    unfold lpost in HL. cbv zeta in HL.
    destruct HL as (HM1 & HFL & HV & V8 & V24 & V10 & C144 & C132 & C136 & C104 & C120 & Hlb1 & Hnx1 & HI
                    & Hm & Hge & Hhv31).
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS _ _ DfZ DfS _ _ DZS _ _ _ _ _ _ _ _ _ _ _ _ _ OS _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3). destruct CZ as (CZ1 & CZ2 & CZ3).
    pose proof HFL as (F2 & F26 & F22 & F9 & (F23 & F24) & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    pose proof HI as (Hnl & Hnd & Hhv & _ & _ & _ & L15 & _).
    pose proof HM1 as HM'. destruct HM' as [Mrod _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr _ MmZ MmS _ _ Marr].
    destruct Mfr as (_ & _ & _ & _ & F96 & _ & _ & _ & _ & _ & F8 & _).
    unfold IB_FRAME in *.
    (* the separations lia would split on in every call: kept behind id, unfolded where used *)
    assert (SZS : id (bc_ZP v + 56 <= SB + 8 \/ SB + 16 <= bc_ZP v + 48)) by (unfold id; lia).
    assert (SZF : id (bc_ZP v + 56 <= FR \/ FR + 240 <= bc_ZP v + 48)) by (unfold id; lia).
    assert (OSo : offimg SB 7176) by (unfold offimg, IMG6P_TOP; exact OS).
    clear DfZ DfS DZS OS.
    set (w := b_w bx) in *.
    set (w1 := lt_itw w (lt_itr w)) in *.
    assert (Ew1 : w1 = lt_itw w (lt_itr w)) by reflexivity. clearbody w1.
    assert (Er1 : w_r w1 = irset_ret (w_r w) (it_ret (lt_itr w))) by (rewrite Ew1; apply lt_itw_r).
    destruct (lt_itw_f w (lt_itr w)) as (Elens & Enl & End & Ecd & Ewk & Enx & Emd0 & Elc & Elb).
    rewrite <- Ew1 in Elens, Enl, End, Ecd, Ewk, Enx, Emd0, Elc, Elb.
    assert (Emd : is_mode (w_s w1) = TABLE) by (rewrite Emd0; exact Hm).
    cbn [b_w bset_w] in Marr. destruct Marr as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & _ & _).
    rewrite Elens in L1, Cl, B1. rewrite Ewk in L2, Cw, B2. rewrite Ecd in L3, Cc, B3.
    (* distcode = next, distbits = 6, the call *)
    destruct (cl_tab_dcall M R FR SB (is_nlen (w_s w)) (is_ndist (w_s w)) (SB + 1384 + 4 * it_table (lt_itr w))
                F2 F26 F23 V8 V24 V10 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia)
                ltac:(lia) CS3 ltac:(left; lia) ltac:(lia) ltac:(lia) ltac:(lia) C144 C132 C136 F8
                ltac:(intros y Hy; apply MmS; lia))
      as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_13 & R1_14 & R1_15 & R1_1 & FR1).
    set (M1 := wbytes (wbytes M (zw (SB + 128)) (Z_to_le_bytes 8 (SB + 1384 + 4 * it_table (lt_itr w))))
                      (zw (SB + 140)) (Z_to_le_bytes 4 6)) in *.
    assert (CM1 : forall a st (wd : nat) n f, Z.of_nat wd <= st -> SB + 168 <= a -> a + st * n <= 2 ^ 64 ->
              cells DPImg.psegs M a st wd n f -> cells DPImg.psegs M1 a st wd n f).
    { intros a st wd n f Hw Ha Hn' Cf. subst M1.
      apply cells_write_other; [apply cells_write_other; [exact Cf| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia. }
    assert (G1 : forall x : word, M x <> None -> M1 x <> None)
      by (intros x Hx; subst M1; apply wbytes_grows, wbytes_grows, Hx).
    assert (HA1 : forall x : word, ~ in_franges (it_F v) (bv_unsigned x) -> M1 x = M x).
    { intros x Hx. unfold it_F, IB_FRAME in Hx. cbn [in_franges] in Hx. subst M1.
      rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
    assert (RET : ret_ok (zw cl_DR)) by (unfold cl_DR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    destruct (ITABLE M1 R1 DISTS SB (is_nlen (w_s w)) (is_ndist (w_s w)) (it_table (lt_itr w)) 6 (SB + 140) FR (zw cl_DR)
                (is_lens (w_s w)) (it_tbl (lt_itr w)) (it_work (lt_itr w))
                ltac:(rewrite R1_10; reflexivity) R1_11 R1_12 R1_13 R1_14 R1_15
                ltac:(rewrite (FR1 (2%bv : reg) eq_refl); exact F2) R1_1 RET ltac:(right; reflexivity)
                ltac:(lia) ltac:(lia) CS3 OSo
                ltac:(unfold IMG6P_TOP, ITFR6p; lia) ltac:(lia) ltac:(lia)
                ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(unfold ITFR6p; lia)
                ltac:(intros y Hy; apply G1, Hcs; unfold ITFR6p in Hy; lia)
                ltac:(intros y Hy; apply G1, MmS; exact Hy)
                ltac:(intros y Hy; subst M1; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes;
                      try (unfold ROD6P_LO, ROD6P_HI in Hy; unfold offimg, IMG6P_TOP in OSo; lia); exact (Mrod y Hy))
                L1 L3 L2
                ltac:(apply CM1; [cbn; lia | lia | lia | exact Cl])
                ltac:(apply CM1; [cbn; lia | lia | lia | exact Cc])
                ltac:(apply CM1; [cbn; lia | lia | lia | exact Cw])
                ltac:(subst M1; apply cell_write_other; [apply cell_write_other; [exact C144 | ..] | ..];
                      rewrite ?length_Z_to_le_bytes; lia)
                ltac:(subst M1; apply cell_write_same; lia)
                B1 B3 B2 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(intros s0 Hs0; pose proof (L15 (is_nlen (w_s w) + s0) ltac:(lia)); lia)
                ltac:(intros E; discriminate E) ltac:(intros _; lia) ltac:(lia) ltac:(lia)
                ltac:(cbn [it_room]; unfold ENOUGH_DISTS; lia))
      as (R2 & M2 & MS2 & R2_10 & Hrt & R2_2 & FR2 & Cl2 & Cc2 & Cw2 & C144' & C124' & Lt2 & Lw2 & Bt2 & Bw2 & Hok & G2 & A2).
    clear Hok.
    assert (Ed : dt_itr w1 = inflate_table DISTS (is_lens (w_s w)) (is_nlen (w_s w)) (is_ndist (w_s w)) (it_tbl (lt_itr w))
                               (it_table (lt_itr w)) 6 (it_work (lt_itr w))).
    { unfold dt_itr. rewrite Elens, Enl, End, Ecd, Enx, Ewk. reflexivity. }
    rewrite <- Ed in *.
    set (w2 := dt_itw w1 (dt_itr w1)) in *.
    assert (Ew2 : w2 = dt_itw w1 (dt_itr w1)) by reflexivity. clearbody w2.
    assert (Er2 : w_r w2 = irset_ret (w_r w1) (it_ret (dt_itr w1))) by (rewrite Ew2; apply dt_itw_r).
    assert (Ec2 : w_c w2 = w_c w1) by (rewrite Ew2; apply dt_itw_c).
    destruct (dt_itw_f w1 (dt_itr w1))
      as (D_md & D_la & D_ws & D_wh & D_win & D_lens & D_wn & D_sa & E2wk & E2cd & D_lc & D_dc & D_lb & E2db).
    rewrite <- Ew2 in D_md, D_la, D_ws, D_wh, D_win, D_lens, D_wn, D_sa, E2wk, E2cd, D_lc, D_dc, D_lb, E2db.
    assert (E2md : is_mode (w_s w2) = TABLE) by (rewrite D_md; exact Emd).
    assert (E2lc : is_lencode (w_s w2) = CDyn 0) by (rewrite D_lc; exact Elc).
    assert (E2dc : is_distcode (w_s w2) = CDyn (it_table (lt_itr w))) by (rewrite D_dc, Enx; reflexivity).
    assert (E2lb : is_lenbits (w_s w2) = it_bits (lt_itr w)) by (rewrite D_lb; exact Elb).
    assert (E2r : w_r w2 = irset_ret (irset_ret (w_r w) (it_ret (lt_itr w))) (it_ret (dt_itr w1)))
      by (rewrite Er2, Er1; reflexivity).
    assert (HA2 : agree_out [(FR - ITFR6p, ITFR6p); (SB + 808, 6352); (SB + 160, 8); (SB + 140, 4)] M1 M2).
    { intros y Hy. cbn [in_franges] in Hy. apply A2; lia. }
    assert (HA : agree_out (it_F v) M M2).
    { intros x Hx. rewrite <- (HA1 x Hx). apply A2;
        unfold it_F, IB_FRAME in Hx; cbn [in_franges] in Hx; unfold ITFR6p; lia. }
    assert (G : forall x : word, M x <> None -> M2 x <> None) by (intros x Hx; apply G2, G1, Hx).
    assert (MF : ib_mframe v M M2).
    { split; [exact G|]. intros x X1 X2 X3 X4 X5. apply HA. unfold it_F, IB_FRAME. cbn [in_franges].
      unfold IB_FRAME in X1. lia. }
    assert (Kp : forall q : reg, reg_in q it_clob6p = false -> reg_in q [1; 10; 11; 12; 13; 14; 15]%bv = false ->
                 getr R2 q = getr R q).
    { intros q Q1 Q2. rewrite (FR2 q Q1). exact (FR1 q Q2). }
    assert (HM2 : IBMEM v (bset_w bx w2) I0 M2).
    { (* every premise given by name: a failed reflexivity here would evaluate inflate_table on open arguments *)
      refine (ibmem_itcall v C (bset_w bx w1) I0 M M2 w2 HM1 HA G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
      - rewrite Er2. fldr. reflexivity.
      - rewrite Er2. fldr. reflexivity.
      - rewrite Ec2. fldr. reflexivity.
      - rewrite Ec2. fldr. reflexivity.
      - exact D_md.
      - exact D_la.
      - exact D_ws.
      - exact D_wh.
      - exact D_win.
      - rewrite E2md. discriminate.
      - exact D_lens.
      - exact D_wn.
      - exact D_sa.
      - rewrite E2wk. exact Lw2.
      - rewrite E2cd. exact Lt2.
      - rewrite E2wk. exact Cw2.
      - rewrite E2cd. exact Cc2.
      - rewrite E2wk. exact Bw2.
      - rewrite E2cd. exact Bt2. }
    pose proof HM2 as HM2'. destruct HM2' as [M2rod _ M2last _ _ _ _ _ _ _ _ _ M2zs _ M2fr _ _ _ _ _ _].
    destruct M2fr as (_ & _ & _ & _ & G96 & _). unfold IB_FRAME in G96.
    destruct Hrt as [Hr2 | Hrt1].
    - (* DISTS built: mode = LEN, into LEN's arm *)
      destruct (cl_tab_dret_ok M2 R2 FR SB R2_2 ltac:(rewrite Kp by reflexivity; exact F26)
                  ltac:(rewrite R2_10, Hr2; reflexivity)
                  ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3
                  G96 ltac:(intros y Hy; apply G, MmS; lia))
        as (R3 & MS3 & R3_10 & FR3).
      assert (HT : back_tables_am w = ARun tt (wset_s w2 (iset_mode (w_s w2) LEN))).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_ClM3p.tables_ok w ltac:(rewrite Hm; discriminate) He1 ltac:(rewrite it_ret5_eq; exact Hr0)
                      ltac:(rewrite <- Ew1, it_ret5_eq; exact Hr2)) as H.
        rewrite <- Ew1 in H. cbv zeta in H. rewrite <- Ew2 in H. exact H. }
      exists R3, (wbytes M2 (zw (SB + 8)) (Z_to_le_bytes 4 LEN)), (pcb_arm LEN).
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
      split; [eapply ib_mframe_trans; [exact MF | apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia]|].
      exists (wset_s w2 (iset_mode (w_s w2) LEN)). split; [exact HT|].
      split.
      { (* the mode store through the abstract-state lemma (IbMem9.ibmem_tolen); its cells are in place in M2 *)
        assert (T1 : cell DPImg.psegs M2 (SB + 120) 8 (ib_codeptr v (is_lencode (w_s w2)))).
        { rewrite E2lc. cbn [ib_codeptr]. replace (SB + 1384 + 4 * 0) with (SB + 1384) by lia.
          eapply cell_agree_out; [exact HA2 | intros y Hy Hin'; cbn [in_franges] in Hin'; cbn in Hy; unfold ITFR6p in *; lia
                                 | lia | lia |].
          subst M1. apply cell_write_other; [apply cell_write_other; [exact C104 | ..] | ..]; rewrite ?length_Z_to_le_bytes;
            lia. }
        assert (T2 : cell DPImg.psegs M2 (SB + 128) 8 (ib_codeptr v (is_distcode (w_s w2)))).
        { rewrite E2dc. cbn [ib_codeptr].
          eapply cell_agree_out; [exact HA2 | intros y Hy Hin'; cbn [in_franges] in Hin'; cbn in Hy; unfold ITFR6p in *; lia
                                 | lia | lia |].
          subst M1. apply cell_write_other; [apply cell_write_same; lia | ..]; rewrite ?length_Z_to_le_bytes; lia. }
        assert (T3 : cell DPImg.psegs M2 (SB + 136) 4 (is_lenbits (w_s w2))).
        { rewrite E2lb.
          eapply cell_agree_out; [exact HA2 | intros y Hy Hin'; cbn [in_franges] in Hin'; cbn in Hy; unfold ITFR6p in *; lia
                                 | lia | lia |].
          subst M1. apply cell_write_other; [apply cell_write_other; [exact C120 | ..] | ..]; rewrite ?length_Z_to_le_bytes;
            lia. }
        assert (T4 : cell DPImg.psegs M2 (SB + 140) 4 (is_distbits (w_s w2))) by (rewrite E2db; exact C124').
        assert (T5 : forall o, is_lencode (w_s w2) = CDyn o ->
                               cells DPImg.psegs M2 (SB + 1384) 4 4 1444 (arr_get (is_codes (w_s w2))))
          by (intros o _; rewrite E2cd; exact Cc2).
        exact (ibmem_tolen v C (bset_w bx w2) I0 M2 HM2 T1 T2 T3 T4 T5). }
      split.
      { apply (IBFIXL_8 v R3).
        unfold IBFIXL; rewrite !FR3 by reflexivity; rewrite !Kp by reflexivity; exact HFL. }
      split.
      { unfold IBVARS. cbv zeta. cbn [w_r wset_s]. rewrite E2r.
        split; [rewrite (FR3 (18%bv : reg) eq_refl), Kp by reflexivity; exact V18|].
        split; [rewrite (FR3 (22%bv : reg) eq_refl), Kp by reflexivity; exact V21|].
        split; [rewrite (FR3 (21%bv : reg) eq_refl), Kp by reflexivity; exact V20|].
        split; [rewrite (FR3 (26%bv : reg) eq_refl), Kp by reflexivity; exact V27|].
        rewrite (FR3 (20%bv : reg) eq_refl), Kp by reflexivity; exact V19. }
      right. split; reflexivity.
    - (* DISTS refused: invalid distances set *)
      destruct (cl_tab_dret_bad M2 R2 FR SB (bc_ZP v) (it_ret (dt_itr w1)) R2_2
                  ltac:(rewrite Kp by reflexivity; exact F26) ltac:(rewrite Kp by reflexivity; exact F9) R2_10 Hrt1
                  ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 ltac:(lia) CZ3
                  SZS SZF G96 ltac:(intros y Hy; apply G, MmZ; lia) ltac:(intros y Hy; apply G, MmS; lia))
        as (R3 & MS3 & R3_10 & FR3).
      assert (HT : back_tables_am w = ARun tt (gobadw MSG_invalid_distances_set w2)).
      { pose proof (tables_dbad w ltac:(rewrite Hm; discriminate) He1 ltac:(rewrite it_ret5_eq; exact Hr0)
                      ltac:(rewrite <- Ew1, it_ret5_eq; lia)) as H.
        rewrite <- Ew1, <- Ew2 in H. exact H. }
      exists R3. eexists. exists pcb_disp.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
      split.
      { eapply ib_mframe_trans; [exact MF|].
        eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
        apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia. }
      exists (gobadw MSG_invalid_distances_set w2). split; [exact HT|].
      pose proof (ibmem_gobad v C (bset_w bx w2) I0 M2 MSG_invalid_distances_set HM2) as HG.
      change (ib_msg_addr MSG_invalid_distances_set) with AddrP.a_inflateBack_8 in HG.
      cbn [b_w bset_w b_i b_o] in HG.
      split; [exact HG|].
      split.
      { apply (IBFIXL_8 v R3).
        unfold IBFIXL; rewrite !FR3 by reflexivity; rewrite !Kp by reflexivity; exact HFL. }
      split.
      { unfold IBVARS, gobadw. cbv zeta. cbn [w_r wset_s wset_c]. rewrite E2r.
        split; [rewrite (FR3 (18%bv : reg) eq_refl), Kp by reflexivity; exact V18|].
        split; [rewrite (FR3 (22%bv : reg) eq_refl), Kp by reflexivity; exact V21|].
        split; [rewrite (FR3 (21%bv : reg) eq_refl), Kp by reflexivity; exact V20|].
        split; [rewrite (FR3 (26%bv : reg) eq_refl), Kp by reflexivity; exact V27|].
        rewrite (FR3 (20%bv : reg) eq_refl), Kp by reflexivity; exact V19. }
      left. split; [reflexivity|]. rewrite R3_10. reflexivity.
  Qed.
End ClTabD.
