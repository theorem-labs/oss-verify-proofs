(* E24b, IbA_Tab9 (       ): TABLE's code-length code over the walk's relation: from the call site (ttr at tab_T)
   through inflate_table(CODES, lens, 19, &next, &lenbits, work) (J6U/Callee6i.itable_run6, a Section hypothesis
   discharged by J6U/Itab6u.itable_run6_ok) to CODELENS' entry (clr at pcb_cl), or to BAD with "invalid code lengths
   set" (at the dispatch). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6 InflCtx6 Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbPull6 IbMem6 IbMem7 IbMem8 IbA_Type
  IbA_Tab1 IbA_Tab2 IbA_Tab4 IbA_TabM IbA_TabM2 IbA_TabM3 IbA_Tab6 IbA_Tab7 IbA_Tab8.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

Section Codes.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis ITABLE : itable_run6.

  (** CODELENS' entry: the counts, the stale have (19) at state + 140, the code-length code's table *)
  Definition clr (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let s := w_s (b_w bx) in
    IBMEM v bx I0 M /\ IBFIX v R /\ tkeep v (b_w bx) R
    /\ cell s6u_segs M (bc_S v + 144) 4 (is_ncode s) /\ cell s6u_segs M (bc_S v + 148) 4 (is_nlen s)
    /\ cell s6u_segs M (bc_S v + 152) 4 (is_ndist s) /\ cell s6u_segs M (bc_S v + 156) 4 19
    /\ cell s6u_segs M (bc_S v + 120) 8 (bc_S v + 1384) /\ is_lencode s = CDyn 0
    /\ cell s6u_segs M (bc_S v + 136) 4 (is_lenbits s) /\ cell s6u_segs M (bc_S v + 160) 8 (bc_S v + 1384 + 4 * is_next s)
    /\ 1 <= is_lenbits s <= 15 /\ 2 <= is_next s <= 128 /\ is_have s = 0 /\ is_mode s = TABLE.

  Definition tab_okw (w : iw) : iw :=
    wset_s (tab_itw w (tab_itr w)) (iset_have (w_s (tab_itw w (tab_itr w))) 0).
  Definition tab_badw2 (w : iw) : iw :=
    wset_s (wset_c (tab_itw w (tab_itr w)) (icset_msg (w_c w) MSG_invalid_code_lengths_set))
           (iset_mode (w_s (tab_itw w (tab_itr w))) BAD).

  Lemma tab_codes : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    ttr v bx I0 R M -> is_mode (w_s (b_w bx)) = TABLE -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 ->
    (it_ret (tab_itr (b_w bx)) = 0 ->
       exists R1 M1, msteps s6u_segs (mkst R (zw tab_T) M s6u_rom) (mkst R1 (zw pcb_cl) M1 s6u_rom)
         /\ ib_mframe v M M1 /\ clr (bset_w bx (tab_okw (b_w bx))) I0 R1 M1)
    /\ (it_ret (tab_itr (b_w bx)) <> 0 ->
       exists R1 M1, msteps s6u_segs (mkst R (zw tab_T) M s6u_rom) (mkst R1 (zw pcb_disp) M1 s6u_rom)
         /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx (tab_badw2 (b_w bx))) I0 M1 /\ IBFIX v R1
         /\ IBVARS v (tab_badw2 (b_w bx)) R1 /\ getr R1 11 = zw BAD).
  Proof.
    intros bx I0 R M (HM & HF & HK & HT & H19 & HL7) Hmode Hcs.
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS _ _ DfZ DfS _ _ DZS _ _ _ _ _ _ _ _ _ _ _ _ _ OS _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3). destruct CZ as (CZ1 & CZ2 & CZ3).
    pose proof HM as HM'. destruct HM' as [Mrod _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr _ MmZ MmS _ _ Marr].
    destruct Mfr as (_ & _ & _ & _ & F72 & F64 & _ & _ & F128 & _ & F16 & F24 & F32 & _ & F112 & _).
    destruct Marr as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & Cn & Cs).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4).
    pose proof HK as (K8 & K24 & K18 & K27 & K19 & Kb & Kh & Kin).
    pose proof HT as (T128 & T132 & T136 & T140).
    unfold IB_FRAME in *.
    set (w := b_w bx) in *. set (S := bc_S v) in *. set (FR := bc_sp v - 256) in *.
    (* the call site *)
    destruct (tab_tcall M R FR S F2 F26 ltac:(subst FR; lia) ltac:(subst FR; rewrite Zminus_mod, Csp3; reflexivity)
                ltac:(lia) ltac:(lia) CS3 ltac:(left; subst FR; lia) F16 F128 F32 F112 F24
                ltac:(intros y Hy; apply MmS; lia))
      as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_13 & R1_14 & R1_15 & R1_1 & FR1).
    set (M1 := wbytes (wbytes (wbytes M (zw (S + 120)) (Z_to_le_bytes 8 (S + 1384))) (zw (S + 136)) (Z_to_le_bytes 4 7))
                      (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) in *.
    (* the arrays and the frame's other cells survive the call site's three stores *)
    assert (CM1 : forall a st (wd : nat) n f, Z.of_nat wd <= st -> S + 168 <= a -> a + st * n <= 2 ^ 64 ->
              cells s6u_segs M a st wd n f -> cells s6u_segs M1 a st wd n f).
    { intros a st wd n f Hw Ha Hn Cf. subst M1.
      apply cells_write_other; [apply cells_write_other; [apply cells_write_other; [exact Cf| ..]| ..]| ..];
        rewrite ?length_Z_to_le_bytes; lia. }
    assert (G1 : forall x : word, M x <> None -> M1 x <> None) by (intros x Hx; subst M1; apply wbytes_grows, wbytes_grows, wbytes_grows, Hx).
    assert (HA1 : forall x : word, ~ in_franges (it_F v) (bv_unsigned x) -> M1 x = M x).
    { intros x Hx. unfold it_F, IB_FRAME in Hx. cbn [in_franges] in Hx. fold S FR in Hx. subst M1.
      rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
    assert (RET : ret_ok (zw tab_TR)) by (unfold tab_TR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    assert (L7 : forall i, 0 <= i < 19 -> 0 <= arr_get (is_lens (w_s w)) i <= 7) by (apply lens7_all; assumption).
    destruct (ITABLE M1 R1 CODES S 0 19 0 7 (S + 136) FR (zw tab_TR) (is_lens (w_s w)) (is_codes (w_s w)) (is_work (w_s w))
                ltac:(rewrite R1_10; reflexivity) ltac:(rewrite R1_11; f_equal; lia) R1_12 R1_13 R1_14 R1_15
                ltac:(rewrite (FR1 (2%bv : reg) eq_refl); exact F2) R1_1 RET ltac:(left; reflexivity)
                ltac:(lia) ltac:(lia) CS3 ltac:(unfold offimg, IMG6_TOP; exact OS)
                ltac:(unfold IMG6_TOP, ITFR6; subst FR; lia) ltac:(subst FR; lia) ltac:(subst FR; lia)
                ltac:(subst FR; rewrite Zminus_mod, Csp3; reflexivity) ltac:(unfold ITFR6; subst FR; lia)
                ltac:(intros y Hy; apply G1, Hcs; unfold ITFR6 in Hy; subst FR; lia)
                ltac:(intros y Hy; apply G1, MmS; exact Hy)
                ltac:(intros y Hy; subst M1; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes;
                      try (unfold ROD6_LO, ROD6_HI in Hy; lia); exact (Mrod y Hy))
                L1 L3 L2
                ltac:(apply CM1; [cbn; lia | lia | lia | exact Cl])
                ltac:(apply CM1; [cbn; lia | lia | lia | exact Cc])
                ltac:(apply CM1; [cbn; lia | lia | lia | exact Cw])
                ltac:(subst M1; replace (S + 1384 + 4 * 0) with (S + 1384) by lia; apply cell_write_same; lia)
                ltac:(subst M1; apply cell_write_other; [apply cell_write_same; lia | ..]; rewrite ?length_Z_to_le_bytes; lia)
                B1 B3 B2 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(intros s0 Hs0; pose proof (L7 (0 + s0) ltac:(lia)); lia)
                ltac:(intros _; split; [lia|]; split; [reflexivity|]; intros s0 Hs0; pose proof (L7 (0 + s0) ltac:(lia)); lia)
                ltac:(intros E; discriminate E) ltac:(lia) ltac:(lia) ltac:(cbn; lia))
      as (R2 & M2 & MS2 & R2_10 & Hrt & R2_2 & FR2 & Cl2 & Cc2 & Cw2 & C144 & C120 & Lt2 & Lw2 & Bt2 & Bw2 & Hok & G2 & A2).
    change (inflate_table CODES (is_lens (w_s w)) 0 19 (is_codes (w_s w)) 0 7 (is_work (w_s w))) with (tab_itr w) in *.
    unfold tab_okw, tab_badw2.
    destruct (tab_itr w) as [[[[rt tbl] nx] lb] wk] eqn:Er.
    cbn [it_ret it_tbl it_table it_bits it_work fst snd] in *.
    (* the memory after the call against M *)
    assert (HA : agree_out (it_F v) M M2).
    { intros x Hx. rewrite <- (HA1 x Hx). apply A2.
      - unfold it_F, IB_FRAME in Hx. cbn [in_franges] in Hx. fold S FR in Hx. unfold ITFR6. lia.
      - unfold it_F, IB_FRAME in Hx. cbn [in_franges] in Hx. fold S FR in Hx. lia.
      - unfold it_F, IB_FRAME in Hx. cbn [in_franges] in Hx. fold S FR in Hx. lia.
      - unfold it_F, IB_FRAME in Hx. cbn [in_franges] in Hx. fold S FR in Hx. lia. }
    assert (G : forall x : word, M x <> None -> M2 x <> None) by (intros x Hx; apply G2, G1, Hx).
    assert (MF : ib_mframe v M M2).
    { split; [exact G|]. intros x H1 H2 H3 H4 H5. apply HA. unfold it_F, IB_FRAME. cbn [in_franges]. fold S FR. unfold IB_FRAME in H1.
      fold FR in H1. clear - H1 H2 H3 H4 H5. lia. }
    (* the registers through the call *)
    assert (Kp : forall q : reg, reg_in q (1 :: c_clob)%bv = false -> reg_in q [1; 10; 11; 12; 13; 14; 15]%bv = false ->
                 getr R2 q = getr R q).
    { intros q Q1 Q2. rewrite (FR2 q Q1). exact (FR1 q Q2). }
    set (wt := wset_r (wset_s w (iset_work (iset_lenbits (iset_next (iset_lencode (iset_codes (w_s w) tbl) (CDyn 0)) nx) lb) wk))
                      (irset_ret (w_r w) rt)) in *.
    assert (HMt : forall w'' : iw, w_s w'' = iset_have (w_s wt) 0 \/ w_s w'' = w_s wt -> w_c w'' = w_c w -> w_r w'' = w_r wt ->
                  IBMEM v (bset_w bx w'') I0 M2).
    { intros w'' Es Ec Er''.
      apply (ibmem_itcall v C bx I0 M M2 w'' HM HA G); rewrite ?Ec, ?Er''; try reflexivity;
        destruct Es as [Es|Es]; rewrite Es; try reflexivity; subst wt; cbn; try (rewrite Hmode; discriminate);
        assumption. }
    split.
    - (* the table is built: on to CODELENS *)
      intros Hrt0. subst rt. clear Hrt.
      destruct (tab_tret_ok M2 R2 R2_10) as (R3 & MS3 & FR3).
      destruct (Hok eq_refl) as (Hlb & Hnx). unfold it_room in Hnx.
      exists R3, M2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 (msteps_trans s6u_segs _ _ _ MS2 MS3))|].
      split; [exact MF|].
      unfold clr. cbn [b_w bset_w].
      (* B6 (C): the one-step projection equations of the world's setters as LOCAL facts, rewritten in below in place
         of conversions of a projection over the whole setter chain (a proof-only change; the kernel compared the
         two whole worlds before it reduced the projection) *)
      assert (Wss : forall a b, w_s (wset_s a b) = b) by reflexivity.
      assert (Wrs : forall a b, w_r (wset_s a b) = w_r a) by reflexivity.
      assert (Wcs : forall a b, w_c (wset_s a b) = w_c a) by reflexivity.
      assert (Wrr : forall a b, w_r (wset_r a b) = b) by reflexivity.
      assert (Wcr : forall a b, w_c (wset_r a b) = w_c a) by reflexivity.
      split.
      { apply HMt.
        - left. rewrite Wss. reflexivity.
        - unfold tab_itw. rewrite Wcs, Wcr, Wcs. reflexivity.
        - rewrite Wrs. reflexivity. }
      split.
      { unfold IBFIX. rewrite !FR3. rewrite !Kp by reflexivity. exact HF. }
      split.
      { assert (Ph : forall r x, ir_hold (irset_ret r x) = ir_hold r) by reflexivity.
        assert (Pb : forall r x, ir_bits (irset_ret r x) = ir_bits r) by reflexivity.
        assert (Pv : forall r x, ir_have (irset_ret r x) = ir_have r) by reflexivity.
        assert (Pp : forall r x, ir_put (irset_ret r x) = ir_put r) by reflexivity.
        assert (Pl : forall r x, ir_left (irset_ret r x) = ir_left r) by reflexivity.
        assert (Pn : forall r x, ir_next (irset_ret r x) = ir_next r) by reflexivity.
        unfold tkeep, tab_itw. cbv zeta.
        rewrite !Wrs, !Wrr, !Wcs, !Wcr, !Wcs, !Ph, !Pb, !Pv, !Pp, !Pl, !Pn.
        rewrite !FR3. rewrite !Kp by reflexivity.
        split; [exact K8|]. split; [exact K24|]. split; [exact K18|]. split; [exact K27|]. split; [exact K19|].
        split; [exact Kb|]. split; [exact Kh | exact Kin]. }
      subst wt. cbn [tab_itw w_s wset_s wset_r iset_have iset_work iset_lenbits iset_next iset_lencode iset_codes is_ncode is_nlen is_ndist
           is_lencode is_lenbits is_next is_have is_mode].
      assert (CA : forall a x, (bc_S v + 144 <= a /\ a + 4 <= bc_S v + 160) -> cell s6u_segs M a 4 x -> cell s6u_segs M2 a 4 x).
      { intros a x Ha Cx. eapply cell_agree_out; [exact HA | | lia | lia | exact Cx].
        intros y Hy. unfold it_F, IB_FRAME. cbn [in_franges]. fold S FR. cbn in Hy. lia. }
      split; [apply CA; [lia | exact T128]|]. split; [apply CA; [lia | exact T132]|].
      split; [apply CA; [lia | exact T136]|]. split; [apply CA; [lia | rewrite <- H19; exact T140]|].
      split.
      { (* lencode's pointer: the call site's store, untouched by the callee *)
        assert (HA2 : agree_out [(FR - ITFR6, ITFR6); (S + 808, 6352); (S + 160, 8); (S + 136, 4)] M1 M2).
        { intros y Hy. cbn [in_franges] in Hy. apply A2; lia. }
        assert (C1 : cell s6u_segs M1 (S + 120) 8 (S + 1384)).
        { subst M1. apply cell_write_other; [apply cell_write_other; [apply cell_write_same; lia | ..] | ..];
            rewrite ?length_Z_to_le_bytes; lia. }
        eapply cell_agree_out; [exact HA2 | | lia | lia | exact C1].
        intros y Hy Hin'. cbn [in_franges] in Hin'. cbn in Hy. unfold ITFR6 in *. lia. }
      split; [reflexivity|]. split; [exact C120|]. split; [exact C144|].
      split; [exact Hlb|]. split; [lia|]. split; [reflexivity | exact Hmode].
    - (* not built: BAD *)
      intros Hrt0.
      assert (Hrt1 : rt = 1 \/ rt = -1) by lia. clear Hrt Hrt0 Hok OS DfS.
      pose proof HM as HM'. destruct HM' as [_ _ Mlast _ _ _ _ _ _ (Hv0 & Hv1) _ _ (Zm & Zs) _ _ _ _ _ _ _ _].
      assert (Hhv : 0 <= ir_have (w_r w) < 2 ^ 31).
      { pose proof C as C''. destruct C'' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CI _ _ _ _ _ _ _ _ _ NI _ _ _ _ _ _].
        destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4). fold w in Hv0, Hv1. destruct Hv1 as [H0|[Hr|Hr]]; lia. } clear Hv1.
      destruct (tab_tret_bad M2 R2 FR S (bc_ZP v) rt (ir_have (w_r w))
                  ltac:(rewrite (Kp (2%bv : reg) eq_refl eq_refl); exact F2) ltac:(rewrite (Kp (19%bv : reg) eq_refl eq_refl); exact F26)
                  R2_10 ltac:(rewrite (Kp (18%bv : reg) eq_refl eq_refl); exact K18) Hrt1
                  ltac:(subst FR; lia) ltac:(subst FR; rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 ltac:(lia) CZ3 Hhv
                  ltac:(lia) ltac:(subst FR; lia)
                  ltac:(eapply cell_agree_out; [exact HA | intros y Hy Hin'; unfold it_F, IB_FRAME in Hin'; cbn [in_franges] in Hin';
                        fold S FR in Hin'; cbn in Hy; lia | lia | lia | exact F72])
                  ltac:(eapply cell_agree_out; [exact HA | intros y Hy Hin'; unfold it_F, IB_FRAME in Hin'; cbn [in_franges] in Hin';
                        fold S FR in Hin'; cbn in Hy; lia | lia | lia | exact F64])
                  ltac:(intros y Hy; apply G, MmZ; lia) ltac:(intros y Hy; apply G, MmS; lia))
        as (R3 & MS3 & R3_10 & R3_11 & FR3).
      set (M3 := wbytes (wbytes M2 (zw (bc_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_2)) (zw (S + 8)) (Z_to_le_bytes 4 BAD)).
      exists R3, M3. split; [exact (msteps_trans s6u_segs _ _ _ MS1 (msteps_trans s6u_segs _ _ _ MS2 MS3))|].
      split.
      { eapply ib_mframe_trans; [exact MF|]. subst M3.
        eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
        apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia. }
      pose proof (HMt wt (or_intror eq_refl) eq_refl eq_refl) as HMw.
      split.
      { change (tab_itw w (rt, tbl, nx, lb, wk)) with wt.
        pose proof (ibmem_gobad v C (bset_w bx wt) I0 M2 MSG_invalid_code_lengths_set HMw) as HG.
        cbn [b_w bset_w b_i b_o] in HG. subst M3. exact HG. }
      split; [unfold IBFIX; rewrite !FR3 by reflexivity; rewrite !Kp by reflexivity; exact HF|].
      split.
      { unfold IBVARS. cbv zeta. cbn [tab_itw w_r wset_s wset_c wset_r irset_ret ir_hold ir_bits ir_have ir_put ir_left].
        split; [rewrite (FR3 (8%bv : reg) eq_refl), (Kp (8%bv : reg) eq_refl eq_refl); exact K8|].
        split; [rewrite (FR3 (25%bv : reg) eq_refl), (Kp (25%bv : reg) eq_refl eq_refl); exact K24|].
        split; [exact R3_10|].
        split; [rewrite (FR3 (24%bv : reg) eq_refl), (Kp (24%bv : reg) eq_refl eq_refl); exact K27|].
        rewrite (FR3 (20%bv : reg) eq_refl), (Kp (20%bv : reg) eq_refl eq_refl); exact K19. }
      exact R3_11.
  Qed.
End Codes.
