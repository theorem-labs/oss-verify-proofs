(* E24b, IbA_Cl18 (       ): the tables after CODELENS, first part (cl_tab_l): from the loop's end (0x608) through
   the lens[256] check (0 is "missing end-of-block") and inflate_table(LENS) (ITABLE): refused is "invalid
   literal/lengths set"; built leaves the walk at 0x9a0 with the post-LENS relation lpost. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateArms InfBack InflateInv InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6 InflCtx6 Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbMem6 IbMem8 IbA_Tab7 IbA_Cl1 IbA_Cl2 IbA_Cl7 IbA_Cl8
  IbA_ClM3 IbA_Cl9.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*                        (        speed list,            ;     ; proof-only, statements unchanged): drop the hypotheses lia
   cannot read before a lia in a large context (        's `clear -` method, generic form) *)
Local Ltac clear_mem :=
  repeat match goal with
         | H : context [s6u_segs] |- _ => clear H
         | H : context [msteps] |- _ => clear H
         end.
Local Strategy opaque [inflate_table].

Lemma it_ret5_eq : forall r, it_ret5 r = it_ret r.
Proof. intros [[[[a b] c] d] e]. reflexivity. Qed.

Section ClTabL.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis ITABLE : itable_run6.

  (** after inflate_table(LENS) returned 0 (at 0x9a0): the model at lt_itw, have in s2, a0 = 0 *)
  Definition lpost (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let w := b_w bx in let s := w_s w in let r1 := lt_itr w in
    IBMEM v (bset_w bx (lt_itw w r1)) I0 M /\ IBFIX v R
    /\ getr R 8 = zw (ir_hold (w_r w)) /\ getr R 25 = zw (ir_bits (w_r w)) /\ getr R 18 = zw (ir_have (w_r w))
    /\ getr R 24 = zw (bc_W v + ir_put (w_r w)) /\ getr R 20 = zw (ir_left (w_r w)) /\ getr R 10 = zw 0
    /\ cell s6u_segs M (bc_S v + 160) 8 (bc_S v + 1384 + 4 * it_table r1)
    /\ cell s6u_segs M (bc_S v + 148) 4 (is_nlen s) /\ cell s6u_segs M (bc_S v + 152) 4 (is_ndist s)
    /\ cell s6u_segs M (bc_S v + 120) 8 (bc_S v + 1384) /\ cell s6u_segs M (bc_S v + 136) 4 (it_bits r1)
    /\ 1 <= it_bits r1 <= 15 /\ 2 <= it_table r1 <= 852
    /\ bk_clinv s /\ is_mode s = TABLE /\ is_nlen s + is_ndist s <= is_have s
    /\ 0 <= ir_have (w_r w) < 2 ^ 31.

  Lemma cl_tab_l : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    cle v bx I0 R M -> is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) <= is_have (w_s (b_w bx)) ->
    mapped M (bc_sp v - IB_FRAME - 4096) 4096 ->
    exists R' M' pc', msteps s6u_segs (mkst R (zw cl_X) M s6u_rom) (mkst R' (zw pc') M' s6u_rom) /\ ib_mframe v M M'
      /\ ((pc' = pcb_disp /\ exists w', back_tables_am (b_w bx) = ARun tt w' /\ IBMEM v (bset_w bx w') I0 M'
             /\ IBFIX v R' /\ IBVARS v w' R' /\ getr R' 11 = zw (is_mode (w_s w')))
          \/ (pc' = cl_LR /\ arr_get (is_lens (w_s (b_w bx))) 256 <> 0 /\ it_ret (lt_itr (b_w bx)) = 0
              /\ lpost bx I0 R' M')).
  Proof.
    intros bx I0 R M HE Hge Hcs.
    destruct HE as (HM & HF & HV & Hb & Hh & Hin & G12 & (C132 & C136 & C140 & C104 & C120) & HI & Hm & Hn & Hz).
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS _ _ DfZ DfS _ _ DZS _ _ _ _ _ CI _ _ _ _ _ _ _ OS _ NI _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3). destruct CZ as (CZ1 & CZ2 & CZ3).
    destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    pose proof HM as HM'. destruct HM' as [Mrod Mmode _ _ _ _ _ _ _ (Hv0 & Hv1) _ _ _ _ Mfr _ MmZ MmS _ _ Marr].
    destruct Mfr as (_ & _ & _ & _ & F72 & F64 & _ & _ & F128 & _ & F16 & F24 & F32 & _ & F112 & _).
    destruct Marr as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & Cn & Cs).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4). pose proof HV as (V8 & V24 & V10 & V27 & V19).
    pose proof HI as (Hnl & Hnd & Hhv & _ & _ & Hlb & L15 & _).
    unfold IB_FRAME in *.
    assert (Hhv31 : 0 <= ir_have (w_r (b_w bx)) < 2 ^ 31).
    { split; [lia|]. destruct Hv1 as [H0|[Hr|Hr]]; [clear - H0 Hv0; lia | clear - Hr Hv0 NI3; lia | clear - Hr Hv0 CI3; lia]. }
    set (w := b_w bx) in *. set (s := w_s w) in *. set (S := bc_S v) in *. set (FR := bc_sp v - 256) in *.
    rewrite Hm in Mmode.
    destruct (cl_exit M R FR S F2 F26 ltac:(subst FR; lia) ltac:(subst FR; rewrite Zminus_mod, Csp3; reflexivity)
                ltac:(lia) ltac:(lia) CS3 Mmode F64)
      as (R0 & MS0 & FR0).
    pose proof (Cl 256 ltac:(lia)) as C664. replace (S + 168 + 2 * 256) with (S + 680) in C664 by lia.
    pose proof (B1 256 ltac:(lia)) as He.
    set (e := arr_get (is_lens s) 256) in *.
    destruct (Z.eq_dec e 0) as [He0|He1].
    - (* missing end-of-block *)
      rewrite He0 in C664.
      destruct (cl_tab_noeob M R0 FR S (bc_ZP v) ltac:(rewrite FR0 by reflexivity; exact F2)
                  ltac:(rewrite FR0 by reflexivity; exact F26) ltac:(subst FR; lia)
                  ltac:(subst FR; rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) CS3 ltac:(lia) CZ3
                  ltac:(lia) ltac:(subst FR; lia) F128 C664 F72 F64
                  ltac:(intros y Hy; apply MmZ; lia) ltac:(intros y Hy; apply MmS; lia))
        as (R1 & MS1 & R1_11 & FR1).
      exists R1. eexists. exists pcb_disp. split; [exact (msteps_trans s6u_segs _ _ _ MS0 MS1)|].
      split; [eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia];
              apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia|].
      left. split; [reflexivity|].
      exists (gobadw MSG_invalid_code_missing_end_of_block w).
      split; [apply tables_noeob; [fold s; rewrite Hm; discriminate | exact He0]|].
      pose proof (ibmem_gobad v C bx I0 M MSG_invalid_code_missing_end_of_block HM) as HG.
      change (ib_msg_addr MSG_invalid_code_missing_end_of_block) with AddrU.a_inflateBack_7 in HG.
      split; [exact HG|].
      split; [unfold IBFIX; rewrite !FR1 by reflexivity; rewrite !FR0 by reflexivity; exact HF|].
      split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; rewrite !FR0 by reflexivity; exact HV|].
      exact R1_11.
    - (* inflate_table(LENS) *)
      destruct (cl_tab_lcall M R0 FR S (is_nlen s) e (ir_have (w_r w)) ltac:(rewrite FR0 by reflexivity; exact F2)
                  ltac:(rewrite FR0 by reflexivity; exact F26) ltac:(rewrite FR0 by reflexivity; exact G12)
                  ltac:(rewrite FR0 by reflexivity; exact V10) ltac:(subst FR; lia)
                  ltac:(subst FR; rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia)
                  Hhv31 ltac:(left; subst FR; lia) OS Mrod F128 C664 F16 F32 F112 F24
                  ltac:(intros y Hy; apply MmS; lia))
        as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_13 & R1_14 & R1_15 & R1_1 & R1_18 & FR1).
      set (M1 := wbytes (wbytes (wbytes M (zw (S + 120)) (Z_to_le_bytes 8 (S + 1384))) (zw (S + 136)) (Z_to_le_bytes 4 9))
                        (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) in *.
      assert (CM1 : forall a st (wd : nat) n f, Z.of_nat wd <= st -> S + 168 <= a -> a + st * n <= 2 ^ 64 ->
                cells s6u_segs M a st wd n f -> cells s6u_segs M1 a st wd n f).
      { intros a st wd n f Hw Ha Hn' Cf. subst M1.
        apply cells_write_other; [apply cells_write_other; [apply cells_write_other; [exact Cf| ..]| ..]| ..];
          rewrite ?length_Z_to_le_bytes; lia. }
      assert (G1 : forall x : word, M x <> None -> M1 x <> None)
        by (intros x Hx; subst M1; apply wbytes_grows, wbytes_grows, wbytes_grows, Hx).
      assert (HA1 : forall x : word, ~ in_franges (it_F v) (bv_unsigned x) -> M1 x = M x).
      { intros x Hx. unfold it_F, IB_FRAME in Hx. cbn [in_franges] in Hx. fold S FR in Hx. subst M1.
        rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
      assert (RET : ret_ok (zw cl_LR)) by (unfold cl_LR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
      destruct (ITABLE M1 R1 LENS S 0 (is_nlen s) 0 9 (S + 136) FR (zw cl_LR) (is_lens s) (is_codes s) (is_work s)
                  ltac:(rewrite R1_10; reflexivity) ltac:(rewrite R1_11; f_equal; lia) R1_12 R1_13 R1_14 R1_15
                  ltac:(rewrite (FR1 (2%bv : reg) eq_refl), (FR0 (2%bv : reg) eq_refl); exact F2) R1_1 RET
                  ltac:(left; reflexivity)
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
                  ltac:(intros s0 Hs0; pose proof (L15 (0 + s0) ltac:(lia)); lia)
                  ltac:(intros E; discriminate E) ltac:(intros E; discriminate E) ltac:(lia) ltac:(lia)
                  ltac:(cbn [it_room]; unfold ENOUGH_LENS; lia))
        as (R2 & M2 & MS2 & R2_10 & Hrt & R2_2 & FR2 & Cl2 & Cc2 & Cw2 & C144 & C120' & Lt2 & Lw2 & Bt2 & Bw2 & Hok & G2 & A2).
      change (inflate_table LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s)) with (lt_itr w) in *.
      assert (HA : agree_out (it_F v) M M2).
      { intros x Hx. rewrite <- (HA1 x Hx). apply A2.
        - unfold it_F, IB_FRAME in Hx. cbn [in_franges] in Hx. fold S FR in Hx. unfold ITFR6. lia.
        - unfold it_F, IB_FRAME in Hx. cbn [in_franges] in Hx. fold S FR in Hx. lia.
        - unfold it_F, IB_FRAME in Hx. cbn [in_franges] in Hx. fold S FR in Hx. lia.
        - unfold it_F, IB_FRAME in Hx. cbn [in_franges] in Hx. fold S FR in Hx. lia. }
      assert (G : forall x : word, M x <> None -> M2 x <> None) by (intros x Hx; apply G2, G1, Hx).
      assert (MF : ib_mframe v M M2).
      { (* inflate_table writes only the frame's callee stack and the state: X1 and X2 suffice (lia with the
           context's separations and the other three regions in sight took ~55 s) *)
        split; [exact G|]. intros x X1 X2 _ _ _. apply HA. unfold it_F, IB_FRAME. cbn [in_franges]. fold S FR.
        unfold IB_FRAME in X1. fold FR in X1. fold S in X2.
        assert (EFR : FR = bc_sp v - 256) by reflexivity. clearbody FR S. clear - X1 X2 EFR. lia. }
      assert (Kp : forall q : reg, reg_in q (1 :: c_clob)%bv = false ->
                   reg_in q [1; 10; 11; 13; 14; 15; 18]%bv = false -> reg_in q [11; 13]%bv = false ->
                   getr R2 q = getr R q).
      { intros q Q1 Q2 Q3. rewrite (FR2 q Q1), (FR1 q Q2). exact (FR0 q Q3). }
      assert (HM1w : IBMEM v (bset_w bx (lt_itw w (lt_itr w))) I0 M2).
      { unfold lt_itw. destruct (lt_itr w) as [[[[rt tbl] nx] lb] wk] eqn:Er.
        cbn [it_tbl it_work fst snd] in Lt2, Lw2, Cc2, Cw2, Bt2, Bw2.
        apply (ibmem_itcall v C bx I0 M M2 _ HM HA G); try reflexivity;
          cbn [w_s wset_s wset_r is_mode iset_work iset_lenbits iset_next iset_lencode iset_codes]; try assumption.
        fold w s. rewrite Hm. discriminate. }
      destruct (Z.eq_dec (it_ret (lt_itr w)) 0) as [Hr0|Hr1].
      + (* LENS built *)
        exists R2, M2, cl_LR. split; [exact (msteps_trans s6u_segs _ _ _ MS0 (msteps_trans s6u_segs _ _ _ MS1 MS2))|].
        split; [exact MF|].
        right. split; [reflexivity|]. split; [exact He1|]. split; [exact Hr0|].
        destruct (Hok Hr0) as (Hlb1 & Hnx1). cbn [it_room] in Hnx1. unfold ENOUGH_LENS in Hnx1.
        unfold lpost. fold w s.
        split; [exact HM1w|].
        split; [unfold IBFIX; rewrite !Kp by reflexivity; exact HF|].
        split; [rewrite Kp by reflexivity; exact V8|]. split; [rewrite Kp by reflexivity; exact V24|].
        split; [rewrite (FR2 (18%bv : reg) eq_refl); exact R1_18|].
        split; [rewrite Kp by reflexivity; exact V27|]. split; [rewrite Kp by reflexivity; exact V19|].
        split; [rewrite R2_10, Hr0; reflexivity|].
        split; [exact C144|].
        assert (CA : forall a (n : nat) x, (S + 144 <= a /\ a + Z.of_nat n <= S + 160) -> cell s6u_segs M a n x ->
                       cell s6u_segs M2 a n x).
        { intros a n x Ha Cx. eapply cell_agree_out; [exact HA | | lia | lia | exact Cx].
          intros y Hy. unfold it_F, IB_FRAME. cbn [in_franges]. fold S FR. lia. }
        split; [apply CA; [cbn; lia | exact C132]|]. split; [apply CA; [cbn; lia | exact C136]|].
        split.
        { assert (HA2 : agree_out [(FR - ITFR6, ITFR6); (S + 808, 6352); (S + 160, 8); (S + 136, 4)] M1 M2).
          { intros y Hy. cbn [in_franges] in Hy. apply A2; lia. }
          assert (C1 : cell s6u_segs M1 (S + 120) 8 (S + 1384)).
          { subst M1. apply cell_write_other; [apply cell_write_other; [apply cell_write_same; lia | ..] | ..];
              rewrite ?length_Z_to_le_bytes; lia. }
          eapply cell_agree_out; [exact HA2 | | lia | lia | exact C1].
          intros y Hy Hin'. cbn [in_franges] in Hin'. cbn in Hy. unfold ITFR6 in *.
          (*              the cell's range, the write ranges and the sp / state facts alone (was lia over all, 4.9 s u) *)
          first [ subst FR S; clear - Hy Hin' DfS Sb Csp1 Csp2 Csp3 Csp4 CS1 CS2 CS3; lia | idtac "NFR_FALLBACK2"; lia ]. }
        split; [exact C120'|]. split; [exact Hlb1|]. split; [lia|].
        split; [exact HI|]. split; [exact Hm|]. split; [exact Hge | exact Hhv31].
      + (* LENS refused: invalid literal/lengths set *)
        (*                        (G06 speed list;     ; proof-only): every lia here first drops the hypotheses lia cannot
           read (clear_mem; was 4.8 s u and 16.8 s u); the two frame-cell side goals by lia over the cell's range, the
           frame-write ranges, the sp / state bounds and the frame / state separation alone (clear -), with the old
           tactic as fallback *)
        assert (Hrt1 : it_ret (lt_itr w) = 1 \/ it_ret (lt_itr w) = -1) by (clear_mem; lia).
        destruct (cl_tab_lret_bad M2 R2 FR S (bc_ZP v) (it_ret (lt_itr w)) (ir_have (w_r w))
                    ltac:(rewrite Kp by reflexivity; exact F2) ltac:(rewrite Kp by reflexivity; exact F26)
                    R2_10 ltac:(rewrite (FR2 (18%bv : reg) eq_refl); exact R1_18) Hrt1
                    ltac:(subst FR; clear_mem; lia) ltac:(subst FR; rewrite Zminus_mod, Csp3; reflexivity) ltac:(clear_mem; lia) CS3 ltac:(clear_mem; lia)
                    CZ3 Hhv31 ltac:(clear_mem; lia) ltac:(subst FR; clear_mem; lia)
                    ltac:(eapply cell_agree_out; [exact HA | intros y Hy Hin'; unfold it_F, IB_FRAME in Hin';
                          cbn [in_franges] in Hin'; fold S FR in Hin'; cbn in Hy;
                          first [ subst FR S; clear - Hy Hin' DfS Sb Csp1 Csp2 Csp3 Csp4 CS1 CS2 CS3; try unfold ITFR6 in *; lia
                                | idtac "NFR_FALLBACK"; clear_mem; lia ] | clear_mem; lia | clear_mem; lia | exact F72])
                    ltac:(eapply cell_agree_out; [exact HA | intros y Hy Hin'; unfold it_F, IB_FRAME in Hin';
                          cbn [in_franges] in Hin'; fold S FR in Hin'; cbn in Hy;
                          first [ subst FR S; clear - Hy Hin' DfS Sb Csp1 Csp2 Csp3 Csp4 CS1 CS2 CS3; try unfold ITFR6 in *; lia
                                | idtac "NFR_FALLBACK"; clear_mem; lia ] | clear_mem; lia | clear_mem; lia | exact F64])
                    ltac:(intros y Hy; apply G, MmZ; clear_mem; lia) ltac:(intros y Hy; apply G, MmS; clear_mem; lia))
          as (R3 & MS3 & R3_10 & R3_11 & FR3).
        exists R3. eexists. exists pcb_disp.
        split; [exact (msteps_trans s6u_segs _ _ _ MS0 (msteps_trans s6u_segs _ _ _ MS1 (msteps_trans s6u_segs _ _ _ MS2 MS3)))|].
        split.
        { eapply ib_mframe_trans; [exact MF|].
          eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
          apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia. }
        left. split; [reflexivity|].
        exists (gobadw MSG_invalid_literal_lengths_set (lt_itw w (lt_itr w))).
        split; [apply tables_lbad; [fold s; rewrite Hm; discriminate | exact He1 | rewrite it_ret5_eq; exact Hr1]|].
        pose proof (ibmem_gobad v C (bset_w bx (lt_itw w (lt_itr w))) I0 M2 MSG_invalid_literal_lengths_set HM1w) as HG.
        change (ib_msg_addr MSG_invalid_literal_lengths_set) with AddrU.a_inflateBack_6 in HG.
        cbn [b_w bset_w b_i b_o] in HG.
        split; [exact HG|].
        split; [unfold IBFIX; rewrite !FR3 by reflexivity; rewrite !Kp by reflexivity; exact HF|].
        split.
        { unfold IBVARS, gobadw, lt_itw. destruct (lt_itr w) as [[[[rt tbl] nx] lb] wk].
          cbv zeta. cbn [w_r wset_s wset_c wset_r irset_ret ir_hold ir_bits ir_have ir_put ir_left].
          split; [rewrite (FR3 (8%bv : reg) eq_refl), Kp by reflexivity; exact V8|].
          split; [rewrite (FR3 (25%bv : reg) eq_refl), Kp by reflexivity; exact V24|].
          split; [exact R3_10|].
          split; [rewrite (FR3 (24%bv : reg) eq_refl), Kp by reflexivity; exact V27|].
          rewrite (FR3 (20%bv : reg) eq_refl), Kp by reflexivity; exact V19. }
        rewrite R3_11. reflexivity.
  Qed.
End ClTabL.
