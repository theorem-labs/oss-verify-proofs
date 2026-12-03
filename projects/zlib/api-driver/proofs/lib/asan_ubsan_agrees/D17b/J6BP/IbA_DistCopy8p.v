(*         (ZIB_P,           ): the P twin of        's                   on the plain dsl build: one trip of the copy
   loop with no room left, over the relation: ROOM's flush and out() (IbA_DistCopy3p, IbCb6p.ib_out_run), then on stop
   inf_leave (s0 = 0, s9 = Z_BUF_ERROR, s3 = wsize; s8 = wsize, so IBFIXL there), else path A with left = wsize and
   the byte loop and the trip's end (IbA_DistCopy6p). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbPull6p IbMem6p IbA_DistSp
  IbA_DistCopy0p IbA_DistCopy1p IbA_DistCopy3p IbA_DistCopy5p IbA_DistCopy6p IbA_DistCopy7p.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Room.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma dc_trip_room : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    (* zlib 1.4 (                 , STATEMENT EDITS, as IbA_DistCopy3p / 6p / 7p): from the loop's top dc_T with
       IBFIXM and the spill cell FR + 8 = strm; out's stop comes back with strm in s11 again (the exit + 0xf6c
       reloads it), left is x20 *)
    IBMEM v b I0 M -> IBFIXM v R -> IBVARS v (b_w b) R -> DI v b -> ir_left (w_r (b_w b)) = 0 ->
    cell DPImg.psegs M (bc_S v + 108) 4 (is_length (w_s (b_w b))) ->
    cell DPImg.psegs M (bc_S v + 112) 4 (is_offset (w_s (b_w b))) ->
    cell DPImg.psegs M (bc_sp v - IB_FRAME + 8) 8 (bc_ZP v) ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw dc_T) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ match dc_body b with
         | BOk _ _ b2 => dc_post v b b2 M R' M' pc'
         | BOut _ b2 => ib_mframe v M M' /\ pc' = pcb_leave /\ (exists I2, IBMEM v b2 I2 M') /\ IBFIXL v R'
             /\ getr R' 21 = zw (ir_have (w_r (b_w b2))) /\ getr R' 20 = zw (ir_left (w_r (b_w b2)))
             /\ getr R' 25 = zw (ir_ret (w_r (b_w b2)))
             /\ getr R' 8 = zw (if ir_ret (w_r (b_w b2)) =? Z_STREAM_END then 1 else 0)
         end.
  Proof.
    intros b I0 R M HM HF HV HD L0 C92 C96 C8.
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS CC CW _ DfS DfC _ _ _ _ DSC DSW DCW CI _ _ _ _ _ _ _ _ _ NI _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CZ as (CZ1 & CZ2 & CZ3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & NI4).
    pose proof HM as HM'.
    destruct HM' as [_ _ _ Mws _ Mwin Mwc _ _ (Hv0 & Hv1) Mctx _ _ _ Mfr _ _ MmS _ MmC _].
    destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
    destruct Mfr as (_ & _ & F72 & F80 & _).
    pose proof HF as (F2 & F26 & F22 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    pose proof HD as (HL & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14).
    unfold IB_FRAME in *.
    clear Hv1.
    assert (Ho : is_offset (w_s (b_w b)) <= is_wsize (w_s (b_w b))) by (destruct (_ <? _); lia).
    rewrite L0 in V19.
    (* ROOM's flush to out()'s entry *)
    destruct (dc_room_call M R (bc_sp v - 240) (bc_S v) (bc_CP v) (bc_W v) (is_wsize (w_s (b_w b)))
                F2 F26 V19 F24 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(left; lia) Mws Mwin F72 MmS)
      as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_1 & R1_24 & R1_27 & FR1).
    set (M1 := wbytes M (zw (bc_S v + 76)) (Z_to_le_bytes 4 (is_wsize (w_s (b_w b))))) in *.
    assert (RET : ret_ok (zw dc_OR)) by (unfold dc_OR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    assert (CwS : forall a n vv, cell DPImg.psegs M a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                  (a + Z.of_nat n <= bc_S v + 76 \/ bc_S v + 80 <= a) -> cell DPImg.psegs M1 a n vv).
    { intros a n vv Hc H1 H2 H3. subst M1. apply cell_write_other; [exact Hc | ..]; rewrite ?length_Z_to_le_bytes; lia. }
    (* out(out_desc, window, wsize) *)
    destruct (ib_out_run M1 R1 (bc_CP v) (bc_W v) (is_wsize (w_s (b_w b))) (is_window (w_s (b_w b))) (b_o b) (zw dc_OR)
                R1_10 R1_11 R1_12 R1_1 RET ltac:(lia) CC3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) D12
                ltac:(unfold DslZlib.IB_OUT_MAX in *; lia) D14 ltac:(intros j Hj; apply D11; lia)
                ltac:(apply CwS; [exact Ctot | lia | lia | clear - DSC; lia])
                ltac:(apply CwS; [exact Ccal | lia | lia | clear - DSC; lia])
                ltac:(apply CwS; [exact Cstp | lia | lia | clear - DSC; lia])
                ltac:(apply CwS; [exact Chh | lia | lia | clear - DSC; lia])
                ltac:(intros j Hj; apply CwS; [apply Mwc; lia | lia | lia | clear - DSW CW1 Hj D8; lia])
                ltac:(intros x Hx; subst M1; apply wbytes_grows, MmC; lia)
                ltac:(clear - DCW D8; lia))
      as (R2 & M2 & MS2 & R2_10 & FR2 & Ct2 & Cc2 & Cs2 & Ch2 & G2 & E2).
    cbv zeta in R2_10, Ct2, Cc2, Cs2, Ch2.
    pose proof (ibmem_room v C b I0 M M2 (fst (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0
                                                                               (is_wsize (w_s (b_w b))))))
                  HM G2 E2 Ct2 Cc2 Cs2 Ch2) as HM2.
    assert (MF2 : ib_mframe v M M2).
    { apply (ib_mframe_trans v M M1 M2); [subst M1; apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia|].
      split; [exact G2|]. intros x X1 X2 X3 X4 X5. apply E2; lia. }
    assert (A2 : agree_out [(bc_CP v + 16, 20); (bc_CP v + 40, 8)] M1 M2).
    { intros x Hx. cbn [in_franges] in Hx. apply E2; lia. }
    assert (C2 : forall a vv, bc_S v <= a -> a + 4 <= bc_S v + 7176 -> (a + 4 <= bc_S v + 76 \/ bc_S v + 80 <= a) ->
                 cell DPImg.psegs M a 4 vv -> cell DPImg.psegs M2 a 4 vv).
    { intros a vv H1 H2 H3 Hc. eapply cell_agree_out; [exact A2 | intros x Hx; cbn [in_franges]; clear - Hx DSC H1 H2;
                                                      cbn in Hx; lia | lia | cbn; lia |].
      apply CwS; [exact Hc | lia | cbn; lia | cbn; lia]. }
    assert (C8_2 : cell DPImg.psegs M2 (bc_sp v - 240 + 8) 8 (bc_ZP v)).
    { eapply cell_agree_out; [exact A2 | intros x Hx; cbn [in_franges]; clear - Hx DfC; lia | lia | lia |].
      apply CwS; [exact C8 | lia | lia | clear - DfS CS1 CS2; lia]. }
    assert (WS2 : forall x : word, bc_S v + 108 <= bv_unsigned x < bc_S v + 112 -> M2 x <> None)
      by (intros x Hx; apply G2; subst M1; apply wbytes_grows, MmS; lia).
    rewrite dc_body_eq, (room_flush b L0). cbv zeta.
    destruct (snd (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 (is_wsize (w_s (b_w b))))))
      eqn:Est; cbv beta iota.
    - (* out() said stop: inf_leave *)
      destruct (dc_or_stop M2 R2 (bc_sp v - 240) (bc_ZP v) (is_wsize (w_s (b_w b)))
                  ltac:(rewrite FR2, FR1 by reflexivity; exact F2) R2_10
                  ltac:(rewrite FR2 by reflexivity; exact R1_24) ltac:(lia)
                  ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) C8_2)
        as (R3 & MS3 & R3_8 & R3_25 & R3_19 & R3_27 & FR3).
      exists R3, M2, pcb_leave.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
      split; [exact MF2|]. split; [reflexivity|]. split; [exists I0; apply ibmem_ret; exact HM2|].
      split; [apply (IBFIX_L v), (IBFIXM_fix v);
              [unfold IBFIXM; rewrite !FR3 by reflexivity; rewrite !FR2 by reflexivity;
               rewrite !FR1 by reflexivity; exact HF | exact R3_27]|].
      split; [rewrite FR3, FR2, FR1 by reflexivity; exact V20|]. split; [exact R3_19|].
      split; [rewrite R3_25; reflexivity | rewrite R3_8; reflexivity].
    - (* out() went on: path A with left = wsize *)
      set (o' := fst (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 (is_wsize (w_s (b_w b)))))) in *.
      set (b' := mkB (room_w (b_w b)) (b_i b) o').
      assert (HR' : ROOM ZArmsGen.ib_out b = BOk unit tt b')
        by (rewrite (room_flush b L0); cbv zeta; rewrite Est; reflexivity).
      destruct (di_room v b b' HD L0 HR') as (HD' & _ & _).
      assert (HM2' : IBMEM v b' I0 M2) by exact HM2.
      assert (Ew : is_wsize (w_s (b_w b')) = is_wsize (w_s (b_w b))) by reflexivity.
      assert (Eo : is_offset (w_s (b_w b')) = is_offset (w_s (b_w b))) by reflexivity.
      assert (El : ir_left (w_r (b_w b')) = is_wsize (w_s (b_w b))) by reflexivity.
      assert (Ep : ir_put (w_r (b_w b')) = 0) by reflexivity.
      assert (Elen : is_length (w_s (b_w b')) = is_length (w_s (b_w b))) by reflexivity.
      destruct (mct_cases v b' HD' ltac:(rewrite El; lia)) as [(A & EA) | (B & EB)].
      2:{ exfalso. rewrite El, Ew, Eo in B. lia. }
      rewrite EA.
      set (fr := ir_put (w_r (b_w b')) + (is_wsize (w_s (b_w b')) - is_offset (w_s (b_w b')))) in *.
      set (cp := Z.min (ir_left (w_r (b_w b')) - (is_wsize (w_s (b_w b')) - is_offset (w_s (b_w b'))))
                       (is_length (w_s (b_w b')))) in *.
      assert (Ecp : cp = Z.min (is_offset (w_s (b_w b))) (is_length (w_s (b_w b))))
        by (subst cp; rewrite El, Ew, Eo, Elen; f_equal; lia).
      assert (Efr : fr = 0 + (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b)) - 0)) by (subst fr; rewrite Ep, Ew, Eo; lia).
      destruct (dc_or_go M2 R2 (bc_S v) (bc_W v) (is_wsize (w_s (b_w b))) (is_offset (w_s (b_w b)))
                  (is_length (w_s (b_w b))) R2_10
                  ltac:(rewrite FR2, FR1 by reflexivity; exact F26) ltac:(rewrite FR2 by reflexivity; exact R1_24)
                  ltac:(rewrite FR2 by reflexivity; exact R1_27)
                  CS1 CS2 CS3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(apply C2; [lia | lia | left; lia | exact Mws])
                  ltac:(apply C2; [lia | lia | right; lia | exact C96])
                  ltac:(apply C2; [lia | lia | right; lia | exact C92]) WS2)
        as (R3 & MS3 & R3_10 & R3_11 & R3_12 & R3_24 & FR3).
      rewrite <- Ecp in MS3, R3_11, R3_12.
      set (M3 := wbytes M2 (zw (bc_S v + 108)) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) - cp))) in *.
      destruct (dc_go v C b' I0 R3 M3 fr cp (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b))) 0
                  ltac:(apply ibmem_sfree; [exact C | exact HM2' | right; left; rewrite length_Z_to_le_bytes;
                        first [ (clear - CS1 CS2 Csp1 Csp2 Sb; lia) | lia ]])
                  ltac:(unfold IBFIXM; rewrite !FR3 by reflexivity; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity;
                        exact HF)
                  ltac:(rewrite FR3, FR2, FR1 by reflexivity; exact V18)
                  ltac:(rewrite FR3, FR2, FR1 by reflexivity; exact V21)
                  ltac:(rewrite FR3, FR2, FR1 by reflexivity; exact V20)
                  ltac:(rewrite Z.sub_0_r; exact R3_10) R3_11
                  ltac:(rewrite Ep, Z.add_0_r; exact R3_12)
                  ltac:(rewrite Ep, Z.add_0_r; rewrite FR3, FR2 by reflexivity; exact R1_27)
                  ltac:(rewrite El; exact R3_24)
                  (*                (G05 speed help,    ; statement unchanged): the window bounds on the window facts,
                     the cell side goals on the S / sp bounds, each with the old lia as fallback (3.6 s u in one sentence) *)
                  ltac:(first [ (clear - Ecp Efr HL D2 D7 D8 Ho; lia) | lia ])
                  ltac:(first [ (clear - Ecp Efr HL D2 D7 D8 Ho; lia) | lia ])
                  ltac:(rewrite Ep; exact Efr)
                  ltac:(rewrite El; first [ (clear - Ecp Efr HL D2 D7 D8 Ho; lia) | lia ])
                  ltac:(rewrite El; first [ (clear - Ecp Efr HL D2 D7 D8 Ho; lia) | lia ])
                  ltac:(rewrite Ep; first [ (clear - Ecp Efr HL D2 D7 D8 Ho; lia) | lia ])
                  ltac:(first [ (clear - Ecp Efr HL D2 D7 D8 Ho; lia) | lia ])
                  ltac:(rewrite Ep; first [ (clear - Ecp Efr HL D2 D7 D8 Ho; lia) | lia ])
                  ltac:(first [ (clear - Ecp Efr HL D2 D7 D8 Ho; lia) | lia ]) D1
                  ltac:(rewrite Elen; first [ (clear - Ecp Efr HL D2 D7 D8 Ho; lia) | lia ]) D10 D11
                  ltac:(rewrite Elen; apply cell_write_same; first [ (clear - CS1 CS2 Csp1 Csp2 Sb; lia) | lia ])
                  ltac:(apply cell_write_other; [apply C2; [lia | lia | right; lia | exact C96] | ..];
                        rewrite ?length_Z_to_le_bytes; cbn; first [ (clear - CS1 CS2 Csp1 Csp2 Sb; lia) | lia ])
                  ltac:(unfold IB_FRAME; apply cell_write_other; [exact C8_2 | ..];
                        rewrite ?length_Z_to_le_bytes; cbn; first [ (clear - CS1 CS2 Csp1 Csp2 Sb; lia) | lia ]))
        as (R4 & M4 & pc4 & MS4 & MF4 & HM4 & HF4 & HV4 & C92' & C96' & C8' & Pm & Pd).
      (*                (G05 speed help,    ; statement unchanged): di_mct's four window bounds on the window facts alone
         (lia over the whole context: 10.6 s u), the old lia as fallback *)
      destruct (di_mct v b' fr cp HD' ltac:(rewrite El; first [ (clear - Ecp Efr HL D2 Ho; lia) | lia ])
                  ltac:(rewrite Elen; first [ (clear - Ecp Efr HL D2 Ho; lia) | lia ])
                  ltac:(first [ (clear - Ecp Efr HL D2 Ho; lia) | lia ])
                  ltac:(rewrite Ew; first [ (clear - Ecp Efr HL D2 Ho; lia) | lia ])) as (DI4 & El4).
      exists R4, M4, pc4.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2
                       (msteps_trans DPImg.psegs _ _ _ MS3 MS4)))|].
      unfold dc_post. split; [eapply ib_mframe_trans; [exact MF2|]; eapply ib_mframe_trans; [| exact MF4];
                              subst M3; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia|].
      split; [exists I0; exact HM4|]. split; [exact HF4|]. split; [exact HV4|].
      rewrite El4.
      split; [exact C92'|]. split; [exact C96'|]. split; [exact C8'|].
      (*                (   ): the two length bounds on the window facts alone (2.2 / 2.7 s u), the old lia as fallback *)
      split; [first [ (clear - Ecp Efr HL D2 Ho El4 Elen Ew Eo El Ep; lia) | lia ]|].
      split; [intros Hne; split; [exact (Pm Hne) | split; [rewrite El4; first [ (clear - Hne Ecp Efr HL D2 Ho Elen Ew Eo El Ep; lia) | lia ] | exact DI4]]|].
      intros Hz. destruct (Pd Hz) as (-> & Q10 & QF).
      split; [reflexivity|]. split; [rewrite Q10; f_equal; exact (eq_sym D1) | exact QF].
  Qed.
End Room.
End FXG.
