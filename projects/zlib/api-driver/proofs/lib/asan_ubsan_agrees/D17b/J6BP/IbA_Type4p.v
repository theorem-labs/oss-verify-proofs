(* ZIB_P, arm group Stored + Type + Done (g-residue): the TYPE arm's input cases on the plain image, the P twin of
   J6B/IbA_Type's type_arm_B / C0 / C and type_arm (       ): one byte from next, then switch A (type_arm_B); in()
   first, answering nothing (type_arm_C0, through IbIn6p.ib_in_null_at) or serving bytes (type_arm_C); and every
   case (type_arm). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbIn6p IbA_Type1p IbA_Type2p IbA_Type3p
  IbA_Typep.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section TypeIn.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Local Ltac mfw :=
    repeat (eapply ib_mframe_trans; [| apply ib_mframe_w]);
    [apply ib_mframe_refl | ..]; try unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia.

  (* the frame's next is 8-aligned *)
  Local Lemma np_align : bc_sp v mod 16 = 0 -> (bc_sp v - 240 + 128) mod 8 = 0.
  Proof.
    intros H. apply (proj2 (Z.mod_divide _ 8 ltac:(lia))).
    destruct (proj1 (Z.mod_divide _ 16 ltac:(lia)) H) as [k Hk]. exists (2 * k - 14). lia.
  Qed.
  Local Lemma ret428 : ret_ok (zw (addr! (AddrP.f_inflateBack + 0x40c))).
  Proof. unfold ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.

  (** last = 0, bits < 3, have > 0: one byte off next (PULLBYTE), then switch A *)
  Lemma type_arm_B : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = TYPE -> is_last (w_s (b_w b)) = 0 ->
    0 <= ir_bits (w_r (b_w b)) < 3 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    0 < ir_have (w_r (b_w b)) -> 0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))) < 256 ->
    exists R' M', msteps DPImg.psegs (mkst R (zw (pcb_arm TYPE)) M s6p_rom) (mkst R' (zw pcb_disp) M' s6p_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_disp.
  Proof.
    intros b I0 R M HM HF HV Hm Hl Hb Hh Hhv Hby.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW].
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIZ DIS DIC DIW OZ OC OS OW DNZ DNS DNC DNW CW CZ.
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3). destruct CC as (CC1 & CC2 & CC3).
    destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    pose proof HM as HM'.
    destruct HM' as [_ _ Mlast _ _ _ _ Min Mnx Mrng _ _ _ _ Mfr MmF _ _ _ _].
    rewrite Hl in Mlast. destruct Mrng as (Mrng0 & Mrng1).
    destruct Mfr as (_ & G120 & _).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    unfold IB_FRAME in *.
    pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r, !Z.add_0_r in Cby.
    assert (Hnx : 1 <= I0 + ir_next (w_r (b_w b)) < 2 ^ 63 - 1) by (clear - Mrng1 Hhv CI1 CI2 NI1 NI2 NI4; lia).
    assert (HnF : I0 + ir_next (w_r (b_w b)) + 1 <= bc_sp v - 240 + 120
                  \/ bc_sp v - 240 + 136 <= I0 + ir_next (w_r (b_w b))) by (clear - Mrng1 Hhv DIf DNf; lia).
    assert (Hhv2 : ir_have (w_r (b_w b)) < 2 ^ 31) by (clear - Mrng1 CI3 NI3; lia).
    destruct (type_need_B M R (bc_sp v - 240) (bc_S v) (bc_CP v) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                (ir_have (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                F2 F26 V18 V21 V20 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 ltac:(lia) Hh
                ltac:(lia) ltac:(lia) Hnx Hby HnF Mlast G120 Mnx Cby ltac:(intros x Hx; apply MmF; lia))
      as (R1 & MS1 & R18 & R21 & R20 & FR1).
    pose proof (ibmem_pull1 v C b I0 M HM Hhv) as HM1. unfold IB_FRAME in HM1.
    assert (P4 : 2 ^ ir_bits (w_r (b_w b)) <= 4) by (apply (Z.pow_le_mono_r 2 _ 2); lia).
    assert (P0 : 0 < 2 ^ ir_bits (w_r (b_w b))) by (apply Z.pow_pos_nonneg; lia).
    assert (Ph : ir_hold (w_r (pull1 (b_w b)))
                 = ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))
                                           * 2 ^ ir_bits (w_r (b_w b))).
    { unfold pull1. cbn [w_r wset_r ir_hold]. unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
      (*          (    , proof only): both nia on the facts they need, the old nia as fallback (was 2.05u at load 226) *)
      rewrite (wrap64_id (_ * _)) by first [ solve [clear - Hby P4 P0; nia] | nia ]. apply wrap64_id.
      first [ solve [clear - Hh Hby P4 P0; nia] | nia ]. }
    assert (Ph64 : 0 <= ir_hold (w_r (pull1 (b_w b))) < 2 ^ 64)
      by (unfold pull1; cbn [w_r wset_r ir_hold]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range).
    assert (Pb : ir_bits (w_r (pull1 (b_w b))) = ir_bits (w_r (b_w b)) + 8)
      by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
    assert (Pv : ir_have (w_r (pull1 (b_w b))) = ir_have (w_r (b_w b)) - 1)
      by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
    assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
    assert (HV1 : IBVARS v (pull1 (b_w b)) R1).
    { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R18|]. split; [exact R21|]. split; [exact R20|].
      rewrite !FR1 by reflexivity. split; [exact V27| exact V19]. }
    destruct (back_type_am_hdr (b_w b) (pull1 (b_w b)) Hl (needbits3_pull (b_w b) ltac:(lia) ltac:(lia))
                ltac:(rewrite Pb; lia) Ph64) as (w' & AM & Ec & Es & Eh & Eb & Enx & Ehv & Ept & Elf).
    destruct (type_joinA v C (bset_w b (pull1 (b_w b))) I0 R1 _ w' HM1 HF1 HV1 ltac:(cbn [b_w bset_w]; rewrite Pb; lia)
                Ph64 Ec Es Eh Eb Enx Ehv Ept Elf) as (R' & M' & MS2 & MF & HM' & HF' & HV' & R10).
    exists R', M'. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
    rewrite (back_step_type_run b w' Hm AM).
    unfold ib_arm_post. cbn [b_w bset_w].
    split; [eapply ib_mframe_trans; [| exact MF]; apply ib_mframe_w; try unfold IB_FRAME;
            rewrite ?length_Z_to_le_bytes; lia|].
    split; [reflexivity|]. split; [exists I0; exact HM'|].
    split; [exact HF'|]. split; [exact HV'| exact R10].
  Qed.

  (** last = 0, bits < 3, have = 0, in() answers nothing: in_fail, then inf_leave with Z_BUF_ERROR *)
  Lemma type_arm_C0 : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = TYPE -> is_last (w_s (b_w b)) = 0 ->
    0 <= ir_bits (w_r (b_w b)) < 3 -> ir_have (w_r (b_w b)) = 0 ->
    snd (ZArmsGen.ib_in (b_i b)) = [] -> zlength (snd (b_i b)) < 2 ^ 31 ->
    exists R' M', msteps DPImg.psegs (mkst R (zw (pcb_arm TYPE)) M s6p_rom) (mkst R' (zw pcb_leave) M' s6p_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_leave.
  Proof.
    intros b I0 R M HM HF HV Hm Hl Hb Hh0 Hn Hz.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3). destruct CC as (CC1 & CC2 & CC3).
    pose proof HM as HM'.
    destruct HM' as [_ _ Mlast _ _ _ _ _ _ _ _ _ _ _ Mfr _ _ _ _ _].
    rewrite Hl in Mlast. destruct Mfr as (_ & G120 & _).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    rewrite Hh0 in V20.
    unfold IB_FRAME in *.
    destruct (type_need_C1 M R (bc_sp v - 240) (bc_S v) (bc_CP v) (ir_bits (w_r (b_w b))) F2 F26 V21 V20 F22
                ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 ltac:(lia) ltac:(lia) Mlast G120)
      as (R1 & MS1 & R1_10 & R1_11 & R1_1 & FR1).
    destruct b as [w i o]. cbn [b_w b_i b_o] in *.
    destruct (ib_in_null_at v C (addr! (AddrP.f_inflateBack + 0x40c)) (mkB w i o) w I0 R1 M ret428
                (fun M0 R0 H => type_need_C0 M0 R0 H) HM
                ltac:(apply IBFIX_L; unfold IBFIX; rewrite !FR1 by reflexivity; exact HF) Hh0
                ltac:(rewrite FR1 by reflexivity; exact V27) ltac:(rewrite FR1 by reflexivity; exact V19)
                R1_10 R1_11 R1_1 Hn Hz)
      as (R' & M' & MS2 & MF & HM' & HF' & HVL & R25 & R8).
    exists R', M'. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
    rewrite (back_step_type_null (mkB w i o) Hm (back_type_am_leave w Hl Hb Hh0) Hn).
    cbn [b_w b_i b_o]. rewrite (ib_in_fst_nil i Hn).
    unfold ib_arm_post.
    split; [exact MF|]. split; [reflexivity|]. split; [exists 0; exact HM'|].
    split; [exact HF'|]. split; [exact HVL|]. split; [exact R25 | exact R8].
  Qed.

  (** last = 0, bits < 3, have = 0, in() serves bs <> []: the rerun on the refill pulls one byte, then switch A *)
  Lemma type_arm_C : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (bs : list Z),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = TYPE -> is_last (w_s (b_w b)) = 0 ->
    0 <= ir_bits (w_r (b_w b)) < 3 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    ir_have (w_r (b_w b)) = 0 -> b_i b = (false, bs) -> bs <> [] ->
    (forall j, 0 <= arr_get (arr_of_list bs) j < 256) ->
    exists R' M', msteps DPImg.psegs (mkst R (zw (pcb_arm TYPE)) M s6p_rom) (mkst R' (zw pcb_disp) M' s6p_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_disp.
  Proof.
    intros b I0 R M bs HM HF HV Hm Hl Hb Hh Hh0 Hbi Hne Hby.
    destruct bs as [|x bs']; [contradiction|].
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW].
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW CZ CW.
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3).
    pose proof HM as HM'.
    destruct HM' as [_ _ Mlast _ _ _ _ _ _ _ Mctx Minp _ _ Mfr MmF _ _ _ MmC].
    rewrite Hl in Mlast.
    destruct Mctx as (Cinp & Cinn & Csrv & _). rewrite Hbi in Cinn, Csrv. cbn [fst snd] in Cinn, Csrv.
    destruct (Minp ltac:(rewrite Hbi; reflexivity)) as [Hlen _]. rewrite Hbi in Hlen. cbn [snd] in Hlen.
    assert (L1 : 1 <= zlength (x :: bs')) by (unfold zlength; cbn [length]; lia).
    destruct Mfr as (_ & G120 & _).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    rewrite Hh0 in V20.
    unfold IB_FRAME in *.
    destruct (type_need_C1 M R (bc_sp v - 240) (bc_S v) (bc_CP v) (ir_bits (w_r (b_w b))) F2 F26 V21 V20 F22
                ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 ltac:(lia) ltac:(lia) Mlast G120)
      as (R1 & MS1 & R1_10 & R1_11 & R1_1 & FR1).
    destruct (ib_in_run M R1 (bc_CP v) (bc_sp v - 240 + 128) (bc_INP v) false (x :: bs') _
                R1_10 R1_11 R1_1 ret428 ltac:(lia) CC3 ltac:(lia) ltac:(lia) (np_align Csp3) ltac:(lia) ltac:(lia)
                ltac:(lia) Cinp Cinn Csrv ltac:(intros x0 Hx; apply MmC; lia) ltac:(intros x0 Hx; apply MmF; lia))
      as (R2 & MS2 & R2_10 & FR2).
    cbn [ibin_mem ZArmsGen.ib_in snd] in MS2, R2_10.
    pose proof (ibmem_pull v C b I0 M (x :: bs') HM Hh0 Hbi ltac:(discriminate)) as HM2. unfold IB_FRAME in HM2.
    assert (Rest : rest_in (b_w b) = []) by (unfold rest_in; rewrite Hh0; reflexivity).
    set (w2 := refill (b_w b) (x :: bs')) in *.
    assert (V2h : ir_have (w_r w2) = zlength (x :: bs')) by (subst w2; unfold refill; rewrite Rest; reflexivity).
    assert (V2i : ic_input (w_c w2) = arr_of_list (x :: bs')) by (subst w2; unfold refill; rewrite Rest; reflexivity).
    assert (V2n : ir_next (w_r w2) = 0) by reflexivity.
    assert (V2b : ir_bits (w_r w2) = ir_bits (w_r (b_w b))) by reflexivity.
    assert (V2o : ir_hold (w_r w2) = ir_hold (w_r (b_w b))) by reflexivity.
    pose proof HM2 as HM2'. destruct HM2' as [_ _ _ _ _ _ _ Min2 Mnx2 _ _ _ _ _ _ _ _ _ _ _].
    cbn [b_w] in Min2, Mnx2. unfold IB_FRAME in Mnx2.
    pose proof (Min2 0 ltac:(rewrite V2h; lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r in Cby.
    rewrite (Z.add_0_r (bc_INP v + ir_next (w_r w2))), (Z.add_0_r (ir_next (w_r w2))) in Cby.
    destruct (type_need_C2 _ R2 (bc_sp v - 240) (ir_hold (w_r w2)) (ir_bits (w_r w2)) (zlength (x :: bs'))
                (bc_INP v + ir_next (w_r w2)) (arr_get (ic_input (w_c w2)) (ir_next (w_r w2)))
                ltac:(rewrite FR2, FR1 by reflexivity; exact F2) ltac:(rewrite FR2, FR1 by reflexivity; exact V18)
                ltac:(rewrite FR2, FR1 by reflexivity; exact V21) R2_10
                ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(rewrite V2o, V2b; exact Hh)
                ltac:(rewrite V2b; lia) ltac:(lia) ltac:(rewrite V2n; lia) ltac:(rewrite V2i; apply Hby)
                ltac:(rewrite V2n; lia) Mnx2 Cby ltac:(intros x0 Hx; apply wbytes_grows, wbytes_grows, MmF; lia))
      as (R3 & MS3 & R3_18 & R3_21 & R3_20 & FR3).
    pose proof (ibmem_pull1 v C _ (bc_INP v) _ HM2 ltac:(cbn [b_w]; rewrite V2h; lia)) as HM1.
    cbn [b_w] in HM1. unfold IB_FRAME in HM1.
    assert (P4 : 2 ^ ir_bits (w_r w2) <= 4) by (apply (Z.pow_le_mono_r 2 _ 2); rewrite ?V2b; lia).
    assert (P0 : 0 < 2 ^ ir_bits (w_r w2)) by (apply Z.pow_pos_nonneg; rewrite ?V2b; lia).
    assert (Hby2 : 0 <= arr_get (ic_input (w_c w2)) (ir_next (w_r w2)) < 256) by (rewrite V2i; apply Hby).
    assert (Ph : ir_hold (w_r (pull1 w2))
                 = ir_hold (w_r w2) + arr_get (ic_input (w_c w2)) (ir_next (w_r w2)) * 2 ^ ir_bits (w_r w2)).
    { unfold pull1. cbn [w_r wset_r ir_hold]. unfold shl64. rewrite Z.shiftl_mul_pow2 by (rewrite ?V2b; lia).
      assert (Hh2 : 0 <= ir_hold (w_r w2) < 2 ^ ir_bits (w_r w2)) by (rewrite V2o, V2b; exact Hh).
      rewrite (wrap64_id (_ * _)) by nia. apply wrap64_id. nia. }
    assert (Ph64 : 0 <= ir_hold (w_r (pull1 w2)) < 2 ^ 64)
      by (unfold pull1; cbn [w_r wset_r ir_hold]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range).
    assert (Pb : ir_bits (w_r (pull1 w2)) = ir_bits (w_r w2) + 8)
      by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; rewrite V2b; lia).
    assert (Pv : ir_have (w_r (pull1 w2)) = zlength (x :: bs') - 1)
      by (unfold pull1; cbn [w_r wset_r ir_have]; rewrite V2h; apply wrap32_id; lia).
    assert (HF3 : IBFIX v R3)
      by (unfold IBFIX; rewrite !FR3 by reflexivity; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; exact HF).
    assert (HV3 : IBVARS v (pull1 w2) R3).
    { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R3_18|]. split; [exact R3_21|]. split; [exact R3_20|].
      rewrite !FR3 by reflexivity. rewrite !FR2 by reflexivity. rewrite !FR1 by reflexivity.
      split; [exact V27| exact V19]. }
    destruct (back_type_am_hdr w2 (pull1 w2) Hl (needbits3_pull w2 ltac:(rewrite V2b; lia) ltac:(rewrite V2h; lia))
                ltac:(rewrite Pb, V2b; lia) Ph64) as (w' & AM2 & Ec & Es & Eh & Eb & Enx & Ehv & Ept & Elf).
    destruct (type_joinA v C _ (bc_INP v) R3 _ w' HM1 HF3 HV3 ltac:(cbn [b_w bset_w]; rewrite Pb, V2b; lia)
                Ph64 Ec Es Eh Eb Enx Ehv Ept Elf) as (R' & M' & MS4 & MF & HM' & HF' & HV' & R10).
    exists R', M'.
    split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2
                     (msteps_trans DPImg.psegs _ _ _ MS3 MS4)))|].
    rewrite (back_step_type_refill b (x :: bs') w' Hm (back_type_am_leave (b_w b) Hl Hb Hh0) Hbi
               ltac:(discriminate) AM2).
    unfold ib_arm_post. cbn [b_w].
    split; [eapply ib_mframe_trans; [| exact MF]; mfw|].
    split; [reflexivity|]. split; [exists (bc_INP v); exact HM'|].
    split; [exact HF'|]. split; [exact HV'| exact R10].
  Qed.

  (** ** The TYPE arm, every case: one back_step at TYPE, from the arm's entry to the dispatch or to inf_leave *)
  Lemma type_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = TYPE -> 0 <= is_last (w_s (b_w b)) < 2 ^ 31 ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    (forall j, 0 <= arr_get (arr_of_list (snd (b_i b))) j < 256) -> zlength (snd (b_i b)) < 2 ^ 31 ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm TYPE)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV Hm Hl Hb Hh Hin Hbs Hbl.
    assert (H64 : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hh|]. apply Z.pow_le_mono_r; lia. }
    destruct (Z.eq_dec (is_last (w_s (b_w b))) 0) as [L0|L1].
    2:{ destruct (type_arm_last v C b I0 R M HM HF HV Hm ltac:(lia) H64 Hb) as (R' & M' & MS & P).
        exists R', M', pcb_disp. split; [exact MS | exact P]. }
    destruct (Z_lt_le_dec (ir_bits (w_r (b_w b))) 3) as [B3|B3].
    2:{ destruct (type_arm_A v C b I0 R M HM HF HV Hm L0 H64 ltac:(lia)) as (R' & M' & MS & P).
        exists R', M', pcb_disp. split; [exact MS | exact P]. }
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ _ _ _ (Hv0 & _) _ _ _ _ _ _ _ _ _ _].
    destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [V0|V1].
    2:{ pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
        destruct (type_arm_B b I0 R M HM HF HV Hm L0 ltac:(lia) Hh ltac:(lia) Hby) as (R' & M' & MS & P).
        exists R', M', pcb_disp. split; [exact MS | exact P]. }
    destruct (b_i b) as [[|] [|x bs]] eqn:Ebi.
    4:{ destruct (type_arm_C b I0 R M (x :: bs) HM HF HV Hm L0 ltac:(lia) Hh V0 Ebi ltac:(discriminate)
                   ltac:(intros j; specialize (Hbs j); rewrite ?Ebi in Hbs; exact Hbs)) as (R' & M' & MS & P).
        exists R', M', pcb_disp. split; [exact MS | exact P]. }
    all: destruct (type_arm_C0 b I0 R M HM HF HV Hm L0 ltac:(lia) V0 ltac:(rewrite Ebi; reflexivity)
                     ltac:(rewrite Ebi; rewrite ?Ebi in Hbl; exact Hbl)) as (R' & M' & MS & P);
         exists R', M', pcb_leave; split; [exact MS | exact P].
  Qed.
End TypeIn.
End FXG.
