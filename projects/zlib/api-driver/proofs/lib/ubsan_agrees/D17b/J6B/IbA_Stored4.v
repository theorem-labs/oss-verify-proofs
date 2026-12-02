(* E24b, IbA_Stored4 (       ): STORED after its NEEDBITS(32), over the walk's relation: the length check (at the
   loop's exit 0x3f8, or at 0x4f8 when bits >= 32 at the arm), "invalid stored block lengths", and the length store
   into the copy loop or the end. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbCb6 IbPull6 IbMem6 IbA_Stored IbA_Stored2
  IbA_Stored3.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Section Tail.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis MEMCPY : memcpy_run6u.

  (* the arm's model facts beyond length / mode / hold / bits (SI's tail) *)
  Definition SA (b : ibst) : Prop :=
    0 <= ir_have (w_r (b_w b)) < 2 ^ 31 /\ 0 <= ir_put (w_r (b_w b)) /\ 0 <= ir_left (w_r (b_w b))
    /\ ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) = is_wsize (w_s (b_w b))
    /\ 0 < is_wsize (w_s (b_w b)) <= 32768 /\ is_wsize (w_s (b_w b)) <= bc_WN v
    /\ is_wsize (w_s (b_w b)) <= arr_len (is_window (w_s (b_w b)))
    /\ (forall j, 0 <= j < is_wsize (w_s (b_w b)) -> 0 <= arr_get (is_window (w_s (b_w b))) j < 256)
    /\ (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
                  0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256)
    /\ (forall j, 0 <= arr_get (arr_of_list (snd (b_i b))) j < 256) /\ zlength (snd (b_i b)) < 2 ^ 31
    /\ 0 <= ZArmsGen.ibo_total (b_o b) <= DslZlib.IB_OUT_MAX
    /\ 0 <= ZArmsGen.ibo_calls (b_o b) <= ZArmsGen.ibo_total (b_o b)
    /\ 0 <= ZArmsGen.ibo_h (b_o b) < 2 ^ 64.

  Lemma land16 : forall h, Z.land h 65535 = h mod 2 ^ 16.
  Proof. intros h. change 65535 with (Z.ones 16). apply Z.land_ones. lia. Qed.

  (** from the length store (0x40c): length = 0 (the end), or the copy loop *)
  Lemma sto_from_L : forall (bx : ibst) (w2 : iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v (bset_w bx w2) I M -> IBFIX v R -> IBVARS v w2 R -> 0 <= ir_hold (w_r w2) < 2 ^ 64 ->
    is_mode (w_s w2) = STORED -> SA (bset_w bx w2) ->
    exists R' M' pc', msteps s6u_segs (mkst R (zw sto_L) M s6u_rom) (mkst R' (zw pc') M' s6u_rom)
      /\ ib_arm_post v (sto_fin (bwhile 65537 sto_cond sto_body (bset_w bx (sto_okw w2)))) M R' M' pc'.
  Proof.
    intros bx w2 I R M HM HF HV Hh Hm HA.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    clear Cret DfZ DfC DfW DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW CC CW.
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr _ _ MmS _ _].
    destruct Mfr as (_ & _ & _ & _ & _ & _ & F40 & _).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4). pose proof HV as (V8 & V24 & V10 & V27 & V19).
    unfold IB_FRAME in *.
    destruct HA as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
    cbn [b_w bset_w b_i b_o] in A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14.
    set (h := ir_hold (w_r w2)) in *.
    pose proof (Z.mod_pos_bound h (2 ^ 16) ltac:(lia)) as Hm16.
    destruct (Z.eq_dec (h mod 2 ^ 16) 0) as [Hz|Hnz].
    - (* length 0: mode = TYPE, to the dispatch *)
      destruct (sto_len0 M R (bc_sp v - 256) (bc_S v) h F2 F26 V8 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity)
                  ltac:(lia) CS3 Hh Hz ltac:(clear - DfS CS1 CS2; lia) F40 MmS)
        as (R' & MS & R'_8 & R'_24 & R'_11 & R'_27 & FR').
      rewrite (bwhile_done 65537 (bset_w bx (sto_okw w2))) by (cbn [b_w bset_w sto_okw w_s wset_r wset_s iset_length is_length];
                                                             fold h; rewrite land16; exact Hz).
      set (Ma := wbytes M (zw (bc_S v + 108)) (Z_to_le_bytes 4 (h mod 2 ^ 16))).
      pose proof (ibmem_sfree v C (bset_w bx w2) I M (bc_S v + 108) (Z_to_le_bytes 4 (h mod 2 ^ 16)) HM
                    ltac:(rewrite length_Z_to_le_bytes; right; left; lia)) as HMa. fold Ma in HMa.
      pose proof HMa as HMa'. destruct HMa' as [_ _ MaL _ _ _ _ _ _ _ _ _ MaZ _ _ _ _ _ _ _].
      destruct MaZ as (MaZm & _). cbn [b_w bset_w] in MaL, MaZm.
      set (Wf := wset_s (sto_okw w2) (iset_mode (w_s (sto_okw w2)) TYPE)).
      assert (HMf : IBMEM v (bset_w (bset_w bx w2) Wf) I (wbytes Ma (zw (bc_S v + 8)) (Z_to_le_bytes 4 TYPE))).
      { apply (ibmem_upd v C (bset_w bx w2) I Ma); [exact HMa | | intros x Hx; apply wbytes_grows, Hx
          | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | | | | | repeat split].
        - unfold ib_updF. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
          rewrite length_Z_to_le_bytes. intros x Hx. cbn [in_franges]. lia.
        - unfold Wf. cbn [w_s wset_s iset_mode is_mode]. apply cell_write_same; lia.
        - unfold Wf, sto_okw. cbn [w_s wset_s wset_r iset_mode iset_length is_last].
          apply cell_write_other; [exact MaL | ..]; rewrite ?length_Z_to_le_bytes; lia.
        - unfold Wf, sto_okw. cbn [w_c wset_s wset_r].
          apply cell_write_other; [exact MaZm | ..]; rewrite ?length_Z_to_le_bytes; clear - CZ CS1 CS2 DZS; lia.
        - unfold Wf. cbn [w_s wset_s iset_mode is_mode]. intros H. unfold TYPE, LEN in H. discriminate H. }
      exists R', (wbytes Ma (zw (bc_S v + 8)) (Z_to_le_bytes 4 TYPE)), pcb_disp.
      split; [exact MS|].
      unfold ib_arm_post, sto_fin. cbn [b_w bset_w].
      split; [subst Ma; eapply ib_mframe_trans; [| apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia];
              apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia|].
      split; [reflexivity|]. split; [exists I; exact HMf|].
      split; [unfold IBFIX; rewrite !FR' by reflexivity; exact HF|].
      split.
      { unfold IBVARS, sto_okw. cbv zeta.
        cbn [w_s w_r wset_s wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_put ir_left].
        split; [exact R'_8|]. split; [exact R'_24|]. rewrite R'_27. rewrite !FR' by reflexivity.
        split; [exact V10|]. split; [exact V27| exact V19]. }
      cbn [w_s wset_s iset_mode is_mode]. exact R'_11.
    - (* length <> 0: the copy loop *)
      destruct (sto_len M R (bc_S v) h F26 V8 ltac:(lia) CS3 Hh Hnz MmS) as (R1 & MS1 & R1_8 & FR1).
      set (M1 := wbytes M (zw (bc_S v + 108)) (Z_to_le_bytes 4 (h mod 2 ^ 16))).
      pose proof (ibmem_sfree v C (bset_w bx w2) I M (bc_S v + 108) (Z_to_le_bytes 4 (h mod 2 ^ 16)) HM
                    ltac:(rewrite length_Z_to_le_bytes; right; left; lia)) as HM1. fold M1 in HM1.
      pose proof (ibmem_same v (bset_w bx w2) I M1 (sto_okw w2) HM1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(repeat split)) as HM2.
      cbn [bset_w] in HM2.
      assert (EL : is_length (w_s (sto_okw w2)) = h mod 2 ^ 16)
        by (unfold sto_okw; cbn [w_s wset_r wset_s iset_length is_length]; fold h; apply land16).
      destruct (sto_loop v C MEMCPY (Z.to_nat (h mod 2 ^ 16)) 65537 (bset_w bx (sto_okw w2)) I R1 M1 HM2
                  ltac:(unfold IBFIX; rewrite !FR1 by reflexivity; exact HF)
                  ltac:(cbn [b_w bset_w]; rewrite EL; exact R1_8)
                  ltac:(rewrite FR1 by reflexivity; exact V10)
                  ltac:(rewrite FR1 by reflexivity; exact V27)
                  ltac:(rewrite FR1 by reflexivity; exact V19)
                  ltac:(cbn [b_w bset_w]; rewrite EL; apply cell_write_same; lia)
                  ltac:(unfold SI; cbn [b_w bset_w b_i b_o]; rewrite EL;
                        unfold sto_okw; cbn [w_s w_c w_r wset_s wset_r iset_length irset_bits irset_hold is_mode ir_hold
                                             ir_bits ir_have ir_put ir_left is_wsize is_window ir_next];
                        split; [lia|]; split; [exact Hm|]; split; [reflexivity|]; split; [reflexivity|];
                        split; [exact A1|]; split; [exact A2|]; split; [exact A3|]; split; [exact A4|];
                        split; [exact A5|]; split; [exact A6|]; split; [exact A7|]; split; [exact A8|];
                        split; [exact A9|]; split; [exact A10|]; split; [exact A11|]; split; [exact A12|];
                        split; [exact A13| exact A14])
                  ltac:(cbn [b_w bset_w]; rewrite EL; lia) ltac:(lia))
        as (R' & M' & pc' & MS' & POST).
      exists R', M', pc'. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS')|].
      unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST). split; [|exact POST].
      eapply ib_mframe_trans; [| exact MF']. subst M1. apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia.
  Qed.

  (** the length check, from either of its two copies (pc0 = 0x3f8 after the loop, 0x4f8 when bits >= 32) *)
  Lemma sto_from_chk : forall pc0 : Z,
    (forall (M : word -> option byte) (R : bvmap 5 word) (FR hold : Z),
       getr R 2 = zw FR -> getr R 8 = zw hold -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= hold < 2 ^ 64 ->
       Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) = 65535 -> cell s6u_segs M (FR + 48) 8 65535 ->
       exists R', msteps s6u_segs (mkst R (zw pc0) M s6u_rom) (mkst R' (zw sto_L) M s6u_rom)
         /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q)) ->
    (forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP hold : Z),
       getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
       0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 -> 0 <= hold < 2 ^ 64 ->
       Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) <> 65535 ->
       (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
       (S + 16 <= FR \/ FR + 256 <= S) ->
       cell s6u_segs M (FR + 48) 8 65535 -> cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
       (forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None) ->
       (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
       exists R', msteps s6u_segs (mkst R (zw pc0) M s6u_rom)
                     (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_3))
                                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
         /\ getr R' 11 = zw BAD /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q)) ->
    forall (bx : ibst) (w2 : iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v (bset_w bx w2) I M -> IBFIX v R -> IBVARS v w2 R -> 0 <= ir_hold (w_r w2) < 2 ^ 64 ->
    is_mode (w_s w2) = STORED -> SA (bset_w bx w2) ->
    exists R' M' pc', msteps s6u_segs (mkst R (zw pc0) M s6u_rom) (mkst R' (zw pc') M' s6u_rom)
      /\ ib_arm_post v (if Z.land (ir_hold (w_r w2)) 65535 =? Z.lxor (Z.shiftr (ir_hold (w_r w2)) 16) 65535
                        then sto_fin (bwhile 65537 sto_cond sto_body (bset_w bx (sto_okw w2)))
                        else BOk bool true (bset_w bx (sto_badw w2))) M R' M' pc'.
  Proof.
    intros pc0 CHK_OK CHK_BAD bx w2 I R M HM HF HV Hh Hm HA.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3). destruct CZ as (CZ1 & CZ2 & CZ3).
    clear Cret DfC DfW DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW CC CW.
    pose proof HM as HM'.
    destruct HM' as [_ _ Mlast _ _ _ _ _ _ _ _ _ Mzs _ Mfr _ MmZ MmS _ _].
    destruct Mzs as (Zm & _). destruct Mfr as (_ & _ & _ & _ & F72 & F64 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F48 & _).
    cbn [b_w bset_w] in Mlast, Zm.
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4). pose proof HV as (V8 & V24 & V10 & V27 & V19).
    unfold IB_FRAME in *.
    destruct (Z.eqb_spec (Z.land (ir_hold (w_r w2)) 65535) (Z.lxor (Z.shiftr (ir_hold (w_r w2)) 16) 65535)) as [Eok|Ebad].
    - (* passed: the length store *)
      destruct (CHK_OK M R (bc_sp v - 256) (ir_hold (w_r w2)) F2 V8 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity)
                  Hh (proj1 (chk_iff (ir_hold (w_r w2)) ltac:(lia)) Eok) F48) as (R1 & MS1 & FR1).
      destruct (sto_from_L bx w2 I R1 M HM ltac:(unfold IBFIX; rewrite !FR1 by reflexivity; exact HF)
                  ltac:(unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV) Hh Hm HA)
        as (R' & M' & pc' & MS' & POST).
      exists R', M', pc'. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS')| exact POST].
    - (* "invalid stored block lengths", mode = BAD *)
      assert (Hc : Z.lxor (ir_hold (w_r w2) / 2 ^ 16) (ir_hold (w_r w2) mod 2 ^ 16) <> 65535)
        by (intros E; apply Ebad, (proj2 (chk_iff (ir_hold (w_r w2)) ltac:(lia)) E)).
      destruct (CHK_BAD M R (bc_sp v - 256) (bc_S v) (bc_ZP v) (ir_hold (w_r w2)) F2 F26 V8 ltac:(lia)
                  ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 ltac:(lia) CZ3 Hh Hc
                  ltac:(clear - DfZ CZ1 CZ2; lia) ltac:(clear - DZS CS1 CS2 CZ1 CZ2; lia) ltac:(clear - DfS CS1 CS2; lia)
                  F48 F72 F64 ltac:(intros x Hx; apply MmS; lia) ltac:(intros x Hx; apply MmZ; lia))
        as (R1 & MS1 & R1_11 & FR1).
      set (M1 := wbytes (wbytes M (zw (bc_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_3)) (zw (bc_S v + 8))
                        (Z_to_le_bytes 4 BAD)).
      assert (HM1 : IBMEM v (bset_w (bset_w bx w2) (sto_badw w2)) I M1).
      { apply (ibmem_upd v C (bset_w bx w2) I M); [exact HM | | intros x Hx; subst M1; apply wbytes_grows, wbytes_grows, Hx
          | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | | | | | repeat split].
        - unfold ib_updF. subst M1.
          apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia |
                                   rewrite length_Z_to_le_bytes; intros x Hx; cbn [in_franges]; lia].
          apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |
                                   rewrite length_Z_to_le_bytes; intros x Hx; cbn [in_franges]; lia].
        - unfold sto_badw. cbn [w_s wset_s wset_c iset_mode is_mode]. subst M1. apply cell_write_same; lia.
        - unfold sto_badw. cbn [w_s wset_s wset_c iset_mode is_last]. subst M1.
          apply cell_write_other; [apply cell_write_other; [exact Mlast | ..] | ..];
            rewrite ?length_Z_to_le_bytes; clear - CZ1 CZ2 CS1 CS2 DZS; lia.
        - replace (ib_msg_addr (ic_msg (w_c (sto_badw w2)))) with AddrU.a_inflateBack_3 by reflexivity. subst M1.
          apply cell_write_other; [apply cell_write_same; lia | ..];
            rewrite ?length_Z_to_le_bytes; clear - CZ1 CZ2 CS1 CS2 DZS; lia.
        - unfold sto_badw. cbn [w_s wset_s wset_c iset_mode is_mode]. intros H. unfold BAD, LEN in H. discriminate H. }
      exists R1, M1, pcb_disp. split; [exact MS1|].
      replace (Z.land (ir_hold (w_r w2)) 65535 =? Z.lxor (Z.shiftr (ir_hold (w_r w2)) 16) 65535) with false
        by (symmetry; apply Z.eqb_neq; exact Ebad).
      unfold ib_arm_post. cbn [b_w bset_w].
      split; [subst M1; eapply ib_mframe_trans; [| apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia];
              apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia|].
      split; [reflexivity|]. split; [exists I; exact HM1|].
      split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS, sto_badw; cbv zeta; cbn [w_r wset_s wset_c]; rewrite !FR1 by reflexivity; exact HV|].
      unfold sto_badw. cbn [w_s wset_s wset_c iset_mode is_mode]. exact R1_11.
  Qed.
End Tail.
End FXG.
