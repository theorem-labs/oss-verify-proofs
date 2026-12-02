(* unit-d (ZIB_P DIST,           ): the P twin of           's                on the plain dsl build: the two "invalid"
   exits of LEN's distance part and the check, over g-residue's J6BP relation: an invalid distance code (from
   IbA_Dist3p.dd_T, a0 = 64, IBFIXL: dd_bad sets s8 = 24 again), and the "too far back" check (from IbA_Dist4p.dt_C,
   s0 = offset, IBFIX) to MATCH's head (IbA_DistSp.dist_M) or to "invalid distance too far back". The dispatch sees
   a0 = mode, as ib_arm_post's BOk asks. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbMem6p IbA_DistSp IbA_Dist0p IbA_Dist3p
  IbA_Dist4p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Bad.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Local Ltac agr :=
    unfold ib_updF;
    repeat (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; lia
                                      | rewrite ?length_Z_to_le_bytes; intros ?x ?Hx; cbn [in_franges]; lia]);
    apply agree_out_refl.
  Local Ltac cwo H :=
    repeat lazymatch goal with
    | |- cell _ (wbytes _ (zw ?a) _) ?a _ _ => apply cell_write_same; lia
    | |- cell _ (wbytes _ (zw _) _) _ _ _ => apply cell_write_other; [| rewrite ?length_Z_to_le_bytes; lia ..]
    | |- _ => exact H
    end.

  (* a BAD exit at the dispatch: the post LEN's arm needs for back_step's BOk (ib_arm_post: a0 = mode) *)
  Definition ds_bad_post (b : ibst) (w4 : iw) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    ib_mframe v M M1 /\ (exists I0', IBMEM v (bset_w b w4) I0' M1) /\ IBFIX v R1 /\ IBVARS v w4 R1
    /\ getr R1 10 = zw (is_mode (w_s w4)).

  (* the msg + mode = BAD stores keep IBMEM *)
  Lemma ibmem_badw : forall (b : ibst) (I0 : Z) (M : word -> option byte) (m a : Z),
    IBMEM v b I0 M -> ib_msg_addr m = a ->
    IBMEM v (bset_w b (dt_badw m (b_w b))) I0
      (wbytes (wbytes M (zw (bc_ZP v + 48)) (Z_to_le_bytes 8 a)) (zw (bc_S v + 8)) (Z_to_le_bytes 4 BAD)).
  Proof.
    intros b I0 M m a HM Ea.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sb].
    destruct CS as (CS1 & CS2 & CS3). destruct CZ as (CZ1 & CZ2 & CZ3).
    clear Cret Csp CC CW DfZ DfS DfC DfW DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW Sb.
    pose proof HM as HM'.
    destruct HM' as [_ Mmode Mlast _ _ _ _ _ _ _ _ _ Mzs _ _ _ _ _ _ _ _]. destruct Mzs as (Zm & Zs).
    eapply (ibmem_upd v C _ I0 M _ _ HM); [agr | intros x Hx; apply wbytes_grows, wbytes_grows; exact Hx
      | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | | | | | repeat split].
    - cbn [dt_badw wset_s wset_c w_s iset_mode is_mode]. cwo Mmode.
    - cbn [dt_badw wset_s wset_c w_s iset_mode is_last]. cwo Mlast.
    - cbn [dt_badw wset_s wset_c w_c icset_msg ic_msg]. rewrite Ea. cwo Zm.
    - cbn [dt_badw wset_s wset_c w_s iset_mode is_mode]. intros H. unfold BAD, LEN in H. discriminate H.
  Qed.

  (** an invalid distance code: from dd_T to the dispatch *)
  Lemma ds_bad : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS v (b_w b) R -> getr R 10 = zw 64 ->
    exists R1 M1, msteps DPImg.psegs (mkst R (zw dd_T) M s6p_rom) (mkst R1 (zw pcb_disp) M1 s6p_rom)
      /\ ds_bad_post b (dt_badw MSG_invalid_distance_code (b_w b)) M R1 M1.
  Proof.
    intros b I0 R M HM HFL HV G10.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3). destruct CZ as (CZ1 & CZ2 & CZ3).
    clear Cret CC CW DfC DfW DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW Sb.
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr _ MmZ MmS _ _ _].
    destruct Mfr as (_ & _ & _ & _ & F96 & _).
    pose proof HFL as (F2 & F26 & F22 & F9 & F23 & F3 & F4).
    unfold IB_FRAME in *.
    destruct (dd_bad M R (bc_sp v - 240) (bc_S v) (bc_ZP v) F2 F26 F9 G10 ltac:(lia)
                ltac:(rewrite Zminus_mod, Csp3; reflexivity) CS1 CS2 CS3 ltac:(lia) CZ3
                ltac:(clear - DfZ; lia) ltac:(clear - DZS; lia) ltac:(clear - DfS; lia) F96
                ltac:(intros x Hx; apply MmS; lia) ltac:(intros x Hx; apply MmZ; lia))
      as (R2 & MS & R2_10 & FR2).
    exists R2, (wbytes (wbytes M (zw (bc_ZP v + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_11)) (zw (bc_S v + 8))
                       (Z_to_le_bytes 4 BAD)).
    split; [exact MS|].
    split; [apply (ib_mframe_trans v M (wbytes M (zw (bc_ZP v + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_11)));
            apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
    split; [exists I0; apply ibmem_badw; [exact HM | reflexivity]|].
    (* zlib 1.4 (                 ): no `s8 := 24` on this path; IBFIX is IBFIXL's eight facts (IbCtx6p.IBFIXL_8) *)
    split; [apply (IBFIXL_8 v R2); unfold IBFIXL; rewrite !FR2 by reflexivity; exact HFL|].
    split; [unfold IBVARS; cbv zeta; cbn [dt_badw wset_s wset_c w_r]; rewrite !FR2 by reflexivity; exact HV|].
    rewrite R2_10. reflexivity.
  Qed.

  (** the check: from dt_C to MATCH's head, or to "invalid distance too far back" *)
  Lemma ds_check : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> getr R 8 = zw (is_offset (w_s (b_w b))) ->
    0 <= is_wsize (w_s (b_w b)) < 2 ^ 31 -> 0 <= is_whave (w_s (b_w b)) < 2 ^ 31 ->
    0 <= ir_left (w_r (b_w b)) <= is_wsize (w_s (b_w b)) -> 0 <= is_offset (w_s (b_w b)) < 2 ^ 31 ->
    (dist_check (b_w b) = ARun true (b_w b)
     /\ exists R1, msteps DPImg.psegs (mkst R (zw dt_C) M s6p_rom) (mkst R1 (zw dist_M) M s6p_rom)
          /\ IBFIX v R1 /\ IBVARS v (b_w b) R1 /\ getr R1 8 = zw (is_offset (w_s (b_w b)))
          /\ (forall q, reg_in q [10; 11]%bv = false -> getr R1 q = getr R q)
          /\ is_offset (w_s (b_w b)) <= is_wsize (w_s (b_w b))
                                       - (if is_whave (w_s (b_w b)) <? is_wsize (w_s (b_w b))
                                          then ir_left (w_r (b_w b)) else 0))
    \/ (dist_check (b_w b) = ARun false (dt_badw MSG_invalid_distance_too_far_back (b_w b))
        /\ exists R1 M1, msteps DPImg.psegs (mkst R (zw dt_C) M s6p_rom) (mkst R1 (zw pcb_disp) M1 s6p_rom)
             /\ ds_bad_post b (dt_badw MSG_invalid_distance_too_far_back (b_w b)) M R1 M1).
  Proof.
    intros b I0 R M HM HF HV G8 Hws Hwh Hl Hoff.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3). destruct CZ as (CZ1 & CZ2 & CZ3).
    clear Cret CC CW DfC DfW DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW Sb.
    pose proof HM as HM'.
    destruct HM' as [_ _ _ Mws Mwh _ _ _ _ _ _ _ _ _ Mfr _ MmZ MmS _ _ _].
    destruct Mfr as (_ & _ & _ & _ & F96 & _).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    unfold IB_FRAME in *.
    destruct (Z_le_gt_dec (is_offset (w_s (b_w b)))
                          (is_wsize (w_s (b_w b)) - (if is_whave (w_s (b_w b)) <? is_wsize (w_s (b_w b))
                                                     then ir_left (w_r (b_w b)) else 0))) as [Ok|Bd].
    - left. split; [apply check_ok; exact Ok|].
      destruct (dt_ok M R (bc_S v) (is_wsize (w_s (b_w b))) (is_whave (w_s (b_w b))) (ir_left (w_r (b_w b)))
                  (is_offset (w_s (b_w b))) F26 V19 G8 CS1 CS2 CS3 Hws Hwh Hl Hoff Ok Mws Mwh)
        as (R1 & MS & FR1).
      exists R1. split; [exact MS|].
      split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV|].
      split; [rewrite FR1 by reflexivity; exact G8|]. split; [exact FR1 | exact Ok].
    - right. split; [apply check_bad; lia|].
      destruct (dt_bad M R (bc_sp v - 240) (bc_S v) (bc_ZP v) (is_wsize (w_s (b_w b))) (is_whave (w_s (b_w b)))
                  (ir_left (w_r (b_w b))) (is_offset (w_s (b_w b))) F2 F26 F9 V19 G8 ltac:(lia)
                  ltac:(rewrite Zminus_mod, Csp3; reflexivity) CS1 CS2 CS3 ltac:(lia) CZ3 Hws Hwh Hl Hoff ltac:(lia)
                  ltac:(clear - DfZ; lia) ltac:(clear - DZS; lia) ltac:(clear - DfS; lia) Mws Mwh F96
                  ltac:(intros x Hx; apply MmS; lia) ltac:(intros x Hx; apply MmZ; lia))
        as (R2 & MS & R2_10 & FR2).
      exists R2, (wbytes (wbytes M (zw (bc_ZP v + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_12)) (zw (bc_S v + 8))
                         (Z_to_le_bytes 4 BAD)).
      split; [exact MS|].
      split; [apply (ib_mframe_trans v M (wbytes M (zw (bc_ZP v + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_12)));
              apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
      split; [exists I0; apply ibmem_badw; [exact HM | reflexivity]|].
      split; [unfold IBFIX; rewrite !FR2 by reflexivity; exact HF|].
      split; [unfold IBVARS; cbv zeta; cbn [dt_badw wset_s wset_c w_r]; rewrite !FR2 by reflexivity; exact HV|].
      rewrite R2_10. reflexivity.
  Qed.
End Bad.
End FXG.
