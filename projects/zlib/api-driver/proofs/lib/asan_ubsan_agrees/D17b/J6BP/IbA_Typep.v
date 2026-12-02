(* ZIB_P, arm group Stored + Type + Done (g-residue): the TYPE arm on the plain image over the J6BP relation, the P twin
   of J6B/IbA_Type's compositions (       ): last <> 0 (type_arm_last); bits >= 3 at entry, through switch B
   (type_arm_A); one byte from next, then switch A (type_arm_B); in() first, answering nothing (type_arm_C0, through
   IbIn6p.ib_in_null_at) or serving bytes (type_arm_C); and type_arm, every case. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require SymExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbIn6p IbA_Type1p IbA_Type2p IbA_Type3p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** ** last <> 0 *)
Section ArmTypeLast.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Local Ltac cwS H := try unfold IB_FRAME in *; apply cell_write_other; [exact H| ..]; rewrite ?length_Z_to_le_bytes; lia.

  Lemma type_arm_last : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = TYPE -> 0 < is_last (w_s (b_w b)) < 2 ^ 31 ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ 64 -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    exists R' M', msteps DPImg.psegs (mkst R (zw (pcb_arm TYPE)) M s6p_rom) (mkst R' (zw pcb_disp) M' s6p_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_disp.
  Proof.
    intros b I0 R M HM HF HV Hm Hl Hh Hb.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                   NI DNf DNZ DNS DNC DNW].
    clear DfZ DfC DfW DZC DZW DCW DIf DIZ DIC DIW OZ OC OW DNf DNZ DNC DNW.
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). destruct HV as (V18 & V21 & V20 & V27 & V19).
    pose proof Mfr as Mfr'. destruct Mfr' as (Fsv & F120 & F72 & F80 & F96 & _).
    unfold IB_FRAME in *.
    destruct (type_last_regs M R (bc_sp v - 240) (bc_S v) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                (is_last (w_s (b_w b))) F2 F26 V18 V21 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity)
                ltac:(lia) CS3 Hh Hb Hl Mlast F96 ltac:(intros x Hx; apply MmS; lia))
      as (R' & MS & R18 & R21 & R10 & FRm).
    exists R', (wbytes M (zw (bc_S v + 8)) (Z_to_le_bytes 4 DONE)). split; [exact MS|].
    rewrite (back_step_type_last b Hm ltac:(lia)).
    assert (L7 : Z.land (ir_bits (w_r (b_w b))) 7 = ir_bits (w_r (b_w b)) mod 2 ^ 3)
      by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
    assert (L7r : 0 <= Z.land (ir_bits (w_r (b_w b))) 7 <= ir_bits (w_r (b_w b)))
      by (rewrite L7; pose proof (Z.mod_pos_bound (ir_bits (w_r (b_w b))) (2 ^ 3) ltac:(lia));
          pose proof (Z.mod_le (ir_bits (w_r (b_w b))) (2 ^ 3) ltac:(lia) ltac:(lia)); lia).
    unfold ib_arm_post. cbn [b_w bset_w].
    split.
    { split; [intros x Hx; apply wbytes_grows, Hx|].
      intros x Hx1 Hx2 Hx3 Hx4 Hx5. apply wbytes_inside; rewrite ?length_Z_to_le_bytes; lia. }
    split; [reflexivity|].
    split.
    { exists I0. constructor; cbn [b_w bset_w w_s w_r w_c wset_s wset_r iset_mode is_mode is_last is_wsize is_whave is_window
                                  irset_bits irset_hold ir_next ir_have b_i b_o].
      - intros x Hx. unfold ROD6P_LO, ROD6P_HI in Hx.
        rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes; lia). apply Mrod. unfold ROD6P_LO, ROD6P_HI. exact Hx.
      - apply cell_write_same; lia.
      - cwS Mlast.
      - cwS Mws.
      - cwS Mwh.
      - cwS Mwin.
      - apply cells_write_other; [exact Mwc| ..]; rewrite ?length_Z_to_le_bytes; lia.
      - destruct Mrng as (Mr0 & [H0|Mr]); [intros j Hj; lia|].
        (*          (    , proof only): the lia on the facts it needs, the old lia as fallback (was 2.10u at load 226) *)
        apply cells_write_other; [exact Min| ..]; rewrite ?length_Z_to_le_bytes;
          first [ solve [clear - Mr Mr0 DNS DIS CS1 CS2 CS3 NI CI; lia] | lia ].
      - cwS Mnx.
      - exact Mrng.
      - destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
        split; [cwS Cinp|]. split; [cwS Cinn|]. split; [cwS Csrv|]. split; [cwS Ctot|]. split; [cwS Ccal|].
        split; [cwS Cstp| cwS Chh].
      - intros H. destruct (Minp H) as [Hl' Hc]. split; [exact Hl'|].
        apply cells_write_other; [exact Hc| ..]; rewrite ?length_Z_to_le_bytes; lia.
      - destruct Mzs as (Zm & Zs). split; [cwS Zm| cwS Zs].
      - intros H. unfold DONE, LEN in H. discriminate H.
      - apply (ibframe_agree v [(bc_S v + 8, 4)] M); [unfold IB_FRAME; lia | lia | | | exact Mfr].
        + apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite ?length_Z_to_le_bytes; lia |].
          rewrite length_Z_to_le_bytes. intros x Hx. cbn [in_franges]. lia.
        + intros a n Ha x Hx [Hin|[]]. unfold IB_FRAME in *.
          (*          (    , proof only): the lia on the facts it needs, the old lia as fallback (was 2.12u at load 226) *)
          first [ solve [clear - Ha Hx Hin DfS; lia] | lia ].
      - intros x Hx. apply wbytes_grows, MmF, Hx.
      - intros x Hx. apply wbytes_grows, MmZ, Hx.
      - intros x Hx. apply wbytes_grows, MmS, Hx.
      - intros x Hx. apply wbytes_grows, MmW, Hx.
      - intros x Hx. apply wbytes_grows, MmC, Hx.
      - apply (ibarrs_same v (w_s (b_w b))); [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |].
        arrs_w Marr. }
    split.
    { unfold IBFIX. rewrite !FRm by reflexivity.
      split; [exact F2|]. split; [exact F26|]. split; [exact F22|]. split; [exact F9|].
      split; [exact F23|]. split; [exact F24|]. split; [exact F3| exact F4]. }
    split.
    { unfold IBVARS. cbn [w_r wset_s wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_put ir_left].
      split; [exact R18|].
      split; [rewrite R21, wrap32_id by lia; reflexivity|].
      rewrite !FRm by reflexivity. split; [exact V20|]. split; [exact V27| exact V19]. }
    rewrite R10. reflexivity.
  Qed.
End ArmTypeLast.

(** ** The switch over the walk's relation, against back_type_am's header bits (back_type_am_hdr): from switch A
    (+0x450, after a pull; s0 = 0x4000) and from the arm's entry through switch B (bits >= 3 at entry) *)
Section TypeJoin.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Local Ltac mfw :=
    repeat (eapply ib_mframe_trans; [| apply ib_mframe_w]);
    [apply ib_mframe_refl | ..]; try unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia.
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

  (* the common end of each case: the four parts of the post from the walk's (MS,    ,    ,    , FRm) *)
  Local Ltac jfix FRm F2 F26 F22 F9 F23 F24 F3 F4 :=
    unfold IBFIX; try unfold IB_FRAME; rewrite !FRm by reflexivity;
    split; [exact F2|]; split; [exact F26|]; split; [exact F22|]; split; [exact F9|];
    split; [exact F23|]; split; [exact F24|]; split; [exact F3| exact F4].
  Local Ltac jvars FRm R18 R21 V20 V27 V19 Eh Eb Ehv Ept Elf :=
    unfold IBVARS; cbv zeta; rewrite Eh, Eb, Ehv, Ept, Elf;
    split; [exact R18|]; split; [exact R21|]; rewrite !FRm by reflexivity;
    split; [exact V20|]; split; [exact V27| exact V19].

  (* the IBMEM part for each mode, given the walk's memory *)
  Local Ltac jmem_plain HM Ec Es E Enx Ehv Mo La Ms Zm :=
    eapply (ibmem_upd v C); [exact HM | agr | intros ?x ?Hx; repeat apply wbytes_grows; assumption
      | exact Enx | exact Ehv | rewrite Ec, E; reflexivity | rewrite Es, E; reflexivity
      | rewrite Es, E; reflexivity | rewrite Es, E; reflexivity | | | | | rewrite Es, E; repeat split];
    [ rewrite Mo; cwo Mo | rewrite La; cwo La | rewrite Ms; cwo Zm
    | rewrite Mo; intros ?H; unfold STORED, TABLE, BAD, LEN in *; discriminate ].

  Lemma type_joinA : forall (b1 : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (w' : iw),
    (* zlib 1.4 (                 , STATEMENT EDIT): no `s0 = 0x4000` premise (IbA_Type2p: the 1.4 switch builds
       its constants inline); the frame's STORED cell is 32(sp) and there is no 5 * 2^32 + 9 cell *)
    IBMEM v b1 I0 M -> IBFIX v R -> IBVARS v (b_w b1) R ->
    3 <= ir_bits (w_r (b_w b1)) < 64 -> 0 <= ir_hold (w_r (b_w b1)) < 2 ^ 64 ->
    w_c w' = type_post_c ((ir_hold (w_r (b_w b1)) / 2) mod 4) (w_c (b_w b1)) ->
    w_s w' = type_post_s ((ir_hold (w_r (b_w b1)) / 2) mod 4)
                         (iset_last (w_s (b_w b1)) (ir_hold (w_r (b_w b1)) mod 2)) ->
    ir_hold (w_r w') = ir_hold (w_r (b_w b1)) / 8 -> ir_bits (w_r w') = ir_bits (w_r (b_w b1)) - 3 ->
    ir_next (w_r w') = ir_next (w_r (b_w b1)) -> ir_have (w_r w') = ir_have (w_r (b_w b1)) ->
    ir_put (w_r w') = ir_put (w_r (b_w b1)) -> ir_left (w_r w') = ir_left (w_r (b_w b1)) ->
    exists R' M', msteps DPImg.psegs (mkst R (zw sw_pc) M s6p_rom) (mkst R' (zw pcb_disp) M' s6p_rom)
      /\ ib_mframe v M M' /\ IBMEM v (bset_w b1 w') I0 M' /\ IBFIX v R' /\ IBVARS v w' R'
      /\ getr R' 10 = zw (is_mode (w_s w')).
  Proof.
    intros b1 I0 R M w' HM HF HV Hb Hh Ec Es Eh Eb Enx Ehv Ept Elf.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW].
    clear Cret DfC DfW DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW CC CW.
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    pose proof HM as HM'.
    destruct HM' as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    clear Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mtab MmF MmW MmC.
    destruct HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). destruct HV as (V18 & V21 & V20 & V27 & V19).
    destruct Mfr as (Gsv & G120 & G72 & G80 & G96 & G64 & G112 & G56 & G32 & G48 & G8 & G40 & G24 & G16 & G88 & G104).
    unfold IB_FRAME in *.
    destruct Mzs as (Zm & Zs).
    set (h := ir_hold (w_r (b_w b1))) in *. set (bits := ir_bits (w_r (b_w b1))) in *.
    assert (Ht : 0 <= (h / 2) mod 4 < 4) by (apply Z.mod_pos_bound; lia).
    assert (Hc : (h / 2) mod 4 = 0 \/ (h / 2) mod 4 = 1 \/ (h / 2) mod 4 = 2 \/ (h / 2) mod 4 = 3) by lia.
    destruct Hc as [E|[E|[E|E]]].
    - destruct (type_swA_stored M R (bc_sp v - 240) (bc_S v) h bits F2 F26 V18 V21 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 Hh Hb
                  ltac:(lia) ltac:(intros x Hx; apply MmS; lia) E G24) as (R' & MS & R18 & R21 & R10 & FRm).
      assert (Mo : is_mode (w_s w') = STORED) by (rewrite Es, E; reflexivity).
      assert (La : is_last (w_s w') = h mod 2) by (rewrite Es, E; reflexivity).
      assert (Ms : ic_msg (w_c w') = ic_msg (w_c (b_w b1))) by (rewrite Ec, E; reflexivity).
      eexists R', _. split; [exact MS|]. split; [mfw|].
      split; [jmem_plain HM Ec Es E Enx Ehv Mo La Ms Zm|].
      split; [jfix FRm F2 F26 F22 F9 F23 F24 F3 F4|]. split; [jvars FRm R18 R21 V20 V27 V19 Eh Eb Ehv Ept Elf|].
      rewrite Mo. exact R10.
    - destruct (type_swA_fixed M R (bc_sp v - 240) (bc_S v) h bits F2 F26 V18 V21 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 Hh Hb
                  ltac:(lia) ltac:(intros x Hx; apply MmS; lia) E G24 ltac:(intros x Hx; apply MmS; lia))
        as (R' & MS & R18 & R21 & R10 & FRm).
      assert (Mo : is_mode (w_s w') = LEN) by (rewrite Es, E; reflexivity).
      assert (La : is_last (w_s w') = h mod 2) by (rewrite Es, E; reflexivity).
      assert (Ms : ic_msg (w_c w') = ic_msg (w_c (b_w b1))) by (rewrite Ec, E; reflexivity).
      assert (Lc : ib_codeptr v (is_lencode (w_s w')) = AddrP.d_infback__fixedtables__lenfix)
        by (rewrite Es, E; reflexivity).
      assert (Dc : ib_codeptr v (is_distcode (w_s w')) = AddrP.d_infback__fixedtables__distfix)
        by (rewrite Es, E; reflexivity).
      assert (Lb : is_lenbits (w_s w') = 9) by (rewrite Es, E; reflexivity).
      assert (Db : is_distbits (w_s w') = 5) by (rewrite Es, E; reflexivity).
      assert (Lcd : is_lencode (w_s w') = CLenfix) by (rewrite Es, E; reflexivity).
      eexists R', _. split; [exact MS|]. split; [mfw|].
      split.
      { eapply (ibmem_upd v C); [exact HM | agr | intros x Hx; repeat apply wbytes_grows; exact Hx
        | exact Enx | exact Ehv | rewrite Ec, E; reflexivity | rewrite Es, E; reflexivity
        | rewrite Es, E; reflexivity | rewrite Es, E; reflexivity | | | | | rewrite Es, E; repeat split].
        - rewrite Mo. cwo Mo.
        - rewrite La. cwo La.
        - rewrite Ms. cwo Zm.
        - intros _. rewrite Lc, Dc, Lb, Db. rewrite (ib_wbytes_sd_split _ (bc_S v + 136)).
          replace (bc_S v + 136 + 4) with (bc_S v + 140) by lia.
          rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SymExec.Z_to_le_bytes_mod 4 (5 * 2 ^ 32 + 9)).
          change ((5 * 2 ^ 32 + 9) mod 2 ^ (8 * Z.of_nat 4)) with 9.
          change (Z.shiftr (5 * 2 ^ 32 + 9) 32) with 5.
          split; [cwo Lb|]. split; [cwo Lb|]. split; [cwo Lb|]. split; [cwo Lb|].
          intros o Ho. rewrite Lcd in Ho. discriminate Ho. }
      split; [jfix FRm F2 F26 F22 F9 F23 F24 F3 F4|]. split; [jvars FRm R18 R21 V20 V27 V19 Eh Eb Ehv Ept Elf|].
      rewrite Mo. exact R10.
    - destruct (type_swA_table M R (bc_sp v - 240) (bc_S v) h bits F2 F26 V18 V21 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 Hh Hb
                  ltac:(lia) ltac:(intros x Hx; apply MmS; lia) E) as (R' & MS & R18 & R21 & R10 & FRm).
      assert (Mo : is_mode (w_s w') = TABLE) by (rewrite Es, E; reflexivity).
      assert (La : is_last (w_s w') = h mod 2) by (rewrite Es, E; reflexivity).
      assert (Ms : ic_msg (w_c w') = ic_msg (w_c (b_w b1))) by (rewrite Ec, E; reflexivity).
      eexists R', _. split; [exact MS|]. split; [mfw|].
      split; [jmem_plain HM Ec Es E Enx Ehv Mo La Ms Zm|].
      split; [jfix FRm F2 F26 F22 F9 F23 F24 F3 F4|]. split; [jvars FRm R18 R21 V20 V27 V19 Eh Eb Ehv Ept Elf|].
      rewrite Mo. exact R10.
    - destruct (type_swA_bad M R (bc_sp v - 240) (bc_S v) (bc_ZP v) h bits F2 F26 V18 V21 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3
                  Hh Hb ltac:(lia) ltac:(intros x Hx; apply MmS; lia) E F9 ltac:(lia) CZ3 ltac:(lia) ltac:(lia) G96
                  ltac:(intros x Hx; apply MmZ; lia)) as (R' & MS & R18 & R21 & R10 & FRm).
      assert (Mo : is_mode (w_s w') = BAD) by (rewrite Es, E; reflexivity).
      assert (La : is_last (w_s w') = h mod 2) by (rewrite Es, E; reflexivity).
      assert (Ms : ib_msg_addr (ic_msg (w_c w')) = AddrP.a_inflateBack_5) by (rewrite Ec, E; reflexivity).
      eexists R', _. split; [exact MS|]. split; [mfw|].
      split.
      { eapply (ibmem_upd v C); [exact HM | agr | intros x Hx; repeat apply wbytes_grows; exact Hx
        | exact Enx | exact Ehv | rewrite Ec, E; reflexivity | rewrite Es, E; reflexivity
        | rewrite Es, E; reflexivity | rewrite Es, E; reflexivity | | | | | rewrite Es, E; repeat split].
        - rewrite Mo. cwo Mo.
        - rewrite La. cwo La.
        - rewrite Ms. cwo Ms.
        - rewrite Mo. intros H. unfold BAD, LEN in H. discriminate H. }
      split; [jfix FRm F2 F26 F22 F9 F23 F24 F3 F4|]. split; [jvars FRm R18 R21 V20 V27 V19 Eh Eb Ehv Ept Elf|].
      rewrite Mo. exact R10.
  Qed.

  (** last = 0, bits >= 3 at entry: switch B, no input needed *)
  Lemma type_arm_A : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = TYPE -> is_last (w_s (b_w b)) = 0 ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ 64 -> 3 <= ir_bits (w_r (b_w b)) < 64 ->
    exists R' M', msteps DPImg.psegs (mkst R (zw (pcb_arm TYPE)) M s6p_rom) (mkst R' (zw pcb_disp) M' s6p_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_disp.
  Proof.
    intros b I0 R M HM HF HV Hm Hl Hh Hb.
    destruct (back_type_am_hdr (b_w b) (b_w b) Hl (needbits3_noop (b_w b) ltac:(lia)) ltac:(lia) Hh)
      as (w' & AM & Ec & Es & Eh & Eb & Enx & Ehv & Ept & Elf).
    rewrite (back_step_type_run b w' Hm AM).
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW].
    clear Cret DfC DfW DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW CC CW.
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    pose proof HM as HM'.
    destruct HM' as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    clear Mrod Mmode Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mtab MmF MmW MmC.
    rewrite Hl in Mlast.
    destruct HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). destruct HV as (V18 & V21 & V20 & V27 & V19).
    destruct Mfr as (Gsv & G120 & G72 & G80 & G96 & G64 & G112 & G56 & G32 & G48 & G8 & G40 & G24 & G16 & G88 & G104).
    unfold IB_FRAME in *.
    destruct Mzs as (Zm & Zs).
    unfold ib_arm_post. cbn [b_w bset_w].
    set (h := ir_hold (w_r (b_w b))) in *. set (bits := ir_bits (w_r (b_w b))) in *.
    assert (Ht : 0 <= (h / 2) mod 4 < 4) by (apply Z.mod_pos_bound; lia).
    assert (Hc : (h / 2) mod 4 = 0 \/ (h / 2) mod 4 = 1 \/ (h / 2) mod 4 = 2 \/ (h / 2) mod 4 = 3) by lia.
    destruct Hc as [E|[E|[E|E]]].
    - destruct (type_swB_stored M R (bc_sp v - 240) (bc_S v) h bits F2 F26 V18 V21 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 Hh Hb
                  ltac:(lia) Mlast ltac:(intros x Hx; apply MmS; lia) E G24) as (R' & MS & R18 & R21 & R10 & FRm).
      assert (Mo : is_mode (w_s w') = STORED) by (rewrite Es, E; reflexivity).
      assert (La : is_last (w_s w') = h mod 2) by (rewrite Es, E; reflexivity).
      assert (Ms : ic_msg (w_c w') = ic_msg (w_c (b_w b))) by (rewrite Ec, E; reflexivity).
      eexists R', _. split; [exact MS|]. split; [mfw|]. split; [reflexivity|].
      split; [exists I0; jmem_plain HM Ec Es E Enx Ehv Mo La Ms Zm|].
      split; [jfix FRm F2 F26 F22 F9 F23 F24 F3 F4|]. split; [jvars FRm R18 R21 V20 V27 V19 Eh Eb Ehv Ept Elf|].
      rewrite Mo. exact R10.
    - destruct (type_swB_fixed M R (bc_sp v - 240) (bc_S v) h bits F2 F26 V18 V21 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 Hh Hb
                  ltac:(lia) Mlast ltac:(intros x Hx; apply MmS; lia) E G24 ltac:(intros x Hx; apply MmS; lia))
        as (R' & MS & R18 & R21 & R10 & FRm).
      assert (Mo : is_mode (w_s w') = LEN) by (rewrite Es, E; reflexivity).
      assert (La : is_last (w_s w') = h mod 2) by (rewrite Es, E; reflexivity).
      assert (Ms : ic_msg (w_c w') = ic_msg (w_c (b_w b))) by (rewrite Ec, E; reflexivity).
      assert (Lc : ib_codeptr v (is_lencode (w_s w')) = AddrP.d_infback__fixedtables__lenfix)
        by (rewrite Es, E; reflexivity).
      assert (Dc : ib_codeptr v (is_distcode (w_s w')) = AddrP.d_infback__fixedtables__distfix)
        by (rewrite Es, E; reflexivity).
      assert (Lb : is_lenbits (w_s w') = 9) by (rewrite Es, E; reflexivity).
      assert (Db : is_distbits (w_s w') = 5) by (rewrite Es, E; reflexivity).
      assert (Lcd : is_lencode (w_s w') = CLenfix) by (rewrite Es, E; reflexivity).
      eexists R', _. split; [exact MS|]. split; [mfw|]. split; [reflexivity|].
      split.
      { exists I0. eapply (ibmem_upd v C); [exact HM | agr | intros x Hx; repeat apply wbytes_grows; exact Hx
        | exact Enx | exact Ehv | rewrite Ec, E; reflexivity | rewrite Es, E; reflexivity
        | rewrite Es, E; reflexivity | rewrite Es, E; reflexivity | | | | | rewrite Es, E; repeat split].
        - rewrite Mo. cwo Mo.
        - rewrite La. cwo La.
        - rewrite Ms. cwo Zm.
        - intros _. rewrite Lc, Dc, Lb, Db. rewrite (ib_wbytes_sd_split _ (bc_S v + 136)).
          replace (bc_S v + 136 + 4) with (bc_S v + 140) by lia.
          rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SymExec.Z_to_le_bytes_mod 4 (5 * 2 ^ 32 + 9)).
          change ((5 * 2 ^ 32 + 9) mod 2 ^ (8 * Z.of_nat 4)) with 9.
          change (Z.shiftr (5 * 2 ^ 32 + 9) 32) with 5.
          split; [cwo Lb|]. split; [cwo Lb|]. split; [cwo Lb|]. split; [cwo Lb|].
          intros o Ho. rewrite Lcd in Ho. discriminate Ho. }
      split; [jfix FRm F2 F26 F22 F9 F23 F24 F3 F4|]. split; [jvars FRm R18 R21 V20 V27 V19 Eh Eb Ehv Ept Elf|].
      rewrite Mo. exact R10.
    - destruct (type_swB_table M R (bc_sp v - 240) (bc_S v) h bits F2 F26 V18 V21 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 Hh Hb
                  ltac:(lia) Mlast ltac:(intros x Hx; apply MmS; lia) E) as (R' & MS & R18 & R21 & R10 & FRm).
      assert (Mo : is_mode (w_s w') = TABLE) by (rewrite Es, E; reflexivity).
      assert (La : is_last (w_s w') = h mod 2) by (rewrite Es, E; reflexivity).
      assert (Ms : ic_msg (w_c w') = ic_msg (w_c (b_w b))) by (rewrite Ec, E; reflexivity).
      eexists R', _. split; [exact MS|]. split; [mfw|]. split; [reflexivity|].
      split; [exists I0; jmem_plain HM Ec Es E Enx Ehv Mo La Ms Zm|].
      split; [jfix FRm F2 F26 F22 F9 F23 F24 F3 F4|]. split; [jvars FRm R18 R21 V20 V27 V19 Eh Eb Ehv Ept Elf|].
      rewrite Mo. exact R10.
    - destruct (type_swB_bad M R (bc_sp v - 240) (bc_S v) (bc_ZP v) h bits F2 F26 V18 V21 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3
                  Hh Hb ltac:(lia) Mlast ltac:(intros x Hx; apply MmS; lia) E F9 ltac:(lia) CZ3 ltac:(lia) ltac:(lia) G96
                  ltac:(intros x Hx; apply MmZ; lia)) as (R' & MS & R18 & R21 & R10 & FRm).
      assert (Mo : is_mode (w_s w') = BAD) by (rewrite Es, E; reflexivity).
      assert (La : is_last (w_s w') = h mod 2) by (rewrite Es, E; reflexivity).
      assert (Ms : ib_msg_addr (ic_msg (w_c w')) = AddrP.a_inflateBack_5) by (rewrite Ec, E; reflexivity).
      eexists R', _. split; [exact MS|]. split; [mfw|]. split; [reflexivity|].
      split.
      { exists I0. eapply (ibmem_upd v C); [exact HM | agr | intros x Hx; repeat apply wbytes_grows; exact Hx
        | exact Enx | exact Ehv | rewrite Ec, E; reflexivity | rewrite Es, E; reflexivity
        | rewrite Es, E; reflexivity | rewrite Es, E; reflexivity | | | | | rewrite Es, E; repeat split].
        - rewrite Mo. cwo Mo.
        - rewrite La. cwo La.
        - rewrite Ms. cwo Ms.
        - rewrite Mo. intros H. unfold BAD, LEN in H. discriminate H. }
      split; [jfix FRm F2 F26 F22 F9 F23 F24 F3 F4|]. split; [jvars FRm R18 R21 V20 V27 V19 Eh Eb Ehv Ept Elf|].
      rewrite Mo. exact R10.
  Qed.
End TypeJoin.
End FXG.
