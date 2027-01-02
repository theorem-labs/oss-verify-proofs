(* ZIB_P, arm group Stored + Type + Done (g-residue): the STORED arm on the plain image, every case, the P twin of
   J6B/IbA_Stored5 (       ): one back_step at STORED, from the arm's entry to the dispatch or to inf_leave, over the
   walk's relation. The back_step facts are        's, verbatim. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbPull6p IbMem6p IbA_Stored1p
  IbA_Stored1bp IbA_Stored2p IbA_Stored3p IbA_Stored4p.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
(*                           (G05 speed help for         ;    ; proof-only): drop the hypotheses lia cannot read (memory and
   run facts) before a lia in a large context (           's G06 form) *)
Local Ltac clear_mem :=
  repeat match goal with
         | H : context [DPImg.psegs] |- _ => clear H
         | H : context [msteps] |- _ => clear H
         end.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* a register a callee kept: walk getr R' r back through the walks' keep facts (IbA_Stored2p's) *)
Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  | H : forall q, getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r)
  end.

(** the model's back_step at STORED, by lift's answer *)
Lemma sto_back_ok : forall (b bx : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) (w1 : iw),
  is_mode (w_s (b_w b)) = STORED ->
  (Z.land (ir_hold (w_r w1)) 65535 = Z.lxor (Z.shiftr (ir_hold (w_r w1)) 16) 65535 ->
     lift ZArmsGen.ib_in back_stored_am b = BOk bool true (bset_w bx (sto_okw w1))) ->
  (Z.land (ir_hold (w_r w1)) 65535 <> Z.lxor (Z.shiftr (ir_hold (w_r w1)) 16) 65535 ->
     lift ZArmsGen.ib_in back_stored_am b = BOk bool false (bset_w bx (sto_badw w1))) ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b =
  if Z.land (ir_hold (w_r w1)) 65535 =? Z.lxor (Z.shiftr (ir_hold (w_r w1)) 16) 65535
  then sto_fin (bwhile 65537 sto_cond sto_body (bset_w bx (sto_okw w1)))
  else BOk bool true (bset_w bx (sto_badw w1)).
Proof.
  intros b bx w1 Hm Hok Hbad. rewrite (back_step_stored b Hm), back_STORED_eq.
  destruct (Z.eqb_spec (Z.land (ir_hold (w_r w1)) 65535) (Z.lxor (Z.shiftr (ir_hold (w_r w1)) 16) 65535)) as [E|E].
  - rewrite (Hok E). unfold sto_fin. destruct (bwhile 65537 sto_cond sto_body (bset_w bx (sto_okw w1))); reflexivity.
  - rewrite (Hbad E). reflexivity.
Qed.
Lemma sto_back_out : forall (b b' : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst),
  is_mode (w_s (b_w b)) = STORED -> lift ZArmsGen.ib_in back_stored_am b = BOut bool b' ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b = BOut bool b'.
Proof. intros b b' Hm E. rewrite (back_step_stored b Hm), back_STORED_eq, E. reflexivity. Qed.


Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Arm.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis MEMCPY : memcpy_run6p.

  (** in() at NEEDBITS(32)'s loop answers nothing: in_fail, inf_leave with Z_BUF_ERROR *)
  Lemma sto_in_null : forall (bx : ibst) (w : iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v (bset_w bx w) I M -> IBFIX v R -> ir_have (w_r w) = 0 ->
    (* zlib 1.4 (                 , STATEMENT EDITS in this text, as IbA_Stored1p .. 4p): put is s10 (x26), left
       s4 (x20); no register keeps in()'s descriptor (the parts `x25 = CP` are gone) *)
    getr R 26 = zw (bc_W v + ir_put (w_r w)) -> getr R 20 = zw (ir_left (w_r w)) ->
    getr R 10 = zw (bc_CP v) -> getr R 11 = zw (bc_sp v - IB_FRAME + 128) -> getr R 1 = zw sto_R ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R' M', msteps DPImg.psegs (mkst R (zw AddrP.f_ib_in) M s6p_rom) (mkst R' (zw pcb_leave) M' s6p_rom)
      /\ ib_mframe v M M'
      /\ IBMEM v (mkB (set_ret (null_in w) Z_BUF_ERROR) (b_i bx) (b_o bx)) 0 M' /\ IBFIX v R'
      /\ IBVARSL v (set_ret (null_in w) Z_BUF_ERROR) R'
      /\ getr R' 25 = zw (ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR)))
      /\ getr R' 8 = zw (if ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR)) =? Z_STREAM_END then 1 else 0).
  Proof.
    intros bx w I R M HM HF Hh0 G27 G19 G10 G11 G1 Hn Hz.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sbl].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CC as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3).
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW CZ CW CS Sbl.
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ _ _ _ Mctx _ _ _ _ MmF _ _ _ MmC].
    destruct Mctx as (Cinp & Cinn & Csrv & _). cbn [bset_w b_i b_o] in Cinn, Csrv.
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4).
    unfold IB_FRAME in *.
    assert (RET : ret_ok (zw sto_R)) by (unfold sto_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    assert (Hnpa : (bc_sp v - 240 + 128) mod 8 = 0).
    { apply (proj2 (Z.mod_divide _ 8 ltac:(lia))).
      destruct (proj1 (Z.mod_divide _ 16 ltac:(lia)) Csp3) as [k Hk]. exists (2 * k - 14). lia. }
    destruct (ib_in_run M R (bc_CP v) (bc_sp v - 240 + 128) (bc_INP v) (fst (b_i bx)) (snd (b_i bx)) _
                G10 G11 G1 RET ltac:(lia) CC3 ltac:(lia) ltac:(lia) Hnpa ltac:(lia) ltac:(lia) Hz
                Cinp Cinn Csrv ltac:(intros x Hx; apply MmC; lia) ltac:(intros x Hx; apply MmF; lia))
      as (R2 & MS2 & R2_10 & FR2).
    assert (EM : ibin_mem M (bc_CP v) (bc_sp v - 240 + 128) (bc_INP v) (fst (b_i bx)) (snd (b_i bx)) = M).
    { revert Hn. destruct (b_i bx) as [[|] [|x bs]]; cbn; intros Hn; try reflexivity. discriminate Hn. }
    rewrite EM in MS2. rewrite <- surjective_pairing, Hn in R2_10.
    destruct (sto_ret_fail M R2 R2_10) as (R3 & MS3 & FR3).
    destruct (in_fail_run M R3 (bc_sp v - 240) ltac:(keepr; exact F2) ltac:(lia)
                ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(intros x Hx; apply MmF; lia))
      as (R4 & MS4 & R4_20 & R4_8 & R4_25 & FR4).
    exists R4, (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 0)).
    split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 (msteps_trans DPImg.psegs _ _ _ MS3 MS4))|].
    split; [apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia|].
    split; [pose proof (ibmem_null v C (bset_w bx w) I M Z_BUF_ERROR HM) as P; unfold IB_FRAME in P; exact P|].
    split; [unfold IBFIX; keepr; exact HF|].
    split.
    { unfold IBVARSL. cbv zeta.
      cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have ir_put ir_left].
      split; [rewrite R4_20; reflexivity|]. keepr. exact G19. }
    split; [rewrite R4_25; reflexivity| rewrite R4_8; reflexivity].
  Qed.


  Lemma bb_bits4 : forall x, 0 <= x < 32 -> x - Z.land x 7 = 0 \/ x - Z.land x 7 = 8 \/ x - Z.land x 7 = 16
                                              \/ x - Z.land x 7 = 24.
  Proof.
    intros x Hx. rewrite <- (Z2Nat.id x) by lia. assert (Hn : (Z.to_nat x < 32)%nat) by lia.
    revert Hn. generalize (Z.to_nat x). intros n Hn.
    do 32 (destruct n as [|n]; [cbv; auto 7 |]). lia.
  Qed.

  (* SA across BYTEBITS and the pulls of NEEDBITS(32) (the state's fields, put and left are kept) *)
  Lemma sa_keep : forall (b : ibst) (w' : iw), SA v b ->
    w_s w' = w_s (b_w b) -> ir_put (w_r w') = ir_put (w_r (b_w b)) -> ir_left (w_r w') = ir_left (w_r (b_w b)) ->
    0 <= ir_have (w_r w') < 2 ^ 31 ->
    (forall j, 0 <= j < ir_have (w_r w') -> 0 <= arr_get (ic_input (w_c w')) (ir_next (w_r w') + j) < 256) ->
    SA v (bset_w b w').
  Proof.
    intros b w' HA Es Ep El Hh Hin.
    destruct HA as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
    unfold SA. cbn [b_w bset_w b_i b_o]. rewrite Es, Ep, El.
    split; [exact Hh|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
    split; [exact A6|]. split; [exact A7|]. split; [exact A8|]. split; [exact Hin|]. split; [exact A10|].
    split; [exact A11|]. split; [exact A12|]. split; [exact A13 | exact A14].
  Qed.


  (** in() serves its bytes mid-loop: the model re-runs back_stored_am on the refilled input from the start; the C
      keeps the bytes it took in hold and goes on. The rerun's state after the same pulls (wr) is the C's, up to where
      the unread bytes sit (I0' = INP - have0). The loop then runs out (the check), or in() is asked again and answers
      nothing. *)
  Lemma sto_rerun : forall (b : ibst) (I0 : Z) (R2 : bvmap 5 word) (M2 : word -> option byte) (w2 : iw) (bs : list Z),
    is_mode (w_s (b_w b)) = STORED -> SA v b ->
    NEEDBITS_k 8 32 (sto_bb (b_w b)) = ALeave w2 ->
    w2 = pulls (Z.to_nat (ir_have (w_r (b_w b)))) (sto_bb (b_w b)) ->
    IBMEM v (bset_w b w2) I0 M2 -> IBFIX v R2 -> ir_have (w_r w2) = 0 ->
    getr R2 18 = zw (ir_hold (w_r w2)) -> getr R2 22 = zw (ir_bits (w_r w2)) ->
    getr R2 26 = zw (bc_W v + ir_put (w_r w2)) -> getr R2 20 = zw (ir_left (w_r w2)) ->
    getr R2 10 = zw (bc_CP v) -> getr R2 11 = zw (bc_sp v - IB_FRAME + 128) -> getr R2 1 = zw sto_R ->
    getr R2 8 = zw (ir_bits (w_r w2)) ->
    (ir_bits (w_r w2) = 0 \/ ir_bits (w_r w2) = 8 \/ ir_bits (w_r w2) = 16 \/ ir_bits (w_r w2) = 24) ->
    0 <= ir_hold (w_r w2) < 2 ^ ir_bits (w_r w2) ->
    ir_bits (w_r w2) = ir_bits (w_r (sto_bb (b_w b))) + 8 * ir_have (w_r (b_w b)) ->
    0 <= ir_bits (w_r (sto_bb (b_w b))) ->
    b_i b = (false, bs) -> bs <> [] ->
    exists R' M' pc', msteps DPImg.psegs (mkst R2 (zw AddrP.f_ib_in) M2 s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M2 R' M' pc'.
  Proof.
    intros b I0 R2 M2 w2 bs Hm HA EN E2 HM2 HF2 Hz2 R2_18 R2_21 R2_27 R2_19 R2_10 R2_11 R2_1 R2_8 Hb42 Hh2 Hbits2
      Hb0 Hbi Hne.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sbl].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CC as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3).
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW CZ CW CS Sbl.
    destruct NI as (NI1 & NI2 & NI3 & NI4).
    pose proof HA as HA'. destruct HA' as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
    rewrite Hbi in A10, A11. cbn [snd] in A10, A11.
    pose proof HM2 as HM2'. destruct HM2' as [_ _ _ _ _ _ _ _ _ _ Mctx Minp _ _ _ MmF _ _ _ MmC].
    destruct Mctx as (Cinp & Cinn & Csrv & _). cbn [bset_w b_i b_o] in Cinn, Csrv, Minp.
    rewrite Hbi in Cinn, Csrv, Minp. cbn [fst snd] in Cinn, Csrv, Minp.
    destruct (Minp eq_refl) as [Hlen _].
    pose proof HF2 as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4).
    unfold IB_FRAME in *.
    set (have0 := ir_have (w_r (b_w b))) in *.
    assert (Hh03 : have0 <= 3) by lia.
    set (h0 := Z.to_nat have0).
    assert (Eh0 : Z.of_nat h0 = have0) by (apply Z2Nat.id; lia).
    set (wr0 := sto_bb (refill (b_w b) bs)).
    set (wr := pulls h0 wr0).
    assert (L1 : 1 <= zlength bs) by (destruct bs as [|y bs']; [contradiction|]; unfold zlength; cbn [length]; lia).
    (* the rerun's state against the C's *)
    assert (Er : erase wr = erase w2).
    { rewrite E2. apply pulls_erase; [reflexivity|]. intros i Hi.
      assert (N0 : ir_next (w_r wr0) = 0) by reflexivity.
      assert (I0r : ic_input (w_c wr0) = ic_input (w_c (refill (b_w b) bs))) by reflexivity.
      rewrite N0, I0r, Z.add_0_l, refill_old by lia. reflexivity. }
    assert (Ewr_have : ir_have (w_r wr) = zlength bs).
    { subst wr. rewrite pulls_have.
      - change (ir_have (w_r wr0)) with (ir_have (w_r (refill (b_w b) bs))). rewrite refill_have by lia. fold have0. lia.
      - change (ir_have (w_r wr0)) with (ir_have (w_r (refill (b_w b) bs))). rewrite refill_have by lia. fold have0. lia. }
    assert (Ewr_next : ir_next (w_r wr) = have0) by (subst wr; rewrite pulls_next; change (ir_next (w_r wr0)) with 0; lia).
    assert (Ewr_input : ic_input (w_c wr) = ic_input (w_c (refill (b_w b) bs))) by (subst wr; rewrite pulls_input; reflexivity).
    assert (Ewr_s : w_s wr = w_s (b_w b)) by (subst wr; rewrite pulls_s; reflexivity).
    assert (Ewr_p : ir_put (w_r wr) = ir_put (w_r (b_w b))) by (subst wr; rewrite pulls_put; reflexivity).
    assert (Ewr_l : ir_left (w_r wr) = ir_left (w_r (b_w b))) by (subst wr; rewrite pulls_left; reflexivity).
    assert (Ewr_h : ir_hold (w_r wr) = ir_hold (w_r w2)) by exact (erase_hold _ _ Er).
    assert (Ewr_b : ir_bits (w_r wr) = ir_bits (w_r w2)) by exact (erase_bits _ _ Er).
    assert (Ewr_byte : forall j, 0 <= j < zlength bs ->
                       arr_get (ic_input (w_c wr)) (ir_next (w_r wr) + j) = arr_get (arr_of_list bs) j).
    { intros j Hj. rewrite Ewr_input, Ewr_next. unfold have0. apply refill_new; lia. }
    (* in() serves bs *)
    destruct bs as [|x bs']; [contradiction|].
    assert (RET : ret_ok (zw sto_R)) by (unfold sto_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    assert (Hnpa : (bc_sp v - 240 + 128) mod 8 = 0).
    { apply (proj2 (Z.mod_divide _ 8 ltac:(lia))).
      destruct (proj1 (Z.mod_divide _ 16 ltac:(lia)) Csp3) as [k Hk]. exists (2 * k - 14). lia. }
    destruct (ib_in_run M2 R2 (bc_CP v) (bc_sp v - 240 + 128) (bc_INP v) false (x :: bs') _
                R2_10 R2_11 R2_1 RET ltac:(lia) CC3 ltac:(lia) ltac:(lia) Hnpa ltac:(lia) ltac:(lia)
                ltac:(lia) Cinp Cinn Csrv ltac:(intros y Hy; apply MmC; lia) ltac:(intros y Hy; apply MmF; lia))
      as (R3 & MS3 & R3_10 & FR3).
    cbn [ibin_mem ZArmsGen.ib_in snd] in MS3, R3_10.
    set (M3 := wbytes (wbytes M2 (zw (bc_CP v + 12)) (Z_to_le_bytes 4 1)) (zw (bc_sp v - 240 + 128))
                      (Z_to_le_bytes 8 (bc_INP v))) in *.
    pose proof (ibmem_pull v C (bset_w b w2) I0 M2 (x :: bs') HM2 Hz2 Hbi ltac:(discriminate)) as HMp.
    unfold IB_FRAME in HMp. fold M3 in HMp.
    assert (HMr : IBMEM v (mkB wr (true, x :: bs') (b_o b)) (bc_INP v - have0) M3).
    { pose proof (ibmem_tr v (mkB (refill w2 (x :: bs')) (true, x :: bs') (b_o b)) (bc_INP v) (bc_INP v - have0) M3 wr
                    HMp) as P. cbn [b_w bset_w b_i b_o] in P. apply P.
      - rewrite Er. symmetry. apply erase_refill.
      - rewrite Ewr_have, refill_have, Hz2 by lia. lia.
      - rewrite Ewr_next, refill_next. lia.
      - intros j Hj. rewrite refill_have, Hz2 in Hj by lia. rewrite Ewr_byte by lia. rewrite refill_next.
        rewrite <- (Z.add_0_l j) at 2. rewrite <- Hz2 at 1. rewrite refill_new by lia. reflexivity. }
    (* the byte after in() *)
    pose proof HMr as HMr'. destruct HMr' as [_ _ _ _ _ _ _ Minr Mnxr _ _ _ _ _ _ _ _ _ _ _].
    cbn [b_w] in Minr, Mnxr. unfold IB_FRAME in Mnxr.
    rewrite Ewr_have in Minr.
    pose proof (Minr 0 ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r in Cby.
    rewrite (Z.add_0_r (bc_INP v - have0 + ir_next (w_r wr))), (Z.add_0_r (ir_next (w_r wr))) in Cby.
    assert (Hby : 0 <= arr_get (ic_input (w_c wr)) (ir_next (w_r wr)) < 256).
    { rewrite <- (Z.add_0_r (ir_next (w_r wr))), Ewr_byte by lia. apply A10. }
    assert (Enx : bc_INP v - have0 + ir_next (w_r wr) = bc_INP v) by (rewrite Ewr_next; lia).
    (* the rerun's NEEDBITS(32): the first have0 trips are the pulls the C already did *)
    assert (HNch : NEEDBITS 32 wr0 = NEEDBITS_k (7 - h0) 32 (pull1 wr)).
    { unfold NEEDBITS. replace 8%nat with (h0 + (8 - h0))%nat by lia.
      rewrite (needbits_k_pulls h0 (8 - h0) 32 wr0).
      - fold wr. replace (8 - h0)%nat with (S (7 - h0)) by lia.
        apply needbits_k_pull; [rewrite Ewr_b; lia | rewrite Ewr_have; lia].
      - intros i Hi.
        assert (Bw : ir_bits (w_r wr0) = ir_bits (w_r (sto_bb (b_w b)))) by reflexivity.
        assert (Hw : ir_have (w_r wr0) = have0 + zlength (x :: bs'))
          by (change (ir_have (w_r wr0)) with (ir_have (w_r (refill (b_w b) (x :: bs')))); rewrite refill_have by lia;
              reflexivity).
        rewrite pulls_bits, pulls_have; rewrite ?Bw, ?Hw; lia. }
    assert (SA_r : SA v (mkB wr (true, x :: bs') (b_o b))).
    { unfold SA. cbn [b_w b_i b_o snd]. rewrite Ewr_s, Ewr_p, Ewr_l, Ewr_have.
      split; [lia|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
      split; [exact A6|]. split; [exact A7|]. split; [exact A8|].
      split; [intros j Hj; rewrite Ewr_byte by lia; apply A10|].
      split; [exact A10|]. split; [exact A11|]. split; [exact A12|]. split; [exact A13 | exact A14]. }
    pose proof (ibmem_pull1 v C (mkB wr (true, x :: bs') (b_o b)) (bc_INP v - have0) M3 HMr
                  ltac:(cbn [b_w]; rewrite Ewr_have; lia)) as HM4. cbn [b_w] in HM4. unfold IB_FRAME in HM4.
    assert (Ph : ir_hold (w_r (pull1 wr))
                 = ir_hold (w_r wr) + arr_get (ic_input (w_c wr)) (ir_next (w_r wr)) * 2 ^ ir_bits (w_r wr))
      by (apply pull1_hold; [rewrite Ewr_h, Ewr_b; exact Hh2 | rewrite Ewr_b; lia | exact Hby]).
    assert (Pb : ir_bits (w_r (pull1 wr)) = ir_bits (w_r wr) + 8)
      by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; rewrite Ewr_b; lia).
    assert (Pv : ir_have (w_r (pull1 wr)) = zlength (x :: bs') - 1)
      by (unfold pull1; cbn [w_r wset_r ir_have]; rewrite Ewr_have; apply wrap32_id; lia).
    assert (Ph64 : 0 <= ir_hold (w_r (pull1 wr)) < 2 ^ 64) by (unfold pull1; cbn [w_r wset_r ir_hold]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range).
    assert (Pin : forall j, 0 <= j < ir_have (w_r (pull1 wr)) ->
                  0 <= arr_get (ic_input (w_c (pull1 wr))) (ir_next (w_r (pull1 wr)) + j) < 256).
    { intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
      replace (ir_next (w_r wr) + 1 + j) with (ir_next (w_r wr) + (1 + j)) by lia.
      rewrite Ewr_byte by lia. apply A10. }
    assert (Ph2 : 0 <= ir_hold (w_r (pull1 wr)) < 2 ^ ir_bits (w_r (pull1 wr))).
    { rewrite Ph, Pb. rewrite Ewr_h, Ewr_b.
      pose proof (pull1_lt (ir_hold (w_r w2)) (ir_bits (w_r w2)) (arr_get (ic_input (w_c wr)) (ir_next (w_r wr)))
                    Hh2 ltac:(lia) Hby) as L8.
      assert (0 < 2 ^ ir_bits (w_r w2)) by (apply Z.pow_pos_nonneg; lia).
      (*                (G05 speed help,    ; statement unchanged): the hold bound on the hold, byte and pull facts alone,
         as the Cl twins' fix (nia over the whole context: 4.3 s u), the old nia as fallback *)
      first [ solve [ clear - Hh2 Hby L8; nia ] | nia ]. }
    assert (Mo : is_mode (w_s (pull1 wr)) = STORED) by (cbn [pull1 w_s wset_r]; rewrite Ewr_s; exact Hm).
    destruct (Z_le_gt_dec (ir_bits (w_r w2)) 16) as [B16|B24].
    - (* back to the loop head *)
      destruct (sto_ret_h M3 R3 (bc_sp v - 240) (ir_hold (w_r wr)) (ir_bits (w_r wr)) (zlength (x :: bs'))
                  (bc_INP v - have0 + ir_next (w_r wr)) (arr_get (ic_input (w_c wr)) (ir_next (w_r wr)))
                  ltac:(keepr; exact F2) ltac:(keepr; rewrite Ewr_h; exact R2_18)
                  ltac:(keepr; rewrite Ewr_b; exact R2_21)
                  ltac:(keepr; rewrite Ewr_b; exact R2_8) R3_10
                  ltac:(lia)
                  ltac:(rewrite Ewr_h, Ewr_b; exact Hh2) ltac:(rewrite Ewr_b; lia) ltac:(lia) ltac:(rewrite Enx; lia) Hby
                  ltac:(rewrite Enx; clear - DIf Hlen L1 CI1 Csp1; lia) Mnxr Cby
                  ltac:(intros y Hy; subst M3; apply wbytes_grows, wbytes_grows, MmF; lia))
        as (R4 & MS4 & R4_18 & R4_21 & R4_10 & R4_20 & FR4).
      assert (HF4 : IBFIX v R4) by (unfold IBFIX; keepr; exact HF2).
      assert (HV4 : IBVARS v (pull1 wr) R4).
      { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R4_18|]. split; [exact R4_21|]. split; [exact R4_20|].
        change (ir_put (w_r (pull1 wr))) with (ir_put (w_r wr)). change (ir_left (w_r (pull1 wr))) with (ir_left (w_r wr)).
        rewrite (erase_put _ _ Er), (erase_left _ _ Er). split; [keepr; exact R2_27| keepr; exact R2_19]. }
      pose proof (sto_need v C (7 - h0) (bset_w (mkB wr (true, x :: bs') (b_o b)) (pull1 wr)) (bc_INP v - have0) R4 _ HM4
                    HF4 HV4 ltac:(cbn [b_w bset_w]; rewrite Pb; exact R4_10)
                    ltac:(cbn [b_w bset_w]; rewrite Pb, Ewr_b; first [ (clear - Hb42 B16; lia) | (clear_mem; lia) | lia ]) Ph2 Pin
                    ltac:(cbn [b_w bset_w]; rewrite Pb, Ewr_b; first [ (clear - Hbits2 Hb0 Hh03 Eh0; lia) | (clear_mem; lia) | lia ])) as P.   (*                (   ): sto_need's two bit-count premises on the bit facts alone, clear_mem then the old lia as fallbacks (2.6 s u in one sentence) *)
      cbn [b_w bset_w] in P.
      destruct (NEEDBITS_k (7 - h0) 32 (pull1 wr)) as [[] w3 | w3 | rc w3] eqn:EN3; [| | contradiction].
      + destruct P as (R5 & M5 & MS5 & MF5 & HM5 & HF5 & HV5 & Hh5 & Hb5 & Hin5 & Ks5 & Kp5 & Kl5).
        pose proof HM5 as HM5'. destruct HM5' as [_ _ _ _ _ _ _ _ _ (Hv0 & Hv1) _ _ _ _ _ _ _ _ _ _].
        cbn [b_w bset_w] in Hv0, Hv1.
        assert (HA5 : SA v (bset_w (mkB wr (true, x :: bs') (b_o b)) w3)).
        { apply sa_keep; [exact SA_r | exact Ks5 | exact Kp5 | exact Kl5 | | exact Hin5].
          destruct Hv1 as [Hv1|Hv1]; [lia|]. clear - Hv0 Hv1 CI3 NI3. lia. }
        destruct (sto_from_chk v C MEMCPY (mkB wr (true, x :: bs') (b_o b)) w3
                    (bc_INP v - have0) R5 M5 HM5 HF5 HV5 Hh5 ltac:(rewrite Ks5; exact Mo) HA5)
          as (R' & M' & pc' & MS' & POST).
        assert (HN3 : NEEDBITS 32 (sto_bb (refill (b_w b) (x :: bs'))) = ARun tt w3) by (fold wr0; rewrite HNch; first [reflexivity | exact EN3]).
        rewrite (sto_back_ok b (mkB wr (true, x :: bs') (b_o b)) w3 Hm
                   (fun E => lift_refill back_stored_am b (x :: bs') w2 true (sto_okw w3) (sto_am_leave (b_w b) w2 EN)
                               Hbi ltac:(discriminate) (sto_am_ok (refill (b_w b) (x :: bs')) w3 HN3 E))
                   (fun E => lift_refill back_stored_am b (x :: bs') w2 false (sto_badw w3) (sto_am_leave (b_w b) w2 EN)
                               Hbi ltac:(discriminate) (sto_am_bad (refill (b_w b) (x :: bs')) w3 HN3 E))).
        exists R', M', pc'.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS3 (msteps_trans DPImg.psegs _ _ _ MS4
                         (msteps_trans DPImg.psegs _ _ _ MS5 MS')))|].
        unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST). split; [|exact POST].
        eapply ib_mframe_trans; [| exact MF']. eapply ib_mframe_trans; [| exact MF5].
        eapply ib_mframe_trans; [| apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia].
        subst M3. eapply ib_mframe_trans; [| apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia].
        apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia.
      + (* in() asked again: it served already, so it answers nothing *)
        destruct P as (R5 & M5 & MS5 & MF5 & HM5 & HF5 & Hz5 & E5 & Q18 & Q21 & Q27 & Q19 & Q10 & Q11 & Q1 & Q8
                       & Qb4 & Qh & Qbits).
        destruct (sto_in_null (mkB wr (true, x :: bs') (b_o b)) w3 (bc_INP v - have0) R5 M5 HM5 HF5 Hz5 Q27 Q19 Q10 Q11 Q1
                    eq_refl ltac:(cbn [b_i snd]; exact A11))
          as (R' & M' & MS' & MF' & HM' & HF' & HV' & R'_25 & R'_8).
        assert (HN3 : NEEDBITS 32 (sto_bb (refill (b_w b) (x :: bs'))) = ALeave w3) by (fold wr0; rewrite HNch; first [reflexivity | exact EN3]).
        rewrite (sto_back_out b _ Hm (lift_refill_null back_stored_am b (x :: bs') w2 w3 (sto_am_leave (b_w b) w2 EN) Hbi
                                        ltac:(discriminate) (sto_am_leave (refill (b_w b) (x :: bs')) w3 HN3))).
        exists R', M', pcb_leave.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS3 (msteps_trans DPImg.psegs _ _ _ MS4
                         (msteps_trans DPImg.psegs _ _ _ MS5 MS')))|].
        unfold ib_arm_post.
        split.
        { eapply ib_mframe_trans; [| exact MF']. eapply ib_mframe_trans; [| exact MF5].
          eapply ib_mframe_trans; [| apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia].
          subst M3. eapply ib_mframe_trans; [| apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia].
          apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia. }
        split; [reflexivity|]. split; [exists 0; exact HM'|]. split; [exact (IBFIX_L v R' HF')|]. split; [exact HV'|].
        split; [exact R'_25 | exact R'_8].
    - (* bits = 24: the byte after in() ends the loop *)
      assert (B24' : ir_bits (w_r wr) = 24) by (rewrite Ewr_b; lia).
      destruct (sto_ret_e M3 R3 (bc_sp v - 240) (ir_hold (w_r wr)) (zlength (x :: bs'))
                  (bc_INP v - have0 + ir_next (w_r wr)) (arr_get (ic_input (w_c wr)) (ir_next (w_r wr)))
                  ltac:(keepr; exact F2) ltac:(keepr; rewrite Ewr_h; exact R2_18)
                  ltac:(keepr; rewrite R2_21, <- Ewr_b, B24'; reflexivity)
                  ltac:(keepr; rewrite R2_8, <- Ewr_b, B24'; reflexivity) R3_10
                  ltac:(lia)
                  ltac:(rewrite <- B24', Ewr_h, Ewr_b; exact Hh2) ltac:(lia) ltac:(rewrite Enx; lia) Hby
                  ltac:(rewrite Enx; clear - DIf Hlen L1 CI1 Csp1; lia) Mnxr Cby
                  ltac:(intros y Hy; subst M3; apply wbytes_grows, wbytes_grows, MmF; lia))
        as (R4 & MS4 & R4_18 & R4_21 & R4_20 & FR4).
      assert (HF4 : IBFIX v R4) by (unfold IBFIX; keepr; exact HF2).
      assert (HV4 : IBVARS v (pull1 wr) R4).
      { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv, B24'. split; [exact R4_18|]. split; [exact R4_21|].
        split; [exact R4_20|].
        change (ir_put (w_r (pull1 wr))) with (ir_put (w_r wr)). change (ir_left (w_r (pull1 wr))) with (ir_left (w_r wr)).
        rewrite (erase_put _ _ Er), (erase_left _ _ Er). split; [keepr; exact R2_27| keepr; exact R2_19]. }
      assert (HA5 : SA v (bset_w (mkB wr (true, x :: bs') (b_o b)) (pull1 wr))).
      { apply sa_keep; [exact SA_r | reflexivity | reflexivity | reflexivity | | exact Pin].
        rewrite Pv. clear - Hlen CI3 L1. lia. }
      destruct (sto_from_chk v C MEMCPY (mkB wr (true, x :: bs') (b_o b)) (pull1 wr)
                  (bc_INP v - have0) R4 _ HM4 HF4 HV4 Ph64 Mo HA5)
        as (R' & M' & pc' & MS' & POST).
      assert (HN3 : NEEDBITS 32 (sto_bb (refill (b_w b) (x :: bs'))) = ARun tt (pull1 wr))
        by (fold wr0; rewrite HNch; apply needbits_k_done; rewrite Pb, B24'; lia).
      rewrite (sto_back_ok b (mkB wr (true, x :: bs') (b_o b)) (pull1 wr) Hm
                 (fun E => lift_refill back_stored_am b (x :: bs') w2 true (sto_okw (pull1 wr)) (sto_am_leave (b_w b) w2 EN)
                             Hbi ltac:(discriminate) (sto_am_ok (refill (b_w b) (x :: bs')) (pull1 wr) HN3 E))
                 (fun E => lift_refill back_stored_am b (x :: bs') w2 false (sto_badw (pull1 wr)) (sto_am_leave (b_w b) w2 EN)
                             Hbi ltac:(discriminate) (sto_am_bad (refill (b_w b) (x :: bs')) (pull1 wr) HN3 E))).
      exists R', M', pc'.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS3 (msteps_trans DPImg.psegs _ _ _ MS4 MS'))|].
      unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST). split; [|exact POST].
      eapply ib_mframe_trans; [| exact MF'].
      eapply ib_mframe_trans; [| apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia].
      subst M3. eapply ib_mframe_trans; [| apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia].
      apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia.
  Qed.

  (** ** The STORED arm *)
  Lemma sto_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = STORED ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    SA v b ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm STORED)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV Hm Hb Hh HA.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sbl].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CC as (CC1 & CC2 & CC3).
    destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW CZ CW CS Sbl.
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr _ _ _ _ _]. destruct Mfr as (_ & F120 & _).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    unfold IB_FRAME in *.
    pose proof HA as HA'. destruct HA' as (A1 & _ & _ & _ & _ & _ & _ & _ & A9 & A10 & A11 & _).
    assert (H64 : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hh|]. apply Z.pow_le_mono_r; lia. }
    set (bb0 := sto_bb (b_w b)).
    assert (L7 : Z.land (ir_bits (w_r (b_w b))) 7 = ir_bits (w_r (b_w b)) mod 2 ^ 3)
      by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
    pose proof (Z.mod_pos_bound (ir_bits (w_r (b_w b))) (2 ^ 3) ltac:(lia)) as Bm.
    pose proof (Z.mod_le (ir_bits (w_r (b_w b))) (2 ^ 3) ltac:(lia) ltac:(lia)) as Bm2.
    pose proof (Z.div_mod (ir_bits (w_r (b_w b))) (2 ^ 3) ltac:(lia)) as Bdm.
    assert (Bb : ir_bits (w_r bb0) = ir_bits (w_r (b_w b)) - Z.land (ir_bits (w_r (b_w b))) 7)
      by (subst bb0; unfold sto_bb; cbn [w_r wset_r irset_bits ir_bits]; apply wrap32_id; lia).
    assert (Hbh : ir_hold (w_r bb0) = ir_hold (w_r (b_w b)) / 2 ^ (Z.land (ir_bits (w_r (b_w b))) 7)).
    { subst bb0. unfold sto_bb. cbn [w_r wset_r irset_bits irset_hold ir_hold]. apply Z.shiftr_div_pow2. lia. }
    assert (Hbh2 : 0 <= ir_hold (w_r bb0) < 2 ^ ir_bits (w_r bb0)).
    { rewrite Hbh, Bb. split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]|].
      apply shiftr_lt_pow2; lia. }
    assert (Hbh64 : 0 <= ir_hold (w_r bb0) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hbh2|]. apply Z.pow_le_mono_r; lia. }
    assert (HMbb : IBMEM v (bset_w b bb0) I0 M)
      by (apply (ibmem_same v b I0 M bb0 HM); first [reflexivity | repeat split]).
    assert (HAbb : SA v (bset_w b bb0)) by (apply sa_keep; [exact HA | reflexivity | reflexivity | reflexivity | exact A1 | exact A9]).
    destruct (Z_lt_le_dec (ir_bits (w_r (b_w b))) 32) as [B32|B32].
    2:{ (* bits >= 32: no input needed; the check *)
        destruct (sto_bb_big M R (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) V18 V21 H64 ltac:(lia))
          as (R1 & MS1 & R1_18 & R1_21 & FR1).
        assert (HV1 : IBVARS v bb0 R1).
        { unfold IBVARS. cbv zeta. rewrite Bb. split; [exact R1_18|]. split; [exact R1_21|].
          split; [keepr; exact V20|]. split; [keepr; exact V27| keepr; exact V19]. }
        assert (HN : NEEDBITS 32 (sto_bb (b_w b)) = ARun tt bb0) by (apply needbits_k_done; fold bb0; rewrite Bb; lia).
        destruct (sto_from_chk v C MEMCPY b bb0 I0 R1 M HMbb ltac:(unfold IBFIX; keepr; exact HF) HV1 Hbh64 Hm HAbb)
          as (R' & M' & pc' & MS' & POST).
        rewrite (sto_back_ok b b bb0 Hm
                   (fun E => lift_run back_stored_am b true (sto_okw bb0) (sto_am_ok (b_w b) bb0 HN E))
                   (fun E => lift_run back_stored_am b false (sto_badw bb0) (sto_am_bad (b_w b) bb0 HN E))).
        exists R', M', pc'. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS')| exact POST]. }
    (* bits < 32: the loop *)
    destruct (sto_bb_small M R (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) V18 V21 H64 ltac:(lia))
      as (R1 & MS1 & R1_18 & R1_21 & R1_10 & FR1).
    assert (HV1 : IBVARS v bb0 R1).
    { unfold IBVARS. cbv zeta. rewrite Bb. split; [exact R1_18|]. split; [exact R1_21|].
      split; [keepr; exact V20|]. split; [keepr; exact V27| keepr; exact V19]. }
    assert (HF1 : IBFIX v R1) by (unfold IBFIX; keepr; exact HF).
    pose proof (sto_need v C 8 (bset_w b bb0) I0 R1 M HMbb HF1 HV1 ltac:(cbn [b_w bset_w]; rewrite Bb; exact R1_10)
                  ltac:(cbn [b_w bset_w]; rewrite Bb; apply bb_bits4; lia) Hbh2 A9
                  ltac:(cbn [b_w bset_w]; rewrite Bb; lia)) as P.
    cbn [b_w bset_w] in P.
    destruct (NEEDBITS_k 8 32 bb0) as [[] w2 | w2 | rc w2] eqn:EN; [| | contradiction].
    - (* the loop ran: the check *)
      destruct P as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HV2 & Hh2 & Hb2 & Hin2 & Ks2 & Kp2 & Kl2).
      pose proof HM2 as HM2'. destruct HM2' as [_ _ _ _ _ _ _ _ _ (Hv0 & Hv1) _ _ _ _ _ _ _ _ _ _].
      cbn [b_w bset_w] in Hv0, Hv1.
      assert (HA2 : SA v (bset_w b w2))
        by (apply sa_keep; [exact HA | exact Ks2 | exact Kp2 | exact Kl2 | clear - Hv0 Hv1 CI3 NI3; lia | exact Hin2]).
      destruct (sto_from_chk v C MEMCPY b w2 I0 R2 M2 HM2 HF2 HV2 Hh2
                  ltac:(rewrite Ks2; exact Hm) HA2) as (R' & M' & pc' & MS' & POST).
      rewrite (sto_back_ok b b w2 Hm
                 (fun E => lift_run back_stored_am b true (sto_okw w2) (sto_am_ok (b_w b) w2 EN E))
                 (fun E => lift_run back_stored_am b false (sto_badw w2) (sto_am_bad (b_w b) w2 EN E))).
      exists R', M', pc'. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS'))|].
      unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST). split; [exact (ib_mframe_trans v _ _ _ MF2 MF')|].
      exact POST.
    - (* no input in the loop: in() *)
      destruct P as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Hz2 & E2 & R2_18 & R2_21 & R2_27 & R2_19 & R2_10 & R2_11 & R2_1
                     & R2_8 & Hb42 & Hh2 & Hbits2).
      destruct (list_eq_dec Z.eq_dec (snd (ZArmsGen.ib_in (b_i b))) []) as [Hn|Hn].
      + destruct (sto_in_null b w2 I0 R2 M2 HM2 HF2 Hz2 R2_27 R2_19 R2_10 R2_11 R2_1 Hn A11)
          as (R' & M' & MS' & MF' & HM' & HF' & HV' & R'_25 & R'_8).
        rewrite (sto_back_out b _ Hm (lift_null back_stored_am b w2 (sto_am_leave (b_w b) w2 EN) Hn)),
          (ib_in_fst_nil (b_i b) Hn).
        exists R', M', pcb_leave.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS'))|].
        unfold ib_arm_post. split; [exact (ib_mframe_trans v _ _ _ MF2 MF')|].
        split; [reflexivity|]. split; [exists 0; exact HM'|]. split; [exact (IBFIX_L v R' HF')|]. split; [exact HV'|].
        split; [exact R'_25 | exact R'_8].
      + (* in() serves its bytes: the rerun *)
        destruct (b_i b) as [served bs] eqn:Ebi.
        destruct served; [cbn in Hn; contradiction|]. destruct bs as [|y bs']; [cbn in Hn; contradiction|].
        destruct (sto_rerun b I0 R2 M2 w2 (y :: bs') Hm HA EN E2 HM2 HF2 Hz2 R2_18 R2_21 R2_27 R2_19 R2_10 R2_11 R2_1
                    R2_8 Hb42 Hh2 Hbits2 ltac:(fold bb0; rewrite Bb; lia) Ebi ltac:(discriminate))
          as (R' & M' & pc' & MS' & POST).
        exists R', M', pc'. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS'))|].
        unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST). split; [|exact POST].
        exact (ib_mframe_trans v _ _ _ MF2 MF').
  Qed.
End Arm.
End FXG.
