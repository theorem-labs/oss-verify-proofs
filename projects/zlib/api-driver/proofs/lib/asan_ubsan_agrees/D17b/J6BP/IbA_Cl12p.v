(* ZIB_P, IbA_Cl12p (mmap-port): the P twin of              (       ): CODELENS's repeat end over the relation, shared by
   16 / 17 / 18, on IbA_Cl6p's walks. From the repeat's check (+0x83c, len in a0, copy in a3; s1 may still be the PULL's
   bit counter and s8 here.bits, so only IBFIXK holds there: +0x83c reloads strm from FR + 0 and sets s8 = 24): too many
   lengths is "invalid bit length repeat" through +0x8d0 / +0x124 to the dispatch (cl_tail_rel's false case), else the
   fill and the loop's head or end, against cl_end. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbMem6p IbMem7p IbMem8p IbIn6p IbA_Cl1p
  IbA_Cl2p IbA_Cl3p IbA_Cl6p IbA_ClMp IbA_Cl9p IbA_Cl11p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section ClTail.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0x620 .. + 0x7f0, + 0xf54):
     a repeat code's PULL counts the bits in s1 and keeps its bound in s0; `out` is spilled at 16(sp) by the arm's
     entry and comes back at NEEDBITS's end (IbA_Cl3p.cl_K is past the reload), s0 = state + 160 comes back from
     72(sp) in the repeat's check; strm (s11) and state->lens (s8) are never touched. So IBFIXK is IBFIX but s1
     (seven parts; 1.3.1: IBFIX but strm and s8), IBFIXK_fix takes `x9 = out` alone, the in() refusal leaves
     through + 0xf54 (which reloads out), and cl_tail_rel takes `x9 = out` where 1.3.1 had in()'s descriptor in
     s9, and gives `x8 = S + 160` *)
  (** the registers fixed through a repeat code: IBFIX but s1 (the PULL's bit counter) *)
  Definition IBFIXK (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (bc_sp v - IB_FRAME) /\ getr R 19 = zw (bc_S v) /\ getr R 23 = zw AddrP.f_ib_in
    /\ getr R 27 = zw (bc_ZP v) /\ getr R 24 = zw (bc_S v + 168)
    /\ getr R 3 = getr (bc_R0 v) 3 /\ getr R 4 = getr (bc_R0 v) 4.
  Lemma IBFIXL_K : forall R, IBFIXL v R -> IBFIXK R.
  Proof. intros R (F2 & F26 & F22 & F9 & (F23 & F24) & F3 & F4). unfold IBFIXK. auto 8. Qed.
  Lemma IBFIXK_fix : forall R, IBFIXK R -> getr R 9 = zw AddrP.f_ib_out -> IBFIX v R.
  Proof. intros R (F2 & F26 & F22 & F27 & F23 & F3 & F4) F9. unfold IBFIX. auto 9. Qed.

  (* in() over the ctx when it answers nothing (IbIn6p.in_null_call, a Local Lemma there: the same proof) *)
  Local Lemma in_null_call_k : forall (ra : Z) (bx : ibst) (w : iw) (I : Z) (R : bvmap 5 word)
                                      (M : word -> option byte),
    ret_ok (zw ra) -> IBMEM v (bset_w bx w) I M ->
    getr R 10 = zw (bc_CP v) -> getr R 11 = zw (bc_sp v - IB_FRAME + 128) -> getr R 1 = zw ra ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R2, msteps DPImg.psegs (mkst R (zw AddrP.f_ib_in) M s6p_rom) (mkst R2 (zw ra) M s6p_rom)
      /\ getr R2 10 = zw 0 /\ (forall k, reg_in k [10; 12; 13; 14]%bv = false -> getr R2 k = getr R k).
  Proof.
    intros ra bx w I R M RET HM G10 G11 G1 Hn Hz.
    pose proof C as C'.
    destruct C' as [_ Csp _ _ CC _ _ _ _ _ _ _ _ _ _ _ CI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CC as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3).
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ _ _ _ Mctx _ _ _ _ MmF _ _ _ MmC _].
    destruct Mctx as (Cinp & Cinn & Csrv & _). cbn [bset_w b_i b_o] in Cinn, Csrv.
    unfold IB_FRAME in *.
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
    exists R2. split; [exact MS2|]. split; [exact R2_10 | exact FR2].
  Qed.

  (* IbIn6p.ib_in_null_at_s1's shape over the exit + 0xf54 (IbLib6p.in_fail_s1o_run): out alone was spilled *)
  Lemma ib_in_null_at_s1o : forall (ra : Z) (bx : ibst) (w : iw) (I : Z) (R : bvmap 5 word)
                                   (M : word -> option byte),
    ret_ok (zw ra) ->
    (forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
       exists R0', msteps DPImg.psegs (mkst R0 (zw ra) M0 s6p_rom)
                     (mkst R0' (zw (addr! (AddrP.f_inflateBack + 0xf54))) M0 s6p_rom)
                   /\ (forall q, reg_in q [21]%bv = false -> getr R0' q = getr R0 q)) ->
    IBMEM v (bset_w bx w) I M -> cell DPImg.psegs M (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out ->
    IBFIXK R -> ir_have (w_r w) = 0 -> getr R 20 = zw (ir_left (w_r w)) ->
    getr R 10 = zw (bc_CP v) -> getr R 11 = zw (bc_sp v - IB_FRAME + 128) -> getr R 1 = zw ra ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R' M', msteps DPImg.psegs (mkst R (zw AddrP.f_ib_in) M s6p_rom) (mkst R' (zw pcb_leave) M' s6p_rom)
      /\ ib_mframe v M M'
      /\ IBMEM v (mkB (set_ret (null_in w) Z_BUF_ERROR) (b_i bx) (b_o bx)) 0 M' /\ IBFIXL v R'
      /\ IBVARSL v (set_ret (null_in w) Z_BUF_ERROR) R'
      /\ getr R' 25 = zw (ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR)))
      /\ getr R' 8 = zw (if ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR)) =? Z_STREAM_END then 1 else 0).
  Proof.
    intros ra bx w I R M RET RF HM C16 (F2 & F26 & F22 & F27 & F23 & F3 & F4) Hh0 G19 G10 G11 G1 Hn Hz.
    pose proof C as C'.
    destruct C' as [_ Csp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MmF _ _ _ _ _].
    destruct (in_null_call_k ra bx w I R M RET HM G10 G11 G1 Hn Hz) as (R2 & MS2 & R2_10 & FR2).
    destruct (RF M R2 R2_10) as (R3 & MS3 & FR3).
    unfold IB_FRAME in *.
    destruct (in_fail_s1o_run M R3 (bc_sp v - 240) AddrP.f_ib_out
                ltac:(rewrite FR3, FR2 by reflexivity; exact F2) ltac:(lia)
                ltac:(rewrite Zminus_mod, Csp3; reflexivity)
                ltac:(vm_compute; split; [discriminate | reflexivity]) C16 ltac:(intros x Hx; apply MmF; lia))
      as (R4 & MS4 & R4_20 & R4_8 & R4_25 & R4_9 & FR4).
    exists R4, (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 0)).
    split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 (msteps_trans DPImg.psegs _ _ _ MS3 MS4))|].
    split; [apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia|].
    split; [pose proof (ibmem_null v C (bset_w bx w) I M Z_BUF_ERROR HM) as P; unfold IB_FRAME in P; exact P|].
    split.
    { unfold IBFIXL, IB_FRAME.
      split; [rewrite FR4, FR3, FR2 by reflexivity; exact F2|].
      split; [rewrite FR4, FR3, FR2 by reflexivity; exact F26|].
      split; [rewrite FR4, FR3, FR2 by reflexivity; exact F22|].
      split; [rewrite FR4, FR3, FR2 by reflexivity; exact F27|].
      split; [split; [rewrite FR4, FR3, FR2 by reflexivity; exact F23 | exact R4_9]|].
      split; [rewrite FR4, FR3, FR2 by reflexivity; exact F3 | rewrite FR4, FR3, FR2 by reflexivity; exact F4]. }
    split.
    { unfold IBVARSL. cbv zeta.
      cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have ir_put ir_left].
      split; [exact R4_20|]. rewrite FR4, FR3, FR2 by reflexivity; exact G19. }
    split; [rewrite R4_25; reflexivity| rewrite R4_8; reflexivity].
  Qed.

  (** in() gives nothing at a repeat code's call, whose failed return reaches the exit + 0xf54 (out reloaded from
      FR + 16, s1 having been the PULL's bit counter): inf_leave *)
  Lemma ib_null_post_s1 : forall (A : Type) (ra : Z) (bx : ibst) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    ret_ok (zw ra) ->
    (forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
       exists R0', msteps DPImg.psegs (mkst R0 (zw ra) M0 s6p_rom)
                     (mkst R0' (zw (addr! (AddrP.f_inflateBack + 0xf54))) M0 s6p_rom)
                   /\ (forall q, reg_in q [21]%bv = false -> getr R0' q = getr R0 q)) ->
    IBMEM v bx I M -> cell DPImg.psegs M (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out -> IBFIXK R ->
    ir_have (w_r (b_w bx)) = 0 -> getr R 20 = zw (ir_left (w_r (b_w bx))) ->
    getr R 10 = zw (bc_CP v) -> getr R 11 = zw (bc_sp v - IB_FRAME + 128) -> getr R 1 = zw ra ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R' M', msteps DPImg.psegs (mkst R (zw AddrP.f_ib_in) M s6p_rom) (mkst R' (zw pcb_leave) M' s6p_rom)
      /\ ib_arm_post v (BOut A (mkB (set_ret (null_in (b_w bx)) Z_BUF_ERROR) (b_i bx) (b_o bx))) M R' M' pcb_leave.
  Proof.
    intros A ra bx I R M RET RF HM C0 HFK H0 G19 G10 G11 G1 Hn Hz.
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I M) by (destruct bx; exact HM).
    destruct (ib_in_null_at_s1o ra bx (b_w bx) I R M RET RF HMw C0 HFK H0 G19 G10 G11 G1 Hn Hz)
      as (R' & M' & MS & MF & HM' & HF' & HV' & G25 & G8).
    exists R', M'. split; [exact MS|]. unfold ib_arm_post. split; [exact MF|].
    split; [reflexivity|]. split; [exists 0; exact HM'|]. split; [exact HF'|]. split; [exact HV'|].
    split; [exact G25 | exact G8].
  Qed.

  (** the repeat's check onwards, against cl_end (Some (len, copy)) *)
  Lemma cl_tail_rel : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (len copy : Z),
    let w3 := b_w bx in let s3 := w_s w3 in
    IBMEM v bx I0 M -> IBFIXK R -> IBVARS v w3 R -> getr R 9 = zw AddrP.f_ib_out ->
    cell DPImg.psegs M (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out ->
    getr R 10 = zw len -> getr R 13 = zw copy -> 0 <= len < 65536 -> 3 <= copy <= 138 ->
    clcells v s3 M -> 257 <= is_nlen s3 <= 286 -> 1 <= is_ndist s3 <= 30 ->
    0 <= is_have s3 < is_nlen s3 + is_ndist s3 ->
    match cl_end (Some (len, copy)) w3 with
    | ARun true w' => exists R1 M1 pc1, msteps DPImg.psegs (mkst R (zw cl_K) M s6p_rom) (mkst R1 (zw pc1) M1 s6p_rom)
        /\ ib_mframe v M M1
        /\ pc1 = (if is_have (w_s w') <? is_nlen (w_s w') + is_ndist (w_s w') then cl_H else cl_X)
        /\ IBMEM v (bset_w bx w') I0 M1 /\ IBFIX v R1 /\ IBVARS v w' R1 /\ getr R1 12 = zw (is_nlen (w_s w'))
        /\ getr R1 8 = zw (bc_S v + 160) /\ cell DPImg.psegs M1 (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out
        /\ clcells v (w_s w') M1 /\ w_r w' = w_r w3 /\ w_c w' = w_c w3 /\ is_mode (w_s w') = is_mode s3
    | ARun false w' => exists R1 M1, msteps DPImg.psegs (mkst R (zw cl_K) M s6p_rom) (mkst R1 (zw pcb_disp) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx w') I0 M1 /\ IBFIX v R1 /\ IBVARS v w' R1
        /\ getr R1 10 = zw (is_mode (w_s w'))
    | _ => False
    end.
  Proof.
    intros bx I0 R M len copy w3 s3 HM HF HV G25 C0 G10 G13 Hl Hc (C132 & C136 & C140 & C104 & C120) Hnl Hnd Hh.
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS _ _ DfZ _ _ _ DZS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3). destruct CZ as (CZ1 & CZ2 & CZ3).
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr _ MmZ MmS _ _ _].
    destruct Mfr as (_ & _ & _ & _ & F96 & _ & _ & _ & _ & F72 & _).
    pose proof HF as (F2 & F26 & F22 & F27 & F23 & F3 & F4).
    unfold IB_FRAME in *.
    destruct (Z_lt_le_dec (is_nlen s3 + is_ndist s3) (is_have s3 + copy)) as [Hbad|Hok].
    - rewrite (end_bad len copy w3 Hbad).
      destruct (cl_rep_bad M R (bc_sp v - 240) (bc_S v) (bc_ZP v) (is_have s3) (is_nlen s3) (is_ndist s3) copy F2 F26 G13
                  F27
                  ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 ltac:(lia) CZ3
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hbad ltac:(clear - DZS; lia) ltac:(clear - DfZ; lia)
                  F72 F96 C140 C132 C136 ltac:(intros x Hx; apply MmZ; lia) ltac:(intros x Hx; apply MmS; lia))
        as (R1 & MS & R1_8 & R1_10 & FR1).
      pose proof (ibmem_gobad v C bx I0 M MSG_invalid_bit_length_repeat HM) as HM1.
      change (ib_msg_addr MSG_invalid_bit_length_repeat) with AddrP.a_inflateBack_9 in HM1.
      exists R1. eexists. split; [exact MS|].
      split; [eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia];
              apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia|].
      split; [exact HM1|].
      split; [apply IBFIXK_fix; [unfold IBFIXK; rewrite !FR1 by reflexivity; exact HF
                                | rewrite FR1 by reflexivity; exact G25]|].
      split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV|].
      exact R1_10.
    - rewrite (end_ok len copy w3 Hok).
      change (w_s w3) with s3. rewrite (rep_fillf_eq copy len s3 ltac:(lia) ltac:(lia) ltac:(lia)).
      destruct (cl_rep_start M R (bc_sp v - 240) (bc_S v) (is_have s3) (is_nlen s3) (is_ndist s3) copy F2 F26
                  G13 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hok F72 C140 C132 C136)
        as (R1 & MS1 & R1_8 & R1_11 & R1_12 & R1_14 & R1_13 & FR1).
      assert (HF1 : IBFIX v R1)
        by (apply IBFIXK_fix; [unfold IBFIXK; rewrite !FR1 by reflexivity; exact HF
                              | rewrite FR1 by reflexivity; exact G25]).
      assert (HL : flr v bx I0 R1 M w3 len 0 (Z.to_nat copy)).
      { unfold flr. fold s3. cbn [fillL].
        split; [apply (ibmem_same v bx I0 M _ HM); try reflexivity; repeat split|].
        split; [exact HF1|].
        split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV|].
        split; [exact R1_8|]. split; [exact C0|].
        split; [rewrite R1_11; f_equal; lia|]. split; [rewrite R1_14; f_equal; lia|].
        split; [rewrite FR1 by reflexivity; exact G10|]. split; [exact R1_13|]. split; [exact R1_12|].
        split; [exact Hl|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [exact C132|]. split; [exact C136|]. split; [exact C104 | exact C120]. }
      destruct (cl_fill_rel v C (Z.to_nat copy) 0 bx I0 R1 M w3 len HL)
        as (R2 & M2 & pc2 & MS2 & MF2 & Epc & HM2 & HF2 & HV2 & FR2 & CC2 & C02).
      cbv zeta in *. fold s3 in Epc, HM2, CC2.
      replace (Z.of_nat (0 + Z.to_nat copy)) with copy in Epc, HM2, CC2 by lia.
      replace (0 + Z.to_nat copy)%nat with (Z.to_nat copy) in HM2, CC2 by lia.
      exists R2, M2, pc2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
      split; [exact MF2|].
      split; [rewrite Epc; reflexivity|].
      split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|].
      split; [rewrite FR2 by reflexivity; exact R1_12|].
      split; [rewrite FR2 by reflexivity; exact R1_8|]. split; [exact C02|].
      split; [exact CC2 | split; [reflexivity | split; reflexivity]].
  Qed.
End ClTail.
