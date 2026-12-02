(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                             (9 patches). type_arm_C and type_arm composed over the both lemmas: left's cell 392 -> 376 (the statements' one change, a number); the both IBARM / IBVARS; in()'s return leg reads frame 472 on the memory after in(); the PULLBYTE's premise 0 < x is met by 0 < INP; type_join takes x17, x28 and left's cell carried across in()'s writes and the byte's store. The header's words are the template's and STALE. *)
(* ZIB_A, arm group Type (g-residue,           ): TYPE with last = 0, bits < 3, have = 0 on the dsl ASan image when
   in() serves bytes (type_arm_C, the twin of                             the head, the call, ib_in's run through
   IbInS6a.in_served_call, the PULLBYTE at +0x95c, the switch), and the TYPE arm in every case (type_arm).
   zlib 1.4 (unit-d           ): IBARM / IBVARS at 1.4; in() through s10 with in_desc from frame 432 and put saved
   in s6 (IbA_Type2a.type_nb_call); the PULLBYTE + 0x960 puts a2 back; type_join takes IBFIXL, s10 and s3, and put's
   bound, which type_arm now takes as a premise. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbInS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Typea. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section TypeC.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).

  (** last = 0, bits < 3, have = 0, in() serves bs <> []: the rerun on the refill pulls one byte, then the switch *)
  Lemma type_arm_C : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (bs : list Z),
    IBMEM v b I0 M -> IBARM v R -> IBVARS v (b_w b) R ->
    cell s6a_segs M (FA + 376) 8 (ir_left (w_r (b_w b))) ->
    is_mode (w_s (b_w b)) = TYPE -> is_last (w_s (b_w b)) = 0 ->
    0 <= ir_bits (w_r (b_w b)) < 3 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    ir_have (w_r (b_w b)) = 0 -> b_i b = (false, bs) -> bs <> [] ->
    (forall j, 0 <= arr_get (arr_of_list bs) j < 256) -> 0 <= ir_left (w_r (b_w b)) < 2 ^ 63 ->
    0 <= ir_put (w_r (b_w b)) <= bc_WN v ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TYPE)) M s6a_rom) (mkst R' (zw pcb_disp) M' s6a_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_disp.
  Proof.
    intros b I0 R M bs HM HA HV CL Hm Hl Hb Hh Hh0 Hbi Hne Hby Hlf Hput.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_d_fN v C) as DfN. pose proof (bx_d_fC v C) as DfC.
    unfold IB_SAVE, IB_NFR in *.
    assert (CST : IB_CSTK = 16384) by reflexivity.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    destruct HA as (HF & A27 & A19 & A12 & A10 & A18 & A17 & A28).
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4). pose proof HV as (V25 & V21 & V24).
    rewrite Hh0 in V24.
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    assert (Sh12 : cell s6a_segs M (shadow_of (S + 12)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    pose proof (bm_last _ _ _ _ HM) as Cl. rewrite Hl in Cl.
    (* the frame's left slot is apart from the ctx *)
    assert (DFC : bc_CP v + 48 <= FA \/ bc_sp v <= bc_CP v).
    { assert (P : forall x, bc_CP v <= x < bc_CP v + 48 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sC v C x Hx))) as H. lia. }
      pose proof (ptw_iv (bc_CP v) 48 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    destruct (bm_inp _ _ _ _ HM ltac:(rewrite Hbi; reflexivity)) as [Hlen _]. rewrite Hbi in Hlen. cbn [snd] in Hlen.
    assert (L1 : 1 <= zlength bs) by (destruct bs as [|x0 bs']; [contradiction | unfold zlength; cbn [length]; lia]).
    (* the head, the call, in()'s run, its return with have = |bs| *)
    destruct (type_pre0 RNG M R FA S F9
                ltac:(lia) ltac:(lia) ltac:(tj_fs) Sh12 ltac:(tj_fs) Cl
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R1 & MS1 & FR1).
    destruct (type_nb_call RNG M R1 FA (bc_NF v) (bc_CP v) (ir_bits (w_r (b_w b)))
                ltac:(rewrite FR1 by reflexivity; exact F9) ltac:(rewrite FR1 by reflexivity; exact A17)
                ltac:(rewrite FR1 by reflexivity; exact V21) ltac:(rewrite FR1 by reflexivity; exact V24)
                ltac:(rewrite FR1 by reflexivity; exact A28)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(tj_fs) ltac:(tj_fs)
                (fp_frame472 v RNG FP C))
      as (R2 & MS2 & R2_10 & R2_11 & R2_1 & FR2).
    destruct (in_served_call v C RNG FP ty_inret b I0 R2 M bs ret_inret HM
                ltac:(rewrite FR2, FR1 by reflexivity; exact F2) R2_10 R2_11 R2_1 Hbi Hne)
      as (R3 & MS3 & R3_10 & FR3).
    pose proof (ibmem_pull v b I0 M bs (bv_unsigned (zw ty_inret)) C HM Hh0 Hbi Hne) as HM2.
    (* BOTH (b3): the return leg reloads a7 from frame 472 (read on the memory after in()) and sets t3 *)
    destruct (type_inret_ok RNG (wbytes (wbytes (wbytes M (zw (bc_CSP v - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw ty_inret))))
                                            (zw (bc_CP v + 12)) (Z_to_le_bytes 4 1))
                                    (zw (bc_NF v + 32)) (Z_to_le_bytes 8 (bc_INP v)))
                R3 FA (bc_NF v) (zlength bs)
                ltac:(rewrite FR3, FR2, FR1 by reflexivity; exact F9) R3_10 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(apply (ib_fslot v _); [exact (bm_fr _ _ _ _ HM2)
                                           | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                (fp_frame472 v RNG FP C))
      as (R4 & MS4 & R4_24 & R4_17 & R4_28 & FR4).
    assert (Rest : rest_in (b_w b) = []) by (unfold rest_in; rewrite Hh0; reflexivity).
    set (w2 := refill (b_w b) bs) in *.
    assert (V2h : ir_have (w_r w2) = zlength bs) by (subst w2; unfold refill; rewrite Rest; reflexivity).
    assert (V2i : ic_input (w_c w2) = arr_of_list bs) by (subst w2; unfold refill; rewrite Rest; reflexivity).
    assert (V2n : ir_next (w_r w2) = 0) by reflexivity.
    assert (V2b : ir_bits (w_r w2) = ir_bits (w_r (b_w b))) by reflexivity.
    assert (V2o : ir_hold (w_r w2) = ir_hold (w_r (b_w b))) by reflexivity.
    (* the PULLBYTE from in()'s buffer *)
    pose proof (bm_in _ _ _ _ HM2) as Min2. pose proof (bm_next _ _ _ _ HM2) as Cnx2. cbn [b_w] in Min2, Cnx2.
    pose proof (Min2 0 ltac:(rewrite V2h; lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r in Cby.
    rewrite (Z.add_0_r (bc_INP v + ir_next (w_r w2))), (Z.add_0_r (ir_next (w_r w2))) in Cby.
    pose proof (bm_sh _ _ _ _ HM2) as (_ & _ & _ & _ & _ & _ & ZI2 & _).
    assert (L0 : 0 < bc_INN v) by lia.
    pose proof (ptw_iv (bc_INP v) (bc_INN v) (bc_NF v) 64 L0 ltac:(lia)
                  (fun y Hy => proj2 (proj2 (bx_d_sI v C y Hy)))) as DIN.
    assert (TI : bc_INP v + bc_INN v <= 2 ^ 47) by (clear - Am_I L0 CI1; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    assert (P4 : 2 ^ ir_bits (w_r w2) <= 4) by (apply (Z.pow_le_mono_r 2 _ 2); rewrite ?V2b; lia).
    assert (P0 : 0 < 2 ^ ir_bits (w_r w2)) by (apply Z.pow_pos_nonneg; rewrite ?V2b; lia).
    assert (Hh2 : 0 <= ir_hold (w_r w2) < 2 ^ ir_bits (w_r w2)) by (rewrite V2o, V2b; exact Hh).
    assert (Hby2 : 0 <= arr_get (ic_input (w_c w2)) (ir_next (w_r w2)) < 256) by (rewrite V2i; apply Hby).
    assert (Hov : ir_hold (w_r w2) + arr_get (ic_input (w_c w2)) (ir_next (w_r w2)) * 2 ^ ir_bits (w_r w2) < 2 ^ 64)
      by (clear - Hh2 P4 P0 Hby2; nia).
    assert (WN2 : forall y : word, bc_NF v + 32 <= bv_unsigned y < bc_NF v + 40 ->
                    wbytes (wbytes (wbytes M (zw (bc_CSP v - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw ty_inret))))
                                   (zw (bc_CP v + 12)) (Z_to_le_bytes 4 1))
                           (zw (bc_NF v + 32)) (Z_to_le_bytes 8 (bc_INP v)) y <> None)
      by (intros y Hy; apply (bm_map_N _ _ _ _ HM2); unfold IB_NFR; lia).
    destruct (type_pb_byte RNG _ R4 (bc_NF v) (bc_INP v + ir_next (w_r w2)) (ir_hold (w_r w2)) (ir_bits (w_r w2))
                (zlength bs) (arr_get (ic_input (w_c w2)) (ir_next (w_r w2))) (bc_INP v) (bc_INN v)
                R4_17
                ltac:(rewrite FR4, FR3, FR2, FR1 by reflexivity; exact F23)
                ltac:(rewrite FR4, FR3, FR2, FR1 by reflexivity; exact V25)
                ltac:(rewrite FR4, FR3, FR2, FR1 by reflexivity; exact V21) R4_24 R4_28
                ltac:(lia) ltac:(lia) ltac:(rewrite V2b; lia) ltac:(lia) Hby2 ltac:(lia) L0 TI
                ltac:(rewrite V2n; lia) ltac:(rewrite V2n; lia) Hov Am_I Am_N ltac:(lia) (ZI2 L0) Cnx2 Cby WN2
                (fp_nfslot v RNG FP) (fp_inp v RNG FP L0) (fp_shINP v RNG FP L0))
      as (R5 & MS5 & R5_25 & R5_21 & R5_24 & FR5).
    (* BOTH (b3): left's cell across in()'s three writes and the byte's store of next *)
    match type of MS5 with
    | mstepsF _ _ _ (mkst _ _ ?M5 _) =>
        assert (CL5 : cell s6a_segs M5 (FA + 376) 8 (ir_left (w_r (b_w b))))
          by (apply cell_write_other;
                [apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..] | ..]
                | ..];
              rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia)
    end.
    pose proof (ibmem_pull1 v C _ (bc_INP v) _ HM2 ltac:(cbn [b_w]; rewrite V2h; lia)) as HM1. cbn [b_w] in HM1.
    assert (Ph : ir_hold (w_r (pull1 w2))
                 = ir_hold (w_r w2) + arr_get (ic_input (w_c w2)) (ir_next (w_r w2)) * 2 ^ ir_bits (w_r w2)).
    { unfold pull1. cbn [w_r wset_r ir_hold]. unfold shl64. rewrite Z.shiftl_mul_pow2 by (rewrite ?V2b; lia).
      rewrite (wrap64_id (_ * _)) by (clear - Hh2 P4 P0 Hby2; nia). apply wrap64_id. clear - Hh2 P4 P0 Hby2; nia. }
    assert (Ph64 : 0 <= ir_hold (w_r (pull1 w2)) < 2 ^ 64)
      by (unfold pull1; cbn [w_r wset_r ir_hold]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range).
    assert (Pb : ir_bits (w_r (pull1 w2)) = ir_bits (w_r w2) + 8)
      by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; rewrite V2b; lia).
    assert (Pv : ir_have (w_r (pull1 w2)) = zlength bs - 1)
      by (unfold pull1; cbn [w_r wset_r ir_have]; rewrite V2h; apply wrap32_id; lia).
    assert (HF5 : IBFIXL v R5).
    { unfold IBFIXL. rewrite !FR5 by reflexivity. rewrite !FR4 by reflexivity. rewrite !FR3 by reflexivity.
      rewrite !FR2 by reflexivity. rewrite !FR1 by reflexivity. repeat split; assumption. }
    assert (HV5 : IBVARS v (pull1 w2) R5).
    { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R5_25|]. split; [exact R5_21 | exact R5_24]. }
    destruct (back_type_am_hdr w2 (pull1 w2) Hl (needbits3_pull w2 ltac:(rewrite V2b; lia) ltac:(rewrite V2h; lia))
                ltac:(rewrite Pb, V2b; lia) Ph64) as (w' & AM2 & Ec & Es & Eh & Eb & Enx & Ehv & Ept & Elf).
    destruct (type_join v C RNG FP _ (pull1 w2) (bc_INP v) R5 _ HM1 HF5
                ltac:(rewrite FR5 by reflexivity; exact R4_17) ltac:(rewrite FR5 by reflexivity; exact R4_28)
                CL5 HV5
                Hl ltac:(rewrite Pb, V2b; lia) Ph64 Hlf Hput w' Ec Es Eh Eb Enx Ehv Ept Elf)
      as (R' & M' & MS6 & MF & HM' & HH' & HV' & HC').
    exists R', M'.
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3
                     (mstepsF_trans s6a_segs RNG _ _ _ MS4 (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6)))))|].
    rewrite (back_step_type_refill b bs w' Hm (back_type_am_leave (b_w b) Hl Hb Hh0) Hbi Hne AM2).
    unfold ib_arm_post.
    split; [eapply (ib_mframe_trans v); [| exact MF]; clear - CST CC'1 CC'2 CC1 CC2 CNF1 CNF2; tj_mf|].
    split; [reflexivity|]. split; [exists (bc_INP v); exact HM'|].
    exact (conj HH' (conj HV' HC')).
  Qed.

  (** ** The TYPE arm, every case: one back_step at TYPE, from the arm's entry to the dispatch or to inf_leave *)
  Lemma type_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBARM v R -> IBVARS v (b_w b) R ->
    cell s6a_segs M (FA + 376) 8 (ir_left (w_r (b_w b))) ->
    is_mode (w_s (b_w b)) = TYPE -> 0 <= is_last (w_s (b_w b)) < 2 ^ 31 ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    0 <= ir_left (w_r (b_w b)) < 2 ^ 63 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    (forall j, 0 <= arr_get (arr_of_list (snd (b_i b))) j < 256) -> zlength (snd (b_i b)) < 2 ^ 31 ->
    (* zlib 1.4 (unit-d           ): put's bound, for a2 = W + put through the switch (IbA_Type4a.type_join) *)
    0 <= ir_put (w_r (b_w b)) <= bc_WN v ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TYPE)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HA HV CL Hm Hl Hb Hh Hlf Hin Hbs Hbl Hput.
    assert (H64 : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hh|]. apply Z.pow_le_mono_r; lia. }
    destruct (Z.eq_dec (is_last (w_s (b_w b))) 0) as [L0|L1].
    2:{ destruct (type_arm_last v C RNG FP b I0 R M HM HA HV CL Hm ltac:(lia) H64 Hb Hlf) as (R' & M' & MS & P).
        exists R', M', pcb_disp. split; [exact MS | exact P]. }
    destruct (Z_lt_le_dec (ir_bits (w_r (b_w b))) 3) as [B3|B3].
    2:{ destruct (type_arm_A v C RNG FP b I0 R M HM HA HV CL Hm L0 H64 ltac:(lia) Hlf Hput) as (R' & M' & MS & P).
        exists R', M', pcb_disp. split; [exact MS | exact P]. }
    pose proof (bm_inrng _ _ _ _ HM) as (Hv0 & _).
    destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [V0|V1].
    2:{ pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
        destruct (type_arm_B v C RNG FP b I0 R M HM HA HV CL Hm L0 ltac:(lia) Hh ltac:(lia) Hby Hlf Hput)
          as (R' & M' & MS & P).
        exists R', M', pcb_disp. split; [exact MS | exact P]. }
    destruct (b_i b) as [[|] [|x bs]] eqn:Ebi.
    4:{ destruct (type_arm_C b I0 R M (x :: bs) HM HA HV CL Hm L0 ltac:(lia) Hh V0 Ebi ltac:(discriminate)
                   ltac:(intros j; specialize (Hbs j); rewrite ?Ebi in Hbs; exact Hbs) Hlf Hput) as (R' & M' & MS & P).
        exists R', M', pcb_disp. split; [exact MS | exact P]. }
    all: destruct (type_arm_C0 v C RNG FP b I0 R M HM HA HV CL Hm L0 ltac:(lia) V0 Hlf ltac:(rewrite Ebi; reflexivity)
                     ltac:(rewrite Ebi; rewrite ?Ebi in Hbl; exact Hbl)) as (R' & M' & MS & P);
         exists R', M', pcb_leave; split; [exact MS | exact P].
  Qed.
End TypeC.
End FXG.
