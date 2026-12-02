(* ZIB_P, IbA_Tab15p (mmap-port): the P twin of               (       ): in() serves at TABLE's NEEDBITS(14)
   (tab_res_N, IbA_Stored5's sto_rerun's twin). The model reruns back_table_am on the refilled input; its NEEDBITS(14)
   first retakes the bytes the C already holds in hold (pulls), then goes on with in()'s bytes exactly as the C does.
   From in()'s entry to the ends of the rerun: CODELENS' entry, BAD (a0 = mode), or in() asked again (from NEEDBITS(14)
   or from the order loop: the in-call relation inc). P's in() call from NEEDBITS(14) carries s0 = bits and s9 = in()'s
   descriptor (IbA_Tab5p.tab_need's leave post); in() keeps both. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbPull6p IbMono6p IbMem6p IbMem7p
  IbMem8p IbA_Tab0p IbA_Tab1p IbA_Tab2p IbA_Tab3p IbA_Tab4p IbA_Tab5p IbA_TabMp IbA_TabM2p IbA_TabM3p
  IbA_Tab6p IbA_Tab7p IbA_Tab8p IbA_Tab9p IbA_Tab10p IbA_Tab11p IbA_Tab12p IbA_Tab13p IbA_Tab14p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

Section ResN.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis ITABLE : itable_run6p.

  (** in()'s entry, from either of TABLE's PULLs (ra = tab_R at NEEDBITS(14), tab_OR in the order loop) *)
  Definition inc (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (ra : Z) : Prop :=
    IBMEM v bx I0 M /\ IBFIX v R /\ ir_have (w_r (b_w bx)) = 0
    (* zlib 1.4 (                 , STATEMENT EDITS in this text, as IbA_Tab5p / Tab6p): put is s10 (x26), left
       s4 (x20); in the TABLE arm s9 is the constant 19 (1.3.1: in()'s descriptor) *)
    /\ getr R 26 = zw (bc_W v + ir_put (w_r (b_w bx))) /\ getr R 20 = zw (ir_left (w_r (b_w bx)))
    /\ getr R 10 = zw (bc_CP v) /\ getr R 11 = zw (bc_sp v - IB_FRAME + 128) /\ getr R 1 = zw ra
    /\ (ra = tab_R \/ ra = tab_OR).

  Lemma oll_inc : forall bx I0 R M, oll v bx I0 R M -> inc bx I0 R M tab_OR.
  Proof.
    intros bx I0 R M (HM & HF & _ & _ & _ & H0 & _ & _ & _ & _ & G27 & G19 & G10 & G11 & G1 & _ & _).
    unfold inc. auto 10.
  Qed.

  Lemma tab_res_N : forall (b : ibst) (I0 : Z) (R2 : bvmap 5 word) (M2 : word -> option byte) (w2 : iw) (bs : list Z),
    is_mode (w_s (b_w b)) = TABLE -> 0 <= ir_bits (w_r (b_w b)) <= 13 -> 0 <= ir_have (w_r (b_w b)) ->
    NEEDBITS_k 8 14 (b_w b) = ALeave w2 -> w2 = pulls (Z.to_nat (ir_have (w_r (b_w b)))) (b_w b) ->
    IBMEM v (bset_w b w2) I0 M2 -> IBFIX v R2 -> ir_have (w_r w2) = 0 ->
    getr R2 18 = zw (ir_hold (w_r w2)) -> getr R2 22 = zw (ir_bits (w_r w2)) ->
    getr R2 26 = zw (bc_W v + ir_put (w_r w2)) -> getr R2 20 = zw (ir_left (w_r w2)) ->
    getr R2 10 = zw (bc_CP v) -> getr R2 11 = zw (bc_sp v - IB_FRAME + 128) -> getr R2 1 = zw tab_R ->
    getr R2 8 = zw (ir_bits (w_r w2)) -> getr R2 25 = zw 19 ->
    0 <= ir_bits (w_r w2) <= 13 -> 0 <= ir_hold (w_r w2) < 2 ^ ir_bits (w_r w2) ->
    ir_bits (w_r w2) = ir_bits (w_r (b_w b)) + 8 * ir_have (w_r (b_w b)) ->
    b_i b = (false, bs) -> bs <> [] -> (forall j, 0 <= j < zlength bs -> 0 <= nth (Z.to_nat j) bs 0 < 256) ->
    mapped M2 (bc_sp v - IB_FRAME - 4096) 4096 ->
    match back_table_am (refill (b_w b) bs) with
    | ARun true w1 => exists R1 M1 I1, msteps DPImg.psegs (mkst R2 (zw AddrP.f_ib_in) M2 s6p_rom) (mkst R1 (zw pcb_cl) M1 s6p_rom)
        /\ ib_mframe v M2 M1 /\ clr v (mkB w1 (true, bs) (b_o b)) I1 R1 M1
    | ARun false w1 => exists R1 M1 I1, msteps DPImg.psegs (mkst R2 (zw AddrP.f_ib_in) M2 s6p_rom) (mkst R1 (zw pcb_disp) M1 s6p_rom)
        /\ ib_mframe v M2 M1 /\ IBMEM v (mkB w1 (true, bs) (b_o b)) I1 M1 /\ IBFIX v R1 /\ IBVARS v w1 R1
        /\ getr R1 10 = zw (is_mode (w_s w1))
    | ALeave w1 => exists R1 M1 I1 ra, msteps DPImg.psegs (mkst R2 (zw AddrP.f_ib_in) M2 s6p_rom) (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom)
        /\ ib_mframe v M2 M1 /\ inc (mkB w1 (true, bs) (b_o b)) I1 R1 M1 ra
    | ARet _ _ => False
    end.
  Proof.
    intros b I0 R2 M2 w2 bs Hm Hb0 Hhv0 EN E2 HM2 HF2 Hz2 R2_18 R2_21 R2_27 R2_19 R2_10 R2_11 R2_1 R2_8 R2_25 Hb2 Hh2
      Hbits2 Hbi Hne Hbytes Hcs.
    pose proof C as C'.
    destruct C' as [_ Csp _ CS CC _ _ DfS DfC _ _ _ _ DSC _ _ CI DIf _ _ _ _ _ _ _ _ NI _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CC as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3).
    destruct CS as (CS1 & CS2 & CS3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    pose proof HM2 as HM2'. destruct HM2' as [_ _ _ _ _ _ _ _ _ _ Mctx Minp _ _ _ MmF _ _ _ MmC _].
    destruct Mctx as (Cinp & Cinn & Csrv & _). cbn [bset_w b_i b_o] in Cinn, Csrv, Minp.
    rewrite Hbi in Cinn, Csrv, Minp. cbn [fst snd] in Cinn, Csrv, Minp.
    destruct (Minp eq_refl) as [Hlen _].
    pose proof HF2 as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4).
    unfold IB_FRAME in *.
    set (have0 := ir_have (w_r (b_w b))) in *.
    assert (Hh01 : 0 <= have0 <= 1).
    { lia. }
    set (h0 := Z.to_nat have0).
    assert (Eh0 : Z.of_nat h0 = have0) by (apply Z2Nat.id; lia).
    set (wr0 := refill (b_w b) bs).
    set (wr := pulls h0 wr0).
    assert (L1 : 1 <= zlength bs) by (destruct bs as [|y bs']; [contradiction|]; unfold zlength; cbn [length]; lia).
    (* the rerun's state against the C's *)
    assert (Er : erase wr = erase w2).
    { rewrite E2. apply pulls_erase; [reflexivity|]. intros i Hi.
      assert (N0 : ir_next (w_r wr0) = 0) by reflexivity.
      rewrite N0, Z.add_0_l. subst wr0. rewrite refill_old by lia. reflexivity. }
    assert (Ewr_have : ir_have (w_r wr) = zlength bs).
    { subst wr. rewrite pulls_have.
      - subst wr0. rewrite refill_have by lia. fold have0. lia.
      - subst wr0. rewrite refill_have by lia. fold have0. lia. }
    assert (Ewr_next : ir_next (w_r wr) = have0) by (subst wr; rewrite pulls_next; change (ir_next (w_r wr0)) with 0; lia).
    assert (Ewr_input : ic_input (w_c wr) = ic_input (w_c wr0)) by (subst wr; rewrite pulls_input; reflexivity).
    assert (Ewr_s : w_s wr = w_s (b_w b)) by (subst wr; rewrite pulls_s; reflexivity).
    assert (Ewr_p : ir_put (w_r wr) = ir_put (w_r (b_w b))) by (subst wr; rewrite pulls_put; reflexivity).
    assert (Ewr_l : ir_left (w_r wr) = ir_left (w_r (b_w b))) by (subst wr; rewrite pulls_left; reflexivity).
    assert (Ewr_h : ir_hold (w_r wr) = ir_hold (w_r w2)) by exact (erase_hold _ _ Er).
    assert (Ewr_b : ir_bits (w_r wr) = ir_bits (w_r w2)) by exact (erase_bits _ _ Er).
    assert (Ewr_byte : forall j, 0 <= j < zlength bs ->
                       arr_get (ic_input (w_c wr)) (ir_next (w_r wr) + j) = arr_get (arr_of_list bs) j).
    { intros j Hj. rewrite Ewr_input, Ewr_next. subst wr0. unfold have0. apply refill_new; lia. }
    assert (Bytes : forall j, 0 <= j < zlength bs -> 0 <= arr_get (arr_of_list bs) j < 256).
    { intros j Hj. rewrite arr_get_of_list_ib by lia. apply Hbytes. exact Hj. }
    (* in() serves bs *)
    destruct bs as [|x bs']; [contradiction|].
    assert (RET : ret_ok (zw tab_R)) by (unfold tab_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    assert (Hnpa : (bc_sp v - 240 + 128) mod 8 = 0).
    { apply (proj2 (Z.mod_divide _ 8 ltac:(lia))).
      destruct (proj1 (Z.mod_divide _ 16 ltac:(lia)) Csp3) as [kk Hkk]. exists (2 * kk - 14). lia. }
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
    pose proof HMr as HMr'. destruct HMr' as [_ _ _ _ _ _ _ Minr Mnxr _ _ _ _ _ _ _ _ _ _ _ _].
    cbn [b_w] in Minr, Mnxr. unfold IB_FRAME in Mnxr.
    rewrite Ewr_have in Minr.
    pose proof (Minr 0 ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r in Cby.
    rewrite (Z.add_0_r (bc_INP v - have0 + ir_next (w_r wr))), (Z.add_0_r (ir_next (w_r wr))) in Cby.
    assert (Hby : 0 <= arr_get (ic_input (w_c wr)) (ir_next (w_r wr)) < 256).
    { rewrite <- (Z.add_0_r (ir_next (w_r wr))), Ewr_byte by lia. apply Bytes. lia. }
    assert (Enx : bc_INP v - have0 + ir_next (w_r wr) = bc_INP v) by (rewrite Ewr_next; lia).
    (* the rerun's NEEDBITS(14): the first have0 trips are the pulls the C already did *)
    assert (HNch : NEEDBITS_k 8 14 wr0 = NEEDBITS_k (7 - h0) 14 (pull1 wr)).
    { replace 8%nat with (h0 + (8 - h0))%nat by lia.
      rewrite (needbits_k_pulls h0 (8 - h0) 14 wr0).
      - fold wr. replace (8 - h0)%nat with (S (7 - h0)) by lia.
        apply needbits_k_pull; [rewrite Ewr_b; lia | rewrite Ewr_have; lia].
      - intros i Hi.
        assert (Bw : ir_bits (w_r wr0) = ir_bits (w_r (b_w b))) by reflexivity.
        assert (Hw : ir_have (w_r wr0) = have0 + zlength (x :: bs'))
          by (subst wr0; rewrite refill_have by lia; reflexivity).
        rewrite pulls_bits, pulls_have; rewrite ?Bw, ?Hw; lia. }
    assert (Bin : forall j, 0 <= j < ir_have (w_r wr) -> 0 <= arr_get (ic_input (w_c wr)) (ir_next (w_r wr) + j) < 256).
    { intros j Hj. rewrite Ewr_have in Hj. rewrite Ewr_byte by lia. apply Bytes. lia. }
    pose proof (ibmem_pull1 v C (mkB wr (true, x :: bs') (b_o b)) (bc_INP v - have0) M3 HMr
                  ltac:(cbn [b_w]; rewrite Ewr_have; lia)) as HM4. cbn [b_w] in HM4. unfold IB_FRAME in HM4.
    assert (Ph : ir_hold (w_r (pull1 wr))
                 = ir_hold (w_r wr) + arr_get (ic_input (w_c wr)) (ir_next (w_r wr)) * 2 ^ ir_bits (w_r wr))
      by (apply tab_pull1_hold; [rewrite Ewr_h, Ewr_b; exact Hh2 | rewrite Ewr_b; lia | exact Hby]).
    assert (Pb : ir_bits (w_r (pull1 wr)) = ir_bits (w_r wr) + 8)
      by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; rewrite Ewr_b; lia).
    assert (Pv : ir_have (w_r (pull1 wr)) = zlength (x :: bs') - 1)
      by (unfold pull1; cbn [w_r wset_r ir_have]; rewrite Ewr_have; apply wrap32_id; lia).
    assert (Pin : forall j, 0 <= j < ir_have (w_r (pull1 wr)) ->
                  0 <= arr_get (ic_input (w_c (pull1 wr))) (ir_next (w_r (pull1 wr)) + j) < 256).
    { intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
      replace (ir_next (w_r wr) + 1 + j) with (ir_next (w_r wr) + (1 + j)) by lia.
      apply Bin. rewrite Ewr_have. lia. }
    assert (Ph2 : 0 <= ir_hold (w_r (pull1 wr)) < 2 ^ ir_bits (w_r (pull1 wr))).
    { rewrite Ph, Pb. rewrite Ewr_h, Ewr_b.
      pose proof (pull1_lt (ir_hold (w_r w2)) (ir_bits (w_r w2)) (arr_get (ic_input (w_c wr)) (ir_next (w_r wr)))
                    Hh2 ltac:(lia) Hby).
      assert (0 < 2 ^ ir_bits (w_r w2)) by (apply Z.pow_pos_nonneg; lia). nia. }
    assert (Mo : is_mode (w_s (pull1 wr)) = TABLE) by (cbn [pull1 w_s wset_r]; rewrite Ewr_s; exact Hm).
    assert (MF3 : ib_mframe v M2 M3).
    { subst M3. eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
      apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia. }
    set (M4 := wbytes M3 (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (bc_INP v - have0 + ir_next (w_r wr) + 1))) in *.
    assert (MF4 : ib_mframe v M2 M4).
    { eapply ib_mframe_trans; [exact MF3|]. subst M4. apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia. }
    assert (Hcs4 : mapped M4 (bc_sp v - IB_FRAME - 4096) 4096).
    { intros y Hy. destruct MF4 as (G4 & _). apply G4, Hcs, Hy. }
    rewrite tab_am_split. unfold NEEDBITS. fold wr0. rewrite HNch.
    set (bx := mkB wr (true, x :: bs') (b_o b)).
    assert (HF4p : forall R4, (forall q, reg_in q [10; 11; 18; 21; 22]%bv = false -> getr R4 q = getr R3 q) -> IBFIX v R4).
    { intros R4 FR4. unfold IBFIX. rewrite !FR4 by reflexivity. rewrite !FR3 by reflexivity. exact HF2. }
    (* T14 from the counts on the rerun's state after NEEDBITS(14), mapped to the rerun's outcome *)
    assert (T14 : forall (w3 : iw) (R5 : bvmap 5 word) (M5 : word -> option byte),
              msteps DPImg.psegs (mkst R2 (zw AddrP.f_ib_in) M2 s6p_rom) (mkst R5 (zw tab_E) M5 s6p_rom) -> ib_mframe v M2 M5 ->
              IBMEM v (bset_w bx w3) (bc_INP v - have0) M5 -> IBFIX v R5 -> IBVARS v w3 R5 -> getr R5 25 = zw 19 ->
              14 <= ir_bits (w_r w3) < 64 -> 0 <= ir_hold (w_r w3) < 2 ^ ir_bits (w_r w3) ->
              (forall j, 0 <= j < ir_have (w_r w3) -> 0 <= arr_get (ic_input (w_c w3)) (ir_next (w_r w3) + j) < 256) ->
              is_mode (w_s w3) = TABLE ->
              match tab_chk (tab_hw w3) with
              | ARun true w1 => exists R1 M1 I1, msteps DPImg.psegs (mkst R2 (zw AddrP.f_ib_in) M2 s6p_rom) (mkst R1 (zw pcb_cl) M1 s6p_rom)
                  /\ ib_mframe v M2 M1 /\ clr v (mkB w1 (true, x :: bs') (b_o b)) I1 R1 M1
              | ARun false w1 => exists R1 M1 I1, msteps DPImg.psegs (mkst R2 (zw AddrP.f_ib_in) M2 s6p_rom) (mkst R1 (zw pcb_disp) M1 s6p_rom)
                  /\ ib_mframe v M2 M1 /\ IBMEM v (mkB w1 (true, x :: bs') (b_o b)) I1 M1 /\ IBFIX v R1 /\ IBVARS v w1 R1
                  /\ getr R1 10 = zw (is_mode (w_s w1))
              | ALeave w1 => exists R1 M1 I1 ra, msteps DPImg.psegs (mkst R2 (zw AddrP.f_ib_in) M2 s6p_rom) (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom)
                  /\ ib_mframe v M2 M1 /\ inc (mkB w1 (true, x :: bs') (b_o b)) I1 R1 M1 ra
              | ARet _ _ => False
              end).
    { intros w3 R5 M5 MS5 MF5 HM5 HF5 HV5 G25 Hb5 Hh5 Hin5 Hm5.
      assert (Hcs5 : mapped M5 (bc_sp v - IB_FRAME - 4096) 4096).
      { intros y Hy. destruct MF5 as (G5 & _). apply G5, Hcs, Hy. }
      pose proof (tab_t14 v C ITABLE (bset_w bx w3) (bc_INP v - have0) R5 M5 HM5 HF5 HV5 G25 Hb5 Hh5 Hin5 Hm5 Hcs5) as P.
      cbn [b_w bset_w] in P.
      destruct (tab_chk (tab_hw w3)) as [[|] w1 | w1 | rc w1]; [| | | exact P].
      - destruct P as (R1 & M1 & MS1 & MF1 & CL). exists R1, M1, (bc_INP v - have0).
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS5 MS1)|].
        split; [exact (ib_mframe_trans v _ _ _ MF5 MF1)|]. exact CL.
      - destruct P as (R1 & M1 & MS1 & MF1 & HMb & HFb & HVb & Gb). exists R1, M1, (bc_INP v - have0).
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS5 MS1)|].
        split; [exact (ib_mframe_trans v _ _ _ MF5 MF1)|]. split; [exact HMb|]. split; [exact HFb|].
        split; [exact HVb | exact Gb].
      - destruct P as (R1 & M1 & MS1 & MF1 & HL). exists R1, M1, (bc_INP v - have0), tab_OR.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS5 MS1)|].
        split; [exact (ib_mframe_trans v _ _ _ MF5 MF1)|]. exact (oll_inc _ _ _ _ HL). }
    destruct (Z_le_gt_dec (ir_bits (w_r w2)) 5) as [B5|B6].
    - (* back to NEEDBITS(14)'s head *)
      destruct (tab_ret_h M3 R3 (bc_sp v - 240) (ir_hold (w_r wr)) (ir_bits (w_r wr)) (zlength (x :: bs'))
                  (bc_INP v - have0 + ir_next (w_r wr)) (arr_get (ic_input (w_c wr)) (ir_next (w_r wr)))
                  ltac:(rewrite FR3 by reflexivity; exact F2) ltac:(rewrite FR3 by reflexivity; rewrite Ewr_h; exact R2_18)
                  ltac:(rewrite FR3 by reflexivity; rewrite Ewr_b; exact R2_21)
                  ltac:(rewrite FR3 by reflexivity; rewrite Ewr_b; exact R2_8) R3_10
                  ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity)
                  ltac:(rewrite Ewr_h, Ewr_b; exact Hh2) ltac:(rewrite Ewr_b; lia) ltac:(lia) ltac:(rewrite Enx; lia) Hby
                  ltac:(rewrite Enx; clear - DIf Hlen L1 CI1 Csp1; lia) Mnxr Cby
                  ltac:(intros y Hy; subst M3; apply wbytes_grows, wbytes_grows, MmF; lia))
        as (R4 & MS4 & R4_18 & R4_21 & R4_10 & R4_20 & FR4).
      fold M4 in MS4.
      assert (HF4 : IBFIX v R4) by exact (HF4p R4 FR4).
      assert (HV4 : IBVARS v (pull1 wr) R4).
      { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R4_18|]. split; [exact R4_21|]. split; [exact R4_20|].
        rewrite !FR4 by reflexivity. rewrite !FR3 by reflexivity.
        change (ir_put (w_r (pull1 wr))) with (ir_put (w_r wr)). change (ir_left (w_r (pull1 wr))) with (ir_left (w_r wr)).
        rewrite (erase_put _ _ Er), (erase_left _ _ Er). split; [exact R2_27| exact R2_19]. }
      pose proof (tab_need v C (7 - h0) (bset_w bx (pull1 wr)) (bc_INP v - have0) R4 M4 HM4
                    HF4 HV4 ltac:(cbn [b_w bset_w]; rewrite Pb; exact R4_10)
                    ltac:(rewrite FR4 by reflexivity; rewrite FR3 by reflexivity; exact R2_25)
                    ltac:(cbn [b_w bset_w]; rewrite Pb, Ewr_b; lia) Ph2 Pin
                    ltac:(cbn [b_w bset_w]; rewrite Pb, Ewr_b; lia)) as P.
      cbn [b_w bset_w] in P.
      destruct (NEEDBITS_k (7 - h0) 14 (pull1 wr)) as [[] w3 | w3 | rc w3] eqn:EN3; [| | contradiction].
      + destruct P as (R5 & M5 & MS5 & MF5 & HM5 & HF5 & HV5 & G25' & Hh5 & Hb5 & Hin5 & Ks5 & Kp5 & Kl5).
        apply (T14 w3 R5 M5); [exact (msteps_trans DPImg.psegs _ _ _ MS3 (msteps_trans DPImg.psegs _ _ _ MS4 MS5))
                              | exact (ib_mframe_trans v _ _ _ MF4 MF5) | exact HM5 | exact HF5 | exact HV5 | exact G25' | lia
                              | exact Hh5 | exact Hin5 | rewrite Ks5; exact Mo].
      + destruct P as (R5 & M5 & MS5 & MF5 & HM5 & HF5 & Hz5 & E5 & R5_18 & R5_21 & R5_27 & R5_19 & R5_10 & R5_11 & R5_1
                       & R5_8 & R5_25 & Hb5 & Hh5 & Hbits5).
        exists R5, M5, (bc_INP v - have0), tab_R.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS3 (msteps_trans DPImg.psegs _ _ _ MS4 MS5))|].
        split; [exact (ib_mframe_trans v _ _ _ MF4 MF5)|].
        unfold inc. cbn [b_w]. split; [exact HM5|]. split; [exact HF5|]. split; [exact Hz5|].
        split; [exact R5_27|]. split; [exact R5_19|]. split; [exact R5_10|]. split; [exact R5_11|].
        split; [exact R5_1 | left; reflexivity].
    - (* the last byte: to the counts *)
      destruct (tab_ret_e M3 R3 (bc_sp v - 240) (ir_hold (w_r wr)) (ir_bits (w_r wr)) (zlength (x :: bs'))
                  (bc_INP v - have0 + ir_next (w_r wr)) (arr_get (ic_input (w_c wr)) (ir_next (w_r wr)))
                  ltac:(rewrite FR3 by reflexivity; exact F2) ltac:(rewrite FR3 by reflexivity; rewrite Ewr_h; exact R2_18)
                  ltac:(rewrite FR3 by reflexivity; rewrite Ewr_b; exact R2_21)
                  ltac:(rewrite FR3 by reflexivity; rewrite Ewr_b; exact R2_8) R3_10
                  ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity)
                  ltac:(rewrite Ewr_h, Ewr_b; exact Hh2) ltac:(rewrite Ewr_b; lia) ltac:(lia) ltac:(rewrite Enx; lia) Hby
                  ltac:(rewrite Enx; clear - DIf Hlen L1 CI1 Csp1; lia) Mnxr Cby
                  ltac:(intros y Hy; subst M3; apply wbytes_grows, wbytes_grows, MmF; lia))
        as (R4 & MS4 & R4_18 & R4_21 & R4_20 & FR4).
      fold M4 in MS4.
      rewrite (needbits_k_done (7 - h0) 14 (pull1 wr) ltac:(rewrite Pb, Ewr_b; lia)).
      apply (T14 (pull1 wr) R4 M4); [exact (msteps_trans DPImg.psegs _ _ _ MS3 MS4) | exact MF4 | exact HM4
                                     | exact (HF4p R4 FR4) | | rewrite FR4 by reflexivity; rewrite FR3 by reflexivity;
                                       exact R2_25 | rewrite Pb, Ewr_b; lia | exact Ph2 | exact Pin | exact Mo].
      unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R4_18|]. split; [exact R4_21|]. split; [exact R4_20|].
      rewrite !FR4 by reflexivity. rewrite !FR3 by reflexivity.
      change (ir_put (w_r (pull1 wr))) with (ir_put (w_r wr)). change (ir_left (w_r (pull1 wr))) with (ir_left (w_r wr)).
      rewrite (erase_put _ _ Er), (erase_left _ _ Er). split; [exact R2_27| exact R2_19].
  Qed.
End ResN.
