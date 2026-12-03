(*                           (api r2          ASAN, pin                     , lps         ): the MACHINE WALKS of row A_V4_SUB14
   (V_check_stmtA 2 "count", entry A_V_stmts.A_V_COUNT = target_run+0x2a58, and 5 "slot", A_V_SLOT = target_run+0x2a04;
   statement D17b/DUA/Tr2/Seg/A_V_stmts.v of              ),                    Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_V4_SUB14_walk.
   Route: the 11-15 ASan walks         D17b/DUA/Sp/A_tr_V2A.v A_tr_VCN (count) and A_tr_VSL (slot) in           's relabelled
   base relabel/e7/D17b/DUA/Tr2/Sp/A_tr_V2A.v (replay 0), the same steps, on the r2 ASan code (my dis/tr_asan.dis, notes
                  ). r2 changes: the four counter pointers of the count arm sit at S1+504 (sel 0, &V.steps), S1+384 (sel 1,
   &V.n_ok), S1+24 (sel 2, &V.n_liberr), S1+416 (sel 3, &V.n_skip) (11-15: 480 / 384 / 16 / 408); every exit of the arm has
   s4 = 1 (the r2 code sets it on the short path too). Shared r2 pieces imported, not rewritten:       D17b/DUA/Tr2/Pf/A_tr_VCMP
   (                A_TR_VCMP3 = target_run+0x4bb8, the count compare site) and A_S06_VOP_wH (A_TR_VS0 +0x2ab4, A_TR_VUJ +0x4be0).
   Every shadow byte read is a zero shadow (shz0 of the payload / of V): the `beqz` is taken; no __asan_report site is reached.
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import A_u16.   (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_S06_VOP_wH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_tr_VCMP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_TR_VCMP3 : Z := A_tr_VCMP.A_TR_VCMP3.   (** target_run+0x4bb8: after the count line, bne s2,s3 *)
Definition A_TR_VCMP4 : Z := (addr! (AddrA.f_target_run + 0x4a20)).   (** after the slot line: bne s3,s2 (11-15 A_tr_V2A.v A_TR_VCMP4) *)

(** the count arm's counter by sel (dsl.h: steps / ok / liberr / skip) (11-15 A_tr_V2A.v count_gotA) *)
Definition count_gotA (sel : Z) (v : vmc) : Z :=
  if sel =? 0 then mv_steps v else if sel =? 1 then mv_n_ok v else if sel =? 2 then mv_n_liberr v else mv_n_skip v.

(** an inline u32 read: the four bytes as the machine combines them (11-15 A_tr_V2A.v lor4V) *)
Lemma lor4V : forall b0 b1 b2 b3, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  Z.lor (Z.lor (Z.land (Z.shiftl b1 8) 18446744073709551615) b0)
        (Z.land (Z.shiftl (Z.lor (Z.land (Z.shiftl b3 8) 18446744073709551615) b2) 16) 18446744073709551615)
  = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3.
Proof.
  intros b0 b1 b2 b3 H0 H1 H2 H3.
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  rewrite !Z.shiftl_mul_pow2 by lia.
  rewrite (Z.mod_small (b1 * 2 ^ 8)) by lia. rewrite (Z.mod_small (b3 * 2 ^ 8)) by lia.
  rewrite (lor_pow2 8 b0 b1) by lia. rewrite (lor_pow2 8 b2 b3) by lia.
  rewrite (Z.mod_small ((b2 + b3 * 2 ^ 8) * 2 ^ 16)) by lia.
  rewrite Z.lor_comm. rewrite (lor_pow2 16 (b0 + b1 * 2 ^ 8) (b2 + b3 * 2 ^ 8)) by lia.
  lia.
Qed.

Section TrV4A.
  Context {rc : runConstT}.

  (** ** V_count, target_run+0x2a58 (11-15 A_tr_V2A.v A_tr_VCN l.248): "if (avail < 5) short-line else { sel = u8; want = u32;
      if (sel > 3) unknown-line else line(sel, want, counter[sel], want == counter[sel]) }", the five operand bytes read inline,
      each after its (zero) shadow byte *)
  Lemma A_tr_VCN : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V SHF : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> V mod 8 = 0 ->
    VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> u8ro psegs m (mv_prog v) payload ->
    Z.of_nat (length payload) = mv_prog_len v -> mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
    0 <= mv_prog v -> mv_prog v + mv_prog_len v <= 2^47 -> (mv_prog v + mv_prog_len v <= V \/ V + VSIZE <= mv_prog v) ->
    shz0 psegs m (mv_prog v) (mv_prog_len v) -> shz0 psegs m V VSIZE -> amem_rng V VSIZE ->
    V + VSIZE <= S1 -> S1 + 704 <= 2^47 ->
    rw_cells psegs m (S1 + 504) [C8 (Z_to_bv 64 (V + 80))] ->
    rw_cells psegs m (S1 + 384) [C8 (Z_to_bv 64 (V + 88))] ->
    rw_cells psegs m (S1 + 24) [C8 (Z_to_bv 64 (V + 96))] ->
    rw_cells psegs m (S1 + 416) [C8 (Z_to_bv 64 (V + 104))] ->
    rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) -> rng RNG (mv_prog v) (mv_prog_len v) ->
    rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG S1 672 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    let sel := zbyte_at payload (mv_pc v) in
    let want := zbyte_at payload (mv_pc v + 1) + 256 * zbyte_at payload (mv_pc v + 2)
                + 65536 * zbyte_at payload (mv_pc v + 3) + 16777216 * zbyte_at payload (mv_pc v + 4) in
    (* short *)
    (forall y10 y12 : word, mv_frame_end v - mv_pc v <= 4 ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF x1 x5 x6 x7 y10 (Z_to_bv 64 AddrA.d_dsl____str__9)
                                     y12 (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v - 1)) (Z_to_bv 64 (mv_pc v))
                                     x16 x17 x18 x19 (Z_to_bv 64 1) x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_VS0) fc None m (seg_rom psegs))) ->
    (* sel unknown *)
    (forall (m' : word -> option byte) (y13 y14 y15 y16 : word), 4 < mv_frame_end v - mv_pc v -> 4 <= sel ->
       VAT psegs m' V (set_pc v (mv_pc v + 5)) -> munch [(V + 16, V + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF (Z_to_bv 64 A_TR_VUJ) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrA.d_dsl____str__10) (Z_to_bv 64 sel) y13 y14 y15 y16 x17
                                     x18 x19 (Z_to_bv 64 1) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    (* the want/got line *)
    (forall (m' : word -> option byte) (y16 : word), 4 < mv_frame_end v - mv_pc v -> sel < 4 ->
       VAT psegs m' V (set_pc v (mv_pc v + 5)) -> munch [(V + 16, V + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       let got := count_gotA sel v in
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF (Z_to_bv 64 A_TR_VCMP3) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrA.d_dsl____str__11) (Z_to_bv 64 sel) (Z_to_bv 64 want) (Z_to_bv 64 got)
                                     (Z_to_bv 64 (if want =? got then AddrA.d_dsl____str__7 else AddrA.d_dsl____str__8))
                                     y16 x17 (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 1) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF x1 x5 x6 x7 x10 (Z_to_bv 64 (mv_prog v)) x12
                                  (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v - 1)) (Z_to_bv 64 (mv_pc v))
                                  x16 x17 x18 x19 x20 x28 x29 x30 x31) F (Z_to_bv 64 A_V_stmts.A_V_COUNT) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB V8 V0 WF MI PB PL LE FEL P0 PPB SEP SZP SZV VAM VS1 S1B SL504 SL384 SL24 SL416
      RV RVS RP FPS RS1 RI sel want KS KU KN.
    unfold lregs0 in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 16, V + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
    pose proof (wf_prog_len v WF) as R4. pose proof (wf_steps v WF) as R5. pose proof (wf_n_ok v WF) as R6.
    pose proof (wf_n_liberr v WF) as R7. pose proof (wf_n_skip v WF) as R8.
    unfold zu64 in R1, R2, R3, R4, R5, R6, R7, R8.
    unfold A_V_stmts.A_V_COUNT.
    vat_open V0.
    (* sub ; li a2,4 ; bltu 4,avail *)
    zstep. zstep. zstep.
    destruct (Z.le_gt_cases (mv_frame_end v - mv_pc v) 4) as [LE4|GT4].
    - brF_f Br. clear Br. (* li s4,1 ; auipc ; add a1 ; j *) zstep. zstep. zstep. zstep. unfold A_TR_VS0 in KS. eapply KS. exact LE4.
    - brF_t Br. clear Br.
      (* the program's shadow (11-15 A_tr_VCN, as A_tr_VAL) *)
      pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
      pose proof SZP as SZPr. unfold shz0, shadow_of, SHB in SZPr.
      pose proof FPS as FPSr. unfold shadow_of, SHB in FPSr.
      set (NP := nshz (mv_prog v) (mv_prog_len v)) in *.
      assert (NPB : Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 < Z.of_nat NP).
      { unfold NP, nshz. rewrite Z2Nat.id; [lia|]. pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
      assert (HNP : Z.of_nat (length (repeat (Z_to_bv 8 0) NP)) = Z.of_nat NP) by (rewrite repeat_length; reflexivity).
      assert (NPv : Z.of_nat NP = Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 + 1).
      { unfold NP, nshz. rewrite Z2Nat.id; [reflexivity|].
        pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
      assert (SDJ : Z.shiftr (mv_prog v) 3 + 2147450880 + Z.of_nat NP <= V
                    \/ V + 648 <= Z.shiftr (mv_prog v) 3 + 2147450880).
      { rewrite NPv. clear - VAM P0 PPB PL FEL GT4 R1 R4. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        unfold amem_rng, HIGHMEM_LO, SHB, VSIZE in VAM. Z.div_mod_to_equations. lia. }
      pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia)) as M10.
      pose proof (shr3_mono (mv_prog v + mv_pc v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M20.
      pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 1)) ltac:(lia) ltac:(lia)) as M11.
      pose proof (shr3_mono (mv_prog v + (mv_pc v + 1)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M21.
      pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 2)) ltac:(lia) ltac:(lia)) as M12.
      pose proof (shr3_mono (mv_prog v + (mv_pc v + 2)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M22.
      pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 3)) ltac:(lia) ltac:(lia)) as M13.
      pose proof (shr3_mono (mv_prog v + (mv_pc v + 3)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M23.
      pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 4)) ltac:(lia) ltac:(lia)) as M14.
      pose proof (shr3_mono (mv_prog v + (mv_pc v + 4)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M24.
      (* V's shadow (81 zero bytes), apart from V *)
      assert (N81 : nshz V 648 = 81%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((V + 648 - 1) / 8 - V / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
      pose proof SZV as SZVr. unfold shz0 in SZVr. rewrite N81 in SZVr. unfold shadow_of, SHB in SZVr.
      pose proof RVS as RVSr. rewrite N81 in RVSr. unfold shadow_of, SHB in RVSr. change (Z.of_nat 81) with 81 in RVSr.
      assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
      assert (SVJ : Z.shiftr V 3 + 2147450880 + 81 <= V \/ V + 648 <= Z.shiftr V 3 + 2147450880).
      { clear - VAM V8. rewrite !Z.shiftr_div_pow2 by (unfold amem_rng in VAM; lia). change (2 ^ 3) with 8.
        unfold amem_rng, HIGHMEM_LO, SHB, VSIZE in VAM. Z.div_mod_to_equations. lia. }
      assert (SH80 : Z.shiftr (V + 80) 3 = Z.shiftr V 3 + 10)
        by (rewrite <- (shr3_add V 10) by (unfold amem_rng in VAM; lia); f_equal; lia).
      assert (SH88 : Z.shiftr (V + 88) 3 = Z.shiftr V 3 + 11)
        by (rewrite <- (shr3_add V 11) by (unfold amem_rng in VAM; lia); f_equal; lia).
      assert (SH96 : Z.shiftr (V + 96) 3 = Z.shiftr V 3 + 12)
        by (rewrite <- (shr3_add V 12) by (unfold amem_rng in VAM; lia); f_equal; lia).
      assert (SH104 : Z.shiftr (V + 104) 3 = Z.shiftr V 3 + 13)
        by (rewrite <- (shr3_add V 13) by (unfold amem_rng in VAM; lia); f_equal; lia).
      destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bs & NBs & ZBs).
      destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
      destruct (nth_error_in payload (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      destruct (nth_error_in payload (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
      destruct (nth_error_in payload (mv_pc v + 4) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
      (* target_run+0x2f28 sel: bltu pc,fe (taken) ; a6 = pc+1 ; a0 = prog + pc ; sd ; srl ; add ; lb ; beqz ; lbu a2 *)
      zstep. brF_t Br. clear Br.
      zstep. replace (mv_pc v - 1 + 2) with (mv_pc v + 1) by lia.
      zstep. zstep. zstep. zstep.
      unfold SHB.
      shz_rd SZPr (Z.shiftr (mv_prog v + mv_pc v) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) bs (wa (mv_prog v + mv_pc v)) PB NBs ltac:(lia) eq_refl) as RBs.
      zstep.
      (* +0x2f54 b0: bltu pc+1,fe (taken) ; a4 = pc+2 ; a0 = prog + pc+1 ; sd ; srl ; add ; lb ; beqz ; lbu a4 ; j +0x4a40 *)
      zstep. brF_t Br. clear Br.
      zstep. replace (mv_pc v - 1 + 3) with (mv_pc v + 2) by lia.
      zstep. zstep. zstep. zstep.
      shz_rd SZPr (Z.shiftr (mv_prog v + (mv_pc v + 1)) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 1) b0 (wa (mv_prog v + (mv_pc v + 1))) PB NB0 ltac:(lia) eq_refl) as RB0.
      zstep. zstep.
      (* +0x4a40 b1: ld pc ; bgeu ; a5 = pc+3 ; a0 = prog + pc+2 ; sd ; srl ; add ; lb ; beqz ; lbu a5 ; sll ; j +0x4aac *)
      zstep. zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep.
      shz_rd SZPr (Z.shiftr (mv_prog v + (mv_pc v + 2)) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 2) b1 (wa (mv_prog v + (mv_pc v + 2))) PB NB1 ltac:(lia) eq_refl) as RB1.
      zstep. zstep. zstep.
      (* +0x4aac b2: ld pc ; bgeu ; a6 = pc+4 ; ... ; lbu a6 ; j +0x4b18 *)
      zstep. zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep.
      shz_rd SZPr (Z.shiftr (mv_prog v + (mv_pc v + 3)) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 3) b2 (wa (mv_prog v + (mv_pc v + 3))) PB NB2 ltac:(lia) eq_refl) as RB2.
      zstep. zstep.
      (* +0x4b18 b3: ld pc ; bgeu ; a3 = pc+5 ; a0 = prog + pc+4 ; sd ; srl ; add ; lb ; beqz ; li s4,1 ; lbu a0 ; sll ; j +0x4bc8 *)
      zstep. zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep.
      shz_rd SZPr (Z.shiftr (mv_prog v + (mv_pc v + 4)) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 4) b3 (wa (mv_prog v + (mv_pc v + 4))) PB NB3 ltac:(lia) eq_refl) as RB3.
      zstep. zstep. zstep. zstep.
      lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (V1 : VAT psegs mx V (set_pc v (mv_pc v + 5))) by (vat_close; eassumption) end.
      pose proof (bv_unsigned_in_range 8 bs) as BRs.
      pose proof (bv_unsigned_in_range 8 b0) as BR0. pose proof (bv_unsigned_in_range 8 b1) as BR1.
      pose proof (bv_unsigned_in_range 8 b2) as BR2. pose proof (bv_unsigned_in_range 8 b3) as BR3.
      unfold bv_modulus in BRs, BR0, BR1, BR2, BR3. change (2 ^ Z.of_N 8) with 256 in BRs, BR0, BR1, BR2, BR3.
      fold sel in ZBs. rewrite <- ZBs.
      (* +0x4bc8 li a1,4 ; bltu sel,4 *)
      zstep. zstep.
      destruct (Z.lt_ge_cases sel 4) as [S4|S4].
      + brF_t Br. clear Br.
        (* +0x4be4 or ; or ; sll ; or -> want (s2) *)
        zstep. zstep. zstep. zstep.
        rewrite (lor4V (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) (bv_unsigned b3)) by lia.
        replace (bv_unsigned b0 + 256 * bv_unsigned b1 + 65536 * bv_unsigned b2 + 16777216 * bv_unsigned b3) with want
          by (unfold want; rewrite ZB0, ZB1, ZB2, ZB3; reflexivity).
        assert (WR : 0 <= want < 2^32) by (unfold want; rewrite ZB0, ZB1, ZB2, ZB3; lia).
        cbv zeta in KN. unfold A_TR_VCMP3, A_tr_VCMP.A_TR_VCMP3 in KN.
        (* beqz sel *)
        zstep.
        destruct (Z.eq_dec sel 0) as [S0|S0].
        * brF_t Br. clear Br.
          (* +0x4b68 ld a0,504(s1) ; srl ; add ; lbu shadow ; beqz ; li s4,1 ; ld s3 ; beq s2,s3 *)
          zstep. zstep. zstep. try rewrite SH80. shz_rd SZVr 10. zstep. zstep. first [if_true| if_false]. zstep. zstep.
          assert (EG : count_gotA sel v = mv_steps v) by (unfold count_gotA; rewrite S0; reflexivity).
          rewrite <- EG.
          zstep.
          destruct (Z.eqb_spec want (count_gotA sel v)) as [E|N].
          -- brF_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
             eapply KN; [lia| lia| exact V1| eassumption| eassumption| eassumption].
          -- brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
             eapply KN; [lia| lia| exact V1| eassumption| eassumption| eassumption].
        * brF_f Br. clear Br.
          (* li a0,1 ; li a1,2 ; beq sel,2 *)
          zstep. zstep. zstep.
          destruct (Z.eq_dec sel 2) as [S2|S2].
          -- brF_t Br. clear Br.
             (* +0x5740 li a2,2 ; ld a0,24(s1) ; j ; srl ; add ; lbu shadow ; beqz ; li s4,1 ; ld s3 ; beq *)
             zstep. zstep. zstep. zstep. zstep. try rewrite SH96. shz_rd SZVr 12. zstep. zstep. first [if_true| if_false]. zstep. zstep.
             assert (EG : count_gotA 2 v = mv_n_liberr v) by reflexivity.
             rewrite <- EG. rewrite S2 in KN.
             zstep.
             destruct (Z.eqb_spec want (count_gotA 2 v)) as [E|N].
             ++ brF_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
                eapply KN; [lia| lia| exact V1| eassumption| eassumption| eassumption].
             ++ brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
                eapply KN; [lia| lia| exact V1| eassumption| eassumption| eassumption].
          -- brF_f Br. clear Br.
             (* bne sel,a0 (a0 = 1) *)
             zstep.
             destruct (Z.eq_dec sel 1) as [S1'|S1'].
             ++ brF_f Br. clear Br.
                (* li a2,1 ; ld a0,384(s1) ; j ; srl ; add ; lbu shadow ; beqz ; li s4,1 ; ld s3 ; beq *)
                zstep. zstep. zstep. zstep. zstep. try rewrite SH88. shz_rd SZVr 11. zstep. zstep. first [if_true| if_false]. zstep. zstep.
                assert (EG : count_gotA 1 v = mv_n_ok v) by reflexivity.
                rewrite <- EG. rewrite S1' in KN.
                zstep.
                destruct (Z.eqb_spec want (count_gotA 1 v)) as [E|N].
                ** brF_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
                   eapply KN; [lia| lia| exact V1| eassumption| eassumption| eassumption].
                ** brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
                   eapply KN; [lia| lia| exact V1| eassumption| eassumption| eassumption].
             ++ brF_t Br. clear Br.
                (* +0x574c li a2,3 ; ld a0,416(s1) ; j ; srl ; add ; lbu shadow ; beqz ; li s4,1 ; ld s3 ; beq *)
                assert (S3 : sel = 3) by lia.
                zstep. zstep. zstep. zstep. zstep. try rewrite SH104. shz_rd SZVr 13. zstep. zstep. first [if_true| if_false]. zstep. zstep.
                assert (EG : count_gotA 3 v = mv_n_skip v) by reflexivity.
                rewrite <- EG. rewrite S3 in KN.
                zstep.
                destruct (Z.eqb_spec want (count_gotA 3 v)) as [E|N].
                ** brF_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
                   eapply KN; [lia| lia| exact V1| eassumption| eassumption| eassumption].
                ** brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
                   eapply KN; [lia| lia| exact V1| eassumption| eassumption| eassumption].
      + brF_f Br. clear Br.
        (* +0x4bd0 auipc ; a1 = .str.10 ; a0 = V ; jal dsl_vnote (ra = +0x4be0 = A_TR_VUJ, the jump to the fail tail) *)
        zstep. zstep. zstep. zstep.
        unfold A_TR_VUJ in KU. eapply KU; [lia| exact S4| exact V1| eassumption| eassumption| eassumption].
  Qed.

  (** the compare site after the slot arm's want/got line (11-15 A_tr_V2A.v A_tr_VCMP4; r2 target_run+0x4a20:
      bne s3,s2 -> the fail tail ; j the join). [p] is s2's value (kind), [q] s3's (kd) *)
  Lemma A_tr_VCMP4 : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V SHF p q : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 : word),
    0 <= p < 2^64 -> 0 <= q < 2^64 ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 p) (Z_to_bv 64 q) x20 x28 x29 x30 x31)
                              F (Z_to_bv 64 (if p =? q then A_TR_JOIN0 else A_TR_VF)) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 p) (Z_to_bv 64 q) x20 x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_VCMP4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PR QR K. unfold lregs0 in *.
    unfold A_TR_VCMP4; zstep;
      (destruct (Z.eqb_spec p q) as [E|N];
       [ brF_f Br; clear Br; zstep; try (replace (p =? q) with true in K by (symmetry; apply Z.eqb_eq; exact E));
         unfold A_TR_JOIN0 in K; exact K
       | brF_t Br; clear Br; try (replace (p =? q) with false in K by (symmetry; apply Z.eqb_neq; exact N));
         unfold A_TR_VF in K; exact K ]).
  Qed.

  (** ** V_slot, target_run+0x2a04 (11-15 A_tr_V2A.v A_tr_VSL l.500): avail = fe - pc <= 1 -> the short tail (a1 = .str.18);
      else slot := prog[pc], kind := prog[pc+1] (each after its shadow byte, V.pc stored after each); slot >= 16 -> the range
      line (a1 = .str.19, a2 = slot, ra = A_TR_VUJ); else &h[slot] = s11 + 24 * slot (r2: s11 = V + 192, no stack slot),
      h[slot]'s shadow byte, kd := h[slot].kind, a5 = pass / FAIL, a1 = .str.20, the note (a2 = slot, a3 = kind, a4 = kd,
      ra = A_TR_VCMP4). kind is in s2 and kd in s3; s4 = 1 on every exit *)
  Lemma A_tr_VSL : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V SHF : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> V mod 8 = 0 ->
    VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> u8ro psegs m (mv_prog v) payload ->
    Z.of_nat (length payload) = mv_prog_len v -> mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
    0 <= mv_prog v -> mv_prog v + mv_prog_len v <= 2^47 -> (mv_prog v + mv_prog_len v <= V \/ V + VSIZE <= mv_prog v) ->
    shz0 psegs m (mv_prog v) (mv_prog_len v) -> shz0 psegs m V VSIZE -> amem_rng V VSIZE ->
    V + VSIZE <= S1 -> S1 + 704 <= 2^47 ->
    rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) -> rng RNG (mv_prog v) (mv_prog_len v) ->
    rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG S1 672 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    let slot := zbyte_at payload (mv_pc v) in
    let kind := zbyte_at payload (mv_pc v + 1) in
    (* short *)
    (forall y10 : word, mv_frame_end v - mv_pc v <= 1 ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF x1 x5 x6 x7 y10 (Z_to_bv 64 AddrA.d_dsl____str__18)
                                     x12 (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v - 1)) (Z_to_bv 64 (mv_pc v))
                                     x16 x17 x18 x19 (Z_to_bv 64 1) x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_VS0) fc None m (seg_rom psegs))) ->
    (* slot out of range *)
    (forall (m' : word -> option byte) (y13 y14 : word), 1 < mv_frame_end v - mv_pc v -> 16 <= slot ->
       VAT psegs m' V (set_pc v (mv_pc v + 2)) -> munch [(V + 16, V + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF (Z_to_bv 64 A_TR_VUJ) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrA.d___str__19) (Z_to_bv 64 slot) y13 y14 (Z_to_bv 64 (mv_pc v))
                                     x16 x17 (Z_to_bv 64 kind) x19 (Z_to_bv 64 1) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    (* the want/got line *)
    (forall (m' : word -> option byte) (kd p n : Z), 1 < mv_frame_end v - mv_pc v -> slot < 16 ->
       nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) ->
       VAT psegs m' V (set_pc v (mv_pc v + 2)) -> munch [(V + 16, V + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF (Z_to_bv 64 A_TR_VCMP4) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrA.d___str__20) (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 kd)
                                     (Z_to_bv 64 (if kd =? kind then AddrA.d_dsl____str__7 else AddrA.d_dsl____str__8))
                                     x16 x17 (Z_to_bv 64 kind) (Z_to_bv 64 kd) (Z_to_bv 64 1) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF x1 x5 x6 x7 x10 (Z_to_bv 64 (mv_prog v)) x12
                                  (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v - 1)) (Z_to_bv 64 (mv_pc v))
                                  x16 x17 x18 x19 x20 x28 x29 x30 x31) F (Z_to_bv 64 A_V_stmts.A_V_SLOT) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB V8 V0 WF MI PB PL LE FEL P0 PPB SEP SZP SZV VAM VS1 S1B RV RVS RP FPS RS1 RI
      slot kind KS KR KN.
    unfold lregs0 in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 16, V + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
    pose proof (wf_prog_len v WF) as R4. unfold zu64 in R1, R2, R3, R4.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    unfold A_V_stmts.A_V_SLOT.
    vat_open V0.
    (* sub ; bltu s5 (= 1),avail *)
    zstep. zstep.
    destruct (Z.le_gt_cases (mv_frame_end v - mv_pc v) 1) as [LE1|GT1].
    - brF_f Br. clear Br. (* li s4,1 ; auipc ; add a1 ; j *) zstep. zstep. zstep. zstep. unfold A_TR_VS0 in KS. eapply KS. exact LE1.
    - brF_t Br. clear Br.
      pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
      pose proof SZP as SZPr. unfold shz0, shadow_of, SHB in SZPr.
      pose proof FPS as FPSr. unfold shadow_of, SHB in FPSr.
      set (NP := nshz (mv_prog v) (mv_prog_len v)) in *.
      assert (NPB : Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 < Z.of_nat NP).
      { unfold NP, nshz. rewrite Z2Nat.id; [lia|]. pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
      assert (HNP : Z.of_nat (length (repeat (Z_to_bv 8 0) NP)) = Z.of_nat NP) by (rewrite repeat_length; reflexivity).
      assert (NPv : Z.of_nat NP = Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 + 1).
      { unfold NP, nshz. rewrite Z2Nat.id; [reflexivity|].
        pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
      assert (SDJ : Z.shiftr (mv_prog v) 3 + 2147450880 + Z.of_nat NP <= V
                    \/ V + 648 <= Z.shiftr (mv_prog v) 3 + 2147450880).
      { rewrite NPv. clear - VAM P0 PPB PL FEL GT1 R1 R4. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        unfold amem_rng, HIGHMEM_LO, SHB, VSIZE in VAM. Z.div_mod_to_equations. lia. }
      pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia)) as M10.
      pose proof (shr3_mono (mv_prog v + mv_pc v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M20.
      pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 1)) ltac:(lia) ltac:(lia)) as M11.
      pose proof (shr3_mono (mv_prog v + (mv_pc v + 1)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M21.
      assert (N81 : nshz V 648 = 81%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((V + 648 - 1) / 8 - V / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
      pose proof SZV as SZVr. unfold shz0 in SZVr. rewrite N81 in SZVr. unfold shadow_of, SHB in SZVr.
      pose proof RVS as RVSr. rewrite N81 in RVSr. unfold shadow_of, SHB in RVSr. change (Z.of_nat 81) with 81 in RVSr.
      assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
      assert (SVJ : Z.shiftr V 3 + 2147450880 + 81 <= V \/ V + 648 <= Z.shiftr V 3 + 2147450880).
      { clear - VAM V8. rewrite !Z.shiftr_div_pow2 by (unfold amem_rng in VAM; lia). change (2 ^ 3) with 8.
        unfold amem_rng, HIGHMEM_LO, SHB, VSIZE in VAM. Z.div_mod_to_equations. lia. }
      destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bs & NBs & ZBs).
      destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (bk & NBk & ZBk).
      (* +0x2e54 slot: bltu pc,fe (taken) ; a4 = pc+1 ; a0 = prog + pc ; sd ; srl ; add ; lb ; beqz ; lbu a2 ; j +0x4328 *)
      zstep. brF_t Br. clear Br.
      zstep. replace (mv_pc v - 1 + 2) with (mv_pc v + 1) by lia.
      zstep. zstep. zstep. zstep.
      unfold SHB.
      shz_rd SZPr (Z.shiftr (mv_prog v + mv_pc v) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) bs (wa (mv_prog v + mv_pc v)) PB NBs ltac:(lia) eq_refl) as RBs.
      zstep. zstep.
      (* +0x4328 kind: li a4,16 ; ld pc ; bgeu ; a3 = pc+2 ; a0 = prog + pc+1 ; sd ; srl ; add ; lb ; beqz ; li s4,1 ; lbu s2 *)
      zstep. zstep. zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep.
      shz_rd SZPr (Z.shiftr (mv_prog v + (mv_pc v + 1)) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 1) bk (wa (mv_prog v + (mv_pc v + 1))) PB NBk ltac:(lia) eq_refl) as RBk.
      zstep. zstep.
      lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (V1 : VAT psegs mx V (set_pc v (mv_pc v + 2))) by (vat_close; eassumption) end.
      pose proof (bv_unsigned_in_range 8 bs) as BRs. pose proof (bv_unsigned_in_range 8 bk) as BRk.
      unfold bv_modulus in BRs, BRk. change (2 ^ Z.of_N 8) with 256 in BRs, BRk.
      fold slot in ZBs. rewrite <- ZBs. fold kind in ZBk. rewrite <- ZBk.
      (* +0x435c bgeu slot,16 *)
      zstep.
      destruct (Z.lt_ge_cases slot 16) as [LT16|GE16].
      + brF_f Br. clear Br.
        (* +0x4360 sll ; sll ; sub ; add a0,s11 (= V + 192) -> &h[slot] *)
        zstep. zstep. zstep. zstep.
        rewrite !Z.shiftl_mul_pow2 by lia. change (2^3) with 8. change (2^5) with 32.
        change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. rewrite !(Z.mod_small _ (2^64)) by lia.
        change (Z.ones 64) with 18446744073709551615 in *.
        replace (V + 192 + (slot * 32 - slot * 8)) with (V + 192 + 24 * slot) by lia.
        assert (SHh : Z.shiftr (V + 192 + 24 * slot) 3 = Z.shiftr V 3 + (24 + 3 * slot))
          by (rewrite <- (shr3_add V (24 + 3 * slot)) by (unfold amem_rng in VAM; lia); f_equal; lia).
        (* srl ; add ; lb shadow(h[slot]) ; beqz *)
        zstep. zstep. try rewrite SHh. shz_rd SZVr (24 + 3 * slot). zstep. zstep. first [if_true| if_false].
        (* open h[slot] *)
        pose proof V1 as V1c. clear V0.
        assert (HL2 : length (mv_h (set_pc v (mv_pc v + 2))) = NHANDLES) by (cbn; exact HL).
        apply (proj1 (VAT_hsplit psegs _ V (set_pc v (mv_pc v + 2)) HL2)) in V1.
        destruct V1 as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
        destruct (nth_error (mv_h v) (Z.to_nat slot)) as [[[kd p] n]|] eqn:NTH.
        2:{ exfalso. apply nth_error_None in NTH. unfold NHANDLES in HL. lia. }
        pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
        destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
        apply (proj1 (hcells_split3 psegs _ (V + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
        rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear VH1 VH2.
        remember (V + 192 + 24 * slot) as hA eqn:EhA.
        (* lw s3 = kd ; beq s3,s2 *)
        zstep. rewrite (sx32_small kd) by lia. subst hA.
        zstep.
        pose proof (fun m' => KN m' kd p n) as KN'. clear KN. unfold A_TR_VCMP4 in KN'.
        destruct (Z.eqb_spec kd kind) as [E|N].
        * brF_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          eapply KN'; [lia| exact LT16| first [exact NTH| reflexivity]| exact V1c| eassumption| eassumption| eassumption].
        * brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          eapply KN'; [lia| exact LT16| first [exact NTH| reflexivity]| exact V1c| eassumption| eassumption| eassumption].
      + brF_t Br. clear Br.
        (* +0x43a4 auipc ; a1 = .str.19 ; j +0x4bd8 ; a0 = V ; jal dsl_vnote (ra = A_TR_VUJ) *)
        zstep. zstep. zstep. zstep. zstep.
        unfold A_TR_VUJ in KR. eapply KR; [lia| exact GE16| exact V1| eassumption| eassumption| eassumption].
  Qed.
End TrV4A.
