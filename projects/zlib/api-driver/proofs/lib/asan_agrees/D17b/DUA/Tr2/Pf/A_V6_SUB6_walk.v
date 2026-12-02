(*                          (api r2         , ASan pin          =                            , LPS         ): the machine walk of
   row A_V6_SUB6 (the VM sub-op table entry 6 = CHECK sub 7 "alloc", entry A_V_stmts.A_V_ALLOC = target_run+0x2a90).
                   11-15 walk                                A_tr_VAL (l.95-219, replay 0; base:                      ), the same
   steps; zext32_subwV / lor4V verbatim (A_tr_V2A.v l.38-66); shz_rd / zeros_nthA from         D17b/DUA/Sp/ASegKitA.v l.128-136
   under their 11-15 names (     ASegKitA,                     , is not published yet; switch to it when it is).
   r2 changes, read off the r2 ASan pin (symbol + offset only):
   - register file: A_tr_J.lregs0 GP SPE S1 V FB (r2: s5 1, s6 SHB, s7 shadow_of FB, s8 FB+160, s9 V+576, s10 V, s11 V+192;
                  's r2 A_tr_J 174882b3), = ASpInv.lregsA at (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F);
   - target_run+0x2a90 jal tramp_alloc_count (ra +0x2a94; A_allocinjF 74a2539b); +0x2a94..+0x2aa4 avail = fe - pc, bltu 3,avail;
   - short: +0x2aa8 li s4,1 ; +0x2aac auipc / add a1 = .str.29 ; falls into the shared FAIL-note tail A_V_NOTE_FAIL = +0x2ab4
     (11-15: its own short tail A_TR_VS0, no li s4);
   - long: +0x2fb4 lw alloc_base ; bltu pc,fe (taken) ; byte 0 at +0x2fc0 (shadow check; report stub +0x5e58), byte 1 at +0x46a8
     (+0x5ed8), byte 2 at +0x46e4 (+0x5ee4), byte 3 at +0x471c (+0x5ef0); +0x4758 li s4,1 (NEW on r2) ; subw ; or ; or ; sll ; sll ;
     srl s2 = got ; or s3 = want ; beq s3,s2 ; a4 = pass (.dsl.str.7, +0x4788) / FAIL (.dsl.str.8, +0x477c) ; a1 = .str.30 (+0x4790) ;
     a0 = V ; a2 = want ; a3 = got ; jal dsl_vnote, ra = A_tr_VCMP.A_TR_VCMP1 = +0x47a8 (bne s3,s2 -> A_V_TFAIL ; j the join).
   The strings by their r2 AddrA names (read off the auipc pairs; the same names as 11-15).
                  (row owner since       , the     's order): the compare label is the placed A_tr_VCMP.A_TR_VCMP1 (     one
   copy; the walk's own A_TR_VALCMP named the same site), the rest of              's text          unchanged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_allocinjF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_V_stmts.   (* the fixed VM labels *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_tr_VCMP.                         
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_TR_VALC : Z := AddrA.f_target_run + 0x2a94.    (** after the alloc arm's tramp_alloc_count *)
(* the compare after the alloc arm's want/got note (bne s3,s2) is A_tr_VCMP.A_TR_VCMP1 = target_run+0x47a8 *)
Definition A_STR29 : Z := AddrA.d___str__29.    (** .str.29, the alloc arm's short line *)
Definition A_STR30 : Z := AddrA.d___str__30.    (** .str.30, the alloc arm's want/got line *)

(** an explicit read fact for the shadow byte at granule offset k of a zero-shadow region H (u8ro base zeros)
    (        D17b/DUA/Sp/ASegKitA.v l.128-136;     until            publishes ASegKitA) *)
Lemma zeros_nthA : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.
Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthA n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

(** the alloc arm's got: subw, then the zero extension (11-15 A_tr_V2A.v l.38) *)
Lemma zext32_subwV : forall an ab, 0 <= ab < 2^32 -> 0 <= an < 2^31 ->
  Z.land (Z.land (bv_swrap 32 (an - bv_unsigned (sx32 (Z_to_bv 64 ab)))) 18446744073709551615) 4294967295 = (an - ab) mod 4294967296.
Proof.
  intros an ab Hab Han. unfold sx32. rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
  change (2 ^ 32) with 4294967296. change (2^64) with 18446744073709551616. change (4294967296 `div` 2) with 2147483648.
  change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32). rewrite !Z.land_ones by lia.
  change (2 ^ 32) with 4294967296. change (2^64) with 18446744073709551616.
  Z.div_mod_to_equations. nia.
Qed.

(** an inline u32 read: the four bytes as the machine combines them (11-15 A_tr_V2A.v l.51) *)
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

Section TrVAL.
  Context {rc : runConstT}.

  Lemma A_tr_VAL : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB an : Z) (v : vmc)
      (payload : list byte) (bits : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= an < 2^31 ->
    VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> u8ro psegs m (mv_prog v) payload ->
    Z.of_nat (length payload) = mv_prog_len v -> mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
    0 <= mv_prog v -> mv_prog v + mv_prog_len v <= 2^47 -> (mv_prog v + mv_prog_len v <= V \/ V + VSIZE <= mv_prog v) ->
    shz0 psegs m (mv_prog v) (mv_prog_len v) -> amem_rng V VSIZE ->
    rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)] ->
    rng RNG V VSIZE -> rng RNG (mv_prog v) (mv_prog_len v) ->
    rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    let want := zbyte_at payload (mv_pc v) + 256 * zbyte_at payload (mv_pc v + 1)
                + 65536 * zbyte_at payload (mv_pc v + 2) + 16777216 * zbyte_at payload (mv_pc v + 3) in
    let got := (an - mv_alloc_base v) mod 4294967296 in
    (* short: fewer than 4 operand bytes; s4 := 1, a1 = .str.29, into the shared FAIL-note tail *)
    (forall y10 y12 y13 y14 : word, mv_frame_end v - mv_pc v <= 3 ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_VALC) x5 x6 x7 y10
                                     (Z_to_bv 64 A_STR29) y12 y13 y14 x15 x16 x17 x18 x19 (Z_to_bv 64 1) x28 x29 x30 x31)
                              F (Z_to_bv 64 A_V_NOTE_FAIL) fc None m (seg_rom psegs))) ->
    (* the want/got line: s2 = got, s3 = want, s4 := 1 *)
    (forall (m' : word -> option byte) (y15 y16 y17 : word), 3 < mv_frame_end v - mv_pc v ->
       VAT psegs m' V (set_pc v (mv_pc v + 4)) -> munch [(V + 16, V + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_VCMP1) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 A_STR30) (Z_to_bv 64 want) (Z_to_bv 64 got)
                                     (Z_to_bv 64 (if want =? got then AddrA.d_dsl____str__7 else AddrA.d_dsl____str__8))
                                     y15 y16 y17 (Z_to_bv 64 got) (Z_to_bv 64 want) (Z_to_bv 64 1) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_V_ALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB AN V0 WF MI PB PL LE FEL P0 PPB SEP SZP VAM AEF RV RP FPS RI want got KS KN.
    unfold lregs0 in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 16, V + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
    pose proof (wf_prog_len v WF) as R4. pose proof (wf_alloc_base v WF) as R5. unfold zu64 in R1, R2, R3, R4. unfold zu32 in R5.
    unfold A_V_ALLOC.
    vat_open V0.
    (* +0x2a90 jal tramp_alloc_count *)
    zstep.
    eapply ExecF.evtF_cut; [eapply A_allocinjF.A_aef_count_spec; [exact AEF| exact AN| exact RI]|].
    cbv beta. intros ms' ->.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; lia) end.
    (* +0x2a94 ld pc ; ld fe ; sub ; li 3 ; bltu 3,avail *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.le_gt_cases (mv_frame_end v - mv_pc v) 3) as [LE3|GT3].
    - (* +0x2aa8 li s4,1 ; auipc ; add a1 = .str.29 ; the next pc is the FAIL-note tail +0x2ab4 *)
      brF_f Br. clear Br. zstep. zstep. zstep. unfold A_V_NOTE_FAIL, A_TR_VALC, A_STR29 in KS. eapply KS. exact LE3.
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
      { rewrite NPv. clear - VAM P0 PPB PL FEL GT3 R1 R4. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        unfold amem_rng, HIGHMEM_LO, SHB, VSIZE in VAM. Z.div_mod_to_equations. lia. }
      pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia)) as M10.
      pose proof (shr3_mono (mv_prog v + mv_pc v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M20.
      pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 1)) ltac:(lia) ltac:(lia)) as M11.
      pose proof (shr3_mono (mv_prog v + (mv_pc v + 1)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M21.
      pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 2)) ltac:(lia) ltac:(lia)) as M12.
      pose proof (shr3_mono (mv_prog v + (mv_pc v + 2)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M22.
      pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 3)) ltac:(lia) ltac:(lia)) as M13.
      pose proof (shr3_mono (mv_prog v + (mv_pc v + 3)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M23.
      destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
      destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      destruct (nth_error_in payload (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
      destruct (nth_error_in payload (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
      (* +0x2fb4 lw alloc_base ; bltu pc,fe (taken, to +0x2fc0) *)
      zstep. zstep. brF_t Br. clear Br.
      (* byte 0, +0x2fc0: ld prog ; a5 = pc+1 ; sd ; a1 = prog + pc ; srl ; add ; lb ; beqz ; lbu ; j +0x46a8 *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      unfold SHB.
      shz_rd SZPr (Z.shiftr (mv_prog v + mv_pc v) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RB0.
      zstep. zstep.
      (* byte 1, +0x46a8: ld pc ; bgeu ; ld prog ; a6 = pc+2 ; sd ; a1 = prog + pc + 1 ; srl ; add ; lb ; beqz ; lbu ; sll ; j *)
      zstep. zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep.
      shz_rd SZPr (Z.shiftr (mv_prog v + (mv_pc v + 1)) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RB1.
      zstep. zstep. zstep.
      (* byte 2, +0x46e4 *)
      zstep. zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep.
      shz_rd SZPr (Z.shiftr (mv_prog v + (mv_pc v + 2)) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 2) b2 (wa (mv_prog v + (mv_pc v + 2))) PB NB2 ltac:(lia) eq_refl) as RB2.
      zstep. zstep.
      (* byte 3, +0x471c *)
      zstep. zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep.
      shz_rd SZPr (Z.shiftr (mv_prog v + (mv_pc v + 3)) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 3) b3 (wa (mv_prog v + (mv_pc v + 3))) PB NB3 ltac:(lia) eq_refl) as RB3.
      zstep. zstep. zstep.
      (* +0x4758 li s4,1 (r2) ; subw ; or ; or ; sll ; sll ; srl ; or *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      pose proof (bv_unsigned_in_range 8 b0) as BR0. pose proof (bv_unsigned_in_range 8 b1) as BR1.
      pose proof (bv_unsigned_in_range 8 b2) as BR2. pose proof (bv_unsigned_in_range 8 b3) as BR3.
      unfold bv_modulus in BR0, BR1, BR2, BR3. change (2 ^ Z.of_N 8) with 256 in BR0, BR1, BR2, BR3.
      rewrite (lor4V (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) (bv_unsigned b3)) by lia.
      replace (bv_unsigned b0 + 256 * bv_unsigned b1 + 65536 * bv_unsigned b2 + 16777216 * bv_unsigned b3) with want
        by (unfold want; rewrite ZB0, ZB1, ZB2, ZB3; reflexivity).
      rewrite zext32_subwV by lia. fold got.
      lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (V1 : VAT psegs mx V (set_pc v (mv_pc v + 4))) by (vat_close; eassumption) end.
      (* +0x4778 beq want,got ; a4 = pass / FAIL ; a1 = .str.30 ; a0 = V ; a2 = want ; a3 = got ; jal dsl_vnote *)
      zstep.
      revert KN. destruct (Z.eqb_spec want got) as [E|N]; intros KN.
      + brF_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        unfold A_TR_VCMP1, A_STR30 in KN. eapply KN; [exact GT3| exact V1| eassumption| eassumption| eassumption].
      + brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        unfold A_TR_VCMP1, A_STR30 in KN. eapply KN; [exact GT3| exact V1| eassumption| eassumption| eassumption].
  Qed.
End TrVAL.
