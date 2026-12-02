(*                          (row A_V5_SUB5,                 ; api r2          ASAN pin         , lps         ): the machine
   walks of the VM frame's CHECK arm sub 6 (expect obj), target_run+0x2a74 (VM sub-op table word 5), over the r2 ASan pin by
   symbol + offset. Port of the 11-15 ASan D17b/DUA/Sp/A_tr_V3A.v (       , replay-free: A_tr_VOB1 .. A_tr_VOBe), same names.
   r2 changes, FORCED by the r2 code (                ,                over           's scratch/tr2-asan.dis):
   - the register roles: slot s2, kind s5, b0 -> the frame word 424(s1) (11-15: s5), b1 << 8 s6, b2 s8, b3 << 8 s3 (11-15: s9),
     s4 := 1 before dsl_vop_u64 (V.failed's value for the fail tail); the shadow base is s6 for the first four reads and the
     frame word 456(s1) after s6 is overwritten (11-15: s8 / 512(s1)); V in s10 (11-15: s11); the register files are r2's
     (A_tr_J.lregs0 / lregs0j = ASpInv.lregsA / A_SegBase.jregsA unfolded).
   - the strings by content (               ): short d___str__21, range __22, dead __23, kind __24, unsupported __25, obj __26,
     " trunc" __27, "" __28, pass d_dsl____str__7, FAIL d_dsl____str__8.
   Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J.   (* lregs0 / lregs0j: the r2 loop / join files *)
(*      obj_closeA / wz_modV (11-15 A_tr_V3A.v:49, :54) have their one r2 copy in              's A_Vchk_lib (placed in      ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_Vchk_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.   (* shz_rd / zeros_nth,     *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the cut points of the obj arm (r2 ASan, target_run + offset) *)
Definition A_TR_VOB0 : Z := AddrA.f_target_run + 0x2a74.   (** the entry: VM sub-op table word 5 *)
Definition A_TR_VOS : Z := AddrA.f_target_run + 0x2abc.    (** after the short line: j the fail tail *)
Definition A_TR_VOBR : Z := AddrA.f_target_run + 0x45d4.   (** after the obj arm's dsl_vop_u64 *)
Definition A_TR_VOBS : Z := AddrA.f_target_run + 0x4680.   (** after the obj arm's dsl_serialize *)
Definition A_TR_VOBU : Z := AddrA.f_target_run + 0x46a0.   (** after the obj unsupported line: j the restore *)
Definition A_TR_VOBJ : Z := AddrA.f_target_run + 0x56fc.   (** after the obj kind line: j the restore *)
Definition A_TR_VOBX : Z := AddrA.f_target_run + 0x4d38.   (** the restore of s6, s8; falls into the fail tail + 0x4d40 *)
Definition A_TR_VOBF : Z := AddrA.f_target_run + 0x5814.   (** after the obj line, want_n differs: sp += 16 ; j the fail tail *)
Definition A_TR_VOBE : Z := AddrA.f_target_run + 0x5854.   (** after the obj line, want_n agrees: sp += 16 ; bne h',want_h *)
Definition A_TR_VF : Z := AddrA.f_target_run + 0x4d40.     (** the fail tail (A_V_stmts.A_V_TFAIL): n_fail++, failed = s4 *)

(** an explicit read fact for the shadow byte at granule offset k of a zero-shadow region H: the one r2 copy is      
    D17b/DUA/Tr2/A_u16 (shz_rd over A_u16.zeros_nth; 11-15 D17b/DUA/A_u16.v:42;    ) *)
Ltac shz_rd H k := A_u16.shz_rd H k.

Lemma shl8V : forall b, 0 <= b < 256 -> Z.shiftl b 8 = 256 * b.
Proof. intros b Hb. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256. lia. Qed.

(** 11-15 A_tr_V3A.v:61 (same name,    ); the close of S.h is A_Vchk_lib.obj_closeA *)
(** the obj arm's want_n as the machine combines it (b0 | 256 b1) | ((256 b3 | b2) << 16) *)
Lemma lor4objV : forall b0 b1 b2 b3, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  Z.lor (Z.lor (256 * b1) b0) (Z.land (Z.shiftl (Z.lor (256 * b3) b2) 16) 18446744073709551615)
  = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3.
Proof.
  intros b0 b1 b2 b3 H0 H1 H2 H3.
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  replace (256 * b1) with (b1 * 2 ^ 8) by lia. replace (256 * b3) with (b3 * 2 ^ 8) by lia.
  rewrite (lor_pow2 8 b0 b1) by lia. rewrite (lor_pow2 8 b2 b3) by lia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite (Z.mod_small ((b2 + b3 * 2 ^ 8) * 2 ^ 16)) by lia.
  rewrite Z.lor_comm. rewrite (lor_pow2 16 (b0 + b1 * 2 ^ 8) (b2 + b3 * 2 ^ 8)) by lia.
  lia.
Qed.

Lemma lor4objM : forall b0 b1 b2 b3, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  Z.lor (Z.lor (256 * b1) b0) (Z.shiftl (Z.lor (256 * b3) b2) 16 mod 18446744073709551616)
  = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3.
Proof.
  intros b0 b1 b2 b3 H0 H1 H2 H3. rewrite <- (lor4objV b0 b1 b2 b3 H0 H1 H2 H3). f_equal.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity.
Qed.

(** the obj arm's register file after its reads: sp = SP, s1 = S1, s2 .. s6 and s8 parameters, s7 = shadow_of FB, s9 = V + 576,
    s10 = V, s11 = V + 192 *)
Definition oregsV (SP GP SPE S1 V FB : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 SP) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15
      x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 (shadow_of FB)) x24 (Z_to_bv 64 (V + 576)) (Z_to_bv 64 V) (Z_to_bv 64 (V + 192))
      x28 x29 x30 x31.

Section TrV5.
  Context {rc : runConstT}.

  (** VOB1 (+ 0x2a74): avail = fe - pc <= 13 -> the short line (a1 = .str.21, a0 = V, ra = + 0x2abc, s4 = 1); else the six
      bytes, each after its shadow byte, V.pc stored after each, b0 into the frame word 424(s1); then a0 = V,
      jal dsl_vop_u64 (ra + 0x45d4) for want_h *)
  Lemma A_tr_VOB1 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (w424 : word)
      (x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 ->
    VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> u8ro psegs m (mv_prog v) payload ->
    Z.of_nat (length payload) = mv_prog_len v -> mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
    0 <= mv_prog v -> mv_prog v + mv_prog_len v <= 2^47 -> (mv_prog v + mv_prog_len v <= V \/ V + VSIZE <= mv_prog v) ->
    shz0 psegs m (mv_prog v) (mv_prog_len v) -> amem_rng V VSIZE ->
    AddrA.img_hi <= S1 -> S1 + 704 <= 2^47 -> amem_rng S1 704 -> (V + VSIZE <= S1 \/ S1 + 704 <= V) ->
    (mv_prog v + mv_prog_len v <= S1 \/ S1 + 704 <= mv_prog v) ->
    rw_cells psegs m (S1 + 456) [C8 (Z_to_bv 64 SHB)] -> rw_cells psegs m (S1 + 424) [C8 w424] ->
    ExecF.rng RNG V VSIZE -> ExecF.rng RNG (mv_prog v) (mv_prog_len v) ->
    ExecF.rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    ExecF.rng RNG S1 672 ->
    let slot := zbyte_at payload (mv_pc v) in
    let kind := zbyte_at payload (mv_pc v + 1) in
    let b0 := zbyte_at payload (mv_pc v + 2) in
    let b1 := zbyte_at payload (mv_pc v + 3) in
    let b2 := zbyte_at payload (mv_pc v + 4) in
    let b3 := zbyte_at payload (mv_pc v + 5) in
    (* short *)
    (forall y12 : word, mv_frame_end v - mv_pc v <= 13 ->
       ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 A_TR_VOS) (Z_to_bv 64 S1) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7
                                     (Z_to_bv 64 SPE) (Z_to_bv 64 S1) (Z_to_bv 64 V) (Z_to_bv 64 AddrA.d___str__21) y12
                                     (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v - 1)) (Z_to_bv 64 (mv_pc v)) x16 x17
                                     x18 x19 (Z_to_bv 64 1) (Z_to_bv 64 1) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of FB))
                                     (Z_to_bv 64 (FB + 160)) (Z_to_bv 64 (V + 576)) (Z_to_bv 64 V) (Z_to_bv 64 (V + 192)) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (* the reads done: dsl_vop_u64's entry *)
    (forall (m' : word -> option byte) (y11 y12 y13 y14 y15 : word), 13 < mv_frame_end v - mv_pc v ->
       VAT psegs m' V (set_pc v (mv_pc v + 6)) -> rw_cells psegs m' (S1 + 424) [C8 (Z_to_bv 64 b0)] ->
       munch [(V + 16, V + 24); (S1 + 424, S1 + 432)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 A_TR_VOBR) (Z_to_bv 64 S1) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7
                                     (Z_to_bv 64 SPE) (Z_to_bv 64 S1) (Z_to_bv 64 V) y11 y12 y13 y14 y15 x16 x17
                                     (Z_to_bv 64 slot) (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 1) (Z_to_bv 64 kind) (Z_to_bv 64 (256 * b1))
                                     (Z_to_bv 64 (shadow_of FB)) (Z_to_bv 64 b2) (Z_to_bv 64 (V + 576)) (Z_to_bv 64 V) (Z_to_bv 64 (V + 192))
                                     x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vop_u64) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 (Z_to_bv 64 (mv_prog v)) x12
                                  (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v - 1)) (Z_to_bv 64 (mv_pc v))
                                  x16 x17 x18 x19 x20 x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VOB0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB V0 WF MI PB PL LE FEL P0 PPB SEP SZP VAM S1I S1B S1A S1V S1P SL456 SL424 RV RP FPS RS1
      slot kind b0 b1 b2 b3 KS KC.
    unfold lregs0 in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 16, V + 24); (S1 + 424, S1 + 432)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
    pose proof (wf_prog_len v WF) as R4. unfold zu64 in R1, R2, R3, R4.
    unfold A_TR_VOB0, A_TR_VOS, A_TR_VOBR in *.
    vat_open V0.
    (* sub a0,a3,a5 ; li a2,13 ; bltu 13,avail *)
    zstep. zstep. zstep.
    destruct (Z.le_gt_cases (mv_frame_end v - mv_pc v) 13) as [LE13|GT13].
    - (* short: li s4,1 ; auipc ; addi a1 ; j + 0x2ab4 ; mv a0,s10 ; jal dsl_vnote *)
      brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. eapply KS. exact LE13.
    - brF_t Br. clear Br.
      pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
      pose proof SZP as SZPr. unfold shz0, shadow_of, SHB in SZPr.
      pose proof FPS as FPSr. unfold shadow_of, SHB in FPSr.
      set (NP := nshz (mv_prog v) (mv_prog_len v)) in *.
      assert (NPv : Z.of_nat NP = Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 + 1).
      { unfold NP, nshz. rewrite Z2Nat.id; [reflexivity|].
        pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
      assert (HNP : Z.of_nat (length (repeat (Z_to_bv 8 0) NP)) = Z.of_nat NP) by (rewrite repeat_length; reflexivity).
      (* the payload's shadow is apart from V and from the real frame (both in application memory: amem_rng) *)
      assert (SDJ : Z.shiftr (mv_prog v) 3 + 2147450880 + Z.of_nat NP <= V \/ V + 648 <= Z.shiftr (mv_prog v) 3 + 2147450880).
      { rewrite NPv. clear - VAM P0 PPB PL FEL GT13 R1 R4. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        unfold amem_rng, HIGHMEM_LO, SHB, VSIZE in VAM. Z.div_mod_to_equations. lia. }
      assert (SDS : Z.shiftr (mv_prog v) 3 + 2147450880 + Z.of_nat NP <= S1 \/ S1 + 704 <= Z.shiftr (mv_prog v) 3 + 2147450880).
      { rewrite NPv. clear - S1A P0 PPB PL FEL GT13 R1 R4. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        unfold amem_rng, HIGHMEM_LO, SHB in S1A. Z.div_mod_to_equations. lia. }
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
      pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 5)) ltac:(lia) ltac:(lia)) as M15.
      pose proof (shr3_mono (mv_prog v + (mv_pc v + 5)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M25.
      destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bs & NBs & ZBs).
      destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (bk & NBk & ZBk).
      destruct (nth_error_in payload (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (c0 & NC0 & ZC0).
      destruct (nth_error_in payload (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (c1 & NC1 & ZC1).
      destruct (nth_error_in payload (mv_pc v + 4) ltac:(lia) ltac:(lia)) as (c2 & NC2 & ZC2).
      destruct (nth_error_in payload (mv_pc v + 5) ltac:(lia) ltac:(lia)) as (c3 & NC3 & ZC3).
      pose proof (bv_unsigned_in_range 8 bs) as BRs. pose proof (bv_unsigned_in_range 8 bk) as BRk.
      pose proof (bv_unsigned_in_range 8 c0) as BR0. pose proof (bv_unsigned_in_range 8 c1) as BR1.
      pose proof (bv_unsigned_in_range 8 c2) as BR2. pose proof (bv_unsigned_in_range 8 c3) as BR3.
      unfold bv_modulus in BRs, BRk, BR0, BR1, BR2, BR3. change (2 ^ Z.of_N 8) with 256 in BRs, BRk, BR0, BR1, BR2, BR3.
      unfold SHB in SL456.
      (* slot (+ 0x2f84): bltu pc,fe (taken) ; a4 = pc+1 ; a0 = prog+pc ; sd ; srl ; add s6 ; lb ; beqz ; lbu s2 ; j *)
      zstep. brF_t Br. clear Br.
      zstep. replace (mv_pc v - 1 + 2) with (mv_pc v + 1) by lia.
      zstep. zstep. zstep. zstep.
      unfold SHB.
      shz_rd SZPr (Z.shiftr (mv_prog v + mv_pc v) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) bs (wa (mv_prog v + mv_pc v)) PB NBs ltac:(lia) eq_refl) as RBs.
      zstep. zstep.
      (* kind (+ 0x44ac): ld pc ; bgeu (no) ; a2 = pc+2 ; a0 = prog+pc+1 ; sd ; srl ; add s6 ; lb ; beqz ; lbu s5 ; j *)
      zstep. zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep.
      shz_rd SZPr (Z.shiftr (mv_prog v + (mv_pc v + 1)) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 1) bk (wa (mv_prog v + (mv_pc v + 1))) PB NBk ltac:(lia) eq_refl) as RBk.
      zstep. zstep.
      (* b0 (+ 0x44e0): ... ; lbu a0 ; sd a0,424(s1) ; j *)
      zstep. zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep.
      shz_rd SZPr (Z.shiftr (mv_prog v + (mv_pc v + 2)) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 2) c0 (wa (mv_prog v + (mv_pc v + 2))) PB NC0 ltac:(lia) eq_refl) as RC0.
      zstep. zstep. zstep.
      (* b1 (+ 0x4518): ... ; add s6 (the shadow base, its last use) ; lb ; beqz ; lbu s6 ; sll s6,8 ; j *)
      zstep. zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep.
      shz_rd SZPr (Z.shiftr (mv_prog v + (mv_pc v + 3)) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 3) c1 (wa (mv_prog v + (mv_pc v + 3))) PB NC1 ltac:(lia) eq_refl) as RC1.
      zstep. zstep. rewrite (shl8V (bv_unsigned c1)) by lia. zstep.
      (* b2 (+ 0x4550): ... ; srl ; ld a4,456(s1) (the shadow base) ; add ; lb ; beqz ; lbu s8 ; j *)
      zstep. zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep.
      shz_rd SZPr (Z.shiftr (mv_prog v + (mv_pc v + 4)) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 4) c2 (wa (mv_prog v + (mv_pc v + 4))) PB NC2 ltac:(lia) eq_refl) as RC2.
      zstep. zstep.
      (* b3 (+ 0x4588): ... ; srl a1 ; ld a2,456(s1) ; add a1 ; lb a1 ; beqz ; li s4,1 ; lbu s3 ; sll s3,8 ; j *)
      zstep. zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep.
      shz_rd SZPr (Z.shiftr (mv_prog v + (mv_pc v + 5)) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 5) c3 (wa (mv_prog v + (mv_pc v + 5))) PB NC3 ltac:(lia) eq_refl) as RC3.
      zstep. zstep. zstep. rewrite (shl8V (bv_unsigned c3)) by lia. zstep.
      (* mv a0,s10 ; jal dsl_vop_u64 *)
      zstep. zstep.
      lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (V1 : VAT psegs mx V (set_pc v (mv_pc v + 6))) by (vat_close; eassumption) end.
      fold slot in ZBs. fold kind in ZBk. fold b0 in ZC0. fold b1 in ZC1. fold b2 in ZC2. fold b3 in ZC3.
      rewrite <- ZBs, <- ZBk, <- ZC0, <- ZC1, <- ZC2, <- ZC3 in *.
      eapply KC; [lia| exact V1| eassumption| eassumption| eassumption| eassumption].
  Qed.

  (** VOB2 (+ 0x45d4, a0 = want_h; s2 = slot, s5 = kind): a6 := want_h; slot >= 16 -> the range line (a1 = .str.22, a2 = slot,
      ra = the restore + 0x4d38); else &h[slot] = s11 + 24 slot, its shadow byte, kd := h[slot].kind; kd = 0 -> the dead line
      (a1 = .str.23, ra = + 0x4d38); kd <> kind -> the kind line (a1 = .str.24, a3 = kind, a4 = kd, ra = + 0x56fc); else
      S := (the FNV basis from s1 + 536, 0, 0) at s1 + 568, the shadow bytes of h[slot].p / .n, want_h into s1 + 248,
      jal dsl_serialize (a0 = kind, a1 = p, a2 = n, a3 = &S, ra = + 0x4680) *)
  Lemma A_tr_VOB2 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB slot kind want : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (u0 u1 u2 w248 : word)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x24 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> V mod 8 = 0 -> 0 <= slot < 256 -> 0 <= kind < 256 -> 0 <= want < 2^64 ->
    VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> shz0 psegs m V VSIZE -> amem_rng V VSIZE ->
    (V + VSIZE <= S1 \/ S1 + 704 <= V) -> AddrA.img_hi <= S1 -> S1 + 704 <= 2^47 -> amem_rng S1 704 ->
    rw_cells psegs m (S1 + 536) [C8 (Z_to_bv 64 1469598103934665603)] ->
    rw_cells psegs m (S1 + 456) [C8 (Z_to_bv 64 SHB)] ->
    rw_cells psegs m (S1 + 568) [C8 u0; C8 u1; C4 u2] -> rw_cells psegs m (S1 + 248) [C8 w248] ->
    ExecF.rng RNG V VSIZE -> ExecF.rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) -> ExecF.rng RNG S1 672 ->
    (* slot out of range *)
    (16 <= slot ->
       ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 A_TR_VOBX) (Z_to_bv 64 S1) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7
                                     (Z_to_bv 64 SPE) (Z_to_bv 64 S1) (Z_to_bv 64 V) (Z_to_bv 64 AddrA.d___str__22) (Z_to_bv 64 slot)
                                     x13 x14 x15 (Z_to_bv 64 want) x17
                                     (Z_to_bv 64 slot) x19 x20 (Z_to_bv 64 kind) x22 (Z_to_bv 64 (shadow_of FB)) x24
                                     (Z_to_bv 64 (V + 576)) (Z_to_bv 64 V) (Z_to_bv 64 (V + 192)) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (* a dead slot *)
    (forall (p n : Z) (y14 : word), slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (0, p, n) ->
       ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 A_TR_VOBX) (Z_to_bv 64 S1) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7
                                     (Z_to_bv 64 SPE) (Z_to_bv 64 S1) (Z_to_bv 64 V) (Z_to_bv 64 AddrA.d___str__23) (Z_to_bv 64 slot)
                                     x13 y14 x15 (Z_to_bv 64 want) x17
                                     (Z_to_bv 64 slot) x19 x20 (Z_to_bv 64 kind) x22 (Z_to_bv 64 (shadow_of FB)) x24
                                     (Z_to_bv 64 (V + 576)) (Z_to_bv 64 V) (Z_to_bv 64 (V + 192)) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (* the kind differs *)
    (forall (kd p n : Z), slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) -> kd <> 0 -> kd <> kind ->
       ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 A_TR_VOBJ) (Z_to_bv 64 S1) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7
                                     (Z_to_bv 64 SPE) (Z_to_bv 64 S1) (Z_to_bv 64 V) (Z_to_bv 64 AddrA.d___str__24) (Z_to_bv 64 slot)
                                     (Z_to_bv 64 kind) (Z_to_bv 64 kd) x15 (Z_to_bv 64 want) x17
                                     (Z_to_bv 64 slot) x19 x20 (Z_to_bv 64 kind) x22 (Z_to_bv 64 (shadow_of FB)) x24
                                     (Z_to_bv 64 (V + 576)) (Z_to_bv 64 V) (Z_to_bv 64 (V + 192)) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (* dsl_serialize's entry *)
    (forall (m' : word -> option byte) (p n : Z) (y14 : word), slot < 16 ->
       nth_error (mv_h v) (Z.to_nat slot) = Some (kind, p, n) -> kind <> 0 ->
       munch [(S1 + 568, S1 + 588); (S1 + 248, S1 + 256)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' V v ->
       rw_cells psegs m' (S1 + 568) [C8 (Z_to_bv 64 1469598103934665603); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (S1 + 248) [C8 (Z_to_bv 64 want)] ->
       ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 A_TR_VOBS) (Z_to_bv 64 S1) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7
                                     (Z_to_bv 64 SPE) (Z_to_bv 64 S1) (Z_to_bv 64 kind) (Z_to_bv 64 p) (Z_to_bv 64 n)
                                     (Z_to_bv 64 (S1 + 568)) y14 x15 (Z_to_bv 64 want) x17
                                     (Z_to_bv 64 slot) x19 x20 (Z_to_bv 64 kind) x22 (Z_to_bv 64 (shadow_of FB)) x24
                                     (Z_to_bv 64 (V + 576)) (Z_to_bv 64 V) (Z_to_bv 64 (V + 192)) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_serialize) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 S1) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7
                                  (Z_to_bv 64 SPE) (Z_to_bv 64 S1) (Z_to_bv 64 want) x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 slot) x19 x20 (Z_to_bv 64 kind) x22 (Z_to_bv 64 (shadow_of FB)) x24
                                  (Z_to_bv 64 (V + 576)) (Z_to_bv 64 V) (Z_to_bv 64 (V + 192)) x28 x29 x30 x31)
                           F (Z_to_bv 64 A_TR_VOBR) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB V8 SR KR WR V0 WF MI SZV VAM VS1 S1I S1B SAM SL536 SL456 SL568 SL248 RV RVS RS1 KRG KD KM KS.
    unfold VSIZE in *. unfold SHB in SL456.
    pose proof (munch_refl [(S1 + 568, S1 + 588); (S1 + 248, S1 + 256)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    assert (N81 : nshz V 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((V + 648 - 1) / 8 - V / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof SZV as SZVr. unfold shz0 in SZVr. rewrite N81 in SZVr. unfold shadow_of, SHB in SZVr.
    pose proof RVS as RVSr. rewrite N81 in RVSr. unfold shadow_of, SHB in RVSr. change (Z.of_nat 81) with 81 in RVSr.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (SVJ : Z.shiftr V 3 + 2147450880 + 81 <= S1 \/ S1 + 704 <= Z.shiftr V 3 + 2147450880).
    { clear - VAM SAM V8. rewrite !Z.shiftr_div_pow2 by (unfold amem_rng in VAM; lia). change (2 ^ 3) with 8.
      unfold amem_rng, HIGHMEM_LO, SHB in VAM, SAM. Z.div_mod_to_equations. lia. }
    pose proof V0 as V0k. pose proof V0 as V0c.
    vat_open V0.
    unfold A_TR_VOBR, A_TR_VOBX, A_TR_VOBJ, A_TR_VOBS in *.
    (* mv a6,a0 ; li a0,16 ; bltu slot,16 *)
    zstep. zstep. zstep.
    destruct (Z.lt_ge_cases slot 16) as [LT16|GE16].
    - brF_t Br. clear Br.
      (* sll ; sll ; sub ; add s11 -> &h[slot] *)
      zstep. zstep. zstep. zstep.
      rewrite ?Z.shiftl_mul_pow2 by lia. change (2^3) with 8. change (2^5) with 32.
      change 18446744073709551615 with (Z.ones 64). rewrite ?Z.land_ones by lia. rewrite ?(Z.mod_small _ (2^64)) by lia.
      change (Z.ones 64) with 18446744073709551615 in *.
      replace (V + 192 + (slot * 32 - slot * 8)) with (V + 192 + 24 * slot) by lia.
      assert (SHh : Z.shiftr (V + 192 + 24 * slot) 3 = Z.shiftr V 3 + (24 + 3 * slot))
        by (rewrite <- (shr3_add V (24 + 3 * slot)) by (unfold amem_rng in VAM; lia); f_equal; lia).
      assert (SHp : Z.shiftr (V + 192 + 24 * slot + 8) 3 = Z.shiftr V 3 + (25 + 3 * slot))
        by (rewrite <- (shr3_add V (25 + 3 * slot)) by (unfold amem_rng in VAM; lia); f_equal; lia).
      assert (SHn : Z.shiftr (V + 192 + 24 * slot + 16) 3 = Z.shiftr V 3 + (26 + 3 * slot))
        by (rewrite <- (shr3_add V (26 + 3 * slot)) by (unfold amem_rng in VAM; lia); f_equal; lia).
      (* srl ; ld a2,456(s1) ; add ; lb shadow(h[slot]) ; beqz *)
      zstep. zstep. zstep. try rewrite SHh. shz_rd SZVr (24 + 3 * slot). zstep. zstep. first [if_true| if_false].
      (* open h[slot] *)
      clear V0.
      apply (proj1 (VAT_hsplit psegs _ V v HL)) in V0c.
      destruct V0c as (VLO & VH & VHI).
      destruct (nth_error (mv_h v) (Z.to_nat slot)) as [[[kd p] n]|] eqn:NTH.
      2:{ exfalso. apply nth_error_None in NTH. unfold NHANDLES in HL. lia. }
      pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
      destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
      apply (proj1 (hcells_split3 psegs _ (V + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
      rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear VH1 VH2 VLO VHI.
      remember (V + 192 + 24 * slot) as hA eqn:EhA.
      (* lw a4,kd ; beqz a4 -> the dead line *)
      zstep. rewrite (sx32_small kd) by lia.
      zstep.
      destruct (Z.eq_dec kd 0) as [K0|K0].
      + (* a dead slot (+ 0x4d24): auipc ; addi a1 (.str.23) ; mv a0,s10 ; mv a2,s2 ; jal dsl_vnote *)
        subst kd. brF_t Br. clear Br.
        zstep. zstep. zstep. zstep. zstep.
        eapply KD; [exact LT16| first [exact NTH| reflexivity]].
      + brF_f Br. clear Br.
        (* beq a4,s5 -> the match ; else j the kind line *)
        zstep.
        destruct (Z.eq_dec kd kind) as [EK|NK].
        * brF_t Br. clear Br. subst kd.
          (* ld a1,536(s1) ; S := basis, 0, 0 ; a1 = &h.p ; srl ; ld a3,456(s1) ; add ; lbu shadow ; beqz *)
          zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          subst hA. try rewrite SHp. shz_rd SZVr (25 + 3 * slot). zstep. zstep. first [if_true| if_false].
          (* sd a6,248(s1) (want_h) ; a2 = &h.n ; srl ; add ; lbu shadow ; beqz *)
          zstep. zstep. zstep. zstep. try rewrite SHn. shz_rd SZVr (26 + 3 * slot). zstep. zstep. first [if_true| if_false].
          (* ld p ; ld n ; a3 = &S ; mv a0,s5 ; jal dsl_serialize *)
          zstep. zstep. zstep. zstep. zstep.
          eapply KS; [exact LT16| first [exact NTH| reflexivity]| exact K0| eassumption| eassumption| eassumption| | eassumption| eassumption].
          unfold VAT. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Frame.rw_cells_transport; [exact V0k| eassumption| eassumption|].
          cbn [disjoint_from]. rewrite vcells_size. unfold VSIZE. clear - VS1. lia.
        * brF_f Br. clear Br.
          (* j + 0x56e4 ; auipc ; addi a1 (.str.24) ; mv a0,s10 ; mv a2,s2 ; mv a3,s5 ; jal dsl_vnote (ra + 0x56fc) *)
          zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          subst hA. eapply KM; [exact LT16| first [exact NTH| reflexivity]| exact K0| exact NK].
    - brF_f Br. clear Br.
      (* auipc ; addi a1 (.str.22) ; j + 0x4d2c ; mv a0,s10 ; mv a2,s2 ; jal dsl_vnote (ra = the restore) *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      apply KRG. exact GE16.
  Qed.

  (** VOB3 (after dsl_serialize, + 0x4680, a0 = rc): rc <> 0 -> the unsupported line (a1 = .str.25, a2 = slot, a3 = kind,
      ra = + 0x46a0); else want_n from 424(s1) / s6 / s8 / s3, h' := (S.h ^ trunc) * prime into s3 (NOT stored back: r2),
      s6 / s8 RE-LOADED (456(s1): the shadow base, 520(s1): FB + 160), want_h from 248(s1), then n = want_n -> the
      stacked-argument note (suffix, pass / FAIL by h' = want_h; ra = + 0x5854, s2 = want_h, s3 = h'); n <> want_n -> the
      same note with FAIL (ra = + 0x5814); each at sp - 16 *)
  Lemma A_tr_VOB3 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB LO : Z)
      (slot kind want b0 b1 b2 b3 h n t rcv : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    0 <= slot < 256 -> 0 <= kind < 256 -> 0 <= want < 2^64 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    0 <= b3 < 256 -> 0 <= h < 2^64 -> 0 <= n < 2^64 -> (t = 0 \/ t = 1) -> 0 <= rcv < 2^64 ->
    16 <= S1 -> S1 + 704 <= 2^47 ->
    rw_cells psegs m (S1 + 424) [C8 (Z_to_bv 64 b0)] ->
    rw_cells psegs m (S1 + 456) [C8 (Z_to_bv 64 SHB)] ->
    rw_cells psegs m (S1 + 520) [C8 (Z_to_bv 64 (FB + 160))] ->
    rw_cells psegs m (S1 + 528) [C8 (Z_to_bv 64 1099511628211)] ->
    rw_cells psegs m (S1 + 248) [C8 (Z_to_bv 64 want)] ->
    rw_cells psegs m (S1 + 568) [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 n); C4 (Z_to_bv 64 t)] ->
    stk psegs m LO S1 -> LO + 16 <= S1 -> mem_inv psegs m ->
    ExecF.rng RNG S1 672 -> ExecF.rng RNG (S1 - 16) 16 ->
    let wn := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 in
    let hh := A_Vchk_lib.obj_closeA h t in
    let sfx := if t =? 0 then AddrA.d___str__28 else AddrA.d___str__27 in
    (* rcv <> 0: the unsupported line *)
    (rcv <> 0 ->
       ExecF.evtF psegs RNG Q (MS (oregsV S1 GP SPE S1 V FB (Z_to_bv 64 A_TR_VOBU) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrA.d___str__25) (Z_to_bv 64 slot) (Z_to_bv 64 kind) x14 x15 x16 x17
                                     (Z_to_bv 64 slot) (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 1) (Z_to_bv 64 kind) (Z_to_bv 64 (256 * b1))
                                     (Z_to_bv 64 b2) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (* n = want_n: the line, pass / FAIL by h' *)
    (forall (m' : word -> option byte), rcv = 0 -> n = wn ->
       munch [(S1 - 16, S1)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 - 16) [C8 (Z_to_bv 64 sfx);
                                    C8 (Z_to_bv 64 (if hh =? want then AddrA.d_dsl____str__7 else AddrA.d_dsl____str__8))] ->
       stk psegs m' LO (S1 - 16) ->
       ExecF.evtF psegs RNG Q (MS (oregsV (S1 - 16) GP SPE S1 V FB (Z_to_bv 64 A_TR_VOBE) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrA.d___str__26) (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 wn)
                                     (Z_to_bv 64 want) (Z_to_bv 64 wn) (Z_to_bv 64 hh)
                                     (Z_to_bv 64 want) (Z_to_bv 64 hh) (Z_to_bv 64 1) (Z_to_bv 64 kind) (Z_to_bv 64 SHB)
                                     (Z_to_bv 64 (FB + 160)) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    (* n <> want_n: the line, FAIL *)
    (forall (m' : word -> option byte), rcv = 0 -> n <> wn ->
       munch [(S1 - 16, S1)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 - 16) [C8 (Z_to_bv 64 sfx); C8 (Z_to_bv 64 AddrA.d_dsl____str__8)] ->
       stk psegs m' LO (S1 - 16) ->
       ExecF.evtF psegs RNG Q (MS (oregsV (S1 - 16) GP SPE S1 V FB (Z_to_bv 64 A_TR_VOBF) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrA.d___str__26) (Z_to_bv 64 slot) (Z_to_bv 64 kind) (Z_to_bv 64 wn)
                                     (Z_to_bv 64 want) (Z_to_bv 64 n) (Z_to_bv 64 hh)
                                     (Z_to_bv 64 slot) (Z_to_bv 64 hh) (Z_to_bv 64 1) (Z_to_bv 64 kind) (Z_to_bv 64 SHB)
                                     (Z_to_bv 64 (FB + 160)) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (oregsV S1 GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 rcv) x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 slot) (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 1) (Z_to_bv 64 kind) (Z_to_bv 64 (256 * b1))
                                  (Z_to_bv 64 b2) x28 x29 x30 x31)
                           F (Z_to_bv 64 A_TR_VOBS) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SR KR WR B0 B1 B2 B3 HR NR TT RCR S1L S1B SL424 SL456 SL520 SL528 SL248 SL568 ST LOS MI RS RS2
      wn hh sfx KU KE KF.
    unfold oregsV in *. unfold A_TR_VOBS, A_TR_VOBU, A_TR_VOBE, A_TR_VOBF in *. unfold SHB in *.
    pose proof (munch_refl [(S1 - 16, S1)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* bnez rc *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R0].
    2:{ brF_t Br. clear Br.
        (* auipc ; addi a1 (.str.25) ; mv a0,s10 ; mv a2,s2 ; mv a3,s5 ; jal dsl_vnote (ra + 0x46a0) *)
        zstep. zstep. zstep. zstep. zstep. zstep.
        apply KU. exact R0. }
    subst rcv. brF_f Br. clear Br.
    (* j ; ld b0 (424) ; or (256 b1 | b0) ; ld S.h ; ld S.n ; lw S.t *)
    zstep. zstep. zstep. zstep. zstep. zstep. rewrite (sx32_small t) by (clear - TT; lia).
    (* or (256 b3 | b2) ; sll ; or -> want_n ; snez ; xor ; ld prime ; mul -> s3 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* the step tactic leaves want_n in the land or the mod form, depending on the loaded modules' simplifications *)
    first [rewrite (lor4objM b0 b1 b2 b3) by lia| rewrite (lor4objV b0 b1 b2 b3) by lia]. fold wn.
    replace (Z.b2z (0 <? t)) with t by (clear - TT; destruct TT as [-> | ->]; reflexivity).
    rewrite <- (A_Vchk_lib.wz_modV (Z.lxor h t * 1099511628211)). fold (A_Vchk_lib.obj_closeA h t). fold hh.
    assert (HHR : 0 <= hh < 2^64) by (subst hh; unfold A_Vchk_lib.obj_closeA; apply Z.mod_pos_bound; lia).
    assert (WNR : 0 <= wn < 2^64) by (subst wn; lia).
    (* bne n,want_n *)
    zstep.
    destruct (Z.eq_dec n wn) as [EN|NN].
    - brF_f Br. clear Br.
      destruct (Z.eqb_spec hh want) as [EH|NH]; destruct TT as [-> | ->].
      + (* trunc 0: beqz taken ; a0 = .str.28 ; ld s6 ; ld s8 ; ld a5 (want_h) ; beq taken ; a2 = pass *)
        zstep. brF_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. brF_t Br. clear Br. zstep. zstep.
        zstep. carve_frame 16%nat ST.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KE; [reflexivity| exact EN| eassumption| eassumption| eassumption| eassumption| eassumption].
      + (* trunc 1: beqz not taken ; a0 = .str.27 ; j *)
        zstep. brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_t Br. clear Br. zstep. zstep.
        zstep. carve_frame 16%nat ST.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KE; [reflexivity| exact EN| eassumption| eassumption| eassumption| eassumption| eassumption].
      + zstep. brF_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. brF_f Br. clear Br. zstep. zstep. zstep.
        zstep. carve_frame 16%nat ST.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KE; [reflexivity| exact EN| eassumption| eassumption| eassumption| eassumption| eassumption].
      + zstep. brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_f Br. clear Br. zstep. zstep. zstep.
        zstep. carve_frame 16%nat ST.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KE; [reflexivity| exact EN| eassumption| eassumption| eassumption| eassumption| eassumption].
    - brF_t Br. clear Br.
      destruct TT as [-> | ->].
      + (* trunc 0: a0 = .str.28 ; ld s6 ; ld s8 ; add sp,-16 ; ... ; jal *)
        zstep. brF_t Br. clear Br. zstep. zstep. zstep. zstep.
        zstep. carve_frame 16%nat ST.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KF; [reflexivity| exact NN| eassumption| eassumption| eassumption| eassumption| eassumption].
      + zstep. brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep.
        zstep. carve_frame 16%nat ST.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply KF; [reflexivity| exact NN| eassumption| eassumption| eassumption| eassumption| eassumption].
  Qed.

  (** + 0x2abc (after the short line): j the fail tail *)
  Lemma A_tr_VOS : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
                    x31 : word),
    ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                                  x27 x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VF) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                                  x27 x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VOS) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold A_TR_VOS. zstep. unfold A_TR_VF in K. exact K. Qed.

  (** the jumps after the obj lines: + 0x46a0 (unsupported) and + 0x56fc (kind): j the restore + 0x4d38 *)
  Lemma A_tr_VOBj : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 V FB a : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x28 x29 x30 x31 : word),
    (a = A_TR_VOBU \/ a = A_TR_VOBJ) ->
    ExecF.evtF psegs RNG Q (MS (oregsV SP GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x22 x24 x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VOBX) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (oregsV SP GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x22 x24 x28 x29 x30 x31) F (Z_to_bv 64 a) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros EA K. unfold oregsV in *.
    destruct EA as [-> | ->]; [unfold A_TR_VOBU| unfold A_TR_VOBJ]; zstep; unfold A_TR_VOBX in K; exact K.
  Qed.

  (** the restore + 0x4d38: ld s6,456(s1) (the shadow base) ; ld s8,520(s1) (FB + 160) ; the fail tail + 0x4d40 (the join's file:
      s2 .. s5 free) *)
  Lemma A_tr_VOBx : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2^47 ->
    rw_cells psegs m (S1 + 456) [C8 (Z_to_bv 64 SHB)] ->
    rw_cells psegs m (S1 + 520) [C8 (Z_to_bv 64 (FB + 160))] ->
    ExecF.rng RNG S1 672 ->
    ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VF) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (oregsV S1 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x22 x24 x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VOBX) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S1L S1B SL456 SL520 RS1 K. unfold oregsV, lregs0j in *. unfold A_TR_VOBX.
    zstep. zstep. unfold A_TR_VF in K. exact K.
  Qed.

  (** + 0x5814 (want_n differs): add sp,16 ; j the fail tail *)
  Lemma A_tr_VOBf : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VF) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (oregsV (S1 - 16) GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  (Z_to_bv 64 SHB) (Z_to_bv 64 (FB + 160)) x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VOBF) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold oregsV, lregs0j in *. unfold A_TR_VOBF.
    zstep. replace (S1 - 16 + 16) with S1 by lia. zstep. unfold A_TR_VF in K. exact K.
  Qed.

  (** + 0x5854 (want_n agrees): add sp,16 ; bne s3,s2 -> the fail tail ; j the join. s2 = want_h, s3 = h' *)
  Lemma A_tr_VOBe : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB want got : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x28 x29 x30 x31 : word),
    0 <= want < 2^64 -> 0 <= got < 2^64 ->
    ExecF.evtF psegs RNG Q (MS (lregs0j GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 want) (Z_to_bv 64 got) x20 x21 x28 x29 x30 x31)
                              F (Z_to_bv 64 (if got =? want then A_TR_JOIN0 else A_TR_VF)) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (oregsV (S1 - 16) GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 want) (Z_to_bv 64 got) x20 x21
                                  (Z_to_bv 64 SHB) (Z_to_bv 64 (FB + 160)) x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VOBE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros WR GR K. unfold oregsV, lregs0j in *. unfold A_TR_VOBE.
    zstep. replace (S1 - 16 + 16) with S1 by lia. zstep.
    destruct (Z.eqb_spec got want) as [E|N].
    - brF_f Br. clear Br. zstep. try (replace (got =? want) with true in K by (symmetry; apply Z.eqb_eq; exact E)).
      unfold A_TR_JOIN0 in K. exact K.
    - brF_t Br. clear Br. try (replace (got =? want) with false in K by (symmetry; apply Z.eqb_neq; exact N)).
      unfold A_TR_VF in K. exact K.
  Qed.
End TrV5.
