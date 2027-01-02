(*                        (                , for           ): D17b/DUA/Tr2/Sp/A_serU32A.v, r2 edition, a PATHS-ONLY port:
   dsl_ser_u32 is byte-identical in the 11-15 and r2 ASan images (align/dsl_ser_u32 alignment: 68 instructions, the only
   difference objdump's annotation of the same add), so the statements and the proof are 11-15's (       
   D17b/DUA/Sp/A_serU32A through relabel_a1 / repath_a1); its bundle import A_serBytesA is the r2 edition, whose
   image-free definitions (ser_cellsA, shr_off, nshz_valB) are unchanged. *)
(*         (ASan serializers, r0 DRAFT           ;           item 1): dsl_ser_u32(S, v) on the dsl ASan image (set 17,
   [a1115]), in the footprint form: v's four little-endian bytes into a 16-byte stack frame (not shadow-checked), then
   the inline FNV loop over them into S (S's shadow checked before each S access), the 4 MiB cap and the flag as
   dsl_serialize's bytes case. The twin of U's                (there a call to dsl_ser_bytes). Compositional over
   the S cells of a whole stream: [s] -> [s ++ ser_u32 v]. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem RunConst Frame SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require H_serbytes H_seru32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serBytesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_DSL_SER_U32 : Z := AddrA.f_dsl_ser_u32.                        (** [a1115] *)
Definition A_U32_LOOP : Z := (addr! (AddrA.f_dsl_ser_u32 + 0x80)).           (** [a1115]: the FNV loop's head *)

(** the S cells of a whole stream (ArmStmtA.S_cellsNA's, at an address) *)
Definition scellsA (m : mem) (A : Z) (s : list Z) : Prop :=
  rw_cells psegs m A [C8 (wz (fnv64 (firstn (Z.to_nat 4194304) s))); C8 (wz (zlength (firstn (Z.to_nat 4194304) s)));
                      C4 (wz (if zlength s <=? 4194304 then 0 else 1))].

(** H_serbytes.ser_cells_conv at the ASan image: the loop's cells over the accepted prefix of [s] are the cells of
    [s ++ bz], over an abstract cap [K] *)
Lemma ser_cells_convA_K : forall (K : nat) (m' : mem) (A : Z) (s bz : list Z) (n : Z),
  Z.of_nat K = 4194304 -> Z.of_nat (length bz) = n -> 0 < n ->
  A_serBytesA.ser_cellsA m' A (firstn K s) (if zlength s <=? 4194304 then 0 else 1) bz n ->
  rw_cells psegs m' A [C8 (wz (fnv64 (firstn K (s ++ bz)))); C8 (wz (zlength (firstn K (s ++ bz))));
                       C4 (wz (if zlength (s ++ bz) <=? 4194304 then 0 else 1))].
Proof.
  intros K m' A s bz n EK LEN N0 CASES.
  assert (LACC : zlength (firstn K s) = Z.min 4194304 (zlength s)) by (unfold zlength; rewrite length_firstn; lia).
  destruct CASES as [(ROOMn & SC)|(j & Hj & CAPj & SC)].
  - rewrite LACC in ROOMn.
    assert (SL : zlength s + n <= 4194304) by lia.
    rewrite (H_serbytes.acc_all K s bz) by (rewrite length_firstn; unfold zlength in SL; lia).
    replace (zlength s <=? 4194304) with true in SC by (symmetry; apply Z.leb_le; lia).
    replace (zlength (s ++ bz) <=? 4194304) with true by (symmetry; apply Z.leb_le; unfold zlength in *; rewrite length_app; lia).
    replace (zlength (firstn K s ++ bz)) with (zlength (firstn K s) + n) by (unfold zlength; rewrite length_app; lia).
    exact SC.
  - rewrite LACC in CAPj.
    rewrite (H_serbytes.acc_cap K s bz (Z.to_nat j)) by (rewrite ?length_firstn; unfold zlength in *; lia).
    replace (zlength (s ++ bz) <=? 4194304) with false by (symmetry; apply Z.leb_gt; unfold zlength in *; rewrite length_app; lia).
    replace (zlength (firstn K s ++ firstn (Z.to_nat j) bz)) with (zlength (firstn K s) + j)
      by (unfold zlength; rewrite length_app, (length_firstn (Z.to_nat j)); lia).
    exact SC.
Qed.

(** an 8-byte junk cell as a 4-byte cell and four one-byte cells (H_seru32.cb8_bytes4 at the ASan image) *)
Lemma cb8_bytes4A : forall (m : mem) A (j : list byte) rest,
  rw_cells psegs m A (CB 8 j :: rest) ->
  exists b0 b1 b2 b3 b4 b5 b6 b7 : byte,
    rw_cells psegs m A (CB 4 [b0; b1; b2; b3] :: C1 b4 :: C1 b5 :: C1 b6 :: C1 b7 :: rest).
Proof.
  intros m A j rest H. pose proof H as [[[WJ WR] _] _]. cbn [cell_wf] in WJ.
  destruct j as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 j]]]]]]]]]; cbn [length] in WJ; try discriminate WJ.
  exists b0, b1, b2, b3, b4, b5, b6, b7. eapply rw_cells_recast; [exact H| | reflexivity| reflexivity].
  cbn [cells_wf cell_wf length]. repeat split; exact WR.
Qed.

Section SerU32A.
  Context {rc : runConstT}.

  Local Ltac srd H k a :=
    lazymatch type of H with bytes_at ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
      let RD := fresh "RD" in
      pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) a H
                    ltac:(apply nth_error_repeat; lia) ltac:(lia) ltac:(f_equal; lia)) as RD
    end.
  (** an [sb] of a non-literal register: name its byte, file the store *)
  Local Ltac sbF_fix :=
    lazymatch goal with
    | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 ?w)) _) => change (le1 w) with [Z_to_bv 8 (bv_unsigned w)]; mem_after_store
    end.

  (** the loop at [a1115] from round [i] of 4 (k = 4 - i rounds left), through the epilogue: i bytes taken
      (S = h_i, c + i, tr), a1 = 4 - i, t0 = c + 1 + i, a6 = c + i - 4 MiB, a5 = the buffer + i, t1 = the FNV prime,
      a7 / a4 = S's / S + 8's shadow, a3 = the shadow base *)
  Lemma ser_u32_loopA : forall (k : nat) (Q : machine_state -> Prop) (RNG : footprint) (S QS sp lo i : Z)
      (acc : list Z) (tr : Z) (b0 b1 b2 b3 : byte) (jb : list byte) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + SHB -> QS + 3 <= S -> QS + 3 <= HIGHMEM_LO ->
    HIGHMEM_LO <= lo -> lo + 16 <= sp -> sp <= 2^47 -> (S + 20 <= lo \/ sp <= S) -> bv_unsigned x1 mod 2 = 0 ->
    0 <= zlength acc <= 4194304 -> 0 <= i < 4 -> zlength acc + i <= 4194304 -> Z.of_nat k = 4 - i ->
    munch [(sp - 16, sp); (S, S + 20)] m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
    id (bytes_at psegs m0 QS (repeat (Z_to_bv 8 0) 3)) -> stk psegs m lo (sp + -16) ->
    rw_cells psegs m (sp + -16) [CB 4 jb; C1 b0; C1 b1; C1 b2; C1 b3; C8 x1] ->
    rw_cells psegs m S [C8 (wz (fnv64 (acc ++ firstn (Z.to_nat i) (map bv_unsigned [b0; b1; b2; b3]))));
                        C8 (wz (zlength acc + i)); C4 (wz tr)] ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG (sp - 16) 16 ->
    (forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 : word),
       munch [(sp - 16, sp); (S, S + 20)] m0 m' -> wmono psegs m0 m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       A_serBytesA.ser_cellsA m' S acc tr (map bv_unsigned [b0; b1; b2; b3]) 4 ->
       evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22
                                 x23 x24 x25 x26 x27 y28 x29 x30 x31)
                            F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz (sp + -16)) x3 x4 (wz (zlength acc + 1 + i)) (wz 1099511628211) x7 x8 x9 (wz S)
                              (wz (4 - i)) (wz (S + 8)) (wz SHB) (wz (QS + 1)) (wz (sp + -12 + i))
                              (wz (zlength acc + i - 4194304)) (wz QS) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                              x30 x31)
                         F (wz A_U32_LOOP) fc None m (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros until x31;
      intros S8 SH S47 EQS QS3 QSB LOH LO SP47 APART RA ACL Hi Hc Hk MU WM MI SZSh ST FR SC RS RQS RF K; [lia|].
    unfold A_U32_LOOP in *.
    set (bz := map bv_unsigned [b0; b1; b2; b3]) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = 4%nat) by reflexivity.
    pose proof (H_serbytes.fnv64_range (acc ++ firstn (Z.to_nat i) bz)) as Rh.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu. pose proof LOH as LOHu. unfold HIGHMEM_LO in LOHu.
    pose proof QSB as QSBu. unfold HIGHMEM_LO in QSBu.
    assert (LO0 : 0 <= lo) by lia.
    (* S's shadow at the current memory: the stores so far hit the frame and S *)
    assert (SZS1 : bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3)).
    { unfold id in SZSh. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
        [exact SZSh| exact MU| intros j Hj; rewrite repeat_length in Hj; cbn [outside]; repeat split; try exact I; lia]. }
    (* beqz a6 (the cap counter) *)
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    - (* the cap: addi a0,a0,16 ; srli ; add ; lb = S + 16's shadow ; bnez (not taken) ; li a1,1 ; sw ; ld ra ; ret *)
      brF_t K0. clear K0.
      zstep. zstep. zstep.
      rewrite (A_serBytesA.shr_off S 16 2) by lia. rewrite <- EQS.
      srd SZS1 2 (wa (QS + 2)). clear SZS1.
      zstep. zstep. if_false.
      zstep. zstep.
      zstep. release_frame FR ST sp. zstep. zstep.
      eapply K; [exact MU| exact WM| exact MI| exact ST|].
      right. exists i. split; [lia|]. split; [exact CAP|]. exact SC.
    - brF_f_by K0 ltac:(change 18446744073709551615 with (Z.ones 64) in K0; rewrite Z.land_ones in K0 by lia;
                        Z.div_mod_to_equations; lia).
      clear K0.
      (* lbu a7 = S's shadow ; bnez (not taken) *)
      srd SZS1 0 (wa QS). clear SZS1.
      zstep. zstep. if_false.
      (* lbu a7 = the buffer's byte i ; ld t3 = h ; xor ; mul *)
      pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (sp + -16)
                           [CB 4 jb] [C1 b0; C1 b1; C1 b2; C1 b3; C8 x1]) FR) as [_ BUF].
      pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m _
                           [C1 b0; C1 b1; C1 b2; C1 b3] [C8 x1]) BUF) as [BUF' _]. clear BUF.
      apply rw_cells_bytes_at in BUF'.
      cbn [cells_size csize cells_bytes cbytes app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in BUF'.
      replace (sp + -16 + Z.of_nat 4) with (sp + -12) in BUF' by lia.
      destruct (nth_error_in [b0; b1; b2; b3] i ltac:(lia) ltac:(cbn [length]; lia)) as (b & NB & ZB).
      pose proof (u8ro_read psegs _ (sp + -12) [b0; b1; b2; b3] i b (wa (sp + -12 + i)) BUF' NB ltac:(lia) eq_refl) as RDB.
      clear BUF'.
      zstep. zstep. zstep. zstep.
      fold (acc ++ firstn (Z.to_nat i) bz).
      replace (wz (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
        with (wz (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
        by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
            rewrite (firstn_S_snoc _ _ (bv_unsigned b)) by (rewrite nth_error_map, NB; reflexivity);
            rewrite app_assoc, H_serbytes.fnv64_snoc; unfold fnv_step, m64, ones64, fnv_prime;
            change 18446744073709551615 with (Z.ones 64);
            rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
      (* sd h *)
      zstep.
      (* lbu a7 = S + 8's shadow ; bnez (not taken) ; sd t0 = the count *)
      lazymatch goal with M : munch _ _ ?mf |- _ =>
        assert (SZS2 : bytes_at psegs mf QS (repeat (Z_to_bv 8 0) 3))
          by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
              [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside]; repeat split; try exact I; lia])
      end.
      srd SZS2 1 (wa (QS + 1)). clear SZS2.
      zstep. zstep. if_false.
      zstep.
      (* addi t0,1 ; addi a1,-1 ; addi a5,1 ; addi a6,1 ; bnez a1 *)
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec (i + 1) 4) as [END|MORE].
      + (* the last byte: bnez not taken ; j the epilogue ; ld ra ; addi sp ; ret *)
        brF_f Br. clear Br. zstep.
        zstep. release_frame FR ST sp. zstep. zstep.
        eapply K; [exact MU| exact WM| exact MI| exact ST|].
        left. split; [lia|].
        rewrite firstn_all2 in SC by (rewrite LBZ; lia).
        replace (c + 4) with (c + 1 + i) by lia. exact SC.
      + brF_t Br. clear Br.
        replace (sp + -12 + i + 1) with (sp + -12 + (i + 1)) by lia.
        replace (4 - i + -1) with (4 - (i + 1)) by lia.
        replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia.
        replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
        replace (c + 1 + i) with (c + (i + 1)) in SC by lia.
        eapply (IH Q RNG S QS sp lo (i + 1) acc tr b0 b1 b2 b3 jb m0); try eassumption; try lia.
  Qed.

  Lemma ser_u32A : forall (Q : machine_state -> Prop) (RNG : footprint) (S QS v sp lo : Z) (s : list Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + SHB -> QS + 3 <= S ->
    sp mod 16 = 0 -> HIGHMEM_LO <= lo -> lo + 16 <= sp -> sp <= 2^47 -> (S + 20 <= lo \/ sp <= S) ->
    bv_unsigned x1 mod 2 = 0 ->
    mem_inv psegs m -> stk psegs m lo sp -> shbase_ok psegs m -> bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3) ->
    scellsA m S s ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG (sp - 16) 16 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 : word),
       munch [(sp - 16, sp); (S, S + 20)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       scellsA m' S (s ++ DslState.ser_u32 v) ->
       evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22
                                 x23 x24 x25 x26 x27 y28 x29 x30 x31)
                            F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz S) (wz v) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                              x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_DSL_SER_U32) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S8 SH S47 EQS QS3 SP16 LOH LO SP47 APART RA MI ST SHB0 SZS SC RS RQS RF RIMG K.
    unfold A_DSL_SER_U32, scellsA in *.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu. pose proof LOH as LOHu. unfold HIGHMEM_LO in LOHu.
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (QSB : QS + 3 <= HIGHMEM_LO).
    { rewrite EQS. unfold HIGHMEM_LO, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    pose proof QSB as QSBu. unfold HIGHMEM_LO in QSBu.
    assert (SZSh : id (bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3))) by exact SZS. clear SZS.
    pose proof (munch_refl [(sp - 16, sp); (S, S + 20)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    set (acc := firstn (Z.to_nat 4194304) s) in *.
    set (tr := if zlength s <=? 4194304 then 0 else 1) in *.
    assert (ACL : 0 <= zlength acc <= 4194304) by (unfold zlength; subst acc; rewrite length_firstn; lia).
    (* addi sp,-16 ; sd ra,8(sp) *)
    zstep. carve_frame 16%nat ST. zstep.
    (* auipc ; ld a2 = the shadow base's .got slot ; srli a5,a1,8 ; ld a3 = the shadow base ; srli a6 ; srli a7 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    (* addi a2,a0,8 ; srli a4,a2,3 ; add a4,a4,a3 ; lbu t0 = shadow(S + 8) *)
    zstep. zstep. zstep.
    rewrite (A_serBytesA.shr_off S 8 1) by lia. rewrite <- EQS.
    lazymatch goal with M : munch _ _ ?mf |- _ =>
      assert (SZS1 : bytes_at psegs mf QS (repeat (Z_to_bv 8 0) 3))
        by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
            [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside]; repeat split; try exact I; lia])
    end.
    srd SZS1 1 (wa (QS + 1)). clear SZS1.
    zstep.
    (* the frame's 8-byte junk as the buffer's four bytes ; sb a1,4(sp) .. sb a7,7(sp) *)
    match goal with H : rw_cells psegs ?mx (sp + -16) [CB 8 ?jb; C8 x1] |- _ =>
      destruct (cb8_bytes4A mx (sp + -16) jb [C8 x1] H) as (j0 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & FRs); clear H end.
    zstep. sbF_fix. zstep. sbF_fix. zstep. sbF_fix. zstep. sbF_fix.
    (* bnez t0 (not taken) *)
    zstep. if_false.
    (* ld t0 = c ; lui a6 ; li a1,4 ; addi a5,sp,4 ; srli a7,a0,3 ; add a6,t0,a6 ; srli t1,t0,22 ; sltu ; addi -1 ;
       and ; li t1,1 ; add a7,a7,a3 ; slli t1,40 ; addi t0,1 ; addi t1,435 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (A_serBytesA.cap_ctr_landA (zlength acc)) by lia. rewrite <- EQS.
    (* the loop from round 0, over the four stored bytes *)
    lazymatch goal with H : rw_cells psegs ?mx (sp + -16) [CB 4 ?jb'; C1 ?c0; C1 ?c1; C1 ?c2; C1 ?c3; C8 x1] |- _ =>
      pose proof (ser_u32_loopA 4%nat Q RNG S QS sp lo 0 acc tr c0 c1 c2 c3 jb' m mx F fc) as L0 end.
    rewrite !Z.add_0_r, Z.sub_0_r in L0.
    change (firstn (Z.to_nat 0) ?l) with (@nil Z) in L0. rewrite app_nil_r in L0.
    eapply L0; clear L0; try eassumption; try lia.
    (* the loop's cells are the cells of [s ++ ser_u32 v] *)
    intros m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 MU' WM' MI' ST' SCs.
    eapply K; [exact MU'| exact WM'| exact MI'| exact ST'|].
    change 18446744073709551615 with (Z.ones 64) in SCs. rewrite !Z.land_ones in SCs by lia.
    change (2 ^ 64) with 18446744073709551616 in SCs.
    rewrite H_seru32.ser_u32_bytes in SCs.
    exact (ser_cells_convA_K (Z.to_nat 4194304) m' S s (DslState.ser_u32 v) 4 (Z2Nat.id 4194304 ltac:(lia))
             eq_refl ltac:(lia) SCs).
  Qed.
End SerU32A.
