(* reloc14 09a85f1409fe1666dd2adfec2a0b44d8 *)
(*                          (            ,        row 33): r2 port of         D17b/DUA/A_u16.v. Relabelled by symbol +
   offset (          's               over r2 AddrA, then                     /                 the image top
   AddrA.img_hi, A_SHGOT = AddrA.a___asan_memcpy_2 as           's Tr2/ShadowA).                                ASan
   dsl_u16 is RELOC-UB, 1 instruction (same code; its only difference is an address immediate to unnamed data).
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.A_u16. *)
(*           (ASan spike, NOT a deliverable): dsl_u16 on the set-16 dsl ASan image in Part D's walk style
   (Lib.Walk evt / zstep, DslSpec.VmCells), to measure what ASan's inline shadow checks cost a Part D walk.
   The shadow facts are bytes_at (u8ro) facts, so the store tactic carries them; shadow addresses are rewritten to
   their aligned base plus a literal granule offset before the load, and symbolic-index shadow reads get an explicit
   read fact from u8ro_read, as Part D's walks do for payload bytes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_DSL_U16 : Z := AddrA.f_dsl_u16.
Definition A_SHVAR : Z := AddrA.d___asan_shadow_memory_dynamic_address.      (* __asan_shadow_memory_dynamic_address *)
Definition A_SHGOT : Z := AddrA.a___asan_memcpy_2.      (* its GOT slot *)

Lemma shr3_add : forall x k, x mod 8 = 0 -> 0 <= x -> 0 <= k -> Z.shiftr (x + 8 * k) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k Hm Hx Hk. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z.mul_comm, Z.div_add by lia. reflexivity.
Qed.

Lemma shr3_16 : forall x, x mod 8 = 0 -> 0 <= x -> Z.shiftr (x + 16) 3 = Z.shiftr x 3 + 2.
Proof. intros x Hm Hx. exact (shr3_add x 2 Hm Hx ltac:(lia)). Qed.
Lemma shr3_32 : forall x, x mod 8 = 0 -> 0 <= x -> Z.shiftr (x + 32) 3 = Z.shiftr x 3 + 4.
Proof. intros x Hm Hx. exact (shr3_add x 4 Hm Hx ltac:(lia)). Qed.

Lemma shr3_mono : forall a b, 0 <= a -> a <= b -> Z.shiftr a 3 <= Z.shiftr b 3.
Proof. intros a b Ha Hab. rewrite !Z.shiftr_div_pow2 by lia. apply Z.div_le_mono; lia. Qed.

Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

(* an explicit read fact for the shadow byte at granule offset k of a zero-shadow region H (u8ro base zeros) *)
Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

Definition dsl_u16_postA (x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (u16_val v payload)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ VAT psegs m' vA (set_pc v (u16_pc v payload)).

Lemma A_u16_spec : forall (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32) (NP : nat)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre vA v payload ->
  stk psegs m lo sp -> lo + 16 <= sp -> AddrA.img_hi <= lo ->
  rw_cells psegs m A_SHGOT [C8 (Z_to_bv 64 A_SHVAR)] -> rw_cells psegs m A_SHVAR [C8 (Z_to_bv 64 2147450880)] ->
  (* shadow of the V header [vA, vA + 40): 5 zero bytes *)
  u8ro psegs m (Z.shiftr vA 3 + 2147450880) (repeat (Z_to_bv 8 0) 5) ->
  (* shadow of the program bytes: NP zero bytes from the program's first granule *)
  u8ro psegs m (Z.shiftr (mv_prog v) 3 + 2147450880) (repeat (Z_to_bv 8 0) NP) ->
  Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 < Z.of_nat NP ->
  (* the shadow bytes lie below V and the stack, and above the image *)
  AddrA.img_hi <= Z.shiftr vA 3 + 2147450880 -> Z.shiftr vA 3 + 2147450880 + 5 <= vA ->
  Z.shiftr vA 3 + 2147450880 + 5 <= sp - 16 ->
  AddrA.img_hi <= Z.shiftr (mv_prog v) 3 + 2147450880 ->
  Z.shiftr (mv_prog v) 3 + 2147450880 + Z.of_nat NP <= vA ->
  Z.shiftr (mv_prog v) 3 + 2147450880 + Z.of_nat NP <= sp - 16 ->
  vA + VSIZE <= sp - 16 -> mv_prog v + mv_prog_len v <= lo ->
  evt psegs (dsl_u16_postA x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 A_DSL_U16) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V PB MI PRE ST LO LOI GOT SHV SZV SZP NPB S1 S2 S3 S4 S5 S6 S7 SEPP.
  assert (HN5 : Z.of_nat (length (repeat (Z_to_bv 8 0) 5)) = 5) by (rewrite repeat_length; reflexivity).
  assert (HNP : Z.of_nat (length (repeat (Z_to_bv 8 0) NP)) = Z.of_nat NP) by (rewrite repeat_length; reflexivity).
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as Rpc. pose proof (wf_frame_end v WF) as Rfe. pose proof (wf_prog v WF) as Rpg.
  unfold zu64 in Rpc, Rfe, Rpg.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  vat_open V.
  unfold A_DSL_U16. unfold A_SHGOT, A_SHVAR in GOT, SHV.
  zstep. carve_frame 16%nat ST. zstep.
  (* auipc ; ld GOT ; ld shadow base *)
  zstep. zstep. zstep.
  (* mv a1,a0 ; addi a0,a0,16 ; srli ; add ; lbu shadow(vA+16) ; bnez *)
  zstep. zstep. zstep. zstep.
  rewrite (shr3_16 vA) by lia. shz_rd SZV 2.
  zstep. zstep. if_false.
  (* addi a2,a1,32 ; srli ; add ; lbu shadow(vA+32) ; bnez *)
  zstep. zstep. zstep. rewrite (shr3_32 vA) by lia. shz_rd SZV 4.
  zstep. zstep. if_false.
  (* ld frame_end ; ld pc ; bgeu pc,frame_end *)
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  - (* a first byte is left in the frame *)
    br_f K2. clear K2.
    (* shadow(vA) ; shadow(vA+16) again *)
    zstep. zstep. shz_rd SZV 0. rewrite Z.add_0_r in RD1. zstep. zstep. if_false.
    zstep. zstep. if_false.
    (* ld prog ; addi pc+1 ; sd pc+1 ; add prog+pc ; srli ; add *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    (* lb shadow(prog+pc) ; bnez *)
    pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia)) as M1.
    pose proof (shr3_mono (mv_prog v + mv_pc v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2.
    shz_rd SZP (Z.shiftr (mv_prog v + mv_pc v) 3 - Z.shiftr (mv_prog v) 3).
    zstep. zstep. if_false.
    (* lbu a2,0(prog+pc) ; j *)
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
    pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b1 (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB1.
    zstep. zstep.
    (* second byte: lbu shadow(vA+16) ; bnez ; ld pc ; bgeu pc,frame_end *)
    shz_rd SZV 2. zstep. zstep. if_false.
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
    + br_f K3. clear K3.
      zstep. zstep. shz_rd SZV 0. zstep. zstep. if_false.
      shz_rd SZV 2. zstep. zstep. if_false.
      (* ld prog ; addi ; sd ; add ; srli ; add *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 1)) ltac:(lia) ltac:(lia)) as M3.
      pose proof (shr3_mono (mv_prog v + (mv_pc v + 1)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M4.
      shz_rd SZP (Z.shiftr (mv_prog v + (mv_pc v + 1)) 3 - Z.shiftr (mv_prog v) 3).
      zstep. zstep. if_false.
      destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 1) b2 (wa (mv_prog v + (mv_pc v + 1))) PB NB2 ltac:(lia) eq_refl) as RB2.
      zstep. zstep. zstep. zstep.
      (* epilogue *)
      zstep. zstep. release_frame FR ST sp. zstep.
      apply evt_done. unfold dsl_u16_postA.
      pose proof (bv_unsigned_in_range 8 b1) as R1. pose proof (bv_unsigned_in_range 8 b2) as R2.
      unfold bv_modulus in R1, R2. change (2 ^ Z.of_N 8) with 256 in R1, R2.
      replace (Z.lor (Z.shiftl (bv_unsigned b2) 8 mod 18446744073709551616) (bv_unsigned b1)) with (u16_val v payload).
      2: { unfold u16_val, u16_fun, obyte.
           replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia).
           replace (mv_pc v + 1 <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia).
           cbn [fst]. rewrite ZB1, ZB2, Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
           rewrite Z.mod_small by lia. rewrite (lor_bytes (bv_unsigned b1) (bv_unsigned b2)) by lia. lia. }
      do 9 eexists. split; [reflexivity|].
      replace (set_pc v (u16_pc v payload)) with (set_pc v (mv_pc v + 2)).
      2: { f_equal. unfold u16_pc, u16_fun, obyte.
           replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia).
           replace (mv_pc v + 1 <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia).
           cbn [snd]. lia. }
      vat_close. exact V.
    + br_t K3. clear K3.
      zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
      apply evt_done. unfold dsl_u16_postA.
      pose proof (bv_unsigned_in_range 8 b1) as R1. unfold bv_modulus in R1. change (2 ^ Z.of_N 8) with 256 in R1.
      replace (Z.lor 0 (bv_unsigned b1)) with (u16_val v payload).
      2: { unfold u16_val, u16_fun, obyte.
           replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia).
           replace (mv_pc v + 1 <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
           cbn [fst]. rewrite ZB1, Z.lor_0_l. lia. }
      do 9 eexists. split; [reflexivity|].
      replace (set_pc v (u16_pc v payload)) with (set_pc v (mv_pc v + 1)).
      2: { f_equal. unfold u16_pc, u16_fun, obyte.
           replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia).
           replace (mv_pc v + 1 <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
           cbn [snd]. lia. }
      vat_close. exact V.
  - (* no byte left: li a2,0 ; shadow(vA+16) ; ld pc ; bgeu taken ; li a0,0 ; or ; epilogue *)
    br_t K2. clear K2.
    zstep. shz_rd SZV 2. zstep. zstep. if_false.
    zstep. zstep. br_t K3. clear K3.
    zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evt_done. unfold dsl_u16_postA.
    assert (E0 : (mv_pc v <? mv_frame_end v) = false) by (apply Z.ltb_ge; lia).
    assert (UV0 : u16_val v payload = 0).
    { unfold u16_val, u16_fun, obyte. rewrite E0. cbn zeta iota. rewrite E0. reflexivity. }
    rewrite UV0.
    do 9 eexists. split; [reflexivity|].
    replace (set_pc v (u16_pc v payload)) with v.
    2: { unfold u16_pc, u16_fun, obyte. rewrite E0. cbn zeta iota. rewrite E0. cbn [snd]. destruct v; reflexivity. }
    vat_close. exact V.
Qed.
