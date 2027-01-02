(*            (shared C5               , rules               ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                      (                      ;                ): r2 ASan edition. retarget_r5 (         , ASan AddrA pair):
   no literal to relabel. RETARGET (proof only): the epilogue proof's `assert (Ei : AddrA.img_hi = <11-15 image top, decimal>)
   by reflexivity` is dropped: AddrA.img_hi is a literal notation, so the assertion was vacuous on 11-15 and false on r2.
        the eight shadow-byte stores `do 8 (zstep; ..)` (1.98 s u in one sentence) are split into two `do 4` sentences.
   No statement changes. *)
(* pc-inflate (ASan arm 22's inflateSync,           ): the epilogue of inflateSync on the dsl ASan image,
   A_INFLATESYNC + 0x61c .. ret (zlib 1.4; + 0x878 at 1.3.1), on the fake-frame path (a0 = F <> 0): the buffer's shadow byte f8 (out of scope),
   the frame's magic retired (F + 0 = 0x45e0360e), the frame's 8 shadow bytes f5, the slot flag cleared through the flag
   pointer the frame keeps at F + 56, a0 = a1 (the result), sp = s0 - 224, the 13 restores, ret. The frame then leaves
   the heap's block list (FrameA.fake_release_a); the flag is a writable byte (FrameFlagA.fake_flag_a). The same
   shape as           's ZIBA/IbEpiA for inflateBack, walked here with the zstep kit. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
Local Notation FKB0 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 0) F
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 0)).
Local Notation fflag := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag.

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.
Local Ltac showc := lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => idtac "COND:" c
  | |- evtF _ _ _ (MS _ _ ?pc _ _ _ _) => idtac "PC:" pc end.

(** a one-byte cell is the memory's own byte, above the image *)
Lemma rw_c1_ownI : forall (m : mem) a b, rw_cells psegs m a [C1 b] -> AddrA.img_hi <= a < 2 ^ 63 ->
  m (Z_to_bv 64 a) = Some b.
Proof.
  intros m a b [[_ (B0 & B1 & B)] _] Ha.
  specialize (B 0%nat ltac:(cbn; lia)). cbn [Z.of_nat nth cells_bytes cbytes app] in B. rewrite Z.add_0_r in B.
  rewrite ref_mrd_overlay in B by (rewrite wa_unsigned by lia; lia). unfold wa in B. exact B.
Qed.

(** a cell group's bytes are the memory's own, above the image *)
Lemma rw_cells_someI : forall (m : mem) A cs, rw_cells psegs m A cs -> AddrA.img_hi <= A ->
  A + Z.of_nat (cells_size cs) <= 2 ^ 63 ->
  forall x : word, A <= bv_unsigned x < A + Z.of_nat (cells_size cs) -> m x <> None.
Proof.
  intros m A cs [[Hwf (B0 & B1 & B)] _] HA HT x Hx.
  rewrite cells_bytes_length in B by exact Hwf.
  specialize (B (Z.to_nat (bv_unsigned x - A)) ltac:(lia)).
  rewrite Z2Nat.id in B by lia. replace (A + (bv_unsigned x - A)) with (bv_unsigned x) in B by lia.
  rewrite ref_mrd_overlay in B by (rewrite wa_unsigned by lia; lia).
  unfold wa in B. rewrite Z_to_bv_bv_unsigned in B. rewrite B.
  apply nth_error_Some. rewrite cells_bytes_length by exact Hwf. lia.
Qed.

Section ExitA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI.

  (** + 0x61c with a1 = the result rc, a0 = s8 = the fake frame F, s9 = its shadow address, s0 = the entry's sp SP
      (zlib 1.4, mmap-port           , a14.dis         + 0x61c .. + 0x6c4; 1.3.1: + 0x878, a2 / s10 / s11):
      back at the saved ra with a0 = rc, sp = SP and the 13 saved registers; the frame released *)
  Definition isync_exitA : Prop :=
    forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint)
           (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate) (LB : list ablock) (m : mem)
           (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (SP F r : Z) (j0 : word) (b0 b1 b2 b3 b4 b5 b6 b7 : byte)
           (v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : word)
           (x1 x2 x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x27 x28 x29 x30 x31 : word),
      AHEAPa L RNG st (FKB0 F :: LB) m -> mem_inv psegs m ->
      0 < F -> F mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk F (F + 64) ->
      ATOP + 4096 + 224 <= SP -> SP <= 2 ^ 47 -> SP mod 16 = 0 -> -2 ^ 31 <= r < 2 ^ 31 ->
      rw_cells psegs m F [C8 j0] ->
      rw_cells psegs m (F + 56) [C8 (wz (fflag L 0 F))] ->
      rw_cells psegs m (Z.shiftr F 3 + 2147450880) [C1 b0; C1 b1; C1 b2; C1 b3; C1 b4; C1 b5; C1 b6; C1 b7] ->
      rw_cells psegs m (SP - 104) [C8 v27; C8 v26; C8 v25; C8 v24; C8 v23; C8 v22; C8 v21; C8 v20; C8 v19; C8 v18;
                                   C8 v9; C8 v8; C8 v1] ->
      rng RNG F 64 -> rng RNG (Z.shiftr F 3 + 2147450880) 8 -> rng RNG (SP - 224) 224 ->
      (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         AHEAPa L RNG st LB m' -> mem_inv psegs m' -> wmono psegs m m' ->
         munch [(F, F + 8); (Z.shiftr F 3 + 2147450880, Z.shiftr F 3 + 2147450880 + 8);
                (fflag L 0 F, fflag L 0 F + 1)] m m' ->
         Q (MS (mkR v1 (wz SP) x3 x4 y5 y6 y7 v8 v9 (wz r) y11 y12 y13 y14 y15 y16 y17 v18 v19 v20 v21 v22 v23 v24 v25
                    v26 v27 y28 y29 y30 y31)
               FR (ret_pc v1) fc None m' (seg_rom psegs))) ->
      evtF psegs RNG Q
        (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz SP) x9 (wz F) (wz r) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                 (wz F) (wz (Z.shiftr F 3 + 2147450880)) x26 x27 x28 x29 x30 x31)
            FR (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x61c))) fc None m (seg_rom psegs)).

  Lemma isync_exitA_ok : isync_exitA.
  Proof.
    unfold isync_exitA.
    intros L RNG st LB m FR fc Q SP F r j0 b0 b1 b2 b3 b4 b5 b6 b7 v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27
      x1 x2 x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x27 x28 x29 x30 x31
      HA MI F0 F64 FAB SPL SPH SP16 RR CF0 CFL CSH CSV RF RFS RSV K.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    (* the slot flag: a writable byte holding 1, apart from the frame, below ATOP *)
    destruct (FFA L RNG st (FKB0 F :: LB) m 0 F _ HA (or_introl eq_refl)) as (CFG & RFG & FGB & FGT & FGD & _).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in CFG.
    pose proof (FGD _ (or_introl eq_refl)) as FGF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FGF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in FGF. change (2 ^ (6 + 0)) with 64 in FGF.
    set (FL := fflag L 0 F) in *.
    assert (EFL : id (FL = fflag L 0 F)) by reflexivity. clearbody FL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in FAB, FGB.
    assert (SVB : 2147450880 <= Z.shiftr F 3 + 2147450880 /\ Z.shiftr F 3 + 2147450880 + 8 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    set (SVF := Z.shiftr F 3 + 2147450880) in *.
    assert (ESVF : id (SVF = Z.shiftr F 3 + 2147450880)) by reflexivity. clearbody SVF.
    (* the save area in the walk kit's base + offset form *)
    replace (SP - 104) with (SP + -104) in CSV by lia.
    pose proof (munch_refl [(F, F + 8); (SVF, SVF + 8); (FL, FL + 1)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a2,-8 ; sb a2,4(s9) (the buffer out of scope; a byte store of `le1 (wz _)`, absorbed by hand) *)
    zstep. zstep. rewrite ShadowKitA.le1_Z. mem_after_store.
    (* lui ; addw ; sd a2,0(s8) (the magic retired) ; beqz a0 (a fake frame) *)
    zstep. zstep. zstep. zstep. brF_f K0. clear K0.
    (* li a2,-11 ; eight sb a2 (the frame's shadow f5) *)
    zstep. do 4 (zstep; rewrite ShadowKitA.le1_Z; mem_after_store).
    do 4 (zstep; rewrite ShadowKitA.le1_Z; mem_after_store).
    (* ld a0,56(a0) (the slot flag's address) ; sb zero,0(a0) ; j *)
    zstep. zstep. try (rewrite ShadowKitA.le1_Z; mem_after_store). zstep.
    (* mv a0,a1 ; add sp,s0,-224 ; the 13 restores ; add sp,sp,224 ; ret *)
    zstep. zstep. do 13 zstep. zstep. zstep.
    apply evtF_done.
    lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) => rename mf into mF end.
    (* the memory only grew: off the three store ranges it is m's, on them the cells now hold bytes *)
    assert (GRf : forall x, m x <> None -> mF x <> None).
    { intros x Hx. pose proof (bv_unsigned_in_range 64 x) as Hu. unfold bv_modulus in Hu. change (2 ^ Z.of_N 64) with (2 ^ 64) in Hu.
      destruct (Z.leb F (bv_unsigned x) && Z.ltb (bv_unsigned x) (F + 8))%bool eqn:I1.
      { apply andb_true_iff in I1. destruct I1 as [I1 I2]. apply Z.leb_le in I1. apply Z.ltb_lt in I2.
        apply (rw_cells_someI mF F _ CF0); cbn [cells_size csize Nat.add]; lia. }
      destruct (Z.leb SVF (bv_unsigned x) && Z.ltb (bv_unsigned x) (SVF + 8))%bool eqn:I2.
      { apply andb_true_iff in I2. destruct I2 as [I2 I3]. apply Z.leb_le in I2. apply Z.ltb_lt in I3.
        apply (rw_cells_someI mF SVF _ CSH); cbn [cells_size csize Nat.add]; lia. }
      destruct (Z.leb FL (bv_unsigned x) && Z.ltb (bv_unsigned x) (FL + 1))%bool eqn:I3.
      { apply andb_true_iff in I3. destruct I3 as [I3 I4]. apply Z.leb_le in I3. apply Z.ltb_lt in I4.
        apply (rw_cells_someI mF FL _ CFG); cbn [cells_size csize Nat.add]; lia. }
      rewrite (MU x); [exact Hx|]. cbn [outside].
      apply andb_false_iff in I1, I2, I3. rewrite !Z.leb_gt, !Z.ltb_ge in I1, I2, I3.
      repeat split; try exact I; lia. }
    eapply K; [| exact MI| exact WM| exact MU].
    (* the heap: the frame released, its flag 0 *)
    apply (FREL L RNG st LB m mF 0 F HA).
    - intros x Hx. apply MU. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in Hx.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in Hx. change (2 ^ (6 + 0)) with 64 in Hx.
      change (64 / 8) with 8 in Hx. unfold shadow_of, SHB in Hx. unfold id in ESVF, EFL. rewrite <- ESVF, <- EFL in Hx.
      cbn [outside]. repeat split; try exact I; clear - Hx; lia.
    - exact GRf.
    - unfold id in EFL. rewrite <- EFL. apply (rw_c1_ownI mF FL _ CFG). lia.
  Qed.
End ExitA.
