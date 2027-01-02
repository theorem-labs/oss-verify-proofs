(*                         (helper on                     , owner              ; whole text handed over       ):     
   speed edit, proof text only: the side-condition lias of each byte's shadow check (unpoisoned_check_mu) and of ckK's buffer read wrapped in `abstract` (b2: the walk lemma's Qed adl_do16_tail 2.12 s u). NO STATEMENT CHANGED.              's Both-route port follows. *)
(*            (shared C5               , rules                ):                                  ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   PATHS (             ,                      ): the Both package's AU21e.LibA.Shadow / AU21e.Spec.AsanEmbed are      's LibA.Shadow / Spec.AsanEmbed (definitions identical); AU21e.LibA.StepF stays (placed there); paths only. *)
(*                       (both pilot): AdlA_zt re-walked onto the both image (asan + ubsan, trap mode).
   Frame 176 (ASan 160); the loop length n - i0 lives in the stack slot sp + 64 during the 16-byte loop (ASan: a2);
   every pointer-overflow trap (beq / bltu to + 0xa00) is closed by its premise A + n <= lo or <= 2^47. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrE21.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr Bytes ZBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler CkWalk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CkAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CkATables. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CkAShadow. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CkAIface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CkAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AU21e.CkA Require Import AdlAGlue. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import AdlA_zs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AU21e.LibA Require Import StepF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shrng.

(* The tail frame: sp + 32 holds the auipc result of + 0x120 (the constant table base); 40..71 spill slots. *)
Definition adl_FRAMET (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : amem) : Prop := exists j1 j2 j3,
  rw_cells asegs m1 (bv_unsigned sp + -176)
    [CB 32 j1; C8 (Z_to_bv 64 AddrAU.p_adler32_z__120); CB 24 j2; CB 8 j3; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(* The 16-byte loop frame: sp + 64 holds the length n - i0 (reloaded at + 0x918). *)
Definition adl_FRAMEV (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (v : Z) (m1 : amem) : Prop := exists j1 j2,
  rw_cells asegs m1 (bv_unsigned sp + -176)
    [CB 32 j1; C8 (Z_to_bv 64 AddrAU.p_adler32_z__120); CB 24 j2; C8 (Z_to_bv 64 v); C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma adl_FRAMET_C : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1,
  adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 -> adl_FRAMEC sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 (j1 & j2 & j3 & F).
  exists (cells_bytes [CB 32 j1; C8 (Z_to_bv 64 AddrAU.p_adler32_z__120); CB 24 j2; CB 8 j3]).
  exact (rw_cells_merge asegs m1 _ [] [CB 32 j1; C8 (Z_to_bv 64 AddrAU.p_adler32_z__120); CB 24 j2; CB 8 j3] _ F).
Qed.

Lemma adl_FRAMEV_T : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m1,
  adl_FRAMEV sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m1 -> adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m1 (j1 & j2 & F).
  exists j1, j2, (cells_bytes [C8 (Z_to_bv 64 v)]).
  exact (rw_cells_merge asegs m1 _ [CB 32 j1; C8 (Z_to_bv 64 AddrAU.p_adler32_z__120); CB 24 j2] [C8 (Z_to_bv 64 v)] _ F).
Qed.

Lemma adl_INVT_INV : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo A bs m1,
  adl_INVG (adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs m1 ->
  adl_INVG (adl_FRAMEC sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs m1.
Proof. intros until m1. intros (F & R). split; [apply adl_FRAMET_C; exact F| exact R]. Qed.

Lemma adl_INVV_T : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m lo A bs m1,
  adl_INVG (adl_FRAMEV sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v) sp m lo A bs m1 ->
  adl_INVG (adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs m1.
Proof. intros until m1. intros (F & R). split; [eapply adl_FRAMEV_T; exact F| exact R]. Qed.

Lemma bz_skipn16 : forall bs i, 0 <= i -> i + 16 <= Z.of_nat (length bs) ->
  skipn (Z.to_nat i) bs =
  bz bs i :: bz bs (i+1) :: bz bs (i+2) :: bz bs (i+3) :: bz bs (i+4) :: bz bs (i+5) :: bz bs (i+6) :: bz bs (i+7)
  :: bz bs (i+8) :: bz bs (i+9) :: bz bs (i+10) :: bz bs (i+11) :: bz bs (i+12) :: bz bs (i+13) :: bz bs (i+14) :: bz bs (i+15)
  :: skipn (Z.to_nat (i + 16)) bs.
Proof.
  intros bs i I0 IL. unfold bz. rewrite (skipn16 bs (Z.to_nat i)) by lia.
  replace (Z.to_nat (i+1)) with (Z.to_nat i + 1)%nat by lia. replace (Z.to_nat (i+2)) with (Z.to_nat i + 2)%nat by lia.
  replace (Z.to_nat (i+3)) with (Z.to_nat i + 3)%nat by lia. replace (Z.to_nat (i+4)) with (Z.to_nat i + 4)%nat by lia.
  replace (Z.to_nat (i+5)) with (Z.to_nat i + 5)%nat by lia. replace (Z.to_nat (i+6)) with (Z.to_nat i + 6)%nat by lia.
  replace (Z.to_nat (i+7)) with (Z.to_nat i + 7)%nat by lia. replace (Z.to_nat (i+8)) with (Z.to_nat i + 8)%nat by lia.
  replace (Z.to_nat (i+9)) with (Z.to_nat i + 9)%nat by lia. replace (Z.to_nat (i+10)) with (Z.to_nat i + 10)%nat by lia.
  replace (Z.to_nat (i+11)) with (Z.to_nat i + 11)%nat by lia. replace (Z.to_nat (i+12)) with (Z.to_nat i + 12)%nat by lia.
  replace (Z.to_nat (i+13)) with (Z.to_nat i + 13)%nat by lia. replace (Z.to_nat (i+14)) with (Z.to_nat i + 14)%nat by lia.
  replace (Z.to_nat (i+15)) with (Z.to_nat i + 15)%nat by lia. replace (Z.to_nat (i+16)) with (Z.to_nat i + 16)%nat by lia.
  reflexivity.
Qed.

(* A UBSan pointer-overflow trap branch (to + 0xa00) that the premises rule out. *)
Ltac notrap :=
  zstep; let K := fresh "KT" in if_cases K; zify_cond K;
  [ exfalso; first [lia | Z.div_mod_to_equations; lia] | clear K ].

Ltac setlit r v := setreg r v ltac:(first [reflexivity | vm_compute; reflexivity]).

Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (adler A n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 176.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis AR : 0 <= adler < 2^64.
  Hypothesis A1R : 1 <= A.
  Hypothesis NL : Z.of_nat (length bs) = n.
  Hypothesis ALO : A + n <= lo \/ (bv_unsigned sp <= A /\ A + n <= 2^47).
  Hypothesis BF : Forall (fun b => 0 <= b < 256) bs.
  Hypothesis UNP : unpoisoned m A (A + n).
  Hypothesis RB : rng RNG A n.
  Hypothesis RS : shrng RNG A (A + n).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).

  Notation SP := (bv_unsigned sp).
  Notation W := [(SP - 176, SP)].
  Notation POST res := (ck_postA 176 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation FRAMEC := (adl_FRAMEC sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  Notation FRAMET := (adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  Notation FRAMEV v := (adl_FRAMEV sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v).
  Notation INV := (adl_INVG FRAMEC sp m lo A bs).
  Notation INVT := (adl_INVG FRAMET sp m lo A bs).
  Notation INVV v := (adl_INVG (FRAMEV v) sp m lo A bs).
  Notation W_above := (adl_W_above sp).
  Notation adl_epi' := (adl_epi RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo adler A n bs
                                LOS KLO AR A1R NL ALO BF UNP RB RS RI RSTK).

  (* + 0x968: the combine, then the epilogue *)
  Lemma adl_fin_comb : forall sa sb res m1 (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= sa < 65536 -> 0 <= sb < 65536 -> res = adl_resc (sa, sb) -> INVT m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 (addr! (AddrAU.f_adler32_z + 0x968))) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros sa sb res m1 x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 SA SB RES INV1.
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    do 2 zstep.
    setreg 10 (Z_to_bv 64 res) ltac:(f_equal; rewrite RES; unfold adl_resc; cbn [fst snd]; rewrite shl16_small by lia; reflexivity).
    apply adl_epi'. apply adl_INVT_INV. exact INV1.
  Qed.

  (* + 0x920: the two reductions mod BASE (the magic constant read through sp + 32) *)
  Lemma adl_fin_mod : forall sa sb res m1 (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= sa < 2^62 -> 0 <= sb < 2^62 -> res = adl_resm (sa, sb) -> INVT m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 (addr! (AddrAU.f_adler32_z + 0x920))) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros sa sb res m1 x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 SA SB RES INV1.
    pose proof INV1 as ((j1 & j2 & j3 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    do 3 zstep.
    setreg 11 (Z_to_bv 64 (amag_t sa)) ltac:(f_equal; symmetry; apply amag_t_mach; lia).
    zstep.
    setreg 10 (Z_to_bv 64 (amag_t sb)) ltac:(f_equal; symmetry; apply amag_t_mach; lia).
    pose proof (amag_t_range sa ltac:(lia)) as TRa. pose proof (amag_v_range sa ltac:(lia)) as VRa.
    pose proof (amag_q_range sa ltac:(lia)) as QRa. unfold amag_q in QRa.
    pose proof (amag_t_range sb ltac:(lia)) as TRb. pose proof (amag_v_range sb ltac:(lia)) as VRb.
    pose proof (amag_q_range sb ltac:(lia)) as QRb. unfold amag_q in QRb.
    do 14 zstep.
    setreg 17 (Z_to_bv 64 (sa mod 65521)) ltac:(f_equal; change 65521 with BASE at 1; rewrite <- (amag_mod sa) by lia; unfold amag_q; reflexivity).
    setreg 15 (Z_to_bv 64 (sb mod 65521)) ltac:(f_equal; change 65521 with BASE at 1; rewrite <- (amag_mod sb) by lia; unfold amag_q; reflexivity).
    pose proof (mod_BASE_range sa) as MRa. pose proof (mod_BASE_range sb) as MRb. unfold BASE in MRa, MRb.
    eapply adl_fin_comb; [ | | | exact INV1]; [lia | lia | rewrite RES; apply adl_resm_resc].
  Qed.

  (* + 0x9bc: the byte loop of the tail (t1 = n - i, t2 = a1 = A + i, a0 = -1 for the overflow trap) *)
  Lemma adl_tail_loop : forall (k : nat) i i0 sa sb res m1
      (x1 x8 x9 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    Z.of_nat k = n - i -> 0 <= i0 <= i -> 1 <= n - i -> n - i0 <= 5552 ->
    0 <= sa <= 65535 + 255 * (i - i0) -> 0 <= sb <= 65535 + 1726479 * (i - i0) ->
    res = adl_resm (adler_fold (sa, sb) (skipn (Z.to_nat i) bs)) ->
    INVT m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) (Z_to_bv 64 (n - i)) (Z_to_bv 64 (A + i)) x8 x9
               (Z_to_bv 64 (-1)) (Z_to_bv 64 (A + i)) x12 x13 x14
               (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 (addr! (AddrAU.f_adler32_z + 0x9bc))) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction k as [|k IH]; intros i i0 sa sb res m1 x1 x8 x9 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                                   HK I0 IN N0 SA SB RES INV1; [lia|].
    pose proof INV1 as ((j1 & j2 & j3 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    destruct (unpoisoned_check_mu W (SP - 176) m m1 A (A + n) (A + i) 1 UNP MU W_above
                ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract (Z.div_mod_to_equations; lia))) as (b & RD & CK & SR).
    notrap.
    do 3 zstep. rewrite sxb_sval. zstep.
    ck_branch 13 (addr! (AddrAU.f_adler32_z + 0x9d0)) CK.
    pose proof (ck_buf_read m1 A bs i _ BY ltac:(lia) eq_refl) as RDB.
    pose proof (bz_range bs i BF) as BR.
    zstep. cbv beta. rewrite (bz_val bs i BF).
    do 6 zstep.
    rewrite (bz_skipn bs i ltac:(lia)) in RES. rewrite adler_fold_cons in RES.
    replace (sb + (sa + bz bs i)) with (sa + bz bs i + sb) in RES by lia.
    if_cases KB; zify_cond KB.
    - replace (A + i + 1) with (A + (i + 1)) by lia. replace (n - i + -1) with (n - (i + 1)) by lia.
      eapply (IH (i + 1) i0); [lia|lia|lia|lia| | |exact RES|exact INV1]; lia.
    - zstep.
      replace (Z.to_nat (i + 1)) with (length bs) in RES by lia. rewrite skipn_all in RES. cbn [adler_fold] in RES.
      eapply adl_fin_mod; [ | | exact RES | exact INV1]; lia.
  Qed.

  (* one byte of the 16-byte body: the shadow check of byte a, the load of byte ib *)
  Local Ltac ckK m1 MU BY a ib U JOIN :=
    let b := fresh "b" in let RD := fresh "RD" in let CK := fresh "CK" in let SR := fresh "SR" in let RDB := fresh "RDB" in
    destruct (unpoisoned_check_mu W (SP - 176) m m1 A (A + n) a 1 UNP MU W_above
                ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract (Z.div_mod_to_equations; lia))) as (b & RD & CK & SR);
    pose proof (ck_buf_read m1 A bs ib _ BY ltac:(abstract lia) eq_refl) as RDB;
    do 4 zstep; rewrite sxb_sval; zstep; cbv beta; rewrite (bz_val bs ib BF); zstep;
    ck_branch U JOIN CK; clear RD CK SR RDB.

  (* + 0x5c8: the 16-byte loop of the tail: t2 = A + i0, a4 = j, s9 = the shadow of A + i0 + j, s10 = n - i0 - j,
     s11 = 15, s8 = -17, sp + 64 = n - i0 *)
  (*                   tail cut: the proof state of adl_do16_tail after its line "pose proof (bz_range bs (i0 + j + 7) BF)",
     printed by a Show       (                /             ); image numerals as addr! (AddrAU.<symbol> + offset) *)
  Lemma adl_do16_tail_rest : forall (k : nat) (IH : ∀ (i0 j sa sb res : Z) (m1 : amem) (x1 x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31 : word), Z.of_nat k >= n - i0 - j → 0 <= i0 → 0 <= j → 16 <= n - i0 - j → n - i0 <= 5552 → 0 <= sa <= 65535 + 255 * j → 0 <= sb <= 65535 + 1726479 * j → res = adl_resm (adler_fold (sa, sb) (skipn (Z.to_nat (i0 + j)) bs)) → INVV (n - i0) m1 → evtF asegs RNG (POST res) (ck_entry (addr! (AddrAU.f_adler32_z + 0x5c8)) x1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) x6 (Z_to_bv 64 (A + i0)) x8 x9 x10 x11 x12 x13 (Z_to_bv 64 j) (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 (Z_to_bv 64 (-17)) (Z_to_bv 64 ((A + i0 + j) ≫ 3 + 2147450880)) (Z_to_bv 64 (n - i0 - j)) (Z_to_bv 64 15) x28 x29 x30 x31 FR fc m1)) (i0 j sa sb res : Z) (m1 : amem) (x1 x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31 : word) (HK : Z.of_nat (S k) >= n - i0 - j) (I0 : 0 <= i0) (J0 : 0 <= j) (L16 : 16 <= n - i0 - j) (N0 : n - i0 <= 5552) (SA : 0 <= sa <= 65535 + 255 * j) (SB : 0 <= sb <= 65535 + 1726479 * j) (RES : res = adl_resm (adler_fold (sa, sb) (skipn (Z.to_nat (i0 + j)) bs))) (INV1 : INVV (n - i0) m1) (j1 j2 : list byte) (FRM : rw_cells asegs m1 (SP + -176) [CB 32 j1; C8 (Z_to_bv 64 AddrAU.p_adler32_z__120); CB 24 j2; C8 (Z_to_bv 64 (n - i0)); C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) (ST : stk asegs m1 lo (SP + -176)) (MU : munch W m m1) (WM : wmono asegs m m1) (MI : mem_inv asegs m1) (BY : bytes_at asegs m1 A (zb bs)) (KLO' : 17594333495296 <= lo) (RSP : 0 <= SP < 18446744073709551616) (LO0 : 0 <= lo) (b : byte) (y : word) (b0 : byte) (y0 : word) (BR0 : 0 <= bz bs (i0 + j) < 256) (b1 : byte) (y1 : word) (BR1 : 0 <= bz bs (i0 + j + 1) < 256) (b2 : byte) (y2 : word) (BR2 : 0 <= bz bs (i0 + j + 2) < 256) (b3 : byte) (y3 : word) (BR3 : 0 <= bz bs (i0 + j + 3) < 256) (b4 : byte) (y4 : word) (BR4 : 0 <= bz bs (i0 + j + 4) < 256) (b5 : byte) (y5 : word) (BR5 : 0 <= bz bs (i0 + j + 5) < 256) (b6 : byte) (y6 : word) (BR6 : 0 <= bz bs (i0 + j + 6) < 256) (b7 : byte) (y7 : word) (BR7 : 0 <= bz bs (i0 + j + 7) < 256),
    evtF asegs RNG (POST res) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y7) TEmpty) (Some (Z_to_bv 64 sb)) TEmpty) (Some (Z_to_bv 64 (bz bs (i0 + j + 5)))) (TNode TEmpty (Some (Z_to_bv 64 (A + i0))) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some x19) TEmpty) (Some (Z_to_bv 64 (A + i0 + j))) (TNode TEmpty (Some (Z_to_bv 64 15)) TEmpty))) (Some (Z_to_bv 64 (bz bs (i0 + j + 2)))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 sa)) TEmpty) (Some x9) (TNode TEmpty (Some (Z_to_bv 64 ((A + i0 + j) ≫ 3 + 2147450880))) TEmpty)) (Some (Z_to_bv 64 2147450880)) (TNode (TNode TEmpty (Some x21) TEmpty) (Some (Z_to_bv 64 (A + i0 + j + 8))) (TNode TEmpty (Some (Z_to_bv 64 (bz bs (i0 + j + 7)))) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (bz bs (i0 + j + 3)))) TEmpty) (Some x8) (TNode TEmpty (Some (Z_to_bv 64 (-17))) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some x20) TEmpty) (Some (Z_to_bv 64 (bz bs (i0 + j)))) (TNode TEmpty (Some (Z_to_bv 64 (bz bs (i0 + j + 6)))) TEmpty))) (Some (Z_to_bv 64 (SP + -176))) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some (Z_to_bv 64 ((A + i0 + j + 2) ≫ 3 + 2147450880))) (TNode TEmpty (Some (Z_to_bv 64 (n - i0 - j))) TEmpty)) (Some (Z_to_bv 64 (bz bs (i0 + j + 4)))) (TNode (TNode TEmpty (Some (Z_to_bv 64 (bz bs (i0 + j + 1)))) TEmpty) (Some (Z_to_bv 64 j)) (TNode TEmpty (Some (Z_to_bv 64 (sval b7))) TEmpty))))) FR (Z_to_bv 64 (addr! (AddrAU.f_adler32_z + 0x714))) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros k IH i0 j sa sb res m1 x1 x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31 HK I0 J0 L16 N0 SA SB RES INV1 j1 j2 FRM ST MU WM MI BY KLO' RSP LO0 b y b0 y0 BR0 b1 y1 BR1 b2 y2 BR2 b3 y3 BR3 b4 y4 BR4 b5 y5 BR5 b6 y6 BR6 b7 y7 BR7.
    ckK m1 MU BY (A + i0 + j + 9) (i0 + j + 8) 8 (addr! (AddrAU.f_adler32_z + 0x72c)).
    pose proof (bz_range bs (i0 + j + 8) BF) as BR8.
    ckK m1 MU BY (A + i0 + j + 10) (i0 + j + 9) 9 (addr! (AddrAU.f_adler32_z + 0x744)).
    pose proof (bz_range bs (i0 + j + 9) BF) as BR9.
    ckK m1 MU BY (A + i0 + j + 11) (i0 + j + 10) 18 (addr! (AddrAU.f_adler32_z + 0x75c)).
    pose proof (bz_range bs (i0 + j + 10) BF) as BR10.
    ckK m1 MU BY (A + i0 + j + 12) (i0 + j + 11) 19 (addr! (AddrAU.f_adler32_z + 0x774)).
    pose proof (bz_range bs (i0 + j + 11) BF) as BR11.
    ckK m1 MU BY (A + i0 + j + 13) (i0 + j + 12) 20 (addr! (AddrAU.f_adler32_z + 0x78c)).
    pose proof (bz_range bs (i0 + j + 12) BF) as BR12.
    ckK m1 MU BY (A + i0 + j + 14) (i0 + j + 13) 21 (addr! (AddrAU.f_adler32_z + 0x7a4)).
    pose proof (bz_range bs (i0 + j + 13) BF) as BR13.
    ckK m1 MU BY (A + i0 + j + 15) (i0 + j + 14) 13 (addr! (AddrAU.f_adler32_z + 0x7bc)).
    pose proof (bz_range bs (i0 + j + 14) BF) as BR14.
    (* byte 15 needs no further check *)
    pose proof (ck_buf_read m1 A bs (i0 + j + 15) _ BY ltac:(lia) eq_refl) as RDB.
    pose proof (bz_range bs (i0 + j + 15) BF) as BR15.
    do 2 zstep. zstep. cbv beta. rewrite (bz_val bs (i0 + j + 15) BF). clear RDB.
    do 35 zstep.
    rewrite (bz_skipn16 bs (i0 + j) ltac:(lia) ltac:(lia)) in RES. rewrite adler_fold_16 in RES.
    replace (i0 + j + 16) with (i0 + (j + 16)) in RES by lia.
    if_cases KB; zify_cond KB.
    - (* 16 or more left: next turn *)
      replace (n - i0 - j + -16) with (n - i0 - (j + 16)) by lia.
      replace (Z.shiftr (A + i0 + j) 3 + 2147450882) with (Z.shiftr (A + i0 + (j + 16)) 3 + 2147450880)
        by (replace (A + i0 + (j + 16)) with (A + i0 + j + 16) by lia; rewrite shiftr3_add16; lia).
      eapply (IH i0 (j + 16)); [lia|lia|lia|lia|lia| | | eapply adl_resm_eq; [ | | exact RES] |exact INV1]; lia.
    - (* fewer than 16 left: reload n - i0 from sp + 64 *)
      zstep. zstep. zstep.
      if_cases KC; zify_cond KC.
      + (* bytes left: the byte loop *)
        do 4 zstep.
        setlit 10 (Z_to_bv 64 (-1)).
        replace (A + i0 + (j + 16)) with (A + (i0 + (j + 16))) by lia.
        replace (n - i0 - j + -16) with (n - (i0 + (j + 16))) by lia.
        eapply (adl_tail_loop (Z.to_nat (n - (i0 + (j + 16)))) (i0 + (j + 16)) i0);
          [lia|lia|lia|lia| | | eapply adl_resm_eq; [ | | exact RES] | eapply adl_INVV_T; exact INV1]; lia.
      + (* none left *)
        replace (Z.to_nat (i0 + (j + 16))) with (length bs) in RES by lia. rewrite skipn_all in RES. cbn [adler_fold] in RES.
        eapply adl_fin_mod; [ | | eapply adl_resm_eq0; [ | | exact RES] | eapply adl_INVV_T; exact INV1]; lia.
  Qed.

  Lemma adl_do16_tail : forall (k : nat) i0 j sa sb res m1
      (x1 x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31 : word),
    Z.of_nat k >= n - i0 - j -> 0 <= i0 -> 0 <= j -> 16 <= n - i0 - j -> n - i0 <= 5552 ->
    0 <= sa <= 65535 + 255 * j -> 0 <= sb <= 65535 + 1726479 * j ->
    res = adl_resm (adler_fold (sa, sb) (skipn (Z.to_nat (i0 + j)) bs)) ->
    INVV (n - i0) m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) x6 (Z_to_bv 64 (A + i0)) x8 x9 x10 x11 x12 x13 (Z_to_bv 64 j)
               (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23
               (Z_to_bv 64 (-17)) (Z_to_bv 64 (Z.shiftr (A + i0 + j) 3 + 2147450880)) (Z_to_bv 64 (n - i0 - j)) (Z_to_bv 64 15) x28 x29 x30 x31)
          FR (Z_to_bv 64 (addr! (AddrAU.f_adler32_z + 0x5c8))) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction k as [|k IH]; intros i0 j sa sb res m1 x1 x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31
                                   HK I0 J0 L16 N0 SA SB RES INV1; [lia|].
    pose proof INV1 as ((j1 & j2 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* the sixteen overflow traps of a1 = A + i0 + j .. + 16 *)
    zstep. zstep. notrap.
    do 14 (zstep; notrap).
    notrap.
    (* byte 0's shadow check *)
    destruct (unpoisoned_check_mu W (SP - 176) m m1 A (A + n) (A + i0 + j) 1 UNP MU W_above
                ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract lia) ltac:(abstract (Z.div_mod_to_equations; lia))) as (b & RD & CK & SR).
    zstep. zstep. rewrite sxb_sval. zstep.
    ck_branch 12 (addr! (AddrAU.f_adler32_z + 0x654)) CK. clear RD CK SR.
    ckK m1 MU BY (A + i0 + j + 1) (i0 + j) 16 (addr! (AddrAU.f_adler32_z + 0x66c)).
    pose proof (bz_range bs (i0 + j) BF) as BR0.
    ckK m1 MU BY (A + i0 + j + 2) (i0 + j + 1) 6 (addr! (AddrAU.f_adler32_z + 0x684)).
    pose proof (bz_range bs (i0 + j + 1) BF) as BR1.
    ckK m1 MU BY (A + i0 + j + 3) (i0 + j + 2) 6 (addr! (AddrAU.f_adler32_z + 0x69c)).
    pose proof (bz_range bs (i0 + j + 2) BF) as BR2.
    ckK m1 MU BY (A + i0 + j + 4) (i0 + j + 3) 7 (addr! (AddrAU.f_adler32_z + 0x6b4)).
    pose proof (bz_range bs (i0 + j + 3) BF) as BR3.
    ckK m1 MU BY (A + i0 + j + 5) (i0 + j + 4) 28 (addr! (AddrAU.f_adler32_z + 0x6cc)).
    pose proof (bz_range bs (i0 + j + 4) BF) as BR4.
    ckK m1 MU BY (A + i0 + j + 6) (i0 + j + 5) 29 (addr! (AddrAU.f_adler32_z + 0x6e4)).
    pose proof (bz_range bs (i0 + j + 5) BF) as BR5.
    ckK m1 MU BY (A + i0 + j + 7) (i0 + j + 6) 30 (addr! (AddrAU.f_adler32_z + 0x6fc)).
    pose proof (bz_range bs (i0 + j + 6) BF) as BR6.
    ckK m1 MU BY (A + i0 + j + 8) (i0 + j + 7) 31 (addr! (AddrAU.f_adler32_z + 0x714)).
    pose proof (bz_range bs (i0 + j + 7) BF) as BR7.
    exact (adl_do16_tail_rest k IH i0 j sa sb res m1 x1 x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31 HK I0 J0 L16 N0 SA SB RES INV1 j1 j2 FRM ST MU WM MI BY KLO' RSP LO0 b y b0 y0 BR0 b1 y1 BR1 b2 y2 BR2 b3 y3 BR3 b4 y4 BR4 b5 y5 BR5 b6 y6 BR6 b7 y7 BR7).
  Qed.

  (* + 0x5ac: the set-up of the 16-byte loop (stores n - i0 at sp + 64) *)
  Lemma adl_tail_setup : forall i0 sa sb res m1
      (x1 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= i0 -> 16 <= n - i0 -> n - i0 <= 5552 -> 0 <= sa <= 65535 -> 0 <= sb <= 65535 ->
    res = adl_resm (adler_fold (sa, sb) (skipn (Z.to_nat i0) bs)) ->
    INVT m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) (Z_to_bv 64 (n - i0)) (Z_to_bv 64 (A + i0)) x8 x9 x10 x11 x12 x13 x14
               (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 (addr! (AddrAU.f_adler32_z + 0x5ac))) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros i0 sa sb res m1 x1 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 I0 L16 N0 SA SB RES INV1.
    pose proof INV1 as ((j1 & j2 & j3 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    do 7 zstep.
    setreg 25 (Z_to_bv 64 (Z.shiftr (A + i0 + 0) 3 + 2147450880)) ltac:(f_equal; rewrite Z.add_0_r; lia).
    setlit 24 (Z_to_bv 64 (-17)).
    setreg 26 (Z_to_bv 64 (n - i0 - 0)) ltac:(f_equal; lia).
    replace (Z.to_nat i0) with (Z.to_nat (i0 + 0)) in RES by lia.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (INV2 : INVV (n - i0) mm) end.
    { split; [do 2 eexists; exact FRM|]. repeat (split; [assumption|]). assumption. }
    eapply (adl_do16_tail (Z.to_nat (n - i0)) i0 0); [lia|lia|lia|lia|lia| | |exact RES|exact INV2]; lia.
  Qed.

  Lemma skipn_nonnil : forall i, 0 <= i < n -> skipn (Z.to_nat i) bs <> [].
  Proof using NL.
    intros i Hi E. assert (L : length (skipn (Z.to_nat i) bs) = 0%nat) by (rewrite E; reflexivity).
    rewrite length_skipn in L. lia.
  Qed.

  (* + 0x5a0: after the NMAX blocks (t1 = n - i0, t2 = A + i0) *)
  Lemma adl_after_blocks : forall i0 sa sb res m1
      (x1 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= i0 <= n -> n - i0 < 5552 -> 0 <= sa < 65521 -> 0 <= sb < 65521 ->
    res = adl_blocks_res 0 (sa, sb) (skipn (Z.to_nat i0) bs) ->
    INVT m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) (Z_to_bv 64 (n - i0)) (Z_to_bv 64 (A + i0)) x8 x9 x10 x11 x12 x13 x14
               (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 (addr! (AddrAU.f_adler32_z + 0x5a0))) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros i0 sa sb res m1 x1 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 I0 N0 SA SB RES INV1.
    pose proof INV1 as ((j1 & j2 & j3 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. if_cases K0; zify_cond K0.
    - (* nothing left *)
      replace (Z.to_nat i0) with (length bs) in RES by lia. rewrite skipn_all, adl_blocks_res_0_nil in RES.
      eapply adl_fin_comb; [ | |exact RES|exact INV1]; lia.
    - rewrite (adl_blocks_res_0_cons _ _ (skipn_nonnil i0 ltac:(lia))) in RES.
      do 2 zstep. if_cases K1; zify_cond K1.
      + (* fewer than 16: the byte loop *)
        do 2 zstep.
        setlit 10 (Z_to_bv 64 (-1)).
        eapply (adl_tail_loop (Z.to_nat (n - i0)) i0 i0); [lia|lia|lia|lia| | |exact RES|exact INV1]; lia.
      + eapply adl_tail_setup; [ | | | | |exact RES|exact INV1]; lia.
  Qed.
End P.
