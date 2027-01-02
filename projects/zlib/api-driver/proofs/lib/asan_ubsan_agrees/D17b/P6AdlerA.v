(*                    (P callee kits,          ): S6AdlerA carried to the dsl plain image (Src_zlib_checksum_fuzzer_dsl, AddrP)
   by                      (tablify value mode against        's AddrEP.v, then the dcache fact rename). *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StepTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import WalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Frame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import AgentLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import SumWalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzZ. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzCk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzMem. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.P6AdlerBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.P6Adler_code. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzAdlerLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler CkWalk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler_fold csub lo16 hi16 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition KA : list reg := [1; 3; 4; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.
(* [comment removed for export] *)
Definition LD : list reg := [1; 2; 3; 4; 7; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition LS : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 12; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition LT : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 12; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition LM : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition LR : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition LE : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28]%bv.
(* [comment removed for export] *)
Definition LB : list reg := [1; 2; 3; 4; 5; 6; 7; 10; 11; 12; 15; 16; 17; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29]%bv.

(* [comment removed for export] *)
Definition AMREF : Z := AddrP.p_adler32_z__10c.  (* [comment removed for export] *)   (* [comment removed for export] *)
Definition AMREF2 : Z := AddrP.p_adler32_z__a8. (* [comment removed for export] *)  (* [comment removed for export] *)

Section ADL.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at RSEGS m).
  #[local] Abbreviation BS := (bytes_at RSEGS m).

  Lemma rd1 : forall a, adr0 <= a < adr0 + len0 ->
    exists b : byte, rdn RSEGS m (Z_to_bv 64 a) 1 = Some [b] /\ Z_to_bv 64 (bv_unsigned b) = Z_to_bv 64 (BA a).
  Proof.
    intros a Ha. destruct (Hrd (a - adr0) ltac:(lia)) as [b Hb].
    replace (adr0 + (a - adr0)) with a in Hb by lia.
    exists b. split; [exact Hb | apply (rdn_byte_at_v RSEGS), Hb].
  Qed.

  Lemma BA_range : forall a, 0 <= BA a < 256.
  Proof. intros. apply byte_at_range. Qed.

  (* [comment removed for export] *)
  Lemma rd_amagic : rdn RSEGS m (Z_to_bv 64 AMAG) 8 = Some amag_bs.
  Proof. apply rd_amag. exact Himg. Qed.

  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  (* [comment removed for export] *)
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].

  (* [comment removed for export] *)
  Ltac lbu_pl F D Hb Eb :=
    chain_step;
    [ reflexivity
    | eapply step_lbu; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hb with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hb ]
    | step_simpl; gres; rewrite Eb ].

  (* [comment removed for export] *)
  Ltac ld_amag F D :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := Z_to_bv 64 4223091239536077);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with AMAG by (unfold AMAG, AMREF, AMREF2; lia) end;
        exact rd_amagic
      | exact amag_bs_v ]
    | step_simpl; gres ].

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma a1_run : forall regs (retw : word) (a : Z),
    ret_ok retw -> getr regs 1 = retw ->
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 1 ->
    0 <= a < two64 -> 1 <= len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! AddrP.f_adler32_z) : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a [BA adr0])
      /\ keeps_cs regs r.
  Proof.
    intros regs retw a Hret R1 R10 R11 R12 Ha Hl.
    destruct (rd1 adr0 ltac:(lia)) as (b0 & Hb0 & Eb0).
    pose proof (BA_range adr0) as Hb. pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    eexists. split; [|split].
    - stepz F_adler32_z_x0 D_adler32_z_x0. rewrite (hi16_machine a) by lia.
      stepz F_adler32_z_x4 D_adler32_z_x4.
      stepz F_adler32_z_x8 D_adler32_z_x8.
      stepi F_adler32_z_xc D_adler32_z_xc; znorm. rewrite (zv_srli_mod (a * 2 ^ 48) 48), (lo16_machine a) by lia.
      stepb_ft F_adler32_z_x10 D_adler32_z_x10 ltac:(condZ).
      lbu_pl F_adler32_z_x14 D_adler32_z_x14 Hb0 Eb0.
      stepz F_adler32_z_x18 D_adler32_z_x18. stepz F_adler32_z_x1c D_adler32_z_x1c. stepz F_adler32_z_x20 D_adler32_z_x20. stepz F_adler32_z_x24 D_adler32_z_x24.
      stepz F_adler32_z_x28 D_adler32_z_x28.
      stepi F_adler32_z_x2c D_adler32_z_x2c; znorm. rewrite (zv_sltu 65520 (lo16 a + BA adr0)) by lia.
      stepz F_adler32_z_x30 D_adler32_z_x30.
      stepz F_adler32_z_x34 D_adler32_z_x34. rewrite land_negflag.
      stepz F_adler32_z_x38 D_adler32_z_x38.
      stepz F_adler32_z_x3c D_adler32_z_x3c. rewrite (csub_machine (lo16 a + BA adr0)) by (lia || reflexivity).
      stepz F_adler32_z_x40 D_adler32_z_x40.
      pose proof (csub_nonneg (lo16 a + BA adr0) ltac:(lia)) as Hc1.
      stepi F_adler32_z_x44 D_adler32_z_x44; znorm. rewrite (zv_sltu 65520 (csub (lo16 a + BA adr0) + hi16 a)) by lia.
      stepz F_adler32_z_x48 D_adler32_z_x48.
      stepz F_adler32_z_x4c D_adler32_z_x4c.
      stepz F_adler32_z_x50 D_adler32_z_x50.
      stepz F_adler32_z_x54 D_adler32_z_x54. rewrite land_negflag.
      stepz F_adler32_z_x58 D_adler32_z_x58. rewrite (csub16_machine (csub (lo16 a + BA adr0) + hi16 a)) by (lia || reflexivity).
      stepz F_adler32_z_x5c D_adler32_z_x5c.
      stepret F_adler32_z_x60 D_adler32_z_x60 retw ltac:(rwR; reflexivity).
      apply mst_refl.
    - gres. rewrite <- (adler_len1_path a (BA adr0)) by lia. cbv zeta.
      rewrite <- !csub_sltu, <- csub_sltu_shift16. reflexivity.
    - apply (proj2 (keeps_cs_lkeeps _ _)). solve_lkeeps.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma d16_seg0 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x278)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x2b8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 16 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 17 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 5 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 6 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 15 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RN Hp1 Hp2.
    destruct (rd1 (p + 0) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (p + 1) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (p + 2) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (p + 3) ltac:(lia)) as (b3 & Hb3 & Eb3).
    destruct (rd1 (p + 4) ltac:(lia)) as (b4 & Hb4 & Eb4).
    destruct (rd1 (p + 5) ltac:(lia)) as (b5 & Hb5 & Eb5).
    destruct (rd1 (p + 6) ltac:(lia)) as (b6 & Hb6 & Eb6).
    destruct (rd1 (p + 7) ltac:(lia)) as (b7 & Hb7 & Eb7).
    replace (p + 0) with p in Hb0, Eb0 by lia.
    eexists. split.
    - lbu_pl F_adler32_z_x278 D_adler32_z_x278 Hb0 Eb0.
      lbu_pl F_adler32_z_x27c D_adler32_z_x27c Hb1 Eb1.
      lbu_pl F_adler32_z_x280 D_adler32_z_x280 Hb2 Eb2.
      lbu_pl F_adler32_z_x284 D_adler32_z_x284 Hb3 Eb3.
      stepz F_adler32_z_x288 D_adler32_z_x288.
      stepz F_adler32_z_x28c D_adler32_z_x28c.
      stepz F_adler32_z_x290 D_adler32_z_x290.
      stepz F_adler32_z_x294 D_adler32_z_x294.
      stepz F_adler32_z_x298 D_adler32_z_x298.
      stepz F_adler32_z_x29c D_adler32_z_x29c.
      stepz F_adler32_z_x2a0 D_adler32_z_x2a0.
      lbu_pl F_adler32_z_x2a4 D_adler32_z_x2a4 Hb4 Eb4.
      lbu_pl F_adler32_z_x2a8 D_adler32_z_x2a8 Hb5 Eb5.
      lbu_pl F_adler32_z_x2ac D_adler32_z_x2ac Hb6 Eb6.
      lbu_pl F_adler32_z_x2b0 D_adler32_z_x2b0 Hb7 Eb7.
      stepz F_adler32_z_x2b4 D_adler32_z_x2b4.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma d16_seg1 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 16 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 17 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 5 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 6 = Z_to_bv 64 (BA (p + 7)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x2b8)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x2e8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 16 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 17 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 5 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 6 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 15 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT16 RT17 RT5 RT6 RN Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_adler32_z_x2b8 D_adler32_z_x2b8.
      stepz F_adler32_z_x2bc D_adler32_z_x2bc.
      stepz F_adler32_z_x2c0 D_adler32_z_x2c0.
      stepz F_adler32_z_x2c4 D_adler32_z_x2c4.
      stepz F_adler32_z_x2c8 D_adler32_z_x2c8.
      stepz F_adler32_z_x2cc D_adler32_z_x2cc.
      stepz F_adler32_z_x2d0 D_adler32_z_x2d0.
      lbu_pl F_adler32_z_x2d4 D_adler32_z_x2d4 Hb8 Eb8.
      lbu_pl F_adler32_z_x2d8 D_adler32_z_x2d8 Hb9 Eb9.
      lbu_pl F_adler32_z_x2dc D_adler32_z_x2dc Hb10 Eb10.
      lbu_pl F_adler32_z_x2e0 D_adler32_z_x2e0 Hb11 Eb11.
      stepz F_adler32_z_x2e4 D_adler32_z_x2e4.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma d16_seg2 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 16 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 17 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 5 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 6 = Z_to_bv 64 (BA (p + 11)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x2e8)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x318)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 16 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 17 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 5 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 6 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 15 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT16 RT17 RT5 RT6 RN Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_adler32_z_x2e8 D_adler32_z_x2e8.
      stepz F_adler32_z_x2ec D_adler32_z_x2ec.
      stepz F_adler32_z_x2f0 D_adler32_z_x2f0.
      stepz F_adler32_z_x2f4 D_adler32_z_x2f4.
      stepz F_adler32_z_x2f8 D_adler32_z_x2f8.
      stepz F_adler32_z_x2fc D_adler32_z_x2fc.
      stepz F_adler32_z_x300 D_adler32_z_x300.
      lbu_pl F_adler32_z_x304 D_adler32_z_x304 Hb12 Eb12.
      lbu_pl F_adler32_z_x308 D_adler32_z_x308 Hb13 Eb13.
      lbu_pl F_adler32_z_x30c D_adler32_z_x30c Hb14 Eb14.
      lbu_pl F_adler32_z_x310 D_adler32_z_x310 Hb15 Eb15.
      stepz F_adler32_z_x314 D_adler32_z_x314.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma d16_seg3 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 16 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 17 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 5 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 6 = Z_to_bv 64 (BA (p + 15)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x318)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x340)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 15 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT16 RT17 RT5 RT6 RN Hp1 Hp2.
    eexists. split.
    - stepz F_adler32_z_x318 D_adler32_z_x318.
      stepz F_adler32_z_x31c D_adler32_z_x31c.
      stepz F_adler32_z_x320 D_adler32_z_x320.
      stepz F_adler32_z_x324 D_adler32_z_x324.
      stepz F_adler32_z_x328 D_adler32_z_x328.
      stepz F_adler32_z_x32c D_adler32_z_x32c.
      stepz F_adler32_z_x330 D_adler32_z_x330.
      stepz F_adler32_z_x334 D_adler32_z_x334.
      stepz F_adler32_z_x338 D_adler32_z_x338.
      stepz F_adler32_z_x33c D_adler32_z_x33c.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg0 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x150)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x190)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 31 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 8 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 9 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 18 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 30 = Z_to_bv 64 p
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 Hp1 Hp2.
    destruct (rd1 (p + 0) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (p + 1) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (p + 2) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (p + 3) ltac:(lia)) as (b3 & Hb3 & Eb3).
    destruct (rd1 (p + 4) ltac:(lia)) as (b4 & Hb4 & Eb4).
    destruct (rd1 (p + 5) ltac:(lia)) as (b5 & Hb5 & Eb5).
    destruct (rd1 (p + 6) ltac:(lia)) as (b6 & Hb6 & Eb6).
    destruct (rd1 (p + 7) ltac:(lia)) as (b7 & Hb7 & Eb7).
    replace (p + 0) with p in Hb0, Eb0 by lia.
    eexists. split.
    - lbu_pl F_adler32_z_x150 D_adler32_z_x150 Hb0 Eb0.
      lbu_pl F_adler32_z_x154 D_adler32_z_x154 Hb1 Eb1.
      lbu_pl F_adler32_z_x158 D_adler32_z_x158 Hb2 Eb2.
      lbu_pl F_adler32_z_x15c D_adler32_z_x15c Hb3 Eb3.
      stepz F_adler32_z_x160 D_adler32_z_x160.
      stepz F_adler32_z_x164 D_adler32_z_x164.
      stepz F_adler32_z_x168 D_adler32_z_x168.
      stepz F_adler32_z_x16c D_adler32_z_x16c.
      stepz F_adler32_z_x170 D_adler32_z_x170.
      stepz F_adler32_z_x174 D_adler32_z_x174.
      stepz F_adler32_z_x178 D_adler32_z_x178.
      lbu_pl F_adler32_z_x17c D_adler32_z_x17c Hb4 Eb4.
      lbu_pl F_adler32_z_x180 D_adler32_z_x180 Hb5 Eb5.
      lbu_pl F_adler32_z_x184 D_adler32_z_x184 Hb6 Eb6.
      lbu_pl F_adler32_z_x188 D_adler32_z_x188 Hb7 Eb7.
      stepz F_adler32_z_x18c D_adler32_z_x18c.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg1 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 31 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 8 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 9 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 18 = Z_to_bv 64 (BA (p + 7)) ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x190)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x1c0)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 31 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 8 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 9 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 18 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 30 = Z_to_bv 64 p
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 RT31 RT8 RT9 RT18 Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_adler32_z_x190 D_adler32_z_x190.
      stepz F_adler32_z_x194 D_adler32_z_x194.
      stepz F_adler32_z_x198 D_adler32_z_x198.
      stepz F_adler32_z_x19c D_adler32_z_x19c.
      stepz F_adler32_z_x1a0 D_adler32_z_x1a0.
      stepz F_adler32_z_x1a4 D_adler32_z_x1a4.
      stepz F_adler32_z_x1a8 D_adler32_z_x1a8.
      lbu_pl F_adler32_z_x1ac D_adler32_z_x1ac Hb8 Eb8.
      lbu_pl F_adler32_z_x1b0 D_adler32_z_x1b0 Hb9 Eb9.
      lbu_pl F_adler32_z_x1b4 D_adler32_z_x1b4 Hb10 Eb10.
      lbu_pl F_adler32_z_x1b8 D_adler32_z_x1b8 Hb11 Eb11.
      stepz F_adler32_z_x1bc D_adler32_z_x1bc.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg2 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 31 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 8 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 9 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 18 = Z_to_bv 64 (BA (p + 11)) ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x1c0)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x1f0)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 31 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 8 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 9 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 18 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 30 = Z_to_bv 64 p
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 RT31 RT8 RT9 RT18 Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_adler32_z_x1c0 D_adler32_z_x1c0.
      stepz F_adler32_z_x1c4 D_adler32_z_x1c4.
      stepz F_adler32_z_x1c8 D_adler32_z_x1c8.
      stepz F_adler32_z_x1cc D_adler32_z_x1cc.
      stepz F_adler32_z_x1d0 D_adler32_z_x1d0.
      stepz F_adler32_z_x1d4 D_adler32_z_x1d4.
      stepz F_adler32_z_x1d8 D_adler32_z_x1d8.
      lbu_pl F_adler32_z_x1dc D_adler32_z_x1dc Hb12 Eb12.
      lbu_pl F_adler32_z_x1e0 D_adler32_z_x1e0 Hb13 Eb13.
      lbu_pl F_adler32_z_x1e4 D_adler32_z_x1e4 Hb14 Eb14.
      lbu_pl F_adler32_z_x1e8 D_adler32_z_x1e8 Hb15 Eb15.
      stepz F_adler32_z_x1ec D_adler32_z_x1ec.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg3 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 31 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 8 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 9 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 18 = Z_to_bv 64 (BA (p + 15)) ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x1f0)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x214)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 30 = Z_to_bv 64 (p + 16)
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 RT31 RT8 RT9 RT18 Hp1 Hp2.
    eexists. split.
    - stepz F_adler32_z_x1f0 D_adler32_z_x1f0.
      stepz F_adler32_z_x1f4 D_adler32_z_x1f4.
      stepz F_adler32_z_x1f8 D_adler32_z_x1f8.
      stepz F_adler32_z_x1fc D_adler32_z_x1fc.
      stepz F_adler32_z_x200 D_adler32_z_x200.
      stepz F_adler32_z_x204 D_adler32_z_x204.
      stepz F_adler32_z_x208 D_adler32_z_x208.
      stepz F_adler32_z_x20c D_adler32_z_x20c.
      stepz F_adler32_z_x210 D_adler32_z_x210.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.



  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma d16_body : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x278)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x340)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 15 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RN Hp1 Hp2.
    destruct (d16_seg0 regs A B p c RC R14 R13 RN Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & N1 & K1).
    destruct (d16_seg1 r1 _ _ p c C1 A1 B1 T1 T2 T3 T4 N1 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & N2 & K2).
    destruct (d16_seg2 r2 _ _ p c C2 A2 B2 U1 U2 U3 U4 N2 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & N3 & K3).
    destruct (d16_seg3 r3 _ _ p c C3 A3 B3 V1 V2 V3 V4 N3 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & N4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  (* [comment removed for export] *)
  Lemma b16_body : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x150)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x214)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 30 = Z_to_bv 64 (p + 16)
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 Hp1 Hp2.
    destruct (b16_seg0 regs A B p RC R14 R13 Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & K1).
    destruct (b16_seg1 r1 _ _ p C1 A1 B1 T1 T2 T3 T4 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & K2).
    destruct (b16_seg2 r2 _ _ p C2 A2 B2 U1 U2 U3 U4 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & K3).
    destruct (b16_seg3 r3 _ _ p C3 A3 B3 V1 V2 V3 V4 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  (* [comment removed for export] *)
  Lemma d16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    getr regs 15 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + rest) ->
    getr regs 11 = Z_to_bv 64 15 ->
    0 <= rest < 16 -> adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) + rest <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x278)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x344)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 15 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ getr r 12 = Z_to_bv 64 rest
      /\ getr r 11 = Z_to_bv 64 15
      /\ lkeeps LD regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n rest RC R14 R13 RN R11 Hrest Hq Hfit.
    - destruct (d16_body regs _ _ (q + Z.of_nat n) _ RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      assert (E11 : getr r1 11 = Z_to_bv 64 15) by (rewrite (K1 11%bv) by (cbv; tauto); exact R11).
      eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_adler32_z_x340 D_adler32_z_x340 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + gres. rewrite N1. zbv.
      + gres. exact E11.
      + solve_ka.
    - destruct (d16_body regs _ _ (q + Z.of_nat n) _ RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      assert (E11 : getr r1 11 = Z_to_bv 64 15) by (rewrite (K1 11%bv) by (cbv; tauto); exact R11).
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      replace (16 * Z.of_nat (S (S k)) + rest - 16) with (16 * Z.of_nat (S k) + rest) in N1 by lia.
      destruct (IH r1 ab q (n + 16)%nat rest C1 A1 B1 N1 E11 Hrest Hq ltac:(lia))
        as (r2 & M2 & A2 & B2 & C2 & N2 & E2 & K2).
      eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_adler32_z_x340 D_adler32_z_x340 ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + exact N2.
      + exact E2.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* [comment removed for export] *)
  Lemma b16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 30 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 29 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k)) ->
    adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x150)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x218)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 30 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ lkeeps LB regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n RC R14 R13 RE Hq Hfit.
    - destruct (b16_body regs _ _ (q + Z.of_nat n) RC R14 R13 ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & K1).
      assert (E29 : getr r1 29 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat 1)) by (rewrite (K1 29%bv) by (cbv; tauto); exact RE).
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_adler32_z_x214 D_adler32_z_x214 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + solve_ka.
    - destruct (b16_body regs _ _ (q + Z.of_nat n) RC R14 R13 ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & K1).
      assert (E29 : getr r1 29 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S (S k)))) by (rewrite (K1 29%bv) by (cbv; tauto); exact RE).
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      replace (q + Z.of_nat n + 16 * Z.of_nat (S (S k))) with (q + Z.of_nat (n + 16) + 16 * Z.of_nat (S k)) in E29 by lia.
      destruct (IH r1 ab q (n + 16)%nat C1 A1 B1 E29 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & C2 & K2).
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_adler32_z_x214 D_adler32_z_x214 ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma sb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 12 = Z_to_bv 64 (q + Z.of_nat n + Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x88)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0xa0)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps LS regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n R11 R12 R14 R13 Hq Hfit.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + lbu_pl F_adler32_z_x88 D_adler32_z_x88 Hb0 Eb0.
        stepz F_adler32_z_x8c D_adler32_z_x8c. stepz F_adler32_z_x90 D_adler32_z_x90. stepz F_adler32_z_x94 D_adler32_z_x94. stepz F_adler32_z_x98 D_adler32_z_x98.
        stepb_ft F_adler32_z_x9c D_adler32_z_x9c ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_adler32_z + 0x88)) : word) m rom)
               (fun r => getr r 11 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 12 = Z_to_bv 64 (q + Z.of_nat (S n) + Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps LS regs r)).
      { eexists. split.
        - lbu_pl F_adler32_z_x88 D_adler32_z_x88 Hb0 Eb0.
          stepz F_adler32_z_x8c D_adler32_z_x8c. stepz F_adler32_z_x90 D_adler32_z_x90. stepz F_adler32_z_x94 D_adler32_z_x94. stepz F_adler32_z_x98 D_adler32_z_x98.
          stepb_tk F_adler32_z_x9c D_adler32_z_x9c ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. post. }
      cbv beta. intros r1 (S11 & S12 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S11 S12 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* [comment removed for export] *)
  Lemma tb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 15 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 12 = Z_to_bv 64 (q + Z.of_nat n + Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x34c)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x364)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps LT regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n R15 R12 R14 R13 Hq Hfit.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + lbu_pl F_adler32_z_x34c D_adler32_z_x34c Hb0 Eb0.
        stepz F_adler32_z_x350 D_adler32_z_x350. stepz F_adler32_z_x354 D_adler32_z_x354. stepz F_adler32_z_x358 D_adler32_z_x358. stepz F_adler32_z_x35c D_adler32_z_x35c.
        stepb_ft F_adler32_z_x360 D_adler32_z_x360 ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_adler32_z + 0x34c)) : word) m rom)
               (fun r => getr r 15 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 12 = Z_to_bv 64 (q + Z.of_nat (S n) + Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps LT regs r)).
      { eexists. split.
        - lbu_pl F_adler32_z_x34c D_adler32_z_x34c Hb0 Eb0.
          stepz F_adler32_z_x350 D_adler32_z_x350. stepz F_adler32_z_x354 D_adler32_z_x354. stepz F_adler32_z_x358 D_adler32_z_x358. stepz F_adler32_z_x35c D_adler32_z_x35c.
          stepb_tk F_adler32_z_x360 D_adler32_z_x360 ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. post. }
      cbv beta. intros r1 (S15 & S12 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S15 S12 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma AMAGIC_range : 0 <= AMAGIC < two64.
  Proof. rewrite AMAGIC_val. lia. Qed.

  (* [comment removed for export] *)
  Ltac step_auipc F D := stepi F D; znorm;
    try match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.

  (* [comment removed for export] *)
  Ltac srli_z F D x := stepi F D; znorm; rewrite (zv_srli x) by first [assumption | lia
      | apply amag_u_range; assumption | apply amag_v_range; assumption].
  Ltac mulhu_z F D x := stepi F D; znorm;
      first [ rewrite (zv_mulhu x 4223091239536077) by first [assumption | rewrite <- AMAGIC_val; apply AMAGIC_range]
            | rewrite (zv_mulhu x AMAGIC) by first [assumption | apply AMAGIC_range] ];
      first [ change (x * 4223091239536077 / two64) with (amag_t x) | change (x * AMAGIC / two64) with (amag_t x) ].

  (* [comment removed for export] *)
  Lemma smod_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0xa0)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0xf0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((B mod BASE) * 2 ^ 16) (csub A))
      /\ lkeeps LM regs r.
  Proof.
    intros regs A B R14 R13 HA HB.
    pose proof (amag_t_range B HB) as Ht. pose proof (amag_q_range B HB) as Hq.
    eexists. split; [|split].
    - stepz F_adler32_z_xa0 D_adler32_z_xa0. stepz F_adler32_z_xa4 D_adler32_z_xa4. step_auipc F_adler32_z_xa8 D_adler32_z_xa8. stepz F_adler32_z_xac D_adler32_z_xac.
      stepz F_adler32_z_xb0 D_adler32_z_xb0.
      ld_amag F_adler32_z_xb4 D_adler32_z_xb4.
      stepi F_adler32_z_xb8 D_adler32_z_xb8; znorm. rewrite (zv_sltu 65520 A) by lia.
      stepz F_adler32_z_xbc D_adler32_z_xbc.
      stepz F_adler32_z_xc0 D_adler32_z_xc0. rewrite land_negflag.
      stepz F_adler32_z_xc4 D_adler32_z_xc4. rewrite (csub_machine A) by (lia || reflexivity).
      mulhu_z F_adler32_z_xc8 D_adler32_z_xc8 B.
      stepz F_adler32_z_xcc D_adler32_z_xcc.
      srli_z F_adler32_z_xd0 D_adler32_z_xd0 (B - amag_t B).
      stepz F_adler32_z_xd4 D_adler32_z_xd4.
      srli_z F_adler32_z_xd8 D_adler32_z_xd8 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_adler32_z_xdc D_adler32_z_xdc.
      stepz F_adler32_z_xe0 D_adler32_z_xe0.
      stepz F_adler32_z_xe4 D_adler32_z_xe4. rewrite (amag_mod B HB).
      stepz F_adler32_z_xe8 D_adler32_z_xe8.
      stepz F_adler32_z_xec D_adler32_z_xec.
      apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  (* [comment removed for export] *)
  Lemma tmod_run : forall regs (A B : Z),
    getr regs 10 = Z_to_bv 64 AMREF -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x364)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x3a8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ lkeeps LR regs r.
  Proof.
    intros regs A B R10 R14 R13 HA HB.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split]].
    - ld_amag F_adler32_z_x364 D_adler32_z_x364.
      mulhu_z F_adler32_z_x368 D_adler32_z_x368 A.
      mulhu_z F_adler32_z_x36c D_adler32_z_x36c B.
      stepz F_adler32_z_x370 D_adler32_z_x370.
      srli_z F_adler32_z_x374 D_adler32_z_x374 (A - amag_t A).
      stepz F_adler32_z_x378 D_adler32_z_x378.
      stepz F_adler32_z_x37c D_adler32_z_x37c.
      srli_z F_adler32_z_x380 D_adler32_z_x380 (B - amag_t B).
      stepz F_adler32_z_x384 D_adler32_z_x384.
      stepz F_adler32_z_x388 D_adler32_z_x388. stepz F_adler32_z_x38c D_adler32_z_x38c.
      srli_z F_adler32_z_x390 D_adler32_z_x390 (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      srli_z F_adler32_z_x394 D_adler32_z_x394 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_adler32_z_x398 D_adler32_z_x398. stepz F_adler32_z_x39c D_adler32_z_x39c.
      stepz F_adler32_z_x3a0 D_adler32_z_x3a0. rewrite (amag_mod A HA).
      stepz F_adler32_z_x3a4 D_adler32_z_x3a4. rewrite (amag_mod B HB).
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  (* [comment removed for export] *)
  Lemma comb_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x3a8)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x3b0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor (B * 2 ^ 16) A)
      /\ lkeeps LR regs r.
  Proof.
    intros regs A B R14 R13.
    eexists. split; [|split].
    - stepz F_adler32_z_x3a8 D_adler32_z_x3a8. stepz F_adler32_z_x3ac D_adler32_z_x3ac. apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  (* [comment removed for export] *)
  Lemma bmod_run : forall regs (A B bp rem i : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 17 = Z_to_bv 64 4223091239536077 -> getr regs 7 = Z_to_bv 64 65521 ->
    getr regs 15 = Z_to_bv 64 bp -> getr regs 5 = Z_to_bv 64 5552 ->
    getr regs 12 = Z_to_bv 64 rem -> getr regs 16 = Z_to_bv 64 i ->
    0 <= A < two64 -> 0 <= B < two64 -> 0 <= rem < two64 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x218)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x25c)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ getr r 15 = Z_to_bv 64 (bp + 5552)
      /\ getr r 29 = Z_to_bv 64 (Z.shiftr rem 4)
      /\ getr r 16 = Z_to_bv 64 (i + 1)
      /\ lkeeps LE regs r.
  Proof.
    intros regs A B bp rem i R14 R13 R17 R7 R15 R5 R12 R16 HA HB Hrem.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
    - mulhu_z F_adler32_z_x218 D_adler32_z_x218 A.
      mulhu_z F_adler32_z_x21c D_adler32_z_x21c B.
      stepz F_adler32_z_x220 D_adler32_z_x220.
      srli_z F_adler32_z_x224 D_adler32_z_x224 (A - amag_t A).
      stepz F_adler32_z_x228 D_adler32_z_x228.
      stepz F_adler32_z_x22c D_adler32_z_x22c.
      srli_z F_adler32_z_x230 D_adler32_z_x230 (B - amag_t B).
      stepz F_adler32_z_x234 D_adler32_z_x234.
      stepz F_adler32_z_x238 D_adler32_z_x238.
      srli_z F_adler32_z_x23c D_adler32_z_x23c (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      stepz F_adler32_z_x240 D_adler32_z_x240.
      stepz F_adler32_z_x244 D_adler32_z_x244. rewrite (amag_mod A HA).
      srli_z F_adler32_z_x248 D_adler32_z_x248 rem.
      srli_z F_adler32_z_x24c D_adler32_z_x24c (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_adler32_z_x250 D_adler32_z_x250.
      stepz F_adler32_z_x254 D_adler32_z_x254. rewrite (amag_mod B HB).
      stepz F_adler32_z_x258 D_adler32_z_x258.
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.
End ADL.
End FXG.
