(* reloc14 fc941acc6917d96048a37f3554646877 *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export] *)
(* RELOCATED (from the old checksum_fuzzer ubsan target) -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law cku2du) by                                       from                                  + SPEC                                                       literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]
 *)
(* PORTED by                                  port-file        zu0      nu0 from                                          
   Addresses/idents were rewritten mechanically; see the port report. *)
(* [comment removed for export]
















 *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzAdlerLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require Import U0FuzzBase U0Fuzz_code.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler CkWalk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [p04 fxgen] generic FP state instead of the pin [#[local] Existing Instance fx0.] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler_fold csub lo16 hi16 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at.
Section FXG. Context {fx : FPState}.

(** kept by the DO16 tail loop body + checks (writes a1 a2 a3 a4 s6 s7 s8 s9) *)
Definition ULD : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 15; 16; 17; 18; 19; 20; 21; 26; 27; 28; 29; 30; 31]%bv.
(** kept by the block DO16 loop body + checks (writes ra a3 a4 s5 s6 s9 s10 s11) *)
Definition ULB : list reg := [2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 15; 16; 17; 18; 19; 20; 23; 24; 28; 29; 30; 31]%bv.
(** kept by the short byte loop (writes a1 a3 a4 a5 a6) *)
Definition ULS : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 12; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(** kept by the tail byte loop (writes a1 a2 a3 a4 a5) *)
Definition ULT : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(** kept by the short-path reduction (writes a0 a1 a2 a3 a4 a5) *)
Definition ULM : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(** kept by the tail reduction + combine (writes a0 a1 a2 a3 a4) *)
Definition ULR : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(** kept by the block-end reduction (writes a3 a4 s5 s6 s9) *)
Definition ULE : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 15; 16; 17; 18; 19; 20; 23; 24; 26; 27; 28; 29; 30; 31]%bv.
(** kept by the halves/tests and the len==1 path (writes a0 a1 a2 a3 a4) *)
Definition ULH : list reg := ULR.

(** 2^64 - k literals *)
Definition NEG (k : Z) : Z := 18446744073709551616 - k.

(** the sixteen pointer-overflow constants of the DO16 loops:
    a0 = -1, a5 = -3, a6 = -4, a7 = -5, t0 = -6, t1 = -7, t2 = -8, t3 = -9, t4 = -10,
    t5 = -11, t6 = -12, s0 = -13, s1 = -14, s2 = -15, s3 = -16, s4 = -17 *)
Definition CK16 (regs : bvmap 5 word) : Prop :=
  getr regs 10 = Z_to_bv 64 (NEG 1) /\ getr regs 15 = Z_to_bv 64 (NEG 3) /\ getr regs 16 = Z_to_bv 64 (NEG 4)
  /\ getr regs 17 = Z_to_bv 64 (NEG 5) /\ getr regs 5 = Z_to_bv 64 (NEG 6) /\ getr regs 6 = Z_to_bv 64 (NEG 7)
  /\ getr regs 7 = Z_to_bv 64 (NEG 8) /\ getr regs 28 = Z_to_bv 64 (NEG 9) /\ getr regs 29 = Z_to_bv 64 (NEG 10)
  /\ getr regs 30 = Z_to_bv 64 (NEG 11) /\ getr regs 31 = Z_to_bv 64 (NEG 12) /\ getr regs 8 = Z_to_bv 64 (NEG 13)
  /\ getr regs 9 = Z_to_bv 64 (NEG 14) /\ getr regs 18 = Z_to_bv 64 (NEG 15) /\ getr regs 19 = Z_to_bv 64 (NEG 16)
  /\ getr regs 20 = Z_to_bv 64 (NEG 17).

Definition CKR : list reg := [10; 15; 16; 17; 5; 6; 7; 28; 29; 30; 31; 8; 9; 18; 19; 20]%bv.

Lemma CK16_kept : forall l r1 r2, CK16 r1 -> lkeeps l r1 r2 -> incl CKR l -> CK16 r2.
Proof.
  intros l r1 r2 H K Hi. unfold CK16 in *.
  repeat match goal with |- _ /\ _ => split end;
  (rewrite (K _) by (apply Hi; cbv; (first [solve [liafast_keep_section; tauto] | tauto]))); (first [solve [liafast_keep_section; tauto] | tauto]).
Qed.

(** the block loop counter: [li s11,-347] then [addiw s11,s11,1] until zero *)
Lemma ucnt_S : forall k : nat, (1 <= k <= 400)%nat ->
  sx32 ((two64 - Z.of_nat (S k) + 1) mod two32) = two64 - Z.of_nat k.
Proof.
  intros k Hk. unfold sx32.
  replace (two64 - Z.of_nat (S k) + 1) with ((two32 - Z.of_nat k) + 4294967295 * two32) by lia.
  rewrite Z_mod_plus_full, Z.mod_small by lia.
  destruct (Z.ltb_spec (two32 - Z.of_nat k) 2147483648); lia.
Qed.
Lemma ucnt_O : sx32 ((two64 - Z.of_nat 1 + 1) mod two32) = 0.
Proof. reflexivity. Qed.

Section UADL.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at USEGS m).
  #[local] Abbreviation BS := (bytes_at USEGS m).

  Lemma rd1 : forall a, adr0 <= a < adr0 + len0 ->
    exists b : byte, rdn USEGS m (Z_to_bv 64 a) 1 = Some [b] /\ Z_to_bv 64 (bv_unsigned b) = Z_to_bv 64 (BA a).
  Proof.
    intros a Ha. destruct (Hrd (a - adr0) ltac:(lia)) as [b Hb].
    replace (adr0 + (a - adr0)) with a in Hb by lia.
    exists b. split; [exact Hb | apply (rdn_byte_at_v USEGS), Hb].
  Qed.

  Lemma BA_range : forall a, 0 <= BA a < 256.
  Proof. intros. apply byte_at_range. Qed.

  Lemma rd_amagic : rdn USEGS m (Z_to_bv 64 AMAG) 8 = Some amag_bs.
  Proof. apply rd_amag. exact Himg. Qed.

  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].

  Ltac lbu_pl F D Hb Eb :=
    chain_step;
    [ reflexivity
    | eapply step_lbu; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hb with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hb ]
    | step_simpl; gres; rewrite Eb ].

  Ltac ld_amag F D :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := Z_to_bv 64 4223091239536077);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with AMAG by (unfold AMAG; lia) end;
        exact rd_amagic
      | exact amag_bs_v ]
    | step_simpl; gres ].

  Ltac step_auipc F D := stepi F D; znorm;
    try match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.

  (** a just-written negative literal respelled as [2^64 - k] *)
  Ltac negz :=
    match goal with |- context [regupd _ _ (Z_to_bv 64 (Zneg ?p))] =>
      let v := eval cbv in (18446744073709551616 - Zpos p) in
      replace (Z_to_bv 64 (Zneg p) : word) with (Z_to_bv 64 v : word) by (apply zv_eq; reflexivity) end.

  Lemma AMAGIC_range : 0 <= AMAGIC < two64.
  Proof. rewrite AMAGIC_val. lia. Qed.

  Ltac srli_z F D x := stepi F D; znorm; rewrite (zv_srli x) by first [assumption | lia
      | apply amag_u_range; assumption | apply amag_v_range; assumption].
  Ltac mulhu_z F D x := stepi F D; znorm;
      first [ rewrite (zv_mulhu x 4223091239536077) by first [assumption | rewrite <- AMAGIC_val; apply AMAGIC_range]
            | rewrite (zv_mulhu x AMAGIC) by first [assumption | apply AMAGIC_range] ];
      first [ change (x * 4223091239536077 / two64) with (amag_t x) | change (x * AMAGIC / two64) with (amag_t x) ].

  (* ===================================================================== *)
  (** ** errmsgstr+0x758: halves and entry tests                                      *)
  (* ===================================================================== *)

  (** [len == 1]: to the epilogue with the value *)
  Lemma ua1_run : forall regs (a : Z),
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 1 ->
    0 <= a < two64 -> 1 <= len0 -> 1 <= adr0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x38)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a [BA adr0])
      /\ lkeeps ULH regs r.
  Proof.
    intros regs a R10 R11 R12 Ha Hl Hadr.
    destruct (rd1 adr0 ltac:(lia)) as (b0 & Hb0 & Eb0).
    pose proof (BA_range adr0) as Hb. pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    eexists. split; [|split].
    - stepz F_adler32_z_x38 D_adler32_z_x38. rewrite (hi16_machine a) by lia.
      stepz F_adler32_z_x3c D_adler32_z_x3c.
      stepz F_adler32_z_x40 D_adler32_z_x40.
      stepi F_adler32_z_x44 D_adler32_z_x44; znorm. rewrite (zv_srli_mod (a * 2 ^ 48) 48), (lo16_machine a) by lia.
      stepb_ft F_adler32_z_x48 D_adler32_z_x48 ltac:(condZ).
      stepb_ft F_adler32_z_x4c D_adler32_z_x4c ltac:(condZ).
      lbu_pl F_adler32_z_x50 D_adler32_z_x50 Hb0 Eb0.
      stepz F_adler32_z_x54 D_adler32_z_x54. stepz F_adler32_z_x58 D_adler32_z_x58. stepz F_adler32_z_x5c D_adler32_z_x5c. stepz F_adler32_z_x60 D_adler32_z_x60.
      stepz F_adler32_z_x64 D_adler32_z_x64.
      stepi F_adler32_z_x68 D_adler32_z_x68; znorm. rewrite (zv_sltu 65520 (lo16 a + BA adr0)) by lia.
      stepz F_adler32_z_x6c D_adler32_z_x6c.
      stepz F_adler32_z_x70 D_adler32_z_x70. rewrite land_negflag.
      stepz F_adler32_z_x74 D_adler32_z_x74.
      stepz F_adler32_z_x78 D_adler32_z_x78. rewrite (csub_machine (lo16 a + BA adr0)) by (lia || reflexivity).
      stepz F_adler32_z_x7c D_adler32_z_x7c.
      pose proof (csub_nonneg (lo16 a + BA adr0) ltac:(lia)) as Hc1.
      stepi F_adler32_z_x80 D_adler32_z_x80; znorm. rewrite (zv_sltu 65520 (csub (lo16 a + BA adr0) + hi16 a)) by lia.
      stepz F_adler32_z_x84 D_adler32_z_x84.
      stepz F_adler32_z_x88 D_adler32_z_x88.
      stepz F_adler32_z_x8c D_adler32_z_x8c.
      stepz F_adler32_z_x90 D_adler32_z_x90. rewrite land_negflag.
      stepz F_adler32_z_x94 D_adler32_z_x94. rewrite (csub16_machine (csub (lo16 a + BA adr0) + hi16 a)) by (lia || reflexivity).
      stepz F_adler32_z_x98 D_adler32_z_x98.
      stepz F_adler32_z_x9c D_adler32_z_x9c.
      apply mst_refl.
    - gres. rewrite <- (adler_len1_path a (BA adr0)) by lia. cbv zeta.
      rewrite <- !csub_sltu, <- csub_sltu_shift16. reflexivity.
    - solve_ka.
  Qed.

  (** [len <> 1], [buf <> 0]: halves, to the body dispatch at errmsgidx+0x1c *)
  Lemma uhalves_run : forall regs (a : Z),
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    0 <= a < two64 -> 0 <= len0 -> len0 <> 1 -> 1 <= adr0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x38)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0xa4)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (lo16 a) /\ getr r 13 = Z_to_bv 64 (hi16 a) /\ getr r 10 = Z_to_bv 64 1
      /\ getr r 11 = Z_to_bv 64 adr0 /\ getr r 12 = Z_to_bv 64 len0
      /\ lkeeps ULH regs r.
  Proof.
    intros regs a R10 R11 R12 Ha Hl H1 Hadr.
    pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    eexists. split.
    - stepz F_adler32_z_x38 D_adler32_z_x38. rewrite (hi16_machine a) by lia.
      stepz F_adler32_z_x3c D_adler32_z_x3c.
      stepz F_adler32_z_x40 D_adler32_z_x40.
      stepi F_adler32_z_x44 D_adler32_z_x44; znorm. rewrite (zv_srli_mod (a * 2 ^ 48) 48), (lo16_machine a) by lia.
      stepb_tk F_adler32_z_x48 D_adler32_z_x48 ltac:(condZ).
      stepb_ft F_adler32_z_xa0 D_adler32_z_xa0 ltac:(condZ).
      apply mst_refl.
    - post.
  Qed.

  (* ===================================================================== *)
  (** ** the pointer-overflow check blocks                                   *)
  (* ===================================================================== *)

  Ltac ck16 H := pose proof H as CK; unfold CK16 in CK;
    destruct CK as (C10 & C15 & C16 & C17 & C5 & C6 & C7 & C28 & C29 & C30 & C31 & C8 & C9 & C18 & C19 & C20).

  (**         ->         (tail DO16 loop), cursor a1 *)
  Lemma ud16_chk : forall regs (p : Z),
    CK16 regs -> getr regs 11 = Z_to_bv 64 p -> 0 <= p -> p + 17 <= two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x368)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x3a8)) : word) m rom)
      /\ r = regs.
  Proof.
    intros regs p HCK R11 Hp0 Hp. ck16 HCK. unfold NEG in *.
    eexists. split; [|reflexivity].
    stepb_ft F_adler32_z_x368 D_adler32_z_x368 ltac:(condZ). stepb_ft F_adler32_z_x36c D_adler32_z_x36c ltac:(condZ).
    stepb_ft F_adler32_z_x370 D_adler32_z_x370 ltac:(condZ). stepb_ft F_adler32_z_x374 D_adler32_z_x374 ltac:(condZ).
    stepb_ft F_adler32_z_x378 D_adler32_z_x378 ltac:(condZ). stepb_ft F_adler32_z_x37c D_adler32_z_x37c ltac:(condZ).
    stepb_ft F_adler32_z_x380 D_adler32_z_x380 ltac:(condZ). stepb_ft F_adler32_z_x384 D_adler32_z_x384 ltac:(condZ).
    stepb_ft F_adler32_z_x388 D_adler32_z_x388 ltac:(condZ). stepb_ft F_adler32_z_x38c D_adler32_z_x38c ltac:(condZ).
    stepb_ft F_adler32_z_x390 D_adler32_z_x390 ltac:(condZ). stepb_ft F_adler32_z_x394 D_adler32_z_x394 ltac:(condZ).
    stepb_ft F_adler32_z_x398 D_adler32_z_x398 ltac:(condZ). stepb_ft F_adler32_z_x39c D_adler32_z_x39c ltac:(condZ).
    stepb_ft F_adler32_z_x3a0 D_adler32_z_x3a0 ltac:(condZ). stepb_ft F_adler32_z_x3a4 D_adler32_z_x3a4 ltac:(condZ).
    apply mst_refl.
  Qed.

  (**         ->         (block DO16 loop), cursor s10 *)
  Lemma ub16_chk : forall regs (p : Z),
    CK16 regs -> getr regs 26 = Z_to_bv 64 p -> 0 <= p -> p + 17 <= two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x1c8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x208)) : word) m rom)
      /\ r = regs.
  Proof.
    intros regs p HCK R26 Hp0 Hp. ck16 HCK. unfold NEG in *.
    eexists. split; [|reflexivity].
    stepb_ft F_adler32_z_x1c8 D_adler32_z_x1c8 ltac:(condZ). stepb_ft F_adler32_z_x1cc D_adler32_z_x1cc ltac:(condZ).
    stepb_ft F_adler32_z_x1d0 D_adler32_z_x1d0 ltac:(condZ). stepb_ft F_adler32_z_x1d4 D_adler32_z_x1d4 ltac:(condZ).
    stepb_ft F_adler32_z_x1d8 D_adler32_z_x1d8 ltac:(condZ). stepb_ft F_adler32_z_x1dc D_adler32_z_x1dc ltac:(condZ).
    stepb_ft F_adler32_z_x1e0 D_adler32_z_x1e0 ltac:(condZ). stepb_ft F_adler32_z_x1e4 D_adler32_z_x1e4 ltac:(condZ).
    stepb_ft F_adler32_z_x1e8 D_adler32_z_x1e8 ltac:(condZ). stepb_ft F_adler32_z_x1ec D_adler32_z_x1ec ltac:(condZ).
    stepb_ft F_adler32_z_x1f0 D_adler32_z_x1f0 ltac:(condZ). stepb_ft F_adler32_z_x1f4 D_adler32_z_x1f4 ltac:(condZ).
    stepb_ft F_adler32_z_x1f8 D_adler32_z_x1f8 ltac:(condZ). stepb_ft F_adler32_z_x1fc D_adler32_z_x1fc ltac:(condZ).
    stepb_ft F_adler32_z_x200 D_adler32_z_x200 ltac:(condZ). stepb_ft F_adler32_z_x204 D_adler32_z_x204 ltac:(condZ).
    apply mst_refl.
  Qed.

  (* ===================================================================== *)
  (** ** the two DO16 loop bodies, in 4-byte-group segments (generated)       *)
  (* ===================================================================== *)

  Lemma ud16_seg0 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x3a8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x3e8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 23 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 24 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 11 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps ULD regs r.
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
    - lbu_pl F_adler32_z_x3a8 D_adler32_z_x3a8 Hb0 Eb0.
      lbu_pl F_adler32_z_x3ac D_adler32_z_x3ac Hb1 Eb1.
      lbu_pl F_adler32_z_x3b0 D_adler32_z_x3b0 Hb2 Eb2.
      lbu_pl F_adler32_z_x3b4 D_adler32_z_x3b4 Hb3 Eb3.
      stepz F_adler32_z_x3b8 D_adler32_z_x3b8.
      stepz F_adler32_z_x3bc D_adler32_z_x3bc.
      stepz F_adler32_z_x3c0 D_adler32_z_x3c0.
      stepz F_adler32_z_x3c4 D_adler32_z_x3c4.
      stepz F_adler32_z_x3c8 D_adler32_z_x3c8.
      stepz F_adler32_z_x3cc D_adler32_z_x3cc.
      stepz F_adler32_z_x3d0 D_adler32_z_x3d0.
      lbu_pl F_adler32_z_x3d4 D_adler32_z_x3d4 Hb4 Eb4.
      lbu_pl F_adler32_z_x3d8 D_adler32_z_x3d8 Hb5 Eb5.
      lbu_pl F_adler32_z_x3dc D_adler32_z_x3dc Hb6 Eb6.
      lbu_pl F_adler32_z_x3e0 D_adler32_z_x3e0 Hb7 Eb7.
      stepz F_adler32_z_x3e4 D_adler32_z_x3e4.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ud16_seg1 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 22 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 23 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 24 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 7)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x3e8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x418)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 23 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 24 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 11 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps ULD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT22 RT23 RT24 RT25 RN Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_adler32_z_x3e8 D_adler32_z_x3e8.
      stepz F_adler32_z_x3ec D_adler32_z_x3ec.
      stepz F_adler32_z_x3f0 D_adler32_z_x3f0.
      stepz F_adler32_z_x3f4 D_adler32_z_x3f4.
      stepz F_adler32_z_x3f8 D_adler32_z_x3f8.
      stepz F_adler32_z_x3fc D_adler32_z_x3fc.
      stepz F_adler32_z_x400 D_adler32_z_x400.
      lbu_pl F_adler32_z_x404 D_adler32_z_x404 Hb8 Eb8.
      lbu_pl F_adler32_z_x408 D_adler32_z_x408 Hb9 Eb9.
      lbu_pl F_adler32_z_x40c D_adler32_z_x40c Hb10 Eb10.
      lbu_pl F_adler32_z_x410 D_adler32_z_x410 Hb11 Eb11.
      stepz F_adler32_z_x414 D_adler32_z_x414.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ud16_seg2 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 22 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 23 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 24 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 11)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x418)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x448)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 23 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 24 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 11 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps ULD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT22 RT23 RT24 RT25 RN Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_adler32_z_x418 D_adler32_z_x418.
      stepz F_adler32_z_x41c D_adler32_z_x41c.
      stepz F_adler32_z_x420 D_adler32_z_x420.
      stepz F_adler32_z_x424 D_adler32_z_x424.
      stepz F_adler32_z_x428 D_adler32_z_x428.
      stepz F_adler32_z_x42c D_adler32_z_x42c.
      stepz F_adler32_z_x430 D_adler32_z_x430.
      lbu_pl F_adler32_z_x434 D_adler32_z_x434 Hb12 Eb12.
      lbu_pl F_adler32_z_x438 D_adler32_z_x438 Hb13 Eb13.
      lbu_pl F_adler32_z_x43c D_adler32_z_x43c Hb14 Eb14.
      lbu_pl F_adler32_z_x440 D_adler32_z_x440 Hb15 Eb15.
      stepz F_adler32_z_x444 D_adler32_z_x444.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ud16_seg3 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 22 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 23 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 24 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 15)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x448)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x474)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 11 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ getr r 22 = Z_to_bv 64 (p + 16)
      /\ lkeeps ULD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT22 RT23 RT24 RT25 RN Hp1 Hp2.
    eexists. split.
    - stepz F_adler32_z_x448 D_adler32_z_x448.
      stepz F_adler32_z_x44c D_adler32_z_x44c.
      stepz F_adler32_z_x450 D_adler32_z_x450.
      stepz F_adler32_z_x454 D_adler32_z_x454.
      stepz F_adler32_z_x458 D_adler32_z_x458.
      stepz F_adler32_z_x45c D_adler32_z_x45c.
      stepz F_adler32_z_x460 D_adler32_z_x460.
      stepz F_adler32_z_x464 D_adler32_z_x464.
      stepz F_adler32_z_x468 D_adler32_z_x468.
      stepz F_adler32_z_x46c D_adler32_z_x46c.
      stepz F_adler32_z_x470 D_adler32_z_x470.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg0 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x208)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x248)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 21 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 1 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 26 = Z_to_bv 64 p
      /\ getr r 27 = Z_to_bv 64 cnt
      /\ lkeeps ULB regs r.
  Proof.
    intros regs A B p cnt RC R14 R13 RK Hp1 Hp2.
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
    - lbu_pl F_adler32_z_x208 D_adler32_z_x208 Hb0 Eb0.
      lbu_pl F_adler32_z_x20c D_adler32_z_x20c Hb1 Eb1.
      lbu_pl F_adler32_z_x210 D_adler32_z_x210 Hb2 Eb2.
      lbu_pl F_adler32_z_x214 D_adler32_z_x214 Hb3 Eb3.
      stepz F_adler32_z_x218 D_adler32_z_x218.
      stepz F_adler32_z_x21c D_adler32_z_x21c.
      stepz F_adler32_z_x220 D_adler32_z_x220.
      stepz F_adler32_z_x224 D_adler32_z_x224.
      stepz F_adler32_z_x228 D_adler32_z_x228.
      stepz F_adler32_z_x22c D_adler32_z_x22c.
      stepz F_adler32_z_x230 D_adler32_z_x230.
      lbu_pl F_adler32_z_x234 D_adler32_z_x234 Hb4 Eb4.
      lbu_pl F_adler32_z_x238 D_adler32_z_x238 Hb5 Eb5.
      lbu_pl F_adler32_z_x23c D_adler32_z_x23c Hb6 Eb6.
      lbu_pl F_adler32_z_x240 D_adler32_z_x240 Hb7 Eb7.
      stepz F_adler32_z_x244 D_adler32_z_x244.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg1 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 21 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 22 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 1 = Z_to_bv 64 (BA (p + 7)) ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x248)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x278)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 21 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 1 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 26 = Z_to_bv 64 p
      /\ getr r 27 = Z_to_bv 64 cnt
      /\ lkeeps ULB regs r.
  Proof.
    intros regs A B p cnt RC R14 R13 RT21 RT22 RT25 RT1 RK Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_adler32_z_x248 D_adler32_z_x248.
      stepz F_adler32_z_x24c D_adler32_z_x24c.
      stepz F_adler32_z_x250 D_adler32_z_x250.
      stepz F_adler32_z_x254 D_adler32_z_x254.
      stepz F_adler32_z_x258 D_adler32_z_x258.
      stepz F_adler32_z_x25c D_adler32_z_x25c.
      stepz F_adler32_z_x260 D_adler32_z_x260.
      lbu_pl F_adler32_z_x264 D_adler32_z_x264 Hb8 Eb8.
      lbu_pl F_adler32_z_x268 D_adler32_z_x268 Hb9 Eb9.
      lbu_pl F_adler32_z_x26c D_adler32_z_x26c Hb10 Eb10.
      lbu_pl F_adler32_z_x270 D_adler32_z_x270 Hb11 Eb11.
      stepz F_adler32_z_x274 D_adler32_z_x274.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg2 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 21 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 22 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 1 = Z_to_bv 64 (BA (p + 11)) ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x278)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x2a8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 21 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 1 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 26 = Z_to_bv 64 p
      /\ getr r 27 = Z_to_bv 64 cnt
      /\ lkeeps ULB regs r.
  Proof.
    intros regs A B p cnt RC R14 R13 RT21 RT22 RT25 RT1 RK Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_adler32_z_x278 D_adler32_z_x278.
      stepz F_adler32_z_x27c D_adler32_z_x27c.
      stepz F_adler32_z_x280 D_adler32_z_x280.
      stepz F_adler32_z_x284 D_adler32_z_x284.
      stepz F_adler32_z_x288 D_adler32_z_x288.
      stepz F_adler32_z_x28c D_adler32_z_x28c.
      stepz F_adler32_z_x290 D_adler32_z_x290.
      lbu_pl F_adler32_z_x294 D_adler32_z_x294 Hb12 Eb12.
      lbu_pl F_adler32_z_x298 D_adler32_z_x298 Hb13 Eb13.
      lbu_pl F_adler32_z_x29c D_adler32_z_x29c Hb14 Eb14.
      lbu_pl F_adler32_z_x2a0 D_adler32_z_x2a0 Hb15 Eb15.
      stepz F_adler32_z_x2a4 D_adler32_z_x2a4.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg3 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 21 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 22 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 1 = Z_to_bv 64 (BA (p + 15)) ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x2a8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x2d0)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 26 = Z_to_bv 64 (p + 16)
      /\ getr r 27 = Z_to_bv 64 (sx32 ((cnt + 1) mod two32))
      /\ lkeeps ULB regs r.
  Proof.
    intros regs A B p cnt RC R14 R13 RT21 RT22 RT25 RT1 RK Hp1 Hp2.
    eexists. split.
    - stepz F_adler32_z_x2a8 D_adler32_z_x2a8.
      stepz F_adler32_z_x2ac D_adler32_z_x2ac.
      stepz F_adler32_z_x2b0 D_adler32_z_x2b0.
      stepz F_adler32_z_x2b4 D_adler32_z_x2b4.
      stepz F_adler32_z_x2b8 D_adler32_z_x2b8.
      stepz F_adler32_z_x2bc D_adler32_z_x2bc.
      stepz F_adler32_z_x2c0 D_adler32_z_x2c0.
      stepz F_adler32_z_x2c4 D_adler32_z_x2c4.
      stepz F_adler32_z_x2c8 D_adler32_z_x2c8.
      stepz F_adler32_z_x2cc D_adler32_z_x2cc.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.



  (* ===================================================================== *)
  (** ** the DO16 bodies assembled (checks + four groups), and the two loops *)
  (* ===================================================================== *)

  Lemma CKR_ULD : incl CKR ULD. Proof. incl_dec. Qed.
  Lemma CKR_ULB : incl CKR ULB. Proof. incl_dec. Qed.

  (** tail DO16 body:         ->         (before the [bltu s5,a2] latch) *)
  Lemma ud16_body : forall regs (A B p c : Z),
    CK16 regs ->
    getr regs 11 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x368)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x474)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 11 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ getr r 22 = Z_to_bv 64 (p + 16)
      /\ lkeeps ULD regs r.
  Proof.
    intros regs A B p c HCK RC R14 R13 RN Hp1 Hp2.
    destruct (ud16_chk regs p HCK RC ltac:(lia) ltac:(lia)) as (r0 & M0 & E0). subst r0.
    destruct (ud16_seg0 regs A B p c RC R14 R13 RN Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & N1 & K1).
    destruct (ud16_seg1 r1 _ _ p c C1 A1 B1 T1 T2 T3 T4 N1 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & N2 & K2).
    destruct (ud16_seg2 r2 _ _ p c C2 A2 B2 U1 U2 U3 U4 N2 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & N3 & K3).
    destruct (ud16_seg3 r3 _ _ p c C3 A3 B3 V1 V2 V3 V4 N3 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & N4 & S4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M0|]. eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  (** block DO16 body:         ->         (before the [bnez s11] latch) *)
  Lemma ub16_body : forall regs (A B p cnt : Z),
    CK16 regs ->
    getr regs 26 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x1c8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x2d0)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 26 = Z_to_bv 64 (p + 16)
      /\ getr r 27 = Z_to_bv 64 (sx32 ((cnt + 1) mod two32))
      /\ lkeeps ULB regs r.
  Proof.
    intros regs A B p cnt HCK RC R14 R13 RK Hp1 Hp2.
    destruct (ub16_chk regs p HCK RC ltac:(lia) ltac:(lia)) as (r0 & M0 & E0). subst r0.
    destruct (ub16_seg0 regs A B p cnt RC R14 R13 RK Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & N1 & K1).
    destruct (ub16_seg1 r1 _ _ p cnt C1 A1 B1 T1 T2 T3 T4 N1 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & N2 & K2).
    destruct (ub16_seg2 r2 _ _ p cnt C2 A2 B2 U1 U2 U3 U4 N2 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & N3 & K3).
    destruct (ub16_seg3 r3 _ _ p cnt C3 A3 B3 V1 V2 V3 V4 N3 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & N4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M0|]. eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  (** the tail DO16 loop from its head: [c = 16 * S k + rest] bytes to go, [rest < 16];
      exits through the latch [bltu s5(=15),a2] to         with a2 = rest, a1 = s6 = cursor *)
  Lemma ud16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    CK16 regs ->
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + rest) ->
    getr regs 21 = Z_to_bv 64 15 ->
    0 <= rest < 16 -> adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) + rest <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x368)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x478)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 11 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ getr r 22 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ getr r 12 = Z_to_bv 64 rest
      /\ getr r 21 = Z_to_bv 64 15
      /\ lkeeps ULD regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n rest HCK RC R14 R13 RN R21 Hrest Hq Hfit.
    - destruct (ud16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & S1 & K1).
      assert (E21 : getr r1 21 = Z_to_bv 64 15) by (rewrite (K1 21%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R21).
      eexists. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_adler32_z_x474 D_adler32_z_x474 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + gres. rewrite S1. zbv.
      + gres. rewrite N1. zbv.
      + gres. exact E21.
      + solve_ka.
    - destruct (ud16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & S1 & K1).
      assert (E21 : getr r1 21 = Z_to_bv 64 15) by (rewrite (K1 21%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R21).
      pose proof (CK16_kept ULD regs r1 HCK K1 CKR_ULD) as HCK1.
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      replace (16 * Z.of_nat (S (S k)) + rest - 16) with (16 * Z.of_nat (S k) + rest) in N1 by lia.
      destruct (IH r1 ab q (n + 16)%nat rest HCK1 C1 A1 B1 N1 E21 Hrest Hq ltac:(lia))
        as (r2 & M2 & A2 & B2 & C2 & S2 & N2 & E2 & K2).
      eexists. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_adler32_z_x474 D_adler32_z_x474 ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + rewrite S2. zbv.
      + exact N2.
      + exact E2.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (** the block DO16 loop: s11 = -(remaining groups) as a 64-bit pattern, s10 = cursor *)
  Lemma ub16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    CK16 regs ->
    getr regs 26 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 27 = Z_to_bv 64 (two64 - Z.of_nat (S k)) ->
    (S k <= 347)%nat ->
    adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x1c8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x2d4)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 26 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ lkeeps ULB regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n HCK RC R14 R13 RK Hk Hq Hfit.
    - destruct (ub16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RK ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      rewrite ucnt_O in N1.
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_adler32_z_x2d0 D_adler32_z_x2d0 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + solve_ka.
    - destruct (ub16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RK ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      rewrite (ucnt_S (S k)) in N1 by lia.
      pose proof (CK16_kept ULB regs r1 HCK K1 CKR_ULB) as HCK1.
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      destruct (IH r1 ab q (n + 16)%nat HCK1 C1 A1 B1 N1 ltac:(lia) Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & C2 & K2).
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_adler32_z_x2d0 D_adler32_z_x2d0 ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* ===================================================================== *)
  (** ** the two byte loops (each iteration first checks [cursor != -1])      *)
  (* ===================================================================== *)

  (** errmsgidx+0x44: short path byte loop; a1 = cursor, a0 = end pointer, a2 = -1 *)
  Lemma usb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 12 = Z_to_bv 64 (NEG 1) ->
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 10 = Z_to_bv 64 (q + Z.of_nat n + Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0xcc)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0xe8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps ULS regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n R12 R11 R10 R14 R13 Hq Hfit; unfold NEG in R12.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + stepb_ft F_adler32_z_xcc D_adler32_z_xcc ltac:(condZ).
        lbu_pl F_adler32_z_xd0 D_adler32_z_xd0 Hb0 Eb0.
        stepz F_adler32_z_xd4 D_adler32_z_xd4. stepz F_adler32_z_xd8 D_adler32_z_xd8. stepz F_adler32_z_xdc D_adler32_z_xdc. stepz F_adler32_z_xe0 D_adler32_z_xe0.
        stepb_ft F_adler32_z_xe4 D_adler32_z_xe4 ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0xcc)) : word) m rom)
               (fun r => getr r 12 = Z_to_bv 64 (NEG 1)
                         /\ getr r 11 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 10 = Z_to_bv 64 (q + Z.of_nat (S n) + Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps ULS regs r)).
      { eexists. split.
        - stepb_ft F_adler32_z_xcc D_adler32_z_xcc ltac:(condZ).
          lbu_pl F_adler32_z_xd0 D_adler32_z_xd0 Hb0 Eb0.
          stepz F_adler32_z_xd4 D_adler32_z_xd4. stepz F_adler32_z_xd8 D_adler32_z_xd8. stepz F_adler32_z_xdc D_adler32_z_xdc. stepz F_adler32_z_xe0 D_adler32_z_xe0.
          stepb_tk F_adler32_z_xe4 D_adler32_z_xe4 ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. unfold NEG. post. }
      cbv beta. intros r1 (S12 & S11 & S10 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S12 S11 S10 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (**        : tail byte loop; a1 = cursor, a2 = remaining count, a0 = -1; exit to         *)
  Lemma utb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 10 = Z_to_bv 64 (NEG 1) ->
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 12 = Z_to_bv 64 (Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x484)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4a0)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps ULT regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n R10 R11 R12 R14 R13 Hq Hfit; unfold NEG in R10.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + stepb_ft F_adler32_z_x484 D_adler32_z_x484 ltac:(condZ).
        lbu_pl F_adler32_z_x488 D_adler32_z_x488 Hb0 Eb0.
        stepz F_adler32_z_x48c D_adler32_z_x48c. stepz F_adler32_z_x490 D_adler32_z_x490. stepz F_adler32_z_x494 D_adler32_z_x494. stepz F_adler32_z_x498 D_adler32_z_x498.
        stepb_ft F_adler32_z_x49c D_adler32_z_x49c ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x484)) : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 (NEG 1)
                         /\ getr r 11 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 12 = Z_to_bv 64 (Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps ULT regs r)).
      { eexists. split.
        - stepb_ft F_adler32_z_x484 D_adler32_z_x484 ltac:(condZ).
          lbu_pl F_adler32_z_x488 D_adler32_z_x488 Hb0 Eb0.
          stepz F_adler32_z_x48c D_adler32_z_x48c. stepz F_adler32_z_x490 D_adler32_z_x490. stepz F_adler32_z_x494 D_adler32_z_x494. stepz F_adler32_z_x498 D_adler32_z_x498.
          stepb_tk F_adler32_z_x49c D_adler32_z_x49c ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. unfold NEG. post. }
      cbv beta. intros r1 (S10 & S11 & S12 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S10 S11 S12 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* ===================================================================== *)
  (** ** the three [% BASE] sites and the final combine                      *)
  (* ===================================================================== *)

  (** errmsgidx+0x60 ->        : short path end: [if (adler >= BASE) adler -= BASE; sum2 %= BASE;
      return adler | sum2 << 16] (the [j] to the epilogue included) *)
  Lemma usmod_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0xe8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((B mod BASE) * 2 ^ 16) (csub A))
      /\ lkeeps ULM regs r.
  Proof.
    intros regs A B R14 R13 HA HB.
    pose proof (amag_t_range B HB) as Ht. pose proof (amag_q_range B HB) as Hq.
    eexists. split; [|split].
    - stepz F_adler32_z_xe8 D_adler32_z_xe8. stepz F_adler32_z_xec D_adler32_z_xec. step_auipc F_adler32_z_xf0 D_adler32_z_xf0. stepz F_adler32_z_xf4 D_adler32_z_xf4.
      stepz F_adler32_z_xf8 D_adler32_z_xf8.
      ld_amag F_adler32_z_xfc D_adler32_z_xfc.
      stepi F_adler32_z_x100 D_adler32_z_x100; znorm. rewrite (zv_sltu 65520 A) by lia.
      stepz F_adler32_z_x104 D_adler32_z_x104.
      stepz F_adler32_z_x108 D_adler32_z_x108. rewrite land_negflag.
      stepz F_adler32_z_x10c D_adler32_z_x10c. rewrite (csub_machine A) by (lia || reflexivity).
      mulhu_z F_adler32_z_x110 D_adler32_z_x110 B.
      stepz F_adler32_z_x114 D_adler32_z_x114.
      srli_z F_adler32_z_x118 D_adler32_z_x118 (B - amag_t B).
      stepz F_adler32_z_x11c D_adler32_z_x11c.
      srli_z F_adler32_z_x120 D_adler32_z_x120 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_adler32_z_x124 D_adler32_z_x124.
      stepz F_adler32_z_x128 D_adler32_z_x128.
      stepz F_adler32_z_x12c D_adler32_z_x12c. rewrite (amag_mod B HB).
      stepz F_adler32_z_x130 D_adler32_z_x130.
      stepz F_adler32_z_x134 D_adler32_z_x134.
      stepz F_adler32_z_x138 D_adler32_z_x138.
      apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  (**         ->        : tail end: both sums [%= BASE] *)
  Lemma utmod_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x4a0)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4e8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ lkeeps ULR regs r.
  Proof.
    intros regs A B R14 R13 HA HB.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split]].
    - step_auipc F_adler32_z_x4a0 D_adler32_z_x4a0.
      ld_amag F_adler32_z_x4a4 D_adler32_z_x4a4.
      mulhu_z F_adler32_z_x4a8 D_adler32_z_x4a8 A.
      mulhu_z F_adler32_z_x4ac D_adler32_z_x4ac B.
      stepz F_adler32_z_x4b0 D_adler32_z_x4b0.
      srli_z F_adler32_z_x4b4 D_adler32_z_x4b4 (A - amag_t A).
      stepz F_adler32_z_x4b8 D_adler32_z_x4b8.
      stepz F_adler32_z_x4bc D_adler32_z_x4bc.
      srli_z F_adler32_z_x4c0 D_adler32_z_x4c0 (B - amag_t B).
      stepz F_adler32_z_x4c4 D_adler32_z_x4c4.
      stepz F_adler32_z_x4c8 D_adler32_z_x4c8. stepz F_adler32_z_x4cc D_adler32_z_x4cc.
      srli_z F_adler32_z_x4d0 D_adler32_z_x4d0 (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      srli_z F_adler32_z_x4d4 D_adler32_z_x4d4 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_adler32_z_x4d8 D_adler32_z_x4d8. stepz F_adler32_z_x4dc D_adler32_z_x4dc.
      stepz F_adler32_z_x4e0 D_adler32_z_x4e0. rewrite (amag_mod A HA).
      stepz F_adler32_z_x4e4 D_adler32_z_x4e4. rewrite (amag_mod B HB).
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  (**         ->        : [return adler | (sum2 << 16)] *)
  Lemma ucomb_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x4e8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor (B * 2 ^ 16) A)
      /\ lkeeps ULR regs r.
  Proof.
    intros regs A B R14 R13.
    eexists. split; [|split].
    - stepz F_adler32_z_x4e8 D_adler32_z_x4e8. stepz F_adler32_z_x4ec D_adler32_z_x4ec. apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  (**         ->        : end of an NMAX block: both sums [%= BASE],
      s5 = remaining >> 4 and s6 = 346 for the latch *)
  Lemma ubmod_run : forall regs (A B rem : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 23 = Z_to_bv 64 4223091239536077 -> getr regs 24 = Z_to_bv 64 65521 ->
    getr regs 12 = Z_to_bv 64 rem ->
    0 <= A < two64 -> 0 <= B < two64 -> 0 <= rem < two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x2d4)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x314)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ getr r 21 = Z_to_bv 64 (Z.shiftr rem 4)
      /\ getr r 22 = Z_to_bv 64 346
      /\ lkeeps ULE regs r.
  Proof.
    intros regs A B rem R14 R13 R23 R24 R12 HA HB Hrem.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split; [|split; [|split]]]].
    - mulhu_z F_adler32_z_x2d4 D_adler32_z_x2d4 A.
      mulhu_z F_adler32_z_x2d8 D_adler32_z_x2d8 B.
      stepz F_adler32_z_x2dc D_adler32_z_x2dc.
      srli_z F_adler32_z_x2e0 D_adler32_z_x2e0 (A - amag_t A).
      stepz F_adler32_z_x2e4 D_adler32_z_x2e4.
      stepz F_adler32_z_x2e8 D_adler32_z_x2e8.
      srli_z F_adler32_z_x2ec D_adler32_z_x2ec (B - amag_t B).
      stepz F_adler32_z_x2f0 D_adler32_z_x2f0.
      srli_z F_adler32_z_x2f4 D_adler32_z_x2f4 (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      stepz F_adler32_z_x2f8 D_adler32_z_x2f8.
      stepz F_adler32_z_x2fc D_adler32_z_x2fc. rewrite (amag_mod A HA).
      srli_z F_adler32_z_x300 D_adler32_z_x300 rem.
      srli_z F_adler32_z_x304 D_adler32_z_x304 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_adler32_z_x308 D_adler32_z_x308.
      stepz F_adler32_z_x30c D_adler32_z_x30c. rewrite (amag_mod B HB).
      stepz F_adler32_z_x310 D_adler32_z_x310.
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.
End UADL.
End FXG.
