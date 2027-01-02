(* reloc14 bc7966a2babfe14264059fc34242ffc1 *)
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
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzCrcLib FuzzCrcLibU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require Import U0FuzzBase U0Fuzz_code U0Fuzz_crcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [p04 fxgen] generic FP state instead of the pin [#[local] Existing Instance fx0.] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.
Section FXG. Context {fx : FPState}.

(** registers the last block never writes: UKB ++ a0 (+ a2 until the very end) *)
Definition UKC : list reg := [2; 3; 4; 10]%bv.
Definition UKC2 : list reg := [2; 3; 4; 10; 12]%bv.

Lemma UKC2_UKC : forall regs r, lkeeps UKC2 regs r -> lkeeps UKC regs r.
Proof. intros regs r H. eapply lkeeps_incl; [|exact H]. incl_dec. Qed.
Lemma UKC_UKB : forall regs r, lkeeps UKC regs r -> lkeeps UKB regs r.
Proof. intros regs r H. eapply lkeeps_incl; [|exact H]. incl_dec. Qed.

Section CRCC.
  Variables (m rom : word -> option byte) (BA : Z -> Z) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hba : forall a, adr0 <= a < adr0 + len0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at USEGS m a = BA a.
  Hypothesis BA_rng : forall a, 0 <= BA a < 256.
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation WD := (Wd BA).

  Lemma WD_rng : forall a, 0 <= WD a < two32.
  Proof. intros. apply Wd_range. exact BA_rng. Qed.

  Lemma rd4 : forall a, adr0 <= a -> a + 4 <= adr0 + len0 ->
    exists bs, rdn USEGS m (Z_to_bv 64 a) 4 = Some bs /\ bytes_le_to_Z bs = bv_unsigned (Z_to_bv 64 (WD a)).
  Proof.
    intros a Ha Ha4. apply (rd4_bytes_at_v USEGS m a (WD a)); [lia | lia | |].
    - intros i Hi. destruct (Hrd (a + i - adr0) ltac:(lia)) as [b Hb]. exists b.
      replace (adr0 + (a + i - adr0)) with (a + i) in Hb by lia. exact Hb.
    - unfold Wd, wle. rewrite !Hba by lia. reflexivity.
  Qed.

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].
  Ltac notrap F D := stepb_ft F D ltac:(zcond).

  Ltac lw_pl F D Hbs Hv :=
    chain_step;
    [ reflexivity
    | eapply step_lw; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hbs with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hbs
      | exact Hv ]
    | step_simpl; gres; rewrite zv_lw by apply WD_rng ].

  Ltac lw_ctab F D idx :=
    chain_step;
    [ reflexivity
    | eapply step_lw with (v := Z_to_bv 64 (ctab idx));
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with (CTAB + 4 * idx) by (unfold CTAB; lia) end;
        apply rd_ctab; [exact Himg | apply land_255_range]
      | apply ctab_bs_v; apply land_255_range ]
    | step_simpl; gres; rewrite zv_lw by apply ctab_range32 ].

  Ltac lwu_ctab F D idx :=
    chain_step;
    [ reflexivity
    | eapply step_lwu with (v := Z_to_bv 64 (ctab idx));
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with (CTAB + 4 * idx) by (unfold CTAB; lia) end;
        apply rd_ctab; [exact Himg | apply land_255_range]
      | apply ctab_bs_v; apply land_255_range ]
    | step_simpl; gres ].

  (** [crc_word1] step on a3 = y with scratch a4: zext.b; slli; add; lw; srliw; xor a3,a4,a3 *)
  Ltac mw1u_step y F1 D1 F2 D2 F3 D3 F4 D4 F5 D5 F6 D6 :=
    stepz F1 D1; stepz F2 D2; stepz F3 D3;
    lw_ctab F4 D4 (Z.land y 255);
    stepz F5 D5; stepz F6 D6;
    change (Z.lxor (sx32 (ctab (Z.land y 255))) (Z.shiftr (y mod two32) 8)) with (mw1u y).

  (** errmsgstr+0xd4 -> errmsgstr+0x178: trap checks, words 0..3, lane 0, fused start of lane 1 *)
  Lemma ulc1 : forall regs (x0 x1 x2 x3 x4 a : Z),
    getr regs 14 = Z_to_bv 64 x0 -> getr regs 6 = Z_to_bv 64 x1 -> getr regs 17 = Z_to_bv 64 x2 ->
    getr regs 16 = Z_to_bv 64 x3 -> getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a ->
    getr regs 10 = Z_to_bv 64 CTAB ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x32c)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x3d0)) : word) m rom)
      /\ getr r 13 = Z_to_bv 64 (mw4u (mw3u (Z.lxor (sx32 (WD a)) x0)) x1 (WD (a + 4)))
      /\ getr r 17 = Z_to_bv 64 x2 /\ getr r 16 = Z_to_bv 64 x3 /\ getr r 15 = Z_to_bv 64 x4
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ getr r 28 = Z_to_bv 64 (sx32 (WD (a + 8))) /\ getr r 29 = Z_to_bv 64 (sx32 (WD (a + 12)))
      /\ lkeeps UKC2 regs r.
  Proof.
    intros regs x0 x1 x2 x3 x4 a R14 R6 R17 R16 R15 R11 R10 Ha Ha20.
    destruct (rd4 a ltac:(lia) ltac:(lia)) as (bs0 & Hbs0 & Hv0).
    destruct (rd4 (a + 4) ltac:(lia) ltac:(lia)) as (bs1 & Hbs1 & Hv1).
    destruct (rd4 (a + 8) ltac:(lia) ltac:(lia)) as (bs2 & Hbs2 & Hv2).
    destruct (rd4 (a + 12) ltac:(lia) ltac:(lia)) as (bs3 & Hbs3 & Hv3).
    set (y0 := Z.lxor (sx32 (WD a)) x0).
    eexists. split.
    - stepz F_crc32_z_x32c D_crc32_z_x32c. notrap F_crc32_z_x330 D_crc32_z_x330.
      stepz F_crc32_z_x334 D_crc32_z_x334. notrap F_crc32_z_x338 D_crc32_z_x338.
      stepz F_crc32_z_x33c D_crc32_z_x33c. notrap F_crc32_z_x340 D_crc32_z_x340.
      stepz F_crc32_z_x344 D_crc32_z_x344. notrap F_crc32_z_x348 D_crc32_z_x348.
      stepz F_crc32_z_x34c D_crc32_z_x34c. notrap F_crc32_z_x350 D_crc32_z_x350.
      lw_pl F_crc32_z_x354 D_crc32_z_x354 Hbs0 Hv0.
      lw_pl F_crc32_z_x358 D_crc32_z_x358 Hbs1 Hv1.
      lw_pl F_crc32_z_x35c D_crc32_z_x35c Hbs2 Hv2.
      lw_pl F_crc32_z_x360 D_crc32_z_x360 Hbs3 Hv3.
      stepz F_crc32_z_x364 D_crc32_z_x364. fold y0.
      mw1u_step (y0) F_crc32_z_x368 D_crc32_z_x368 F_crc32_z_x36c D_crc32_z_x36c F_crc32_z_x370 D_crc32_z_x370 F_crc32_z_x374 D_crc32_z_x374 F_crc32_z_x378 D_crc32_z_x378 F_crc32_z_x37c D_crc32_z_x37c.
      mw1u_step (mw1u y0) F_crc32_z_x380 D_crc32_z_x380 F_crc32_z_x384 D_crc32_z_x384 F_crc32_z_x388 D_crc32_z_x388 F_crc32_z_x38c D_crc32_z_x38c F_crc32_z_x390 D_crc32_z_x390 F_crc32_z_x394 D_crc32_z_x394.
      mw1u_step (mw1u (mw1u y0)) F_crc32_z_x398 D_crc32_z_x398 F_crc32_z_x39c D_crc32_z_x39c F_crc32_z_x3a0 D_crc32_z_x3a0 F_crc32_z_x3a4 D_crc32_z_x3a4 F_crc32_z_x3a8 D_crc32_z_x3a8 F_crc32_z_x3ac D_crc32_z_x3ac.
      change (mw1u (mw1u (mw1u y0))) with (mw3u y0).
      stepz F_crc32_z_x3b0 D_crc32_z_x3b0. stepz F_crc32_z_x3b4 D_crc32_z_x3b4. stepz F_crc32_z_x3b8 D_crc32_z_x3b8.
      lw_ctab F_crc32_z_x3bc D_crc32_z_x3bc (Z.land (mw3u y0) 255).
      stepz F_crc32_z_x3c0 D_crc32_z_x3c0.
      stepz F_crc32_z_x3c4 D_crc32_z_x3c4.
      stepz F_crc32_z_x3c8 D_crc32_z_x3c8.
      stepz F_crc32_z_x3cc D_crc32_z_x3cc.
      change (Z.lxor (Z.lxor (Z.lxor (Z.shiftr (mw3u y0 mod two32) 8) x1) (sx32 (WD (a + 4)))) (sx32 (ctab (Z.land (mw3u y0) 255))))
        with (mw4u (mw3u y0) x1 (WD (a + 4))).
      apply mst_refl.
    - post.
  Qed.

  (** errmsgstr+0x178 -> errmsgstr+0x1e0: lane 1, fused start of lane 2 *)
  Lemma ulc2 : forall regs (y1 x2 x3 x4 a : Z),
    getr regs 13 = Z_to_bv 64 y1 -> getr regs 17 = Z_to_bv 64 x2 -> getr regs 16 = Z_to_bv 64 x3 ->
    getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 28 = Z_to_bv 64 (sx32 (WD (a + 8))) -> getr regs 29 = Z_to_bv 64 (sx32 (WD (a + 12))) ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x3d0)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x438)) : word) m rom)
      /\ getr r 13 = Z_to_bv 64 (mw4u (mw3u y1) x2 (WD (a + 8)))
      /\ getr r 16 = Z_to_bv 64 x3 /\ getr r 15 = Z_to_bv 64 x4
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ getr r 29 = Z_to_bv 64 (sx32 (WD (a + 12)))
      /\ lkeeps UKC2 regs r.
  Proof.
    intros regs y1 x2 x3 x4 a R13 R17 R16 R15 R11 R10 R28 R29.
    eexists. split.
    - mw1u_step (y1) F_crc32_z_x3d0 D_crc32_z_x3d0 F_crc32_z_x3d4 D_crc32_z_x3d4 F_crc32_z_x3d8 D_crc32_z_x3d8 F_crc32_z_x3dc D_crc32_z_x3dc F_crc32_z_x3e0 D_crc32_z_x3e0 F_crc32_z_x3e4 D_crc32_z_x3e4.
      mw1u_step (mw1u y1) F_crc32_z_x3e8 D_crc32_z_x3e8 F_crc32_z_x3ec D_crc32_z_x3ec F_crc32_z_x3f0 D_crc32_z_x3f0 F_crc32_z_x3f4 D_crc32_z_x3f4 F_crc32_z_x3f8 D_crc32_z_x3f8 F_crc32_z_x3fc D_crc32_z_x3fc.
      mw1u_step (mw1u (mw1u y1)) F_crc32_z_x400 D_crc32_z_x400 F_crc32_z_x404 D_crc32_z_x404 F_crc32_z_x408 D_crc32_z_x408 F_crc32_z_x40c D_crc32_z_x40c F_crc32_z_x410 D_crc32_z_x410 F_crc32_z_x414 D_crc32_z_x414.
      change (mw1u (mw1u (mw1u y1))) with (mw3u y1).
      stepz F_crc32_z_x418 D_crc32_z_x418. stepz F_crc32_z_x41c D_crc32_z_x41c. stepz F_crc32_z_x420 D_crc32_z_x420.
      lw_ctab F_crc32_z_x424 D_crc32_z_x424 (Z.land (mw3u y1) 255).
      stepz F_crc32_z_x428 D_crc32_z_x428.
      stepz F_crc32_z_x42c D_crc32_z_x42c.
      stepz F_crc32_z_x430 D_crc32_z_x430.
      stepz F_crc32_z_x434 D_crc32_z_x434.
      change (Z.lxor (Z.lxor (Z.lxor (Z.shiftr (mw3u y1 mod two32) 8) x2) (sx32 (WD (a + 8)))) (sx32 (ctab (Z.land (mw3u y1) 255))))
        with (mw4u (mw3u y1) x2 (WD (a + 8))).
      apply mst_refl.
    - post.
  Qed.

  (** errmsgstr+0x1e0 -> errmsgstr+0x248: lane 2, fused start of lane 3 *)
  Lemma ulc3 : forall regs (y2 x3 x4 a : Z),
    getr regs 13 = Z_to_bv 64 y2 -> getr regs 16 = Z_to_bv 64 x3 ->
    getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 29 = Z_to_bv 64 (sx32 (WD (a + 12))) ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x438)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x4a0)) : word) m rom)
      /\ getr r 13 = Z_to_bv 64 (mw4u (mw3u y2) x3 (WD (a + 12)))
      /\ getr r 15 = Z_to_bv 64 x4
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ lkeeps UKC2 regs r.
  Proof.
    intros regs y2 x3 x4 a R13 R16 R15 R11 R10 R29.
    eexists. split.
    - mw1u_step (y2) F_crc32_z_x438 D_crc32_z_x438 F_crc32_z_x43c D_crc32_z_x43c F_crc32_z_x440 D_crc32_z_x440 F_crc32_z_x444 D_crc32_z_x444 F_crc32_z_x448 D_crc32_z_x448 F_crc32_z_x44c D_crc32_z_x44c.
      mw1u_step (mw1u y2) F_crc32_z_x450 D_crc32_z_x450 F_crc32_z_x454 D_crc32_z_x454 F_crc32_z_x458 D_crc32_z_x458 F_crc32_z_x45c D_crc32_z_x45c F_crc32_z_x460 D_crc32_z_x460 F_crc32_z_x464 D_crc32_z_x464.
      mw1u_step (mw1u (mw1u y2)) F_crc32_z_x468 D_crc32_z_x468 F_crc32_z_x46c D_crc32_z_x46c F_crc32_z_x470 D_crc32_z_x470 F_crc32_z_x474 D_crc32_z_x474 F_crc32_z_x478 D_crc32_z_x478 F_crc32_z_x47c D_crc32_z_x47c.
      change (mw1u (mw1u (mw1u y2))) with (mw3u y2).
      stepz F_crc32_z_x480 D_crc32_z_x480. stepz F_crc32_z_x484 D_crc32_z_x484. stepz F_crc32_z_x488 D_crc32_z_x488.
      lw_ctab F_crc32_z_x48c D_crc32_z_x48c (Z.land (mw3u y2) 255).
      stepz F_crc32_z_x490 D_crc32_z_x490.
      stepz F_crc32_z_x494 D_crc32_z_x494.
      stepz F_crc32_z_x498 D_crc32_z_x498.
      stepz F_crc32_z_x49c D_crc32_z_x49c.
      change (Z.lxor (Z.lxor (Z.lxor (Z.shiftr (mw3u y2 mod two32) 8) x3) (sx32 (WD (a + 12)))) (sx32 (ctab (Z.land (mw3u y2) 255))))
        with (mw4u (mw3u y2) x3 (WD (a + 12))).
      apply mst_refl.
    - post.
  Qed.

  (** errmsgstr+0x248 -> errmsgstr+0x2b4: lane 3, load of word 4, fused start of lane 4 *)
  Lemma ulc4 : forall regs (y3 x4 a : Z),
    getr regs 13 = Z_to_bv 64 y3 ->
    getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x4a0)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x50c)) : word) m rom)
      /\ getr r 13 = Z_to_bv 64 (mw4u (mw3u y3) x4 (WD (a + 16)))
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ lkeeps UKC2 regs r.
  Proof.
    intros regs y3 x4 a R13 R15 R11 R10 Ha Ha20.
    destruct (rd4 (a + 16) ltac:(lia) ltac:(lia)) as (bs4 & Hbs4 & Hv4).
    eexists. split.
    - mw1u_step (y3) F_crc32_z_x4a0 D_crc32_z_x4a0 F_crc32_z_x4a4 D_crc32_z_x4a4 F_crc32_z_x4a8 D_crc32_z_x4a8 F_crc32_z_x4ac D_crc32_z_x4ac F_crc32_z_x4b0 D_crc32_z_x4b0 F_crc32_z_x4b4 D_crc32_z_x4b4.
      mw1u_step (mw1u y3) F_crc32_z_x4b8 D_crc32_z_x4b8 F_crc32_z_x4bc D_crc32_z_x4bc F_crc32_z_x4c0 D_crc32_z_x4c0 F_crc32_z_x4c4 D_crc32_z_x4c4 F_crc32_z_x4c8 D_crc32_z_x4c8 F_crc32_z_x4cc D_crc32_z_x4cc.
      stepz F_crc32_z_x4d0 D_crc32_z_x4d0. stepz F_crc32_z_x4d4 D_crc32_z_x4d4. stepz F_crc32_z_x4d8 D_crc32_z_x4d8.
      lw_ctab F_crc32_z_x4dc D_crc32_z_x4dc (Z.land (mw1u (mw1u y3)) 255).
      lw_pl F_crc32_z_x4e0 D_crc32_z_x4e0 Hbs4 Hv4.
      stepz F_crc32_z_x4e4 D_crc32_z_x4e4. stepz F_crc32_z_x4e8 D_crc32_z_x4e8.
      change (Z.lxor (sx32 (ctab (Z.land (mw1u (mw1u y3)) 255))) (Z.shiftr (mw1u (mw1u y3) mod two32) 8)) with (mw3u y3).
      stepz F_crc32_z_x4ec D_crc32_z_x4ec. stepz F_crc32_z_x4f0 D_crc32_z_x4f0. stepz F_crc32_z_x4f4 D_crc32_z_x4f4.
      lw_ctab F_crc32_z_x4f8 D_crc32_z_x4f8 (Z.land (mw3u y3) 255).
      stepz F_crc32_z_x4fc D_crc32_z_x4fc.
      stepz F_crc32_z_x500 D_crc32_z_x500.
      stepz F_crc32_z_x504 D_crc32_z_x504.
      stepz F_crc32_z_x508 D_crc32_z_x508.
      change (Z.lxor (Z.lxor (Z.lxor (Z.shiftr (mw3u y3 mod two32) 8) x4) (sx32 (WD (a + 16)))) (sx32 (ctab (Z.land (mw3u y3) 255))))
        with (mw4u (mw3u y3) x4 (WD (a + 16))).
      apply mst_refl.
    - post.
  Qed.

  (** errmsgstr+0x2b4 -> errmsgstr+0x328: lane 4, final [lwu] step, [len -= 20 blks] (blks reloaded from [sp]), [buf += 20] *)
  Lemma ulc5 : forall regs (y4 a n q spv : Z),
    getr regs 13 = Z_to_bv 64 y4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 2 = Z_to_bv 64 spv ->
    rdn USEGS m (Z_to_bv 64 spv) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 q)) ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x50c)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x580)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mwfu (mw3u y4))
      /\ getr r 11 = Z_to_bv 64 (a + 20) /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 12 = Z_to_bv 64 (q * -20 + n)
      /\ lkeeps UKC regs r.
  Proof.
    intros regs y4 a n q spv R13 R11 R10 R12 R2 Hld.
    eexists. split.
    - mw1u_step (y4) F_crc32_z_x50c D_crc32_z_x50c F_crc32_z_x510 D_crc32_z_x510 F_crc32_z_x514 D_crc32_z_x514 F_crc32_z_x518 D_crc32_z_x518 F_crc32_z_x51c D_crc32_z_x51c F_crc32_z_x520 D_crc32_z_x520.
      mw1u_step (mw1u y4) F_crc32_z_x524 D_crc32_z_x524 F_crc32_z_x528 D_crc32_z_x528 F_crc32_z_x52c D_crc32_z_x52c F_crc32_z_x530 D_crc32_z_x530 F_crc32_z_x534 D_crc32_z_x534 F_crc32_z_x538 D_crc32_z_x538.
      stepz F_crc32_z_x53c D_crc32_z_x53c. stepz F_crc32_z_x540 D_crc32_z_x540. stepz F_crc32_z_x544 D_crc32_z_x544.
      lw_ctab F_crc32_z_x548 D_crc32_z_x548 (Z.land (mw1u (mw1u y4)) 255).
      stepz F_crc32_z_x54c D_crc32_z_x54c.
      stepz F_crc32_z_x550 D_crc32_z_x550. stepz F_crc32_z_x554 D_crc32_z_x554.
      change (Z.lxor (sx32 (ctab (Z.land (mw1u (mw1u y4)) 255))) (Z.shiftr (mw1u (mw1u y4) mod two32) 8)) with (mw3u y4).
      stepz F_crc32_z_x558 D_crc32_z_x558. stepz F_crc32_z_x55c D_crc32_z_x55c. stepz F_crc32_z_x560 D_crc32_z_x560.
      lwu_ctab F_crc32_z_x564 D_crc32_z_x564 (Z.land (mw3u y4) 255).
      chain_step;
      [ reflexivity
      | eapply step_ld with (v := Z_to_bv 64 q);
        [ exact F_crc32_z_x568 | reflexivity | exact D_crc32_z_x568
        | gres; imm_norm; rwR; rewrite ?zv_addi;
          match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with spv by lia end; exact Hld
        | apply bytes_le_to_Z_8 ]
      | step_simpl; gres ].
      stepz F_crc32_z_x56c D_crc32_z_x56c.
      stepz F_crc32_z_x570 D_crc32_z_x570.
      stepz F_crc32_z_x574 D_crc32_z_x574.
      stepz F_crc32_z_x578 D_crc32_z_x578.
      change (Z.lxor (ctab (Z.land (mw3u y4) 255)) (Z.shiftr (mw3u y4 mod two32) 8)) with (mwfu (mw3u y4)).
      stepz F_crc32_z_x57c D_crc32_z_x57c.
      apply mst_refl.
    - post.
  Qed.

  (** the whole last block *)
  Lemma ulast_run : forall regs (x : lanes) (a n q spv : Z),
    (let '(x0, x1, x2, x3, x4) := x in
     getr regs 14 = Z_to_bv 64 x0 /\ getr regs 6 = Z_to_bv 64 x1 /\ getr regs 17 = Z_to_bv 64 x2
     /\ getr regs 16 = Z_to_bv 64 x3 /\ getr regs 15 = Z_to_bv 64 x4) ->
    getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 2 = Z_to_bv 64 spv ->
    rdn USEGS m (Z_to_bv 64 spv) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 q)) ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x32c)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x580)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mlastx BA x a)
      /\ getr r 11 = Z_to_bv 64 (a + 20) /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 12 = Z_to_bv 64 (q * -20 + n)
      /\ lkeeps UKC regs r.
  Proof.
    intros regs [[[[x0 x1] x2] x3] x4] a n q spv (R14 & R6 & R17 & R16 & R15) R11 R10 R12 R2 Hld Ha Ha20.
    destruct (ulc1 regs x0 x1 x2 x3 x4 a R14 R6 R17 R16 R15 R11 R10 Ha Ha20) as (r1 & M1 & S13 & S17 & S16 & S15 & S11 & S10 & S28 & S29 & K1).
    destruct (ulc2 r1 _ x2 x3 x4 a S13 S17 S16 S15 S11 S10 S28 S29) as (r2 & M2 & T13 & T16 & T15 & T11 & T10 & T29 & K2).
    destruct (ulc3 r2 _ x3 x4 a T13 T16 T15 T11 T10 T29) as (r3 & M3 & U13 & U15 & U11 & U10 & K3).
    destruct (ulc4 r3 _ x4 a U13 U15 U11 U10 Ha Ha20) as (r4 & M4 & V13 & V11 & V10 & K4).
    assert (K14 : lkeeps UKC2 regs r4) by solve_kb.
    assert (V12 : getr r4 12 = Z_to_bv 64 n) by (rewrite (K14 12%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R12).
    assert (V2 : getr r4 2 = Z_to_bv 64 spv) by (rewrite (K14 2%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R2).
    destruct (ulc5 r4 _ a n q spv V13 V11 V10 V12 V2 Hld) as (r5 & M5 & W14 & W11 & W10 & W12 & K5).
    exists r5. split; [|split; [|split; [|split; [|split]]]].
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
      eapply msteps_trans; [exact M4 | exact M5].
    - rewrite W14, <- mlastxu_eq. reflexivity.
    - exact W11.
    - exact W10.
    - exact W12.
    - eapply lkeeps_trans; [apply UKC2_UKC; exact K14 | exact K5].
  Qed.
End CRCC.
End FXG.
