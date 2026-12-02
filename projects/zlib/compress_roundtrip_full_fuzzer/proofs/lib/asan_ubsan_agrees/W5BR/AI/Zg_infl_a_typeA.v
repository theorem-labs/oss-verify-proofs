(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                           md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                         md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_typeA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (4) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_typeA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_typeA.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb c37628ad2c0b0df7fa2d3d28af299de9 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_TYPE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation bsegs := RtImageB.rtb_psegs.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation wz := (Z_to_bv 64).

Section A_TYPE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma typeA_fall : forall X w Σ x10 x11 x12 x26 x29 ms, 0 <= ix_flush X <= 4 ->
  ILOOP RT X w Σ PC_TYPE x10 x11 x12 x26 x29 ms -> ix_ok X ->
  evt bsegs (ILOOP RT X w Σ PC_TYPEDO (wz (ix_flush X + -5)) (wz 2) x12 x26 x29) ms.
Proof.
  intros X [s c r] Σ x10 x11 x12 x26 x29 ms RF HL XO.
  iarm_open HL. ix_open XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  unfold PC_TYPE, PC_TYPEDO. zstep. zstep. zstep.
  if_cases K; zify_cond K; rewrite land_ones64_neg in K by lia; [clear K| exfalso; lia].
  apply evt_done. eapply ILOOP_intro; try reflexivity.
  - apply IMEM_intro; [exists j0, j8, j16, j232, j320, j544, j552; unfold iframe_cells, islots; cbv zeta; exact FRM| exact SAV| exact FAK| exact STK
                     | exact ZS| exact ST| exact ZSH| exact IN| exact OUT| exact MI| exact CPA| exact WM0].
  - exact HA.
Qed.

Definition PC_TYPEDO_NB : Z := 0xa1d70.
Definition PC_TYPEDO_J : Z := 0xa1dd4.
(* [B14 build b5zr1] g-residue             typedoA_nb3 re-walked at the 1.4 B registers (binfl14.dis        ..       ):
   TYPEDO leaves shadow(As + 12) in a1 (1.3.1 a2) and a0 = As + 12 (slot 336) live to the `sw a2,0(a0)` after J;
   NEEDBITS(3) reads next_in into s3 / a4 (1.3.1 a1 / a5), keeps a5 = As + 8, reloads a0 from slot 336 before J;
   the partial-granule check is `blt a3,a2,ok` (1.3.1 `bge a4,a3,report`). *)

Lemma typedoA_nb3 : forall X s c r Σ (q : iscrh) ms,
  ILOOPh RT X (mkW s c r) Σ PC_TYPEDO_NB q ms -> hhome X r q ->
  h11 q = wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB) -> h10 q = wz (il_As (ix_L X) + 12) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> ir_bits r < 8 ->
  evt bsegs (NBJk RT X Σ s c r 3 PC_TYPEDO_J
               (fun r1 q' => hhome X r1 q' /\ h19 q' = wz (il_NI (ix_L X) + ir_next r1) /\ h11 q' = wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB)
                             /\ h10 q' = wz (il_As (ix_L X) + 12))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HH E11 E10 XO HS HREGS HP MFB.
  destruct HL as (m & -> & HMEM & HA). hred. unfold hhome in HH. hred_in HH. cbn [h10 h11] in E10, E11. destruct HH as (E1 & E15 & E5 & E17 & E23). subst.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *. unfold iin in IN.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r Z_infl_defs.ix_input ixP] in Pin, Pin1.
  pose proof (Rin (ir_next r)) as RBy.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (NXB : 0 <= ir_next r /\ ir_next r + ir_have r = arr_len (ix_input X)) by (rewrite Pin in Rnh; lia).
  ix_open XO. destruct HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  unfold PC_TYPEDO_NB, PC_TYPEDO_J.

  assert (PULL : forall (y12 y13 : word) m0, m0 = m -> 0 < ir_have r -> ir_bits r < 3 ->
    evt bsegs (NBJk RT X Σ s c r 3 PC_TYPEDO_J
               (fun r1 q' => hhome X r1 q' /\ h19 q' = wz (il_NI (ix_L X) + ir_next r1) /\ h11 q' = wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB)
                             /\ h10 q' = wz (il_As (ix_L X) + 12)))
      (MS (mkR (wz (ix_Fr X)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (wz (ir_bits r)) x6 x7 (ix_sp X) (wz (ix_spb X)) (wz (ir_have r))
               (wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB)) y12 y13 (wz (il_NI (ix_L X) + ir_next r)) (wz (il_As (ix_L X) + 8)) x16 (wz (ir_have r))
               (wz (il_S (ix_L X))) (wz (il_NI (ix_L X) + ir_next r + 1)) x20 (wz SHB) x22 (wz (ir_hold r)) (wz (shad (ix_Fr X))) x25 x26 (wz (ix_Fr X)) x28 x29 x30 x31)
          F (wz 0xa1db0) (Fcsr0.fcv fc) None m0 (seg_rom bsegs))).
  { intros y12 y13 m0 -> HV HBt.
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    pose proof (u8ro_read bsegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    assert (RH64 : 0 <= ir_hold r < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 RH)|]; apply Z.pow_le_mono_r; lia).
    zstep. clear RD. zstep. zstep. rewrite lor8_small by lia. zstep. rewrite ?swrap32_small by lia. zstep. rewrite <- Pin. rewrite !pull_shift by lia.
    zstep. zstep. zstep.
    apply evt_done. left. eexists (pullr c r), _. split; [| split; [| split]].
    - rewrite NEEDBITS3_eq by lia. replace (ir_bits r <? 3) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (ir_have r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    - right. split; [reflexivity| lia].
    - eapply ILOOPk_intro; try reflexivity; [eapply IMEMK_regs; [apply IMEMK_of_IMEM; exact HMEM| reflexivity..]| exact HA].
    - hred. unfold hhome. hred. pullr_rw c r. repeat split; ireg. }
  zstep. zstep. br_cases K.
  -
    zstep.
    apply evt_done. left. eexists r, _. split; [| split; [| split]].
    + rewrite NEEDBITS3_eq by lia. replace (ir_bits r <? 3) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    + left. split; [reflexivity| lia].
    + eapply ILOOPk_intro; try reflexivity; [apply IMEMK_of_IMEM; exact HMEM| exact HA].
    + hred. unfold hhome. hred. repeat split; reflexivity.
  - zstep. br_cases K2.
    +
      assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
      zstep. zstep. zstep. zstep. br_true. zstep. zstep.
      destruct (xo_nich _ XO) as (p & k & INp & Hp1 & Hp2 & _).
      pose proof (proj2 (af_acc_live RT AF Σ m p k HA ltac:(rewrite LV; exact INp))) as ACC.
      destruct (ACC (il_NI (ix_L X) + ir_next r - p) ltac:(rewrite Pin in Rnh; lia)) as (b & BY & SHOK). clear ACC.
      replace (p + (il_NI (ix_L X) + ir_next r - p)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
      assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
      unfold shad in BY.
      pose proof (u8ro_read bsegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                    ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
      zstep. zstep. zstep. rewrite (sxb_small b) by lia. clear RD. zstep.
      destruct SHOK as [H0 | (H1 & H2)].
      * rewrite H0. if_true. apply (PULL _ _ m eq_refl ltac:(lia) ltac:(lia)).
      * ifF. zstep. zstep. zstep.
        replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
        ifT_s. zstep. apply (PULL _ _ m eq_refl ltac:(lia) ltac:(lia)).
    +
      zstep. zstep. zstep. zstep. zstep. zstep. if_true.
      apply evt_done. right. exists r. split; [| split].
      * rewrite NEEDBITS3_eq by lia. replace (ir_bits r <? 3) with true by (symmetry; apply Z.ltb_lt; lia).
        replace (ir_have r =? 0) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity.
      * left. reflexivity.
      * eapply ILEAVE_intro; try reflexivity; [eapply IMEML_of_IMEM; [exact HMEM| reflexivity..]| exact HA].
Qed.
End A_TYPE.
