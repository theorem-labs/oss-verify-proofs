(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* TWIN at zlib's DEFAULT allocator words, V class (                                , a copy of pc-inflate                        ): from                         md5                                 ; global table                     (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_typeA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (4) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_typeA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 705a59cedd9b0cde97f86691398bb5be *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_TYPE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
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

Definition PC_TYPEDO_NB : Z := 0xa0168.
Definition PC_TYPEDO_J : Z := 0xa01b0.

Lemma typedoA_nb3 : forall X s c r Σ (q : iscrh) ms,
  ILOOPh RT X (mkW s c r) Σ PC_TYPEDO_NB q ms -> hhome X r q ->
  h11 q = wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB) -> h14 q = wz (il_As (ix_L X) + 12) -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> ir_bits r < 8 ->
  evt asegs (NBJq RT X Σ s c r 3 PC_TYPEDO_J
               (fun r1 q' => hhome X r1 q' /\ h26 q' = wz (il_NI (ix_L X) + ir_next r1) /\ h11 q' = wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB)
                             /\ h14 q' = wz (il_As (ix_L X) + 12) /\ h15 q' = wz (il_As (ix_L X)))) ms.
(* [A14 build a8p2] 1.4's TYPEDO loads a5 from frame slot 72 = As (                      ) and addresses the
   field at 140(a5); 1.3.1 loaded As + 124 from slot 184 and used 0(a5).  So x15 = As at TYPEDO_J. *)
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E11 E14 E26 XO HS HREGS HP MFB.
  destruct HL as (m & -> & HMEM & HA). hred. unfold hhome in HH. hred_in HH. cbn [h11 h14 h26] in E11, E14, E26. destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst.
  pose proof HMEM as ((j0 & j112 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *. unfold iin in IN.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r Z_infl_defs.ix_input ixP] in Pin, Pin1.
  pose proof (Rin (ir_next r)) as RBy.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (NXB : 0 <= ir_next r /\ ir_next r + ir_have r = arr_len (ix_input X)) by (rewrite Pin in Rnh; lia).
  ix_open XO. destruct HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  unfold PC_TYPEDO_NB, PC_TYPEDO_J.

  assert (PULL : forall (y12 y13 : word) m0, m0 = m -> 0 < ir_have r -> ir_bits r < 3 ->
    evt asegs (NBJq RT X Σ s c r 3 PC_TYPEDO_J
               (fun r1 q' => hhome X r1 q' /\ h26 q' = wz (il_NI (ix_L X) + ir_next r1) /\ h11 q' = wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB)
                             /\ h14 q' = wz (il_As (ix_L X) + 12) /\ h15 q' = wz (il_As (ix_L X))))
      (MS (mkR (wz (il_As (ix_L X) + 8)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 (wz (il_As (ix_L X) + 56)) (ix_sp X) (wz (ix_spb X)) (wz (ix_Fr X))
               (wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB)) y12 y13 (wz (il_As (ix_L X) + 12)) (wz (il_As (ix_L X))) x16 x17
               (wz (il_S (ix_L X))) (wz (ir_bits r)) (wz (ir_hold r)) (wz SHB)
               x22 x23 (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (wz (il_NI (ix_L X) + ir_next r)) (wz (ir_have r))
               (wz (il_As (ix_L X) + 28)) (wz (ir_left r)) (wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)) (wz (il_As (ix_L X) + 108)))
          F (wz 0xa0190) fc None m0 (seg_rom asegs))).
  { intros y12 y13 m0 -> HV HBt.
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    pose proof (u8ro_read asegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    assert (RH64 : 0 <= ir_hold r < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 RH)|]; apply Z.pow_le_mono_r; lia).
    zstep. clear RD. zstep. rewrite ?swrap32_small by lia. zstep. zstep. zstep. zstep. rewrite <- Pin. rewrite !pull_shift by lia. rewrite lor8_small by lia.
    zstep.
    apply evt_done. left. eexists (pullr c r), _. split; [| split].
    - rewrite NEEDBITS3_eq by lia. replace (ir_bits r <? 3) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (ir_have r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    - right. split; [reflexivity| lia].
    - split; [eapply ILOOPh_intro; try reflexivity; [eapply IMEM_regs; [exact HMEM| reflexivity..]| exact HA]|].
      hred. unfold hhome. hred. pullr_rw c r. repeat split; ireg. }
  zstep. zstep. br_cases K.
  -
    zstep.
    apply evt_done. left. eexists r, _. split; [| split].
    + rewrite NEEDBITS3_eq by lia. replace (ir_bits r <? 3) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    + left. split; [reflexivity| lia].
    + split; [eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]|]. hred. unfold hhome. hred. repeat split; reflexivity.
  - zstep. zstep. br_cases K2.
    +
      destruct (xo_nich _ XO) as (p & k & INp & Hp1 & Hp2 & _).
      pose proof (proj2 (af_acc_live RT AF Σ m p k HA ltac:(rewrite LV; exact INp))) as ACC.
      destruct (ACC (il_NI (ix_L X) + ir_next r - p) ltac:(rewrite Pin in Rnh; lia)) as (b & BY & SHOK).
      replace (p + (il_NI (ix_L X) + ir_next r - p)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
      assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
      unfold shad in BY.
      pose proof (u8ro_read asegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                    ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
      zstep. zstep. zstep. rewrite (sxb_small b) by lia. clear RD. zstep.
      destruct SHOK as [H0 | (H1 & H2)].
      * rewrite H0. if_true. apply (PULL _ _ m eq_refl ltac:(lia) ltac:(lia)).
      * ifF. zstep. zstep. zstep.
        replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
        (* [A14] 1.4 flips the partial-granule check:                        (taken = fine), 1.3.1 had
                                      (fall = fine) *)
        ifT_s. zstep. apply (PULL _ _ m eq_refl ltac:(lia) ltac:(lia)).
    +
      zstep. zstep. zstep. zstep. zstep. if_true.
      apply evt_done. right. exists r. split; [| split].
      * rewrite NEEDBITS3_eq by lia. replace (ir_bits r <? 3) with true by (symmetry; apply Z.ltb_lt; lia).
        replace (ir_have r =? 0) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity.
      * left. reflexivity.
      * eapply ILEAVE_intro; try reflexivity; [eapply IMEML_of_IMEM; [exact HMEM| reflexivity..]| exact HA].
Qed.
End A_TYPE.
