(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* TWIN at zlib's DEFAULT allocator words, V class (                                , a copy of pc-inflate                        ): from                        md5                                 ; global table                     (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N6]                          NEW. inflate's BAD arm on the RT ASan image at the gzip header (Z_BAD: PATGz,
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_defsLA.arm_stmtzA) and at the header window 0 (O_BAD: PATG0, arm_stmt0A), both with post IPOSTJ:
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_termA.arm_BAD_okG's run (       , three steps and the leave). The leave keeps PATGz as it is, and PATG0
   across the return code (PATG0_regsA, W5N Zn_infl_a_head0.PATG0_regs). *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZChecksum.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zn_gzh_model.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_defsLA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_hbufA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_hdrJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_hcrcA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_commentA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_nameA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_extraA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzCrcA.CrcA_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzCrcA.CrcA_wrap.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zn_gzh_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= islia.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation wz := (Z_to_bv 64).
Local Notation pullr := RefInflateArmLib.pullr.
Import Z_infl_c_pure.
(** PATG0 across a register change that keeps put / out / left (W5N Zn_infl_a_head0.PATG0_regs, local) *)
Lemma PATG0_regsA : forall X s c r r1, Zg_infl_defs.PATG0 X (mkW s c r) ->
  ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_left r1 = ir_left r -> (is_mode s = HEAD -> Zg_infl_defs.HDR0 X (mkW s c r1)) ->
  Zg_infl_defs.PATG0 X (mkW s c r1).
Proof.
  intros X s c r r1 (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10) E22 E2 E3 HD.
  unfold Zg_infl_defs.PATG0. cbn [w_s w_c w_r] in *.
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [rewrite E22; exact P4|]. split; [rewrite E2, E3; exact P5|].
  split; [exact P6|]. split; [exact P7|]. split; [exact P8|].
  split. { destruct P9 as [(M & W & _)|B]; [left; split; [exact M| split; [exact W| exact (HD M)]]| right; exact B]. }
  unfold Z_infl_defs.OBYT in *. cbn [w_s w_c w_r] in *. rewrite E22, E2, E3. exact P10.
Qed.
Section A_BADZ.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** [N6] BAD at a gzip header (PATGz) and at the header window 0 (PATG0): OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_termA.arm_BAD_okG's run (       :
    3 steps and the leave), with the J-level post IPOSTJ (ILEAVE) and the invariant kept (PATG0 across the return code:
    W5N Zn_infl_a_head0.arm_BAD0_ok) *)
Lemma arm_BAD_okzA : forall flush, arm_stmtzA RT flush BAD PC_BAD arm_BAD.
Proof.
  intros flush X [s c r] Σ x11 x12 ms EF HL XO HS HW HT HP HM.
  change (arm_BAD (mkW s c r)) with (@ALeave unit (mkW s c (irset_ret r Z_DATA_ERROR))).
  iarm_open HL. ix_open XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  unfold PC_BAD. zstep. zstep. zstep. if_false.
  apply evt_done. split; [| cbn [wof]; right; right; exact HP].
  cbn [IPOSTJ]. eapply ILEAVE_intro; try reflexivity.
  - eapply (IMEML_of_IMEM X s c r); [| reflexivity..].
    apply IMEM_intro; [exists j0, j112, j512, j520; unfold iframe_cells, islots; cbv zeta; exact FRM| exact SAV| exact FAK| exact STK
                     | exact ZS| exact ST| exact ZSH| exact IN| exact OUT| exact MI| exact CPA| exact WM0].
  - exact HA.
Qed.

Lemma arm_BAD_ok0A : forall flush, arm_stmt0A RT flush BAD PC_BAD arm_BAD.
Proof.
  intros flush X [s c r] Σ x11 x12 ms EF HL XO HS HW HT HP HM.
  change (arm_BAD (mkW s c r)) with (@ALeave unit (mkW s c (irset_ret r Z_DATA_ERROR))).
  iarm_open HL. ix_open XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  unfold PC_BAD. zstep. zstep. zstep. if_false.
  apply evt_done. split.
  2:{ cbn [wof]. right; left. eapply PATG0_regsA; [exact HP| reflexivity| reflexivity| reflexivity|].
      intros M. exfalso. cbn [w_s] in HM. rewrite HM in M. unfold HEAD, BAD in M. lia. }
  cbn [IPOSTJ]. eapply ILEAVE_intro; try reflexivity.
  - eapply (IMEML_of_IMEM X s c r); [| reflexivity..].
    apply IMEM_intro; [exists j0, j112, j512, j520; unfold iframe_cells, islots; cbv zeta; exact FRM| exact SAV| exact FAK| exact STK
                     | exact ZS| exact ST| exact ZSH| exact IN| exact OUT| exact MI| exact CPA| exact WM0].
  - exact HA.
Qed.
End A_BADZ.
