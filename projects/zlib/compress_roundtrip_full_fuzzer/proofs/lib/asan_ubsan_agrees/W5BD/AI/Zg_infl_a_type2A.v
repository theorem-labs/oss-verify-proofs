(* W5BD clone (                       ): W5BR/AI/Zg_infl_a_type2A.v md5                                  with W5BR -> W5BD (whole identifiers) *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BD twin (       ,           ;           s1 (a)):                    RENAME from                            md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                          md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_type2A.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (6) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_type2A.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_type2A.v, source md5                                  *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_pure.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_tabA.   (* [F] unit-d: ma_close_imeml, the exact leave frame *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_typeA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.

Ltac tail9f108 XO :=
  zs; zs; zs; if_true;
  let XOS := fresh "XOS" in pose proof (xo_os _ XO) as XOS; unfold apart in XOS; ix_sepS XO; zs; clear XOS;
  repeat match goal with H : (_ \/ _) /\ (_ \/ _) /\ (_ \/ _) |- _ => clear H end;
  zs; zs; zs; zs.

Section A_TYPE2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma typedoA_core : forall flush X w Σ x10 x11 x12 x26 x29 ms,
  ix_flush X = flush -> 0 <= flush <= 6 ->   (* [F] unit-d             r9b's flush 0..6 *)
  ILOOP RT X w Σ PC_TYPEDO x10 x11 x12 x26 x29 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> PATG X w -> (is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO) ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_TYPEDO ivar_ref flush w) ms' /\ PATG X (wof (arm_TYPEDO ivar_ref flush w))) ms.
Proof.
  intros flush X [s c r] Σ x10 x11 x12 x26 x29 ms EF RF HL XO HS HW HP HM. cbn [w_s w_c w_r] in *.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB).
  assert (MFB : ir_bits r < 8).
  { destruct HM as [E|E]; rewrite E in HMF; unfold MF in HMF; cbn in HMF; destruct HMF as [_ H]; exact H. }
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)).
  { destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; destruct HM as [E'|E']; rewrite E' in E; discriminate E. }
  assert (RMODE : 0 <= is_mode s < 2^31) by (destruct HM as [E|E]; rewrite E; unfold TYPE, TYPEDO; lia).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (PL : is_last s = 0 \/ is_last s = 1) by (destruct Pisr as [[H|H] _]; [left|right]; exact H).
  pose proof HS as (LV & FRS & SP0).
  pose proof (xo_state _ XO) as XAs0.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs0)))). clear XAs0.
  destruct (Z.eq_dec (is_last s) 0) as [L0|L1].
  2:{
      rewrite (arm_TYPEDO_last flush s c r L1).
      assert (L1' : is_last s = 1) by (destruct PL; [contradiction| assumption]).
      apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
      clear HCORE HMF HWF HWB Pfl Pgz RH Rin PHW HM PL HREGS.
      iarm_open HL. fold (iin m X) in IN. ix_openk XO.
      assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
      pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
      pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
      pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
      assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
      { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
      unfold ix_Wf in MU, AM.
      destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
      rewrite L1' in GA.
      zhide. unfold PC_TYPEDO.

      zs. zs. zs. zs. zs. if_true. zs. zs. if_false.
      zs. zs. zs. if_true. zs. zs. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
      zs.
      rewrite (land63_small (Z.land (ir_bits r) 7)) by (pose proof (land7_le (ir_bits r) ltac:(lia)); lia).
      rewrite land_m8_u64 by lia. pose proof (land7_le (ir_bits r) ltac:(lia)) as L7.
      apply evt_done. split.
      - cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; unfold iset_mode, irset_bits, irset_hold; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        ma_close_imem RT AF m c.
      - cbn [wof]. unfold hide in Pisr. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold CHECK, FLAGS, HCRC; cbn; lia| reflexivity..| | bk_keep].
        destruct Pisr as [_ H2]; split; [ired; lia| exact H2]. }

  eapply evt_cut.
  { destruct HL as (x6 & x7 & x13 & x14 & x16 & x19 & x20 & x25 & x22 & x28 & x30 & x31 & F & fc & m & -> & HMEM & HA).
    pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & _ & _ & _ & [_ ST] & _).
    unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in FRM, ST.
    destruct ST as [GA _ _ _ _ _ _ _]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite L0 in GA.
    ix_openk XO.
    assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
    zhide. unfold PC_TYPEDO.
    zs. zs. zs. zs. zs. if_true. zs. zs. if_true.
    with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
      lazymatch goal with |- evt _ _ (MS _ ?F _ (Fcsr0.fcv ?fc) _ _ _) =>
      eapply (typedoA_nb3 RT AF X s c r Σ (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc));
      [eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold hhome; cbn [h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h19 h20 h26 h25 h23 h22 h28 h29 h30 h31 w_r]; repeat split; reflexivity
      | reflexivity| reflexivity| exact XO| exact HS| exact HREGS| exact HP| exact MFB] end). }                                   
  intros ms1 [(r1 & q1 & EN & HR1 & HJ & (HH & E19 & E11 & E10))|(r1 & EN & HR1 & HLV)].
  2:{ rewrite (arm_TYPEDO_leave flush s c r _ L0 EN). apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct HR1 as [->| ->]; [exact HP| eapply PATG_regs; [exact HP| reflexivity..]]. }
  pose proof (Rin (ir_next r)) as RBy.
  assert (RH1 : 0 <= ir_hold r1 < 2 ^ ir_bits r1).
  { destruct HR1 as [[-> _]|(-> & H1 & H2)]; [exact RH|].
    pullr_rw c r. exact (pull_hold_range (arr_get (ic_input c) (ir_next r)) (ir_bits r) (ir_hold r) RBy ltac:(lia) RH). }
  destruct (nbG_r1_factsJ c r r1 3 HREGS ltac:(rewrite Pin; exact Pin1) ltac:(lia) HR1) as (EI & EO & ER & EP & EL & RB1 & RH164 & RHV1 & RN1).
  rewrite (arm_TYPEDO_run flush s c r s c r1 L0 EN ltac:(lia) RH1). unfold typedo_B. cbn [w_s w_c w_r].
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  assert (Rv : 0 <= ir_hold r1 mod 2 ^ 1 < 2) by (apply Z.mod_pos_bound; lia).
  assert (Rt : 0 <= (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 < 4) by (apply Z.mod_pos_bound; lia).
  assert (HISR' : forall v M, 0 <= v < 2 -> ISR (iset_mode (iset_last s v) M)) by (intros v M Hv; destruct Pisr as [_ H2]; split; [ired; lia| exact H2]).
  assert (HISRf : forall v, 0 <= v < 2 -> ISR (iset_mode (fixedtables (iset_last s v)) LEN_)) by (intros v Hv; destruct Pisr as [_ H2]; split; [cbn; lia| exact H2]).
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear RH HCORE HMF HWF HWB Rin Pfl PL HR1 HM EN RBy HREGS Pisr Pgz PHW MFB.

  destruct q1 as [y1 y5 x6 x7 y10 y11 y12 x13 x14 y15 x16 y17 y19 x20 x22 y23 x25 y26 x28 y29 x30 x31 F fc].   (* [B14] by the 1.4 field order *)
  unfold hhome in HH. cbn [h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h19 h20 h26 h25 h23 h22 h28 h29 h30 h31] in *.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst y1 y15 y5 y17 y23 y19 y11 y10.
  assert (HJ' : ILOOPk RT X (mkW s c r1) Σ PC_TYPEDO_J (mkSH (wz (ix_Fr X)) (wz (ir_bits r1)) x6 x7 (wz (il_As (ix_L X) + 12)) (wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB)) y12 x13 x14
                       (wz (il_As (ix_L X) + 8)) x16 (wz (ir_have r1)) (wz (il_NI (ix_L X) + ir_next r1)) x20 x22 (wz (ir_hold r1)) x25 y26 x28 y29 x30 x31 F fc) ms1) by exact HJ. clear HJ.
  iarm_openk HJ'. hred.
  remember (ir_hold r1 mod 2 ^ 1) as v eqn:Ev. remember ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2) as t eqn:Et.
  fold (iin m X) in IN. ix_openk XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r1) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite L0 in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_TYPEDO_J.

  (* [B14        ] 1.4 (       ..       ): lb, beq, andi, slli, srli, li 1, sw, blt. 1.3.1 had one more instruction
     (       , GONE in               ) between `li 1` and the `sw`, so one step fewer here. *)
  zs. zs. if_true. zs. zs. zs. rewrite land1_mod, type_bits by lia. rewrite <- Ev, <- Et. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs. br_cases K1; rewrite ?signed_wz in K1 by lia.
  -
    zs. zs. br_cases K2.
    +
      assert (T3 : t = 3) by lia.
      replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia). replace (t =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (t =? 2) with false by (symmetry; apply Z.eqb_neq; lia).
      (* [B14        ] 1.4                             (1.3.1         beq +         jal): taken is t = 3, and it
         lands on the BAD path directly, so no jal step;        .. is 1.3.1's        .. one to one *)
      zs. zs. zs. zs. zs. if_true. zs. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
      zs. zs.
      tail9f108 XO.
      rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia. rewrite ?swrap32_small by lia.
      apply evt_done. split.
      * cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; unfold r_drop3; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        ma_close_imem RT AF m c.
      * cbn [wof]. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity..| apply HISR'; lia| bk_keep].
    +
      assert (T2 : t = 2) by lia.
      replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia). replace (t =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (t =? 2) with true by (symmetry; apply Z.eqb_eq; lia).
      zs. zs. zs.
      tail9f108 XO.
      rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia. rewrite ?swrap32_small by lia.
      apply evt_done. split.
      * cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; unfold r_drop3, fixedtables; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        unfold fixedtables. ma_close_imem RT AF m c.
      * cbn [wof]. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold TABLE, FLAGS, HCRC; cbn; lia| reflexivity..| apply HISR'; lia| bk_keep].
  - zs. br_cases K2.
    +
      assert (T1 : t = 1) by lia.
      replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia). replace (t =? 1) with true by (symmetry; apply Z.eqb_eq; lia).
      (* [B14                          ] 1.4 B: the fixed tables come from a CALL (                      ), walked inline
         as in my ASan 1.4 port (W5AR/AI/Zg_infl_a_type2A.v l.313): mv s6,t0; mv s4,a7; ld a0,360(s1) (the state); jal;
         add sp,-16; sd ra,8(sp) (below spb: the footprint gains the callee's frame (ix_lo X, spb)); UBSan's null and
         alignment checks of the state (B only); the shadow base through GOT         (client_consts); four checked stores,
         lencode := lenfix         (+120), lenbits := 9 (+136), distcode := distfix         (+128), distbits := 5 (+140);
         ld ra; add sp,16; ret. Back at        : mode's shadow (slot 504), mode := LEN_ (slot 488's 16209 - 10, through
         slot 480), ra := Fr (slot 408), the flush reload (slot 368) and the Z_TREES test (bne a0,a1 = 6 at        ):
         flush 6 leaves by         (DROPBITS 3, ld s10,264 (retw),          , the path to PC_LEAVE        ), else
                 (DROPBITS 3, j the loop head        ) *)
      pose proof (xo_state _ XO) as (XA0 & XA16 & XA2 & _).
      assert (RAs : 0 < il_As (ix_L X) < 2^64) by (unfold STACK_WIN in *; lia).
      lazymatch type of MU with munch ?W ?ma ?mb =>
        assert (MUk : munch ((ix_lo X, ix_spb X) :: W) ma mb)
          by (apply (munch_weaken W); [intros x O; cbn [outside] in O; exact (proj2 O)| exact MU]);
        assert (AMk : forall m', munch ((ix_lo X, ix_spb X) :: W) m m' -> wmono bsegs m m' -> ART RT Σ m')
          by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' ((ix_lo X, ix_spb X) :: W) (ix_lo X) HA);
              [rewrite SP0; lia| exact MU'| exact WM'
              | apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia| exact (wclient_WfS RT X Σ XO HS)]])
      end.
      clear MU AM. rename MUk into MU. rename AMk into AM.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO.
      lazymatch goal with STq : stk bsegs ?mq (ix_lo X) (ix_spb X) |- _ =>
        destruct (stk_carve bsegs mq (ix_lo X) (ix_spb X) 16 STq ltac:(lia)) as [_ (jcf & CF)] end.
      replace (ix_spb X - Z.of_nat 16) with (ix_spb X + -16) in CF by lia.
      zs. zs. zs. zs. zs. zs.         (* mv s6,t0; mv s4,a7; ld a0,360(s1);            ; add sp,-16; sd ra,8(sp) *)
      zs. ifF.                        (* beqz a0: UBSan's null check of the state, not taken *)
      zs. al8 (il_As (ix_L X)). zs. ifF.   (* andi a1,a0,7; bnez a1: UBSan's alignment check, not taken *)
      (* [B14         p15] RAs matches ma_close_common's `XAs : 0 < il_As _ /\ _` pattern before XAs does, and the
         isaved / ifake lia then lacks As + 7176 <= lo: clear my four facts once the checks are past *)
      clear RAs XA0 XA16 XA2.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        pose proof (af_client_consts RT AF Σ mc (AM mc MU WM)) as (CC1 & CC2 & _ & _) end.
      unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in CC1, CC2.
      zs. zs. zs.                     (* auipc a1; ld a1,1240(a1) (GOT        ); ld a2,0(a1) (the shadow base) *)
      clear CC1 CC2.
      zs. zs. zs. zs. zs. if_false.   (* addi a1,a0,120; srli; add; lbu: shad(lencode); bnez *)
      zs. zs. zs. zs.                 (* auipc a3; addi a1,a0,136; addi a3,-184; sd a3,120(a0): lencode := lenfix *)
      zs. zs. zs. zs. if_false.       (* srli; add; lb: shad(lenbits); bnez *)
      zs. zs. zs.                     (* li a3,9; addi a1,a0,128; sw a3,136(a0): lenbits := 9 *)
      zs. zs. zs. zs. if_false.       (* srli; add; lbu: shad(distcode); bnez *)
      zs. zs. zs.                     (* auipc a1; addi a1,-1780; sd a1,128(a0): distcode := distfix *)
      zs. zs. zs. zs. zs. if_false.   (* addi a0,a0,140; srli; add; lb: shad(distbits); bnez *)
      zs. zs.                         (* li a1,5; sw a1,0(a0): distbits := 5 *)
      zs. zs. zs.                     (* ld ra,8(sp); addi sp,16; ret (to        ) *)
      try clear CF jcf.
      zs. zs. zs. if_true.            (* ld a0,504(s1); lb a0,0(a0): mode's shadow; beqz *)
      zs. zs. zs. zs. zs.             (* ld a0,488(s1); addi a0,-10 (LEN_); li a1,6; ld a5,480(s1); sw a0,0(a5) *)
      clear XOS XSEP.
      zs. zs. rewrite ?EF. zs. zs.    (* ld ra,408(s1) (Fr); ld a0,368(s1) (flush); mv a7,s4; mv t0,s6 *)
      zs.                             (* bne a0,a1 (a1 = 6) *)
      destruct (Z.eq_dec flush 6) as [E6|N6].
      { replace (flush =? Z_TREES) with true by (symmetry; apply Z.eqb_eq; unfold Z_TREES; lia).
        ifF.
        zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.
        (*          ; srli s7,3; addi t0,-3; sd s3,536(s1); ld s10,264(s1);          ; ld a0,416(s1); lbu; beqz *)
        rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia. rewrite ?swrap32_small by lia.
        apply evt_done. split.
        * cbn [IPOST]. eapply ILEAVE_intro; unfold r_drop3, fixedtables; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
          unfold fixedtables. ma_close_imeml RT AF m c.
        * cbn [wof]. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold LEN_, FLAGS, HCRC; cbn; lia| reflexivity..| apply HISRf; lia| bk_keep]. }
      replace (flush =? Z_TREES) with false by (symmetry; apply Z.eqb_neq; unfold Z_TREES; lia).
      ifT.
      zs. zs. zs. zs.                 (*                                                           *)
      rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia. rewrite ?swrap32_small by lia.
      apply evt_done. split.
      * cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; unfold r_drop3, fixedtables; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        unfold fixedtables. ma_close_imem RT AF m c.
      * cbn [wof]. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold LEN_, FLAGS, HCRC; cbn; lia| reflexivity..| apply HISRf; lia| bk_keep].
    +
      assert (T0 : t = 0) by lia.
      replace (t =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      zs. zs. zs.
      tail9f108 XO.
      rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia. rewrite ?swrap32_small by lia.
      apply evt_done. split.
      * cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; unfold r_drop3, fixedtables; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        unfold fixedtables. ma_close_imem RT AF m c.
      * cbn [wof]. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold STORED, FLAGS, HCRC; cbn; lia| reflexivity..| apply HISR'; lia| bk_keep].
Qed.

Lemma arm_TYPEDO_okG : forall flush, 0 <= flush <= 6 -> arm_stmtg RT flush TYPEDO PC_TYPEDO (arm_TYPEDO ivar_ref flush).   (* [F] *)
Proof. intros flush RF X w Σ x11 x12 ms EF HL XO HS HW _ HP HM. exact (typedoA_core flush X w Σ _ x11 x12 _ _ ms EF RF HL XO HS HW HP (or_intror HM)). Qed.

(** [F] unit-d            (r9b's typeA_leave on RT-both): at Z_BLOCK / Z_TREES the TYPE arm leaves at once. 192(s1)
    holds flush - 5, so `bgeu a0, a1 (= 2)` at         falls through to           (ld s6, 272(s1);          ), then
           ..        to PC_LEAVE        . No store, so the leave frame is the loop's own. *)
Lemma typeA_leave : forall flush X w Σ x10 x11 x12 x26 x29 ms,
  ix_flush X = flush -> 5 <= flush <= 6 ->
  ILOOP RT X w Σ PC_TYPE x10 x11 x12 x26 x29 ms -> ix_ok X -> IΣ RT X Σ -> PATG X w ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_TYPE ivar_ref flush w) ms' /\ PATG X (wof (arm_TYPE ivar_ref flush w))) ms.
Proof.
  intros flush X [s c r] Σ x10 x11 x12 x26 x29 ms EF RF HL XO HS HP.
  assert (EA : arm_TYPE ivar_ref flush (mkW s c r) = ALeave (mkW s c r)).
  { unfold arm_TYPE. cbn [iv_flush_exits ivar_ref andb].
    destruct (Z.eq_dec flush 5) as [E5|N5].
    - replace (flush =? Z_BLOCK) with true by (symmetry; apply Z.eqb_eq; unfold Z_BLOCK; lia). reflexivity.
    - replace (flush =? Z_BLOCK) with false by (symmetry; apply Z.eqb_neq; unfold Z_BLOCK; lia).
      replace (flush =? Z_TREES) with true by (symmetry; apply Z.eqb_eq; unfold Z_TREES; lia). reflexivity. }
  rewrite EA. cbn [IPOST wof].
  iarm_open HL. ix_open XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  unfold PC_TYPE. zstep. zstep. zstep.
  if_cases K; zify_cond K; rewrite ?land_ones64 in K by lia; [exfalso; lia| clear K].
  zstep. zstep. zstep. zstep. zstep. zstep. if_true.
  apply evt_done. split; [| exact HP].
  eapply ILEAVE_intro; try reflexivity; [| exact HA].
  eapply IMEML_of_IMEM; [| reflexivity ..].
  apply IMEM_intro; [exists j0, j8, j16, j232, j320, j544, j552; unfold iframe_cells, islots; cbv zeta; exact FRM| exact SAV| exact FAK| exact STK
                    | exact ZS| exact ST| exact ZSH| exact IN| exact OUT| exact MI| exact CPA| exact WM0].
Qed.

Lemma typeA_core : forall flush X w Σ x10 x11 x12 x26 x29 ms,
  ix_flush X = flush -> 0 <= flush <= 6 ->   (* [F] *)
  ILOOP RT X w Σ PC_TYPE x10 x11 x12 x26 x29 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> PATG X w -> is_mode (w_s w) = TYPE ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_TYPE ivar_ref flush w) ms' /\ PATG X (wof (arm_TYPE ivar_ref flush w))) ms.
Proof.
  intros flush X w Σ x10 x11 x12 x26 x29 ms EF RF6 HL XO HS HW HP HM.
  (* [F] flush 5 / 6 leave at once (typeA_leave) *)
  destruct (Z_le_gt_dec flush 4) as [RF4|R5]; [| exact (typeA_leave flush X w Σ x10 x11 x12 x26 x29 ms EF ltac:(lia) HL XO HS HP)].
  assert (RF : 0 <= flush <= 4) by lia.
  assert (EA : arm_TYPE ivar_ref flush w = arm_TYPEDO ivar_ref flush w).
  { unfold arm_TYPE. cbn [iv_flush_exits ivar_ref andb].
    replace (flush =? Z_BLOCK) with false by (symmetry; apply Z.eqb_neq; unfold Z_BLOCK; lia).
    replace (flush =? Z_TREES) with false by (symmetry; apply Z.eqb_neq; unfold Z_TREES; lia). reflexivity. }
  rewrite EA.
  eapply (evt_cut bsegs (ILOOP RT X w Σ PC_TYPEDO (wz (ix_flush X + -5)) (wz 2) x12 x26 x29)).
  2:{ intros ms1 H1. exact (typedoA_core flush X w Σ _ _ _ _ _ ms1 EF RF6 H1 XO HS HW HP (or_introl HM)). }
  rewrite <- EF in RF. exact (typeA_fall RT X w Σ x10 x11 x12 x26 x29 ms RF HL XO).
Qed.

Lemma arm_TYPE_okG : forall flush, 0 <= flush <= 6 -> arm_stmtg RT flush TYPE PC_TYPE (arm_TYPE ivar_ref flush).   (* [F] *)
Proof. intros flush RF X w Σ x11 x12 ms EF HL XO HS HW _ HP HM. exact (typeA_core flush X w Σ _ x11 x12 _ _ ms EF RF HL XO HS HW HP HM). Qed.
End A_TYPE2.
