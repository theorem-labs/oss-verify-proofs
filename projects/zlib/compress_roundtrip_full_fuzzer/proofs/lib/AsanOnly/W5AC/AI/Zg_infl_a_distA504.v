(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [K504]                     the W5AR tree twin of                              md5                                  (AgentSubmission.W5AD. -> .W5AR., 24 times; by                     ). *)
(* [K504]                    (          s3, option A): the DELTA K504 sibling of Zg_infl_a_distA.v md5                                 , by                          only distG_fin / distG_core, each +504, in the K504 vocabulary; everything else comes from Zg_infl_a_distA itself. *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_distA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (8) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_distA.v, source md5
  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_a_dist.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_c_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateOkb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_MATCH1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DISTEXT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InffastMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_tabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_distextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_dist1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_distA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_distextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_dist1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_distA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_hdrJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_iface504A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_k504A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_dist1A504.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_distA504.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_dist1A504.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_distextA504.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.
Local Notation pullr := RefInflateArmLib.pullr.
Import Zg_infl_c_kit.

Section A_DIST2G.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MATCH_CORE : match_coreK504 RT.
Let DISTEXT_CORE : distext_coreG504 RT := distextG_core504 RT AF MATCH_CORE.

Lemma distG_fin504 : forall X s sb c r rt here Σ q ms,
  ILOOPk504 RT X (mkW sb c r) Σ PC_DIST_T q ms -> dist_QT X here rt r q -> ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> ATY s -> PATG X (mkW s c r) -> is_mode s = DIST ->
  is_window_blk sb = is_window_blk s -> (forall B, iset_back sb B = iset_back s B) ->
  ir_in rt = ir_in r -> ir_out rt = ir_out r -> ir_ret rt = ir_ret r -> ir_put rt = ir_put r -> ir_left rt = ir_left r ->
  code_bits here <= ir_bits rt <= 63 -> 0 <= ir_hold rt < 2^64 -> 0 <= ir_have rt < 2^32 -> 0 <= ir_next rt ->
  dist_next (mkW s c r) = dist_tailnext s c here rt sb ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (dist_tail c here rt sb) ms' /\ PATG X (wof (dist_tail c here rt sb))) ms.
Proof.
  intros X s sb c r rt here Σ q ms HL HQ XO HS HW HT HP HM EWB ESBB EI EO ER EP EL RB RH RHV RNX HN.
  pose proof HW as (_ & HREGS & _). cbn [w_s w_c w_r] in HREGS. destruct HREGS as (_ & _ & _ & Rp & Rl & Rpl & _).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  eapply evt_cut; [exact (distA_tail504 (ALLOC := ALLOC) RT AF X sb c r rt here Σ q ms HL HQ XO HS ltac:(rewrite EWB;
    exact Pwin) ltac:(intros _; pose proof (f_equal is_wbits (ESBB 0)) as EB; cbn in EB; rewrite EB; exact Pwb) EI EO ER
    EP EL RB RH RHV RNX ltac:(lia))|].   (* [N4a] *)
  intros ms1 H1. unfold dist_tail. unfold dist_tailnext, dt_s in HN. cbv zeta. unfold addback. unfold dt_bad, dt_ok in H1. rewrite !ESBB in H1 |- *.
  destruct (negb (Z.land (code_op here) 64 =? 0)).
  - apply evt_done. split; [exact H1|]. cbn [wof].
    eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| exact EP| reflexivity| exact EO| exact EL| reflexivity|]. exact Pisr.
  - destruct H1 as (q' & H1 & HE).
    destruct (dist_next_WINV _ _ HW HM HN) as [HW3 HM3].
    refine (DISTEXT_CORE X _ Σ q' ms1 H1 HE XO HS HW3 _ _ HM3).
    + cbn [w_s]. apply (ATY_same s); [exact HT| reflexivity..].
    + eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold DISTEXT, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| exact EP| reflexivity| exact EO| exact EL| reflexivity|]. exact Pisr.
Qed.

Lemma distG_core504 : dist_coreK504 RT.
Proof.
  intros X [s c r] Σ q ms HL HH E26 XO HS HW HT HP HM. cbn [w_s w_r] in HM, HH, E26, HT.
  pose proof (WINV_dist_okb _ HW HM) as OKB. unfold dist_okb in OKB. cbn [w_s w_c w_r] in OKB.
  pose proof HW as (HCORE & HREGS & HMF & _). cbn [w_s w_c w_r] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & [_ TD] & _).
  pose proof (Z_infl_a_dist.cpok_ofs_ok _ _ _ _ TD) as CPO.
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & _).
  pose proof HREGS as (Rn0 & Rh0 & Rnh0 & _ & _ & _ & [RB0 RH0] & Rin & _).
  destruct (decode_okb_lvl1 _ _ _ _ _ _ OKB) as [RN D1].
  destruct (dchk 8 c (dec_idx1 (is_distbits s)) code_bits (ctab_size (is_distcode s)) (code_at s (is_distcode s)) r) as [rf1|] eqn:HD1; [clear D1| contradiction].
  rewrite arm_DIST_eq. change (DECODE1 (is_distcode s) (is_distbits s)) with (DECODE_k 8 (is_distcode s) (dec_idx1 (is_distbits s)) code_bits).
  eapply evt_cut; [exact (distG_lvl1504 RT AF X s c r rf1 Σ q ms HL HH E26 XO HS HREGS HP RN CPO HD1)|].
  intros ms1 [(r1 & q1 & ED1 & -> & KB1 & RI1 & HREGS1 & HPL1 & HJ1 & HQ1)|(r1 & ED1 & HPL1 & HLV)].
  2:{ rewrite ED1. apply evt_done. split; [exact HLV|]. cbn [wof]. eapply PATG_pulledA; [exact HP| exact HPL1]. }
  rewrite ED1.
  destruct (decG_r1_facts c r r1 HREGS1 HPL1) as ((RNX1 & RHV1 & RNH1 & RB1 & RHB1) & EI1 & EO1 & ER1 & EP1 & EL1).
  assert (HN0 : dist_next (mkW s c r) =
                if dist_two (code_op (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)))) then
                  match DECODE_k 8 (is_distcode s) (dec_idx2 (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1))))
                                 (dec_need2 (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)))) (mkW s c r1) with
                  | ARun here (mkW _ _ r2) => dist_tailnext s c here (ddrop r2 (code_bits (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)))))
                                                (addback s (code_bits (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)))))
                  | _ => None
                  end
                else dist_tailnext s c (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1))) r1 s).
  { unfold dist_next. cbn [w_s w_c w_r]. change (DECODE1 (is_distcode s) (is_distbits s)) with (DECODE_k 8 (is_distcode s) (dec_idx1 (is_distbits s)) code_bits).
    rewrite ED1. reflexivity. }
  set (last := code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1))) in *.
  pose proof (code_bits_range last) as RLB.
  pose proof (Zg_infl_defs.REGS_hold64 c r1 HREGS1) as RH1.
  change (Z.land (code_op last) 240 =? 0) with (dist_two (code_op last)).
  change (DECODE2 (is_distcode s) last) with (DECODE_k 8 (is_distcode s) (dec_idx2 last) (dec_need2 last)).
  destruct (dist_two (code_op last)) eqn:TWO.
  -
    destruct (decode_okb_lvl2 _ _ _ _ _ _ r1 OKB HD1 KB1 TWO) as [K31 D2]. fold last in K31, D2.
    destruct (dchk 8 c (dec_idx2 last) (dec_need2 last) (ctab_size (is_distcode s)) (code_at s (is_distcode s)) r1) as [rf2|] eqn:HD2; [clear D2| contradiction].
    eapply evt_cut; [exact (distG_lvl2504 RT AF X s c r r1 rf2 Σ q1 ms1 HJ1 HQ1 XO HS HP HREGS1 EI1 EO1 EP1 EL1 ER1 RI1 CPO last eq_refl TWO KB1 K31 HD2)|].
    intros ms2 [(r2 & q2 & ED2 & -> & KB2 & RI2 & HREGS2 & HPL2 & HJ2 & HQ2)|(r2 & ED2 & HPL2 & HLV)].
    2:{ rewrite ED2. apply evt_done. split; [exact HLV|]. cbn [wof].
        eapply PATG_pulledA; [exact HP| exact (pulled_trans r r1 r2 (proj1 RB0) HPL1 HPL2)]. }
    rewrite ED2. rewrite ED2 in HN0.
    destruct (decG_r1_facts c r1 r2 HREGS2 HPL2) as ((RNX2 & RHV2 & RNH2 & RB2 & RHB2) & EI2 & EO2 & ER2 & EP2 & EL2).
    pose proof (Zg_infl_defs.REGS_hold64 c r2 HREGS2) as RH2.
    set (e2 := code_at s (is_distcode s) (dec_idx2 last (ir_hold r2))) in *. pose proof (code_bits_range e2) as RHB.
    assert (KB2' : code_bits last + code_bits e2 <= ir_bits r2) by (unfold dec_need2 in KB2; rewrite wrap32_id in KB2 by lia; exact KB2).
    assert (HJ2' : ILOOPk504 RT X (mkW s c r) Σ PC_DIST_J2 q2 ms2) by (eapply ILOOPk504_regs; [exact HJ2| congruence..]).
    eapply evt_cut; [exact (distG_j2504 (ALLOC := ALLOC) RT AF X s c r r1 r2 last Σ q2 ms2 HJ2' HQ2 XO HS HP RI2 CPO
      ltac:(lia) ltac:(lia) RH2 (put_rangeG X (mkW s c r) HW HP))|].
    intros ms3 (q3 & HJ3 & HQ3). fold e2 in HQ3.
    destruct (Z_infl_a_dist.ddrop_facts' r2 (code_bits last) ltac:(lia) ltac:(lia) RH2) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    refine (distG_fin504 X s (addback s (code_bits last)) c r (ddrop r2 (code_bits last)) e2 Σ q3 ms3 HJ3 HQ3 XO HS HW HT HP HM eq_refl _ _ _ _ _ _ _ F7 _ _ HN0);
      try (intros; reflexivity); try congruence; try lia.
  -
    assert (HJ1' : ILOOPk504 RT X (mkW s c r) Σ PC_DIST_J1 q1 ms1) by (eapply ILOOPk504_regs; [exact HJ1| congruence..]).
    eapply evt_cut; [exact (distA_direct504 RT AF X s c r r1 Σ q1 ms1 HJ1' HQ1 XO HS RI1 CPO TWO)|].
    intros ms3 (q3 & HJ3 & HQ3). fold last in HQ3.
    refine (distG_fin504 X s s c r r1 last Σ q3 ms3 HJ3 HQ3 XO HS HW HT HP HM eq_refl (fun B => eq_refl) EI1 EO1 ER1 EP1 EL1 _ RH1 _ _ HN0); lia.
Qed.
End A_DIST2G.
