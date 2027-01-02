(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_lenb.v, SHA-256
   4fb979ec3281a125e74d7edca886117320dad763c4e82583ce3b934d480776cd and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_distb.v, SHA-256
   76b121ef4cf88a920cb98b2c518539bbe44a0a75b05564b1ba44ce64fe1c277d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_err.v, SHA-256
   5853e514ee83ade235f719ea746b628a4a060c41a4c57022f9e0a4e370308b8f and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_lit.v, SHA-256
   b355320ab7ea7167bf998dd04875ce27c2b2842d7025b1c473ff95b4da85bd98; 4 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_lenbAnd3More.v, SHA-256
   b0eb9ef05644034ed85c721d30a2fa95adbfa72a0399be7c9c186621f5d0472a; 3 modules of that file joined in this one; loads
   and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/If_lenbAnd2More.v, SHA-256
   6c576347faa51ed6c7f254c0ff4d5c4177d6ed1eed7ec12c446d546665ebfddc; with the module paths and addresses of this target.
   *)
(* 3 modules, each named after the file that it was; other files name them If_lenbAnd2More.<module>: IfB_lenb,
   IfB_distb, IfB_lit. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  MachineStepsAndNumberGoals LiaTuning ZifyLit Tac MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More U2AKit ItAKit IfAStore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  InfBTables IfBTac IfB_baseAndIfB_wdefs IfBKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module IfB_lenb.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import BImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv InflateInvTabAndInflateInv.InflateInvTab.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import ItAKit U2AArrAnd3More.IfAPure IfAStore.
Import U2BObj InfBTables IfBTac IfB_baseAndIfB_wdefs.IfB_base IfBKit.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= first [ acc_hint_sh | acc_hint_var ].

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Notation ST := (fms SP Zs S D n OB osz la da gp tp FR fc).
  Notation INV m fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m sd id ni ai no ao msg mode hw bw fo).
  Definition lst (x5 x6 x7 x10 x11 x14 x24 x28 x29 x30 : word) (len ci co hold bits pc : Z) (m : amem) : machine_state :=
    gms SP Zs S D n OB osz la da gp tp FR fc x5 x6 x7 x10 x11 x14 (Z_to_bv 64 len) x24 x28 x29 x30 ci co hold bits pc m.

  Definition refill_post (m : amem) (len ci co hold bits : Z) : machine_state -> Prop :=
    fun ms' => exists (x5 x6 x7 x10 x11 x14 x24 x28 x29 x30 : word) (hold' : Z),
      ms' = lst x5 x6 x7 x10 x11 x14 x24 x28 x29 x30 len (ci + 2) co hold' (bits + 16) 0x98404 m
      /\ 0 <= hold' < 2 ^ (bits + 16).

  Lemma if_refill2 : forall (m : amem) (fo : Z -> Z) (x5 x6 x7 x10 x11 x14 x24 x28 x29 x30 : word) (len ci co hold bits : Z),
    INV m fo ->
    0 <= ci -> ci + 2 <= n -> 0 <= bits <= 14 -> 0 <= hold < 2 ^ bits ->
    evtF bsegs RNG (refill_post m len ci co hold bits) (lst x5 x6 x7 x10 x11 x14 x24 x28 x29 x30 len ci co hold bits 0x983b4 m).
  Proof using All.
    intros until bits. intros INV0 CI0 CIN BITS HOLD.
    open_fctx CX. open_finv INV0. unfold lst, gms, xms, refill_post.
    clear ZSD ZOD SOD WSZ WNX WIN TOKL TOKD SANE FWR WH WN BO0 LB DB OSZ Z0 ZL S0 SL OB0 OBL
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHO DJO ROB RSOB FRM STRM SSC OUT FOR.
    pose proof (pow2_40 bits ltac:(lia)) as P40.
    assert (PAYC : bytes_at bsegs m D (map (Z_to_bv 8) payload)).
    { eapply bytes_at_transport; [exact PAYB| exact MU|]. rewrite length_map, PAYN. exact DJD. }
    destruct (unp_check_mu bsegs _ _ _ _ _ (D + ci) 1 UNP MU DJP ltac:(lia) ltac:(lia) ltac:(lia) (mod8_room1 _)) as (b0 & RDB0 & CK0).
    zs. zs. pc_dec_ub. zs. pc_dec_ub.
    zs. zs. zs. rewrite sxb_sval.
    ck_branchJ 14 0x983d0 CK0.
    destruct (unp_check_mu bsegs _ _ _ _ _ (D + ci + 1) 1 UNP MU DJP ltac:(lia) ltac:(lia) ltac:(lia) (mod8_room1 _)) as (b1 & RDB1 & CK1).
    pose proof (pay_read bsegs _ D payload ci PAYC ltac:(lia)) as RDP0. fold (bz payload ci) in RDP0.
    pose proof (bz_range payload ci PAYR) as BZ0.
    zs. zs. zs. rewrite sxb_sval. zs. cbv beta. rewrite (bz_val payload ci PAYR).
    ck_branchJ 5 0x983e4 CK1.
    pose proof (pay_read bsegs _ D payload (ci + 1) PAYC ltac:(lia)) as RDP1. fold (bz payload (ci + 1)) in RDP1.
    replace (D + (ci + 1)) with (D + ci + 1) in RDP1 by lia.
    pose proof (bz_range payload (ci + 1) PAYR) as BZ1.
    zs. zs. cbv beta. rewrite (bz_val payload (ci + 1) PAYR).
    zrunb [0x98404].
    setreg 25 (Z_to_bv 64 (hold + bz payload ci * 2 ^ bits + bz payload (ci + 1) * 2 ^ (bits + 8))) ltac:(rewrite !shl_byte by lia; f_equal; lia).
    setreg 26 (Z_to_bv 64 (bits + 16)) ltac:(rewrite lor_16 by lia; reflexivity).
    setreg 13 (Z_to_bv 64 (D + (ci + 2))) ltac:(f_equal; lia).
    pose proof (pull2_bound hold bits (bz payload ci) (bz payload (ci + 1)) ltac:(lia) HOLD BZ0 BZ1) as PB2.
    apply evtF_done. do 10 eexists. exists (hold + bz payload ci * 2 ^ bits + bz payload (ci + 1) * 2 ^ (bits + 8)).
    split; [unfold lst, gms, xms; reflexivity|]. lia.
  Qed.

  Definition lenb_post (m : amem) (ci co hold bits : Z) : machine_state -> Prop :=
    fun ms' => exists (x5 x6 x7 x10 x11 x14 x24 x28 x29 x30 : word) (len ci' hold' bits' : Z),
      ms' = lst x5 x6 x7 x10 x11 x14 x24 x28 x29 x30 len ci' co hold' bits' 0x98404 m
      /\ 3 <= len <= 258 /\ ci <= ci' <= ci + 3 /\ 15 <= bits' <= 40 /\ 0 <= hold' < 2 ^ bits'
      /\ 8 * (n - ci') + bits' <= 8 * (n - ci) + bits /\ 8 * (n - ci) + bits - 5 <= 8 * (n - ci') + bits'
      /\ 8 * ci - bits <= 8 * ci' - bits' /\ ci' <= n.

  Lemma if_lenb : forall (m : amem) (fo : Z -> Z) (x6 x10 x14 x15 x24 x28 x29 x30 : word) (ci co hold bits k : Z),
    INV m fo ->
    0 <= k < na -> 16 <= code_op (rdL k) <= 21 -> 3 <= code_val (rdL k) -> code_val (rdL k) + 2 ^ (code_op (rdL k) - 16) - 1 <= 258 ->
    0 <= ci <= n -> 0 <= bits <= 40 -> 0 <= hold < 2 ^ bits -> 33 <= 8 * (n - ci) + bits ->
    evtF bsegs RNG (lenb_post m ci co hold bits)
      (ST x6 (Z_to_bv 64 (la + 4 * k)) x10 (Z_to_bv 64 (code_op (rdL k))) x14 x15 x24 x28 x29 x30 ci co hold bits 0x98338 m).
  Proof using All.
    intros until k. intros INV0 HK HOP HV3 HV258 CI0 BITS HOLD HA. pose proof INV0 as INVK.
    open_fctx CX. open_finv INV0. unfold fms, gms, xms.
    clear ZSD ZOD SOD WSZ WNX WIN TOKL TOKD SANE FWR WH WN BO0 DB LB
          TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2 SHZ DJZ SHS DJS RZ RSZ RS RSS SHO DJO ROB RSOB FRM STRM SSC OUT FOR.
    pose proof (TLR k HK) as RK. pose proof (code_val_range (rdL k)) as RCV. pose proof (code_op_range (rdL k)) as ROP.
    pose proof (op_base_tests (code_op (rdL k)) ltac:(lia)) as (T16 & T64 & T32 & T240 & T15 & Tnz).
    pose proof (pow2_40 bits BITS) as P40.
    assert (TLC : bytes_at bsegs m la (u32s (fws rdL (Z.to_nat na)))).
    { eapply bytes_at_transport; [exact TLB| exact MU|]. rewrite u32s_length, fws_length.
      replace (Z.of_nat (4 * Z.to_nat na)) with (4 * na) by lia. exact DJTL. }
    pose proof (code_read_val bsegs m la (fws rdL (Z.to_nat na)) k (rdL k) TLC (f32arr_nth rdL (Z.to_nat na) k ltac:(lia)) ltac:(lia) RK) as RDV.
    zs. zs. zs. zs. zs.
    zs. rewrite zx16_small by lia.
    zs. rewrite T15.
    remember (code_op (rdL k) - 16) as e eqn:EE.
    assert (ER : 0 <= e <= 5) by lia.
    pose proof (pow2_15 e ltac:(lia)) as PE.
    assert (REF : forall (y5 y6 y7 y10 y11 y14 y24 y28 y29 y30 : word) (len ci' hold' bits' : Z),
              3 <= len <= 258 -> 0 <= bits' <= 14 -> 0 <= hold' < 2 ^ bits' -> ci <= ci' <= ci + 1 -> ci' <= n ->
              8 * (n - ci') + bits' <= 8 * (n - ci) + bits -> 8 * (n - ci) + bits - 5 <= 8 * (n - ci') + bits' ->
              8 * ci - bits <= 8 * ci' - bits' ->
              evtF bsegs RNG (lenb_post m ci co hold bits)
                (lst y5 y6 y7 y10 y11 y14 y24 y28 y29 y30 len ci' co hold' bits' 0x983b4 m)).
    { intros y5 y6 y7 y10 y11 y14 y24 y28 y29 y30 len ci' hold' bits' L' B' H' C' N' A1 A2 Q'.
      eapply evtF_mono; [eapply (if_refill2 m fo); [exact INVK | lia | lia | lia | exact H']|].
      cbv beta. intros ms' (z5 & z6 & z7 & z10 & z11 & z14 & z24 & z28 & z29 & z30 & h2 & -> & H2).
      unfold lenb_post. do 10 eexists. exists len, (ci' + 2), h2, (bits' + 16). split; [reflexivity|]. lia. }
    assert (TAIL : forall (y5 y7 y10 y14 : word) (ci' hold' bits' : Z),
              e <= bits' <= 40 -> 0 <= hold' < 2 ^ bits' -> ci <= ci' <= ci + 1 -> ci' <= n ->
              8 * (n - ci') + bits' = 8 * (n - ci) + bits -> 8 * ci - bits = 8 * ci' - bits' ->
              evtF bsegs RNG (lenb_post m ci co hold bits)
                (lst y5 x6 y7 y10 (Z_to_bv 64 e) y14 x24 x28 x29 x30 (code_val (rdL k)) ci' co hold' bits' 0x98388 m)).
    { intros y5 y7 y10 y14 ci' hold' bits' B' H' C' N' A' Q'. unfold lst, gms, xms.
      pose proof (pow2_40 bits' ltac:(lia)) as P40'.
      zs. zs. zs. rewrite mask_sllw by lia.
      zs. zs. zs. zs.
      setreg 25 (Z_to_bv 64 (hold' / 2 ^ e)) ltac:(rewrite srl_div by lia; reflexivity).
      setreg 26 (Z_to_bv 64 (bits' - e)) ltac:(rewrite swrap32_small by lia; reflexivity).
      setreg 15 (Z_to_bv 64 (code_val (rdL k) + hold' mod 2 ^ e)) ltac:(rewrite land_mask_mod by lia; f_equal; lia).
      pose proof (drop_bound hold' bits' e ltac:(lia) H') as HB. pose proof (mod_pow2_bound hold' e ltac:(lia)) as MB.
      zs. zbr KR.
      - eapply (REF _ _ _ _ _ _ _ _ _ _ (code_val (rdL k) + hold' mod 2 ^ e) ci' (hold' / 2 ^ e) (bits' - e)); lia.
      - zs. apply evtF_done. unfold lenb_post. do 10 eexists. exists (code_val (rdL k) + hold' mod 2 ^ e), ci', (hold' / 2 ^ e), (bits' - e).
        split; [unfold lst, gms, xms; reflexivity|]. lia. }
    zs. zbr K.
    -
      zs. zs. zbr KB.
      + apply evtF_done. unfold lenb_post. do 10 eexists. exists (code_val (rdL k)), ci, hold, bits.
        split; [unfold lst, gms, xms; reflexivity|]. lia.
      + eapply (REF _ _ _ _ _ _ _ _ _ _ (code_val (rdL k)) ci hold bits); lia.
    - zs. zbr K2.
      +
        eapply TAIL; lia.
      +
        assert (CIN : ci + 1 <= n) by lia.
        assert (PAYC : bytes_at bsegs m D (map (Z_to_bv 8) payload)).
        { eapply bytes_at_transport; [exact PAYB| exact MU|]. rewrite length_map, PAYN. exact DJD. }
        destruct (unp_check_mu bsegs _ _ _ _ _ (D + ci) 1 UNP MU DJP ltac:(lia) ltac:(lia) ltac:(lia) (mod8_room1 _)) as (b0 & RDB0 & CK0).
        zs. zs. pc_dec_ub.
        zs. zs. zs. rewrite sxb_sval.
        ck_branchJ 5 0x98374 CK0.
        pose proof (pay_read bsegs _ D payload ci PAYC ltac:(lia)) as RDP0. fold (bz payload ci) in RDP0.
        pose proof (bz_range payload ci PAYR) as BZ0.
        zs. cbv beta. rewrite (bz_val payload ci PAYR).
        zs. zs. zs. zs.
        setreg 25 (Z_to_bv 64 (hold + bz payload ci * 2 ^ bits)) ltac:(rewrite shl_byte by lia; f_equal; lia).
        setreg 13 (Z_to_bv 64 (D + (ci + 1))) ltac:(f_equal; lia).
        pose proof (pull_bound hold bits (bz payload ci) ltac:(lia) HOLD BZ0) as PB1.
        eapply TAIL; lia.
  Qed.
End P.
End CANSEC1.
End IfB_lenb.

Module IfB_distb.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import BImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv InflateInvTabAndInflateInv.InflateInvTab.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import ItAKit U2AArrAnd3More.IfAPure IfAStore.
Import U2BObj InfBTables IfBTac IfB_baseAndIfB_wdefs.IfB_base IfBKit IfB_baseAndIfB_wdefs.IfB_wdefs IfB_lenb.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= first [ acc_hint_sh | acc_hint_var ].

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Notation LST := (lst FR fc gp tp SP Zs S D n OB osz la da).
  Notation GST := (gms SP Zs S D n OB osz la da gp tp FR fc).
  Notation WST := (wst FR fc gp tp SP Zs S D n OB osz wnext la da).
  Notation INV m fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m sd id ni ai no ao msg mode hw bw fo).
  Definition dst (x5 x6 x7 x10 x11 x14 x24 x28 x29 : word) (len dist ci co hold bits pc : Z) (m : amem) : machine_state :=
    GST x5 x6 x7 x10 x11 x14 (Z_to_bv 64 len) x24 x28 x29 (Z_to_bv 64 dist) ci co hold bits pc m.

  Definition distb_post (m : amem) (len ci co hold bits : Z) : machine_state -> Prop :=
    fun ms' => exists (x5 x6 x7 x10 x11 x14 x24 x28 x29 : word) (dist ci' hold' bits' : Z),
      1 <= dist <= 32768 /\ ci <= ci' <= ci + 2 /\ 0 <= bits' <= 40 /\ 0 <= hold' < 2 ^ bits'
      /\ 8 * (n - ci') + bits' <= 8 * (n - ci) + bits /\ 8 * ci - bits <= 8 * ci' - bits' /\ ci' <= n /\
      ((ms' = dst x5 x6 x7 x10 x11 x14 x24 x28 x29 len dist ci' co hold' bits' 0x98694 m /\ dist <= co - bo)
       \/ (ms' = WST x5 x6 x7 x10 x11 x24 x29 len dist (dist - (co - bo)) ci' co hold' bits' 0x985c8 m
           /\ x14 = Z_to_bv 64 wnext /\ x28 = Z_to_bv 64 (dist - (co - bo)) /\ co - bo < dist /\ dist - (co - bo) <= whave)
       \/ (ms' = dst x5 x6 x7 x10 x11 x14 x24 x28 x29 len dist ci' co hold' bits' 0x98ec0 m /\ whave < dist - (co - bo))).

  Lemma if_distb : forall (m : amem) (fo : Z -> Z) (x5 x6 x7 x10 x24 x28 x29 x30 : word) (len ci co hold bits k : Z),
    INV m fo ->
    0 <= k < nd -> 16 <= code_op (rdD k) <= 29 -> 1 <= code_val (rdD k) -> code_val (rdD k) + 2 ^ (code_op (rdD k) - 16) - 1 <= 32768 ->
    0 <= ci <= n -> 0 <= bits <= 40 -> 0 <= hold < 2 ^ bits -> 13 <= 8 * (n - ci) + bits -> bo <= co <= osz ->
    evtF bsegs RNG (distb_post m len ci co hold bits)
      (LST x5 x6 x7 x10 (Z_to_bv 64 (da + 4 * k)) (Z_to_bv 64 (code_op (rdD k))) x24 x28 x29 x30 len ci co hold bits 0x984f4 m).
  Proof using All.
    intros until k. intros INV0 HK HOP HV1 HV CI BITS HOLD HA CO.
    open_fctx CX. open_finv INV0. unfold lst, gms, xms.
    assert (SANEC : rw_cells bsegs m (S + 7160) [C4 (Z_to_bv 64 1)]).
    { eapply rw_cells_transport; [exact SANE| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add]. repeat split; try exact I; lia. }
    assert (WB : whave <= 32768 /\ wnext <= 32768) by lia.
    clear ZSD ZOD SOD WSZ WNX WIN TOKL TOKD SANE FWR DB LB
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 SHZ DJZ RZ RSZ SHO DJO ROB RSOB STRM SSC OUT FOR.
    pose proof (TDR k HK) as RK. pose proof (code_val_range (rdD k)) as RCV. pose proof (code_op_range (rdD k)) as ROP.
    pose proof (op_base_tests (code_op (rdD k)) ltac:(lia)) as (T16 & T64 & T32 & T240 & T15 & Tnz).
    pose proof (pow2_40 bits BITS) as P40.
    assert (TDC : bytes_at bsegs m da (u32s (fws rdD (Z.to_nat nd)))).
    { eapply bytes_at_transport; [exact TDB| exact MU|]. rewrite u32s_length, fws_length.
      replace (Z.of_nat (4 * Z.to_nat nd)) with (4 * nd) by lia. exact DJTD. }
    pose proof (code_read_val bsegs m da (fws rdD (Z.to_nat nd)) k (rdD k) TDC (f32arr_nth rdD (Z.to_nat nd) k ltac:(lia)) ltac:(lia) RK) as RDV.
    zs. zs. zs. zs. zs.
    zs. rewrite zx16_small by lia.
    zs. rewrite T15.
    remember (code_op (rdD k) - 16) as e eqn:EE.
    assert (ER : 0 <= e <= 13) by lia.
    pose proof (pow2_15 e ltac:(lia)) as PE.
    assert (TAIL : forall (y6 y7 y10 y11 y14 : word) (ci' hold' bits' : Z),
              e <= bits' <= 40 -> 0 <= hold' < 2 ^ bits' -> ci <= ci' <= ci + 2 -> ci' <= n ->
              8 * (n - ci') + bits' = 8 * (n - ci) + bits -> 8 * ci - bits = 8 * ci' - bits' ->
              evtF bsegs RNG (distb_post m len ci co hold bits)
                (dst (Z_to_bv 64 e) y6 y7 y10 y11 y14 x24 x28 x29 len (code_val (rdD k)) ci' co hold' bits' 0x98574 m)).
    { intros y6 y7 y10 y11 y14 ci' hold' bits' B' H' C' N' A' Q'. unfold dst, gms, xms, distb_post.
      pose proof (pow2_40 bits' ltac:(lia)) as P40'.
      zs. zs. zs. rewrite mask_sllw by lia.
      zs. zs. zs. zs. zs.
      setreg 25 (Z_to_bv 64 (hold' / 2 ^ e)) ltac:(rewrite srl_div by lia; reflexivity).
      setreg 26 (Z_to_bv 64 (bits' - e)) ltac:(rewrite swrap32_small by lia; reflexivity).
      setreg 30 (Z_to_bv 64 (code_val (rdD k) + hold' mod 2 ^ e)) ltac:(rewrite land_mask_mod by lia; f_equal; lia).
      setreg 10 (Z_to_bv 64 (co - bo)) ltac:(replace (OB + co - (OB + bo)) with (co - bo) by lia; rewrite swrap32_small by lia; reflexivity).
      pose proof (drop_bound hold' bits' e ltac:(lia) H') as HB. pose proof (mod_pow2_bound hold' e ltac:(lia)) as MB.
      remember (code_val (rdD k) + hold' mod 2 ^ e) as dist eqn:EDIST.
      zs. zbr KD.
      - apply evtF_done. do 9 eexists. exists dist, ci', (hold' / 2 ^ e), (bits' - e).
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        left. split; [unfold dst, gms, xms; reflexivity| lia].
      - zs. zs.
        setreg 28 (Z_to_bv 64 (dist - (co - bo))) ltac:(replace (dist - (OB + co - (OB + bo))) with (dist - (co - bo)) by lia; rewrite swrap32_small by lia; reflexivity).
        zs. zs. zs. zs. zbr KW.
        +
          apply evtF_done. do 5 eexists. exists (Z_to_bv 64 wnext). eexists. exists (Z_to_bv 64 (dist - (co - bo))). eexists.
          exists dist, ci', (hold' / 2 ^ e), (bits' - e).
          split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
          right. left. split; [unfold wst, gms, xms; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. lia.
        +
          zrunb [0x98ec0].
          apply evtF_done. do 9 eexists. exists dist, ci', (hold' / 2 ^ e), (bits' - e).
          split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
          right. right. split; [unfold dst, gms, xms; reflexivity| lia]. }
    zs. zbr K.
    -
      eapply TAIL; lia.
    -
      assert (CIN : ci + 1 <= n) by lia.
      assert (PAYC : bytes_at bsegs m D (map (Z_to_bv 8) payload)).
      { eapply bytes_at_transport; [exact PAYB| exact MU|]. rewrite length_map, PAYN. exact DJD. }
      destruct (unp_check_mu bsegs _ _ _ _ _ (D + ci) 1 UNP MU DJP ltac:(lia) ltac:(lia) ltac:(lia) (mod8_room1 _)) as (b0 & RDB0 & CK0).
      zs. zs. pc_dec_ub.
      zs. zs. zs. rewrite sxb_sval.
      ck_branchJ 14 0x9852c CK0.
      pose proof (pay_read bsegs _ D payload ci PAYC ltac:(lia)) as RDP0. fold (bz payload ci) in RDP0.
      pose proof (bz_range payload ci PAYR) as BZ0.
      zs. cbv beta. rewrite (bz_val payload ci PAYR).
      zs. zs. rewrite ?(swrap32_small (bits + 8)) by lia. zs.
      setreg 25 (Z_to_bv 64 (hold + bz payload ci * 2 ^ bits)) ltac:(rewrite shl_byte by lia; f_equal; lia).
      pose proof (pull_bound hold bits (bz payload ci) ltac:(lia) HOLD BZ0) as PB1.
      zs. zbr K2.
      +
        zs. zs.
        setreg 13 (Z_to_bv 64 (D + (ci + 1))) ltac:(f_equal; lia).
        eapply TAIL; lia.
      +
        assert (CIN2 : ci + 2 <= n) by lia.
        destruct (unp_check_mu bsegs _ _ _ _ _ (D + ci + 1) 1 UNP MU DJP ltac:(lia) ltac:(lia) ltac:(lia) (mod8_room1 _)) as (b1 & RDB1 & CK1).
        zs. pc_dec_ub.
        zs. zs. zs. rewrite sxb_sval.
        ck_branchJ 6 0x98554 CK1.
        pose proof (pay_read bsegs _ D payload (ci + 1) PAYC ltac:(lia)) as RDP1. fold (bz payload (ci + 1)) in RDP1.
        replace (D + (ci + 1)) with (D + ci + 1) in RDP1 by lia.
        pose proof (bz_range payload (ci + 1) PAYR) as BZ1.
        zs. cbv beta. rewrite (bz_val payload (ci + 1) PAYR).
        zs. zs. zs. zs. zs.
        setreg 25 (Z_to_bv 64 (hold + bz payload ci * 2 ^ bits + bz payload (ci + 1) * 2 ^ (bits + 8))) ltac:(rewrite shl_byte by lia; f_equal; lia).
        setreg 13 (Z_to_bv 64 (D + (ci + 2))) ltac:(f_equal; lia).
        pose proof (pull2_bound hold bits (bz payload ci) (bz payload (ci + 1)) ltac:(lia) HOLD BZ0 BZ1) as PB2.
        eapply TAIL; lia.
  Qed.
End P.
End CANSEC1.
End IfB_distb.

Module IfB_lit.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import BImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv InflateInvTabAndInflateInv.InflateInvTab.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import ItAKit U2AArrAnd3More.IfAPure IfAStore.
Import U2BObj InfBTables IfBTac IfB_baseAndIfB_wdefs.IfB_base IfBKit IfB_baseAndIfB_wdefs.IfB_wdefs.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= first [ acc_hint_sh | acc_hint_var ].

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Notation ST := (fms SP Zs S D n OB osz la da gp tp FR fc).
  Notation INV m fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m sd id ni ai no ao msg mode hw bw fo).
  Notation AT_LATCH := (at_latch FR fc gp tp SP Zs S D n OB osz Wd wsz whave wnext lb db la da bo m1 sd id ni ai no ao msg mode hw bw).

  Lemma if_lit : forall (m : amem) (fo : Z -> Z) (x6 x10 x11 x14 x15 x24 x28 x29 x30 : word) (ci co hold bits k : Z),
    INV m fo ->
    0 <= k < na -> code_val (rdL k) < 256 -> 0 <= co -> co + 258 <= osz ->
    evtF bsegs RNG (AT_LATCH ci (co + 1) hold bits)
      (ST x6 (Z_to_bv 64 (la + 4 * k)) x10 x11 x14 x15 x24 x28 x29 x30 ci co hold bits 0x982f0 m).
  Proof using All.
    intros until k. intros INV0 HK HV CO0 CO258.
    open_fctx CX. open_finv INV0. unfold fms, gms, xms, at_latch.
    clear ZSD WSZ WNX WIN TOKL TOKD SANE FWR WH WN BO0 DB LB Z0 ZL S0 SL D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2 SHZ DJZ SHS DJS RZ RSZ RS RSS.
    assert (TLC : bytes_at bsegs m la (u32s (fws rdL (Z.to_nat na)))).
    { eapply bytes_at_transport; [exact TLB| exact MU|]. rewrite u32s_length, fws_length.
      replace (Z.of_nat (4 * Z.to_nat na)) with (4 * na) by lia. exact DJTL. }
    pose proof (TLR k HK) as RK. pose proof (code_val_range (rdL k)) as RCV.
    pose proof (code_read_val bsegs m la (fws rdL (Z.to_nat na)) k (rdL k) TLC (f32arr_nth rdL (Z.to_nat na) k ltac:(lia)) ltac:(lia) RK) as RDV.
    zs. zs. pc_dec_ub.
    zs. zs. zs. zs. zs.
    zs. zs. zs.
    zs. rewrite zx16_small by lia.
    zs.
    f8_open_at OUT co C EC CH CC.
    zs.
    f8_close_at CH CC EC (code_val (rdL k)) OUT'; [rewrite unsigned_lit by lia; reflexivity|].
    subst C. setreg 6 (Z_to_bv 64 (OB + (co + 1))) ltac:(f_equal; lia).
    pose proof (fupd8_range fo co (code_val (rdL k)) osz FOR ltac:(lia)) as FOR'.
    apply evtF_done. eexists. do 11 eexists. exists (fupd8 fo co (code_val (rdL k))).
    split; [unfold oms, xms; reflexivity|]. close_finv.
  Qed.
End P.
End CANSEC1.
End IfB_lit.
