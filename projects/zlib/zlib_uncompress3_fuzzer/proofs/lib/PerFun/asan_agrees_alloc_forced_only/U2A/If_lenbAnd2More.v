(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_lenb.v, SHA-256
   be1ec399a254e9ede93d71d49f09e2d194805a26808135774c213a164e9ba52e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_distb.v, SHA-256
   94c3d34581e9c580fec1801997fcd864963ef694f8179801244c2c040b1dd8c4 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_lit.v, SHA-256
   1fccd582f862b2a58550a2561ca0c980a8f4ccf4964727d5f4828a59e486a32c and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_direct.v, SHA-256
   42d20b570c4185f553beb22775ffb3366f2d0e44856e25cff759e6a74a515553; 4 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_lenbAnd3More.v, SHA-256
   c32d789192f7316d71ef267d95480f66a455d92709dce258ca580e58f724f136; 3 modules of that file joined in this one; loads
   and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/If_lenbAnd2More.v, SHA-256
   20805c364f473541b22cb029bf7d665eba90a5d1ff1c802d00356542017ebd1d; with the module paths and addresses of this target.
   *)
(* 3 modules, each named after the file that it was; other files name them If_lenbAnd2More.<module>: IfA_lenb,
   IfA_distb, IfA_lit. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  MachineStepsAndNumberGoals LiaTuning ZifyLit Tac MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More U2AKit U2AObj InfATables ItAKit IfA_base IfAKit IfAStore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module IfA_lenb.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv InflateInvTabAndInflateInv.InflateInvTab.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfATables ItAKit
  U2AArrAnd3More.IfAPure IfA_base IfAKit IfAStore.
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
  Notation ST := (fms SP Zs S D n OB osz lb la da gp tp FR fc).
  Notation INV m v0 v24 v48 v56 fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m v0 v24 v48 v56 sd id ni ai no ao msg mode hw bw fo).
  Definition lst (x1 x6 x10 x11 x13 x15 x16 x21 : word) (len ci co hold bits pc : Z) (m : amem) : machine_state :=
    gms SP Zs S D n OB osz lb la da gp tp FR fc x1 x6 (Z_to_bv 64 (Zs + 8)) (Z_to_bv 64 len) x10 x11 x13 x15 x16
        (Z_to_bv 64 (Z.shiftr Zs 3 + 2147450880)) x21 (Z_to_bv 64 (Zs + 32)) (Z_to_bv 64 (Zs + 24)) (Z_to_bv 64 (Z.shiftr (Zs + 8) 3 + 2147450880))
        ci co hold bits pc m.
  Notation LINV m v0 v24 fo := (INV m v0 v24 (Z_to_bv 64 (Z.shiftr (Zs + 32) 3 + 2147450880)) (Z_to_bv 64 (Zs + 24)) fo).

  Definition lenx_post (fo : Z -> Z) (ci co hold bits pc : Z) : machine_state -> Prop :=
    fun ms' => exists (m' : amem) (x1 x6 x10 x11 x13 x15 x16 x21 v0 v24 : word) (len ci' hold' bits' : Z),
      ms' = lst x1 x6 x10 x11 x13 x15 x16 x21 len ci' co hold' bits' pc m' /\ LINV m' v0 v24 fo
      /\ 3 <= len <= 258 /\ ci <= ci' <= ci + 1 /\ 0 <= bits' <= 40 /\ 0 <= hold' < 2 ^ bits'
      /\ 8 * (n - ci') + bits' <= 8 * (n - ci) + bits /\ 8 * (n - ci) + bits - 5 <= 8 * (n - ci') + bits'
      /\ 8 * ci - bits <= 8 * ci' - bits' /\ ci' <= n.

  Lemma if_lenx : forall (m : amem) (v0 v24 v48 v56 : word) (fo : Z -> Z) (x1 x6 x10 x15 x16 x21 : word) (ci co hold bits k : Z),
    INV m v0 v24 v48 v56 fo ->
    0 <= k < na -> 16 <= code_op (rdL k) <= 21 -> 3 <= code_val (rdL k) -> code_val (rdL k) + 2 ^ (code_op (rdL k) - 16) - 1 <= 258 ->
    0 <= ci <= n -> 0 <= bits <= 40 -> 0 <= hold < 2 ^ bits -> 33 <= 8 * (n - ci) + bits ->
    evtF asegs RNG (lenx_post fo ci co hold bits 0x96f20)
      (ST x1 x6 x10 (Z_to_bv 64 (la + 4 * k)) (Z_to_bv 64 (code_op (rdL k))) x15 x16 x21 ci co hold bits 0x96eb8 m).
  Proof using All.
    intros until k. intros INV0 HK HOP HV3 HV258 CI0 BITS HOLD HA.
    open_fctx CX. open_finv INV0. unfold fms, lenx_post.
    clear ZSD ZOD SOD WSZ WNX WIN TOKL TOKD SANE FWR WH WN BO0 DB LB
          TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2 SHZ DJZ SHS DJS RZ RSZ RS RSS SHO DJO ROB RSOB.
    pose proof (TLR k HK) as RK. pose proof (code_val_range (rdL k)) as RCV. pose proof (code_op_range (rdL k)) as ROP.
    pose proof (op_base_tests (code_op (rdL k)) ltac:(lia)) as (T16 & T64 & T32 & T240 & T15 & Tnz).
    pose proof (pow2_40 bits BITS) as P40.
    zs. zs.
    lazymatch goal with MUx : munch _ m1 ?mx |- _ =>
      assert (TLC : bytes_at asegs mx la (u32s (fws rdL (Z.to_nat na))));
      [ eapply bytes_at_transport; [exact TLB| exact MUx|]; rewrite u32s_length, fws_length;
        replace (Z.of_nat (4 * Z.to_nat na)) with (4 * na) by lia; exact DJTL |] end.
    lazymatch type of TLC with bytes_at _ ?mx _ _ =>
      pose proof (code_read_val asegs mx la (fws rdL (Z.to_nat na)) k (rdL k) TLC (f32arr_nth rdL (Z.to_nat na) k ltac:(lia)) ltac:(lia) RK) as RDV end.
    zrunb [0x96ed8]. rewrite zx16_small by lia.
    zs. rewrite T15.
    lazymatch goal with H : rw_cells asegs _ (SP + -240) _ |- _ => rename H into FRM' end.
    lazymatch goal with H : rw_cells asegs _ Zs _ |- _ => rename H into STRM' end.
    lazymatch goal with H : rw_cells asegs _ S _ |- _ => rename H into SSC' end.
    lazymatch goal with H : f8arr asegs _ OB _ _ |- _ => rename H into OUT' end.
    lazymatch goal with H : mem_inv asegs _ |- _ => rename H into MI' end.
    lazymatch type of TLC with bytes_at _ ?mx _ _ => set (m' := mx) in * end.
    assert (INV' : LINV m' v0 v24 fo) by close_finv.
    remember (code_op (rdL k) - 16) as e eqn:EE.
    assert (ER : 0 <= e <= 5) by lia.
    pose proof (pow2_15 e ltac:(lia)) as PE.
    assert (TAIL : forall (y10 y13 : word) (ci' hold' bits' : Z),
              e <= bits' <= 40 -> 0 <= hold' < 2 ^ bits' -> ci <= ci' <= ci + 1 -> ci' <= n ->
              8 * (n - ci') + bits' = 8 * (n - ci) + bits -> 8 * ci - bits = 8 * ci' - bits' ->
              evtF asegs RNG (lenx_post fo ci co hold bits 0x96f20)
                (lst x1 x6 y10 (Z_to_bv 64 e) y13 x15 x16 x21 (code_val (rdL k)) ci' co hold' bits' 0x96f08 m')).
    { intros y10 y13 ci' hold' bits' B' H' C' N' A' Q'. unfold lst, gms, lenx_post.
      pose proof (pow2_40 bits' ltac:(lia)) as P40'.
      zs. zs. rewrite mask_sllw by lia.
      zs. zs. zs. zs.
      setreg 22 (Z_to_bv 64 (hold' / 2 ^ e)) ltac:(rewrite srl_div by lia; reflexivity).
      setreg 23 (Z_to_bv 64 (bits' - e)) ltac:(rewrite swrap32_small by lia; reflexivity).
      setreg 8 (Z_to_bv 64 (code_val (rdL k) + hold' mod 2 ^ e)) ltac:(rewrite land_mask_mod by lia; f_equal; lia).
      pose proof (drop_bound hold' bits' e ltac:(lia) H') as HB. pose proof (mod_pow2_bound hold' e ltac:(lia)) as MB.
      apply evtF_done. exists m'. do 10 eexists. exists (code_val (rdL k) + hold' mod 2 ^ e), ci', (hold' / 2 ^ e), (bits' - e).
      split; [unfold lst, gms; reflexivity|]. split; [exact INV'|]. lia. }
    zs. zbr0 K.
    -
      apply evtF_done. exists m'. do 10 eexists. exists (code_val (rdL k)), ci, hold, bits.
      split; [unfold lst, gms; reflexivity|]. split; [exact INV'|]. lia.
    - zs. zbr0 K2.
      +
        eapply TAIL; lia.
      +
        assert (CIN : ci + 1 <= n) by lia.
        assert (PAYC : bytes_at asegs m' D (map (Z_to_bv 8) payload)).
        { eapply bytes_at_transport; [exact PAYB| eassumption|]. rewrite length_map, PAYN. exact DJD. }
        lazymatch goal with MUx : munch _ m1 m' |- _ =>
          destruct (unp_check_mu asegs _ _ _ _ _ (D + ci) 1 UNP MUx DJP ltac:(lia) ltac:(lia) ltac:(lia) (mod8_room1 _)) as (b0 & RDB0 & CK0) end.
        zs. zs. zs. rewrite sxb_sval.
        ck_branchJ 13 0x96ef4 CK0.
        pose proof (pay_read asegs _ D payload ci PAYC ltac:(lia)) as RDP0. fold (bz payload ci) in RDP0.
        pose proof (bz_range payload ci PAYR) as BZ0.
        zs. cbv beta. rewrite (bz_val payload ci PAYR).
        zs. zs. zs. zs.
        setreg 22 (Z_to_bv 64 (hold + bz payload ci * 2 ^ bits)) ltac:(rewrite shl_byte by lia; f_equal; lia).
        setreg 14 (Z_to_bv 64 (D + (ci + 1))) ltac:(f_equal; lia).
        pose proof (pull_bound hold bits (bz payload ci) ltac:(lia) HOLD BZ0) as PB1.
        eapply TAIL; lia.
  Qed.

  Definition pull2d_post (m : amem) (len ci co hold bits : Z) : machine_state -> Prop :=
    fun ms' => exists (x1 x6 x10 x11 x13 x15 x16 x21 : word) (ci' hold' bits' : Z),
      ms' = lst x1 x6 x10 x11 x13 x15 x16 x21 len ci' co hold' bits' 0x96f70 m
      /\ ci <= ci' <= ci + 2 /\ 15 <= bits' <= 40 /\ 0 <= hold' < 2 ^ bits'
      /\ 8 * (n - ci') + bits' = 8 * (n - ci) + bits /\ 8 * ci - bits = 8 * ci' - bits' /\ ci' <= n.

  Lemma if_pull2d : forall (m : amem) (v0 v24 : word) (fo : Z -> Z) (x1 x6 x10 x11 x13 x15 x16 x21 : word) (len ci co hold bits : Z),
    LINV m v0 v24 fo ->
    0 <= ci <= n -> 0 <= bits <= 40 -> 0 <= hold < 2 ^ bits -> 28 <= 8 * (n - ci) + bits ->
    evtF asegs RNG (pull2d_post m len ci co hold bits) (lst x1 x6 x10 x11 x13 x15 x16 x21 len ci co hold bits 0x96f20 m).
  Proof using All.
    intros until bits. intros INV0 CI0 BITS HOLD HA.
    open_fctx CX. open_finv INV0. unfold lst, gms, pull2d_post.
    clear ZSD ZOD SOD WSZ WNX WIN TOKL TOKD SANE FWR WH WN BO0 LB DB OSZ Z0 ZL S0 SL OB0 OBL
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHO DJO ROB RSOB FRM STRM SSC OUT FOR.
    pose proof (pow2_40 bits BITS) as P40.
    zs. zs. zbr0 K.
    - apply evtF_done. do 8 eexists. exists ci, hold, bits. split; [unfold lst, gms; reflexivity|]. lia.
    - assert (CIN : ci + 2 <= n) by lia.
      assert (PAYC : bytes_at asegs m D (map (Z_to_bv 8) payload)).
      { eapply bytes_at_transport; [exact PAYB| exact MU|]. rewrite length_map, PAYN. exact DJD. }
      destruct (unp_check_mu asegs _ _ _ _ _ (D + ci) 1 UNP MU DJP ltac:(lia) ltac:(lia) ltac:(lia) (mod8_room1 _)) as (b0 & RDB0 & CK0).
      zs. zs. zs. rewrite sxb_sval.
      ck_branchJ 11 0x96f38 CK0.
      destruct (unp_check_mu asegs _ _ _ _ _ (D + ci + 1) 1 UNP MU DJP ltac:(lia) ltac:(lia) ltac:(lia) (mod8_room1 _)) as (b1 & RDB1 & CK1).
      pose proof (pay_read asegs _ D payload ci PAYC ltac:(lia)) as RDP0. fold (bz payload ci) in RDP0.
      pose proof (bz_range payload ci PAYR) as BZ0.
      zs. zs. zs. zs. rewrite sxb_sval. zs. cbv beta. rewrite (bz_val payload ci PAYR).
      ck_branchJ 15 0x96f50 CK1.
      pose proof (pay_read asegs _ D payload (ci + 1) PAYC ltac:(lia)) as RDP1. fold (bz payload (ci + 1)) in RDP1.
      replace (D + (ci + 1)) with (D + ci + 1) in RDP1 by lia.
      pose proof (bz_range payload (ci + 1) PAYR) as BZ1.
      zs. zs. cbv beta. rewrite (bz_val payload (ci + 1) PAYR).
      zrunb [0x96f70].
      setreg 22 (Z_to_bv 64 (hold + bz payload ci * 2 ^ bits + bz payload (ci + 1) * 2 ^ (bits + 8))) ltac:(rewrite !shl_byte by lia; f_equal; lia).
      setreg 23 (Z_to_bv 64 (bits + 16)) ltac:(rewrite lor_16 by lia; reflexivity).
      setreg 14 (Z_to_bv 64 (D + (ci + 2))) ltac:(f_equal; lia).
      pose proof (pull2_bound hold bits (bz payload ci) (bz payload (ci + 1)) ltac:(lia) HOLD BZ0 BZ1) as PB2.
      apply evtF_done. do 8 eexists. exists (ci + 2), (hold + bz payload ci * 2 ^ bits + bz payload (ci + 1) * 2 ^ (bits + 8)), (bits + 16).
      split; [unfold lst, gms; reflexivity|]. lia.
  Qed.
End P.
End CANSEC1.
End IfA_lenb.

Module IfA_distb.
(* inflate_state arrays at their 1.4 offsets (lens 168, work 808, codes 1384, sane 7160; 1.3.1: 152, 792, 1368, 7144) *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv InflateInvTabAndInflateInv.InflateInvTab.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfATables ItAKit
  U2AArrAnd3More.IfAPure IfA_base IfAKit IfAStore IfA_lenb.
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
  Notation LST := (lst FR fc gp tp SP Zs S D n OB osz lb la da).
  Notation LINV m v0 v24 fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m v0 v24
                                  (Z_to_bv 64 (Z.shiftr (Zs + 32) 3 + 2147450880)) (Z_to_bv 64 (Zs + 24)) sd id ni ai no ao msg mode hw bw fo).
  Definition dst (x1 x6 x10 x13 x16 x21 : word) (len dist ci co hold bits pc : Z) (m : amem) : machine_state :=
    gms SP Zs S D n OB osz lb la da gp tp FR fc x1 x6 (Z_to_bv 64 (Zs + 8)) (Z_to_bv 64 len) x10 (Z_to_bv 64 (S + 7160)) x13 (Z_to_bv 64 (OB + bo)) x16
        (Z_to_bv 64 dist) x21 (Z_to_bv 64 (Zs + 32)) (Z_to_bv 64 (Zs + 24)) (Z_to_bv 64 (Z.shiftr (Zs + 8) 3 + 2147450880))
        ci co hold bits pc m.
  Notation DINV m v0 fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m v0 (Z_to_bv 64 (Z.shiftr Zs 3 + 2147450880))
                              (Z_to_bv 64 (Z.shiftr (Zs + 32) 3 + 2147450880)) (Z_to_bv 64 (Zs + 24)) sd id ni ai no ao msg mode hw bw fo).

  Definition distb_post (fo : Z -> Z) (len ci co hold bits : Z) : machine_state -> Prop :=
    fun ms' => exists (m' : amem) (x1 x6 x13 x16 x21 v0 : word) (dist ci' hold' bits' : Z),
      DINV m' v0 fo /\ 1 <= dist <= 32768 /\ ci <= ci' <= ci + 2 /\ 0 <= bits' <= 40 /\ 0 <= hold' < 2 ^ bits'
      /\ 8 * (n - ci') + bits' <= 8 * (n - ci) + bits /\ 8 * ci - bits <= 8 * ci' - bits' /\ ci' <= n /\
      ((ms' = dst x1 x6 (Z_to_bv 64 (co - bo)) x13 x16 x21 len dist ci' co hold' bits' 0x971c8 m' /\ dist <= co - bo)
       \/ (ms' = dst x1 x6 (Z_to_bv 64 (co - bo)) x13 x16 x21 len dist ci' co hold' bits' 0x970f4 m' /\ co - bo < dist)).

  Lemma if_distb : forall (m : amem) (v0 v24 : word) (fo : Z -> Z) (x1 x6 x10 x15 x16 x21 : word) (len ci co hold bits k : Z),
    LINV m v0 v24 fo ->
    0 <= k < nd -> 16 <= code_op (rdD k) <= 29 -> 1 <= code_val (rdD k) -> code_val (rdD k) + 2 ^ (code_op (rdD k) - 16) - 1 <= 32768 ->
    0 <= ci <= n -> 0 <= bits <= 40 -> 0 <= hold < 2 ^ bits -> 13 <= 8 * (n - ci) + bits -> bo <= co <= osz ->
    evtF asegs RNG (distb_post fo len ci co hold bits)
      (LST x1 x6 x10 (Z_to_bv 64 (da + 4 * k)) (Z_to_bv 64 (code_op (rdD k))) x15 x16 x21 len ci co hold bits 0x97048 m).
  Proof using All.
    intros until k. intros INV0 HK HOP HV1 HV CI BITS HOLD HA CO.
    open_fctx CX. open_finv INV0. unfold lst, gms, distb_post.
    clear ZSD ZOD SOD WSZ WNX WIN TOKL TOKD SANE FWR WH WN DB LB
          TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL SHTL RSTL DJSTL TLS1 TLS2 SHZ DJZ SHS DJS RZ RSZ RS RSS SHO DJO ROB RSOB.
    pose proof (TDR k HK) as RK. pose proof (code_val_range (rdD k)) as RCV. pose proof (code_op_range (rdD k)) as ROP.
    pose proof (op_base_tests (code_op (rdD k)) ltac:(lia)) as (T16 & T64 & T32 & T240 & T15 & Tnz).
    pose proof (pow2_40 bits BITS) as P40.
    zs.
    lazymatch goal with MUx : munch _ m1 ?mx |- _ =>
      assert (TDC : bytes_at asegs mx da (u32s (fws rdD (Z.to_nat nd))));
      [ eapply bytes_at_transport; [exact TDB| exact MUx|]; rewrite u32s_length, fws_length;
        replace (Z.of_nat (4 * Z.to_nat nd)) with (4 * nd) by lia; exact DJTD |] end.
    lazymatch type of TDC with bytes_at _ ?mx _ _ =>
      pose proof (code_read_val asegs mx da (fws rdD (Z.to_nat nd)) k (rdD k) TDC (f32arr_nth rdD (Z.to_nat nd) k ltac:(lia)) ltac:(lia) RK) as RDV end.
    zrunb [0x97064]. rewrite zx16_small by lia.
    zs. rewrite T15.
    lazymatch goal with H : rw_cells asegs _ (SP + -240) _ |- _ => rename H into FRM' end.
    lazymatch goal with H : rw_cells asegs _ Zs _ |- _ => rename H into STRM' end.
    lazymatch goal with H : rw_cells asegs _ S _ |- _ => rename H into SSC' end.
    lazymatch goal with H : f8arr asegs _ OB _ _ |- _ => rename H into OUT' end.
    lazymatch goal with H : mem_inv asegs _ |- _ => rename H into MI' end.
    lazymatch type of TDC with bytes_at _ ?mx _ _ => set (m' := mx) in * end.
    assert (INV' : DINV m' v0 fo) by close_finv.
    remember (code_op (rdD k) - 16) as e eqn:EE.
    assert (ER : 0 <= e <= 13) by lia.
    pose proof (pow2_15 e ltac:(lia)) as PE.
    assert (TAIL : forall (y10 y16 : word) (ci' hold' bits' : Z),
              e <= bits' <= 40 -> 0 <= hold' < 2 ^ bits' -> ci <= ci' <= ci + 2 -> ci' <= n ->
              8 * (n - ci') + bits' = 8 * (n - ci) + bits -> 8 * ci - bits = 8 * ci' - bits' ->
              evtF asegs RNG (distb_post fo len ci co hold bits)
                (dst x1 x6 y10 (Z_to_bv 64 e) y16 x21 len (code_val (rdD k)) ci' co hold' bits' 0x970d4 m')).
    { intros y10 y16 ci' hold' bits' B' H' C' N' A' Q'. unfold dst, gms, distb_post.
      pose proof (pow2_40 bits' ltac:(lia)) as P40'.
      zs. zs. rewrite mask_sllw by lia.
      zs. zs. zs. zs. zs.
      setreg 22 (Z_to_bv 64 (hold' / 2 ^ e)) ltac:(rewrite srl_div by lia; reflexivity).
      setreg 23 (Z_to_bv 64 (bits' - e)) ltac:(rewrite swrap32_small by lia; reflexivity).
      setreg 18 (Z_to_bv 64 (code_val (rdD k) + hold' mod 2 ^ e)) ltac:(rewrite land_mask_mod by lia; f_equal; lia).
      setreg 10 (Z_to_bv 64 (co - bo)) ltac:(replace (OB + co - (OB + bo)) with (co - bo) by lia; rewrite swrap32_small by lia; reflexivity).
      pose proof (drop_bound hold' bits' e ltac:(lia) H') as HB. pose proof (mod_pow2_bound hold' e ltac:(lia)) as MB.
      zs. zbr0 KD.
      - apply evtF_done. exists m'. do 6 eexists. exists (code_val (rdD k) + hold' mod 2 ^ e), ci', (hold' / 2 ^ e), (bits' - e).
        split; [exact INV'|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        left. split; [unfold dst, gms; reflexivity| lia].
      - apply evtF_done. exists m'. do 6 eexists. exists (code_val (rdD k) + hold' mod 2 ^ e), ci', (hold' / 2 ^ e), (bits' - e).
        split; [exact INV'|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        right. split; [unfold dst, gms; reflexivity| lia]. }
    zs. zbr0 K.
    -
      zs. zs. zs. eapply TAIL; lia.
    -
      assert (CIN : ci + 1 <= n) by lia.
      assert (PAYC : bytes_at asegs m' D (map (Z_to_bv 8) payload)).
      { eapply bytes_at_transport; [exact PAYB| eassumption|]. rewrite length_map, PAYN. exact DJD. }
      lazymatch goal with MUx : munch _ m1 m' |- _ =>
        destruct (unp_check_mu asegs _ _ _ _ _ (D + ci) 1 UNP MUx DJP ltac:(lia) ltac:(lia) ltac:(lia) (mod8_room1 _)) as (b0 & RDB0 & CK0) end.
      zs. zs. zs. rewrite sxb_sval. zs.
      ck_branchJ 11 0x97080 CK0.
      pose proof (pay_read asegs _ D payload ci PAYC ltac:(lia)) as RDP0. fold (bz payload ci) in RDP0.
      pose proof (bz_range payload ci PAYR) as BZ0.
      zs. cbv beta. rewrite (bz_val payload ci PAYR).
      zs. rewrite swrap32_small by lia. zs. zs. zs.
      setreg 22 (Z_to_bv 64 (hold + bz payload ci * 2 ^ bits)) ltac:(rewrite shl_byte by lia; f_equal; lia).
      pose proof (pull_bound hold bits (bz payload ci) ltac:(lia) HOLD BZ0) as PB1.
      zs. zbr0 K2.
      +
        zs. zs. zs.
        setreg 14 (Z_to_bv 64 (D + (ci + 1))) ltac:(f_equal; lia).
        eapply TAIL; lia.
      +
        assert (CIN2 : ci + 2 <= n) by lia.
        lazymatch goal with MUx : munch _ m1 m' |- _ =>
          destruct (unp_check_mu asegs _ _ _ _ _ (D + ci + 1) 1 UNP MUx DJP ltac:(lia) ltac:(lia) ltac:(lia) (mod8_room1 _)) as (b1 & RDB1 & CK1) end.
        zs. zs. zs. rewrite sxb_sval.
        ck_branchJ 16 0x970a8 CK1.
        pose proof (pay_read asegs _ D payload (ci + 1) PAYC ltac:(lia)) as RDP1. fold (bz payload (ci + 1)) in RDP1.
        replace (D + (ci + 1)) with (D + ci + 1) in RDP1 by lia.
        pose proof (bz_range payload (ci + 1) PAYR) as BZ1.
        zs. cbv beta. rewrite (bz_val payload (ci + 1) PAYR).
        zs. zs. zs. zs.
        setreg 22 (Z_to_bv 64 (hold + bz payload ci * 2 ^ bits + bz payload (ci + 1) * 2 ^ (bits + 8))) ltac:(rewrite shl_byte by lia; f_equal; lia).
        setreg 14 (Z_to_bv 64 (D + (ci + 2))) ltac:(f_equal; lia).
        pose proof (pull2_bound hold bits (bz payload ci) (bz payload (ci + 1)) ltac:(lia) HOLD BZ0 BZ1) as PB2.
        zs. zs. zs.
        eapply TAIL; lia.
  Qed.
End P.
End CANSEC1.
End IfA_distb.

Module IfA_lit.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv InflateInvTabAndInflateInv.InflateInvTab.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfATables ItAKit
  U2AArrAnd3More.IfAPure IfA_base IfAKit IfAStore.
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
  Notation ST := (fms SP Zs S D n OB osz lb la da gp tp FR fc).
  Notation INV m v0 v24 v48 v56 fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m v0 v24 v48 v56 sd id ni ai no ao msg mode hw bw fo).

  Definition at_latch (ci' co' hold' bits' : Z) : machine_state -> Prop :=
    fun ms' => exists (m' : amem) (x1 x6 x10 x11 x13 x15 x16 x21 v0 v24 v48 v56 : word) (fo' : Z -> Z),
      ms' = ST x1 x6 x10 x11 x13 x15 x16 x21 ci' co' hold' bits' 0x96eac m' /\ INV m' v0 v24 v48 v56 fo'.

  Lemma if_lit : forall (m : amem) (v0 v24 v48 v56 : word) (fo : Z -> Z) (x1 x6 x10 x13 x15 x16 x21 : word) (ci co hold bits k : Z),
    INV m v0 v24 v48 v56 fo ->
    0 <= k < na -> code_val (rdL k) < 256 -> 0 <= co -> co + 258 <= osz ->
    evtF asegs RNG (at_latch ci (co + 1) hold bits)
      (ST x1 x6 x10 (Z_to_bv 64 (la + 4 * k)) x13 x15 x16 x21 ci co hold bits 0x96e78 m).
  Proof using All.
    intros until k. intros INV0 HK HV CO0 CO258.
    open_fctx CX. open_finv INV0. unfold fms, at_latch.
    clear ZSD WSZ WNX WIN TOKL TOKD SANE FWR WH WN BO0 DB LB Z0 ZL S0 SL D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2 SHZ DJZ SHS DJS RZ RSZ RS RSS.
    assert (TLC : bytes_at asegs m la (u32s (fws rdL (Z.to_nat na)))).
    { eapply bytes_at_transport; [exact TLB| exact MU|]. rewrite u32s_length, fws_length.
      replace (Z.of_nat (4 * Z.to_nat na)) with (4 * na) by lia. exact DJTL. }
    pose proof (TLR k HK) as RK. pose proof (code_val_range (rdL k)) as RCV.
    pose proof (code_read_val asegs m la (fws rdL (Z.to_nat na)) k (rdL k) TLC (f32arr_nth rdL (Z.to_nat na) k ltac:(lia)) ltac:(lia) RK) as RDV.
    zrunb [0x96e9c]. rewrite zx16_small by lia. zs. zs.
    f8_open_at OUT co C EC CH CC.
    zs.
    f8_close_at CH CC EC (code_val (rdL k)) OUT'; [rewrite unsigned_lit by lia; reflexivity|].
    zs. subst C. setreg 17 (Z_to_bv 64 (OB + (co + 1))) ltac:(f_equal; lia).
    pose proof (fupd8_range fo co (code_val (rdL k)) osz FOR ltac:(lia)) as FOR'.
    apply evtF_done. eexists. do 12 eexists. exists (fupd8 fo co (code_val (rdL k))).
    split; [unfold fms; reflexivity|]. close_finv.
  Qed.
End P.
End CANSEC1.
End IfA_lit.
