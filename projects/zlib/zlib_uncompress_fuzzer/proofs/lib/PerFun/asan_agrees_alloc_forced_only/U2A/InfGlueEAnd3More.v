(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfAIface.v, SHA-256
   62042fd097f3543520240c7ab9e5d84d6e9d9553a7581fb42f55749ae57d68dd and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2AIfaceS.v, SHA-256
   b80b72af8c97c2eacdc117feccccc34a15374573d7beee4977fd67ceb9eb9852 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/AdlUIface.v, SHA-256
   490c21e1826651dc5c929eaab92f3a675c0261af7c284163a13ebab3a9e46c37 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfAGlue_p04.v, SHA-256
   8b58492eb5270c30eba05de637b784dddb4a48b44e6445d052524a1d8367d49c and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_w7tab.v, SHA-256
   6297c9a4aceb6b60c19cc6a4cf72d059c210edba8e47233ad2cf40d1a2243e0b and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfAGlueE.v, SHA-256
   24de1ea881d39cac8b8e678e7abed0ca440a6680b93477e5cd0036e57315b564 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_cldone_base.v, SHA-256
   a3e9037ec981f85d9b493c428b8aecde96bbb55d3239951f0e56baad1aee599f; 7 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfAGlueEAnd6More.v, SHA-256
   d9632cba298eafee767f0b2c7efccb025eab915d56783d97d55b50fe3ead85a7; 4 modules of that file joined in this one; lemmas,
   definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfGlueEAnd3More.v, SHA-256
   4c9d31597336eebef5cfcb4900fa8f59b875d2814a9fede4949dde2b67ddc895 and
   projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U1A/InfAIface.v, SHA-256
   9ac9a1ab44cd2380585aa5245ccbfc09d20b953763c053472cd798011ce084cc; with the module paths and addresses of this target;
   the harness may hold a fake stack frame of class 0 when inflate asks for one, as in the second file. *)
(* 4 modules, each named after the file that it was; other files name them InfGlueEAnd3More.<module>: InfAIface,
   InfAGlue_p04, InfAGlueE, InfA_cldone_base. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Fpu Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  RegsEquivAnd2More
  MachineStepsAndNumberGoals SysStepAndMonadX ITree Nodes Decode Arr MemAnd3More LiaTuning ZifyLit
  MachineSteps_FastStepsAndStepDiet MachineSteps_MStateAndPropExec Cells InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  STree AsanCtrl AsanEmbed AsanProgDepsAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  ITreeA
  NodesAAndSysStepF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  Stdio_kitAndRtCells MonadFAndAProto ABase AsanStatementsAndWalkKit AsanStatementsAndWalkKit_facts.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck Require C7_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.zshared Require C8_Iface_general KitCore_general
  AsanStatementsAndWalkKit_general.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AArrAnd3More
  U2AObj
  U2IfaceAnd2More InfABase U2ABlobAndU2AStore U2cA_glue U2AShadow U2GlueAndU2Client InfPure_entryAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Kept Require ABase
  AMalloc_iface.

Module InfAIface.
(* inflate_state arrays at their 1.4 offsets (lens 168, work 808, codes 1384, sane 7160; 1.3.1: 152, 792, 1368, 7144) *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  MemAnd3More.Bytes.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.AsanProgDeps.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
Import MonadFAndAProto.AProto
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.

Import C7_Iface.ABase.
Import C8_Iface_general.ABase KitCore_general.ABase AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit_facts.AUri_kit AsanStatementsAndWalkKit_general.AUri_kit
  AsanStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AArrAnd3More.U2AArr
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
    U2IfaceAnd2More.U2AIface
  InfABase.
Import SFW1_lemmasAnd2More.DrvAgree STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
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

Definition M2 (cx : ictx) (st : ist) : Z := Wm cx st * 134217728 + (c_n cx - t_cin st).
Definition M2e (cx : ictx) : Z := c_W0 cx * 134217728 + (c_n cx - c_cin0 cx).

Definition RA_UW_ZALLOC : Z := 0x93750.
Definition INF_STACK : Z := 672 + 4096 + 4096.

Section CANSEC1. Context {rc : runConstT}.
Section Stmt.
Variable AI : AMallocIface.
Notation CI := (aci AI).
Variable rng_fs : alayout -> footprint -> Prop.

Definition inf_emem (cx : ictx) (Zs : Z) (st : ist) (lf cf wf fo : Z -> Z) (payload : list Z)
    (zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad : word) (m : amem) : Prop :=
  let S := c_p cx in let D := c_q cx in let n := c_n cx in let OB := c_ob cx in let osz := c_osz cx in
     rw_cells asegs m Zs (strm_cells (Z_to_bv 64 (D + t_cin st)) (Z_to_bv 64 (n - t_cin st)) zti (Z_to_bv 64 (OB + t_cout st))
                                     (Z_to_bv 64 (osz - t_cout st)) zto zmsg (Z_to_bv 64 S) (Z_to_bv 64 A_ZCALLOC) (Z_to_bv 64 A_ZCFREE)
                                     zopq zdt zadl zres zp1 zp2 zp3)
  /\ rw_cells asegs m S (istate_cells (Z_to_bv 64 Zs) (Z_to_bv 64 (t_mode st)) (Z_to_bv 64 (t_last st)) (Z_to_bv 64 5) havedict
                                       (Z_to_bv 64 (t_flags st)) dmax check total (Z_to_bv 64 0) (Z_to_bv 64 15) (Z_to_bv 64 (wsz cx))
                                       (Z_to_bv 64 (t_whave st)) (Z_to_bv 64 (t_wnext st)) (Z_to_bv 64 (c_w cx))
                                       (Z_to_bv 64 (t_hold st)) (Z_to_bv 64 (t_bits st))
                                       (Z_to_bv 64 (t_length st)) (Z_to_bv 64 (t_offset st)) (Z_to_bv 64 (t_extra st))
                                       (Z_to_bv 64 (cp_addrA S (t_lc st))) (Z_to_bv 64 (cp_addrA S (t_dc st)))
                                       (Z_to_bv 64 (t_lb st)) (Z_to_bv 64 (t_db st)) (Z_to_bv 64 (t_ncode st)) (Z_to_bv 64 (t_nlen st))
                                       (Z_to_bv 64 (t_ndist st)) (Z_to_bv 64 (t_shave st)) (Z_to_bv 64 (S + 1384 + 4 * t_nx st)))
  /\ f16arr asegs m (S + 168) 320 lf /\ f16arr asegs m (S + 808) 288 wf /\ f32arr asegs m (S + 1384) 1444 cf
  /\ rw_cells asegs m (S + 7160) (itail_cells (Z_to_bv 64 1) back was pad)
  /\ f8arr asegs m OB (Z.to_nat osz) fo
  /\ bytes_at asegs m D (map (Z_to_bv 8) payload)
  /\ inf_arr_ok cx wf fo
  /\ (exists obr, rw_cells asegs m (OB + osz) [CB (Z.to_nat (262144 - osz)) obr])
  /\ (c_w cx <> 0 -> exists fw, f8arr asegs m (c_w cx) (Z.to_nat 32768) fw).

Definition inf_objs (RNG : footprint) (LB : list ablock) (cx : ictx) (Fu Zs : Z) (payload : list Z) (m : amem) : Prop :=
  let S := c_p cx in let D := c_q cx in let n := c_n cx in let OB := c_ob cx in let osz := c_osz cx in let Wd := c_w cx in
     strm_home LB Fu Zs /\ strm_sh RNG m Fu Zs
  /\ (exists ps, In (HB ps S 7176) LB /\ ((exists pd, In (HB pd D n) LB /\ 0 < n /\ pd <> ps) \/ (n = 0 /\ D = 0x60aca0)))
  /\ (Wd = 0 \/ exists pw, In (HB pw Wd 32768) LB)
  /\ atmost1_c0 LB
  /\ OB = A_OUTBUF /\ 1 <= osz <= 262144 /\ (exists iv, In iv CI /\ fst iv <= OB /\ OB + 262144 <= snd iv)
  /\ shadow_bytes m (Z.shiftr OB 3 + 2147450880) (Z.shiftr OB 3 + 2147450880 + 32768) (fun _ => 0)
  /\ rng RNG OB 262144 /\ rng RNG (Z.shiftr OB 3 + 2147450880) 32768
  /\ 1 <= D /\ 0 <= n < 67108864 /\ D mod 16 = 0 /\ Forall (fun c => 0 <= c < 256) payload /\ Z.of_nat (length payload) = n
  /\ unpoisoned m D (D + n) /\ rng RNG D n /\ rng RNG (Z.shiftr D 3 + 2147450880) (n / 8 + 1)
  /\ u2_tabsh m
  /\ atmost1_c2 LB
  /\ (forall b, In b LB -> ablk (ab_addr b) (ab_addr b + ab_size b))
  /\ (exists iv, In iv CI /\ fst iv <= 141376 /\ 152288 <= snd iv)
  /\ (exists iv, In iv CI /\ fst iv <= 149216 /\ 149568 <= snd iv)
  /\ (Wd <> 0 -> D + n <= Wd \/ Wd + 32768 <= D).

Definition inf_ret (L : alayout) (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (stA : astate) (LB : list ablock) (cx : ictx) (Fu Zs lo : Z) (payload : list Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (rcode : Z) (st' : ist) (lf' cf' wf' fo' : Z -> Z)
                    (zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad : word)
                    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : amem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rcode) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom asegs)
    /\ 0 <= rcode < 18446744073709551616
    /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
    /\ AHEAP AI L RNG stA LB m'
    /\ client_agree AI LB (bv_unsigned sp) (inf_WR cx (ILAY (bv_unsigned sp) 0 Zs 0 lo)) m m'
    /\ inf_objs RNG LB cx Fu Zs payload m'
    /\ ainv cx st' lf' cf' /\ t_mode st' <> MEM
    /\ inf_emem cx Zs st' lf' cf' wf' fo' payload zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad m'
    /\ (rcode = 0 -> M2 cx st' < M2e cx) /\ Wm cx st' <= c_W0 cx.

Definition inf_retW (L : alayout) (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (s : APS) (LB : list ablock) (cx : ictx) (Fu Zs lo : Z) (payload : list Z) (m : amem)
    (r : option AsanCtrl.aptr) (s' : APS) (RNG' : footprint) : machine_state -> Prop :=
  fun ms' => fp_le RNG RNG' /\ aps_rest s' = aps_rest s /\
    match r with
    | None => False
    | Some pw => exists (Wd : Z),
        Wd mod 16 = 0 /\ ablk Wd (Wd + 32768) /\
        inf_ret L RNG' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (aps_m s') (HB pw Wd 32768 :: LB) (with_win cx Wd) Fu Zs lo payload m ms'
    end.

Definition inflate_stmtA (haswin : bool) : Prop :=
  forall (L : alayout) (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem)
         (s : APS) (LB : list ablock) (cx : ictx) (Fu Zs lo : Z) (payload : list Z) (st : ist) (lf cf wf fo : Z -> Z) (tr : list Z)
         (zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad : word),
  AHEAP AI L RNG (aps_m s) LB m ->
  inf_objs RNG LB cx Fu Zs payload m ->
  (if haswin then c_w cx <> 0 else c_w cx = 0) ->
  ainv cx st lf cf -> t_mode st <> MEM -> c_cin0 cx = t_cin st -> c_cout0 cx = t_cout st -> c_W0 cx = Wm cx st ->
  inf_emem cx Zs st lf cf wf fo payload zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad m ->
  u2_img m ->
  stk asegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - INF_STACK ->
  bv_unsigned sp mod 16 = 0 -> bv_unsigned sp + 16 < al_top L ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 Zs -> a1 = Z_to_bv 64 0 ->
  4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC ->
  (haswin = false ->
     uchain m (al_top L) AMALLOC_PC (bv_unsigned sp) (bv_unsigned s0) (Nat.pred UDEPTH) tr /\ (length tr <= 27)%nat
     /\ In (AMALLOC_PC :: RA_UW_ZALLOC :: bv_unsigned ra :: tr) (al_U L) /\ bv_unsigned sp + 16 <= bv_unsigned s0) ->
  rng RNG lo (al_top L - lo) -> rng_aimg RNG -> rng_aimg_sh RNG -> rng_fs L RNG ->
  aps_ok L s ->
  evtF asegs RNG
    (fun ms1 =>
         inf_ret L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (aps_m s) LB cx Fu Zs lo payload m ms1
      \/ (haswin = false /\
          implMA RNG (amalloc_M 32768) s
                 (inf_retW L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc s LB cx Fu Zs lo payload m) ms1))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 A_INFLATE) fc None m (seg_rom asegs)).

End Stmt.
End CANSEC1.
End InfAIface.

Module InfAGlue_p04.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
Import RegsEquivAnd2More.Frame Arr MemAnd3More.Bytes.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem
  SysStepAndMonadX.SysStep.
Import AsanEmbed.
Import StepFAndExecF.ExecF Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import C7_Iface.ABase.
Import KitCore_general.ABase AsanStatementsAndWalkKit.AMalloc_iface.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AArrAnd3More.U2AArr
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2ABlobAndU2AStore.U2ABlob U2AArrAnd3More.UwAKit
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2cA_glue
  U2IfaceAnd2More.U2AIface InfABase.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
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

Section Out.
Variable segs : list Segment.

Lemma out_open : forall m OB osz fo k j,
  f8arr segs m OB (Z.to_nat osz) fo -> 0 <= k -> 0 <= j -> k + j <= osz ->
  exists b1 b2 b3, rw_cells segs m OB [CB (Z.to_nat k) b1] /\ rw_cells segs m (OB + k) [CB (Z.to_nat j) b2]
                   /\ rw_cells segs m (OB + k + j) [CB (Z.to_nat (osz - k - j)) b3].
Proof.
  intros m OB osz fo k j [HB HW] K0 J0 KJ. rewrite length_map, length_seq in HW.
  apply (blob_split3 segs m OB osz (map (fun i => Z_to_bv 8 (fo (Z.of_nat i))) (seq 0 (Z.to_nat osz))) k j); [| exact K0| exact J0| exact KJ].
  split; [split|].
  - cbn. split; [rewrite length_map, length_seq; reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact HB.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact HW.
Qed.

Lemma out_close : forall m OB osz k j b1 b2 b3,
  0 <= k -> 0 <= j -> k + j <= osz ->
  rw_cells segs m OB [CB (Z.to_nat k) b1] -> rw_cells segs m (OB + k) [CB (Z.to_nat j) b2] ->
  rw_cells segs m (OB + k + j) [CB (Z.to_nat (osz - k - j)) b3] ->
  exists fo', f8arr segs m OB (Z.to_nat osz) fo' /\ forall i, 0 <= fo' i < 256.
Proof.
  intros m OB osz k j b1 b2 b3 K0 J0 KJ H1 H2 H3.
  pose proof (blob_join3 segs m OB osz k j b1 b2 b3 K0 J0 KJ H1 H2 H3) as X.
  exact (f8arr_of_blob segs m OB (Z.to_nat osz) _ X).
Qed.

Lemma bytes_at_mid : forall m A bs k j, bytes_at segs m A bs -> (k + j <= length bs)%nat ->
  bytes_at segs m (A + Z.of_nat k) (firstn j (skipn k bs)) /\ length (firstn j (skipn k bs)) = j.
Proof.
  intros m A bs k j H Hk.
  rewrite <- (firstn_skipn k bs) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn, Nat.min_l in H by lia.
  rewrite <- (firstn_skipn j (skipn k bs)) in H. apply bytes_at_app in H. destruct H as [H _].
  split; [exact H|]. rewrite length_firstn, length_skipn. lia.
Qed.

Lemma out_write : forall m OB N fo i bs,
  f8arr segs m OB N fo -> 0 <= i < Z.of_nat N -> length bs = 1%nat ->
  exists fo', f8arr segs (write_to_mem m (wa (OB + i)) bs) OB N fo' /\ forall j, 0 <= fo' j < 256.
Proof.
  intros m OB N fo i bs H Hi HL. destruct bs as [|b [|c bs]]; try discriminate HL. unfold f8arr in H.
  pose proof (u8arr_write segs m OB _ i b H ltac:(rewrite length_map, length_seq; exact Hi)) as [HB HW].
  rewrite upd_length, length_map, length_seq in HW.
  apply (f8arr_of_blob segs _ OB N (upd (map (fun k => Z_to_bv 8 (fo (Z.of_nat k))) (seq 0 N)) (Z.to_nat i) b)).
  split; [split|].
  - cbn. split; [rewrite upd_length, length_map, length_seq; reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact HB.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact HW.
Qed.
End Out.

Section CANSEC1. Context {rc : runConstT}.
Lemma pay_out_sep : forall cx ly AI RNG LB, inf_ctx cx ly AI RNG LB ->
  exists c : Z, 0 <= c <= 1 /\ c_q cx + c_n cx <= 6335680 + c * 2^48 /\ 6597824 <= c_q cx + (1 - c) * 2^48.
Proof.
  intros cx ly AI RNG LB CTX. unfold inf_ctx in CTX.
  destruct CTX as (_ & _ & (ps & _ & PD) & REST).
  assert (LBA : forall b, In b LB -> ablk (ab_addr b) (ab_addr b + ab_size b)).
  { repeat (let X := fresh in destruct REST as [X REST]). exact REST. }
  atop_facts.
  destruct PD as [(pd & PDI & NP & _)|(N0 & DE)].
  - pose proof (ablk_lin _ _ (LBA _ PDI)) as (A1 & A2 & A3 & A4). cbn [ab_addr ab_size] in *. unfold AIMG_HI in A1. exists 1. lia.
  - exists 0. rewrite N0, DE. lia.
Qed.

Lemma blk_hull : forall (m : word -> option byte) RNG A n RLO RHI,
  ablk A (A + n) -> 0 <= n ->
  RLO mod 4096 = 0 -> RHI mod 4096 = 0 -> RLO + 64 <= A -> A + n + 64 <= RHI ->
  rng RNG (shad RLO) (shlen (RHI - RLO)) -> wr_at asegs m (shad RLO) (shlen (RHI - RLO)) ->
  let WLO := A / 64 * 64 in let WHI := (A + n + 63) / 64 * 64 in
  (WLO <= A /\ A + n <= WHI /\ WLO mod 64 = 0 /\ WHI mod 64 = 0 /\ 0 <= WLO /\ WHI <= KEND)
  /\ rng RNG (shad WLO) (shad WHI - shad WLO) /\ wr_at asegs m (shad WLO) (shad WHI - shad WLO).
Proof.
  intros m RNG A n RLO RHI WB N0 R1 R2 R3 R4 RR RW WLO WHI.
  pose proof (ablk_lin _ _ WB) as (WB1 & WB2 & WB3 & WB4). unfold AIMG_HI in WB1. atop_facts.
  assert (A1 : WLO <= A /\ A - 64 < WLO /\ WLO mod 64 = 0) by (subst WLO; Z.div_mod_to_equations; lia).
  assert (A2 : A + n <= WHI /\ WHI < A + n + 64 /\ WHI mod 64 = 0) by (subst WHI; Z.div_mod_to_equations; lia).
  split; [unfold KEND; lia|].
  unfold shlen in *. rewrite !shad_div. rewrite shad_div in RR, RW. rewrite Z.shiftr_div_pow2 in RR, RW by lia. change (2^3) with 8 in RR, RW.
  split.
  - eapply rng_sub'; [exact RR|]. Z.div_mod_to_equations. lia.
  - eapply wr_at_sub; [exact RW|..]; Z.div_mod_to_equations; lia.
Qed.
End CANSEC1.
End InfAGlue_p04.

Module InfAGlueE.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  MemAnd3More.Bytes.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.AsanProgDeps.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
Import MonadFAndAProto.AProto
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.

Import C7_Iface.ABase.
Import KitCore_general.ABase AsanStatementsAndWalkKit_general.AMalloc_iface AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AShadow U2AArrAnd3More.U2AArr
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
    U2IfaceAnd2More.U2AIface
  U2GlueAndU2Client.U2AGlue InfABase InfAIface InfPure_entryAnd3More.InfPure.
Import SFW1_lemmasAnd2More.DrvAgree STRW_memsetAndRunDraw.RunDraw.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Kept.ABase
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Kept.AMalloc_iface.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Notation in_ranges := NodesAAndSysStepF.NodesA.in_ranges.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma leave_progress : forall cx st lf cf,
  sinv cx st lf cf -> 0 <= c_cin0 cx <= c_n cx -> c_n cx < 67108864 ->
  (c_n cx - c_cin0 cx <> c_n cx - t_cin st \/ t_out st <> c_osz cx - t_cout st) -> M2 cx st < M2e cx.
Proof.
  intros cx st lf cf (R & _ & P & _) C0 NR H. unfold IDefs.RNG in R. cbv zeta in R. unfold PROG in P. unfold M2, M2e, Wm in *.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & _).
  destruct P as (P1 & P2 & P3). destruct P3 as [P3|[P3 _]]; lia.
Qed.
Lemma leave_wm : forall cx st lf cf, sinv cx st lf cf -> Wm cx st <= c_W0 cx.
Proof.
  intros cx st lf cf (R & _ & P & _). unfold IDefs.RNG in R. cbv zeta in R. unfold PROG, Wm in *.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & _). destruct P as (P1 & _). lia.
Qed.
Lemma ainv_of_sinv : forall cx st lf cf, sinv cx st lf cf -> ainv cx st lf cf.
Proof. intros cx st lf cf (R & W & _ & M). split; [exact R| split; [exact W| exact M]]. Qed.

Lemma shr3_lin8 : forall X, 0 <= X -> X mod 8 = 0 -> exists q, Z.shiftr X 3 = q /\ 8 * q = X.
Proof. intros X H0 H8. exists (Z.shiftr X 3). split; [reflexivity|]. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. Qed.

Section CANSEC1. Context {rc : runConstT}.
Section AI.
Variable AI : AMallocIface.
Notation CI := (aci AI).
Notation FB0 F := (mkABlock (ABFake 0) F 64).

Lemma inf_client_outside : forall L RNG st LB m F FLG lo SP a,
  AHEAP AI L RNG st (FB0 F :: LB) m ->
  (forall b, In b LB -> ablk (ab_addr b) (ab_addr b + ab_size b)) ->
  ablk F (F + 64) -> F mod 8 = 0 ->
  ablk FLG (FLG + 1) ->
  (forall b, In b (FB0 F :: LB) -> FLG + 1 <= ab_addr b \/ ab_addr b + ab_size b <= FLG) ->
  ~ in_ranges CI FLG ->
  ATOP + 4096 <= lo -> lo <= SP ->
  aclient_addr CI LB SP a ->
  ~ (lo <= a < SP) /\ ~ (F <= a < F + 64) /\ ~ (Z.shiftr F 3 + 2147450880 <= a < Z.shiftr F 3 + 2147450880 + 8) /\ a <> FLG.
Proof.
  intros L RNG st LB m F FLG lo SP a AH LBH FH F8 GH GBL GCI LOC LOSP Ha.
  pose proof (ablk_lin _ _ FH) as (FHa & FHb & FHc & FHd). unfold AIMG_HI in FHa.
  pose proof (ablk_lin _ _ GH) as (GHa & GHb & GHc & GHd). unfold AIMG_HI in GHa.
  assert (BB : forall b, In b LB -> AIMG_HI <= ab_addr b /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP).
  { intros b Hb. apply (AI_block_bounds AI _ _ _ _ _ b AH). right. exact Hb. }
  assert (NFB : ~ In (FB0 F) LB).
  { pose proof (AI_blocks_nodup AI _ _ _ _ _ AH) as ND. inversion ND as [|x l NI0 N3]. exact NI0. }
  assert (BLK : forall b, In b LB -> ab_addr b + ab_size b <= F \/ F + 64 <= ab_addr b).
  { intros b Hb.
    pose proof (AI_blocks_disjoint AI _ _ _ _ _ (FB0 F) b AH ltac:(left; reflexivity) ltac:(right; exact Hb)
                  ltac:(intros E; apply NFB; rewrite E; exact Hb)) as D. cbn [ab_addr ab_size] in D. lia. }
  atop_facts.
  assert (SHB : KLS <= Z.shiftr F 3 + 2147450880 /\ Z.shiftr F 3 + 2147450880 + 8 <= 0x10007fff8000).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold KLS. Z.div_mod_to_equations. lia. }
  destruct Ha as [HSP|[(iv & Hiv & Hr)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
  -
    split; [lia|]. split; [lia|]. split; [unfold KLS in *; lia|]. lia.
  -
    pose proof (AI_aci_img AI iv Hiv) as X. unfold AIMG_HI in *. split; [lia|]. split; [lia|]. split; [unfold KLS in *; lia|].
    intros ->. apply GCI. exists iv. split; [exact Hiv| exact Hr].
  -
    pose proof (BLK _ Hb) as D. pose proof (LBH _ Hb) as LB1. pose proof (BB _ Hb) as (B1 & B2 & B3).
    split; [lia|]. split; [lia|].
    split; [intros X; eapply (ablk_clear_band _ _ a LB1); [unfold KLS in *; lia| exact Hr]|].
    pose proof (GBL b ltac:(right; exact Hb)). lia.
  -
    assert (A47 : 0 <= a' < 2^47).
    { destruct Ha' as [X|[(iv & Hiv & Hr)|(c & FA & fn & Hb' & Hr)]];
        [lia| pose proof (AI_aci_img AI iv Hiv); pose proof (AI_aci_lo AI iv Hiv); unfold AIMG_HI in *; lia
        | pose proof (BB _ Hb') as BX; cbn [ab_addr ab_size] in BX; unfold AIMG_HI in *; lia]. }
    assert (OUTF : ~ (F <= a' < F + 64)).
    { destruct Ha' as [X|[(iv & Hiv & Hr)|(c & FA & fn & Hb' & Hr)]];
        [lia| pose proof (AI_aci_img AI iv Hiv); unfold AIMG_HI in *; lia|].
      pose proof (BLK _ Hb') as D. cbn [ab_addr ab_size] in D. lia. }
    pose proof (shad_in_band a' A47) as SB.
    split; [unfold KLS in *; lia|].
    split; [intros X; eapply (ablk_clear_band _ _ _ FH); [| exact X]; unfold KLS in *; lia|].
    split; [rewrite shad_div in *; unfold ASHOFF in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
            clear - A47 OUTF F8 FHa FHb; Z.div_mod_to_equations; lia|].
    intros X. apply (ablk_clear_band _ _ (shad a') GH); [unfold KLS in *; lia| lia].
Qed.


Lemma aheap_pres_f16arr : forall LB SP m m' A n f,
  aheap_pres CI LB SP m m' -> f16arr asegs m A n f -> aclient_range CI LB SP A (2 * Z.of_nat n) -> f16arr asegs m' A n f.
Proof.
  intros LB SP m m' A n f HP [HB HW] HR. unfold f16arr, u16arr. rewrite fws_length in *. split.
  - eapply aheap_pres_bytes_at; [exact HP| exact HB|]. rewrite u16s_length, fws_length.
    replace (Z.of_nat (2 * n)) with (2 * Z.of_nat n) by lia. exact HR.
  - eapply aheap_pres_wr_at; [exact HP| exact HW| exact HR].
Qed.
Lemma aheap_pres_f32arr : forall LB SP m m' A n f,
  aheap_pres CI LB SP m m' -> f32arr asegs m A n f -> aclient_range CI LB SP A (4 * Z.of_nat n) -> f32arr asegs m' A n f.
Proof.
  intros LB SP m m' A n f HP [HB HW] HR. unfold f32arr, u32arr. rewrite fws_length in *. split.
  - eapply aheap_pres_bytes_at; [exact HP| exact HB|]. rewrite u32s_length, fws_length.
    replace (Z.of_nat (4 * n)) with (4 * Z.of_nat n) by lia. exact HR.
  - eapply aheap_pres_wr_at; [exact HP| exact HW| exact HR].
Qed.
Lemma aheap_pres_f8arr : forall LB SP m m' A n f,
  aheap_pres CI LB SP m m' -> f8arr asegs m A n f -> aclient_range CI LB SP A (Z.of_nat n) -> f8arr asegs m' A n f.
Proof.
  intros LB SP m m' A n f HP [HB HW] HR. unfold f8arr, u8arr. rewrite length_map, length_seq in *. split.
  - eapply aheap_pres_bytes_at; [exact HP| exact HB|]. rewrite length_map, length_seq. exact HR.
  - eapply aheap_pres_wr_at; [exact HP| exact HW| exact HR].
Qed.
Lemma sh_pres_range : forall LB SP m m' s1 s2 f,
  aheap_pres CI LB SP m m' -> aclient_range CI LB SP s1 (s2 - s1) ->
  shadow_bytes m s1 s2 f -> shadow_bytes m' s1 s2 f.
Proof.
  intros LB SP m m' s1 s2 f HP HR SBm. pose proof SBm as (A & B & _).
  eapply shadow_bytes_agree; [exact SBm|]. intros s Hs.
  destruct (HP s ltac:(lia) ltac:(eapply aclient_range_addr; [exact HR| lia])) as [E _]. exact E.
Qed.
Lemma shadow_bytes_magree : forall (P : Z -> Prop) m m' s1 s2 f,
  magree asegs P m m' -> shadow_bytes m s1 s2 f -> (forall a, s1 <= a < s2 -> P a) -> shadow_bytes m' s1 s2 f.
Proof.
  intros P m m' s1 s2 f HP SB HR. pose proof SB as (A & B & _). eapply shadow_bytes_agree; [exact SB|].
  intros s Hs. destruct (HP s ltac:(lia) (HR s Hs)) as [E _]. exact E.
Qed.
Lemma acrS_fake : forall LB SP c F n lo hi, In (mkABlock (ABFake c) F n) LB -> F <= lo -> hi <= F + n -> aclient_range CI LB SP lo (hi - lo).
Proof. intros LB SP c F n lo hi H A B. left. right. right. exists c, F, n. split; [exact H| lia]. Qed.
Lemma acrS_block : forall LB SP b lo hi, In b LB -> ab_addr b <= lo -> hi <= ab_addr b + ab_size b -> aclient_range CI LB SP lo (hi - lo).
Proof. intros LB SP b lo hi H A B. right. left. exists b. split; [exact H| lia]. Qed.
Lemma acr_ci_sh : forall LB SP iv s1 s2, In iv CI -> 8 * (s1 - 2147450880) >= fst iv -> 8 * (s2 - 2147450880) <= snd iv ->
  aclient_range CI LB SP s1 (s2 - s1).
Proof. intros LB SP iv s1 s2 Hiv A B. right. right. right. left. exists iv. split; [exact Hiv|]. unfold ASHOFF. lia. Qed.
Lemma acr_ci : forall LB SP iv lo hi, In iv CI -> fst iv <= lo -> hi <= snd iv -> aclient_range CI LB SP lo (hi - lo).
Proof. intros LB SP iv lo hi Hiv A B. left. right. left. exists iv. split; [exact Hiv| lia]. Qed.

End AI.
End CANSEC1.
End InfAGlueE.

Module InfA_cldone_base.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl.
Import StepFAndExecF.ExecF Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.

Import C7_Iface.ABase.
Import KitCore_general.ABase AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AArrAnd3More.U2AArr
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
    U2IfaceAnd2More.U2AIface
  InfABase.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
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

Section CANSEC1. Context {rc : runConstT}.
(* CLDONE at 1.4, reached from the arm's bgeu and from CLNEXT's fall-through. Both paths keep a2 = nlen (the LENS codes
   argument of the inflate_table call), a4 = (S+156)sh, a5 = nlen + ndist, a7 = have, s10 = (S+152)sh, s11 = the input
   left; a6 differs (the have pointer on the arm path, lencode in the loop). *)
(* t6 = S+108 and slot 488 (v16) = (S+108)>>3 are pinned, not free. The lens[256] = 0 exit (-> BADMODE -> DISP) reloads
   t2 t3 t4 but not t6, and KBADMODE / DISP need t6 = S+108 (DISP reads it). The codelens arm never writes slot 488, and
   LEN (reached from the DISTS return) reads it. *)
Definition CLDONE_MS (cx : ictx) (ly : ilay) (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (st : ist)
    (x5 x6 x7 x11 x13 x16 x22 x23 x28 x29 : word) (m : amem) : machine_state :=
  (MS (mkR (Z_to_bv 64 (c_p cx + 8)) (Z_to_bv 64 (l_SPA ly)) gp tp x5 x6 x7 (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly)) (Z_to_bv 64 (l_F0 ly))
             x11 (Z_to_bv 64 (t_nlen st)) x13 (Z_to_bv 64 (Z.shiftr (c_p cx + 156) 3 + 2147450880)) (Z_to_bv 64 (t_nlen st + t_ndist st)) x16 (Z_to_bv 64 (t_shave st))
             (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 (t_bits st)) (Z_to_bv 64 (t_hold st)) (Z_to_bv 64 2147450880)
             x22 x23 (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly))
             (Z_to_bv 64 (Z.shiftr (c_p cx + 152) 3 + 2147450880)) (Z_to_bv 64 (c_n cx - t_cin st)) x28 x29 (Z_to_bv 64 (Z.shiftr (c_p cx + 8) 3 + 2147450880)) (Z_to_bv 64 (c_p cx + 108)))
        FR (Z_to_bv 64 0x8f628) fc None m (seg_rom asegs)).

Section K.
Variables (cx : ictx) (ly : ilay).
Variable AI : AMallocIface.
Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

Definition cldone_stmtA : Prop :=
  forall (st : ist) (lf cf wf fo : Z -> Z) (v0 v240 j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
         (x5 x6 x7 x11 x13 x16 x22 x23 x28 x29 : word) (m : amem),
    inf_ctx cx ly AI RNG LB ->
    Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = CODELENS -> t_nlen st + t_ndist st <= t_shave st -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    inf_vis cx ly st lf cf wf fo payload
            v0 (Z_to_bv 64 (c_osz cx - t_cout st)) (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3))
            v240 (Z_to_bv 64 (Z.shiftr (c_p cx + 148) 3 + 2147450880)) (Z_to_bv 64 (c_q cx + t_cin st)) j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m ->
    inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m ->
    KALL cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh (meas cx st) ->
    evtF asegs RNG POST (CLDONE_MS cx ly gp tp FR fc st x5 x6 x7 x11 x13 x16 x22 x23 x28 x29 m).
End K.
End CANSEC1.
End InfA_cldone_base.
