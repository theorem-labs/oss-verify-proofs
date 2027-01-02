(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12. Use the common fast path and table result. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/U2BIface_fit2_draft.v,
   SHA-256 4260b3564b71f067645f970a2227cf4e97838e7fe46138663a93dacc71c1dadd and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_tabs.v, SHA-256
   40a1ccc6fbda6a85873cb87a60350e75809c841e3b44b450f374bfa332bc0df5 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/ItB_glue.v, SHA-256
   5bbdc6a1edae45767ab9d62ec9e808846062aaaf5a3a8066f02dac8fddf4b4b0; 3 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/U2BIface_fit2And2More.v,
   SHA-256 3e3beee6c2e9e6d4b9550aaee286d28fbe2fc8990e6c2e03422f118cceba9207; 2 modules of that file joined in this one;
   loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/U2Iface_fit2AndIt_glue.v,
   SHA-256 dda5fed0589773ee67926b26261049c6fdd4df33afce361804ffb974a790462c; with the module paths of this target; the
   room for the output may be 0 bytes, since this harness can pass that length. *)
(* 2 modules, each named after the file that it was; other files name them U2Iface_fit2AndIt_glue.<module>:
   U2BIface_fit2, ItB_glue. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Fpu Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Stream Require Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  RegsEquivAnd2More
  MachineStepsAndNumberGoals SysStepAndMonadX ITree Nodes Decode Arr MemAnd3More LiaTuning ZifyLit
  MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  STree AsanCtrl AsanEmbed AsanProgDepsAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  ITreeA
  NodesAAndSysStepF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  Stdio_kitAndRtCells AProtoAnd2More ABase BothStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_Iface_general
  AsanStatementsAndWalkKit_general KitCore_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AArrAnd3More
  ItAPureAndItBridgeA U2AShadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  U2IfaceAnd2More It_baseAndIt_ldefs U2GlueAndU2Client.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.Kept Require ABase
  AMalloc_iface.

Module U2BIface_fit2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  MemAnd3More.Bytes.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.AsanProgDeps.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.AProto.

Import C8_Iface.AProto.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import C8_Iface_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
Import U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import ItAPureAndItBridgeA.ItAPure.
Import U2BObj U2IfaceAnd2More.U2BIface It_baseAndIt_ldefs.ItB_base.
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
Definition ITABLE_STACK : Z := 288 + 4096.
Definition IFAST_STACK : Z := 272.

Section Stmts.
Variable AI : AMallocIface.
Notation CI := (aci AI).

Definition itable_post (L : alayout) (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (st : astate) (LB : list ablock) (S lo : Z) (m : amem)
    (ty : codetype) (lf cf wf : Z -> Z) (lens_ofs codes nx bits : Z) (isd : bool)
    (strm mode last wrap havedict flags dmax check total head wbits wsize whave wnext window hold bits_ length_ offset extra
     lencode distcode lenbits distbits ncode nlen ndist have : word) : machine_state -> Prop :=
  fun ms' => let r := resA ty lf lens_ofs codes nx bits cf wf in
    exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (it_ret r)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
    /\ AHEAP AI L RNG st LB m'
    /\ client_agree AI LB (bv_unsigned sp) [(S + 136, S + 144); (S + 160, S + 168); (S + 808, S + 7160)] m m'
    /\ rw_cells bsegs m' S (istate_cells strm mode last wrap havedict flags dmax check total head wbits wsize whave wnext window hold bits_
                              length_ offset extra lencode distcode
                              (if isd then lenbits else Z_to_bv 64 (it_bits r)) (if isd then Z_to_bv 64 (it_bits r) else distbits)
                              ncode nlen ndist have (Z_to_bv 64 (S + 1384 + 4 * it_table r)))
    /\ f16arr bsegs m' (S + 168) 320 lf
    /\ f16arr bsegs m' (S + 808) 288 (arr_get (it_work r))
    /\ f32arr bsegs m' (S + 1384) 1444 (arr_get (it_tbl r))
    /\ Stream.Decode.table_status (it_ret r).

Definition itabs_client : Prop := exists iv, In iv CI /\ fst iv <= 149216 /\ 149568 <= snd iv.

Definition inflate_table_stmtA (rng_fs : alayout -> footprint -> Prop) : Prop :=
  forall (L : alayout) (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (ps : AsanCtrl.aptr) (S lo : Z)
         (ty : codetype) (lf cf wf : Z -> Z) (lens_ofs codes nx bits : Z) (isd : bool)
         (strm mode last wrap havedict flags dmax check total head wbits wsize whave wnext window hold bits_ length_ offset extra
          lencode distcode lenbits distbits ncode nlen ndist have : word),
  AHEAP AI L RNG st LB m ->
  atmost1_c2 LB ->
  (forall b, In b LB -> ablk (ab_addr b) (ab_addr b + ab_size b)) ->
  In (HB ps S 7176) LB ->
  itabs_client -> it_tabsh m -> u2_img m ->
  rw_cells bsegs m S (istate_cells strm mode last wrap havedict flags dmax check total head wbits wsize whave wnext window hold bits_
                        length_ offset extra lencode distcode lenbits distbits ncode nlen ndist have (Z_to_bv 64 (S + 1384 + 4 * nx))) ->
  (if isd then distbits else lenbits) = Z_to_bv 64 bits ->
  f16arr bsegs m (S + 168) 320 lf -> f16arr bsegs m (S + 808) 288 wf -> f32arr bsegs m (S + 1384) 1444 cf ->
  itc ty lf lens_ofs codes nx bits cf wf ->
  a0 = Z_to_bv 64 (cty ty) -> a1 = Z_to_bv 64 (S + 168 + 2 * lens_ofs) -> a2 = Z_to_bv 64 codes ->
  a3 = Z_to_bv 64 (S + 160) -> a4 = Z_to_bv 64 (if isd then S + 140 else S + 136) -> a5 = Z_to_bv 64 (S + 808) ->
  stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - ITABLE_STACK ->
  bv_unsigned sp mod 16 = 0 -> bv_unsigned sp + 16 < al_top L ->
  mem_inv bsegs m ->
  tp = Z_to_bv 64 ATP ->
  rng RNG lo (al_top L - lo) -> rng_aimg RNG -> rng_aimg_sh RNG -> rng_fs L RNG ->
  evtF bsegs RNG
       (itable_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc st LB S lo m ty lf cf wf lens_ofs codes nx bits isd
                    strm mode last wrap havedict flags dmax check total head wbits wsize whave wnext window hold bits_ length_ offset extra
                    lencode distcode lenbits distbits ncode nlen ndist have)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           FR (Z_to_bv 64 A_ITABLE) fc None m (seg_rom bsegs)).

Definition ctab_at (RNG : footprint) (m : amem) (A n : Z) (rd : Z -> Z) : Prop :=
  bytes_at bsegs m A (u32s (fws rd (Z.to_nat n))) /\ A mod 4 = 0 /\ 0 < A /\ 0 <= n /\ rng RNG A (4 * n)
  /\ (forall i, 0 <= i < n -> 0 <= rd i < 4294967296)
  /\ exists s1 s2, shadow_bytes m s1 s2 (fun _ => 0) /\ rng RNG s1 (s2 - s1)
                   /\ 2147446784 <= s1 /\ s2 <= 17594333495296
                   /\ s1 <= Z.shiftr A 3 + 2147450880 /\ Z.shiftr (A + 4 * n - 1) 3 + 2147450880 < s2.
Definition app_band (X k : Z) : Prop := X + k <= 2147446784 \/ 17594333495296 <= X.

Definition ifast_W (SP Zs S OB osz : Z) : list (Z * Z) :=
  [(SP - IFAST_STACK, SP); (Zs, Zs + 56); (S + 8, S + 12); (S + 96, S + 108); (OB, OB + osz)].

Definition ifast_post (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (Zs S D n OB osz lo : Z) (m : amem) (cin cout hold bits : Z)
    (zti zto zmsg zalloc zfree zopq zdt zadl zres zp1 zp2 zp3 : word)
    (strm last wrap havedict flags dmax check total head wbits wsize whave wnext window length_ offset extra
     lencode distcode lenbits distbits ncode nlen ndist have next : word) : machine_state -> Prop :=
  fun ms' => exists (cin' cout' hold' bits' mode' : Z) (fo' : Z -> Z) (zmsg' : word)
                    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : amem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch (ifast_W (bv_unsigned sp) Zs S OB osz) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
    /\ Stream.Decode.progress n osz cin cout bits cin' cout' hold' bits'
       (mode' = LEN \/ mode' = TYPE \/ mode' = BAD) Stream.Decode.Returned
       (rw_cells bsegs m' Zs (strm_cells (Z_to_bv 64 (D + cin')) (Z_to_bv 64 (n - cin')) zti (Z_to_bv 64 (OB + cout'))
                                        (Z_to_bv 64 (osz - cout')) zto zmsg' (Z_to_bv 64 S) zalloc zfree zopq zdt zadl zres zp1 zp2 zp3)
    /\ rw_cells bsegs m' S (istate_cells strm (Z_to_bv 64 mode') last wrap havedict flags dmax check total head wbits wsize whave wnext
                                         window (Z_to_bv 64 hold') (Z_to_bv 64 bits') length_ offset extra lencode distcode lenbits distbits
                                         ncode nlen ndist have next)
    /\ f8arr bsegs m' OB (Z.to_nat osz) fo' /\ (forall i, 0 <= i < osz -> 0 <= fo' i < 256)).

Definition inflate_fast_stmtA : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (Zs S D n OB osz Wd lo : Z)
         (cin cout hold bits out whave wnext lb db la na da nd : Z) (rdL rdD fo fw : Z -> Z) (payload : list Z)
         (zti zto zmsg zalloc zfree zopq zdt zadl zres zp1 zp2 zp3 : word)
         (strm last wrap havedict flags dmax check total head wbits length_ offset extra ncode nlen ndist have next : word)
         (back was pad : word),
  mem_inv bsegs m -> rt_got m -> rt_shbase m ->
  stk bsegs m lo (bv_unsigned sp) -> KHIGH <= lo -> lo <= bv_unsigned sp - IFAST_STACK -> bv_unsigned sp + 16 < KEND ->
  a0 = Z_to_bv 64 Zs -> a1 = Z_to_bv 64 out ->
  rw_cells bsegs m Zs (strm_cells (Z_to_bv 64 (D + cin)) (Z_to_bv 64 (n - cin)) zti (Z_to_bv 64 (OB + cout)) (Z_to_bv 64 (osz - cout))
                                  zto zmsg (Z_to_bv 64 S) zalloc zfree zopq zdt zadl zres zp1 zp2 zp3) ->
  rw_cells bsegs m S (istate_cells strm (Z_to_bv 64 LEN) last wrap havedict flags dmax check total head wbits
                                   (Z_to_bv 64 (if Wd =? 0 then 0 else 32768)) (Z_to_bv 64 whave) (Z_to_bv 64 wnext) (Z_to_bv 64 Wd)
                                   (Z_to_bv 64 hold) (Z_to_bv 64 bits) length_ offset extra (Z_to_bv 64 la) (Z_to_bv 64 da)
                                   (Z_to_bv 64 lb) (Z_to_bv 64 db) ncode nlen ndist have next) ->
  rw_cells bsegs m (S + 7160) (itail_cells (Z_to_bv 64 1) back was pad) ->
  Zs mod 8 = 0 -> S mod 16 = 0 ->
  shadow_bytes m (Z.shiftr Zs 3 + 2147450880) (Z.shiftr Zs 3 + 2147450880 + 14) (fun _ => 0) -> rng RNG Zs 112 ->
  rng RNG (Z.shiftr Zs 3 + 2147450880) 14 ->
  state_sh RNG m S ->
  ctab_at RNG m la na rdL -> ctab_at RNG m da nd rdD ->
  1 <= lb <= 15 -> 1 <= db <= 15 -> tab_ok LENS rdL lb na = true -> tab_ok DISTS rdD db nd = true ->
  bytes_at bsegs m D (map (Z_to_bv 8) payload) -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = n ->
  1 <= D -> D mod 8 = 0 -> 0 <= n < 67108864 -> unpoisoned m D (D + n) -> rng RNG D n -> rng RNG (Z.shiftr D 3 + 2147450880) (n / 8 + 1) ->
  f8arr bsegs m OB (Z.to_nat osz) fo -> (forall i, 0 <= i < osz -> 0 <= fo i < 256) -> OB mod 8 = 0 -> 0 <= osz <= 262144 ->
  shadow_bytes m (Z.shiftr OB 3 + 2147450880) (Z.shiftr OB 3 + 2147450880 + (osz + 7) / 8) (fun _ => 0) ->
  rng RNG OB osz -> rng RNG (Z.shiftr OB 3 + 2147450880) ((osz + 7) / 8) ->
  (Wd = 0 \/ (f8arr bsegs m Wd 32768 fw /\ Wd mod 16 = 0 /\ rng RNG Wd 32768 /\ rng RNG (Z.shiftr Wd 3 + 2147450880) 4096
              /\ shadow_bytes m (Z.shiftr Wd 3 + 2147450880) (Z.shiftr Wd 3 + 2147450880 + 4096) (fun _ => 0))) ->
  (forall i, 0 <= i < 32768 -> 0 <= fw i < 256) ->
  0 < Zs -> Zs + 112 <= lo -> 0 < S -> S + 7176 <= lo -> D + n <= lo -> 0 < OB -> OB + osz <= lo -> la + 4 * na <= lo -> da + 4 * nd <= lo ->
  (Wd = 0 \/ (0 < Wd /\ Wd + 32768 <= lo)) ->
  disjoint_from (ifast_W (bv_unsigned sp) Zs S OB osz) la (4 * na) -> disjoint_from (ifast_W (bv_unsigned sp) Zs S OB osz) da (4 * nd) ->
  disjoint_from (ifast_W (bv_unsigned sp) Zs S OB osz) D n ->
  (Wd = 0 \/ disjoint_from (ifast_W (bv_unsigned sp) Zs S OB osz) Wd 32768) ->
  (Zs + 112 <= S \/ S + 7176 <= Zs) -> (Zs + 112 <= OB \/ OB + osz <= Zs) -> (S + 7176 <= OB \/ OB + osz <= S) ->
  app_band Zs 112 -> app_band S 7176 -> app_band OB osz ->
  0 <= cin <= n -> 6 <= n - cin -> 0 <= cout <= osz -> 258 <= osz - cout ->
  0 <= bits <= 40 -> 0 <= hold < 2 ^ bits -> bits <= 8 * cin ->
  osz - cout <= out <= osz -> out - (osz - cout) <= cout ->
  0 <= whave -> 0 <= wnext -> (Wd = 0 -> whave = 0 /\ wnext = 0) ->
  (Wd <> 0 -> whave <= 32768 /\ wnext < 32768 /\ (whave < 32768 -> wnext = whave)) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF bsegs RNG
       (ifast_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc Zs S D n OB osz lo m cin cout hold bits
                   zti zto zmsg zalloc zfree zopq zdt zadl zres zp1 zp2 zp3
                   strm last wrap havedict flags dmax check total head wbits (Z_to_bv 64 (if Wd =? 0 then 0 else 32768))
                   (Z_to_bv 64 whave) (Z_to_bv 64 wnext) (Z_to_bv 64 Wd) length_ offset extra (Z_to_bv 64 la) (Z_to_bv 64 da)
                   (Z_to_bv 64 lb) (Z_to_bv 64 db) ncode nlen ndist have next)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           FR (Z_to_bv 64 A_IFAST) fc None m (seg_rom bsegs)).

End Stmts.
End CANSEC1.
End U2BIface_fit2.

Module ItB_glue.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  MemAnd3More.Bytes.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.AsanProgDeps.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.AProto.

Import C8_Iface.AProto.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import AsanStatementsAndWalkKit_general.AMalloc_iface KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
Import U2AShadow U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2BObj U2IfaceAnd2More.U2BIface U2GlueAndU2Client.U2BGlue It_baseAndIt_ldefs.ItB_base U2BIface_fit2.
Import SFW1_lemmasAnd2More.DrvAgree STRW_memsetAndRunDraw.RunDraw.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.Kept.ABase
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.Kept.AMalloc_iface.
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

Section CANSEC1. Context {rc : runConstT}.
Section AI.
Variable AI : AMallocIface.
Notation CI := (aci AI).
Notation FB2 F := (mkABlock (ABFake 2) F 256).

Lemma aheap_pres_f16arr : forall LB SP m m' A n f,
  aheap_pres CI LB SP m m' -> f16arr bsegs m A n f -> aclient_range CI LB SP A (2 * Z.of_nat n) -> f16arr bsegs m' A n f.
Proof.
  intros LB SP m m' A n f HP [HB HW] HR. unfold f16arr, u16arr. rewrite fws_length in *. split.
  - eapply aheap_pres_bytes_at; [exact HP| exact HB|]. rewrite u16s_length, fws_length.
    replace (Z.of_nat (2 * n)) with (2 * Z.of_nat n) by lia. exact HR.
  - eapply aheap_pres_wr_at; [exact HP| exact HW| exact HR].
Qed.
Lemma aheap_pres_f32arr : forall LB SP m m' A n f,
  aheap_pres CI LB SP m m' -> f32arr bsegs m A n f -> aclient_range CI LB SP A (4 * Z.of_nat n) -> f32arr bsegs m' A n f.
Proof.
  intros LB SP m m' A n f HP [HB HW] HR. unfold f32arr, u32arr. rewrite fws_length in *. split.
  - eapply aheap_pres_bytes_at; [exact HP| exact HB|]. rewrite u32s_length, fws_length.
    replace (Z.of_nat (4 * n)) with (4 * Z.of_nat n) by lia. exact HR.
  - eapply aheap_pres_wr_at; [exact HP| exact HW| exact HR].
Qed.

Lemma sh_pres_range' : forall LB SP m m' s1 s2 f,
  aheap_pres CI LB SP m m' -> aclient_range CI LB SP s1 (s2 - s1) ->
  shadow_bytes m s1 s2 f -> shadow_bytes m' s1 s2 f.
Proof.
  intros LB SP m m' s1 s2 f HP HR SBm. pose proof SBm as (A & B & _).
  eapply shadow_bytes_agree; [exact SBm|]. intros s Hs.
  destruct (HP s ltac:(lia) ltac:(eapply aclient_range_addr; [exact HR| lia])) as [E _]. exact E.
Qed.

Lemma it_tabsh_pres : forall LB SP m m',
  itabs_client AI -> aheap_pres CI LB SP m m' -> it_tabsh m -> it_tabsh m'.
Proof.
  intros LB SP m m' (iv & Hiv & I1 & I2) HP (A & B & C & D).
  assert (CR : forall s, 2147469532 <= s -> s + 8 <= 2147469576 -> aclient_range CI LB SP s (s + 8 - s)).
  { intros s S1 S2. right. right. right. left. exists iv. split; [exact Hiv|]. unfold ASHOFF. lia. }
  unfold it_tabsh.
  split; [eapply sh_pres_range'; [exact HP| apply CR; lia| exact A]|].
  split; [eapply sh_pres_range'; [exact HP| apply CR; lia| exact B]|].
  split; [eapply sh_pres_range'; [exact HP| apply CR; lia| exact C]|].
  eapply sh_pres_range'; [exact HP| apply CR; lia| exact D].
Qed.

Lemma it_client_outside : forall L RNG st LB m F FLG lo SP a,
  AHEAP AI L RNG st (FB2 F :: LB) m ->
  (forall b, In b LB -> ablk (ab_addr b) (ab_addr b + ab_size b)) ->
  ablk F (F + 256) -> F mod 8 = 0 ->
  ablk FLG (FLG + 1) ->
  (forall b, In b (FB2 F :: LB) -> FLG + 1 <= ab_addr b \/ ab_addr b + ab_size b <= FLG) ->
  ~ in_ranges CI FLG ->
  ATOP + 4096 <= lo -> lo <= SP ->
  aclient_addr CI LB SP a ->
  ~ (lo <= a < SP) /\ ~ (F <= a < F + 256) /\ ~ (Z.shiftr F 3 + 2147450880 <= a < Z.shiftr F 3 + 2147450880 + 32) /\ a <> FLG.
Proof.
  intros L RNG st LB m F FLG lo SP a AH LBH FH F8 GH GBL GCI LOC LOSP Ha.
  pose proof (ablk_lin _ _ FH) as (FHa & FHb & FHc & FHd). unfold AIMG_HI in FHa.
  pose proof (ablk_lin _ _ GH) as (GHa & GHb & GHc & GHd). unfold AIMG_HI in GHa.
  assert (BB : forall b, In b LB -> AIMG_HI <= ab_addr b /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP).
  { intros b Hb. apply (AI_block_bounds AI _ _ _ _ _ b AH). right. exact Hb. }
  assert (NFB : ~ In (FB2 F) LB).
  { pose proof (AI_blocks_nodup AI _ _ _ _ _ AH) as ND. inversion ND as [|x l NI0 N3]. exact NI0. }
  assert (BLK : forall b, In b LB -> ab_addr b + ab_size b <= F \/ F + 256 <= ab_addr b).
  { intros b Hb.
    pose proof (AI_blocks_disjoint AI _ _ _ _ _ (FB2 F) b AH ltac:(left; reflexivity) ltac:(right; exact Hb)
                  ltac:(intros E; apply NFB; rewrite E; exact Hb)) as D. cbn [ab_addr ab_size] in D. lia. }
  atop_facts.
  assert (SHB : KLS <= Z.shiftr F 3 + 2147450880 /\ Z.shiftr F 3 + 2147450880 + 32 <= 0x10007fff8000).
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
    assert (OUTF : ~ (F <= a' < F + 256)).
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

End AI.
End CANSEC1.
End ItB_glue.
