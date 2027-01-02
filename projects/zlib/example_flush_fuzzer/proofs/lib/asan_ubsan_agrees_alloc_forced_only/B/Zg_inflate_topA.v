(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: 32 lemmas that no proof uses are taken out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Frame.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Prog ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2 Z_updwin_pure Z_infl_cost Z_infl_top_pure.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_infl_cost_bound.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_leave Z_infl_leave2 Z_updwin Z_inflate_glue Z_inflate_mem Z_inflate_top Z_infl_loop Zg_infl_defs Zg_inflate_glue Zg_inflate_mem Zg_inflate_top Zg_zlib_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate HarnessSmall RefZApi RefInflateSafeD RefInflateSafeTY RefInflateSafeTY2 RefInflateEqS RefInflateSafeS1
  RefInflateArmLib RefInflateSafeS2 RefInflate_runA RefUpdWin1 RefInflateRel RefInflateEqB InflateFrameIn ZApiInst ZTaintI.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned R_unwind_chain RT_iface D_defs D_kit D_clx I_lift I_lkit X_atexit Zlib_iface Zh_kit Zg_infl_defsA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_ikit ZA_env ZA_ienv Z_dimgA Z_iimgA Z_zriA Z_infl_defsA Z_infl_c_kitA Z_infl_lvkitA Zg_infl_leaveA Zg_infl_leaveA1 Zg_infl_leaveA2
  Z_infl_proA5 Zg_infl_proA5 Zg_infl_loopA Zg_infl_armsA Z_updwA2 Zg_infl_defsA Zg_infl_ifaceA Zg_inflate_memA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

Section TOPA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM0 : stack_malloc_contract RT 0.
Hypothesis UPDW : updatewindow_cpsG RT.
Hypothesis ADLER32 : adler32_specA.
Hypothesis ARMS : arms_okG RT 0.

Variables (Σ : rts RT) (PMc : Model -> Prop).
Variables (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
Variables (S C cl U size As : Z) (w : option Z) (base : list (Z * Z)) (comprc uc : list Z) (x : istream) (p1 p2 : list byte) (lo : Z).
Variables (L0 : ilay) (s_a : inflate_state) (ras0 : list Z) (sf : Z) (sk : nat) (pc kc pu ku : Z) (ain no aout : Z).

Notation ti := (zs_total_in (iz_z x)).
Notation to := (zs_total_out (iz_z x)).
Notation zc := (zi_zcall comprc x ain aout).
Notation usp := (bv_unsigned sp).
Notation Awl := (il_Aw L0).
Notation L := (Z_irep.mkIL S As Awl (C + ti) (U + no)).
Notation rest0 := (firstn (Z.to_nat aout) (skipn (Z.to_nat no) (to_bytes uc))).
Notation hasw := (match w with Some _ => true | None => false end).

Definition XA (spb Fr : Z) : ictx :=
  ipX RT Σ ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m usp lo 0 sf sk L zc rest0 hasw spb Fr.
Definition wP : option Prog.bptr := match w with Some _ => Some ((0%N, 0), 0) | None => None end.

Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis PUB : rw_cells bsegs m S (zs_pub (C + ti) ain ti (U + no) aout to p1 p2).
Hypothesis ECH : ichunks L0 s_a = i_chunks w As.
Hypothesis ES0 : il_S L0 = S.
Hypothesis HZQ : IREPq haII bsegs m L0 s_a (iz_z x).
Hypothesis HIREL : IREL s_a x.
Hypothesis HATY : ATY s_a.
Hypothesis HPQ : PATIq s_a.
Hypothesis LVE : rt_live RT Σ = i_chunks w As ++ base.
Hypothesis SOK : strm_ok RT Σ m S.
Hypothesis INsf : In (sf, sk) (rt_frames RT Σ).
Hypothesis SF1 : sf <= S.
Hypothesis SF2 : S + 112 <= sf + fs_size sk - 8.
Hypothesis ENV : za_env RT Σ m sp lo.
Hypothesis INT : In (ZA_UPDW_RA :: bv_unsigned ra :: ras0) SITE_TRACES.
Hypothesis CH0 : za_chain m sp s0 ras0.
Hypothesis CBYT : bytes_at bsegs m C (to_bytes comprc).
Hypothesis CRNG : Forall (fun c => 0 <= c < 256) comprc.
Hypothesis LCL : zlength comprc = cl.
Hypothesis C0 : 0 < C.
Hypothesis INC : In (pc, kc) base /\ pc <= C /\ C + cl <= pc + kc.
Hypothesis UBYT : bytes_at bsegs m U (to_bytes uc).
Hypothesis LUC : zlength uc = size.
Hypothesis U0 : 0 < U.
Hypothesis INU : In (pu, ku) base /\ pu <= U /\ U + size <= pu + ku.
Hypothesis SEPCU : U + size <= C \/ C + cl <= U.
Hypothesis RTI : 0 <= ti /\ 0 <= ain /\ ti + ain <= cl /\ ain < 2^31.
Hypothesis RNO : 0 <= no /\ 0 <= aout /\ no + aout <= size /\ aout < 2^31.
Hypothesis RTO : 0 <= to /\ to + aout < 2^63.
Hypothesis LVM : Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX.
Hypothesis CRED : mcost ZI_WIN + ZA_INFLATE_COSTG ain aout <= rt_credit RT Σ.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, ZA_STACK in *; lia.

Definition segs_above_b (segs : list Segment) (bot : Z) : bool := forallb (fun seg => bot <=? Z.of_N (seg_base seg)) segs.

Variable R : zrepsA.
Hypothesis ER : Zlib_iface.zr_iA R = Z_zriA.zr_iA.

Definition FINPOST (Σ' : rts RT) (wn : option Z) (ms : machine_state) : Prop :=
  let '(is', ai', ao', bs, rc) := i_inflate za comprc x ain aout true in
  exists (m' : mem) (p1' p2' : list byte) (ni' : Z),
    ret_st ra sp gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
    /\ rt_after RT Σ' usp lo m m'
    /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) usp ([(S, S + ZS_SIZEOF); (U + no, U + no + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunks w As)) m m'
    /\ rw_cells bsegs m' S (zs_pub ni' ai' (i_total_in za is') (U + no + zlength bs) ao' (i_total_out za is') p1' p2')
    /\ (rc = Z_OK -> ni' = C + i_total_in za is')
    /\ Zlib_iface.zr_iA R m' S (i_chunks wn As) is'
    /\ bytes_at bsegs m' U (to_bytes (zstore uc no bs)).

Local Ltac walk_cps W c Hc Σ := to_cps RT AF W c Hc Σ MST.

End TOPA.
