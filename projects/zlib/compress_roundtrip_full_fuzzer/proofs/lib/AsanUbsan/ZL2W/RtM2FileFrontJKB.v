(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2FileFrontJKB (         /         ,           ): the streaming-file mode at JM, B, SECOND HALF: the v6
      B front (RtM2FileB7's mf_close2A .. mf_frontA, RtM2FileB8's mf_fileS) at JM, each B plain lemma K-ified the way
      A's RtM2FileFrontA 21ac0318 -> RtM2FileFrontJK 02901fd1 does (K calls through GzCallJB, fretJ after each call,
      wsJ_evt for the segments; open's no-slash premise from the '/' memchr test), and
      [m2_fileJKB : RtM3DefsJKB.m2_file_stmtJKB].  Sections FileJK / SmallJK are declared again with RtM2FileJKB3
      c6c29f1f's header text; every RtM2FileJKB 1-3 and RtM2FileB .. B8 name used is an abbreviation. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.StrFun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2KitB
  AsanUbsan.ZL2W.RtM2KitB2 AsanUbsan.ZL2W.RtM2KitB3 AsanUbsan.ZL2W.UB_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_entry_plan AsanUbsan.ZL2W.UB_run_end AsanUbsan.ZL2W.UB_rt_piece
  AsanUbsan.ZL2W.UB_rt_settings_decode AsanUbsan.ZL2W.UB_rt_entry_plan Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.RtM2MemDefsB AsanUbsan.ZL2W.RtM2FsB
  AsanUbsan.ZL2W.RtM3DefsPB AsanUbsan.ZL2W.RtM3DefsB AsanUbsan.ZL2W.RtM2FileHB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.UB_rt_alloc
  AsanUbsan.ZL2W.GzCallJ3B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2FileDefs
  AsanUbsan.ZL2W.RtM2FileDefsB AsanUbsan.ZL2W.RtM2DStepFileDefsB AsanUbsan.ZL2W.UB_rt_entry_file.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain Core.ZL2W.U_cells_conv
  Core.ZL2W.U_rt_entry_file.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.GzCallJB
  AsanUbsan.ZL2W.RtEnvLawsJB AsanUbsan.ZL2W.RtM2DefsJKB AsanUbsan.ZL2W.RtM2FileDefsJKB AsanUbsan.ZL2W.RtM2MemDefsJKB
  AsanUbsan.ZL2W.RtM2DStepFileDefsJKB AsanUbsan.ZL2W.RtM2FsEJKB AsanUbsan.ZL2W.RtM3DefsJKB.
(* section 0's image-level helpers and law_own_unsha (top level in RtM2FileB); its section names are abbreviated *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2FileB.
(*           the B split's parts whose in-section names the abbreviations below name *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM2FileB2
  AsanUbsan.ZL2W.RtM2FileB3 AsanUbsan.ZL2W.RtM2FileB4 AsanUbsan.ZL2W.RtM2FileB5.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtEnvLawsJ2B
  AsanUbsan.ZL2W.RtShomeB.
(* KFIX: the slot-only LA6 and the harness's caller-frame facts *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM2FsFFB
  AsanUbsan.ZL2W.RtHarnCfB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2FileJKB
  AsanUbsan.ZL2W.RtM2FileJKB2 AsanUbsan.ZL2W.RtM2FileJKB3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM2FileB6
  AsanUbsan.ZL2W.RtM2FileB7 AsanUbsan.ZL2W.RtM2FileB8 AsanUbsan.ZL2W.RtM3DefsJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section FileJK.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RT_iface.rt_sig.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable fcstk : Z.
Variable fsstk : Z.
Variable ffr : Cl -> St -> Z -> Prop.
Variable ffrel : St -> mem -> Prop.
(** r12: the slot's runtime cells and the slot held (RtM2FsB); LF8 / LF9 carry and place them *)
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
Hypothesis LF8 : law_ffheld_frame env frame ffcells ffheld.
Hypothesis LF9 : law_ffcells_apart env client ffr ffcells.
Variable rcore : mrun z -> St -> mem -> Z -> Z -> Prop.
Variable rown : mrun z -> list (ptr * Z).
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> client c s fp A n.
Hypothesis LSP : law_sha_place env client.
Hypothesis LSA : law_sha_apart env client.
(* KFIX (                 (a)): LA6 at the fake slot only *)
Hypothesis LSOWN : RtM2FsFFB.law_sha_own_ff env frame ffr.
Hypothesis LFP : law_ff_place env ffr.
Hypothesis LFC : law_ff_client client ffr.
Hypothesis LSF : law_sha_frame frame client.
Hypothesis LSFREE : law_sha_free env frame.
Hypothesis LFF : law_ff_frame frame ffr.
Hypothesis LSO : law_sha_owned addr env.
Hypothesis RCX : rcore_xportA z addr rcore rown.
Hypothesis RCE : rcore_es z rcore.
Hypothesis ROE : rown_es z rown.
(** the run core survives a call that is not a harness function (the mallocs, the reads), as plain RtM2File's RCC
    (instance-proved at rcore_cA with the M3 twin) *)
Hypothesis RCC : forall c r s s' m m' sp X R PL,
  rcore r s m R PL -> frame c s s' m m' sp X -> client c s sp R RT_ES ->
  disjoint_from X R RT_ES -> keeps psegs (fp_of addr (rown r)) m m' ->
  rcore r s' m' R PL.
(** J: the budget-indexed link family, its K companions, JM_evt's instance facts, the floor's monotonicity *)
Variable glk : Z -> Z -> RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis JLAWS : forall k R, RtEnvLawsJ2B.env_lawsJ2 RT addr env client ffr (glk k R).
(** r3 (g-residue,          ): the release relation is not trivial (at AX: RtEnvAXLawsJK2.ffrelAX_nonvac) *)
Hypothesis LFREL : forall s : St, exists m, ~ ffrel s m.
Hypothesis ARTM_ms : forall Σ, mat_stable (RT_iface.ARTM RT Σ).
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis glk_mono : forall k k' R Σ c s m O sp tp lo, k' <= k -> glk k R Σ c s m O sp tp lo -> glk k' R Σ c s m O sp tp lo.
(** J: the callee costs and needs (the K files' Variables, the instance's), run_init's checked range, the bound, the room *)
Variable cost_rta_malloc_spec : (list (ptr * Z)) -> Z -> Z.
Variable need_rta_malloc_spec : (list (ptr * Z)) -> Z -> Z.
Variable cost_rta_free_spec : (list (ptr * Z)) -> (list (ptr * Z)) -> ptr -> Z -> Z.
Variable cost_rta_memchr_cspec : (list (ptr * Z)) -> Z -> Z -> (list Z) -> Z.
Variable cost_rta_memcpy_cspec : (list (ptr * Z)) -> (list (ptr * Z)) -> ptr -> Z -> Z -> Z -> (list Z) -> Z.
Variable cost_rta_open_spec : (list (ptr * Z)) -> ptr -> Z -> (list Z) -> Z.
Variable cost_rta_read_spec : (list (ptr * Z)) -> (list (ptr * Z)) -> ptr -> Z -> Z -> Z -> Z.
Variable cost_rta_close_spec : (list (ptr * Z)) -> Z -> Z.
Variable cost_rta_run_init_spec : (list (ptr * Z)) -> rt_plan -> Z -> Z -> Z.
Variable need_rta_run_init_spec : (list (ptr * Z)) -> rt_plan -> Z -> Z -> Z.
Variable cost_rta_stream_done_spec : (list (ptr * Z)) -> (mrun z) -> Z -> Z -> Z -> Z.
Variable cost_rta_run_end_spec : (list (ptr * Z)) -> (mrun z) -> Z -> Z -> bool -> Z.
Variable need_rta_deflate_step_file_spec : Z -> ptr ->
  (list (ptr * Z)) -> rt_plan -> nat -> (mrun z) -> Z -> Z -> Z -> (list Z) -> Z -> Z -> ptr -> Z -> Z.
Variable cost_rta_fsfree_spec : Cl -> (list (ptr * Z)) -> Z -> Z.
Variable cost_rta_shclr_spec : (list (ptr * Z)) -> Z -> Z.
(** v6 (          ): the file pass's new callees' costs (RtM2FileDefsJKB         's FCalleesA6JK, RtM2DefsJK's
    memcmp) *)
Variable cost_rta_fstat_spec : (list (ptr * Z)) -> Z -> Z -> Z.
Variable cost_rta_getcwd_spec : (list (ptr * Z)) -> Z -> Z.
Variable cost_rta_errno_spec : (list (ptr * Z)) -> word -> Z.
Variable cost_rta_memcmp_spec : (list (ptr * Z)) -> Z -> Z -> (list Z) -> (list Z) -> Z.
Variable chkm : Cl -> St -> mem -> word -> Z -> Z -> Prop.
Variable fscost : rt_plan -> nat -> list Z -> Z.
Variable hneed : Z.
(** [U7] F4 (DStepFileDefs f4r1): deflate_step_file's run potential, its rate per piece byte, its constant
    per step, its need reserve, and the potential's bound (       's U6 premises) *)
Variable rpot : mrun z -> Z.
Variable rpb rps nmd rpmax : Z.
Hypothesis HRPOT : forall r, 0 <= rpot r <= rpmax.
Hypothesis HRPM : 0 <= rpmax.
Hypothesis HRPB : 0 <= rpb.
Hypothesis HRPS : 0 <= rps.
Hypothesis HNMD : 0 <= nmd.
(** the file mode's credit: one per-call budget [wC], bounding every callee's cost at its site, with room for the
    front's 12 calls (v6: two memchr, bcmp, getcwd, errno, malloc, memcpy, open, fstat, open, free, fstat), run_init
    and the two mallocs, 2 per fuel unit, the closing step and the tail's 8 (v6: 20 -> 25, team-lead RULED
                     ), and the v6 callees' bounds *)
Hypothesis FSITE : forall (pl : rt_plan) (fuel : nat) (data : list Z),
  exists wC wL wP : Z, (0 <= wL <= wC) /\ 0 <= wP
    /\ wP + rpmax + nmd + 2 * Z.of_nat fuel * wL + 25 * wC <= fscost pl fuel data (* [U7] [U7 r3] wP *)
    /\ (forall O, cost_rta_malloc_spec O RT_PIECE_MAX <= wC) (* [U7 r3] the read buffer and ebuf *)
    /\ (forall O, cost_rta_malloc_spec O (rlen data + 1) <= wP) (* [U7 r3] the path *)
    /\ (forall O1 O2 p n, cost_rta_free_spec O1 O2 p n <= wC)
    /\ (forall O A c0, cost_rta_memchr_cspec O A c0 data <= wC)
    /\ (forall O1 O2 p k off S, cost_rta_memcpy_cspec O1 O2 p k off S data <= wC)
    /\ (forall O p k, cost_rta_open_spec O p k data <= wC)
    /\ (forall O1 O2 b k fd want, 0 <= want <= RT_PIECE_MAX -> cost_rta_read_spec O1 O2 b k fd want <= wL) (* [U7] *)
    /\ (forall O fd, cost_rta_close_spec O fd <= wC)
    /\ (forall O R PL, cost_rta_run_init_spec O pl R PL <= wC)
    /\ (forall O r R PL total, cost_rta_stream_done_spec O r R PL total <= wC)
    /\ (forall O r R PL fin, cost_rta_run_end_spec O r R PL fin <= wC)
    /\ rpb * RT_PIECE_MAX + rps <= wL (* [U7] the step's charge beyond its potential drop *)
    /\ (forall c0 O FF, cost_rta_fsfree_spec c0 O FF <= wC)
    /\ (forall O A, cost_rta_shclr_spec O A <= wC)
    (* v6 (          ): fstat, getcwd, errno, memcmp *)
    /\ (forall O fd ST, cost_rta_fstat_spec O fd ST <= wC)
    /\ (forall O B, cost_rta_getcwd_spec O B <= wC)
    /\ (forall O x, cost_rta_errno_spec O x <= wC)
    /\ (forall O A B xs ys, cost_rta_memcmp_spec O A B xs ys <= wC).
(** the file mode's room at its allocating sites (the path, the read buffer, ebuf; run_init; deflate_step_file) *)
Hypothesis FNEED : forall (pl : rt_plan) (fuel : nat),
  (forall n, need_rta_malloc_spec [] n <= hneed)
  /\ (forall r n, Z.of_nat (length (rown r)) + need_rta_malloc_spec (rown r) n <= hneed)
  /\ (forall r p k n, 1 + Z.of_nat (length (rown r)) + need_rta_malloc_spec ((p, k) :: rown r) n <= hneed)
  /\ (forall R PL, need_rta_run_init_spec [] pl R PL <= hneed)
  /\ (forall fd eb Ob fuel' r R PL Q p fl room pb kb, (fuel' <= fuel)%nat ->
        2 + Z.of_nat (length (rown r)) + need_rta_deflate_step_file_spec fd eb Ob pl fuel' r R PL Q p fl room pb kb
        <= hneed).
(** run_init's checked range from the arm: a stack range below the top margin, or a range in the held slot *)
Hypothesis CHKM_R : forall c s m (sp : word) A n FRx, 0 <= n <= 2 ^ 40 ->
  ((bv_unsigned sp <= A /\ A + n + 16 <= UTOP)
   \/ (ffr c s FRx /\ ffheld c s m FRx /\ FRx <= A /\ A + n <= FRx + rta_ff_size - 8)) ->
  chkm c s m sp A n.

Hypothesis MALLOCK : RtM2DefsJKB.rta_malloc_specJK step nexit silent MR RT e addr env frame cstk glk
  cost_rta_malloc_spec need_rta_malloc_spec ffr ffheld.
Hypothesis FREEK : RtM2DefsJKB.rta_free_specJK step nexit silent MR RT e addr env frame cstk glk cost_rta_free_spec
  ffr ffheld.
Hypothesis MEMCHRK : RtM2FileDefsJKB.rta_memchr_cspecJK step nexit silent MR RT addr env frame client fcstk glk
  cost_rta_memchr_cspec ffr ffheld.
Hypothesis MEMCPYK : RtM2FileDefsJKB.rta_memcpy_cspecJK step nexit silent MR RT addr env frame client fcstk glk
  cost_rta_memcpy_cspec ffr ffheld.
Hypothesis OPENK : RtM2FileDefsJKB.rta_open_specJK step nexit silent MR RT e addr env frame (fun _ => fcstk) glk
  cost_rta_open_spec.
Hypothesis READK : RtM2FileDefsJKB.rta_read_specJK step nexit silent MR RT e addr env frame (fun _ => fcstk) glk
  cost_rta_read_spec.
Hypothesis CLOSEK : RtM2FileDefsJKB.rta_close_specJK step nexit silent MR RT e addr env frame (fun _ => fcstk) glk
  cost_rta_close_spec.
Hypothesis RUNINITK : RtM2MemDefsJKB.rta_run_init_specJK step nexit silent MR RT e z addr env frame client hstk rcore rown glk
  cost_rta_run_init_spec need_rta_run_init_spec chkm ffr ffheld.
Hypothesis SDONEK : RtM2MemDefsJKB.rta_stream_done_specJK step nexit silent MR RT e z addr env frame client hstk rcore rown glk
  cost_rta_stream_done_spec ffr ffheld.
Hypothesis RUNENDK : RtM2MemDefsJKB.rta_run_end_specJK step nexit silent MR RT e z env frame client hstk rcore rown glk
  cost_rta_run_end_spec ffr ffheld.
Hypothesis DSTEPFK : forall (fd : Z) (eb : ptr),
  RtM2DStepFileDefsJKB.rta_deflate_step_file_specJK step nexit silent MR RT e z addr env frame client hstk rcore rown
    (fcmpA z addr fd eb) [(eb, RT_PIECE_MAX)] glk
    (need_rta_deflate_step_file_spec fd eb) ffr ffheld rpot rpb rps nmd. (* [U7] f4r1 *)
Hypothesis FSFREEK : RtM2FsEJKB.rta_fsfree_specJKe RT env frame ffr fsstk ffrel ffcells ffheld glk cost_rta_fsfree_spec.
Hypothesis SHCLRK : RtM2FsEJKB.rta_shclr_specJKe RT env frame client fsstk glk cost_rta_shclr_spec.
(** an owned byte is not its own shadow byte (F4's NUL store; an instance obligation) *)
Hypothesis LOU : law_own_unsha addr env.
Hypothesis LA7 : law_sha_own_apart addr env client.
(** v6 (          ): the file pass's new callees at K (RtM2FileDefsJKB         's FCalleesA6JK, RtM2DefsJK's memcmp),
    the errno cell, the two literals (RtM2FileA's FSTAT / MEMCMP / EA / GETCWD / ERRNO / EA_OK / LLIT at K) *)
Hypothesis FSTATK : RtM2FileDefsJKB.rta_fstat_specJK step nexit silent MR RT e addr env frame client (fun _ => fcstk) glk
  cost_rta_fstat_spec ffr ffheld.
(*          (B twin of JK2 RtM2FileJK         's one line): the file mode's bcmp at its own K spec *)
Hypothesis MEMCMPK : RtM2FileDefsJKB.rta_memcmp_fspecJK step nexit silent MR RT addr env frame client cstk glk
  cost_rta_memcmp_spec ffr ffheld lffb_sys lffb_proc.
Variable EA : Z.
Hypothesis GETCWDK : RtM2FileDefsJKB.rta_getcwd_specJK step nexit silent MR RT e addr env frame client (fun _ => fcstk)
  glk cost_rta_getcwd_spec ffr ffheld EA. (*               F2 at B (+ ffr ffheld) *)
Hypothesis ERRNOK : RtM2FileDefsJKB.rta_errno_specJK step nexit silent MR RT addr env frame (fun _ => fcstk) glk
  cost_rta_errno_spec EA.
(** the errno cell: a nonzero, 4-aligned int (the UBSan twin's EA_OK, with its range) *)
Hypothesis EA_OK : 0 < EA /\ EA mod 4 = 0 /\ EA + 4 <= 2 ^ 64.
(** an instance obligation (         , v6): the two .rodata literals bcmp compares the name with are addressable at
    every state env describes *)
Hypothesis LLIT : forall c s m O sp tp lo, env c s m O sp tp lo -> acc psegs m lffb_sys 3 /\ acc psegs m lffb_proc 4.
(**           the errno cell addressable (RtM2FileB's LEA, the B twin's instance obligation) *)
Hypothesis LEA : forall c s m O sp tp lo, env c s m O sp tp lo -> acc psegs m EA 4.

Local Notation envGk_monoL := (@RtM2FileJKB.envGk_monoL RT St ptr Cl glk glk_mono).
Local Notation wsJ_evt := (@RtM2FileJKB.wsJ_evt step nexit silent MR RT St ARTM_ms MR_mat).
Section SmallJK.
Variables (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo S1 FR FK P N : Z) (pl : rt_plan)
  (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (j24 j96 jA jg : list byte)
  (fuelB : nat) (kb rrm wC wL wP : Z). (* [U7] wL, [U7 r3] wP *)
Hypothesis HE0 : env c s00 m00 [] sp0 tp lo.
Hypothesis HSPB : bv_unsigned sp0 < 2 ^ 62.
Hypothesis HLO0 : 0 <= lo.
Hypothesis HLOSP : lo + 4384 <= bv_unsigned sp0.
Hypothesis HCS : forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp0 - 1856.
Hypothesis HHS : forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp0 - 1856.
Hypothesis HFC : 0 <= fcstk /\ lo + fcstk <= bv_unsigned sp0 - 1856.
Hypothesis HFS : 0 <= fsstk /\ lo + fsstk <= bv_unsigned sp0 - 1856.
Hypothesis HS1 : S1 = Z.land (bv_unsigned sp0 - 256) (-32).
Hypothesis HLOS : lo <= S1 - 4096.
Hypothesis HGEO : fb_geo S1 FR.
(* B: on the fake arm the slot lies below lo or at / above sp0 (UB_rt_entry_plan's lfb_ctx) *)
Hypothesis HFK : (FK = 0 /\ FR = Z.land (S1 - 1568) (-32))
  \/ (FK = FR /\ 0 < FR /\ (FR + 1568 <= lo \/ bv_unsigned sp0 <= FR) /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR)).
(** r3: the harness frame is a fake-stack frame (the final theorem derives it from LFREL) *)
Hypothesis HFAKE : FK <> 0.
(** KFIX F1: the saved entry ra / s0 are the driver call's; the entry sp is 16-aligned *)
Hypothesis HENT : RtHarnCfB.harn_ent_ok rax s0x sp0.
Hypothesis HAL0 : bv_unsigned sp0 mod 16 = 0.
Hypothesis HSHF : shad FR + 196 <= lo.
Hypothesis HSHL : forall x, 0 <= x < bv_unsigned sp0 -> shad x < lo.
Hypothesis HP : 0 <= P.
Hypothesis HN : 0 <= N.
Hypothesis HPN : P + N + 8 <= lo.
Hypothesis HLEN : length rest = Z.to_nat N.
Hypothesis HDIN : P + N <= FR \/ FR + 1568 <= P.
(** r10 (malloc-form-0145): the file name lies within the round trip's 2^29 input cap (its malloc's bound) *)
Hypothesis HN29 : N <= 2 ^ 29.
Hypothesis HPOK : plan_ok pl /\ iflush_ok pl.
(** r11: the real arm's release (plan_postA's real arm) *)
Hypothesis HREL : FK = 0 -> forall s1 m1, ffrel s1 m1.
(** the entry stack is zero-free from lo (RtM2FileA's HZ0, declared here before the J lemmas) *)
Hypothesis HZ0 : zfree m00 lo (bv_unsigned sp0).

(** J: the mode's floor at its end ([kb]), the room base, the per-call budget (FSITE's, at the run's fuel [fuelB]) *)
Hypothesis HKB : 0 <= kb.
Hypothesis HZC : 0 <= wC.
Hypothesis HZL : 0 <= wL <= wC. (* [U7] *)
Hypothesis HZP : 0 <= wP. (* [U7 r3] *)
Hypothesis FWM : forall O, cost_rta_malloc_spec O RT_PIECE_MAX <= wC. (* [U7 r3] *)
Hypothesis FWMN : forall O, cost_rta_malloc_spec O (N + 1) <= wP. (* [U7 r3] the path *)
Hypothesis FWF : forall O1 O2 p n, cost_rta_free_spec O1 O2 p n <= wC.
Hypothesis FWCH : forall O A c0, cost_rta_memchr_cspec O A c0 (map (fun b => bv_unsigned b) rest) <= wC.
Hypothesis FWCP : forall O1 O2 p k off S, cost_rta_memcpy_cspec O1 O2 p k off S (map (fun b => bv_unsigned b) rest) <= wC.
Hypothesis FWO : forall O p k, cost_rta_open_spec O p k (map (fun b => bv_unsigned b) rest) <= wC.
Hypothesis FWR : forall O1 O2 b k fd want, 0 <= want <= RT_PIECE_MAX -> cost_rta_read_spec O1 O2 b k fd want <= wL. (* [U7] *)
Hypothesis FWCL : forall O fd, cost_rta_close_spec O fd <= wC.
Hypothesis FWI : forall O R PL, cost_rta_run_init_spec O pl R PL <= wC.
Hypothesis FWSD : forall O r R PL total, cost_rta_stream_done_spec O r R PL total <= wC.
Hypothesis FWE : forall O r R PL fin, cost_rta_run_end_spec O r R PL fin <= wC.
Hypothesis FWDS : rpb * RT_PIECE_MAX + rps <= wL. (* [U7] *)
Hypothesis FWFF : forall c0 O FF, cost_rta_fsfree_spec c0 O FF <= wC.
Hypothesis FWSH : forall O A, cost_rta_shclr_spec O A <= wC.
                     
Hypothesis FWST : forall O fd ST, cost_rta_fstat_spec O fd ST <= wC.
Hypothesis FWGC : forall O B, cost_rta_getcwd_spec O B <= wC.
Hypothesis FWER : forall O x, cost_rta_errno_spec O x <= wC.
Hypothesis FWMC : forall O A B xs ys, cost_rta_memcmp_spec O A B xs ys <= wC.
(** [U7] the read at a fixed site (wL <= wC); the step's charge beyond the drop, at any piece *)
Hypothesis FNM0 : forall n, need_rta_malloc_spec [] n <= hneed.
Hypothesis FNM1 : forall r n, Z.of_nat (length (rown r)) + need_rta_malloc_spec (rown r) n <= hneed.
Hypothesis FNM2 : forall r p k n, 1 + Z.of_nat (length (rown r)) + need_rta_malloc_spec ((p, k) :: rown r) n <= hneed.
Hypothesis FNRI : forall R PL, need_rta_run_init_spec [] pl R PL <= hneed.
Hypothesis FNDS : forall fd eb Ob fuel' r R PL Q p fl room pb kb, (fuel' <= fuelB)%nat ->
  2 + Z.of_nat (length (rown r)) + need_rta_deflate_step_file_spec fd eb Ob pl fuel' r R PL Q p fl room pb kb <= hneed.
Hypothesis HRMX : rrm + hneed <= RT_iface.LIVE_MAX.

(** a callee's cost at its site is at most wC (FSITE's bounds); the floor arithmetic, then lia *)
(*          jkmerge: the B parts' in-section names this file uses *)
(*           two B-part names with no section binders *)
Local Notation fs_heldK := (@RtM2FileJKB.fs_heldK St ptr Cl env frame client ffr ffcells ffheld c s00 m00 sp0 tp lo S1 FR FK P N HFAKE).
Local Notation fhomeJ := (@RtM2FileJKB.fhomeJ St ptr Cl env frame client ffr ffcells ffheld EA c s00 m00 sp0 tp lo S1 FR FK P N rest HFAKE HLEN).
Local Notation fwrite := (@RtM2FileJKB.fwrite St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS L_cmono L_cown LSA LSOWN LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation febindJ := (@RtM2FileJKB.febindJ step nexit silent MR RT St ptr e MON).
Local Notation feretJ := (@RtM2FileJKB.feretJ step nexit silent MR RT St ptr e MON ARTM_ms MR_mat).
Local Notation feabortJ := (@RtM2FileJKB.feabortJ step nexit silent MR RT St ptr e MON).
Local Notation ftop_fr16 := (@RtM2FileJKB.ftop_fr16 EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fespJ := (@RtM2FileJKB.fespJ RT St ptr Cl addr env frame client ffr ffcells ffheld LAWS glk JLAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HP HN HPN HLEN HDIN).
Local Notation fretJ := (@RtM2FileJKB.fretJ RT St ptr Cl addr env frame client ffr ffcells ffheld LAWS glk JLAWS glk_mono EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HP HN HPN HLEN HDIN).
Local Notation fwriteJ := (@RtM2FileJKB.fwriteJ RT St ptr Cl addr env frame client ffr ffcells ffheld LAWS LFC glk JLAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HP HN HPN HLEN HDIN).
Local Notation fchk_run := (@RtM2FileJKB.fchk_run St ptr Cl addr env frame client ffr ffcells ffheld LAWS chkm CHKM_R EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HP HN HPN HLEN HDIN).
Local Notation fstk := (@RtM2FileJKB.fstk EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HP HN HPN HLEN HDIN).
Local Notation mf_loopAJ := (@RtM2FileJKB2.mf_loopAJ step nexit silent MR RT St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF LSO RCC glk JLAWS ARTM_ms MR_mat glk_mono cost_rta_free_spec cost_rta_read_spec cost_rta_close_spec cost_rta_stream_done_spec cost_rta_run_end_spec need_rta_deflate_step_file_spec cost_rta_fsfree_spec cost_rta_shclr_spec hneed rpot rpb rps nmd rpmax HRPOT HRPB HNMD FREEK READK CLOSEK SDONEK RUNENDK DSTEPFK FSFREEK SHCLRK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg fuelB kb rrm wC wL HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HFAKE HENT HAL0 HSHF HSHL HP HN HPN HLEN HDIN HPOK HREL HZ0 HKB HZC HZL FWF FWR FWCL FWSD FWE FWDS FWFF FWSH FNDS HRMX).


(** ** 6. From run_init's call: run_init, the read buffer and ebuf (F14 .. F16), the comparison source, the loop *)

(*          split: part 1's two section notations, word for word (RtM2FileJKB l.188-189) *)
Local Notation JMs := (JM step nexit silent MR RT).
Local Notation envGk k R := (GzCallJB.envGJ RT (glk k R)).
(*          split: part 1's two cost lemmas the tactics below name (binders from the       PrbJKBg8d) *)
Local Notation FWRC := (@RtM2FileJKB.FWRC ptr cost_rta_read_spec EA EA_OK sp0 lo S1 FR FK P N rest wC wL HLOSP HFK HFAKE HSHF HP HN HPN HLEN HZL FWR).
Local Notation FWDL := (@RtM2FileJKB.FWDL rpb rps HRPB EA EA_OK sp0 lo S1 FR FK P N rest wL HLOSP HFK HFAKE HSHF HP HN HPN HLEN FWDS).
(*          split: part 1's in-section B abbreviations and cost tactics, word for word (RtM2FileJKB l.331-414) *)
(** a callee's cost at its site is at most wC (FSITE's bounds); the floor arithmetic, then lia *)
(*          jkmerge: the B parts' in-section names this file uses *)
(*           two B-part names with no section binders *)
Local Notation fgb := RtM2FileB2.fgb.
Local Notation fslot_in := RtM2FileB3.fslot_in.
Local Notation fb_exit_W := (@RtM2FileB.fb_exit_W FR).
Local Notation fb_exit_post := (@RtM2FileB.fb_exit_post FR).
Local Notation fb_exit_st := (@RtM2FileB.fb_exit_st FR FK).
Local Notation fcall_sh := (@RtM2FileB.fcall_sh St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fcarry0 := (@RtM2FileB2.fcarry0 EA EA_OK sp0 lo S1 FR FK P N rest HLOSP HSHF HN HPN HLEN).
Local Notation fcells := (@RtM2FileB.fcells sp0 S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation fcells_ao := (@RtM2FileB.fcells_ao EA EA_OK sp0 lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fcells_set80 := (@RtM2FileB4.fcells_set80 EA EA_OK sp0 lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fcl_at := (@RtM2FileB.fcl_at St ptr Cl env frame client ffr ffcells ffheld L_cown LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation feabort := (@RtM2FileB.feabort St ptr e MON).
Local Notation febind := (@RtM2FileB.febind St ptr e MON).
Local Notation feret := (@RtM2FileB.feret St ptr e MON).
Local Notation fes_carry := (@RtM2FileB3.fes_carry ptr addr EA EA_OK sp0 lo S1 FR FK P N rest HLOSP HSHF HN HPN HLEN).
Local Notation fesp := (@RtM2FileB.fesp St ptr Cl addr env frame client ffr ffcells ffheld LAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fexit_pre := (@RtM2FileB.fexit_pre St ptr Cl addr env frame client ffr ffcells ffheld LAWS c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation ff_held := (@RtM2FileB.ff_held St ptr Cl env frame client ffr ffcells ffheld LF8 LF9 c sp0 tp lo S1 FR FK P N).
Local Notation ff_up := (@RtM2FileB.ff_up St ptr Cl addr env frame client ffcells LAWS EA c sp0 FR FK N rest HLEN).
Local Notation ffree_fr := (@RtM2FileB.ffree_fr St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cown LSA LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation fgeo := (@RtM2FileB.fgeo EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fgeo1 := (@RtM2FileB2.fgeo1 EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fhb := (@RtM2FileB.fhb St ptr Cl env frame client ffr ffcells ffheld c s00 m00 sp0 tp lo S1 FR FK P N).
Local Notation fin_fr := (@RtM2FileB.fin_fr St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cmono L_cown LSA LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fkept := (@RtM2FileB.fkept S1 FR FK P N).
Local Notation fleaf_call := (@RtM2FileB.fleaf_call St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation fown_apart := (@RtM2FileB3.fown_apart St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cown LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fown_apart_top := (@RtM2FileB3.fown_apart_top St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cown EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation frel_step := (@RtM2FileB.frel_step St ptr Cl addr env frame client ffr ffcells ffheld LF9 LAWS CLAWS L_cmono L_cown LFC LSF LSFREE EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fret_evt := (@RtM2FileB.fret_evt St).
Local Notation frsha := (@RtM2FileB.frsha EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation frun_call := (@RtM2FileB.frun_call St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation fs1_al := (@RtM2FileB5.fs1_al EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN HAL0).
Local Notation fsh_any_196 := (@RtM2FileB.fsh_any_196 EA FR FK N rest HLEN).
Local Notation fsh_any_exit := (@RtM2FileB.fsh_any_exit EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fslot_zsh := (@RtM2FileB3.fslot_zsh EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fsp := (@RtM2FileB.fsp S1 FR FK).
Local Notation fsp0_utop := (@RtM2FileB.fsp0_utop EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fsp_bound := (@RtM2FileB3.fsp_bound EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fsv := (@RtM2FileB.fsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x).
Local Notation ftop := (@RtM2FileB.ftop sp0 S1 FR FK P N rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation ftop80 := (@RtM2FileB.ftop80 sp0 S1 FR FK P N rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation ftop80_ao := (@RtM2FileB.ftop80_ao EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation ftop80_call := (@RtM2FileB3.ftop80_call EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation ftop80_s24 := (@RtM2FileB2.ftop80_s24 EA sp0 S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HLEN).
Local Notation ftop80_slot := (@RtM2FileB.ftop80_slot EA sp0 S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HLEN).
Local Notation ftop_ao := (@RtM2FileB.ftop_ao EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation ftop_size := (@RtM2FileB.ftop_size EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation ftop_slots := (@RtM2FileB3.ftop_slots EA sp0 S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HLEN).
Local Notation fuFK := (@RtM2FileB.fuFK EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fw14_cells := (@RtM2FileB.fw14_cells EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fwrite_top := (@RtM2FileB3.fwrite_top St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation fzfree_end := (@RtM2FileB.fzfree_end St ptr Cl addr env frame client ffr ffcells LF9 LAWS LSFREE EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HZ0).
Local Notation hfA := (@RtM2FileB2.hfA St ptr Cl z addr env frame client ffr ffcells ffheld rcore rown c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg).
Local Notation mfile_runA := (@RtM2FileB3.mfile_runA St ptr e z pl).
Local Ltac fcb cst :=
  assert (cst <= wC)
    by (first [apply FWM| apply FWF| apply FWCH| apply FWCP| apply FWO| apply FWRC| apply FWCL| apply FWI| apply FWSD
              | apply FWE| apply FWFF| apply FWSH| apply FWST| apply FWGC| apply FWER| apply FWMC];
           unfold RT_MALLOC_MAX, RT_PIECE_MAX in *; lia).
Local Ltac fcost := match goal with |- ?cst <= _ => fcb cst end; lia.
Local Ltac fcost2 := match goal with |- _ <= _ - ?cst => fcb cst end; lia.
(* [U7] the loop's read, at wL; the loop's step, its charge beyond the potential drop at wL *)
(* [U7 r3] the path's malloc, at wP *)
Local Ltac fcbP cst := assert (cst <= wP) by (apply FWMN).
Local Ltac fcostP := match goal with |- ?cst <= _ => fcbP cst end; lia.
Local Ltac fcost2P := match goal with |- _ <= _ - ?cst => fcbP cst end; lia.
Local Ltac fcbL cst :=
  assert (cst <= wL) by (apply FWR; unfold RT_MALLOC_MAX, RT_PIECE_MAX in *; lia).
Local Ltac fcostL := match goal with |- ?cst <= _ => fcbL cst end; lia.
Local Ltac fcost2L := match goal with |- _ <= _ - ?cst => fcbL cst end; lia.
Local Ltac fdst :=
  match goal with |- context [rpb * ?n] =>
    pose proof (FWDL n ltac:(unfold rlen, RT_PIECE_MAX in *; cbn [length] in *; lia)) end;
  lia.
Local Ltac froomds :=
  match goal with
  | |- _ + _ + need_rta_deflate_step_file_spec ?fd ?eb ?Ob _ ?fu ?r ?R ?PL ?Q ?p ?fl ?ro ?pb ?kb' <= _ =>
      pose proof (FNDS fd eb Ob fu r R PL Q p fl ro pb kb' ltac:(lia))
  end; rewrite !length_app; cbn [length]; lia.


(*           the abbreviations of the second half (                   ) go here *)
(*           RtM2FileB6's three helpers the B arms name (the A copies are gone) *)
Local Notation fcells_shw := (@RtM2FileB6.fcells_shw EA EA_OK sp0 lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fin_frsh := (@RtM2FileB6.fin_frsh St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cmono L_cown LSA LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fcb1_c1 := (@RtM2FileB6.fcb1_c1 St fcstk fsstk ffrel EA EA_OK sp0 lo S1 FR FK P N pl HFC HFS HFK HDIN HPOK HREL).
Local Notation fexit_wJ := (@RtM2FileJKB.fexit_wJ RT St ptr Cl addr env frame client fsstk ffr ffrel ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF glk JLAWS glk_mono cost_rta_fsfree_spec cost_rta_shclr_spec FSFREEK SHCLRK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg kb rrm wC HE0 HSPB HLO0 HLOSP HFS HS1 HLOS HGEO HFK HFAKE HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0 HKB FWFF FWSH).
Local Notation frelJ := (@RtM2FileJKB.frelJ RT St ptr Cl addr env frame client fsstk ffr ffrel ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LFC LSF LSFREE LFF glk JLAWS glk_mono cost_rta_fsfree_spec cost_rta_shclr_spec FSFREEK SHCLRK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg kb rrm wC HE0 HSPB HLOSP HFS HS1 HLOS HGEO HFK HFAKE HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0 HKB FWFF FWSH).
Local Notation mf_runAJ := (@RtM2FileJKB3.mf_runAJ step nexit silent MR RT St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF LSO RCX RCE ROE RCC glk JLAWS ARTM_ms MR_mat glk_mono cost_rta_malloc_spec need_rta_malloc_spec cost_rta_free_spec cost_rta_read_spec cost_rta_close_spec cost_rta_run_init_spec need_rta_run_init_spec cost_rta_stream_done_spec cost_rta_run_end_spec need_rta_deflate_step_file_spec cost_rta_fsfree_spec cost_rta_shclr_spec chkm hneed rpot rpb rps nmd rpmax HRPOT HRPM HRPB HNMD CHKM_R MALLOCK FREEK READK CLOSEK RUNINITK SDONEK RUNENDK DSTEPFK FSFREEK SHCLRK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg fuelB kb rrm wC wL HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HFAKE HENT HAL0 HSHF HSHL HP HN HPN HLEN HDIN HPOK HREL HZ0 HKB HZC HZL FWM FWF FWR FWCL FWI FWSD FWE FWDS FWFF FWSH FNM1 FNM2 FNRI FNDS HRMX).
Local Notation fxmJ := (@RtM2FileJKB3.fxmJ step nexit silent MR RT St ptr Cl e addr env frame client cstk ffr ffcells ffheld LF8 LF9 LAWS MON CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF glk JLAWS ARTM_ms MR_mat glk_mono cost_rta_malloc_spec need_rta_malloc_spec MALLOCK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg rrm HE0 HSPB HLO0 HLOSP HCS HS1 HLOS HGEO HFK HFAKE HENT HAL0 HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation fxmallocJ := (@RtM2FileJKB3.fxmallocJ step nexit silent MR RT St ptr e MON ARTM_ms MR_mat).
Local Notation fbindJ' := (@RtM2FileJKB3.fbindJ' step nexit silent MR RT St).
Local Notation fttJ := (@RtM2FileJKB3.fttJ step nexit silent MR RT St).
Local Notation fb_geo := RtM2FileB.fb_geo.
Local Notation fcall_fr := (@RtM2FileB.fcall_fr St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation ws_plan_ao' := (@RtM2FileB.ws_plan_ao' EA EA_OK sp0 lo S1 FR FK P N pl rest HLOSP HSHF HN HPN HLEN).
Local Notation f_arm := (@RtM2FileB.f_arm St Cl ffr c S1 FR FK P N).
Local Notation ftop_tr := (@RtM2FileB.ftop_tr EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fsh_of_in := (@RtM2FileB.fsh_of_in EA FR FK N rest HLEN).
Local Notation fxmalloc := (@RtM2FileB3.fxmalloc St ptr e MON).
Local Notation fbind' := (@RtM2FileB3.fbind' St).
Local Notation ftt := (@RtM2FileB3.ftt St).
Local Notation ftop80_s32 := (@RtM2FileB6.ftop80_s32 EA sp0 S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HLEN).
Local Notation fbuf := (@RtM2FileB7.fbuf FR).
Local Notation fst_acc := (@RtM2FileB7.fst_acc EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fframe_call := (@RtM2FileB7.fframe_call St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN).
Local Notation fname := (@RtM2FileB7.fname rest).
Local Notation fbuf_leaf := (@RtM2FileB7.fbuf_leaf EA sp0 S1 FR FK P N rest HLEN).
Local Notation mf_open_modelA := (@RtM2FileB7.mf_open_modelA St ptr e z pl rest).
Local Notation fbuf_tr := (@RtM2FileB7.fbuf_tr FR).
Local Notation fcstr_munch := (@RtM2FileB7.fcstr_munch EA EA_OK sp0 lo FR P N rest HLOSP HSHF HP HN HPN HLEN).
Local Notation fcstr_keeps := (@RtM2FileB7.fcstr_keeps ptr addr EA EA_OK sp0 lo FR P N rest HLOSP HSHF HP HN HPN HLEN).
Local Notation fown_sh := (@RtM2FileB7.fown_sh St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cown LFC EA EA_OK LA7 c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fbuf_ao := (@RtM2FileB7.fbuf_ao EA sp0 S1 FR FK P N rest HLEN).
Local Notation fgc_acc := (@RtM2FileB7.fgc_acc EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN).
Local Notation fea_chk := (@RtM2FileB7.fea_chk St fcstk fsstk ffrel EA EA_OK sp0 lo S1 FR FK P N pl rest HLOSP HFC HFS HFK HSHF HP HN HPN HLEN HDIN HPOK HREL).
Local Notation fb_f3m_stmt := RtM2FileB7.fb_f3m_stmt.
Local Notation fb_f3m_proof := (@RtM2FileB7.fb_f3m_proof EA sp0 N rest HLEN).
Local Notation fsp_lfb := (@RtM2FileB8.fsp_lfb EA EA_OK sp0 lo S1 FR FK P N rest HLOSP HFK HSHF HP HN HPN HLEN).
Local Notation fb_loc_m3b := (@RtM2FileB8.fb_loc_m3b EA sp0 FR FK P N rest j96 HLEN).
Local Ltac fxw := first [ eassumption | lia | (repeat constructor; cbn [fst snd]; lia) ].

(** ** 7. [JK] The front (v6), back half: the second fstat (F13e / F13n / F13r), the closes (ext_F13c, F26) *)
(** the closes after a failed second fstat: close(FD0) (its call), ext_F13c, close(FD1), F26 (the struct stat's and
    the plan's shadow poisoned), the release, the return *)
Lemma mf_close12J : forall (fd1 fd2 : Z) (gb : byte) js jr
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s6 s8 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z),
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + 3 * wC <= kx -> fcells m gb js jr -> frm0 fc -> 3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 ->
  JMs (e_bind e (e_close e fd1) (fun _ => e_close e fd2)) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 =>mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ
    (MS (mkR (wz lffb_ret_cx2) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd1) a1 a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz (FR + 528)) (wz fd2) s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_close) fc None m (seg_rom psegs)).
Proof.
  intros fd1 fd2 gb js jr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s6 s8 t3 t4 t5 t6 Fr fc s m Σ kx HB EGJ0 KX MC FRM HF1 HF2.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  (* close(fd1) *)
  apply febindJ. eapply JM_mono.
  { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (CLOSEK kx rrm [] fd1 ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity| lia].
    - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & _).
  cbv beta in ENV1.
  destruct (fleaf_call _ [] s s1 m m1 gb js jr HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  rewrite ret_pc_even by (unfold lffb_ret_cx2; first [lia| reflexivity]).
  (* F13c: on to close(fd2) *)
  pose proof lffb_ext_f13c_proof as F13C. unfold lffb_ext_f13c_stmt in F13C.
  eapply wsJ_evt.
  { apply (F13C (wz lffb_ret_cx2) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             s2 (wz (shad FR)) (wz (FR + 528)) s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1 fd2). }
  intros ms2 ->.
  eapply JM_mono.
  { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (CLOSEK (kx - 1 * wC) rrm [] fd2 ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s1 m1 HB1).
    - cbv beta. split; [reflexivity| lia].
    - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ΣJ2 ms3 (POST & GLJ2).
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  cbv beta in ENV2 |- *.
  destruct (fleaf_call _ [] s1 s2' m1 m2 gb js jr HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & _).
  pose proof (fretJ _ rrm ΣJ2 _ s2' m2 HB2 GLJ2 (kx - 2 * wC) ltac:(fcost2)) as EGJ2.
  rewrite ret_pc_even by (unfold lffb_ret_cl; first [lia| reflexivity]).
  (* F26: struct stat's shadow poisoned, the exit *)
  destruct (fexit_pre [] s2' m2 gb js jr HB2 MC2) as ((xf & XF) & X54 & XMI).
  pose proof MC2 as (_ & _ & _ & (_ & _ & _ & SS2 & _) & _).
  pose proof lffb_f26_proof as F26. unfold lffb_f26_stmt in F26.
  eapply evt_cut.
  { apply (F26 (wz lffb_ret_cl) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
             s2 (wz (FR + 528)) (wz fd2) s6 (wz SHB) s8 (wz fd1) (wz FK) t3c t4c t5c t6c xf (repeat z8 54) js Fc fcc m2 FR);
      [exact GEO1| exact SS2| exact X54| exact XF| exact XMI]. }
  intros ms' (m' & -> & S16 & S54 & X0 & MU & WM & MI').
  apply (fexit_wJ s2' m2 m' ΣJ2 (kx - 2 * wC) false true false gb js jr t0c t1c t2c a2c a3c a4c a5c a6c a7c s2 (wz (FR + 528)) (wz fd2)
           s6 (wz SHB) s8 (wz fd1) t3c t4c t5c t6c Fc fcc HB2 EGJ2 ltac:(lia) MC2 FRM2).
  split; [exact S54|]. split; [exact X0|]. split; [discriminate|]. split; [intros _; exact S16|].
  split; [discriminate|]. split; [exact MU|]. split; [exact WM| exact MI'].
Qed.
(** the second fstat, from its call: F13e / F13n (close both, exit) or F13r (the run's shadow cleared, run_init) *)
Lemma mf_stat2J : forall (fuel : nat) (fd1 fd2 : Z) jr
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s6 s8 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z),
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + rpmax + nmd + 2 * Z.of_nat fuel * wL + 14 * wC <= kx -> (fuel <= fuelB)%nat -> fcells m fgb (repeat z8 16) jr -> fbuf m -> frm0 fc -> 1 <= N ->
  3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 ->
  JMs (e_bind e (e_fstat e fd2) (fun st2 =>
                 if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2) else mfile_runA fuel fd1 fd2)) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 =>mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ
    (MS (mkR (wz lffb_ret_s2) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd2) (wz (FR + 528)) a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz (FR + 528)) (wz fd2) s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_fstat) fc None m (seg_rom psegs)).
Proof.
  intros fuel fd1 fd2 jr t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s6 s8 t3 t4 t5 t6 Fr fc s m Σ kx HB EGJ0 KX HFU MC BUF FRM N1 HF1 HF2.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (_ & _ & _ & G4 & _ & _ & SHA & G8).
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  pose proof LAWS as (L_mi & _).
  pose proof MC as (TOP & HDR & PLC & SH & DAT).
  pose proof BUF as (_ & [jst JST] & [jrr JRR]).
  (* fstat(fd2, &st) *)
  apply febindJ. eapply JM_mono.
  { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (FSTATK kx rrm [] fd2 (FR + 528) ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [exists jst; exact JST|]. split; [exact (fcl_at _ s m HB (FR + 528) 128 ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [exact (fs_heldK _ _ _ HB)| exact (fst_acc m _ _ SH)].
    - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros st2 s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (j1 & j2 & MODE & STC & MRx & A0 & RTx)).
  cbv beta in ENV1.
  destruct (fframe_call _ [] s s1 m m1 [(FR + 528, FR + 528 + 128)] (FR + 528) [CB 16 j1; C4 (wz MODE); CB 108 j2]
              fgb (repeat z8 16) jr HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  { constructor; [cbn [fst snd cells_size csize]; lia| constructor]. }
  { lia. }
  { cbn [cells_size csize]. lia. }
  { exact STC. }
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  assert (JRR1 : rw_cells psegs m1 (FR + 688) [CB 320 jrr]).
  { eapply ao_carryK; [exact AO1| exact JRR| |]; cbn [cells_size csize].
    - intros y Hy. unfold RtM2FileB.fkept. right; left. lia.
    - cbn [disjoint_from]. split; [lia| exact I]. }
  assert (CMODE : ro_cells psegs m1 (FR + 544) [C4 (wz MODE)]).
  { pose proof STC as STC'.
    change [CB 16 j1; C4 (wz MODE); CB 108 j2] with ([CB 16 j1] ++ [C4 (wz MODE)] ++ [CB 108 j2]) in STC'.
    apply rwc_app in STC'. destruct STC' as [_ STC']. apply rwc_app in STC'. destruct STC' as [STC' _].
    eapply roc_eq; [exact (proj1 STC')| cbn [cells_size csize]; lia]. }
  rewrite ret_pc_even by (unfold lffb_ret_s2; first [lia| reflexivity]).
  destruct st2.
  - (* a regular file: F13r, the run's shadow zeroed, run_init *)
    destruct (proj1 RTx eq_refl) as [A0Z ISR]. subst a0b. cbn [negb].
    pose proof MC1 as ((x801 & T801) & _ & _ & (_ & _ & _ & _ & _ & SB1 & _) & _).
    destruct (ftop_slots _ _ T801) as (T124 & _ & _ & T188).
    pose proof lffb_f13r_proof as F13R. unfold lffb_f13r_stmt in F13R.
    eapply wsJ_evt.
    { apply (F13R (wz lffb_ret_s2) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               s2 (wz fd2) s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3b t4b t5b t6b jr Fb fcb m1 FR MODE).
      - exact GEO1.
      - exact CMODE.
      - exact MRx.
      - unfold lffb_isreg. exact ISR.
      - rewrite US1. exact T124.
      - rewrite US1. exact T188.
      - exact SB1.
      - exact (L_mi _ _ _ _ _ _ _ (proj1 HB1)). }
    intros ms2 (m2 & -> & J40 & Z40 & MU2 & WM2 & MI2).
    pose proof (fwriteJ (kx - 1 * wC) rrm ΣJ1 [] s1 m1 m2 [(shad FR + 86, shad FR + 126)] [] HB1 EGJ1
                  ltac:(rewrite app_nil_r; exact MU2) WM2 MI2 ltac:(constructor; [cbn [fst snd]; lia| constructor])
                  ltac:(constructor)) as EGJ1w.
    destruct (fwrite [] s1 m1 m2 [(shad FR + 86, shad FR + 126)] [] HB1) as [HB2 AO2].
    { rewrite app_nil_r. exact MU2. }
    { exact WM2. }
    { exact MI2. }
    { constructor; [cbn [fst snd]; lia| constructor]. }
    { constructor. }
    assert (MC2 : fcells m2 fgb (repeat z8 16) (repeat z8 40)).
    { apply (fcells_shw m1 m2 fgb (repeat z8 16) jr fgb (repeat z8 16) (repeat z8 40) (shad FR + 86) (shad FR + 126)
               MC1 MU2 WM2).
      - right; right. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact J40].
      - destruct (fin_frsh _ s1 m1 HB1) as [N0|[H|H]]; [lia| left; lia| right; lia]. }
    assert (JR2 : exists j : list byte, rw_cells psegs m2 (FR + 688) [CB 320 j]).
    { exists jrr. eapply rw_cells_transport; [exact JRR1| exact MU2| exact WM2|].
      cbn [cells_size csize disjoint_from]. split; [lia| exact I]. }
    exact (mf_runAJ fuel fd1 fd2 t0b t1b t2b a2b a3b a4b a5b a6b a7b s6 s8 t3b t4b t5b t6b Fb fcb s1 m2 ΣJ1 (kx - 1 * wC)
             HB2 EGJ1w ltac:(lia) HFU MC2 JR2 FRM1 HF1 HF2).
  - (* not a regular file, or the fstat failed: F13n / F13e, then mf_close12J *)
    cbn [negb].
    destruct A0 as [A0|A0]; subst a0b.
    + assert (NREG : lffb_isreg MODE = false).
      { destruct (lffb_isreg MODE) eqn:E; [| reflexivity]. exfalso.
        assert (H : false = true) by (apply RTx; split; [reflexivity| unfold lffb_isreg in E; exact E]).
        discriminate H. }
      pose proof lffb_f13n_proof as F13N. unfold lffb_f13n_stmt in F13N.
      eapply wsJ_evt.
      { apply (F13N (wz lffb_ret_s2) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
                 s2 (wz (shad FR)) (wz fd2) s6 (wz SHB) s8 (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1 FR fd1 MODE);
          [exact GEO1| exact CMODE| exact MRx| exact NREG]. }
      intros ms2 (a1' & ->).
      exact (mf_close12J fd1 fd2 fgb (repeat z8 16) jr t0b t1b t2b a1' a2b a3b a4b a5b a6b a7b s2 s6 s8 t3b t4b t5b t6b
               Fb fcb s1 m1 ΣJ1 (kx - 1 * wC) HB1 EGJ1 ltac:(lia) MC1 FRM1 HF1 HF2).
    + pose proof lffb_f13e_proof as F13E. unfold lffb_f13e_stmt in F13E.
      eapply wsJ_evt.
      { apply (F13E (wz lffb_ret_s2) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
                 s2 (wz (shad FR)) (wz (FR + 528)) (wz fd2) s6 (wz SHB) s8 (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1
                 fd1 (-1)); lia. }
      intros ms2 ->.
      exact (mf_close12J fd1 fd2 fgb (repeat z8 16) jr t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b s2 s6 s8 t3b t4b t5b t6b
               Fb fcb s1 m1 ΣJ1 (kx - 1 * wC) HB1 EGJ1 ltac:(lia) MC1 FRM1 HF1 HF2).
Qed.

(** ** 8. [JK] The front (v6), middle: the first open's return (F8f / F8c), the first fstat (F9e / F9n / F9o), the second
    open (F11, F12x / F12f), each failure a close / free and an exit (F10, F10r, ext_F10q, F26) *)

(** from the second open's return (ret_o2, FD1 in a0): F11, free(path), then F12x (refused: close(FD0), exit) or
    F12f (fstat(FD1)) and [mf_stat2] *)
Lemma mf_open2J : forall (fuel : nat) (fd1 : Z) (pp : ptr) jr
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s6 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z),
  fhb [(pp, N + 1)] s m -> envGk kx rrm Σ c s m [(pp, N + 1)] sp0 tp lo -> kb + rpmax + nmd + 2 * Z.of_nat fuel * wL + 16 * wC <= kx ->
  (fuel <= fuelB)%nat -> fcells m fgb (repeat z8 16) jr -> fbuf m -> frm0 fc -> 1 <= N -> 3 <= fd1 < 2 ^ 31 ->
  LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Namei.path_has_slash (zbytes fname) = false ->
  cstr psegs m (addr pp) fname -> 0 < addr pp -> addr pp + (N + 1) < 2 ^ 63 ->
  JMs (e_bind e (e_open e fname) (fun fd2 =>
                 e_bind e (e_free e pp) (fun _ =>
                 if fd2 <? 0 then e_close e fd1 else
                 e_bind e (e_fstat e fd2) (fun st2 =>
                 if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2) else mfile_runA fuel fd1 fd2)))) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 =>mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ
    (MS (mkR (wz lffb_ret_o2) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (addr pp)) (wz lffb_oflags) a2 a3 a4 a5 a6 a7
             (wz (addr pp)) (wz (shad FR)) (wz (FR + 528)) s5 s6 (wz SHB) (wz N) (wz fd1) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_open) fc None m (seg_rom psegs)).
Proof.
  intros fuel fd1 pp jr t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s6 t3 t4 t5 t6 Fr fc s m Σ kx HB EGJ0 KX HFU MC BUF FRM N1 HF1 NSL CSTR PP0 PPH.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  (* open(C, ...) again: the expected bytes' descriptor *)
  apply febindJ. eapply JM_mono.
  { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (OPENK kx rrm [(pp, N + 1)] pp (N + 1) fname ltac:(fcost) ltac:(left; reflexivity)
                ltac:(unfold rlen, fname; rewrite length_map; lia))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity|]. split; [first [reflexivity| vm_compute; reflexivity]|]. split; [exact CSTR|].
      split; [lia|]. split; [exact NSL|]. split; [lia|].
      unfold rlen, fname. rewrite length_map. replace (Z.of_nat (length rest) + 1) with (N + 1) by lia.
      eapply (acc_in_owned addr env _ _ _ _ _ _ _ pp (N + 1)); [exact LSO| exact (fesp _ s m HB)| left; reflexivity| lia| lia].
    - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros fd2 s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (OA & OR)).
  subst a0b. cbv beta in ENV1.
  destruct (fleaf_call _ [(pp, N + 1)] s s1 m m1 _ _ _ HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  pose proof (fbuf_leaf m m1 AO1 BUF) as BUF1.
  rewrite ret_pc_even by (unfold lffb_ret_o2; first [lia| reflexivity]).  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.
  (* F11: s5 = fd2; on to free(path) *)
  pose proof lffb_f11_proof as F11. unfold lffb_f11_stmt in F11.
  eapply wsJ_evt.
  { apply (F11 (wz lffb_ret_o2) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
             (wz (shad FR)) (wz (FR + 528)) s5 s6 (wz SHB) (wz N) (wz fd1) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1
             (addr pp) fd2). }
  intros ms2 ->.
  apply febindJ. eapply JM_mono.
  { apply (GzCallJB.call_contractJ2c_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _ _
             (FREEK (kx - 1 * wC) rrm [] [] pp (N + 1) ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s1 m1 HB1).
    - split; [reflexivity| exact (fs_heldK _ _ _ HB1)].
    (* KFIX F1: the call's caller frame, its SITE_TRACES row *)
    - apply (RtHarnCfB.harn_cf_uw m1 lffb_ret_fp (wz fsp) sp0 rax s0x);
        [unfold lffb_ret_fp; RtHarnCfB.harn_row| unfold lffb_ret_fp; lia| exact HENT| rewrite USP; lia| Z.div_mod_to_equations; lia|
         exact (ftop_fr16 m1 (proj1 MC1))].
    - rewrite USP. pose proof (HCS RCFree) as HC0. pose proof fsp_bound as FB0. clear - HC0 FB0. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ΣJ2 ms3 (POST & GLJ2).
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  cbv beta in ENV2.
  destruct (fleaf_call _ [] s1 s2' m1 m2 _ _ _ HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
  pose proof (fretJ _ rrm ΣJ2 _ s2' m2 HB2 GLJ2 (kx - 2 * wC) ltac:(fcost2)) as EGJ2.
  pose proof (fbuf_leaf m1 m2 AO2 BUF1) as BUF2.
  rewrite ret_pc_even by (unfold lffb_ret_fp; first [lia| reflexivity]).
  destruct (Z.ltb_spec fd2 0) as [GN|GP].
  - (* the second open failed: F12x, close(fd1), F26 *)
    pose proof lffb_f12x_proof as F12X. unfold lffb_f12x_stmt in F12X.
    eapply wsJ_evt.
    { apply (F12X (wz lffb_ret_fp) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
               (wz (addr pp)) (wz (shad FR)) (wz (FR + 528)) s6 (wz SHB) (wz N) (wz FK) (wz FR) t3c t4c t5c t6c Fc fcc m2
               fd1 fd2); lia. }
    intros ms4 ->.
    eapply JM_mono.
    { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
               (CLOSEK (kx - 2 * wC) rrm [] fd1 ltac:(fcost))).
      - eapply fespJ; eassumption.
      - exact (fesp _ s2' m2 HB2).
      - cbv beta. split; [reflexivity| lia].
      - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
      - rewrite USP. exact G16.
      - exact FRM2. }
    intros [] s3' ΣJ3 ms5 (POST & GLJ3).
    destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                      & m3 & -> & FRM3 & ENV3 & FRAME3 & KEEP3 & _).
    cbv beta in ENV3 |- *.
    destruct (fleaf_call _ [] s2' s3' m2 m3 _ _ _ HB2 MC2 FRAME3 ENV3) as (HB3 & MC3 & _).
    pose proof (fretJ _ rrm ΣJ3 _ s3' m3 HB3 GLJ3 (kx - 3 * wC) ltac:(fcost2)) as EGJ3.
    rewrite ret_pc_even by (unfold lffb_ret_cl; first [lia| reflexivity]).
    destruct (fexit_pre [] s3' m3 _ _ _ HB3 MC3) as ((xf & XF) & X54 & XMI).
    pose proof MC3 as (_ & _ & _ & (_ & _ & _ & SS3 & _) & _).
    pose proof lffb_f26_proof as F26. unfold lffb_f26_stmt in F26.
    eapply evt_cut.
    { apply (F26 (wz lffb_ret_cl) (wz fsp) gp tp t0d t1d t2d sp0 (wz S1) a0d a1d a2d a3d a4d a5d a6d a7d
               (wz (addr pp)) (wz (FR + 528)) (wz fd2) s6 (wz SHB) (wz N) (wz fd1) (wz FK) t3d t4d t5d t6d xf
               (repeat z8 54) (repeat z8 16) Fd fcd m3 FR);
        [exact GEO1| exact SS3| exact X54| exact XF| exact XMI]. }
    intros ms' (m' & -> & S16 & S54 & X0 & MU & WM & MI').
    apply (fexit_wJ s3' m3 m' ΣJ3 (kx - 3 * wC) false true false fgb (repeat z8 16) jr t0d t1d t2d a2d a3d a4d a5d a6d a7d (wz (addr pp))
             (wz (FR + 528)) (wz fd2) s6 (wz SHB) (wz N) (wz fd1) t3d t4d t5d t6d Fd fcd HB3 EGJ3 ltac:(lia) MC3 FRM3).
    split; [exact S54|]. split; [exact X0|]. split; [discriminate|]. split; [intros _; exact S16|].
    split; [discriminate|]. split; [exact MU|]. split; [exact WM| exact MI'].
  - (* both descriptors open: F12f, fstat(fd2) *)
    assert (HF2 : 3 <= fd2 < 2 ^ 31) by lia.
    pose proof lffb_f12f_proof as F12F. unfold lffb_f12f_stmt in F12F.
    eapply wsJ_evt.
    { apply (F12F (wz lffb_ret_fp) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
               (wz (addr pp)) (wz (shad FR)) s6 (wz SHB) (wz N) (wz fd1) (wz FK) (wz FR) t3c t4c t5c t6c Fc fcc m2 FR fd2);
        lia. }
    intros ms4 ->.
    exact (mf_stat2J fuel fd1 fd2 jr t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz (addr pp)) s6 (wz N) t3c t4c t5c t6c Fc fcc
             s2' m2 ΣJ2 (kx - 2 * wC) HB2 EGJ2 ltac:(lia) HFU MC2 BUF2 FRM2 N1 HF1 HF2).
Qed.
(** close(FD0) (its call at ret_cx: the first fstat refused or no regular file), F10, free(path), F10r, the exit *)
Lemma mf_closefreeJ : forall (fd1 : Z) (pp : ptr) (gb : byte) js jr
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s8 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z),
  fhb [(pp, N + 1)] s m -> envGk kx rrm Σ c s m [(pp, N + 1)] sp0 tp lo -> kb + 3 * wC <= kx -> fcells m gb js jr -> frm0 fc -> 3 <= fd1 < 2 ^ 31 ->
  JMs (e_bind e (e_close e fd1) (fun _ => e_free e pp)) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 =>mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ
    (MS (mkR (wz lffb_ret_cx) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd1) a1 a2 a3 a4 a5 a6 a7
             (wz (addr pp)) (wz (shad FR)) s4 s5 s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_close) fc None m (seg_rom psegs)).
Proof.
  intros fd1 pp gb js jr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s8 t3 t4 t5 t6 Fr fc s m Σ kx HB EGJ0 KX MC FRM HF1.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  (* close(fd1) *)
  apply febindJ. eapply JM_mono.
  { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (CLOSEK kx rrm [(pp, N + 1)] fd1 ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity| lia].
    - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & _).
  cbv beta in ENV1.
  destruct (fleaf_call _ [(pp, N + 1)] s s1 m m1 gb js jr HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  rewrite ret_pc_even by (unfold lffb_ret_cx; first [lia| reflexivity]).
  (* F10: on to free(path) *)
  pose proof lffb_f10_proof as F10. unfold lffb_f10_stmt in F10.
  eapply wsJ_evt.
  { apply (F10 (wz lffb_ret_cx) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             (wz (shad FR)) s4 s5 s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1 (addr pp)). }
  intros ms2 ->.
  eapply JM_mono.
  { apply (GzCallJB.call_contractJ2c_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _ _
             (FREEK (kx - 1 * wC) rrm [] [] pp (N + 1) ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s1 m1 HB1).
    - split; [ reflexivity| exact (fs_heldK _ _ _ HB1)].
    (* KFIX F1: the call's caller frame, its SITE_TRACES row *)
    - apply (RtHarnCfB.harn_cf_uw m1 lffb_ret_fpx (wz fsp) sp0 rax s0x);
        [unfold lffb_ret_fpx; RtHarnCfB.harn_row| unfold lffb_ret_fpx; lia| exact HENT| rewrite USP; lia| Z.div_mod_to_equations; lia|
         exact (ftop_fr16 m1 (proj1 MC1))].
    - rewrite USP. pose proof (HCS RCFree) as HC0. pose proof fsp_bound as FB0. clear - HC0 FB0. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ΣJ2 ms3 ( POST & GLJ2).
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  cbv beta in ENV2 |- *.
  destruct (fleaf_call _ [] s1 s2' m1 m2 gb js jr HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & _).
  pose proof (fretJ _ rrm ΣJ2 _ s2' m2 HB2 GLJ2 (kx - 2 * wC) ltac:(fcost2)) as EGJ2.
  rewrite ret_pc_even by (unfold lffb_ret_fpx; first [lia| reflexivity]).
  (* F10r: struct stat's shadow poisoned, the exit *)
  destruct (fexit_pre [] s2' m2 gb js jr HB2 MC2) as ((xf & XF) & X54 & XMI).
  pose proof MC2 as (_ & _ & _ & (_ & _ & _ & SS2 & _) & _).
  pose proof lffb_f10r_proof as F10R. unfold lffb_f10r_stmt in F10R.
  eapply evt_cut.
  { apply (F10R (wz lffb_ret_fpx) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
             (wz (addr pp)) s4 s5 s6 (wz SHB) s8 (wz fd1) (wz FK) t3c t4c t5c t6c xf (repeat z8 54) js Fc fcc m2 FR);
      [exact GEO1| exact SS2| exact X54| exact XF| exact XMI]. }
  intros ms' (m' & -> & S16 & S54 & X0 & MU & WM & MI').
  apply (fexit_wJ s2' m2 m' ΣJ2 (kx - 2 * wC) false true false gb js jr t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz (addr pp)) s4 s5
           s6 (wz SHB) s8 (wz fd1) t3c t4c t5c t6c Fc fcc HB2 EGJ2 ltac:(lia) MC2 FRM2).
  split; [exact S54|]. split; [exact X0|]. split; [discriminate|]. split; [intros _; exact S16|].
  split; [discriminate|]. split; [exact MU|]. split; [exact WM| exact MI'].
Qed.
(** from the first open's return (ret_o1, FD0 in a0, the path copy [pp] owned and holding the NUL-terminated
    name): F8f (refused: free, exit) or F8c (the struct stat's 16 shadow bytes cleared, fstat(FD0)) and
    [mf_stat1] *)
Lemma mf_open1J : forall (fuel : nat) (pp : ptr) js jr
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z),
  fhb [(pp, N + 1)] s m -> envGk kx rrm Σ c s m [(pp, N + 1)] sp0 tp lo -> kb + rpmax + nmd + 2 * Z.of_nat fuel * wL + 18 * wC <= kx ->
  (fuel <= fuelB)%nat ->
  LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Namei.path_has_slash (zbytes fname) = false -> fcells m fgb js jr -> fbuf m -> frm0 fc -> 1 <= N ->
  cstr psegs m (addr pp) fname -> 0 < addr pp -> addr pp + (N + 1) < 2 ^ 63 ->
  JMs (mf_open_modelA fuel pp) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 =>mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ
    (MS (mkR (wz lffb_ret_o1) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (addr pp)) (wz lffb_oflags) a2 a3 a4 a5 a6 a7
             (wz (addr pp)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_open) fc None m (seg_rom psegs)).
Proof.
  intros fuel pp js jr t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 Fr fc s m Σ kx HB EGJ0 KX HFU NSL MC BUF FRM N1 CSTR PP0 PPH.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (_ & _ & _ & G4 & _ & _ & SHA & G8).
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  pose proof LAWS as (L_mi & _).
  unfold mf_open_modelA.
  (* open(C, O_RDONLY | O_NOFOLLOW | O_NONBLOCK): the data's descriptor *)
  apply febindJ. eapply JM_mono.
  { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (OPENK kx rrm [(pp, N + 1)] pp (N + 1) fname ltac:(fcost) ltac:(left; reflexivity)
                ltac:(unfold rlen, fname; rewrite length_map; lia))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity|]. split; [first [reflexivity| vm_compute; reflexivity]|]. split; [exact CSTR|].
      split; [lia|]. split; [exact NSL|]. split; [lia|].
      unfold rlen, fname. rewrite length_map. replace (Z.of_nat (length rest) + 1) with (N + 1) by lia.
      eapply (acc_in_owned addr env _ _ _ _ _ _ _ pp (N + 1)); [exact LSO| exact (fesp _ s m HB)| left; reflexivity| lia| lia].
    - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros fd1 s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (OA & OR)).
  subst a0b. cbv beta in ENV1.
  destruct (fleaf_call _ [(pp, N + 1)] s s1 m m1 _ _ _ HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  pose proof (fbuf_leaf m m1 AO1 BUF) as BUF1.
  rewrite ret_pc_even by (unfold lffb_ret_o1; first [lia| reflexivity]).
  pose proof MC1 as ((x801 & T801) & _).
  pose proof (ftop80_s32 _ _ T801) as T32.
  destruct (Z.ltb_spec fd1 0) as [FN|FP].
  - (* the first open failed: F8f, free(path), F10q: the exit *)
    pose proof lffb_f8f_proof as F8F. unfold lffb_f8f_stmt in F8F.
    eapply wsJ_evt.
    { apply (F8F (wz lffb_ret_o1) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1 FR (addr pp) fd1);
        [exact GEO1| rewrite US1; exact T32| lia]. }
    intros ms2 ->.
    eapply JM_mono.
    { apply (GzCallJB.call_contractJ2c_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _ _
               (FREEK (kx - 1 * wC) rrm [] [] pp (N + 1) ltac:(fcost))).
      - eapply fespJ; eassumption.
      - exact (fesp _ s1 m1 HB1).
      - split; [reflexivity| exact (fs_heldK _ _ _ HB1)].
      (* KFIX F1: the call's caller frame, its SITE_TRACES row *)
      - apply (RtHarnCfB.harn_cf_uw m1 lffb_ret_fpo (wz fsp) sp0 rax s0x);
          [unfold lffb_ret_fpo; RtHarnCfB.harn_row| unfold lffb_ret_fpo; lia| exact HENT| rewrite USP; lia| Z.div_mod_to_equations; lia|
           exact (ftop_fr16 m1 (proj1 MC1))].
      - rewrite USP. pose proof (HCS RCFree) as HC0. pose proof fsp_bound as FB0. clear - HC0 FB0. lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
    intros [] s2' ΣJ2 ms3 (POST & GLJ2).
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
    cbv beta in ENV2 |- *.
    destruct (fleaf_call _ [] s1 s2' m1 m2 _ _ _ HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & _).
    pose proof (fretJ _ rrm ΣJ2 _ s2' m2 HB2 GLJ2 (kx - 2 * wC) ltac:(fcost2)) as EGJ2.
    rewrite ret_pc_even by (unfold lffb_ret_fpo; first [lia| reflexivity]).
    destruct (fexit_pre [] s2' m2 _ _ _ HB2 MC2) as ((xf & XF) & X54 & XMI).
    pose proof lffb_ext_f10q_proof as F10Q. unfold lffb_ext_f10q_stmt in F10Q.
    eapply evt_cut.
    { apply (F10Q (wz lffb_ret_fpo) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
               (wz (addr pp)) (wz (FR + 528)) s5 s6 (wz SHB) (wz N) (wz P) (wz FK) t3c t4c t5c t6c xf (repeat z8 54)
               Fc fcc m2 FR); [exact GEO1| exact X54| exact XF| exact XMI]. }
    intros ms' (m' & -> & S54 & X0 & MU & WM & MI').
    apply (fexit_wJ s2' m2 m' ΣJ2 (kx - 2 * wC) false false false fgb js jr t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz (addr pp))
             (wz (FR + 528)) s5 s6 (wz SHB) (wz N) (wz P) t3c t4c t5c t6c Fc fcc HB2 EGJ2 ltac:(lia) MC2 FRM2).
    split; [exact S54|]. split; [exact X0|]. split; [discriminate|]. split; [discriminate|]. split; [discriminate|].
    split; [exact MU|]. split; [exact WM| exact MI'].
  - (* F8c: struct stat's shadow zeroed; fstat(fd1, &st) *)
    assert (HF1 : 3 <= fd1 < 2 ^ 31) by lia.
    pose proof MC1 as (_ & _ & _ & (_ & _ & _ & SS1 & _) & _).
    pose proof lffb_f8c_proof as F8C. unfold lffb_f8c_stmt in F8C.
    eapply wsJ_evt.
    { apply (F8C (wz lffb_ret_o1) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (addr pp)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3b t4b t5b t6b js Fb fcb m1 FR fd1);
        [exact GEO1| rewrite US1; exact T32| lia| exact SS1| exact (L_mi _ _ _ _ _ _ _ (proj1 HB1))]. }
    intros ms2 (m2 & -> & J16 & Z16 & MU2 & WM2 & MI2).
    pose proof (fwriteJ (kx - 1 * wC) rrm ΣJ1 _ s1 m1 m2 [(shad FR + 66, shad FR + 82)] [] HB1 EGJ1
                  ltac:(rewrite app_nil_r; exact MU2) WM2 MI2 ltac:(constructor; [cbn [fst snd]; lia| constructor])
                  ltac:(constructor)) as EGJ1w.
    destruct (fwrite [(pp, N + 1)] s1 m1 m2 [(shad FR + 66, shad FR + 82)] [] HB1) as [HB2 AO2].
    { rewrite app_nil_r. exact MU2. }
    { exact WM2. }
    { exact MI2. }
    { constructor; [cbn [fst snd]; lia| constructor]. }
    { constructor. }
    assert (MC2 : fcells m2 fgb (repeat z8 16) jr).
    { apply (fcells_shw m1 m2 fgb js jr fgb (repeat z8 16) jr (shad FR + 66) (shad FR + 82) MC1 MU2 WM2).
      - right; left. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact J16].
      - destruct (fin_frsh _ s1 m1 HB1) as [N0|[H|H]]; [lia| left; lia| right; lia]. }
    assert (BUF2 : fbuf m2).
    { eapply fbuf_tr; [exact MU2| exact WM2| exact BUF1| | |]; cbn [disjoint_from]; split; try exact I; lia. }
    assert (CSTR2 : cstr psegs m2 (addr pp) fname).
    { apply (fcstr_munch m1 m2 [(shad FR + 66, shad FR + 82)] (addr pp)); [| exact MU2|].
      - eapply (fcstr_keeps m m1 _ pp (N + 1)); [exact CSTR| exact KEEP1| left; reflexivity| lia].
      - intros x Hx. cbn [outside]. split; [| exact I].
        destruct (fown_sh _ s1 m1 pp (N + 1) 66 16 HB1 ltac:(left; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(lia)) as [H|H]; lia. }
    pose proof BUF2 as (_ & [jst JST] & _).
    pose proof MC2 as (_ & _ & _ & SH2 & _).
    apply febindJ. eapply JM_mono.
    { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
               (FSTATK (kx - 1 * wC) rrm [(pp, N + 1)] fd1 (FR + 528) ltac:(fcost))).
      - eapply fespJ; eassumption.
      - exact (fesp _ s1 m2 HB2).
      - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [Z.div_mod_to_equations; lia|].
        split; [exists jst; exact JST|].
        split; [exact (fcl_at _ s1 m2 HB2 (FR + 528) 128 ltac:(lia) ltac:(lia) ltac:(lia))|].
        split; [exact (fs_heldK _ _ _ HB2)| exact (fst_acc m2 _ _ SH2)].
      - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
    intros st1 s2' ΣJ2 ms3 (POST & GLJ2).
    destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                      & m3 & -> & FRM3 & ENV3 & FRAME3 & KEEP3 & (j1 & j2 & MODE & STC & MRx & A0 & ST1)).
    cbv beta in ENV3.
    destruct (fframe_call _ [(pp, N + 1)] s1 s2' m2 m3 [(FR + 528, FR + 528 + 128)] (FR + 528)
                [CB 16 j1; C4 (wz MODE); CB 108 j2] fgb (repeat z8 16) jr HB2 MC2 FRAME3 ENV3) as (HB3 & MC3 & AO3).
    { constructor; [cbn [fst snd cells_size csize]; lia| constructor]. }
    { lia. }
    { cbn [cells_size csize]. lia. }
    { exact STC. }
    pose proof (fretJ _ rrm ΣJ2 _ s2' m3 HB3 GLJ2 (kx - 2 * wC) ltac:(fcost2)) as EGJ2.
    assert (BUF3 : fbuf m3).
    { pose proof BUF2 as ([jgc JGC] & _ & [jrr JRR]). split; [|split].
      - exists jgc. eapply ao_carryK; [exact AO3| exact JGC| |]; cbn [cells_size csize];
          [intros y Hy; unfold RtM2FileB.fkept; right; left; lia| cbn [disjoint_from]; split; [lia| exact I]].
      - destruct (rw_cells_forget psegs m3 (FR + 528) _ STC) as [j3 J3]. cbn [cells_size csize app] in J3.
        exists j3. exact J3.
      - exists jrr. eapply ao_carryK; [exact AO3| exact JRR| |]; cbn [cells_size csize];
          [intros y Hy; unfold RtM2FileB.fkept; right; left; lia| cbn [disjoint_from]; split; [lia| exact I]]. }
    assert (CMODE : ro_cells psegs m3 (FR + 544) [C4 (wz MODE)]).
    { pose proof STC as STC'.
      change [CB 16 j1; C4 (wz MODE); CB 108 j2] with ([CB 16 j1] ++ [C4 (wz MODE)] ++ [CB 108 j2]) in STC'.
      apply rwc_app in STC'. destruct STC' as [_ STC']. apply rwc_app in STC'. destruct STC' as [STC' _].
      eapply roc_eq; [exact (proj1 STC')| cbn [cells_size csize]; lia]. }
    rewrite ret_pc_even by (unfold lffb_ret_s1; first [lia| reflexivity]).
    destruct st1.
    + (* a regular file: F9o, the second open *)
      destruct (proj1 ST1 eq_refl) as [A0Z ISR]. subst a0d. cbn [negb].
      assert (CSTR3 : cstr psegs m3 (addr pp) fname)
        by (eapply (fcstr_keeps m2 m3 _ pp (N + 1)); [exact CSTR2| exact KEEP3| left; reflexivity| lia]).
      pose proof lffb_f9o_proof as F9O. unfold lffb_f9o_stmt in F9O.
      eapply wsJ_evt.
      { apply (F9O (wz lffb_ret_s1) (wz fsp) gp tp t0d t1d t2d sp0 (wz S1) a1d a2d a3d a4d a5d a6d a7d
                 (wz (shad FR)) s5 s6 (wz SHB) (wz N) (wz fd1) (wz FK) (wz FR) t3d t4d t5d t6d Fd fcd m3 FR (addr pp) MODE);
          [exact GEO1| exact CMODE| exact MRx| unfold lffb_isreg; exact ISR]. }
      intros ms4 ->.
      exact (mf_open2J fuel fd1 pp jr t0d t1d t2d a2d a3d a4d a5d a6d a7d s5 s6 t3d t4d t5d t6d Fd fcd s2' m3 ΣJ2 (kx - 2 * wC)
               HB3 EGJ2 ltac:(lia) HFU MC3 BUF3 FRM3 N1 HF1 NSL CSTR3 PP0 PPH).
    + (* not a regular file, or the fstat failed: F9n / F9e, then mf_closefreeJ *)
      cbn [negb].
      destruct A0 as [A0|A0]; subst a0d.
      * assert (NREG : lffb_isreg MODE = false).
        { destruct (lffb_isreg MODE) eqn:E; [| reflexivity]. exfalso.
          assert (H : false = true) by (apply ST1; split; [reflexivity| unfold lffb_isreg in E; exact E]).
          discriminate H. }
        pose proof lffb_f9n_proof as F9N. unfold lffb_f9n_stmt in F9N.
        eapply wsJ_evt.
        { apply (F9N (wz lffb_ret_s1) (wz fsp) gp tp t0d t1d t2d sp0 (wz S1) a1d a2d a3d a4d a5d a6d a7d
                   (wz (addr pp)) (wz (shad FR)) s5 s6 (wz SHB) (wz N) (wz FK) (wz FR) t3d t4d t5d t6d Fd fcd m3
                   FR fd1 MODE); [exact GEO1| exact CMODE| exact MRx| exact NREG]. }
        intros ms4 (a1' & ->).
        exact (mf_closefreeJ fd1 pp fgb (repeat z8 16) jr t0d t1d t2d a1' a2d a3d a4d a5d a6d a7d (wz (FR + 528)) s5 s6
                 (wz N) t3d t4d t5d t6d Fd fcd s2' m3 ΣJ2 (kx - 2 * wC) HB3 EGJ2 ltac:(lia) MC3 FRM3 HF1).
      * pose proof lffb_f9e_proof as F9E. unfold lffb_f9e_stmt in F9E.
        eapply wsJ_evt.
        { apply (F9E (wz lffb_ret_s1) (wz fsp) gp tp t0d t1d t2d sp0 (wz S1) a1d a2d a3d a4d a5d a6d a7d
                   (wz (addr pp)) (wz (shad FR)) (wz (FR + 528)) s5 s6 (wz SHB) (wz N) (wz FK) (wz FR) t3d t4d t5d t6d
                   Fd fcd m3 fd1 (-1)); lia. }
        intros ms4 ->.
        exact (mf_closefreeJ fd1 pp fgb (repeat z8 16) jr t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d (wz (FR + 528)) s5 s6
                 (wz N) t3d t4d t5d t6d Fd fcd s2' m3 ΣJ2 (kx - 2 * wC) HB3 EGJ2 ltac:(lia) MC3 FRM3 HF1).
Qed.

(** ** 9. [JK] The front (v6), the path copy: malloc(N + 1), memcpy, the NUL behind ASan's check (F6, F7), the first open *)

(** a harness write inside the blocks it owns (the path's NUL): env by law_own_write; the cells, the free stack's
    and the input's shadow by the owned blocks' placement (law_stack_sep, law_client_sep, LA7).  The N-11-08 text's
    fown_write on the v6 frame (1568 bytes, 196 shadow bytes) and the v6 cells *)
Lemma fown_write : forall O s m m' gb js jr W,
  fhb O s m -> fcells m gb js jr -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => exists p k, In (p, k) O /\ addr p <= fst iv /\ snd iv <= addr p + k) W ->
  Forall (fun iv => fst iv < snd iv) W ->
  fhb O s m' /\ fcells m' gb js jr /\ agree_outK W fkept m m'.
Proof.
  intros O s m m' gb js jr W HB MC MU WM MI' HW HNE.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof fgeo as (SPR & SBd & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof HGEO as (_ & _ & _ & _ & _ & _ & SHA & _).
  pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP.
  pose proof (L_csep _ _ _ _ _ _ _ _ _ E CL) as CSEP.
  pose proof (fown_apart O s m HB) as FAP.
  (* an owned interval: off the stack, the frame's client part, the input *)
  assert (INO : forall p k, In (p, k) O ->
            (addr p + k <= lo \/ bv_unsigned sp0 <= addr p) /\ (FR + 1560 <= addr p \/ addr p + k <= FR)
            /\ (P + N <= addr p \/ addr p + k <= P)).
  { intros p k Hin.
    assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
      by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
    rewrite Forall_forall in SSEP, CSEP, FAP.
    pose proof (SSEP _ Hfp) as H1. pose proof (CSEP _ Hfp) as H2. pose proof (FAP _ Hfp) as H3.
    cbn [fst snd] in H1, H2, H3. lia. }
  (* the shadow of a frame byte (client of a call at the callees' sp) is no owned byte (LA7) *)
  assert (SHO : forall p k x, In (p, k) O -> FR <= x < FR + 1560 -> shad x < addr p \/ addr p + k <= shad x).
  { intros p k x Hin Hx.
    pose proof (LA7 c s m O (wz fsp) tp lo FR 1560 x (fesp O s m HB) (fcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia))
                  Hx) as H.
    rewrite Forall_forall in H.
    assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
      by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
    pose proof (H _ Hfp) as H'. cbn [fst snd] in H'. lia. }
  assert (DJ : forall A n, (forall p k, In (p, k) O -> 0 < k -> A + n <= addr p \/ addr p + k <= A) ->
                 Forall (fun iv => fst iv < snd iv) W -> disjoint_from W A n).
  { intros A n HA HNN. clear - HW HA HNN. induction W as [|[l h] W IH]; cbn; [exact I|].
    inversion HW as [|? ? (p & k & Hin & H1 & H2) Hr]; subst. inversion HNN as [|? ? Hlh HNr]; subst.
    cbn [fst snd] in H1, H2, Hlh.
    split; [pose proof (HA p k Hin ltac:(lia)); lia| exact (IH Hr HNr)]. }
  assert (SUB : forall x, outside ((lo, bv_unsigned sp0) :: fp_of addr O) x -> outside W x).
  { intros x (_ & Hxo). clear - HW Hxo. induction W as [|[l h] W IH]; cbn; [exact I|].
    inversion HW as [|? ? (p & k & Hin & H1 & H2) Hr]; subst. cbn [fst snd] in H1, H2.
    split; [| exact (IH Hr)].
    assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
      by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
    clear - Hfp Hxo H1 H2. induction (fp_of addr O) as [|[l' h'] L IHL]; [destruct Hfp|].
    destruct Hfp as [Eq|Hin']; [inversion Eq; subst; destruct Hxo as [Hx _]; lia|].
    exact (IHL (proj2 Hxo) Hin'). }
  destruct (L_own c s m m' O sp0 tp lo E ltac:(eapply munch_weaken; [exact SUB| exact MU]) WM MI') as [E2 F2].
  split.
  - split; [exact E2|]. split.
    { eapply L_ftr; [exact FRA|]. eapply L_fmono; [exact F2| lia| intros x _; exact I]. }
    split; [|split; [exact CL|split; [|split; [exact ARM|]]]].
    + intros a Ha1 Ha2 Ha3. eapply zshR_munch; [exact (ZF a Ha1 Ha2 Ha3)| exact MU|]. change (Z.of_nat 1) with 1.
      apply DJ; [| exact HNE]. intros p k Hin Hk.
      assert (UL : bv_unsigned (wz lo) = lo) by (apply unsigned_lit; lia).
      assert (EL : env c s m O (wz lo) tp lo) by (eapply call_env; [exact LAWS| exact E| rewrite UL; lia]).
      assert (CA : client c s (wz lo) a 8) by (eapply L_cown; [exact E| rewrite UL; lia| lia]).
      pose proof (LA7 c s m O (wz lo) tp lo a 8 a EL CA ltac:(lia)) as H. rewrite Forall_forall in H.
      assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
        by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
      pose proof (H _ Hfp) as H'. cbn [fst snd] in H'. lia.
    + eapply acc_munch; [exact MU| | exact AC]. intros i Hi. apply DJ; [| exact HNE]. intros p k Hin Hk.
      pose proof (LA7 c s m O sp0 tp lo P N (P + i) E CL ltac:(lia)) as H.
      rewrite Forall_forall in H.
      assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
        by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
      pose proof (H _ Hfp) as H'. cbn [fst snd] in H'. change (Z.of_nat 1) with 1. lia.
    + (* r12: an own write has no footprint: the slot stays held *)
      eapply (ff_held O O s s m m' sp0 sp0 [] E E2 ARM HLD F2). intros x _. exact I.
  - assert (AO : agree_outK W fkept m m') by (apply ao_munchK; exact MU).
    split; [| exact AO].
    pose proof MC as (TOP & (x0 & HD) & PLC & (SA & SG & S65 & SS & S82 & SB & SC & SD & SE & SF) & DAT).
    assert (SSH : forall i n, 0 <= i -> i + n <= 195 -> 0 < n -> disjoint_from W (shad FR + i) n).
    { intros i n Hi Hn H0. apply DJ; [| exact HNE]. intros p k Hin Hk.
      destruct (Z_le_gt_dec (shad FR + i + n) (addr p)) as [L1|L1]; [left; exact L1|].
      destruct (Z_le_gt_dec (addr p + k) (shad FR + i)) as [L2|L2]; [right; exact L2|].
      exfalso.
      destruct (Z_le_gt_dec (shad FR + i) (addr p)) as [L3|L3].
      - (* the block starts inside the n shadow bytes: it holds the shadow of FR + 8 (addr p - shad FR) *)
        pose proof (SHO p k (FR + 8 * (addr p - shad FR)) Hin ltac:(lia)) as H.
        rewrite pca_shad_add8 in H. lia.
      - (* the block covers shad FR + i, the shadow of FR + 8 i *)
        pose proof (SHO p k (FR + 8 * i) Hin ltac:(lia)) as H.
        rewrite pca_shad_add8 in H. lia. }
    split; [|split; [|split; [|split]]].
    + destruct TOP as [x80 T80]. exists x80. unfold RtM2FileB.ftop80 in *.
      eapply rw_cells_transport; [exact T80| exact MU| exact WM|]. rewrite ftop_size.
      apply DJ; [| exact HNE]. intros p k Hin Hk. pose proof (INO p k Hin) as (H1 & _). lia.
    + exists x0. eapply rw_cells_transport; [exact HD| exact MU| exact WM|]. cbn [cells_size csize].
      apply DJ; [| exact HNE]. intros p k Hin Hk. pose proof (INO p k Hin) as (_ & H1 & _). lia.
    + eapply ws_plan_ao'; [exact AO| | exact PLC]. apply DJ; [| exact HNE]. intros p k Hin Hk. pose proof (INO p k Hin) as (_ & H1 & _). lia.
    + split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]].
      * eapply rw_cells_transport; [exact SA| exact MU| exact WM|]. rewrite fb_c1_size. vm_compute (length _).
        replace (shad FR) with (shad FR + 0) by lia. apply (SSH 0 64); lia.
      * eapply rw_cells_transport; [exact SG| exact MU| exact WM|]. cbn [cells_size csize]. apply (SSH 64 1); lia.
      * eapply rw_cells_transport; [exact S65| exact MU| exact WM|]. rewrite fb_c1_size. vm_compute (length _).
        apply (SSH 65 1); lia.
      * eapply rw_cells_transport; [exact SS| exact MU| exact WM|]. cbn [cells_size csize]. apply (SSH 66 16); lia.
      * eapply rw_cells_transport; [exact S82| exact MU| exact WM|]. rewrite fb_c1_size. vm_compute (length _).
        apply (SSH 82 4); lia.
      * eapply rw_cells_transport; [exact SB| exact MU| exact WM|]. cbn [cells_size csize]. apply (SSH 86 40); lia.
      * eapply rw_cells_transport; [exact SC| exact MU| exact WM|]. rewrite fb_c1_size. vm_compute (length _).
        apply (SSH 126 8); lia.
      * eapply rw_cells_transport; [exact SD| exact MU| exact WM|]. cbn [cells_size csize]. apply (SSH 134 54); lia.
      * eapply rw_cells_transport; [exact SE| exact MU| exact WM|]. rewrite fb_c1_size. vm_compute (length _).
        apply (SSH 188 7); lia.
      * intros K0. eapply rw_cells_transport; [exact (SF K0)| exact MU| exact WM|]. rewrite fb_c1_size.
        vm_compute (length _). apply DJ; [| exact HNE]. intros p k Hin Hk.
        destruct ARMG as [(_ & ESP & LF)|(K1 & _)]; [| lia].
        assert (CF : client c s (wz fsp) (FR + 1560) 8) by (eapply L_cown; [exact E| rewrite USP; lia| lia]).
        pose proof (LA7 c s m O (wz fsp) tp lo (FR + 1560) 8 (FR + 1560) (fesp O s m HB) CF ltac:(lia)) as H.
        rewrite Forall_forall in H.
        assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
          by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
        pose proof (H _ Hfp) as H'. cbn [fst snd] in H'.
        replace (FR + 1560) with (FR + 8 * 195) in H' by lia. rewrite pca_shad_add8 in H'. lia.
    + eapply ro_cells_transport; [exact DAT| exact MU|]. rewrite fb_c1_size.
      replace (Z.of_nat (length rest)) with N by lia. apply DJ; [| exact HNE]. intros p k Hin Hk. pose proof (INO p k Hin) as (_ & _ & H1).
      lia.
Qed.
(** J: an own-block harness write (fown_write's shape): lawJ_own_write *)
Lemma fown_writeJ : forall kk R Σ O s m m' W,
  fhb O s m -> envGk kk R Σ c s m O sp0 tp lo -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => exists p k, In (p, k) O /\ addr p <= fst iv /\ snd iv <= addr p + k) W ->
  envGk kk R Σ c s m' O sp0 tp lo.
Proof.
  intros kk R Σ O s m m' W HB EG MU WM MI' HW.
  pose proof (JLAWS kk R) as (_ & _ & J_own & _).
  assert (SUB : forall x, outside ((lo, bv_unsigned sp0) :: fp_of addr O) x -> outside W x).
  { intros x (_ & Hxo). clear - HW Hxo. induction W as [|[l h] W IH]; cbn; [exact I|].
    inversion HW as [|? ? (p & k & Hin & H1 & H2) Hr]; subst. cbn [fst snd] in H1, H2.
    split; [| exact (IH Hr)].
    assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
      by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
    clear - Hfp Hxo H1 H2. induction (fp_of addr O) as [|[l' h'] L IHL]; [destruct Hfp|].
    destruct Hfp as [Eq|Hin']; [inversion Eq; subst; destruct Hxo as [Hx _]; lia|].
    exact (IHL (proj2 Hxo) Hin'). }
  exact (J_own Σ c s m m' O sp0 tp lo EG ltac:(eapply munch_weaken; [exact SUB| exact MU]) WM MI').
Qed.

(** v6 path copy, from malloc(N + 1)'s call (F2m / F3m / F5m leave it): malloc, F6, memcpy(C, P, N), F7 (the NUL
    behind ASan's check), open(C, O_RDONLY | O_NOFOLLOW | O_NONBLOCK); then the first open's return (mf_open1) *)
Lemma mf_copyJ : forall (fuel : nat) js jr
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z),
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + wP + rpmax + nmd + 2 * Z.of_nat fuel * wL + 19 * wC <= kx ->
  (fuel <= fuelB)%nat -> existsb (Z.eqb 47) (map (fun b => bv_unsigned b) rest) = false -> fcells m fgb js jr -> fbuf m -> frm0 fc -> 1 <= N -> existsb (Z.eqb 0) fname = false ->
  JMs (e_bind e (xmalloc e (N + 1)) (mf_open_modelA fuel)) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 =>mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ
    (MS (mkR (wz lffb_ret_mp) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (N + 1)) a1 a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_malloc) fc None m (seg_rom psegs)).
Proof.
  intros fuel js jr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 t3 t4 t5 t6 Fr fc s m Σ kx HB EGJ0 KX HFU E47 MC BUF FRM N1 E0.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (_ & _ & _ & G4 & _ & _ & SHA & G8).
  pose proof LAWS as (L_mi & _).
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.
  assert (NAMEL : Z.of_nat (length fname) = N) by (unfold fname; rewrite length_map; lia).
  assert (NAMER : Forall (fun x => 0 <= x < 256) fname) by apply ws_bytes_rng.
  pose proof (RtHarnCfB.no_slash_of_memchr fname NAMER E47) as NSL.
  apply (fxmJ _ _ [] s m fgb js jr (N + 1) lffb_ret_mp kx Σ t0 t1 t2 (wz S1) a1 a2 a3 a4 a5 a6 a7
           s2 (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3 t4 t5 t6 Fr fc HB MC EGJ0 FRM
           ltac:(unfold RT_MALLOC_MAX; lia) ltac:(unfold lffb_ret_mp; lia) ltac:(unfold lffb_ret_mp; reflexivity)
           ltac:(fcostP) ltac:(pose proof (FNM0 (N + 1)); cbn [length]; lia)).
  intros pp s1 m1 ΣJ1 t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b Fb fcb HB1 MC1 AO1 FRAME1 EGJ1m FRM1 KEEP1
    RAP RAB RWR RBS RDJ.
  pose proof (envGk_monoL (kx - cost_rta_malloc_spec [] (N + 1)) (kx - wP) rrm ΣJ1 c s1 m1 [(pp, N + 1)] sp0 tp lo
                ltac:(pose proof (FWMN []); lia) EGJ1m)
    as EGJ1.
  pose proof (fbuf_leaf m m1 AO1 BUF) as BUF1.
  set (C := addr pp) in *.
  (* the block rt_xmalloc gave, as cells: the copy's N bytes and the NUL's byte *)
  destruct RBS as (bs0 & LB0 & BB0).
  assert (RWB : rw_cells psegs m1 C [CB (length bs0) bs0])
    by (apply rw_cells_of_u8arr; split; [exact BB0| rewrite LB0; exact RWR]).
  pose proof (rwc_cut m1 C (length bs0) bs0 0 (length fname) RWB ltac:(lia)) as JN.
  pose proof (rwc_cut m1 C (length bs0) bs0 (length fname) 1 RWB ltac:(lia)) as J1.
  rewrite Nat2Z.inj_0, Z.add_0_r in JN. rewrite NAMEL in J1.
  destruct (fcb1_c1 m1 (C + N) _ J1) as [xb XB].
  (* F6: s2 = C; on to memcpy(C, P, N) *)
  pose proof lffb_f6_proof as F6. unfold lffb_f6_stmt in F6.
  eapply wsJ_evt.
  { apply (F6 (wz lffb_ret_mp) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
             s2 (wz (shad FR)) s4 s5 s6 (wz SHB) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1 N P C). lia. }
  intros ms2 ->.
  (* memcpy(C, P, N): a leaf; the block past the copy is kept *)
  pose proof HB1 as (E1 & _ & _ & CL1 & AC1 & _).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_csep & _).
  pose proof (L_csep _ _ _ _ _ _ _ _ _ E1 CL1) as CSEP1. cbn [fp_of map fst snd] in CSEP1.
  pose proof (Forall_inv CSEP1) as CSEPC. cbn [fst snd] in CSEPC.
  pose proof MC1 as (_ & _ & _ & _ & DAT1).
  apply fttJ. apply fbindJ'. eapply JM_mono.
  { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (MEMCPYK (kx - wP) rrm [] [] pp (N + 1) 0 P fname ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s1 m1 HB1).
    - cbv beta. rewrite NAMEL, Z.add_0_r.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      (* KFIX (r-cf2 / r-cf4): the name is the caller's (the input), within the range check, the slot held *)
      split; [pose proof HB1 as (_ & _ & _ & CLx & _); eapply L_cmono; [exact CLx| rewrite USP; lia]|].
      split; [lia|]. split; [exact (fs_heldK _ _ _ HB1)|]. split; [lia|]. split; [lia|].
      split; [exists (firstn (length fname) (skipn 0 bs0)); exact JN|].
      split; [unfold fname; rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT1|].
      split; [unfold C in *; lia|]. split; [constructor|].
      split; [eapply (acc_in_owned addr env _ _ _ _ _ _ _ pp (N + 1)); [exact LSO| exact (fesp _ s1 m1 HB1)| left; reflexivity|
                                                                      unfold C; lia| unfold C; lia]|].
      exact AC1.
    - rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ΣJ2 ms3 (POST & GLJ2).
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (CPA & CPB)).
  rewrite Z.add_0_r in CPA, CPB. cbv beta in ENV2.
  destruct (fleaf_call _ [(pp, N + 1)] s1 s2' m1 m2 _ _ _ HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
  pose proof (fretJ _ rrm ΣJ2 _ s2' m2 HB2 GLJ2 (kx - wP - 1 * wC) ltac:(fcost2)) as EGJ2.
  pose proof (fbuf_leaf m1 m2 AO2 BUF1) as BUF2.
  assert (XB2 : rw_cells psegs m2 (C + N) [C1 xb]).
  { eapply rw_cells_agree; [exact XB|]. eapply keeps_agree_iv; [exact KEEP2| left; reflexivity| |];
      rewrite ?NAMEL, ?Z.add_0_r; cbn [cells_size csize]; lia. }
  rewrite ret_pc_even by (unfold lffb_ret_cp; first [lia| reflexivity]).
  (* F7: path[N] = 0 behind ASan's byte check; on to open(C, ...) *)
  assert (ACC2 : acc psegs m2 C (N + 1))
    by (eapply (acc_in_owned addr env _ _ _ _ _ _ _ pp (N + 1)); [exact LSO| exact (fesp _ s2' m2 HB2)| left; reflexivity|
                                                                  unfold C; lia| unfold C; lia]).
  destruct (acc_cell psegs m2 C (N + 1) N ACC2 ltac:(lia) ltac:(lia)) as (bsh & BSH & BOK).
  pose proof lffb_f7_proof as F7. unfold lffb_f7_stmt in F7.
  eapply wsJ_evt.
  { apply (F7 (wz lffb_ret_cp) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
             (wz (shad FR)) s4 s5 s6 (wz P) (wz FK) (wz FR) t3c t4c t5c t6c Fc fcc m2 xb bsh N C (C + N));
      [unfold C; lia| reflexivity| unfold C; lia| lia| exact XB2| exact BSH| exact BOK
      | exact (L_mi _ _ _ _ _ _ _ (proj1 HB2))]. }
  intros ms4 (a2f' & m3 & -> & NUL3 & MU3 & WM3 & MI3).
  assert (EGJ2w : envGk (kx - wP - 1 * wC) rrm ΣJ2 c s2' m3 [(pp, N + 1)] sp0 tp lo).
  { apply (fown_writeJ (kx - wP - 1 * wC) rrm ΣJ2 [(pp, N + 1)] s2' m2 m3 [(C + N, C + N + 1)] HB2 EGJ2 MU3 WM3 MI3).
    constructor; [| constructor]. exists pp, (N + 1). split; [left; reflexivity|]. cbn [fst snd]. unfold C. lia. }
  destruct (fown_write [(pp, N + 1)] s2' m2 m3 _ _ _ [(C + N, C + N + 1)] HB2 MC2 MU3 WM3 MI3) as (HB3 & MC3 & AO3).
  { constructor; [| constructor]. exists pp, (N + 1). split; [left; reflexivity|]. cbn [fst snd]. unfold C. lia. }
  { constructor; [cbn [fst snd]; lia| constructor]. }
  assert (BUF3 : fbuf m3).
  { pose proof (fown_apart _ s2' m2 HB2) as FA. cbn [fp_of map fst snd] in FA. pose proof (Forall_inv FA) as FA1.
    cbn [fst snd] in FA1.
    apply (fbuf_ao _ m2 m3 AO3 BUF2); cbn [disjoint_from]; split; try exact I; unfold C in *;
      first [ (clear - FA1 HN N1; lia) | lia ]. }
  assert (CSTR : cstr psegs m3 C fname).
  { split.
    - unfold gz_bytes. rewrite map_app. apply bytes_at_app. split.
      + eapply bytes_at_agree; [exact CPB|]. intros x Hx. apply MU3. cbn [outside]. split; [| exact I].
        unfold zbytes in Hx. rewrite length_map in Hx. lia.
      + unfold zbytes in *. rewrite length_map. replace (C + Z.of_nat (length fname)) with (C + N) by lia.
        destruct NUL3 as [[_ NB] _]. cbn [cells_bytes cbytes app map] in NB |- *. exact NB.
    - rewrite Forall_forall. intros x Hx. rewrite Forall_forall in NAMER. pose proof (NAMER x Hx).
      destruct (Z.eq_dec x 0) as [->|NZ]; [| lia].
      exfalso. assert (EX : existsb (Z.eqb 0) fname = true)
        by (apply existsb_exists; exists 0; split; [exact Hx| apply Z.eqb_refl]).
      rewrite E0 in EX. discriminate. }
  exact (mf_open1J fuel pp js jr t0c t1c t2c a2f' a3c a4c a5c a6c a7c s4 s5 s6 t3c t4c t5c t6c Fc fcc s2' m3
           ΣJ2 (kx - wP - 1 * wC) HB3 EGJ2w ltac:(lia) HFU NSL MC3 BUF3 FRM2 N1 CSTR RAP RAB).
Qed.

(** ** 10. [JK] The front (v6), the names "sys" / "proc": bcmp against the .rodata literal (F2s / ext_F2p call it),
    getcwd(FR + 512, 2) behind its shadow byte 2 (F3g), the errno test (F4e, __errno_location, F5r / F5m), else the
    path copy's malloc (F3m).  The plain v6 RtM2File's mf_cwd / mf_alloc, on the ASan frame *)

(** the model's name test (no section facts) *)
Lemma fsysproc_len : forall name : list Z, length name <> 3%nat -> length name <> 4%nat -> rt_sysproc name = false.
Proof.
  intros name H3 H4. unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec name [115; 121; 115]) as [->|_]; [exfalso; apply H3; reflexivity|].
  destruct (list_eq_dec Z.eq_dec name [112; 114; 111; 99]) as [->|_]; [exfalso; apply H4; reflexivity| reflexivity].
Qed.

Lemma fsysproc_3 : forall name : list Z, length name = 3%nat -> name <> [115; 121; 115] -> rt_sysproc name = false.
Proof.
  intros name H3 HNE. unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec name [115; 121; 115]) as [E|_]; [contradiction|].
  destruct (list_eq_dec Z.eq_dec name [112; 114; 111; 99]) as [->|_]; [cbn in H3; discriminate H3| reflexivity].
Qed.

Lemma fsysproc_4 : forall name : list Z, length name = 4%nat -> name <> [112; 114; 111; 99] -> rt_sysproc name = false.
Proof.
  intros name H4 HNE. unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec name [115; 121; 115]) as [->|_]; [cbn in H4; discriminate H4|].
  destruct (list_eq_dec Z.eq_dec name [112; 114; 111; 99]) as [E|_]; [contradiction| reflexivity].
Qed.

Lemma fsysproc_sys : rt_sysproc [115; 121; 115] = true.
Proof.
  unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec [115; 121; 115] [115; 121; 115]) as [_|NE]; [reflexivity| exfalso; apply NE; reflexivity].
Qed.

Lemma fsysproc_proc : rt_sysproc [112; 114; 111; 99] = true.
Proof.
  unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec [112; 114; 111; 99] [115; 121; 115]) as [E|_]; [discriminate E|].
  destruct (list_eq_dec Z.eq_dec [112; 114; 111; 99] [112; 114; 111; 99]) as [_|NE];
    [reflexivity| exfalso; apply NE; reflexivity].
Qed.

(** the two .rodata literals bcmp reads (the image's own bytes) *)
Lemma fsys_bytes : forall m, mem_inv psegs m -> bytes_at psegs m lffb_sys (zbytes [115; 121; 115]).
Proof.
  intros m MI. unfold lffb_sys.
  apply ro_bytes_at; [exact MI| lia| cbn; lia|].
  unfold zbytes. cbn [map ro_bytes]. unfold ro_byte.
  refine (conj (conj _ _) (conj (conj _ _) (conj (conj _ _) I))); vm_compute; reflexivity.
Qed.

Lemma fproc_bytes : forall m, mem_inv psegs m -> bytes_at psegs m lffb_proc (zbytes [112; 114; 111; 99]).
Proof.
  intros m MI. unfold lffb_proc.
  apply ro_bytes_at; [exact MI| lia| cbn; lia|].
  unfold zbytes. cbn [map ro_bytes]. unfold ro_byte.
  refine (conj (conj _ _) (conj (conj _ _) (conj (conj _ _) (conj (conj _ _) I)))); vm_compute; reflexivity.
Qed.

(** getcwd(FR + 512, 2) from its call (F3g wrote the buffer's shadow byte 2), then F4r (a buffer: the exit) or F4e,
    __errno_location, F5r (another errno: the exit) / F5m (ERANGE: the path copy's malloc, [KC]) *)
Lemma mf_cwdJ : forall (fuel : nat) js jr
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z),
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + wP + rpmax + nmd + 2 * Z.of_nat fuel * wL + 21 * wC <= kx ->
  (fuel <= fuelB)%nat -> existsb (Z.eqb 47) fname = false ->
  fcells m (Z_to_bv 8 2) js jr -> fbuf m -> frm0 fc -> 1 <= N -> existsb (Z.eqb 0) fname = false ->
  JMs (e_bind e (e_getcwd e) (fun cw => if negb cw then e_ret e tt
                 else e_bind e (xmalloc e (N + 1)) (mf_open_modelA fuel))) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 =>mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ
    (MS (mkR (wz lffb_ret_gc) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 512)) (wz 2) a2 a3 a4 a5 a6 a7
             (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_getcwd) fc None m (seg_rom psegs)).
Proof.
  intros fuel js jr t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 Fr fc s m Σ kx HB EGJ0 KX HFU E47 MC BUF FRM N1 E0.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (_ & _ & _ & G4 & _ & _ & SHA & G8).
  pose proof LAWS as (L_mi & _).
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.  pose proof MC as (TOP & HDR & PLC & SH & DAT).
  pose proof SH as (_ & SG & _).
  pose proof BUF as ([jgc JGC] & _ & _).
  (* getcwd(FR + 512, 2) *)
  apply febindJ. eapply JM_mono.
  { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (GETCWDK kx rrm [] (FR + 512) ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [exists jgc; exact JGC|].
      split; [exact (fcl_at _ s m HB (FR + 512) 2 ltac:(lia) ltac:(lia) ltac:(lia))|].
      (*          (    F2 at B): the slot held, as the memchr calls give it *)
      split; [exact (fs_heldK _ _ _ HB)| exact (fgc_acc m SG)].
    - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros cw s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (x & EX & (jk' & JK') & XB & CW)).
  cbv beta in ENV1.
  destruct (fframe_call _ [] s s1 m m1 [(FR + 512, FR + 512 + 2)] (FR + 512) [CB 2 jk'] (Z_to_bv 8 2) js jr
              HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  { constructor; [cbn [fst snd cells_size csize]; lia| constructor]. }
  { lia. }
  { cbn [cells_size csize]. lia. }
  { exact JK'. }
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  assert (BUF1 : fbuf m1).
  { pose proof BUF as (_ & [jst JST] & [jrr JRR]). split; [exists jk'; exact JK'|]. split.
    - exists jst. eapply ao_carryK; [exact AO1| exact JST| |]; cbn [cells_size csize];
        [intros y Hy; unfold RtM2FileB.fkept; right; left; lia| cbn [disjoint_from]; split; [lia| exact I]].
    - exists jrr. eapply ao_carryK; [exact AO1| exact JRR| |]; cbn [cells_size csize];
        [intros y Hy; unfold RtM2FileB.fkept; right; left; lia| cbn [disjoint_from]; split; [lia| exact I]]. }
  pose proof (bv_unsigned_in_range 64 a0b) as A0R. unfold bv_modulus in A0R. change (2 ^ Z.of_N 64) with (2 ^ 64) in A0R.
  rewrite ret_pc_even by (unfold lffb_ret_gc; first [lia| reflexivity]).
  pose proof MC1 as (_ & _ & _ & (_ & SG1 & _) & _).
  destruct (Z.eq_dec (bv_unsigned a0b) 0) as [A0|A0].
  - (* getcwd answered NULL: F4e, __errno_location() *)
    assert (A0Z : a0b = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0b), A0; reflexivity).
    subst a0b.
    pose proof (XB eq_refl) as XR.
    pose proof (bv_unsigned_in_range 64 x) as XRg. unfold bv_modulus in XRg. change (2 ^ Z.of_N 64) with (2 ^ 64) in XRg.
    pose proof lffb_f4e_proof as F4E. unfold lffb_f4e_stmt in F4E.
    eapply wsJ_evt.
    { apply (F4E (wz lffb_ret_gc) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1). }
    intros ms2 ->.
    apply fttJ. apply fbindJ'. eapply JM_mono.
    { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
                 (ERRNOK (kx - 1 * wC) rrm [] x ltac:(fcost))).
        - eapply fespJ; eassumption.
      - exact (fesp _ s1 m1 HB1).
      - cbv beta. exact EX.
      - cbv beta. rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
    intros [] s2' ΣJ2 ms3 ( POST & GLJ2).
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (EA0 & EX2)).
    subst a0c. cbv beta in ENV2.
    destruct (fleaf_call _ [] s1 s2' m1 m2 _ _ _ HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
      pose proof (fretJ _ rrm ΣJ2 _ s2' m2 HB2 GLJ2 (kx - 2 * wC) ltac:(fcost2)) as EGJ2.
    pose proof (fbuf_leaf m1 m2 AO2 BUF1) as BUF2.
    rewrite ret_pc_even by (unfold lffb_ret_er; first [lia| reflexivity]).
    pose proof EA_OK as (EA0' & EA4 & EAH).
    destruct (fea_chk m2 (LEA _ _ _ _ _ _ _ (proj1 HB2))) as (b & SB2 & CHK).
    assert (ROX : ro_cells psegs m2 EA [C4 (wz (bv_unsigned x))]) by (rewrite Z_to_bv_bv_unsigned; exact (proj1 EX2)).
    pose proof MC2 as (_ & _ & _ & (_ & SG2 & _) & _).
    destruct (Z.eq_dec (bv_unsigned x) lffb_erange) as [X34|X34].
    + (* ERANGE (the working directory is not the root): F5m, rt_xmalloc(N + 1) *)
      assert (CWT : cw = true).
      { apply CW. split; [reflexivity|]. rewrite <- (Z_to_bv_bv_unsigned x), X34. reflexivity. }
      subst cw. cbn [negb].
      pose proof lffb_f5m_proof as F5M. unfold lffb_f5m_stmt in F5M.
      eapply wsJ_evt.
      { apply (F5M (wz lffb_ret_er) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (FR + 512)) s4 s5 s6 (wz P) (wz FK) (wz FR) t3c t4c t5c t6c b (Z_to_bv 8 2) Fc fcc m2 FR N EA);
          [exact GEO1| lia| lia| lia| exact SB2| exact CHK| rewrite <- X34; exact ROX| lia| exact SG2
          | exact (L_mi _ _ _ _ _ _ _ (proj1 HB2))]. }
      intros ms4 (a2' & m3 & -> & SG3 & MU3 & WM3 & MI3).
        pose proof (fwriteJ (kx - 2 * wC) rrm ΣJ2 [] s2' m2 m3 [(shad FR + 64, shad FR + 65)] [] HB2 EGJ2
                      ltac:(rewrite app_nil_r; exact MU3) WM3 MI3 ltac:(constructor; [cbn [fst snd]; lia| constructor])
                      ltac:(constructor)) as EGJ2w.
      destruct (fwrite [] s2' m2 m3 [(shad FR + 64, shad FR + 65)] [] HB2) as [HB3 AO3].
      { rewrite app_nil_r. exact MU3. }
      { exact WM3. }
      { exact MI3. }
      { constructor; [cbn [fst snd]; lia| constructor]. }
      { constructor. }
      assert (MC3 : fcells m3 fgb js jr).
      { apply (fcells_shw m2 m3 (Z_to_bv 8 2) js jr fgb js jr (shad FR + 64) (shad FR + 65) MC2 MU3 WM3).
        - left. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact SG3].
        - destruct (fin_frsh _ s2' m2 HB2) as [N0|[H|H]]; [lia| left; lia| right; lia]. }
      assert (BUF3 : fbuf m3).
      { eapply fbuf_tr; [exact MU3| exact WM3| exact BUF2| | |]; cbn [disjoint_from]; split; try exact I; lia. }
      exact (mf_copyJ fuel js jr t0c t1c t2c (wz lffb_erange) a2' a3c a4c a5c a6c a7c (wz (FR + 512)) s4 s5 s6
               t3c t4c t5c t6c Fc fcc s2' m3 ΣJ2 (kx - 2 * wC) HB3 EGJ2w ltac:(lia) HFU E47 MC3 BUF3 FRM2 N1 E0).
    + (* another errno: F5r, the exit *)
      assert (CWF : cw = false).
      { destruct cw; [| reflexivity]. exfalso. apply X34. destruct (proj1 CW eq_refl) as [_ X3].
        rewrite X3. reflexivity. }
      subst cw. cbn [negb]. apply feretJ. apply evt_done.
      destruct (fexit_pre [] s2' m2 _ _ _ HB2 MC2) as ((xf & XF) & X54 & XMI).
      pose proof lffb_f5r_proof as F5R. unfold lffb_f5r_stmt in F5R.
      eapply evt_cut.
      { apply (F5R (wz lffb_ret_er) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (FR + 512)) s4 s5 s6 (wz N) (wz P) (wz FK) t3c t4c t5c t6c xf b (Z_to_bv 8 2) (repeat z8 54) Fc fcc m2
                 FR EA (bv_unsigned x));
          [exact GEO1| lia| lia| lia| exact SB2| exact CHK| exact ROX| lia| exact X34| exact SG2| exact X54| exact XF
          | exact XMI]. }
      intros ms' (a2' & m' & -> & S64 & S54 & X0 & MU & WM & MI').
      apply (fexit_wJ s2' m2 m' ΣJ2 (kx - 2 * wC) true false false (Z_to_bv 8 2) js jr t0c t1c t2c a2' a3c a4c a5c a6c a7c (wz (FR + 512))
               s4 s5 s6 (wz SHB) (wz N) (wz P) t3c t4c t5c t6c Fc fcc HB2 EGJ2 ltac:(lia) MC2 FRM2).
      split; [exact S54|]. split; [exact X0|]. split; [intros _; exact S64|]. split; [discriminate|].
      split; [discriminate|]. split; [exact MU|]. split; [exact WM| exact MI'].
  - (* getcwd answered the buffer (the working directory is the root): F4r, the exit *)
    assert (CWF : cw = false).
    { destruct cw; [| reflexivity]. exfalso. apply A0. destruct (proj1 CW eq_refl) as [X0 _].
      rewrite X0. reflexivity. }
    subst cw. cbn [negb]. apply feretJ. apply evt_done.
    destruct (fexit_pre [] s1 m1 _ _ _ HB1 MC1) as ((xf & XF) & X54 & XMI).
    pose proof lffb_f4r_proof as F4R. unfold lffb_f4r_stmt in F4R.
    rewrite <- (Z_to_bv_bv_unsigned a0b).
    eapply evt_cut.
    { apply (F4R (wz lffb_ret_gc) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (FR + 512)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) t3b t4b t5b t6b xf (Z_to_bv 8 2) (repeat z8 54)
               Fb fcb m1 FR (bv_unsigned a0b));
        [exact GEO1| lia| exact SG1| exact X54| exact XF| exact XMI]. }
    intros ms' (m' & -> & S64 & S54 & X0 & MU & WM & MI').
    apply (fexit_wJ s1 m1 m' ΣJ1 (kx - 1 * wC) true false false (Z_to_bv 8 2) js jr t0b t1b t2b a2b a3b a4b a5b a6b a7b (wz (FR + 512))
             s4 s5 s6 (wz SHB) (wz N) (wz P) t3b t4b t5b t6b Fb fcb HB1 EGJ1 ltac:(lia) MC1 FRM1).
    split; [exact S54|]. split; [exact X0|]. split; [intros _; exact S64|]. split; [discriminate|].
    split; [discriminate|]. split; [exact MU|]. split; [exact WM| exact MI'].
Qed.
(** bcmp(name, LIT, K) from its call (F2s: "sys", 3; ext_F2p: "proc", 4); equal: F3g, getcwd ([mf_cwd]); else F3m
    and the path copy's malloc ([KC]) *)
Lemma mf_bcmpJ : forall (fuel : nat) (L K : Z) (ys : list Z) js jr
    (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z),
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + wP + rpmax + nmd + 2 * Z.of_nat fuel * wL + 22 * wC <= kx ->
  (fuel <= fuelB)%nat -> existsb (Z.eqb 47) fname = false ->
  fcells m fgb js jr -> fbuf m -> frm0 fc -> 1 <= N -> existsb (Z.eqb 0) fname = false ->
  K = N -> length ys = length fname -> Forall (fun x => 0 <= x < 256) ys ->
  bytes_at psegs m L (zbytes ys) -> acc psegs m L (Z.of_nat (length ys)) ->
  ((L = lffb_sys /\ ys = [115; 121; 115]) \/ (L = lffb_proc /\ ys = [112; 114; 111; 99])) ->
  (fname = ys -> rt_sysproc fname = true) -> (fname <> ys -> rt_sysproc fname = false) ->
  JMs (e_bind e (if rt_sysproc fname then e_getcwd e else e_ret e true) (fun cw =>
                 if negb cw then e_ret e tt else e_bind e (xmalloc e (N + 1)) (mf_open_modelA fuel))) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 =>mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ
    (MS (mkR (wz lffb_ret_bc) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz P) (wz L) (wz K) a3 a4 a5 a6 a7
             (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_bcmp) fc None m (seg_rom psegs)).
Proof.
  intros fuel L K ys js jr t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 Fr fc s m Σ kx HB EGJ0 KX HFU E47 MC BUF FRM N1 E0
    EK LY RY BY AY LL SPT SPF.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (_ & _ & _ & G4 & _ & _ & SHA & G8).
  pose proof LAWS as (L_mi & _).
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.  assert (NAMEL : Z.of_nat (length fname) = N) by (unfold fname; rewrite length_map; lia).
  assert (NAMER : Forall (fun x => 0 <= x < 256) fname) by apply ws_bytes_rng.
  pose proof MC as (_ & _ & _ & _ & DAT).
  pose proof HB as (_ & _ & _ & CL0 & AC0 & _).
  assert (NAMEB : bytes_at psegs m P (zbytes fname)) by (unfold fname; rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT).
  (* bcmp(P, L, K): a leaf *)
  apply fttJ. apply fbindJ'. eapply JM_mono.
  { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (MEMCMPK kx rrm [] P L fname ys ltac:(fcost) (eq_sym LY))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - cbv beta. rewrite NAMEL. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite EK; reflexivity|].
      (* r-cf4: a nonempty compare within the range check; the name the caller's (slot held), the literal *)
      split; [lia|].
      split; [lia|].
      split; [unfold RtM2FileDefsJKB.fcmp_rngJK; left; split;
              [try rewrite NAMEL; pose proof HB as (_ & _ & _ & CLx & _); eapply L_cmono; [exact CLx| rewrite USP; lia]
              | exact (fs_heldK _ _ _ HB)]|].
      split; [unfold RtM2FileDefsJKB.fcmp_rngJK; right; right;
              destruct LL as [(-> & ->)|(-> & ->)];
              (split; [first [left; reflexivity| right; reflexivity]| apply Z.leb_le; vm_compute; reflexivity])|].
      split; [exact NAMEB|]. split; [exact BY|]. split; [exact NAMER|]. split; [exact RY|]. split; [exact AC0| exact AY].
    - cbv beta. rewrite USP. pose proof (HCS RCMemcmp) as HC0. pose proof fsp_bound as FB0. clear - HC0 FB0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & RB).
  cbv beta in ENV1.
  destruct (fleaf_call _ [] s s1 m m1 _ _ _ HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  pose proof (fbuf_leaf m m1 AO1 BUF) as BUF1.
  rewrite ret_pc_even by (unfold lffb_ret_bc; first [lia| reflexivity]).
  pose proof (bv_unsigned_in_range 64 a0b) as A0R. unfold bv_modulus in A0R. change (2 ^ Z.of_N 64) with (2 ^ 64) in A0R.
  destruct (Z.eq_dec (bv_unsigned a0b) 0) as [A0|A0].
  - (* the name is the literal: F3g, getcwd's buffer addressable, getcwd *)
    assert (NE : fname = ys) by (apply RB; exact A0).
    rewrite (SPT NE).
    assert (A0Z : a0b = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0b), A0; reflexivity). subst a0b.
    pose proof MC1 as (_ & _ & _ & (_ & SG1 & _) & _).
    pose proof lffb_f3g_proof as F3G. unfold lffb_f3g_stmt in F3G.
    eapply wsJ_evt.
    { apply (F3G (wz lffb_ret_bc) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3b t4b t5b t6b fgb Fb fcb m1 FR);
        [exact GEO1| exact SG1| exact (L_mi _ _ _ _ _ _ _ (proj1 HB1))]. }
    intros ms2 (m2 & -> & SG2 & MU2 & WM2 & MI2).
      pose proof (fwriteJ (kx - 1 * wC) rrm ΣJ1 [] s1 m1 m2 [(shad FR + 64, shad FR + 65)] [] HB1 EGJ1
                    ltac:(rewrite app_nil_r; exact MU2) WM2 MI2 ltac:(constructor; [cbn [fst snd]; lia| constructor])
                    ltac:(constructor)) as EGJ1w.
    destruct (fwrite [] s1 m1 m2 [(shad FR + 64, shad FR + 65)] [] HB1) as [HB2 AO2].
    { rewrite app_nil_r. exact MU2. }
    { exact WM2. }
    { exact MI2. }
    { constructor; [cbn [fst snd]; lia| constructor]. }
    { constructor. }
    assert (MC2 : fcells m2 (Z_to_bv 8 2) js jr).
    { apply (fcells_shw m1 m2 fgb js jr (Z_to_bv 8 2) js jr (shad FR + 64) (shad FR + 65) MC1 MU2 WM2).
      - left. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact SG2].
      - destruct (fin_frsh _ s1 m1 HB1) as [N0|[H|H]]; [lia| left; lia| right; lia]. }
    assert (BUF2 : fbuf m2).
    { eapply fbuf_tr; [exact MU2| exact WM2| exact BUF1| | |]; cbn [disjoint_from]; split; try exact I; lia. }
    exact (mf_cwdJ fuel js jr t0b t1b t2b a2b a3b a4b a5b a6b a7b s4 s5 s6 t3b t4b t5b t6b Fb fcb s1 m2 ΣJ1 (kx - 1 * wC)
             HB2 EGJ1w ltac:(lia) HFU E47 MC2 BUF2 FRM1 N1 E0).
  - (* not the literal: F3m, rt_xmalloc(N + 1) *)
    assert (NE : fname <> ys) by (intros E; apply A0; apply RB; exact E).
    rewrite (SPF NE). cbv iota.
    apply febindJ. apply feretJ. apply evt_done. cbn [negb].
    rewrite <- (Z_to_bv_bv_unsigned a0b).
    pose proof fb_f3m_proof as F3M. unfold fb_f3m_stmt in F3M.
    eapply wsJ_evt.
    { apply (F3M (wz lffb_ret_bc) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz P) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1 N
               (bv_unsigned a0b)); lia. }
    intros ms2 ->.
    exact (mf_copyJ fuel js jr t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b (wz (FR + 512)) s4 s5 s6 t3b t4b t5b t6b Fb fcb
             s1 m1 ΣJ1 (kx - 1 * wC) HB1 EGJ1 ltac:(lia) HFU E47 MC1 BUF1 FRM1 N1 E0).
Qed.

(** ** 11. [JK] The front (v6), from the mode dispatch: Df0w (no name: the release, the return) or Df, the two memchr
    (F1r / F1c, F2r / F2s / ext_F2p / F2m), then [mf_bcmp] or the path copy's malloc *)

(** the name checks, from the first memchr's call (lfb_df leaves it): memchr(P, '/', N) (F1r: the exit / F1c),
    memchr(P, 0, N) (F2r: the exit / F2s, ext_F2p: bcmp / F2m: the path copy's malloc) *)
Lemma mf_namesJ : forall (fuel : nat) js jr
    (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z),
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + wP + rpmax + nmd + 2 * Z.of_nat fuel * wL + 24 * wC <= kx ->
  (fuel <= fuelB)%nat -> fcells m fgb js jr -> fbuf m -> frm0 fc -> 1 <= N -> 0 < P ->
  JMs (mstream_file e z pl fuel fname) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 =>mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ
    (MS (mkR (wz lffb_ret_mc1) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz P) (wz 47) (wz N) a3 a4 a5 a6 a7
             (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz lffb_memchr) fc None m (seg_rom psegs)).
Proof.
  intros fuel js jr t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 Fr fc s m Σ kx HB EGJ0 KX HFU MC BUF FRM N1 P0.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (_ & _ & _ & G4 & _ & _ & SHA & G8).
  pose proof LAWS as (L_mi & _).
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.  assert (LD : rlen fname = N) by (unfold fname, rlen; rewrite length_map; lia).
  assert (NAMEL : Z.of_nat (length fname) = N) by (unfold fname; rewrite length_map; lia).
  assert (NAMER : Forall (fun x => 0 <= x < 256) fname) by apply ws_bytes_rng.
  pose proof MC as (_ & _ & _ & _ & DAT).
  pose proof HB as (_ & _ & _ & CL0 & AC0 & _).
  assert (NAMEB : bytes_at psegs m P (zbytes fname)) by (unfold fname; rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT).
  unfold mstream_file. rewrite LD.
  replace (N =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [orb].
  (* memchr(P, '/', N): a leaf *)
  apply fttJ. apply fbindJ'. eapply JM_mono.
  { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (MEMCHRK kx rrm [] P 47 fname ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - cbv beta. rewrite NAMEL. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact NAMEB|]. split; [try rewrite NAMEL; pose proof HB as (_ & _ & _ & CLx & _); eapply L_cmono; [exact CLx| rewrite USP; lia]|].
      split; [lia|]. split; [exact (fs_heldK _ _ _ HB)|]. split; [exact NAMER|]. split; [lia|]. split; [lia| exact AC0].
    - rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ΣJ1 ms2 ( POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & MCR & MCI).
  cbv beta in ENV1.
  destruct (fleaf_call _ [] s s1 m m1 _ _ _ HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  pose proof (fbuf_leaf m m1 AO1 BUF) as BUF1.
  rewrite ret_pc_even by (unfold lffb_ret_mc1; first [lia| reflexivity]).
  destruct (existsb (Z.eqb 47) fname) eqn:E47.
  { (* a '/' in the name: F1r, the exit *)
    cbn [orb].
    assert (IN : In 47 fname).
    { apply existsb_exists in E47. destruct E47 as (x & Hx & Ex). apply Z.eqb_eq in Ex. subst x. exact Hx. }
    assert (MNZ : bv_unsigned a0b <> 0) by (intros E; apply (proj1 MCI E); exact IN).
    pose proof (bv_unsigned_in_range 64 a0b) as A0R. unfold bv_modulus in A0R. change (2 ^ Z.of_N 64) with (2 ^ 64) in A0R.
    apply feretJ. apply evt_done.
    destruct (fexit_pre [] s1 m1 _ _ _ HB1 MC1) as ((xf & XF) & X54 & XMI).
    pose proof lffb_f1r_proof as F1R. unfold lffb_f1r_stmt in F1R.
    rewrite <- (Z_to_bv_bv_unsigned a0b).
    eapply evt_cut.
    { apply (F1R (wz lffb_ret_mc1) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (FR + 512)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) t3b t4b t5b t6b xf (repeat z8 54) Fb fcb m1 FR
               (bv_unsigned a0b)); [exact GEO1| lia| exact X54| exact XF| exact XMI]. }
    intros ms' (m' & -> & S54 & X0 & MU & WM & MI').
    apply (fexit_wJ s1 m1 m' ΣJ1 (kx - 1 * wC) false false false fgb js jr t0b t1b t2b a2b a3b a4b a5b a6b a7b (wz (FR + 512)) s4 s5 s6
             (wz SHB) (wz N) (wz P) t3b t4b t5b t6b Fb fcb HB1 EGJ1 ltac:(lia) MC1 FRM1).
    split; [exact S54|]. split; [exact X0|]. split; [discriminate|]. split; [discriminate|]. split; [discriminate|].
    split; [exact MU|]. split; [exact WM| exact MI']. }
  assert (MZ : bv_unsigned a0b = 0).
  { apply (proj2 MCI). intros IN.
    assert (T : existsb (Z.eqb 47) fname = true)
      by (apply existsb_exists; exists 47; split; [exact IN| apply Z.eqb_refl]).
    rewrite E47 in T. discriminate T. }
  assert (A0Z : a0b = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0b), MZ; reflexivity).
  clear MCR. subst a0b. cbn [orb].
  (* F1c: on to memchr(P, 0, N) *)
  pose proof lffb_f1c_proof as F1C. unfold lffb_f1c_stmt in F1C.
  eapply wsJ_evt.
  { apply (F1C (wz lffb_ret_mc1) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
             (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1 N P). }
  intros ms3 ->.
  pose proof MC1 as (_ & _ & _ & _ & DAT1).
  pose proof HB1 as (_ & _ & _ & _ & AC1 & _).
  assert (NAMEB1 : bytes_at psegs m1 P (zbytes fname))
    by (unfold fname; rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT1).
  apply fttJ. apply fbindJ'. eapply JM_mono.
  { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (MEMCHRK (kx - 1 * wC) rrm [] P 0 fname ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s1 m1 HB1).
    - cbv beta. rewrite NAMEL. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact NAMEB1|]. split; [try rewrite NAMEL; pose proof HB1 as (_ & _ & _ & CLx & _); eapply L_cmono; [exact CLx| rewrite USP; lia]|].
      split; [lia|]. split; [exact (fs_heldK _ _ _ HB1)|]. split; [exact NAMER|]. split; [lia|]. split; [lia| exact AC1].
    - rewrite USP. pose proof fsp_bound as FB0. pose proof HFC as HC0. clear - FB0 HC0. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ΣJ2 ms4 (POST & GLJ2).
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & MCR2 & MCI2).
  cbv beta in ENV2.
  destruct (fleaf_call _ [] s1 s2' m1 m2 _ _ _ HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
  pose proof (fretJ _ rrm ΣJ2 _ s2' m2 HB2 GLJ2 (kx - 2 * wC) ltac:(fcost2)) as EGJ2.
  pose proof (fbuf_leaf m1 m2 AO2 BUF1) as BUF2.
  rewrite ret_pc_even by (unfold lffb_ret_mc2; first [lia| reflexivity]).
  destruct (existsb (Z.eqb 0) fname) eqn:E0.
  { (* a NUL in the name: F2r, the exit *)
    assert (IN : In 0 fname).
    { apply existsb_exists in E0. destruct E0 as (x & Hx & Ex). apply Z.eqb_eq in Ex. subst x. exact Hx. }
    assert (MNZ : bv_unsigned a0c <> 0) by (intros E; apply (proj1 MCI2 E); exact IN).
    pose proof (bv_unsigned_in_range 64 a0c) as A0R. unfold bv_modulus in A0R. change (2 ^ Z.of_N 64) with (2 ^ 64) in A0R.
    apply feretJ. apply evt_done.
    destruct (fexit_pre [] s2' m2 _ _ _ HB2 MC2) as ((xf & XF) & X54 & XMI).
    pose proof lffb_f2r_proof as F2R. unfold lffb_f2r_stmt in F2R.
    rewrite <- (Z_to_bv_bv_unsigned a0c).
    eapply evt_cut.
    { apply (F2R (wz lffb_ret_mc2) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
               (wz (FR + 512)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) t3c t4c t5c t6c xf (repeat z8 54) Fc fcc m2 FR
               (bv_unsigned a0c)); [exact GEO1| lia| exact X54| exact XF| exact XMI]. }
    intros ms' (m' & -> & S54 & X0 & MU & WM & MI').
    apply (fexit_wJ s2' m2 m' ΣJ2 (kx - 2 * wC) false false false fgb js jr t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz (FR + 512)) s4 s5 s6
             (wz SHB) (wz N) (wz P) t3c t4c t5c t6c Fc fcc HB2 EGJ2 ltac:(lia) MC2 FRM2).
    split; [exact S54|]. split; [exact X0|]. split; [discriminate|]. split; [discriminate|]. split; [discriminate|].
    split; [exact MU|]. split; [exact WM| exact MI']. }
  assert (MZ2 : bv_unsigned a0c = 0).
  { apply (proj2 MCI2). intros IN.
    assert (T : existsb (Z.eqb 0) fname = true)
      by (apply existsb_exists; exists 0; split; [exact IN| apply Z.eqb_refl]).
    rewrite E0 in T. discriminate T. }
  assert (A0Z2 : a0c = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0c), MZ2; reflexivity).
  clear MCR2. subst a0c. cbv iota.
  destruct (Z.eq_dec N 3) as [N3|N3].
  - (* three bytes: F2s, bcmp(P, "sys", 3) *)
    pose proof lffb_f2s_proof as F2S. unfold lffb_f2s_stmt in F2S.
    eapply wsJ_evt.
    { apply (F2S (wz lffb_ret_mc2) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
               (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz FK) (wz FR) t3c t4c t5c t6c Fc fcc m2 N P). exact N3. }
    intros ms3 ->.
    assert (L3 : length fname = 3%nat) by (apply Nat2Z.inj; rewrite NAMEL; cbn; lia).
    apply (mf_bcmpJ fuel lffb_sys 3 [115; 121; 115] js jr t0c t1c t2c a3c a4c a5c a6c a7c s4 s5 s6 t3c t4c t5c t6c
             Fc fcc s2' m2 ΣJ2 (kx - 2 * wC) HB2 EGJ2 ltac:(lia) HFU E47 MC2 BUF2 FRM2 N1 E0 (eq_sym N3) ltac:(rewrite L3; reflexivity)).
    + repeat constructor; lia.
    + exact (fsys_bytes m2 (L_mi _ _ _ _ _ _ _ (proj1 HB2))).
    + exact (proj1 (LLIT _ _ _ _ _ _ _ (proj1 HB2))).
    + left; split; reflexivity.
    + intros E. rewrite E. exact fsysproc_sys.
    + intros NE. exact (fsysproc_3 fname L3 NE).
  - destruct (Z.eq_dec N 4) as [N4|N4].
    + (* four bytes: F2p, bcmp(P, "proc", 4) *)
      pose proof lffb_ext_f2p_proof as F2P. unfold lffb_ext_f2p_stmt in F2P.
      eapply wsJ_evt.
      { apply (F2P (wz lffb_ret_mc2) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz FK) (wz FR) t3c t4c t5c t6c Fc fcc m2 N P). exact N4. }
      intros ms3 ->.
      assert (L4 : length fname = 4%nat) by (apply Nat2Z.inj; rewrite NAMEL; cbn; lia).
      apply (mf_bcmpJ fuel lffb_proc 4 [112; 114; 111; 99] js jr t0c t1c t2c a3c a4c a5c a6c a7c s4 s5 s6 t3c t4c t5c t6c
               Fc fcc s2' m2 ΣJ2 (kx - 2 * wC) HB2 EGJ2 ltac:(lia) HFU E47 MC2 BUF2 FRM2 N1 E0 (eq_sym N4) ltac:(rewrite L4; reflexivity)).
      * repeat constructor; lia.
      * exact (fproc_bytes m2 (L_mi _ _ _ _ _ _ _ (proj1 HB2))).
      * exact (proj2 (LLIT _ _ _ _ _ _ _ (proj1 HB2))).
      * right; split; reflexivity.
      * intros E. rewrite E. exact fsysproc_proc.
      * intros NE. exact (fsysproc_4 fname L4 NE).
    + (* neither: F2m, rt_xmalloc(N + 1) *)
      rewrite (fsysproc_len fname ltac:(intros H; apply N3; rewrite <- NAMEL, H; reflexivity)
                 ltac:(intros H; apply N4; rewrite <- NAMEL, H; reflexivity)).
      cbv iota.
      apply febindJ. apply feretJ. apply evt_done. cbn [negb].
      pose proof lffb_f2m_proof as F2M. unfold lffb_f2m_stmt in F2M.
      eapply wsJ_evt.
      { apply (F2M (wz lffb_ret_mc2) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz FK) (wz FR) t3c t4c t5c t6c Fc fcc m2 N P);
          first [ (clear - N1 N3 N4 HN HN29 HP HPN; lia) | lia ]. }
      intros ms3 ->.
      exact (mf_copyJ fuel js jr t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c (wz (FR + 512)) s4 s5 s6 t3c t4c t5c t6c
               Fc fcc s2' m2 ΣJ2 (kx - 2 * wC) HB2 EGJ2 ltac:(lia) HFU E47 MC2 BUF2 FRM2 N1 E0).
Qed.

(** k cells in, n cells long: a piece of a rw_cells list *)
Local Ltac g8c_cut H k n :=
  let l := match type of H with rw_cells _ _ _ ?l => l end in
  rewrite <- (firstn_skipn k l) in H; apply rwc_app in H; destruct H as [_ H];
  let l2 := match type of H with rw_cells _ _ _ ?l => l end in
  rewrite <- (firstn_skipn n l2) in H; apply rwc_app in H; destruct H as [H _];
  cbn [firstn skipn cells_size csize Nat.add m3b_loc] in H.

(**           RtM2FileJKB's fwrite (RtM2FileB8's fwrite196 at the K section's slot-only LSOWN, the real arm refuted by
    HFAKE) at the frame's 196 shadow bytes *)
Lemma fwrite196Kh : forall O s m m' Wsh Wc,
  fhb O s m -> munch (Wsh ++ Wc) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 196) Wsh ->
  Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) Wc ->
  fhb O s m' /\ agree_outK (Wsh ++ Wc) fkept m m'.
Proof.
  intros O s m m' Wsh Wc HB MU WM MI' HS HC.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof (L_mi _ _ _ _ _ _ _ E) as MI.
  destruct (pca_munch_split Wsh Wc m m' MU WM MI MI') as (m1 & MU1 & MU2 & WM1 & WM2 & MI1).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  (* KFIX: the slot branch only; the real arm is refuted by HFAKE *)
  assert (OWN : ffr c s FR /\ 1568 = rta_ff_size).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)]; [exfalso; exact (HFAKE K0)| split; [exact FFR| reflexivity]]. }
  assert (SUB1 : sub_fp Wsh [sha_of FR 1568]).
  { rewrite SOF. intros x Hx. cbn [outside] in Hx. apply (ws_out_iv Wsh (shad FR) (shad FR + 196)); [exact HS| lia]. }
  destruct (LSOWN c s m m1 O sp0 tp lo FR 1568 Wsh E ltac:(lia) OWN MU1 SUB1 WM1 MI1) as [E1 F1].
  assert (F1' : frame c s s m m1 sp0 [sha_of FR 1568; (FR, FR + 1568)]).
  { eapply L_fmono; [exact F1| lia|]. intros x Hx. rewrite SOF in Hx. cbn [outside] in Hx.
    apply (ws_out_iv Wsh (shad FR) (shad FR + 196)); [exact HS| lia]. }
  assert (EF2 : env c s m' O sp0 tp lo /\ frame c s s m1 m' sp0 [sha_of FR 1568; (FR, FR + 1568)]).
  { destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & FR0 & _)].
    - assert (MU2' : munch ((lo, bv_unsigned sp0) :: fp_of addr O) m1 m').
      { eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx.
        apply (ws_out_iv Wc FR (FR + 1560)); [exact HC| lia]. }
      destruct (L_own c s m1 m' O sp0 tp lo E1 MU2' WM2 MI') as [E2 F2].
      split; [exact E2|]. eapply L_fmono; [exact F2| lia| intros x _; exact I].
    - destruct ARM as [(K0 & _)|(EFK & FR0' & FFR & _)]; [lia|].
      pose proof (LFC c s sp0 FR FR 1560 FFR ltac:(lia) ltac:(unfold rta_ff_size; lia) ltac:(lia)) as CW.
      assert (MU2' : munch [(FR, FR + 1560)] m1 m').
      { eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx.
        apply (ws_out_iv Wc FR (FR + 1560)); [exact HC| lia]. }
      destruct (L_cwr c s m1 m' O sp0 tp lo FR 1560 E1 CW MU2' WM2 MI') as [E2 F2].
      split; [exact E2|]. eapply L_fmono; [exact F2| lia|]. intros x Hx. cbn [outside sha_of] in Hx |- *. lia. }
  destruct EF2 as [E2 F2].
  assert (F12 : frame c s s m m' sp0 [sha_of FR 1568; (FR, FR + 1568)]) by (eapply L_ftr; [exact F1'| exact F2]).
  (* r12: the slot stays held (the writes lie in the frame and its shadow) *)
  assert (HLD' : FK = 0 \/ ffheld c s m' FR).
  { eapply (ff_held O O s s m m' sp0 sp0 _ E E2 ARM HLD F12).
    intros x Hx. rewrite SOF. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & _).
    split; [exact H2| split; [exact H1| exact I]]. }
  split.
  - split; [exact E2|]. split; [eapply L_ftr; [exact FRA| exact (ff_up _ _ _ _ F12)]|].
    split; [|split; [exact CL|split; [|split; [exact ARM| exact HLD']]]].
    + intros a Ha1 Ha2 Ha3. eapply zshR_munch; [exact (ZF a Ha1 Ha2 Ha3)| exact MU|]. change (Z.of_nat 1) with 1.
      apply ws_dj_app.
      * apply (ws_dj Wsh (shad FR) (shad FR + 196)); [exact HS|].
        destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & _)];
          [pose proof (wa_sh_out FR a F8 ltac:(lia))| pose proof (wa_sh_out FR a F8 ltac:(lia))]; lia.
      * apply (ws_dj Wc FR (FR + 1560)); [exact HC|].
        pose proof (ffree_fr O s m HB a Ha1 Ha2). lia.
    + eapply acc_munch; [exact MU| | exact AC]. intros i Hi. apply ws_dj_app.
      * apply (ws_dj Wsh (shad FR) (shad FR + 196)); [exact HS|].
        pose proof (wa_sh_out FR (P + i) F8 ltac:(lia)). lia.
      * apply (ws_dj Wc FR (FR + 1560)); [exact HC|].
        pose proof (fin_fr O s m HB (P + i) ltac:(lia)). lia.
  - apply ao_munchK. exact MU.
Qed.

(**           RtM2FileJKB's fwriteJ at the frame's 196 shadow bytes (Df0's write reaches the 196th; sha_of FR is the
    196 bytes from shad FR), for the N = 0 exit (the K twin of RtM2FileB8's fwrite196) *)
Lemma fwrite196K : forall k R Σ O s m m' Wsh Wc,
  fhb O s m -> envGk k R Σ c s m O sp0 tp lo -> munch (Wsh ++ Wc) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 196) Wsh ->
  Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) Wc ->
  envGk k R Σ c s m' O sp0 tp lo.
Proof.
  intros k R Σ O s m m' Wsh Wc HB EG MU WM MI' HS HC.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof (JLAWS k R) as (_ & _ & J_own & _ & _ & J_cwr & J_sha & _).
  pose proof (L_mi _ _ _ _ _ _ _ E) as MI.
  destruct (pca_munch_split Wsh Wc m m' MU WM MI MI') as (m1 & MU1 & MU2 & WM1 & WM2 & MI1).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  (* KFIX: the slot branch only; the real arm is refuted by HFAKE *)
  assert (OWN : ffr c s FR /\ 1568 = rta_ff_size).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)]; [exfalso; exact (HFAKE K0)| split; [exact FFR| reflexivity]]. }
  assert (SUB1 : sub_fp Wsh [sha_of FR 1568]).
  { rewrite SOF. intros x Hx. cbn [outside] in Hx. apply (ws_out_iv Wsh (shad FR) (shad FR + 196)); [exact HS| lia]. }
  pose proof (J_sha Σ c s m m1 O sp0 tp lo FR 1568 Wsh EG ltac:(lia) OWN MU1 SUB1 WM1 MI1) as G1.
  destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & FR0 & _)].
  - assert (MU2' : munch ((lo, bv_unsigned sp0) :: fp_of addr O) m1 m').
    { eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx.
      apply (ws_out_iv Wc FR (FR + 1560)); [exact HC| lia]. }
    exact (J_own Σ c s m1 m' O sp0 tp lo G1 MU2' WM2 MI').
  - destruct ARM as [(K0 & _)|(EFK & FR0' & FFR & _)]; [lia|].
    pose proof (LFC c s sp0 FR FR 1560 FFR ltac:(lia) ltac:(unfold rta_ff_size; lia) ltac:(lia)) as CW.
    assert (MU2' : munch [(FR, FR + 1560)] m1 m').
    { eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx.
      apply (ws_out_iv Wc FR (FR + 1560)); [exact HC| lia]. }
    exact (J_cwr Σ c s m1 m' O sp0 tp lo FR 1560 G1 CW MU2' WM2 MI').
Qed.

(** The front from the dispatch, on the facts RtM3DefsA's plan_postA gives (each premise one of its conjuncts):
    N = 0: Df0w (the frame's header word, the plan's shadow poisoned), the release, the return; N > 0: Df, then
    [mf_names] *)
Lemma mf_fileSJ : forall (fuel : nat) (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s8 s9 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (jf : list byte),
  env c s m [] sp0 tp lo -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + wP + rpmax + nmd + 2 * Z.of_nat fuel * wL + 24 * wC <= kx ->
  (fuel <= fuelB)%nat ->
  frame c s00 s m00 m sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsB ffcells c FK FR) ->
  zfree m lo (UB_rt_entry_plan.lfb_sp FK S1) -> client c s sp0 P N -> acc psegs m P N ->
  ((FK = 0 /\ (forall s1 m1, ffrel s1 m1))
   \/ (FK <> 0 /\ ffr c s FR /\ (P + N <= FR \/ FR + 1568 <= P) /\ (P + N <= shad FR \/ shad FR + 196 <= P)
       /\ (FR + 1568 <= shad 0 \/ shad UTOP <= FR))) ->
  (FK = 0 \/ ffheld c s m FR) ->
  rw_cells psegs m S1 [CB 24 jA] -> rw_cells psegs m (S1 + 24) (m3b_loc FR FK P N j96) ->
  rw_cells psegs m (S1 + 152) [CB (Z.to_nat (bv_unsigned sp0 - 104 - (S1 + 152))) jg] ->
  rw_cells psegs m (bv_unsigned sp0 - 104) fsv ->
  rw_cells psegs m FR (m3b_hdr ++ [CB 1048 jf]) ->
  plan_cellsPB m (FR + 1072) pl -> rw_cells psegs m (shad FR) [CB 196 UB_rt_entry_plan.lfb_sh1] ->
  ro_cells psegs m P (map C1 rest) ->
  frm0 fc -> p_file pl = true -> 0 < P ->
  UB_rt_entry_plan.lfb_ctx m lo (bv_unsigned sp0) S1 FR FK (UB_rt_entry_plan.lfb_sp FK S1) ->  JMs (mstream_file e z pl fuel fname) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 =>mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ
    (MS (mkR (wz UB_rt_entry_plan.lfb_ret_tk) (wz (UB_rt_entry_plan.lfb_sp FK S1)) gp tp t0 t1 t2 sp0 (wz S1) (wz N)
             a1 a2 a3 a4 a5 a6 a7 (wz (FR + 512)) (wz (shad FR)) s4 s5 s6 (wz SHB) s8 s9 (wz (FR + 448)) (wz FR)
             t3 t4 t5 t6)
        Fr (wz UB_rt_entry_plan.lfb_ret_tk) fc None m (seg_rom psegs)).
Proof.
  intros fuel s m Σ kx t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s8 s9 t3 t4 t5 t6 Fr fc jf
    E EG KX HFU FRA ZF CLI AC ARM HLD J0 LOC JG SV HDR PLC SH DAT FRM PF P0 PCTX.
  rewrite fsp_lfb in ZF, PCTX |- *.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  (* the frame's header word and the bytes after it *)
  pose proof HDR as HDR'. apply rwc_app in HDR'. destruct HDR' as [HH JF0].
  assert (JF : rw_cells psegs m (FR + 24) [CB 1048 jf])
    by (eapply rwc_eq; [exact JF0| unfold m3b_hdr; cbn [cells_size csize Nat.add]; lia]).
  unfold m3b_hdr in HH.
  match type of HH with rw_cells _ _ _ ?l => rewrite <- (firstn_skipn 1%nat l) in HH end.
  apply rwc_app in HH. destruct HH as [HD0 _]. cbn [firstn] in HD0.
  (* the top [S1, sp0): the 24 bytes, the spill slots (the slot at S1 + 80 holding FR + 32), the strip, the saves *)
  assert (TOP : ftop80 (wz (FR + 32)) m).
  { unfold RtM2FileB.ftop80, RtM2FileB.fb_top_end. rewrite <- fb_loc_m3b.
    change (CB 24 jA :: m3b_loc FR FK P N j96 ++ CB (Z.to_nat (bv_unsigned sp0 - 256 - S1)) jg :: fsv)
      with ([CB 24 jA] ++ (m3b_loc FR FK P N j96 ++ ([CB (Z.to_nat (bv_unsigned sp0 - 256 - S1)) jg] ++ fsv))).
    apply (rwc_join m S1 (S1 + 24)); [exact J0| | cbn [cells_size csize]; lia].
    apply (rwc_join m (S1 + 24) (S1 + 152)); [exact LOC| | unfold m3b_loc; cbn [cells_size csize]; lia].
    apply (rwc_join m (S1 + 152) (bv_unsigned sp0 - 104)); [| exact SV| cbn [cells_size csize]; lia].
    replace (bv_unsigned sp0 - 256 - S1) with (bv_unsigned sp0 - 104 - (S1 + 152)) by lia. exact JG. }
  pose proof (ftop_slots _ m TOP) as (_ & _ & _ & S88).
  assert (S56 : ro_cells psegs m (S1 + 56) [C8 (wz FK)]).
  { pose proof LOC as L. g8c_cut L 4%nat 1%nat. eapply roc_eq; [exact (proj1 L)| lia]. }
  assert (S128 : ro_cells psegs m (S1 + 128) [C8 (wz P)]).
  { pose proof LOC as L. g8c_cut L 11%nat 1%nat. eapply roc_eq; [exact (proj1 L)| lia]. }
  (* the plan's file_mode word *)
  pose proof PLC as (_ & PF2 & _). rewrite PF in PF2. cbn [Z.b2z] in PF2.
  match type of PF2 with rw_cells _ _ _ ?l => rewrite <- (firstn_skipn 1%nat l) in PF2 end.
  apply rwc_app in PF2. destruct PF2 as [PF2 _]. cbn [firstn] in PF2.
  (* the frame's shadow as the plan part leaves it *)
  assert (SHC : rw_cells psegs m (shad FR) fb_sh_cells)
    by exact (proj1 (UB_rt_entry_plan.lfb_cb_c1 m (shad FR) 196 UB_rt_entry_plan.lfb_sh1 eq_refl) SH).
  assert (F_ARM : f_arm s).
  { destruct ARM as [(K0 & _)|(K1 & FFR & AA & AB & AC')]; [left| right].
    - split; [exact K0|]. destruct ARMG as [(_ & _ & _ & EF & _)|(K1 & _)]; [exact EF| exfalso; exact (K1 K0)].
    - split; [destruct HFK as [(K0 & _)|(EFK & _)]; [exfalso; exact (K1 K0)| exact EFK]|].
      split; [destruct HFK as [(K0 & _)|(_ & FR0 & _)]; [exfalso; exact (K1 K0)| exact FR0]|].
      split; [exact FFR|]. split; [exact AA|]. split; [exact AB| exact AC']. }
  assert (HB : fhb [] s m).
  { split; [exact E|]. split; [exact FRA|]. split; [exact ZF|]. split; [exact CLI|]. split; [exact AC|].
    split; [exact F_ARM| exact HLD]. }
  assert (LD : rlen fname = N) by (unfold RtM2FileB7.fname, rlen; rewrite length_map; lia).
  destruct (Z.eq_dec N 0) as [N0|N1].
  - (* N = 0: Df0 (the frame's exit magic, the plan's shadow poisoned again), then the release *)
    unfold mstream_file. rewrite LD. replace (N =? 0) with true by (symmetry; apply Z.eqb_eq; exact N0). cbn [orb].
    apply feretJ. apply evt_done. cbv beta. rewrite N0.
    pose proof UB_rt_entry_plan.lfb_df0_proof as DF0. unfold UB_rt_entry_plan.lfb_df0_stmt in DF0.
    pose proof (DF0 (wz UB_rt_entry_plan.lfb_ret_tk) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz (FR + 512)) s4 s5 s6 s8 s9
                    (wz (FR + 448)) t3 t4 t5 t6 Fr fc m lo (bv_unsigned sp0) S1 FR FK fsp P 1 _ _
                    ltac:(lia) PCTX S88 S128 ltac:(lia) ltac:(eapply roc_eq; [exact (proj1 PF2)| lia]) ltac:(lia)
                    S56 HD0 SH eq_refl) as D0.
    rewrite Z_to_bv_bv_unsigned in D0.
    eapply evt_cut; [exact D0|]. intros ms' (m' & -> & HM0 & HS0 & MU & WM & MI).
    assert (MU' : munch ([(shad FR, shad FR + 196)] ++ [(FR, FR + 8)]) m m').
    { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside app] in Hx |- *.
      destruct Hx as (H1 & H2 & _). split; [exact H2| split; [exact H1| exact I]]. }
    assert (FS : Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 196) [(shad FR, shad FR + 196)])
      by (constructor; [cbn [fst snd]; lia| constructor]).
    assert (FC : Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1568) [(FR, FR + 8)])
      by (constructor; [cbn [fst snd]; lia| constructor]).
    pose proof (proj1 (fwrite196Kh [] s m m' _ _ HB MU' WM MI FS ltac:(constructor; [cbn [fst snd]; lia| constructor])))
      as HB'.
    pose proof (fwrite196K kx rrm Σ [] s m m' [(shad FR, shad FR + 196)] [(FR, FR + 8)] HB EG MU' WM MI FS
                  ltac:(constructor; [cbn [fst snd]; lia| constructor])) as EG'.
    assert (TOP' : ftop m').
    { apply (ftop_tr _ m m' MU WM); [| exists (wz (FR + 32)); exact TOP].
      cbn [disjoint_from].
      destruct ARMG as [(K0 & ESP & LF & EF & FS1)|(K1 & ESP & LF & FR0 & _)]; lia. }
    pose proof (frelJ s m' Σ kx t0 t1 t2 a2 a3 a4 a5 a6 a7 (wz (FR + 512)) s4 s5 s6 (wz SHB) (wz 0) (wz P) t3 t4 t5 t6 Fr fc
                     HB' EG' ltac:(lia) TOP' FRM (fun _ => ex_intro _ UB_rt_entry_plan.lfb_sh_df0 HS0)) as REL.
    unfold RtM2FileB.fb_exit_st in REL. rewrite fuFK in REL.
    assert (ERF : UB_rt_entry_plan.lfb_ret_rf = lffb_ret_rel2) by (vm_compute; reflexivity).
    assert (EFF : UB_rt_entry_plan.lfb_ret_ff = lffb_ret_rel1) by (vm_compute; reflexivity).
    assert (ERL : UB_rt_entry_plan.lfb_real_free = lffb_real_free) by (vm_compute; reflexivity).
    assert (EFL : UB_rt_entry_plan.lfb_fake_free = lffb_fake_free) by (vm_compute; reflexivity).
    rewrite ERF, EFF, ERL, EFL.
    revert REL. destruct (FK =? 0); intros REL; exact REL.
  - (* N >= 1: Df, then the front from memchr(P, '/', N)'s call *)
    pose proof UB_rt_entry_plan.lfb_df_proof as DF. unfold UB_rt_entry_plan.lfb_df_stmt in DF.
    assert (EMC1 : UB_rt_entry_plan.lfb_ret_mc1 = lffb_ret_mc1) by (vm_compute; reflexivity).
    assert (EMCH : UB_rt_entry_plan.lfb_memchr = lffb_memchr) by (vm_compute; reflexivity).
    pose proof (DF (wz UB_rt_entry_plan.lfb_ret_tk) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz (FR + 512)) s4 s5 s6 s8 s9
                   (wz (FR + 448)) t3 t4 t5 t6 Fr fc m lo (bv_unsigned sp0) S1 FR FK fsp P N 1
                   PCTX S88 S128 ltac:(lia) ltac:(eapply roc_eq; [exact (proj1 PF2)| lia]) ltac:(lia) ltac:(lia)
                   S56) as D.
    rewrite Z_to_bv_bv_unsigned, EMC1, EMCH in D.
    eapply wsJ_evt; [exact D|]. intros ms1 ->.
    assert (MC : fcells m fgb (firstn 16 (skipn 66 fb_sh_in)) (firstn 40 (skipn 86 fb_sh_in))).
    { split; [exists (wz (FR + 32)); exact TOP|]. split; [eexists; exact HD0|]. split; [exact PLC|].
      split; [apply fsh_of_in; exact SHC| exact DAT]. }
    assert (BUF : fbuf m).
    { split; [|split].
      - exists (firstn 2 (skipn 488 jf)).
        eapply rwc_eq; [exact (rwc_cut m (FR + 24) 1048 jf 488 2 JF ltac:(lia))| lia].
      - exists (firstn 128 (skipn 504 jf)).
        eapply rwc_eq; [exact (rwc_cut m (FR + 24) 1048 jf 504 128 JF ltac:(lia))| lia].
      - exists (firstn 320 (skipn 664 jf)).
        eapply rwc_eq; [exact (rwc_cut m (FR + 24) 1048 jf 664 320 JF ltac:(lia))| lia]. }
    exact (mf_namesJ fuel _ _ t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 t3 t4 t5 t6 Fr fc s m Σ kx HB EG KX HFU MC BUF FRM ltac:(lia) P0).
Qed.
End SmallJK.

(** the shadow of every address below sp lies below lo (RtM2WholeA's wa_shl_env, on this section's laws) *)
Lemma fshl_env : forall c s m (sp tp : word) lo, env c s m [] sp tp lo -> 0 <= lo < bv_unsigned sp ->
  forall x, 0 <= x < bv_unsigned sp -> shad x < lo.
Proof using EA_OK LAWS LSP L_cown.
  intros c s m sp tp lo E HL x Hx.
  pose proof LAWS as (L_mi & _ & _ & _ & _ & L_push & _).
  pose proof (bv_unsigned_in_range 64 sp) as SR. unfold bv_modulus in SR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SR.
  assert (UL : bv_unsigned (wz lo) = lo) by (apply unsigned_lit; lia).
  assert (EL : env c s m [] (wz lo) tp lo).
  { eapply L_push; [exact E| rewrite UL; lia| apply munch_refl| apply wmono_refl| eapply L_mi; exact E]. }
  assert (CL : client c s (wz lo) lo (bv_unsigned sp - lo)) by (eapply L_cown; [exact E| rewrite UL; lia| lia]).
  destruct (Z_lt_ge_dec x lo) as [Hl|Hl].
  - pose proof (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) lo EL CL ltac:(lia)) as H.
    pose proof (pca_shad_mono x lo ltac:(lia)). lia.
  - exact (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) x EL CL ltac:(lia)).
Qed.

(** ** 12. [JK] The streaming-file mode: RtM3DefsJKB's [m2_file_stmtJKB] over the v6 front (          the pre-v6 B K closing at v6) *)
Theorem m2_fileJKB : RtM3DefsJKB.m2_file_stmtJKB step nexit silent MR RT e z env frame client cstk hstk fcstk fsstk ffr
  ffrel ffcells ffheld glk fscost hneed.
Proof.
  unfold RtM3DefsJKB.m2_file_stmtJKB.
  intros kcr rrm fuel c s00 m00 sp0 gp tp lo bs pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s ms Σ
    HKC HRMX E00 AL SPB ZF0 LO0 LOSP CS HS FC FS PP EG POK IFL PF RL HENT.
  destruct (FSITE pl fuel (map (fun b => bv_unsigned b) rest))
    as (wC & wL & wP & FZC & FZP & FSUM & FWM & FWMN0 & FWF & FWCH & FWCP & FWO & FWR & FWCL & FWI & FWSD & FWE & FWDS & FWFF
        & FWSH & FWST & FWGC & FWER & FWMC). (* [U7] [U7 r3] v6 *)
  destruct (FNEED pl fuel) as (FNM0 & FNM1 & FNM2 & FNRI & FNDS).
  destruct PP as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s4 & s5 & s6 & s8 & s9 & t3 & t4 & t5 & t6 &
                  Fr & fc & m & S1 & FR & FK & P & N & j96 & jf & jt & j0 & jg & PPb).
  destruct PPb as (-> & FRM & EPD & CTX & LOS & SPB' & ARM & LOC & J0 & JG & SV & HDR & PLC & TL & SH & DAT & LEN & HP
                   & HN & HPN & AC & CLI & E & FRA & ZF & HLD).
  cbn [ms_mem] in EG.
  (* the real arm's release, for every state *)
  assert (HREL : FK = 0 -> forall s1 m1, ffrel s1 m1)
    by (intros K0; destruct ARM as [(_ & R)|(K1 & _)]; [exact R| lia]).
  (* the harness frame is a fake-stack frame: the real arm's release is refuted by LFREL *)
  assert (HFAKE : FK <> 0) by (intros K0; destruct (LFREL s) as (mz & NZ); exact (NZ (HREL K0 s mz))).
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof CTX as (C1 & C2 & C3 & ES1 & C5 & CK0 & CK1 & CSTK & CLO & CDYN & CSH & CSH128 & CSHD & CSC & CZ & CMI).
  pose proof (pca_land32 (bv_unsigned sp0 - 256)) as L32. rewrite <- ES1 in L32.
  assert (SB : bv_unsigned sp0 - 287 <= S1 <= bv_unsigned sp0 - 256 /\ S1 mod 32 = 0)
    by (rewrite L32; Z.div_mod_to_equations; lia).
  pose proof (fshl_env c s m sp0 tp lo E ltac:(lia)) as HSHL.
  (* B's geometry, the arm's placement (the fake slot below lo, law_ff_place), the input apart from the frame *)
  (*          (v6): HFK / HDIN stated as the section declares them; the real arm refuted by HFAKE *)
  assert (HFK : (FK = 0 /\ FR = Z.land (S1 - 1568) (-32))
  \/ (FK = FR /\ 0 < FR /\ (FR + 1568 <= lo \/ bv_unsigned sp0 <= FR) /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR))).
  { destruct ARM as [(K0 & _)|(K1 & FFR & AA & _)]; [exfalso; exact (HFAKE K0)| right].
    destruct (CK1 K1) as (EFB & _ & F32 & FLO).
    destruct (LFP _ _ _ _ _ _ _ _ E FFR) as (L1 & L2 & L3). unfold rta_ff_size, rta_ff_sh in *.
    clear - EFB K1 C5 L1 L3 FLO; lia. }
  assert (HDIN : P + N <= FR \/ FR + 1568 <= P).
  { destruct ARM as [(K0 & _)|(K1 & FFR & AA & _)]; [exfalso; exact (HFAKE K0)| exact AA]. }
  assert (HGEO : fb_geo S1 FR).
  { destruct ARM as [(K0 & _)|(K1 & FFR & AA & _)]; [exfalso; exact (HFAKE K0)|].
    destruct (CK1 K1) as (EFB & _ & F32 & FLO).
    destruct (LFP _ _ _ _ _ _ _ _ E FFR) as (L1 & L2 & L3). unfold rta_ff_size, rta_ff_sh in *.
    unfold fb_geo; clear - SB SPB LOSP LO0 C5 EFB F32 L1 L2 L3; lia. }
  assert (HSHF : shad FR + 196 <= lo) by exact CSH.
  assert (HLOS : lo <= S1 - 4096) by lia.
  assert (HP0 : 0 <= P) by lia.
  assert (HPOK : plan_ok pl /\ iflush_ok pl) by (split; assumption).
  assert (HN29 : N <= 2 ^ 29) by lia.
  (* [U7 r3] the path's malloc at N + 1 = rlen data + 1 *)
  assert (FWMN : forall O, cost_rta_malloc_spec O (N + 1) <= wP).
  { intros O. pose proof (FWMN0 O) as H0. unfold rlen in H0. rewrite length_map in H0.
    replace (Z.of_nat (length rest)) with N in H0 by lia. exact H0. }
  eapply (mf_fileSJ c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x
            j96 j0 jg fuel (kcr - fscost pl fuel (map (fun b => bv_unsigned b) rest)) rrm wC wL wP); (* [U7] [U7 r3] *)
    try eassumption; try lia.
Qed.
End FileJK.

