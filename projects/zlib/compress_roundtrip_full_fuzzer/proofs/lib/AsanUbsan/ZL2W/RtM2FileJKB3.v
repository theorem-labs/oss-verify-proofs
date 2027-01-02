(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* RtM2FileJKB3.v (        , split of RtM2FileJKB.v under the per-file build cap): part 3 of 3, RtM2FileJKB.v lines 1487-1988 (verbatim but for unfold / cbn lists naming an earlier part's constant by its part); the section declarations repeated; the in-section constants of the earlier parts as local abbreviations (statements unchanged). *)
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
  AsanUbsan.ZL2W.RtM2FileJKB2.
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


Lemma fbindJ' : forall {A B} (mm : @M St A) (f : A -> @M St B) s Q Σ ms,
  JMs mm s (fun a s' Σ' ms' => JMs (f a) s' Q Σ' ms') Σ ms -> JMs (mbind mm f) s Q Σ ms.
Proof.
  intros A B mm f s Q Σ ms H. eapply (JM_bind step nexit silent MR RT); [exact H| intros a s' Σ' ms' H'; exact H'].
Qed.

Lemma fttJ : forall {B} (cc : @M St B) s Q Σ ms, JMs (mbind (mret tt) (fun _ => cc)) s Q Σ ms -> JMs cc s Q Σ ms.
Proof. intros B cc s Q Σ ms H. exact H. Qed.

Lemma fxmallocJ : forall {B} n (k : ptr -> @M St B) s Q Σ ms,
  JMs (e_malloc e (if n =? 0 then 1 else n)) s
    (fun r s' Σ' ms' => match r with Some q => JMs (k q) s' Q Σ' ms' | None => True end) Σ ms ->
  JMs (e_bind e (xmalloc e n) k) s Q Σ ms.
Proof.
  intros B n k s Q Σ ms H. apply febindJ. unfold xmalloc. apply febindJ.
  eapply JM_mono; [exact H|]. intros [q|] s' Σ' ms' H'.
  - apply feretJ. apply evt_done. exact H'.
  - apply feabortJ.
Qed.
(*           B's rt_xmalloc at JM (RtM2FileB's fxm is a real call with its own 16-byte frame): the J helpers and
   fxmJ of the earlier B K form (RtM2FileJKB 5f888840 lines 2414-2576), over the v6 cells (gb js jr) and the v6
   frame record ftop_fr16 *)
(*           a write to the harness's own stack [lo, sp0) keeps fhb (rt_xmalloc's push at fsp - 16, below S1 on the
   fake arm, outside RtM2FileB3's fwrite_top range [S1, sp0)): the earlier B K form's fwrite_top (RtM2FileJKB
   5f888840 l.2303-2338) at the v6 shadow (196) and frame size *)
Lemma fwrite_lo : forall O s m m' Wt,
  fhb O s m -> munch Wt m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp0) Wt ->
  fhb O s m' /\ agree_outK Wt fkept m m'.
Proof.
  intros O s m m' Wt HB MU WM MI' HT.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  assert (MU' : munch ((lo, bv_unsigned sp0) :: fp_of addr O) m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx.
    apply (ws_out_iv Wt lo (bv_unsigned sp0)); [exact HT| lia]. }
  destruct (L_own c s m m' O sp0 tp lo E MU' WM MI') as [E2 F2].
  assert (F12 : frame c s s m m' sp0 [sha_of FR 1568; (FR, FR + 1568)])
    by (eapply L_fmono; [exact F2| lia| intros x _; exact I]).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196))
    by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  assert (HLD' : FK = 0 \/ ffheld c s m' FR).
  { eapply (ff_held O O s s m m' sp0 sp0 _ E E2 ARM HLD F12).
    intros x Hx. rewrite SOF. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & _).
    split; [exact H2| split; [exact H1| exact I]]. }
  split.
  - split; [exact E2|]. split; [eapply L_ftr; [exact FRA| exact (ff_up _ _ _ _ F12)]|].
    split; [|split; [exact CL|split; [|split; [exact ARM| exact HLD']]]].
    + intros a Ha1 Ha2 Ha3. eapply zshR_munch; [exact (ZF a Ha1 Ha2 Ha3)| exact MU|]. change (Z.of_nat 1) with 1.
      apply (ws_dj Wt lo (bv_unsigned sp0)); [exact HT|].
      pose proof (HSHL a ltac:(lia)). lia.
    + eapply acc_munch; [exact MU| | exact AC]. intros i Hi.
      apply (ws_dj Wt lo (bv_unsigned sp0)); [exact HT|].
      pose proof (HSHL (P + i) ltac:(lia)). lia.
  - apply ao_munchK. exact MU.
Qed.

(** J: a write to the harness's own stack [lo, sp0) (F9's slot at S1 + 80, rt_xmalloc's push): lawJ_own_write *)
Lemma fwrite_topJ : forall k R Σ O s m m' Wt,
  fhb O s m -> envGk k R Σ c s m O sp0 tp lo -> munch Wt m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp0) Wt ->
  envGk k R Σ c s m' O sp0 tp lo.
Proof.
  intros k R Σ O s m m' Wt HB EG MU WM MI' HT.
  pose proof (JLAWS k R) as (_ & _ & J_own & _).
  assert (MU' : munch ((lo, bv_unsigned sp0) :: fp_of addr O) m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx.
    apply (ws_out_iv Wt lo (bv_unsigned sp0)); [exact HT| lia]. }
  exact (J_own Σ c s m m' O sp0 tp lo EG MU' WM MI').
Qed.

(** J: the invariant at any sp from fsp down to lo (rt_xmalloc's malloc, 16 bytes below fsp): lawJ_push *)
Lemma fespJ_at : forall k R Σ O s m (sp : word), fhb O s m -> lo <= bv_unsigned sp <= fsp ->
  envGk k R Σ c s m O sp0 tp lo -> envGk k R Σ c s m O sp tp lo.
Proof.
  intros k R Σ O s m sp HB HSP EG. pose proof HB as (E & _).
  pose proof fgeo as (SPR & SB & _ & _ & _ & _ & GL & GU & _ & _ & USP).
  pose proof LAWS as (L_mi & _).
  pose proof (JLAWS k R) as (_ & _ & _ & J_push & _).
  eapply J_push; [exact EG| lia| apply munch_refl| apply wmono_refl| eapply L_mi; exact E].
Qed.

(** J: a callee's post link at any sp from fsp down to lo restarts the invariant, back at sp0 (lawJ_pop), the floor
    lowered to any [k' <= k] *)
Lemma fretJ_at : forall k R Σ' O' s' m' (sp : word), fhb O' s' m' -> lo <= bv_unsigned sp <= fsp ->
  glk k R Σ' c s' m' O' sp tp lo -> forall k', k' <= k -> envGk k' R Σ' c s' m' O' sp0 tp lo.
Proof.
  intros k R Σ' O' s' m' sp HB HSP GL k' HK. pose proof HB as (E & _).
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL0 & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (JLAWS k R) as (_ & _ & _ & _ & J_pop & _).
  apply (envGk_monoL k k' R Σ' c s' m' O' sp0 tp lo HK).
  eapply (J_pop Σ' c s' m' O' sp0 sp tp lo s' m' O' (GzCallJB.envGJ_of_gl RT (glk k R) Σ' c s' m' O' sp tp lo GL) E);
    [lia|].
  pose proof (L_stk _ _ _ _ _ _ _ E) as ST.
  exact (proj2 (stk_split psegs m' lo (bv_unsigned sp) (bv_unsigned sp0) ST ltac:(lia))).
Qed.

(** rt_xmalloc(n) at the callees' sp, at JM (RtM2WholeJKB's ws_xm at FileB's fsp): UB_rt_alloc's two segments around
    malloc's K contract 16 bytes below fsp; the push is an own-stack write (fwrite_top / fwrite_topJ), the target's
    frame record above it is carried; KFIX F1: malloc's site is rt_xmalloc's return        , the chain [       ] *)
Lemma fxmJ : forall {Bt : Type} (k : ptr -> @M St Bt) (Q : Bt -> St -> RT_iface.rts RT -> machine_state -> Prop)
    (O : list (ptr * Z)) (s : St) (m : mem) gb js jr (n RA kx : Z) (Σ : RT_iface.rts RT)
    (t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  fhb O s m -> fcells m gb js jr -> envGk kx rrm Σ c s m O sp0 tp lo -> frm0 fc -> 0 < n <= RT_MALLOC_MAX ->
  0 <= RA < 2 ^ 64 -> RA mod 2 = 0 ->
  cost_rta_malloc_spec O n <= kx -> rrm + Z.of_nat (length O) + need_rta_malloc_spec O n <= RT_iface.LIVE_MAX ->
  (forall (q : ptr) (s' : St) (m' : mem) (Σ' : RT_iface.rts RT)
          (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     fhb ((q, n) :: O) s' m' -> fcells m' gb js jr -> agree_outK [] fkept m m' -> frame c s s' m m' (wz fsp) [] ->
     envGk (kx - cost_rta_malloc_spec O n) rrm Σ' c s' m' ((q, n) :: O) sp0 tp lo ->
     frm0 fc' -> keeps psegs (fp_of addr O) m m' ->
     0 < addr q -> addr q + n < 2 ^ 63 -> wr_at psegs m' (addr q) n ->
     (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at psegs m' (addr q) bs) ->
     Forall (fun iv => addr q + n <= fst iv \/ snd iv <= addr q) (fp_of addr O) ->
     JMs (k q) s' Q Σ'
       (MS (mkR (wz RA) (wz fsp) gp tp t0' t1' t2' sp0 s1 (wz (addr q)) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (wz RA) fc' None m' (seg_rom psegs))) ->
  JMs (e_bind e (xmalloc e n) k) s Q Σ
    (MS (mkR (wz RA) (wz fsp) gp tp t0 t1 t2 sp0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz rtb_xmalloc_entry) fc None m (seg_rom psegs)).
Proof using step nexit silent MR RT St ptr Cl e addr env frame client cstk ffr ffcells ffheld LF8 LF9 LAWS MON CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF glk JLAWS ARTM_ms MR_mat glk_mono cost_rta_malloc_spec need_rta_malloc_spec MALLOCK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg rrm HE0 HSPB HLO0 HLOSP HCS HS1 HLOS HGEO HFK HFAKE HENT HAL0 HSHF HSHL HP HN HPN HLEN HDIN.
  intros Bt k Q O s m gb js jr n RA kx Σ t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    HB MC EG FRM NR RAR RAE HCM HRMx KH.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof HB as (E & _).
  pose proof (fesp _ s m HB) as EF.
  pose proof (ftop_fr16 m (proj1 MC)) as REC.
  assert (NZ : (n =? 0) = false) by (apply Z.eqb_neq; unfold RT_MALLOC_MAX in NR; lia).
  apply fxmallocJ. rewrite NZ.
  (* rt_xmalloc's segment 1: its 16-byte frame below fsp, on to malloc *)
  pose proof UB_rt_alloc.rtb_xmalloc_s1_proof as X1. unfold UB_rt_alloc.rtb_xmalloc_s1_stmt in X1.
  eapply wsJ_evt.
  { apply (X1 (wz RA) (wz fsp) gp tp t0 t1 t2 sp0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m lo).
    - exact (L_stk _ _ _ _ _ _ _ EF).
    - rewrite USP. lia.
    - exact (L_mi _ _ _ _ _ _ _ E). }
  intros ms1 (a1x & jk & m1 & -> & FR1 & STK1 & MU1 & WM1 & MI1).
  rewrite USP in FR1, STK1, MU1.
  assert (UN : bv_unsigned (wz n) = n) by (apply unsigned_lit; unfold RT_MALLOC_MAX in NR; lia).
  rewrite UN, NZ.
  rewrite USP.
  set (sp1 := wz (fsp - 16)) in *.
  assert (HSP1 : bv_unsigned sp1 = fsp - 16) by (apply unsigned_lit; lia).
  (* the push: env and a frame step at fsp with an empty footprint (L_own), fhb and the invariant at sp0 *)
  destruct (L_own c s m m1 O (wz fsp) tp lo EF) as [E1 FP1].
  { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    rewrite USP in Hx. split; [lia| exact I]. }
  { exact WM1. }
  { exact MI1. }
  destruct (fwrite_lo _ s m m1 [(fsp - 16, fsp)] HB MU1 WM1 MI1) as [HB1 _].
  { constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof (fwrite_topJ kx rrm Σ O s m m1 [(fsp - 16, fsp)] HB EG MU1 WM1 MI1
                ltac:(constructor; [cbn [fst snd]; lia| constructor])) as EG1.
  assert (REC1 : rw_cells psegs m1 (bv_unsigned sp0 - 16) [C8 s0x; C8 rax]).
  { eapply rw_cells_transport; [exact REC| exact MU1| exact WM1|]. cbn [cells_size csize disjoint_from]. lia. }
  (* malloc at sp1 *)
  eapply JM_mono.
  { apply (GzCallJB.call_contractJ2c_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _ _
             (MALLOCK kx rrm O n HCM HRMx NR)).
    - exact (fespJ_at kx rrm Σ O s m1 sp1 HB1 ltac:(rewrite HSP1; lia) EG1).
    - eapply call_env; [exact LAWS| exact E1| rewrite HSP1, USP; lia].
    - split; [reflexivity| exact (fs_heldK _ _ _ HB1)].
    - apply (RtHarnCfB.harn_cf_uw m1 UB_rt_alloc.rtb_xmalloc_ret1 sp1 sp0 rax s0x);
        [unfold UB_rt_alloc.rtb_xmalloc_ret1; RtHarnCfB.harn_row| unfold UB_rt_alloc.rtb_xmalloc_ret1; lia
        | exact HENT| rewrite HSP1; lia| clear - HAL0; Z.div_mod_to_equations; lia| exact REC1].
    - rewrite HSP1. pose proof (HCS RCMalloc). pose proof fs1_al. lia.
    - rewrite HSP1. clear - G16. Z.div_mod_to_equations. lia.
    - exact FRM. }
  intros [q|] s2' Σ2 ms2 (POST & GL2); [| exact I].
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (RA0 & QP & QB & QWR & QBS & QSEP)).
  subst a0c.
  rewrite ret_pc_even by (unfold UB_rt_alloc.rtb_xmalloc_ret1; clear; first [lia| reflexivity]).
  (* rt_xmalloc's frame cells, kept by malloc *)
  assert (FR2 : rw_cells psegs m2 (fsp - 16) [CB 8 jk; C8 (wz RA)]).
  { eapply (carry addr env frame client LAWS); [exact FRAME2| exact FR1| rewrite HSP1; lia| exact I]. }
  (* rt_xmalloc's segment 2: return the block *)
  pose proof UB_rt_alloc.rtb_xmalloc_s2_proof as X2.
  unfold UB_rt_alloc.rtb_xmalloc_s2_stmt, UB_rt_alloc.rtb_alloc_s2_stmt in X2.
  eapply wsJ_evt.
  { apply (X2 (wz UB_rt_alloc.rtb_xmalloc_ret1) sp1 gp tp t0c t1c t2c sp0 s1 (wz (addr q)) a1c a2c a3c a4c a5c a6c a7c
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c (wz RA) jk Fc fcc m2 lo).
    - exact (L_stk _ _ _ _ _ _ _ ENV2).
    - rewrite HSP1. lia.
    - rewrite HSP1. exact FR2.
    - rewrite unsigned_lit by lia. lia.
    - exact (L_mi _ _ _ _ _ _ _ ENV2). }
  intros ms3 (-> & STK3).
  replace (wz (bv_unsigned sp1 + 16)) with (wz fsp) by (rewrite HSP1; f_equal; lia).
  rewrite ret_pc_even by lia.
  (* back in the harness: env at fsp, then fhb, the cells and the invariant across the whole call *)
  assert (STKF : stk psegs m2 (bv_unsigned sp1) (bv_unsigned (wz fsp))).
  { rewrite HSP1, USP. split; [lia|]. split; [lia|]. intros a Ha.
    apply (ws_rwc_rw m2 (fsp - 16) _ FR2). cbn [cells_size csize]. lia. }
  assert (ENVF : env c s2' m2 ((q, n) :: O) (wz fsp) tp lo).
  { eapply (ret_env addr env frame client LAWS); [exact ENV2| exact E1| rewrite HSP1, USP; lia| exact STKF]. }
  assert (FRF : frame c s s2' m1 m2 (wz fsp) []).
  { eapply L_fmono; [exact FRAME2| rewrite HSP1, USP; lia| intros x Hx; exact Hx]. }
  assert (FRC : frame c s s2' m m2 (wz fsp) []) by (eapply L_ftr; [exact FP1| exact FRF]).
  destruct (fleaf_call O ((q, n) :: O) s s2' m m2 gb js jr HB MC FRC ENVF) as (HB2 & MC2 & AO2).
  pose proof (fretJ_at _ rrm Σ2 ((q, n) :: O) s2' m2 sp1 HB2 ltac:(rewrite HSP1; lia) GL2
                (kx - cost_rta_malloc_spec O n) ltac:(lia)) as EG2.
  apply (KH q s2' m2 Σ2 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c Fc fcc HB2 MC2 AO2 FRC EG2 FRM2).
  - (* the owned blocks: apart from rt_xmalloc's frame, kept by malloc *)
    eapply keeps_trans; [| exact KEEP2].
    eapply munch_keeps; [exact MU1| exact WM1|]. intros x Hx.
    destruct (not_outside_in _ _ Hx) as (l & h & HIn & Hlh).
    pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP. rewrite Forall_forall in SSEP. specialize (SSEP _ HIn).
    cbn [fst snd outside] in *. split; [lia| exact I].
  - exact QP.
  - exact QB.
  - exact QWR.
  - exact QBS.
  - exact QSEP.
Qed.

Lemma mf_runAJ : forall (fuel : nat) (fd1 fd2 : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s8 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z),
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo ->
  kb + rpmax + nmd + 2 * Z.of_nat fuel * wL + 13 * wC <= kx -> (fuel <= fuelB)%nat -> fcells m fgb (repeat z8 16) (repeat z8 40) -> (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) ->
  frm0 fc -> 3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 ->
  JMs (mfile_runA fuel fd1 fd2) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 =>mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ
    (MS (mkR (wz lffb_ret_ri) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 688)) (wz (FR + 1072)) a2 a3 a4 a5 a6 a7
             (wz (FR + 688)) (wz (shad FR)) (wz (FR + 528)) (wz fd2) s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3 t4 t5 t6)
        Fr (wz rtb_run_init_entry) fc None m (seg_rom psegs)).
Proof using step nexit silent MR RT St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF LSO RCX RCE ROE RCC glk JLAWS ARTM_ms MR_mat glk_mono cost_rta_malloc_spec need_rta_malloc_spec cost_rta_free_spec cost_rta_read_spec cost_rta_close_spec cost_rta_run_init_spec need_rta_run_init_spec cost_rta_stream_done_spec cost_rta_run_end_spec need_rta_deflate_step_file_spec cost_rta_fsfree_spec cost_rta_shclr_spec chkm hneed rpot rpb rps nmd rpmax HRPOT HRPM HRPB HNMD CHKM_R MALLOCK FREEK READK CLOSEK RUNINITK SDONEK RUNENDK DSTEPFK FSFREEK SHCLRK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg fuelB kb rrm wC wL HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HFAKE HENT HAL0 HSHF HSHL HP HN HPN HLEN HDIN HPOK HREL HZ0 HKB HZC HZL FWM FWF FWR FWCL FWI FWSD FWE FWDS FWFF FWSH FNM1 FNM2 FNRI FNDS HRMX.
  intros fuel fd1 fd2 t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s8 t3 t4 t5 t6 Fr fc s m Σ kx HB0 EGJ0 KR HFU MC0 [jr0 JR0] FRM HF1 HF2.
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wC ltac:(lia) HZC) as NNF. pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL. (* [U7] *)
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR) by exact G7.
  pose proof HPOK as [POK IFL].
  pose proof LAWS as (L_mi & _).
  pose proof MC0 as (TOP0 & HDR0 & PLC0 & SH0 & DAT0).
  unfold RtM2FileB3.mfile_runA.
  (* run_init(&r, &plan) *)
  apply febindJ. eapply JM_mono.
  { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (RUNINITK kx rrm [] pl (FR + 688) (FR + 1072) ltac:(fcost)
                ltac:(pose proof (FNRI (FR + 688) (FR + 1072)); cbn [length]; lia))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB0).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exists jr0; exact JR0|].
      split; [exact PLC0|]. split; [exact POK|]. unfold RT_RUN. split; [lia|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [left; lia|].
      split; [exact (fcl_at _ s m HB0 (FR + 688) 320 ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [Z.div_mod_to_equations; lia|].
      split; [exact (fhomeJ _ s m HB0 (FR + 688) 320 ltac:(lia) ltac:(lia))|]. split; [exact (frsha m _ _ SH0)|].
      split; [
      exact (fcl_at _ s m HB0 (FR + 1072) 432 ltac:(lia) ltac:(lia) ltac:(lia))| exact (fchk_run _ s m HB0)].
    - pose proof (fstk _ (proj2 (HHS HRunInit))) as FSK. clear - FSK. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros r0 s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RC0 & ES0 & EES0 & IO0 & DT0 & II0 & [j1 J1])).
  cbn [app] in ENV1.
  destruct (frun_call [] (rown r0) s s1 m m1 [(FR + 688, FR + 688 + RT_RUN)] j1 fgb (repeat z8 16) (repeat z8 40)
              HB0 MC0 FRAME1 ENV1) as (HB1 & MC1 & _).
  { constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]. }
  { exact J1. }
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  rewrite ret_pc_even by (unfold lffb_ret_ri; first [reflexivity| lia]).
  (* the run's comparison source as run_init leaves it: exp = NULL, exp_n = 0, exp_off = 0, efd = -1 *)
  rewrite EES0 in ES0. cbn [es_relA] in ES0. destruct ES0 as (C1 & C2 & _ & _ & _).
  change [C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0); C4 (wz (-1))]
    with ([C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0)] ++ [C4 (wz (-1))]) in C1.
  apply rwc_app in C1. destruct C1 as [C1a C1b]. cbn [cells_size csize] in C1b.
  change [C8 (wz 0); C8 (wz 0); C8 (wz 0)] with ([C8 (wz 0)] ++ [C8 (wz 0); C8 (wz 0)]) in C2.
  apply rwc_app in C2. destruct C2 as [C2a C2b0].
  assert (C2b : rw_cells psegs m1 (FR + 688 + 304) [C8 (wz 0); C8 (wz 0)])
    by (eapply rwc_eq; [exact C2b0| cbn [cells_size csize]; lia]).
  assert (C1b' : rw_cells psegs m1 (FR + 688 + 288) [C4 (wz (-1))])
    by (eapply rwc_eq; [exact C1b| cbn [cells_size csize]; lia]).
  clear C2b0 C1b. rename C1b' into C1b.
  (* the run's bytes outside the comparison source's cells *)
  pose proof (rwc_cut m1 (FR + 688) 320 j1 0 264 J1 ltac:(lia)) as JA1. replace (FR + 688 + Z.of_nat 0) with (FR + 688) in JA1 by lia.
  pose proof (rwc_cut m1 (FR + 688) 320 j1 292 4 J1 ltac:(lia)) as JB1.
  replace (FR + 688 + Z.of_nat 292) with (FR + 688 + 292) in JB1 by lia.
  set (ja := firstn 264 (skipn 0 j1)) in *. set (jb := firstn 4 (skipn 292 j1)) in *.
  (* F14: on to rt_xmalloc(<n>) for the read buffer *)
  pose proof lffb_f14_proof as F14. unfold lffb_f14_stmt in F14.
  eapply wsJ_evt.
  { apply (F14 (wz lffb_ret_ri) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             (wz (FR + 688)) (wz (shad FR)) (wz (FR + 528)) (wz fd2) s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR)
             t3b t4b t5b t6b Fb fcb m1). }
  intros ms2 ->.
  apply (fxmJ _ _ (rown r0) s1 m1 fgb (repeat z8 16) (repeat z8 40) RT_PIECE_MAX lffb_ret_mb (kx - 1 * wC) ΣJ1 t0b t1b t2b (wz S1)
           a1b a2b a3b a4b a5b a6b a7b (wz (FR + 688)) (wz (shad FR)) (wz (FR + 528)) (wz fd2) s6 (wz SHB) s8 (wz fd1)
           (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb HB1 MC1 EGJ1 FRM1 ltac:(unfold RT_PIECE_MAX, RT_MALLOC_MAX; lia)
           ltac:(unfold lffb_ret_mb; lia) ltac:(unfold lffb_ret_mb; reflexivity) ltac:(fcost)
           ltac:(pose proof (FNM1 r0 RT_PIECE_MAX); lia)).
  intros rb s2' m2 ΣJ2 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c Fc fcc HB2 MC2 AO2 FRAME2 EGJ2' FRM2 KEEP2
    RAP RAB RWR RBS RDJ.
  pose proof RAB as RAB'. unfold RT_PIECE_MAX in RAB'.
  pose proof (envGk_monoL (kx - 1 * wC - cost_rta_malloc_spec (rown r0) RT_PIECE_MAX) (kx - 2 * wC) rrm ΣJ2 c s2' m2
                ((rb, RT_PIECE_MAX) :: rown r0) sp0 tp lo ltac:(fcost2) EGJ2') as EGJ2.
  assert (RC2 : rcore r0 s2' m2 (FR + 688) (FR + 1072)).
  { eapply RCC; [exact RC0| exact FRAME2| | exact I| exact KEEP2].
    exact (fcl_at _ s1 m1 HB1 (FR + 688) RT_ES ltac:(lia) ltac:(unfold RT_ES; lia) ltac:(unfold RT_ES; lia)). }
  assert (XC2 : forall A cs, rw_cells psegs m1 A cs -> FR <= A -> A + Z.of_nat (cells_size cs) <= FR + 1560 ->
                  rw_cells psegs m2 A cs) by (intros A cs H H1 H2; exact (fcarry0 m1 m2 A cs AO2 H H1 H2)).
  pose proof (XC2 _ _ C1a ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C1a2.
  pose proof (XC2 _ _ C1b ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C1b2.
  pose proof (XC2 _ _ C2a ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C2a2.
  pose proof (XC2 _ _ C2b ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C2b2.
  pose proof (XC2 _ _ JA1 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as JA2.
  pose proof (XC2 _ _ JB1 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as JB2.
  (* F15: s6 = rbuf; fd2 into the slot at S1 + 80 and into r.efd; on to rt_xmalloc(<n>) for ebuf *)
  pose proof MC2 as ((x80 & T80) & _).
  pose proof (ftop80_slot _ _ T80) as S80.
  pose proof lffb_f15_proof as F15. unfold lffb_f15_stmt in F15.
  eapply wsJ_evt.
  { apply (F15 (wz lffb_ret_mb) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
             (wz (shad FR)) (wz (FR + 528)) s6 (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3c t4c t5c t6c (wz (-1)) x80
             Fc fcc m2 FR fd2 (addr rb)).
    - exact GEO1.
    - rewrite US1. exact S80.
    - eapply rwc_eq; [exact C1b2| lia].
    - lia.
    - lia.
    - exact (L_mi _ _ _ _ _ _ _ (proj1 HB2)). }
  intros ms4 (m3 & -> & S803 & EFD3 & MU3 & WM3 & MI3). rewrite US1 in S803, MU3.
  assert (EFD3' : rw_cells psegs m3 (FR + 688 + 288) [C4 (wz fd2)]) by (eapply rwc_eq; [exact EFD3| lia]).
  clear EFD3. rename EFD3' into EFD3.
  (* fhb across F15's two stores: the slot (fwrite_top), then the frame cell (fwrite) *)
  destruct (pca_munch_split [(S1 + 80, S1 + 88)] [(FR + 976, FR + 980)] m2 m3 MU3 WM3
              (L_mi _ _ _ _ _ _ _ (proj1 HB2)) MI3) as (mm & MUa & MUb & WMa & WMb & MIa).
  destruct (fwrite_top _ s2' m2 mm [(S1 + 80, S1 + 88)] HB2 MUa WMa MIa) as [HBa _].
  { constructor; [cbn [fst snd]; lia| constructor]. }
  destruct (fwrite _ s2' mm m3 [] [(FR + 976, FR + 980)] HBa MUb WMb MI3) as [HB3 _].
  { constructor. }
  { constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof (fwrite_topJ (kx - 2 * wC) rrm ΣJ2 _ s2' m2 mm [(S1 + 80, S1 + 88)] HB2 EGJ2 MUa WMa MIa
                ltac:(constructor; [cbn [fst snd]; lia| constructor])) as EGJ2a.
  pose proof (fwriteJ (kx - 2 * wC) rrm ΣJ2 _ s2' mm m3 [] [(FR + 976, FR + 980)] HBa EGJ2a MUb WMb MI3
                ltac:(constructor) ltac:(constructor; [cbn [fst snd]; lia| constructor])) as EGJ2w.  destruct (fcells_set80 (wz fd2) (FR + 976) (FR + 980) m2 m3 _ _ _ MC2 MU3 WM3 ltac:(lia) ltac:(lia) S803)
    as [MC3 T803].
  pose proof (fown_apart _ s2' m2 HB2) as OWA2.
  pose proof (fown_apart_top _ s2' m2 HB2) as OWT2.
  assert (RC3 : rcore r0 s2' m3 (FR + 688) (FR + 1072)).
  { eapply RCX; [exact RC2| exact MU3| exact WM3| exact MI3|].
    unfold apart_iv. constructor; [| constructor; [| constructor]].
    - constructor; [cbn [fst snd]; unfold RT_ES; lia|].
      pose proof (Forall_inv_tail OWT2) as OWR. eapply Forall_impl; [| exact OWR]. intros [l h]; cbn [fst snd]; lia.
    - constructor; [cbn [fst snd]; unfold RT_ES; lia|].
      pose proof (Forall_inv_tail OWA2) as OWR. eapply Forall_impl; [| exact OWR]. intros [l h]; cbn [fst snd]; lia. }
  assert (XW3 : forall A cs, rw_cells psegs m2 A cs -> FR <= A -> A + Z.of_nat (cells_size cs) <= FR + 1560 ->
                  (A + Z.of_nat (cells_size cs) <= FR + 976 \/ FR + 980 <= A) -> rw_cells psegs m3 A cs).
  { intros A cs H HA1 HA2 HA. eapply rw_cells_transport; [exact H| exact MU3| exact WM3|].
    cbn [disjoint_from]. split; [lia| split; [lia| exact I]]. }
  pose proof (XW3 _ _ C1a2 ltac:(lia) ltac:(cbn [cells_size csize]; lia) ltac:(cbn [cells_size csize]; lia)) as C1a3.
  pose proof (XW3 _ _ C2a2 ltac:(lia) ltac:(cbn [cells_size csize]; lia) ltac:(cbn [cells_size csize]; lia)) as C2a3.
  pose proof (XW3 _ _ C2b2 ltac:(lia) ltac:(cbn [cells_size csize]; lia) ltac:(cbn [cells_size csize]; lia)) as C2b3.
  pose proof (XW3 _ _ JA2 ltac:(lia) ltac:(cbn [cells_size csize]; lia) ltac:(cbn [cells_size csize]; lia)) as JA3.
  pose proof (XW3 _ _ JB2 ltac:(lia) ltac:(cbn [cells_size csize]; lia) ltac:(cbn [cells_size csize]; lia)) as JB3.
  (* malloc(65536): ebuf *)
  apply (fxmJ _ _ ((rb, RT_PIECE_MAX) :: rown r0) s2' m3 fgb (repeat z8 16) (repeat z8 40) RT_PIECE_MAX lffb_ret_me
           (kx - 2 * wC) ΣJ2 t0c t1c t2c (wz S1) a1c a2c a3c a4c a5c a6c a7c (wz (FR + 688)) (wz (shad FR)) (wz (FR + 528)) (wz fd2)
           (wz (addr rb)) (wz SHB) s8 (wz fd1) (wz FK) (wz FR) t3c t4c t5c t6c Fc fcc HB3 MC3 EGJ2w FRM2
           ltac:(unfold RT_PIECE_MAX, RT_MALLOC_MAX; lia) ltac:(unfold lffb_ret_me; lia)
           ltac:(unfold lffb_ret_me; reflexivity) ltac:(fcost)
           ltac:(pose proof (FNM2 r0 rb RT_PIECE_MAX RT_PIECE_MAX); cbn [length]; lia)).
  intros eb s3' m4 ΣJ3 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d Fd fcd HB4 MC4 AO4 FRAME4 EGJ3' FRM4 KEEP4
    EAP EAB EWR EBS EDJ.
  pose proof EAB as EAB'. unfold RT_PIECE_MAX in EAB'.
  assert (T804 : ftop80 (wz fd2) m4) by exact (ftop80_ao [] _ m3 m4 AO4 I T803).
  pose proof (envGk_monoL (kx - 2 * wC - cost_rta_malloc_spec ((rb, RT_PIECE_MAX) :: rown r0) RT_PIECE_MAX) (kx - 3 * wC)
                rrm ΣJ3 c s3' m4 ((eb, RT_PIECE_MAX) :: (rb, RT_PIECE_MAX) :: rown r0) sp0 tp lo ltac:(fcost2) EGJ3') as EGJ3.
  assert (RC4 : rcore r0 s3' m4 (FR + 688) (FR + 1072)).
  { eapply RCC; [exact RC3| exact FRAME4| | exact I|].
    - exact (fcl_at _ s2' m3 HB3 (FR + 688) RT_ES ltac:(lia) ltac:(unfold RT_ES; lia) ltac:(unfold RT_ES; lia)).
    - eapply keeps_incl; [exact KEEP4|]. cbn [fp_of map]. apply incl_tl. apply incl_refl. }
  assert (XC4 : forall A cs, rw_cells psegs m3 A cs -> FR <= A -> A + Z.of_nat (cells_size cs) <= FR + 1560 ->
                  rw_cells psegs m4 A cs) by (intros A cs H H1 H2; exact (fcarry0 m3 m4 A cs AO4 H H1 H2)).
  pose proof (XC4 _ _ C1a3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C1a4.
  pose proof (XC4 _ _ EFD3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as EFD4.
  pose proof (XC4 _ _ C2a3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C2a4.
  pose proof (XC4 _ _ C2b3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C2b4.
  pose proof (XC4 _ _ JA3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as JA4.
  pose proof (XC4 _ _ JB3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as JB4.
  (* F16: r.ebuf = ebuf, k = 0, total = 0, s5 = 9; on to the loop's first read(fd1, rbuf, d[0].in) *)
  pose proof MC4 as (TOP4 & _ & PLC4 & SH4 & _).
  destruct (ftop_slots _ _ T804) as (T424 & T464 & T480 & T488).
  destruct (fplan_flags m4 (FR + 1072) pl PLC4) as [_ FL36].
  destruct (fdstep_slot m4 (FR + 1072) pl 0 PLC4 POK) as (SLOT0 & (SIN0 & SOUT0 & SFL0) & _ & NDR).
  change (Z.of_nat 0) with 0 in SLOT0. rewrite Z.mod_0_l in SLOT0 by lia. rewrite Z.mul_0_r, Z.add_0_r in SLOT0.
  pose proof (fslot_in _ _ _ _ _ SLOT0) as DIN0.
  pose proof lffb_f16_proof as F16. unfold lffb_f16_stmt in F16.
  eapply wsJ_evt.
  { apply (F16 (wz lffb_ret_me) (wz fsp) gp tp t0d t1d t2d sp0 (wz S1) a1d a2d a3d a4d a5d a6d a7d
             (wz (shad FR)) (wz (FR + 528)) (wz fd2) s8 (wz FK) (wz FR) t3d t4d t5d t6d (wz 0) Fd fcd m4
             FR fd1 (addr rb) (addr eb) (Z.of_nat (p_nd pl))
             (FR + 1120) (st_in (nth (Nat.modulo 0 (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH)))).
    - exact GEO1.
    - eapply rwc_eq; [exact C2a4| lia].
    - rewrite US1. exact T488.
    - rewrite US1. exact T464.
    - replace (FR + 1108) with (FR + 1072 + 36) by lia. exact FL36.
    - reflexivity.
    - replace (FR + 1120) with (FR + 1072 + 48) by lia. exact DIN0.
    - pose proof (fslot_zsh m4 _ _ _ 0 SH4 ltac:(lia)) as Z1.
      replace (FR + 1072 + 48 + 24 * 0) with (FR + 1120) in Z1 by lia. exact Z1.
    - lia.
    - lia.
    - lia.
    - exact (L_mi _ _ _ _ _ _ _ (proj1 HB4)). }
  intros ms6 (m5 & -> & EB5 & MU5 & WM5 & MI5).
  assert (EB5' : rw_cells psegs m5 (FR + 688 + 296) [C8 (wz (addr eb))]) by (eapply rwc_eq; [exact EB5| lia]).
  clear EB5. rename EB5' into EB5.
  destruct (fwrite _ s3' m4 m5 [] [(FR + 984, FR + 992)] HB4 MU5 WM5 MI5) as [HB5 AO5].
  { constructor. }
  { constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof (fwriteJ (kx - 3 * wC) rrm ΣJ3 _ s3' m4 m5 [] [(FR + 984, FR + 992)] HB4 EGJ3 MU5 WM5 MI5
                ltac:(constructor) ltac:(constructor; [cbn [fst snd]; lia| constructor])) as EGJ3w.  assert (MC5 : fcells m5 fgb (repeat z8 16) (repeat z8 40)).
  { apply (fcells_ao ([] ++ [(FR + 984, FR + 992)]) m4 m5 _ _ _ AO5 MC4).
    constructor; [cbn [fst snd]; lia| constructor]. }
  assert (T805 : ftop80 (wz fd2) m5).
  { apply (ftop80_call ([] ++ [(FR + 984, FR + 992)]) _ m4 m5 AO5); [| exact T804].
    constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof (fown_apart _ s3' m4 HB4) as OWA4.
  assert (RC5 : rcore r0 s3' m5 (FR + 688) (FR + 1072)).
  { eapply RCX; [exact RC4| exact MU5| exact WM5| exact MI5|].
    unfold apart_iv. constructor; [| constructor].
    constructor; [cbn [fst snd]; unfold RT_ES; lia|].
    pose proof (Forall_inv_tail (Forall_inv_tail OWA4)) as OWR. eapply Forall_impl; [| exact OWR].
    intros [l h]; cbn [fst snd]; lia. }
  assert (XW5 : forall A cs, rw_cells psegs m4 A cs -> A + Z.of_nat (cells_size cs) <= FR + 984
                  \/ FR + 992 <= A -> rw_cells psegs m5 A cs).
  { intros A cs H HA. eapply rw_cells_transport; [exact H| exact MU5| exact WM5|]. cbn [disjoint_from]. lia. }
  pose proof (XW5 _ _ C1a4 ltac:(cbn [cells_size csize]; lia)) as C1a5.
  pose proof (XW5 _ _ EFD4 ltac:(cbn [cells_size csize]; lia)) as EFD5.
  pose proof (XW5 _ _ C2b4 ltac:(cbn [cells_size csize]; lia)) as C2b5.
  pose proof (XW5 _ _ JA4 ltac:(cbn [cells_size csize]; lia)) as JA5.
  pose proof (XW5 _ _ JB4 ltac:(cbn [cells_size csize]; lia)) as JB5.
  (* both buffers' writability from their malloc posts (rbuf kept across ebuf's malloc), then the writes *)
  pose proof (wr_at_transport psegs m4 m5 _ _ EWR WM5) as EW5.
  pose proof (wr_at_transport psegs m4 m5 _ _
                (wr_at_keeps_rA _ m3 m4 (addr rb) RT_PIECE_MAX (addr rb) (addr rb + RT_PIECE_MAX) KEEP4
                   ltac:(left; reflexivity) ltac:(lia) ltac:(lia) (wr_at_transport psegs m2 m3 _ _ RWR WM3)) WM5)
    as RW5.
  (* the run's 320 bytes at m5, from their pieces *)
  assert (J5 : exists j : list byte, rw_cells psegs m5 (FR + 688) [CB 320 j]).
  { assert (A5 : rw_cells psegs m5 (FR + 688)
                   ([CB 264 ja] ++ [C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0)] ++ [C4 (wz fd2)] ++ [CB 4 jb]
                    ++ [C8 (wz (addr eb))] ++ [C8 (wz 0); C8 (wz 0)])).
    { apply (rwc_join m5 (FR + 688) (FR + 688 + 264)); [exact JA5| | cbn [cells_size csize]; lia].
      apply (rwc_join m5 (FR + 688 + 264) (FR + 688 + 288)); [exact C1a5| | cbn [cells_size csize]; lia].
      apply (rwc_join m5 (FR + 688 + 288) (FR + 688 + 292)); [exact EFD5| | cbn [cells_size csize]; lia].
      apply (rwc_join m5 (FR + 688 + 292) (FR + 688 + 296)); [exact JB5| | cbn [cells_size csize]; lia].
      apply (rwc_join m5 (FR + 688 + 296) (FR + 688 + 304)); [exact EB5| | cbn [cells_size csize]; lia].
      exact C2b5. }
    destruct (rw_cells_forget psegs m5 (FR + 688) _ A5) as [j5 J5]. cbn [cells_size csize app] in J5.
    exists j5. exact J5. }
  (* the loop *)
  apply febindJ.
  pose proof (HRPOT (mset_es z r0 (MFile fd2 eb []))) as RPE. (* [U7] *)
  apply (mf_loopAJ fuel fd1 fd2 rb eb (mset_es z r0 (MFile fd2 eb [])) 0 0%nat (FR + 1120)
           t0d t1d t2d a3d a4d a5d a6d a7d t3d t4d t5d t6d Fd fcd s3' m5 ΣJ3 (kx - 3 * wC)).
  - change (Z.of_nat 0) with 0. rewrite !Z.mod_0_l by lia. lia.
  - unfold RtM2FileB2.hfA. rewrite ROE.
    change (m_es z (mset_es z r0 (MFile fd2 eb []))) with (@MFile ptr fd2 eb []).
    change (m_iin z (mset_es z r0 (MFile fd2 eb []))) with (m_iin z r0).
    split; [exact HB5|]. split; [exact MC5|]. split; [exact T805|]. split; [apply RCE; exact RC5|].
    split; [exact J5|].
    split.
    { cbn [es_relA]. exists 0. split; [| split; [| split; [| split]]].
      - eapply (rwc_join m5 _ (FR + 688 + 288) [C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0)]
                  [C4 (wz fd2)]); [exact C1a5| exact EFD5| cbn [cells_size csize]; lia].
      - eapply (rwc_join m5 _ (FR + 688 + 304) [C8 (wz (addr eb))] [C8 (wz 0); C8 (wz 0)]);
          [exact EB5| exact C2b5| cbn [cells_size csize]; lia].
      - apply bytes_at_nil. unfold rlen; cbn [length]. lia.
      - unfold rlen, RT_PIECE_MAX; cbn [length]. lia.
      - lia. }
    split; [split; [exists []; reflexivity| split; [lia| split; [lia| exact EW5]]]|].
    split; [exact II0|].
    split; [lia|]. split; [lia|]. split; [exact RW5|]. split; [exact HF1| exact HF2].
  - rewrite ROE. exact EGJ3w.
  - lia.
  - exact HFU.
  - change (m_is z (mset_es z r0 (MFile fd2 eb []))) with (m_is z r0). rewrite IO0. lia.
  - lia.
  - lia.
  - change (m_ds z (mset_es z r0 (MFile fd2 eb []))) with (m_ds z r0). rewrite DT0. lia.
  - exact FRM4.
Qed.
End SmallJK.
End FileJK.
