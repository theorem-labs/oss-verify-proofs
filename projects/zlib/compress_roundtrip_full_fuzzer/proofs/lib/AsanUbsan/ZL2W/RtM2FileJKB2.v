(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* RtM2FileJKB2.v (        , split of RtM2FileJKB.v under the per-file build cap): part 2 of 3, RtM2FileJKB.v lines 1115-1486 (verbatim but for unfold / cbn lists naming an earlier part's constant by its part); the section declarations repeated; the in-section constants of the earlier parts as local abbreviations (statements unchanged). *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2FileJKB.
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
Local Notation fhomeJ := (@RtM2FileJKB.fhomeJ St ptr Cl env frame client ffr ffcells ffheld EA c s00 m00 sp0 tp lo S1 FR FK P N rest HFAKE HLEN).
Local Notation febindJ := (@RtM2FileJKB.febindJ step nexit silent MR RT St ptr e MON).
Local Notation feretJ := (@RtM2FileJKB.feretJ step nexit silent MR RT St ptr e MON ARTM_ms MR_mat).
Local Notation feabortJ := (@RtM2FileJKB.feabortJ step nexit silent MR RT St ptr e MON).
Local Notation feunrJ := (@RtM2FileJKB.feunrJ step nexit silent MR RT St ptr e MON).
Local Notation fespJ := (@RtM2FileJKB.fespJ RT St ptr Cl addr env frame client ffr ffcells ffheld LAWS glk JLAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HP HN HPN HLEN HDIN).
Local Notation fretJ := (@RtM2FileJKB.fretJ RT St ptr Cl addr env frame client ffr ffcells ffheld LAWS glk JLAWS glk_mono EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HP HN HPN HLEN HDIN).
Local Notation fstk := (@RtM2FileJKB.fstk EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HP HN HPN HLEN HDIN).
Local Notation mf_endAJ := (@RtM2FileJKB.mf_endAJ step nexit silent MR RT St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF glk JLAWS ARTM_ms MR_mat glk_mono cost_rta_free_spec cost_rta_close_spec cost_rta_run_end_spec cost_rta_fsfree_spec cost_rta_shclr_spec FREEK CLOSEK RUNENDK FSFREEK SHCLRK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg kb rrm wC wL HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HFAKE HENT HAL0 HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0 HKB HZC HZL FWF FWCL FWE FWFF FWSH).
Local Notation mf_tailAJ := (@RtM2FileJKB.mf_tailAJ step nexit silent MR RT St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF LSO RCC glk JLAWS ARTM_ms MR_mat glk_mono cost_rta_free_spec cost_rta_read_spec cost_rta_close_spec cost_rta_stream_done_spec cost_rta_run_end_spec cost_rta_fsfree_spec cost_rta_shclr_spec FREEK READK CLOSEK SDONEK RUNENDK FSFREEK SHCLRK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg kb rrm wC wL HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HFAKE HENT HAL0 HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0 HKB HZC HZL FWF FWR FWCL FWSD FWE FWFF FWSH).


(** ** 5. The loop (v6): read(FD0, BUF, d[k].in); F17e / F17z / F17p; deflate_step; F18l / F18e / F19s / F19e *)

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


Lemma mf_loopAJ : forall (fuel : nat) (fd1 fd2 : Z) (rb eb : ptr) (r : mrun z) (total : Z) (dk : nat) (Qs : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem)
    (Σ : RT_iface.rts RT) (kx : Z),
  Qs = FR + 1072 + 48 + 24 * ((Z.of_nat dk mod 2 ^ 64) mod Z.of_nat (p_nd pl)) ->
  hfA fd1 fd2 rb eb r s m -> envGk kx rrm Σ c s m ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) sp0 tp lo ->
  kb + rpot r + nmd + 2 * Z.of_nat fuel * wL + 10 * wC <= kx -> (fuel <= fuelB)%nat ->
  0 <= zc_itout z (m_is z r) < 2 ^ 64 ->
  0 <= total < 2 ^ 64 -> Z.of_nat dk <= total -> 0 <= zc_dtin z (m_ds z r) <= total -> frm0 fc ->
  JMs (mfile_loop e z pl fuel r fd1 rb total dk) s
    (fun x s' Σ' ms' => JMs (let (p, total) := x in let (go, r1) := p in
       e_bind e (if go then mfile_tail e z r1 total else e_ret e (false, r1)) (fun y => let (finished, r2) := y in
       e_bind e (mrun_end e z r2 finished) (fun _ => e_bind e (e_free e rb) (fun _ =>
       e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2)))))) s'
      (fun _ s'' Σ'' ms'' =>
         evt psegs (fun ms2 =>mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s'' ms2 /\ envGk kb rrm Σ'' c s'' (ms_mem ms2) [] sp0 tp lo)
           ms'') Σ' ms')
    Σ
    (MS (mkR (wz lffb_ret_rd) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd1) (wz (addr rb))
             (wz (st_in (dstep pl (Z.to_nat (Z.of_nat dk mod 2 ^ 64))))) a3 a4 a5 a6 a7 (wz Qs) (wz (shad FR))
             (wz (Z.of_nat dk mod 2 ^ 64)) (wz 9) (wz (addr rb)) (wz SHB) (wz total) (wz fd1) (wz FK) (wz FR)
             t3 t4 t5 t6)
        Fr (wz lffb_read) fc None m (seg_rom psegs)).
Proof using step nexit silent MR RT St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF LSO RCC glk JLAWS ARTM_ms MR_mat glk_mono cost_rta_free_spec cost_rta_read_spec cost_rta_close_spec cost_rta_stream_done_spec cost_rta_run_end_spec need_rta_deflate_step_file_spec cost_rta_fsfree_spec cost_rta_shclr_spec hneed rpot rpb rps nmd rpmax HRPOT HRPB HNMD FREEK READK CLOSEK SDONEK RUNENDK DSTEPFK FSFREEK SHCLRK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg fuelB kb rrm wC wL HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HFAKE HENT HAL0 HSHF HSHL HP HN HPN HLEN HDIN HPOK HREL HZ0 HKB HZC HZL FWF FWR FWCL FWSD FWE FWDS FWFF FWSH FNDS HRMX.
  induction fuel as [|f IH].
  { intros. cbn [mfile_loop]. apply feunrJ. }
  intros fd1 fd2 rb eb r total dk Qs t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc s m Σ kx EQs HF EGJ0 KL HFU ITO TOTR DKT DTT FRM.
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat f) wC ltac:(lia) HZC) as NNF. pose proof (Z.mul_nonneg_nonneg (Z.of_nat f) wL ltac:(lia) (proj1 HZL)) as NNFL. (* [U7] *) pose proof (HRPOT r) as RP0. (* [U7] *)
  cbn [mfile_loop].
  set (km := Z.of_nat dk mod 2 ^ 64) in *.
  assert (KME : km = Z.of_nat dk) by (unfold km; apply Z.mod_small; lia).
  assert (KMR : 0 <= km < 2 ^ 64) by lia.
  assert (KM1 : (km + 1) mod 2 ^ 64 = Z.of_nat (S dk) mod 2 ^ 64)
    by (unfold km; rewrite Nat2Z.inj_succ, <- Z.add_1_r, Zplus_mod_idemp_l; reflexivity).
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeo1 as GEO1.
  pose proof HGEO as (_ & _ & _ & G4 & _).
  pose proof HFS as HFS'.
  assert (FR0 : 0 < FR) by (destruct ARMG as [(_ & _ & _ & EF & _)|(_ & _ & _ & FRP & _)]; lia).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  destruct HPOK as [POK IFL].
  destruct HF as (HB & MC & T80 & RC & [j0 J0] & ES & ((buf & EES) & EBP & EBH & EBW) & II & RBP & RBH & RBW & HF1 & HF2).
  pose proof MC as (TOP & HDR & PLC & SH & DAT).
  assert (RBH' : addr rb + 65536 < 2 ^ 63) by (unfold RT_PIECE_MAX in RBH; lia).
  assert (EBH' : addr eb + 65536 < 2 ^ 63) by (unfold RT_PIECE_MAX in EBH; lia).
  destruct (fdstep_slot m (FR + 1072) pl (Z.to_nat km) PLC POK) as (SLOT & (SIN & SOUT & SFL) & SF5 & NDR).
  fold (dstep pl (Z.to_nat km)) in SLOT, SIN, SOUT, SFL, SF5.
  rewrite Z2Nat.id in SLOT by lia. rewrite <- EQs in SLOT.
  set (jj := km mod Z.of_nat (p_nd pl)) in *.
  assert (JJ : 0 <= jj < 8) by (unfold jj; pose proof (Z.mod_pos_bound km (Z.of_nat (p_nd pl)) ltac:(lia)); lia).
  (* read(fd1, rbuf, d[k].in) *)
  apply febindJ. eapply JM_mono.
  { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (READK kx rrm [(eb, RT_PIECE_MAX)] (rown r) rb RT_PIECE_MAX fd1 (st_in (dstep pl (Z.to_nat km)))
             ltac:(fcostL) ltac:(unfold RT_PIECE_MAX; lia))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [split; [lia| unfold RT_PIECE_MAX in *; lia]|]. split; [lia|]. split; [lia|]. split; [exact RBW|].
      eapply (acc_in_owned addr env _ _ _ _ _ _ _ rb RT_PIECE_MAX); [exact LSO| exact (fesp _ s m HB)| | lia| lia].
      right. left. reflexivity.
    - cbv beta. first [pose proof (fstk _ (proj2 HFC)) as FSK; clear - FSK; lia| pose proof (fstk _ (proj2 HFS)) as FSK; clear - FSK; lia| rewrite USP; lia].
    - rewrite USP. exact G16.
    - exact FRM. }
  intros got s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RBW1 & RG)).
  cbv beta in ENV1.
  destruct (fleaf_call _ ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s s1 m m1 fgb (repeat z8 16)
              (repeat z8 40) HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  assert (T801 : ftop80 (wz fd2) m1) by exact (ftop80_ao [] _ m m1 AO1 I T80).
  destruct (ftop_slots _ _ T801) as (T124 & T164 & T180 & T188).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wL) ltac:(fcost2L)) as EGJ1.
  assert (RC1 : rcore r s1 m1 (FR + 688) (FR + 1072)).
  { eapply RCC; [exact RC| exact FRAME1| | exact I|].
    - exact (fcl_at _ s m HB (FR + 688) RT_ES ltac:(lia) ltac:(unfold RT_ES; lia) ltac:(unfold RT_ES; lia)).
    - eapply keeps_incl; [exact KEEP1|]. cbn [app fp_of map]. apply incl_tl. apply incl_refl. }
  assert (ES1 : es_relA addr (m_es z r) 0 m1 (FR + 688)).
  { rewrite EES in ES |- *. eapply fes_carry; [exact AO1| exact KEEP1| | exact ES].
    cbn [app fp_of map fst snd]. left; reflexivity. }
  assert (EBW1 : wr_at psegs m1 (addr eb) RT_PIECE_MAX).
  { apply (wr_at_keeps_rA _ m m1 (addr eb) RT_PIECE_MAX (addr eb) (addr eb + RT_PIECE_MAX) KEEP1); [| lia| lia| exact EBW].
    cbn [app fp_of map fst snd]. left; reflexivity. }
  assert (J1 : rw_cells psegs m1 (FR + 688) [CB 320 j0])
    by (apply (fcarry0 m m1 _ _ AO1 J0); cbn [cells_size csize]; lia).
  pose proof MC1 as (TOP1 & HDR1 & PLC1 & SH1 & DAT1).
  destruct (fdstep_slot m1 (FR + 1072) pl (Z.to_nat km) PLC1 POK) as (SLOT1 & _).
  fold (dstep pl (Z.to_nat km)) in SLOT1. rewrite Z2Nat.id in SLOT1 by lia. fold jj in SLOT1. rewrite <- EQs in SLOT1.
  assert (EBC1 : rw_cells psegs m1 (FR + 688 + 296) [C8 (wz (addr eb))]).
  { pose proof ES1 as ES1c. rewrite EES in ES1c. cbn [es_relA] in ES1c. destruct ES1c as (H1 & _ & EC & _).
    change [C8 (wz (addr eb)); C8 (wz H1); C8 (wz (H1 - rlen buf))]
      with ([C8 (wz (addr eb))] ++ [C8 (wz H1); C8 (wz (H1 - rlen buf))]) in EC.
    apply rwc_app in EC. destruct EC as [EC _]. exact EC. }
  assert (QS8 : Qs mod 8 = 0) by (rewrite EQs; Z.div_mod_to_equations; lia).
  rewrite ret_pc_even by (unfold lffb_ret_rd; first [reflexivity|lia]).
  (* the cleanup at fin = 0 from run_end's call, for any run r' the harness holds *)
  assert (TO_END : forall r' s' m' (Σ' : RT_iface.rts RT) (kx' : Z) (t0' t1' t2' a2' a3' a4' a5' a6' a7' s5' s7' s8' t3' t4' t5' t6' : word)
                     (F' : bvmap 5 word) (fc' : bv 32),
             fhb ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r') s' m' ->
             envGk kx' rrm Σ' c s' m' ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r') sp0 tp lo -> kb + 6 * wC <= kx' ->
             fcells m' fgb (repeat z8 16) (repeat z8 40) ->
             rcore r' s' m' (FR + 688) (FR + 1072) -> (exists j : list byte, rw_cells psegs m' (FR + 688) [CB 320 j]) ->
             rw_cells psegs m' (FR + 688 + 296) [C8 (wz (addr eb))] -> frm0 fc' ->
             JMs (e_bind e (e_ret e (false, r')) (fun y => let (finished, r2) := y in
               e_bind e (mrun_end e z r2 finished) (fun _ => e_bind e (e_free e rb) (fun _ =>
               e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2)))))) s'
               (fun _ s'' Σ'' ms'' =>
                  evt psegs (fun ms2 =>mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x
                               s11x s'' ms2 /\ envGk kb rrm Σ'' c s'' (ms_mem ms2) [] sp0 tp lo) ms'')
               Σ'
               (MS (mkR (wz lffb_ret_re) (wz fsp) gp tp t0' t1' t2' sp0 (wz S1) (wz (FR + 688)) (wz 0)
                        a2' a3' a4' a5' a6' a7' (wz (FR + 688)) (wz (shad FR)) (wz fd2) s5' (wz (addr rb)) s7' s8'
                        (wz fd1) (wz FK) (wz FR) t3' t4' t5' t6')
                   F' (wz rtb_run_end_entry) fc' None m' (seg_rom psegs))).
  { intros r' s' m' Σ' kx' t0' t1' t2' a2' a3' a4' a5' a6' a7' s5' s7' s8' t3' t4' t5' t6' F' fc'
      HB' EG' KX' MC' RC' J' EBC' FRM'.
    apply febindJ. apply feretJ. apply evt_done. cbv beta iota.
    exact (mf_endAJ fd1 fd2 rb eb r' false t0' t1' t2' a2' a3' a4' a5' a6' a7' s5' s7' s8' t3' t4' t5' t6'
             F' fc' s' m' Σ' kx' HB' EG' KX' MC' RC' J' EBC' ltac:(unfold RT_PIECE_MAX in *; lia) HF1 HF2 FRM'). }
  destruct got as [bs|].
  2:{ (* the read failed: F17e, then run_end(&r, 0) *)
      subst a0b.
      pose proof lffb_f17e_proof as F17E. unfold lffb_f17e_stmt in F17E.
      eapply wsJ_evt.
      { apply (F17E (wz lffb_ret_rd) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
                 (wz Qs) (wz (shad FR)) (wz km) (wz 9) (wz (addr rb)) (wz SHB) (wz total) (wz fd1) (wz FK) (wz FR)
                 t3b t4b t5b t6b Fb fcb m1 FR fd2 (-1));
          [exact GEO1| rewrite US1; exact T124| rewrite US1; exact T180| lia]. }
      intros ms2 ->.
      apply feretJ. apply evt_done. cbv beta iota.
      eapply TO_END; [exact HB1| exact EGJ1| lia| exact MC1| exact RC1| exists j0; exact J1| exact EBC1| exact FRM1]. }
  destruct RG as (A0 & RL & BB & BR). subst a0b.
  pose proof BB as BBB. apply bytes_at_bound in BBB. unfold zbytes in BBB. rewrite length_map in BBB.
  assert (RLB : 0 <= rlen bs <= 65536) by (unfold rlen in *; unfold RT_PIECE_MAX in *; lia).
  (* deflate_step's pre, shared by both calls *)
  assert (ZM112 : zshR psegs m1 (bv_unsigned (wz fsp) - 112) 1).
  { rewrite USP. pose proof HB1 as (_ & _ & ZF1 & _). pose proof fsp_bound as FB0.
    apply ZF1; [clear - FB0 HLOSP; lia| clear - FB0; lia| clear - G16; Z.div_mod_to_equations; lia]. }
  assert (RSH1 : rsha m1 (FR + 688) (FR + 1072)) by exact (frsha m1 _ _ SH1).
  assert (CR1 : client c s1 (wz fsp) (FR + 688) RT_RUN)
    by exact (fcl_at _ s1 m1 HB1 (FR + 688) 320 ltac:(lia) ltac:(lia) ltac:(lia)).
  assert (CP1 : client c s1 (wz fsp) (FR + 1072) 432)
    by exact (fcl_at _ s1 m1 HB1 (FR + 1072) 432 ltac:(lia) ltac:(lia) ltac:(lia)).
  assert (FCM1 : fcmpA z addr fd2 eb r s1 m1 (FR + 688)).
  { split; [exists buf; exact EES|]. split; [lia|]. split; [lia| exact EBW1]. }
  assert (XRUN : Forall (fun iv => FR + 16 <= fst iv /\ snd iv <= FR + 1072) [(FR + 688, FR + 688 + RT_RUN)])
    by (constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]).
  destruct (Z.eqb_spec (rlen bs) 0) as [Z0|NZ].
  - (* EOF: the closing step, F11z, deflate_step(&r, rbuf, 0, Z_FINISH, d[k].out) *)
    rewrite Z0. cbn [Z.eqb].
    assert (BS0 : bs = []) by (destruct bs; [reflexivity| unfold rlen in Z0; cbn [length] in Z0; lia]).
    subst bs.
    pose proof lffb_f17z_proof as F17Z. unfold lffb_f17z_stmt in F17Z.
    eapply wsJ_evt.
    { apply (F17Z (wz lffb_ret_rd) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (shad FR)) (wz km) (wz 9) (wz total) (wz fd1) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1
               FR (addr rb) Qs (st_in (dstep pl (Z.to_nat km))) (st_out (dstep pl (Z.to_nat km)))
               (st_flush (dstep pl (Z.to_nat km)))).
      - exact GEO1.
      - rewrite US1. exact T124.
      - lia.
      - exact QS8.
      - lia.
      - rewrite EQs. exact (fslot_zsh m1 _ _ _ jj SH1 JJ).
      - exact SLOT1.
      - lia. }
    intros ms2 ->.
    apply febindJ. eapply JM_mono.
    { eapply GzCallJ3B.call_contractJ3_eq. (* [U7] J3 *)
      1: exact (DSTEPFK fd2 eb (kx - 1 * wL) rrm [(rb, RT_PIECE_MAX)] pl f r (FR + 688) (FR + 1072) (addr rb) []
               RZ_FINISH (st_out (dstep pl (Z.to_nat km))) rb RT_PIECE_MAX ltac:(fdst) ltac:(froomds)).
      - eapply fespJ; eassumption.
      - exact (fesp _ s1 m1 HB1).
      - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|].
        split; [exact RC1|]. split; [exact ES1|]. split; [exists fd2, eb, buf; exact EES|].
        split; [exact FCM1|]. split; [exact PLC1|]. split; [exact POK|].
        split; [apply bytes_at_nil; lia|]. split; [constructor|].
        split; [left; reflexivity|]. split; [lia|]. split; [unfold rlen, RT_PIECE_MAX; cbn [length]; lia|].
        split; [lia|]. split; [lia|]. split; [unfold RT_RUN; lia|]. split; [lia|].
        split; [left; unfold RT_RUN; lia|]. split; [lia|]. split; [unfold rlen; cbn [length]; lia|].
        split; [unfold RZ_FINISH; lia|]. split; [unfold RT_PIECE_MAX; lia|].
        split; [unfold rlen, RT_PIECE_MAX; cbn [length]; lia|]. split; [exact II|].
        split; [exists j0; exact J1|]. split; [exact CR1|].
        split; [exact (fhomeJ _ s1 m1 HB1 (FR + 688) RT_RUN ltac:(lia) ltac:(unfold RT_RUN; lia))|].
        split; [lia|].
        split; [split; [Z.div_mod_to_equations; lia| exact IFL]|].
        split; [exact ITO|]. split; [exact RSH1|]. split; [exact CP1|]. split; [exact ZM112|].
        split; [lia|]. split; [unfold rlen; cbn [length]; lia|].
        clear - F32 G0. split; [lia| Z.div_mod_to_equations; lia].
      - rewrite USP. pose proof (HHS HDeflateStep) as HH0. pose proof fsp_bound as FB0. clear - HH0 FB0. lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
    intros [go r2] s2 ΣJ2 ms3 (POST & GLJ2). pose proof (HRPOT r2) as RP2. (* [U7] *)
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0' & RC2 & ES2 & FC2 & DT2 & II2 & [j2 J2] & IT2 & DTS2)).
    cbn [snd fst] in *.
    destruct (frun_call _ _ s1 s2 m1 m2 [(FR + 688, FR + 688 + RT_RUN)] j2 fgb (repeat z8 16) (repeat z8 40)
                HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
    { constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]. }
    { exact J2. }
    assert (T802 : ftop80 (wz fd2) m2) by exact (ftop80_call _ _ m1 m2 AO2 XRUN T801).
    destruct (ftop_slots _ _ T802) as (T224 & T264 & T280 & T288).    pose proof (fretJ _ rrm ΣJ2 _ s2 m2 HB2 GLJ2 (kx - 2 * wL - rpot r + rpot r2) ltac:(fdst)) as EGJ2.
    assert (EBC2 : rw_cells psegs m2 (FR + 688 + 296) [C8 (wz (addr eb))]).
    { destruct FC2 as ((buf2 & EES2) & _). pose proof ES2 as ES2c. rewrite EES2 in ES2c. cbn [es_relA] in ES2c.
      destruct ES2c as (H2 & _ & EC & _).
      change [C8 (wz (addr eb)); C8 (wz H2); C8 (wz (H2 - rlen buf2))]
        with ([C8 (wz (addr eb))] ++ [C8 (wz H2); C8 (wz (H2 - rlen buf2))]) in EC.
      apply rwc_app in EC. destruct EC as [EC _]. exact EC. }
    rewrite ret_pc_even by (unfold lffb_ret_dsf; first [reflexivity| lia]).
    cbv beta iota.
    destruct go; cbn [negb] in A0'; subst a0c.
    + (* returned 0: F19s, then the tail at stream_done's call *)
      pose proof lffb_f19s_proof as F19S. unfold lffb_f19s_stmt in F19S.
      eapply wsJ_evt.
      { apply (F19S (wz lffb_ret_dsf) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz Qs) (wz (shad FR)) (wz km) (wz 9) (wz (addr rb)) (wz SHB) (wz fd1) (wz FK) (wz FR)
                 t3c t4c t5c t6c Fc fcc m2 FR total); [exact GEO1| rewrite US1; exact T224]. }
      intros ms4 ->.
      apply feretJ. apply evt_done. cbv beta iota.
      apply (mf_tailAJ fd1 fd2 rb eb r2 total t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz km) (wz 9) (wz SHB)
               t3c t4c t5c t6c Fc fcc s2 m2 ΣJ2 (kx - 2 * wL - rpot r + rpot r2)); [| exact EGJ2| lia| lia| exact FRM2].
      split; [exact HB2|]. split; [exact MC2|]. split; [exact T802|]. split; [exact RC2|].
      split; [exists j2; exact J2|].
      split; [exact ES2|]. split; [exact FC2|]. split; [exact (II2 eq_refl)|].
      split; [lia|]. split; [lia|].
      split; [apply (wr_at_keeps_rA _ m1 m2 (addr rb) RT_PIECE_MAX (addr rb) (addr rb + RT_PIECE_MAX) KEEP2);
                [left; reflexivity| lia| lia| exact RBW1]|].
      split; lia.
    + (* returned non-zero: F19e, then run_end(&r, 0) *)
      pose proof lffb_f19e_proof as F19E. unfold lffb_f19e_stmt in F19E.
      eapply wsJ_evt.
      { apply (F19E (wz lffb_ret_dsf) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz Qs) (wz (shad FR)) (wz km) (wz 9) (wz (addr rb)) (wz SHB) (wz total) (wz fd1) (wz FK) (wz FR)
                 t3c t4c t5c t6c Fc fcc m2 FR fd2 1);
          [exact GEO1| rewrite US1; exact T224| rewrite US1; exact T280| lia| lia]. }
      intros ms4 ->.
      apply feretJ. apply evt_done. cbv beta iota.
      eapply TO_END; [exact HB2| exact EGJ2| lia| exact MC2| exact RC2| exists j2; exact J2| exact EBC2| exact FRM2].
  - (* a piece of NR > 0 bytes: F17p, deflate_step(&r, rbuf, NR, d[k].flush, d[k].out) *)
    replace (rlen bs =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
    destruct (Z.ltb_spec (2 ^ 63 - 1) (total + rlen bs)) as [GOV|GOK]; cbv iota; [apply feabortJ|].
    pose proof lffb_f17p_proof as F17P. unfold lffb_f17p_stmt in F17P.
    eapply wsJ_evt.
    { apply (F17P (wz lffb_ret_rd) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (shad FR)) (wz km) (wz 9) (wz fd1) (wz FK) (wz FR) t3b t4b t5b t6b Fb fcb m1
               FR (addr rb) total (rlen bs) Qs (st_in (dstep pl (Z.to_nat km)))
               (st_out (dstep pl (Z.to_nat km))) (st_flush (dstep pl (Z.to_nat km)))).
      - exact GEO1.
      - rewrite US1. exact T124.
      - lia.
      - exact QS8.
      - lia.
      - rewrite EQs. exact (fslot_zsh m1 _ _ _ jj SH1 JJ).
      - exact SLOT1.
      - lia.
      - lia.
      - lia.
      - lia.
      - lia. }
    intros ms2 ->.
    apply febindJ. eapply JM_mono.
    { eapply GzCallJ3B.call_contractJ3_eq. (* [U7] J3 *)
      1: exact (DSTEPFK fd2 eb (kx - 1 * wL) rrm [(rb, RT_PIECE_MAX)] pl f r (FR + 688) (FR + 1072) (addr rb) bs
               (st_flush (dstep pl (Z.to_nat km))) (st_out (dstep pl (Z.to_nat km))) rb RT_PIECE_MAX ltac:(fdst)
                  ltac:(froomds)).
      - eapply fespJ; eassumption.
      - exact (fesp _ s1 m1 HB1).
      - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|].
        split; [exact RC1|]. split; [exact ES1|]. split; [exists fd2, eb, buf; exact EES|].
        split; [exact FCM1|]. split; [exact PLC1|]. split; [exact POK|].
        split; [exact BB|]. split; [exact BR|].
        split; [left; reflexivity|]. split; [lia|]. split; [unfold RT_PIECE_MAX; lia|].
        split; [lia|]. split; [lia|]. split; [unfold RT_RUN; lia|]. split; [lia|].
        split; [left; unfold RT_RUN; lia|]. split; [lia|]. split; [lia|].
        split; [lia|]. split; [unfold RT_PIECE_MAX; lia|].
        split; [unfold RT_PIECE_MAX; lia|]. split; [exact II|].
        split; [exists j0; exact J1|]. split; [exact CR1|].
        split; [exact (fhomeJ _ s1 m1 HB1 (FR + 688) RT_RUN ltac:(lia) ltac:(unfold RT_RUN; lia))|].
        split; [lia|].
        split; [split; [Z.div_mod_to_equations; lia| exact IFL]|].
        split; [exact ITO|]. split; [exact RSH1|]. split; [exact CP1|]. split; [exact ZM112|].
        split; [lia|]. split; [lia|].
        clear - F32 G0. split; [lia| Z.div_mod_to_equations; lia].
      - rewrite USP. pose proof (HHS HDeflateStep) as HH0. pose proof fsp_bound as FB0. clear - HH0 FB0. lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
    intros [go r2] s2 ΣJ2 ms3 (POST & GLJ2). pose proof (HRPOT r2) as RP2. (* [U7] *)
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0' & RC2 & ES2 & FC2 & DT2 & II2 & [j2 J2] & IT2 & DTS2)).
    cbn [snd fst] in *.
    destruct (frun_call _ _ s1 s2 m1 m2 [(FR + 688, FR + 688 + RT_RUN)] j2 fgb (repeat z8 16) (repeat z8 40)
                HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
    { constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]. }
    { exact J2. }
    assert (T802 : ftop80 (wz fd2) m2) by exact (ftop80_call _ _ m1 m2 AO2 XRUN T801).
    destruct (ftop_slots _ _ T802) as (T224 & T264 & T280 & T288).    pose proof (fretJ _ rrm ΣJ2 _ s2 m2 HB2 GLJ2 (kx - 2 * wL - rpot r + rpot r2) ltac:(fdst)) as EGJ2.
    assert (EBC2 : rw_cells psegs m2 (FR + 688 + 296) [C8 (wz (addr eb))]).
    { destruct FC2 as ((buf2 & EES2) & _). pose proof ES2 as ES2c. rewrite EES2 in ES2c. cbn [es_relA] in ES2c.
      destruct ES2c as (H2 & _ & EC & _).
      change [C8 (wz (addr eb)); C8 (wz H2); C8 (wz (H2 - rlen buf2))]
        with ([C8 (wz (addr eb))] ++ [C8 (wz H2); C8 (wz (H2 - rlen buf2))]) in EC.
      apply rwc_app in EC. destruct EC as [EC _]. exact EC. }
    rewrite ret_pc_even by (unfold lffb_ret_ds; first [reflexivity| lia]).
    cbv beta iota.
    destruct go; cbn [negb] in A0'; subst a0c.
    + (* returned 0: F18l (fb_f18l), the next read *)
      pose proof MC2 as (TOP2 & _ & PLC2 & SH2 & _).
      destruct (fplan_flags m2 (FR + 1072) pl PLC2) as [_ FL36].
      assert (KLT : km < 2 ^ 63) by lia.
      assert (KS : (km + 1) mod 2 ^ 64 = km + 1) by (apply Z.mod_small; lia).
      rewrite KS in KM1.
      destruct (fdstep_slot m2 (FR + 1072) pl (Z.to_nat (km + 1)) PLC2 POK) as (SLOT2 & (SIN2 & _ & _) & _).
      fold (dstep pl (Z.to_nat (km + 1))) in SLOT2, SIN2.
      rewrite Z2Nat.id in SLOT2 by lia.
      set (jj' := (km + 1) mod Z.of_nat (p_nd pl)) in *.
      assert (JJ' : 0 <= jj' < 8)
        by (unfold jj'; pose proof (Z.mod_pos_bound (km + 1) (Z.of_nat (p_nd pl)) ltac:(lia)); lia).
      pose proof fb_f18l_proof as F18L. unfold fb_f18l_stmt in F18L.
      eapply wsJ_evt.
      { apply (F18L (wz lffb_ret_ds) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (Qs + 8)) (wz (shad FR)) (wz (rlen bs + total)) (wz FK) (wz FR)
                 t3c t4c t5c t6c Fc fcc m2 FR fd1 (addr rb) km (Z.of_nat (p_nd pl))
                 (FR + 1072 + 48 + 24 * jj') (st_in (dstep pl (Z.to_nat (km + 1))))).
        - exact GEO1.
        - rewrite US1. exact T288.
        - rewrite US1. exact T264.
        - replace (FR + 1108) with (FR + 1072 + 36) by lia. exact FL36.
        - lia.
        - lia.
        - unfold jj'. lia.
        - exact (fslot_zsh m2 _ _ _ jj' SH2 JJ').
        - exact (fslot_in _ _ _ _ _ SLOT2).
        - lia. }
      intros ms4 ->.
      (* the registers as the next round's: k + 1 and the total, as the model keeps them *)
      rewrite KM1.
      assert (ET : rlen bs + total = (total + rlen bs) mod 2 ^ 64) by (rewrite Z.mod_small by lia; lia).
      rewrite ET.
      apply (IH fd1 fd2 rb eb r2 ((total + rlen bs) mod 2 ^ 64) (S dk) (FR + 1072 + 48 + 24 * jj')
               t0c t1c t2c a3c a4c a5c a6c a7c t3c t4c t5c t6c Fc fcc s2 m2 ΣJ2 (kx - 2 * wL - rpot r + rpot r2)).
      * unfold jj'. rewrite KM1. reflexivity.
      * split; [exact HB2|]. split; [exact MC2|]. split; [exact T802|]. split; [exact RC2|].
        split; [exists j2; exact J2|].
        split; [exact ES2|]. split; [exact FC2|]. split; [exact (II2 eq_refl)|].
        split; [lia|]. split; [lia|].
        split; [apply (wr_at_keeps_rA _ m1 m2 (addr rb) RT_PIECE_MAX (addr rb) (addr rb + RT_PIECE_MAX) KEEP2);
                  [left; reflexivity| lia| lia| exact RBW1]|].
        split; lia.
      * exact EGJ2.
      * lia.
      * lia.
      * exact IT2.
      * apply Z.mod_pos_bound; lia.
      * assert (TR1 : 0 <= total + rlen bs < 2 ^ 64) by (clear - TOTR RLB GOK; lia).
        rewrite (Z.mod_small _ _ TR1), Nat2Z.inj_succ. clear - DKT NZ RLB. lia.
      * rewrite Z.mod_small by lia. lia.
      * exact FRM2.
    + (* returned non-zero: F18e, then run_end(&r, 0) *)
      pose proof lffb_f18e_proof as F18E. unfold lffb_f18e_stmt in F18E.
      eapply wsJ_evt.
      { apply (F18E (wz lffb_ret_ds) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (Qs + 8)) (wz (shad FR)) (wz 9) (wz (addr rb)) (wz SHB) (wz (rlen bs + total)) (wz fd1) (wz FK)
                 (wz FR) t3c t4c t5c t6c Fc fcc m2 FR fd2 km 1);
          [exact GEO1| rewrite US1; exact T224| rewrite US1; exact T280| lia| lia]. }
      intros ms4 ->.
      apply feretJ. apply evt_done. cbv beta iota.
      eapply TO_END; [exact HB2| exact EGJ2| lia| exact MC2| exact RC2| exists j2; exact J2| exact EBC2| exact FRM2].
Qed.
End SmallJK.
End FileJK.
