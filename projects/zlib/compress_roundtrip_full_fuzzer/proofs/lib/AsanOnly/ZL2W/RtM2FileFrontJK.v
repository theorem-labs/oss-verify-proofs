(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2FileFrontJK — v6 (          , item JK-2,           ): the streaming-file mode at JM,
      BUDGET-INDEXED, SECOND HALF: RtM2FileFrontA's sections 7-11 (the v6 front: the name checks, bcmp, getcwd /
      errno, the path copy, the two opens and fstats, each failure an exit) at JM, and [m2_fileJK :
      RtM3DefsJK.m2_file_stmtJK].  Sections FileJK / SmallJK are declared again with RtM2FileJK's own text; each
      RtM2FileJK / RtM2FileA name used here is an abbreviation of that name at this section's arguments
      (                  , from the About tables             /          ).  Each call goes through
      GzCallJ.call_contractJ2(c)_eq on its K spec at the current floor; the floors: the front makes 12 calls
      before run_init (24 * wC + wP with the release, under FSITE's 25 * wC).  The bcmp site uses
      RtM2FileDefsJK.rta_memcmp_fspecJK (MEMCMPK).  The A text is carried by anchored edits
      (                  ), no literal retyped. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.RtM2KitA
  AsanOnly.ZL2W.RtM2KitA2 AsanOnly.ZL2W.RtM2KitA3 AsanOnly.ZL2W.UA_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_entry_plan Asan.ZL2W.UA_run_end Asan.ZL2W.UA_rt_piece
  AsanOnly.ZL2W.UA_rt_settings_decode AsanOnly.ZL2W.UA_rt_entry_plan Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2DefsA AsanOnly.ZL2W.RtM2MemDefsA AsanOnly.ZL2W.RtM2FsA
  AsanOnly.ZL2W.RtM3DefsA AsanOnly.ZL2W.RtM2FileHA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2FileDefs
  AsanOnly.ZL2W.RtM2FileDefsA AsanOnly.ZL2W.RtM2DStepFileDefsA AsanOnly.ZL2W.UA_rt_entry_file.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain Core.ZL2W.U_cells_conv
  Core.ZL2W.U_rt_entry_file.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.GzCallJ AsanOnly.ZL2W.RtEnvLawsJ
  AsanOnly.ZL2W.RtM2DefsJK AsanOnly.ZL2W.RtM2FileDefsJK AsanOnly.ZL2W.RtM2MemDefsJK AsanOnly.ZL2W.RtM2DStepFileDefsJK
  AsanOnly.ZL2W.RtM2FsEJK AsanOnly.ZL2W.RtM3DefsJK.
(* section 0's image-level helpers and law_own_unsha (top level in RtM2FileA); its section names are abbreviated *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.RtM2FileA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtEnvLawsJ2 AsanOnly.ZL2W.RtShome.
(* KFIX: the slot-only LA6 and the harness's caller-frame facts *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2FsFF AsanOnly.ZL2W.RtHarnCf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2FileJK
  AsanOnly.ZL2W.UA_rt_df0wA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageA.rta_psegs.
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
(** r12: the slot's runtime cells and the slot held (RtM2FsA); LF8 / LF9 carry and place them *)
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
Hypothesis LSOWN : RtM2FsFF.law_sha_own_ff env frame ffr.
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
Hypothesis JLAWS : forall k R, RtEnvLawsJ2.env_lawsJ2 RT addr env client ffr (glk k R).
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
(** v6 (          ): the file pass's new callees' costs (RtM2FileDefsJK         's FCalleesA6JK, RtM2DefsJK's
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

Local Notation JMs := (JM step nexit silent MR RT).
Local Notation envGk k R := (GzCallJ.envGJ RT (glk k R)).

Local Notation envGk_monoL := (RtM2FileJK.envGk_monoL (St:=St) (ptr:=ptr) (Cl:=Cl) RT glk glk_mono) (only parsing).

Local Notation wsJ_evt := (RtM2FileJK.wsJ_evt (St:=St) step nexit silent MR RT ARTM_ms MR_mat) (only parsing).

(** J: the callee contracts at K, and the two releases in evt form (RtM2FsEJK) *)
Hypothesis MALLOCK : RtM2DefsJK.rta_malloc_specJK step nexit silent MR RT e addr env frame cstk glk
  cost_rta_malloc_spec need_rta_malloc_spec ffr ffheld.
Hypothesis FREEK : RtM2DefsJK.rta_free_specJK step nexit silent MR RT e addr env frame cstk glk cost_rta_free_spec
  ffr ffheld.
Hypothesis MEMCHRK : RtM2FileDefsJK.rta_memchr_cspecJK step nexit silent MR RT addr env frame client fcstk glk
  cost_rta_memchr_cspec ffr ffheld.
Hypothesis MEMCPYK : RtM2FileDefsJK.rta_memcpy_cspecJK step nexit silent MR RT addr env frame client fcstk glk
  cost_rta_memcpy_cspec ffr ffheld.
Hypothesis OPENK : RtM2FileDefsJK.rta_open_specJK step nexit silent MR RT e addr env frame (fun _ => fcstk) glk
  cost_rta_open_spec.
Hypothesis READK : RtM2FileDefsJK.rta_read_specJK step nexit silent MR RT e addr env frame (fun _ => fcstk) glk
  cost_rta_read_spec.
Hypothesis CLOSEK : RtM2FileDefsJK.rta_close_specJK step nexit silent MR RT e addr env frame (fun _ => fcstk) glk
  cost_rta_close_spec.
Hypothesis RUNINITK : RtM2MemDefsJK.rta_run_init_specJK step nexit silent MR RT e z addr env frame client hstk rcore rown glk
  cost_rta_run_init_spec need_rta_run_init_spec chkm ffr ffheld.
Hypothesis SDONEK : RtM2MemDefsJK.rta_stream_done_specJK step nexit silent MR RT e z addr env frame client hstk rcore rown glk
  cost_rta_stream_done_spec ffr ffheld.
Hypothesis RUNENDK : RtM2MemDefsJK.rta_run_end_specJK step nexit silent MR RT e z env frame client hstk rcore rown glk
  cost_rta_run_end_spec ffr ffheld.
Hypothesis DSTEPFK : forall (fd : Z) (eb : ptr),
  RtM2DStepFileDefsJK.rta_deflate_step_file_specJK step nexit silent MR RT e z addr env frame client hstk rcore rown
    (fcmpA z addr fd eb) [(eb, RT_PIECE_MAX)] glk
    (need_rta_deflate_step_file_spec fd eb) ffr ffheld rpot rpb rps nmd. (* [U7] f4r1 *)
Hypothesis FSFREEK : RtM2FsEJK.rta_fsfree_specJKe RT env frame ffr fsstk ffrel ffcells ffheld glk cost_rta_fsfree_spec.
Hypothesis SHCLRK : RtM2FsEJK.rta_shclr_specJKe RT env frame client fsstk glk cost_rta_shclr_spec.
(** an owned byte is not its own shadow byte (F4's NUL store; an instance obligation) *)
Hypothesis LOU : law_own_unsha addr env.
Hypothesis LA7 : law_sha_own_apart addr env client.
(** v6 (          ): the file pass's new callees at K (RtM2FileDefsJK         's FCalleesA6JK, RtM2DefsJK's memcmp),
    the errno cell, the two literals (RtM2FileA's FSTAT / MEMCMP / EA / GETCWD / ERRNO / EA_OK / LLIT at K) *)
Hypothesis FSTATK : RtM2FileDefsJK.rta_fstat_specJK step nexit silent MR RT e addr env frame client (fun _ => fcstk) glk
  cost_rta_fstat_spec ffr ffheld.
(*            (                ): the file mode's memcmp K spec (the caller's name against a .rodata literal) *)
Hypothesis MEMCMPK : RtM2FileDefsJK.rta_memcmp_fspecJK step nexit silent MR RT addr env frame client cstk glk
  cost_rta_memcmp_spec ffr ffheld lffa_sys lffa_proc.
Variable EA : Z.
Hypothesis GETCWDK : RtM2FileDefsJK.rta_getcwd_specJK step nexit silent MR RT e addr env frame client (fun _ => fcstk)
  glk cost_rta_getcwd_spec ffr ffheld EA. (*            (    F2): + ffr ffheld *)
Hypothesis ERRNOK : RtM2FileDefsJK.rta_errno_specJK step nexit silent MR RT addr env frame (fun _ => fcstk) glk
  cost_rta_errno_spec EA.
(** the errno cell: a nonzero, 4-aligned int (the UBSan twin's EA_OK, with its range) *)
Hypothesis EA_OK : 0 < EA /\ EA mod 4 = 0 /\ EA + 4 <= 2 ^ 64.
(** an instance obligation (         , v6): the two .rodata literals bcmp compares the name with are addressable at
    every state env describes *)
Hypothesis LLIT : forall c s m O sp tp lo, env c s m O sp tp lo -> acc psegs m lffa_sys 3 /\ acc psegs m lffa_proc 4.


Section SmallJK.
Variables (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo S1 FR FK P N : Z) (pl : rt_plan)
  (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (jA jg : list byte)
  (x64 : word) (fuelB : nat) (kb rrm wC wL wP : Z). (* [U7] wL, [U7 r3] wP *)
Hypothesis HE0 : env c s00 m00 [] sp0 tp lo.
Hypothesis HSPB : bv_unsigned sp0 < 2 ^ 62.
Hypothesis HLO0 : 0 <= lo.
Hypothesis HLOSP : lo + 4320 <= bv_unsigned sp0.
Hypothesis HCS : forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp0 - 1792.
Hypothesis HHS : forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp0 - 1792.
Hypothesis HFC : 0 <= fcstk /\ lo + fcstk <= bv_unsigned sp0 - 1792.
Hypothesis HFS : 0 <= fsstk /\ lo + fsstk <= bv_unsigned sp0 - 1792.
Hypothesis HS1 : S1 = Z.land (bv_unsigned sp0 - 192) (-32).
Hypothesis HLOS : lo <= S1 - 4096.
Hypothesis HGEO : m3a_geo S1 FR.
(* r12 (G7): the fake frame and its shadow apart, either order *)
Hypothesis HFK : (FK = 0 /\ FR = S1 - 1568)
  \/ (FK = FR /\ 0 < FR /\ FR + 1568 <= lo /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR)).
(** r3: the harness frame is a fake-stack frame (the final theorem derives it from LFREL) *)
Hypothesis HFAKE : FK <> 0.
(** KFIX F1: the saved entry ra / s0 are the driver call's; the entry sp is 16-aligned *)
Hypothesis HENT : RtHarnCf.harn_ent_ok rax s0x sp0.
Hypothesis HAL0 : bv_unsigned sp0 mod 16 = 0.
Local Notation own_ffJ := (RtM2FileJK.own_ffJ (St:=St) (Cl:=Cl) ffr EA c sp0 lo S1 FR FK HFK HFAKE) (only parsing).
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
Local Notation FWRC := (RtM2FileJK.FWRC (ptr:=ptr) cost_rta_read_spec EA EA_OK sp0 lo S1 FR FK P N rest wC wL HLOSP HLOS HFK HFAKE HP HN HPN HLEN HZL FWR) (only parsing).
Local Notation FWDL := (RtM2FileJK.FWDL rpb rps HRPB EA EA_OK sp0 lo S1 FR FK P N rest wL HLOSP HLOS HFK HFAKE HP HN HPN HLEN FWDS) (only parsing).
Hypothesis FNM0 : forall n, need_rta_malloc_spec [] n <= hneed.
Hypothesis FNM1 : forall r n, Z.of_nat (length (rown r)) + need_rta_malloc_spec (rown r) n <= hneed.
Hypothesis FNM2 : forall r p k n, 1 + Z.of_nat (length (rown r)) + need_rta_malloc_spec ((p, k) :: rown r) n <= hneed.
Hypothesis FNRI : forall R PL, need_rta_run_init_spec [] pl R PL <= hneed.
Hypothesis FNDS : forall fd eb Ob fuel' r R PL Q p fl room pb kb, (fuel' <= fuelB)%nat ->
  2 + Z.of_nat (length (rown r)) + need_rta_deflate_step_file_spec fd eb Ob pl fuel' r R PL Q p fl room pb kb <= hneed.
Hypothesis HRMX : rrm + hneed <= RT_iface.LIVE_MAX.

(** a callee's cost at its site is at most wC (FSITE's bounds); the floor arithmetic, then lia *)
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

(** RtM2FileA's section names at this section's arguments (its kit, cells and top, USED) *)
Local Notation fsp := (RtM2FileA.fsp S1 FR FK) (only parsing).
Local Notation fgeo := (RtM2FileA.fgeo EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN) (only parsing).
Local Notation fkept := (RtM2FileA.fkept S1 FR FK P N) (only parsing).
Local Notation fhb := (RtM2FileA.fhb (St:=St) (ptr:=ptr) (Cl:=Cl) env frame client ffr ffcells ffheld c s00 m00 sp0 tp lo S1 FR FK P N) (only parsing).
Local Notation ff_up := (RtM2FileA.ff_up (St:=St) (ptr:=ptr) (Cl:=Cl) addr env frame client ffcells LAWS EA c sp0 FR FK N rest HLEN) (only parsing).
Local Notation ff_held := (RtM2FileA.ff_held (St:=St) (ptr:=ptr) (Cl:=Cl) env frame client ffr ffcells ffheld LF8 LF9 c sp0 tp lo S1 FR FK P N) (only parsing).
Local Notation fesp := (RtM2FileA.fesp (St:=St) (ptr:=ptr) (Cl:=Cl) addr env frame client ffr ffcells ffheld LAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN) (only parsing).
Local Notation fcl_at := (RtM2FileA.fcl_at (St:=St) (ptr:=ptr) (Cl:=Cl) env frame client ffr ffcells ffheld L_cown LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN) (only parsing).
Local Notation ffree_fr := (RtM2FileA.ffree_fr (St:=St) (ptr:=ptr) (Cl:=Cl) addr env frame client ffr ffcells ffheld LAWS L_cown LSA LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN) (only parsing).
Local Notation fin_fr := (RtM2FileA.fin_fr (St:=St) (ptr:=ptr) (Cl:=Cl) addr env frame client ffr ffcells ffheld LAWS L_cmono L_cown LSA LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN) (only parsing).
Local Notation fcall_sh := (RtM2FileA.fcall_sh (St:=St) (ptr:=ptr) (Cl:=Cl) addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN) (only parsing).
Local Notation fsv := (RtM2FileA.fsv rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) (only parsing).
Local Notation ftop := (RtM2FileA.ftop sp0 S1 FR P N rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64) (only parsing).
Local Notation ftop_size := (RtM2FileA.ftop_size EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN) (only parsing).
Local Notation ftop_rd := (RtM2FileA.ftop_rd EA sp0 S1 FR P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HLEN) (only parsing).
Local Notation fsp0_utop := (RtM2FileA.fsp0_utop EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN) (only parsing).
Local Notation fzfree_end := (RtM2FileA.fzfree_end (St:=St) (ptr:=ptr) (Cl:=Cl) addr env frame client ffr ffcells LF9 LAWS LSFREE EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HZ0) (only parsing).
Local Notation frel_step := (RtM2FileA.frel_step (St:=St) (ptr:=ptr) (Cl:=Cl) addr env frame client ffr ffcells ffheld LF9 LAWS CLAWS L_cmono L_cown LFC LSF LSFREE EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN) (only parsing).
Local Notation fw14_cells := (RtM2FileA.fw14_cells EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN) (only parsing).
Local Notation fblk_wmono := (RtM2FileA.fblk_wmono EA N rest HLEN) (only parsing).
Local Notation fcells := (RtM2FileA.fcells sp0 S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64) (only parsing).
Local Notation frsha := (RtM2FileA.frsha EA EA_OK sp0 lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN) (only parsing).
Local Notation fsh_piece := (RtM2FileA.fsh_piece sp0 S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64) (only parsing).
Local Notation fcells_ao := (RtM2FileA.fcells_ao EA EA_OK sp0 lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN) (only parsing).
Local Notation frun_call := (RtM2FileA.frun_call (St:=St) (ptr:=ptr) (Cl:=Cl) addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN) (only parsing).
Local Notation fleaf_call := (RtM2FileA.fleaf_call (St:=St) (ptr:=ptr) (Cl:=Cl) addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN) (only parsing).
Local Notation fgeom := (RtM2FileA.fgeom EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN) (only parsing).
Local Notation fFKu := (RtM2FileA.fFKu EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN) (only parsing).
Local Notation hfA := (RtM2FileA.hfA (St:=St) (ptr:=ptr) (Cl:=Cl) z addr env frame client ffr ffcells ffheld rcore rown c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64) (only parsing).
Local Notation fcarry0 := (RtM2FileA.fcarry0 EA EA_OK lo S1 FR FK P N rest HLOS HN HPN HLEN) (only parsing).
Local Notation fslot_in := (RtM2FileA.fslot_in) (only parsing).
Local Notation fes_carry := (RtM2FileA.fes_carry (ptr:=ptr) addr EA EA_OK lo S1 FR FK P N rest HLOS HN HPN HLEN) (only parsing).
Local Notation fslot_zsh := (RtM2FileA.fslot_zsh EA EA_OK sp0 lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN) (only parsing).
Local Notation mfile_runA := (RtM2FileA.mfile_runA (St:=St) (ptr:=ptr) e z pl) (only parsing).
Local Notation fown_apart := (RtM2FileA.fown_apart (St:=St) (ptr:=ptr) (Cl:=Cl) addr env frame client ffr ffcells ffheld LAWS L_cown LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN) (only parsing).

(** ** 1. The J kit: the fake arm (KFIX), the harness write on the slot-only LA6, the JM glue, the invariant
    beside env, the v6 frame record; RtM2FileA's kit is used through the abbreviations above *)


(** RtM2FileJK's and RtM2FileA's names at this section's arguments *)
Local Notation fbindJ' := (RtM2FileJK.fbindJ' (St:=St) step nexit silent MR RT) (only parsing).
Local Notation febindJ := (RtM2FileJK.febindJ (St:=St) (ptr:=ptr) step nexit silent MR RT e MON) (only parsing).
Local Notation feretJ := (RtM2FileJK.feretJ (St:=St) (ptr:=ptr) step nexit silent MR RT e MON ARTM_ms MR_mat) (only parsing).
Local Notation fespJ := (RtM2FileJK.fespJ (St:=St) (ptr:=ptr) (Cl:=Cl) RT addr env frame client ffr ffcells ffheld LAWS glk JLAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HP HN HPN HLEN) (only parsing).
Local Notation fexit_wJ := (RtM2FileJK.fexit_wJ (St:=St) (ptr:=ptr) (Cl:=Cl) RT addr env frame client fsstk ffr ffrel ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF glk JLAWS glk_mono cost_rta_fsfree_spec cost_rta_shclr_spec FSFREEK SHCLRK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 kb rrm wC HE0 HSPB HLO0 HLOSP HFS HS1 HLOS HGEO HFK HFAKE HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0 HKB FWFF FWSH) (only parsing).
Local Notation frelJ := (RtM2FileJK.frelJ (St:=St) (ptr:=ptr) (Cl:=Cl) RT addr env frame client fsstk ffr ffrel ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LFC LSF LSFREE LFF glk JLAWS glk_mono cost_rta_fsfree_spec cost_rta_shclr_spec FSFREEK SHCLRK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 kb rrm wC HE0 HSPB HLOSP HFS HS1 HLOS HGEO HFK HFAKE HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0 HKB FWFF FWSH) (only parsing).
Local Notation fretJ := (RtM2FileJK.fretJ (St:=St) (ptr:=ptr) (Cl:=Cl) RT addr env frame client ffr ffcells ffheld LAWS glk JLAWS glk_mono EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HP HN HPN HLEN) (only parsing).
Local Notation fs_heldK := (RtM2FileJK.fs_heldK (St:=St) (ptr:=ptr) (Cl:=Cl) env frame client ffr ffcells ffheld c s00 m00 sp0 tp lo S1 FR FK P N HFAKE) (only parsing).
Local Notation ftop_fr16 := (RtM2FileJK.ftop_fr16 EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN) (only parsing).
Local Notation fttJ := (RtM2FileJK.fttJ (St:=St) step nexit silent MR RT) (only parsing).
Local Notation fwrite := (RtM2FileJK.fwrite (St:=St) (ptr:=ptr) (Cl:=Cl) addr env frame client ffr ffcells ffheld LF8 LF9 LAWS L_cmono L_cown LSA LSOWN LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HSHL HP HN HPN HLEN HDIN) (only parsing).
Local Notation fwriteJ := (RtM2FileJK.fwriteJ (St:=St) (ptr:=ptr) (Cl:=Cl) RT addr env frame client ffr ffcells ffheld LAWS LFC glk JLAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HP HN HPN HLEN HDIN) (only parsing).
Local Notation fxmallocJ := (RtM2FileJK.fxmallocJ (St:=St) (ptr:=ptr) step nexit silent MR RT e MON ARTM_ms MR_mat) (only parsing).
Local Notation mf_runAJ := (RtM2FileJK.mf_runAJ (St:=St) (ptr:=ptr) (Cl:=Cl) step nexit silent MR RT e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF LSO RCX RCE ROE RCC glk JLAWS ARTM_ms MR_mat glk_mono cost_rta_malloc_spec need_rta_malloc_spec cost_rta_free_spec cost_rta_read_spec cost_rta_close_spec cost_rta_run_init_spec need_rta_run_init_spec cost_rta_stream_done_spec cost_rta_run_end_spec need_rta_deflate_step_file_spec cost_rta_fsfree_spec cost_rta_shclr_spec chkm hneed rpot rpb rps nmd rpmax HRPOT HRPM HRPB HNMD CHKM_R MALLOCK FREEK READK CLOSEK RUNINITK SDONEK RUNENDK DSTEPFK FSFREEK SHCLRK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 fuelB kb rrm wC wL HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HFAKE HENT HAL0 HSHF HSHL HP HN HPN HLEN HDIN HPOK HREL HZ0 HKB HZC HZL FWM FWF FWR FWCL FWI FWSD FWE FWDS FWFF FWSH FNM1 FNM2 FNRI FNDS HRMX) (only parsing).
Local Notation f_arm := (RtM2FileA.f_arm (St:=St) (Cl:=Cl) ffr c S1 FR FK P N) (only parsing).
Local Notation fcall_fr := (RtM2FileA.fcall_fr (St:=St) (ptr:=ptr) (Cl:=Cl) addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN) (only parsing).
Local Notation fshad_add := (RtM2FileA.fshad_add FR) (only parsing).
Local Notation ws_plan_ao' := (RtM2FileA.ws_plan_ao' EA EA_OK lo S1 FR FK P N pl rest HLOS HN HPN HLEN) (only parsing).
Local Ltac fxw := first [ eassumption | lia | (repeat constructor; cbn [fst snd]; lia) ].

(** ** 7. [JK] The front (v6), back half: the second fstat (F13e / F13n / F13r), the closes (ext_F13c, F26) *)
(** the input's bytes miss the frame's first 195 shadow bytes (LA5: the shadow of a client byte is no client byte) *)
Lemma fin_frsh : forall O s m, fhb O s m -> N = 0 \/ P + N <= shad FR \/ shad FR + 195 <= P.
Proof.
  intros O s m HB. pose proof HB as (_ & _ & _ & CL & _).
  pose proof fgeo as (SPR & SB & _ & F32 & G0 & GS & GL & GU & _ & ARMG & USP).
  pose proof (fesp O s m HB) as ES.
  assert (CI : client c s (wz fsp) P N) by (eapply L_cmono; [exact CL| rewrite USP; lia]).
  pose proof (fcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)) as CW.
  destruct (Z.eq_dec N 0) as [N0|N0]; [left; exact N0| right].
  destruct (sha_apart_iv env client c s m O (wz fsp) tp lo FR 1560 P N LSA ES CW CI ltac:(lia) ltac:(lia)) as [H|H];
    [right| left; exact H].
  replace (FR + 1560 - 1) with (FR + 8 * 194 + 7) in H by lia.
  assert (E7 : shad (FR + 8 * 194 + 7) = shad FR + 194) by (unfold shad; Z.div_mod_to_equations; lia). lia.
Qed.

(** a frame cell across a call whose footprint [X] misses it *)
Lemma fcarryX : forall X (m m' : mem) A cs, agree_outK X fkept m m' -> rw_cells psegs m A cs ->
  FR <= A -> A + Z.of_nat (cells_size cs) <= FR + 1560 -> disjoint_from X A (Z.of_nat (cells_size cs)) ->
  rw_cells psegs m' A cs.
Proof using EA_OK HDIN HFAKE HFK HLEN HLOS HLOSP HN HP HPN.
  intros X m m' A cs AO H H1 H2 D. eapply ao_carryK; [exact AO| exact H| | exact D].
  intros x Hx. unfold fkept. right; left. lia.
Qed.

(** a cell of the frame's first 195 shadow bytes across a call whose footprint [X] misses it *)
Lemma fcarry_sh : forall X (m m' : mem) A cs, agree_outK X fkept m m' -> rw_cells psegs m A cs ->
  shad FR <= A -> A + Z.of_nat (cells_size cs) <= shad FR + 195 -> disjoint_from X A (Z.of_nat (cells_size cs)) ->
  rw_cells psegs m' A cs.
Proof using EA_OK HFAKE HFK HLEN HLOS HLOSP HN HP HPN.
  intros X m m' A cs AO H H1 H2 D. eapply ao_carryK; [exact AO| exact H| | exact D].
  intros x Hx. unfold fkept. right; right; left. lia.
Qed.

(** a call whose footprint is one block [A, A + n) of the frame below the run (getcwd's buffer, the struct stat),
    the block written in its post *)
Lemma fblk_call : forall O O' s s' m m' A n cs jr,
  fhb O s m -> fcells m jr -> frame c s s' m m' (wz fsp) [(A, A + n)] -> env c s' m' O' (wz fsp) tp lo ->
  FR + 8 <= A -> A + n <= FR + 688 -> 0 <= n -> rw_cells psegs m' A cs -> Z.of_nat (cells_size cs) = n ->
  fhb O' s' m' /\ fcells m' jr /\ agree_outK [(A, A + n)] fkept m m'.
Proof.
  intros O O' s s' m m' A n cs jr HB MC F E' H1 H2 H0 J JS.
  assert (HXa : Forall (fun iv => A <= fst iv /\ snd iv <= A + n) [(A, A + n)])
    by (constructor; [cbn [fst snd]; lia| constructor]).
  assert (HX1 : Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) [(A, A + n)])
    by (constructor; [cbn [fst snd]; lia| constructor]).
  assert (HX2 : Forall (fun iv => FR + 8 <= fst iv /\ snd iv <= FR + 1072) [(A, A + n)])
    by (constructor; [cbn [fst snd]; lia| constructor]).
  destruct (fcall_fr O O' s s' m m' [(A, A + n)] HB F E' HX1) as [HB' AO].
  - intros a Ha HO. apply (ws_rwc_rw m' A cs J). rewrite JS.
    destruct (Z_lt_le_dec a A) as [L|L];
      [exfalso; apply HO; apply (ws_out_iv [(A, A + n)] A (A + n)); [exact HXa| lia]|].
    destruct (Z_lt_le_dec a (A + n)) as [L'|L']; [lia|].
    exfalso; apply HO; apply (ws_out_iv [(A, A + n)] A (A + n)); [exact HXa| lia].
  - split; [exact HB'|]. split; [exact (fcells_ao [(A, A + n)] m m' jr AO MC HX2)| exact AO].
Qed.

(** F13r's clear of the run's 40 shadow bytes, as fcells' run piece *)
Lemma fcells_clear_run : forall (m m' : mem) jr, fcells m jr ->
  rw_cells psegs m' (shad FR + 86) [CB 40 (repeat z8 40)] -> munch [(shad FR + 86, shad FR + 126)] m m' ->
  wmono psegs m m' -> agree_outK ([(shad FR + 86, shad FR + 126)] ++ []) fkept m m' ->
  (P + N <= shad FR + 86 \/ shad FR + 126 <= P) -> fcells m' (repeat z8 40).
Proof.
  intros m m' jr (TOP & (x0 & HD) & PLC & (j195 & SA) & SB & SC & SD & DAT) N40 MU WM AO DSH.
  pose proof fgeo as (SPR & SBd & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR)
    by (destruct ARMG as [(_ & _ & LF)|(_ & _ & LF & _ & H)]; [left; lia| exact H]).
  assert (DJ : forall A n, (A + n <= shad FR + 86 \/ shad FR + 126 <= A) ->
                 disjoint_from ([(shad FR + 86, shad FR + 126)] ++ []) A n)
    by (intros A n H; cbn [app disjoint_from]; split; [lia| exact I]).
  split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - unfold RtM2FileA.ftop in *. eapply ao_carryK; [exact AO| exact TOP| |]; rewrite ftop_size.
    + intros x Hx. unfold fkept. left. lia.
    + apply DJ. lia.
  - exists x0. eapply ao_carryK; [exact AO| exact HD| |]; cbn [cells_size csize].
    + intros x Hx. unfold fkept. right; left. lia.
    + apply DJ. lia.
  - eapply ws_plan_ao'; [exact AO| | exact PLC]. apply DJ. lia.
  - exact (fblk_wmono m m' (shad FR) 195 j195 SA WM).
  - intros K0. destruct (SB K0) as [j J]. exact (fblk_wmono m m' (shad FR) 196 j J WM).
  - eapply rw_cells_transport; [exact SC| exact MU| exact WM|]. cbn [cells_size csize disjoint_from]. lia.
  - exact N40.
  - eapply ws_ao_ro; [exact AO| exact DAT| |]; rewrite lfa_c1_size; replace (Z.of_nat (length rest)) with N by lia.
    + intros x Hx. unfold fkept. right; right; right; right. lia.
    + apply DJ. exact DSH.
Qed.

(** the closes after a failed second fstat: close(FD0) (its call), ext_F13c, close(FD1), F26 (the struct stat's and
    the plan's shadow poisoned), the release, the return *)
Lemma mf_close12J : forall (fd1 fd2 : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s8 s9 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) jr (Σ : RT_iface.rts RT) (kx : Z),
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + 3 * wC <= kx ->
  fcells m jr -> frm0 fc -> 3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 ->
  JMs (e_bind e (e_close e fd1) (fun _ => e_close e fd2)) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_cx2) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd1) a1 a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz FK) s5 (wz fd1) (wz fd2) s8 s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz lffa_close) fc None m (seg_rom psegs)).
Proof.
  intros fd1 fd2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s8 s9 s10 t3 t4 t5 t6 Fr fc s m jr Σ kx HB EGJ0 KX MC FRM HF1 HF2.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as GM.
  rewrite <- fpc_close.
  apply febindJ. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (CLOSEK kx rrm [] fd1 ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - split; [reflexivity| lia].
    - rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & _).
  cbv beta in ENV1.
  destruct (fleaf_call _ [] s s1 m m1 jr HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  rewrite ret_pc_even by (unfold lffa_ret_cx2; first [lia| reflexivity]).
  (* ext_F13c: on to close(FD1) *)
  pose proof lffa_ext_f13c_proof as F13C. unfold lffa_ext_f13c_stmt in F13C.
  eapply wsJ_evt.
  { apply (F13C (wz lffa_ret_cx2) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             s2 (wz (shad FR)) (wz FK) s5 (wz fd1) s8 s9 s10 (wz FR) t3b t4b t5b t6b Fb fcb m1 fd2). }
  intros ms2 ->.
  rewrite <- fpc_close.
  eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (CLOSEK (kx - 1 * wC) rrm [] fd2 ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s1 m1 HB1).
    - split; [reflexivity| lia].
    - rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ΣJ2 ms3 (POST & GLJ2).
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  cbv beta in ENV2.
  destruct (fleaf_call _ [] s1 s2' m1 m2 jr HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
  pose proof (fretJ _ rrm ΣJ2 _ s2' m2 HB2 GLJ2 (kx - 2 * wC) ltac:(fcost2)) as EGJ2.
  rewrite ret_pc_even by (unfold lffa_ret_cl; first [lia| reflexivity]).
  (* F26: the exit *)
  destruct (fsh_piece m2 _ 66 16 MC2 ltac:(lia)) as [jk3 J66].
  pose proof MC2 as (_ & (x0 & HD2) & _ & _ & _ & J134 & _).
  pose proof LAWS as (L_mi & _).
  pose proof HB2 as (E2 & _).
  pose proof lffa_f26_proof as F26. unfold lffa_f26_stmt in F26.
  eapply evt_cut.
  { apply (F26 (wz lffa_ret_cl) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
             s2 s5 (wz fd1) (wz fd2) s8 s9 s10 (wz FK) t3c t4c t5c t6c x0 (repeat z8 54) jk3 Fc fcc m2 FR);
      [exact GM| exact J66| exact J134| exact HD2| exact (L_mi _ _ _ _ _ _ _ E2)]. }
  intros ms' (m' & -> & _ & _ & _ & MU & WM & MI').
  rewrite fFKu.
  eapply (fexit_wJ s2' m2 m' ΣJ2 (kx - 2 * wC) jr [(shad FR + 66, shad FR + 82); (shad FR + 134, shad FR + 188)]); fxw.
Qed.

(** the second fstat, from its call: F13e / F13n (close both, exit) or F13r (the run's shadow cleared, run_init) *)
Lemma mf_stat2J : forall (fuel : nat) (fd1 fd2 : Z) (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s9 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) jr (Σ : RT_iface.rts RT) (kx : Z),
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + rpmax + nmd + 2 * Z.of_nat fuel * wL + 14 * wC <= kx -> (fuel <= fuelB)%nat ->
  fcells m jr -> (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) ->
  (exists j : list byte, rw_cells psegs m (FR + 528) [CB 128 j]) ->
  rw_cells psegs m (shad FR + 66) [CB 16 (repeat z8 16)] ->
  frm0 fc -> 1 <= N -> 3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 ->
  JMs (e_bind e (e_fstat e fd2) (fun st2 =>
                 if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2) else mfile_runA fuel fd1 fd2)) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_s2) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd2) (wz (FR + 528)) a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) (wz (FR + 528)) s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz lffa_fstat) fc None m (seg_rom psegs)).
Proof.
  intros fuel fd1 fd2 t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s9 s10 t3 t4 t5 t6 Fr fc s m jr Σ kx HB EGJ0 KX HFU MC [jr0 JR0] [jst JST] Z16
    FRM N1 HF1 HF2.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as GM.
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR)
    by (destruct ARMG as [(_ & _ & LF)|(_ & _ & LF & _ & H)]; [left; lia| exact H]).
  pose proof LAWS as (L_mi & _).
  assert (ZS : zshR psegs m (FR + 528) 16).
  { unfold zshR. replace (shad (FR + 528)) with (shad FR + 66) by (replace (FR + 528) with (FR + 8 * 66) by lia;
      rewrite fshad_add; lia).
    destruct Z16 as [[_ Hb] _]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. exact Hb. }
  assert (ACC : acc psegs m (FR + 528) 128).
  { pose proof (acc_zero_run psegs m (FR + 528) 16 ltac:(Z.div_mod_to_equations; lia) ltac:(lia) ZS) as H.
    exact H. }
  rewrite <- fpc_fstat.
  apply febindJ. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (FSTATK kx rrm [] fd2 (FR + 528) ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [Z.div_mod_to_equations; lia|]. split; [exists jst; exact JST|].
      split; [exact (fcl_at _ s m HB (FR + 528) 128 ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [exact (fs_heldK _ _ _ HB)| exact ACC].
    - rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros st2 s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (j1 & j2 & MODE & STC & MRx & A0R & RTx)).
  cbv beta in ENV1.
  destruct (fblk_call _ [] s s1 m m1 (FR + 528) 128 _ jr HB MC FRAME1 ENV1 ltac:(lia) ltac:(lia) ltac:(lia) STC
              ltac:(cbn [cells_size csize]; lia)) as (HB1 & MC1 & AO1).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  assert (JR1 : rw_cells psegs m1 (FR + 688) [CB 320 jr0]).
  { apply (fcarryX _ m m1 _ _ AO1 JR0); cbn [cells_size csize]; [lia| lia|].
    cbn [disjoint_from]. split; [lia| exact I]. }
  pose proof (ftop_rd m1 (proj1 MC1)) as (R8 & _ & _ & _ & R56).
  assert (MD : ro_cells psegs m1 (FR + 544) [C4 (wz MODE)]).
  { change [CB 16 j1; C4 (wz MODE); CB 108 j2] with ([CB 16 j1] ++ [C4 (wz MODE)] ++ [CB 108 j2]) in STC.
    apply rwc_app in STC. destruct STC as [_ STC]. apply rwc_app in STC. destruct STC as [STC _].
    cbn [cells_size csize] in STC. eapply roc_eq; [exact (proj1 STC)| lia]. }
  rewrite ret_pc_even by (unfold lffa_ret_s2; first [lia| reflexivity]).
  destruct st2; cbn [negb].
  - (* a regular file: F13r, the run's shadow cleared, on to run_init *)
    destruct (proj1 RTx eq_refl) as [A00 ISR]. subst a0b.
    assert (ISR' : lffa_isreg MODE = true) by (unfold lffa_isreg; exact ISR).
    pose proof MC1 as (_ & _ & _ & _ & _ & _ & SD1 & _).
    pose proof lffa_f13r_proof as F13R. unfold lffa_f13r_stmt in F13R.
    eapply wsJ_evt.
    { apply (F13R (wz lffa_ret_s2) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               s2 (wz FK) (wz SHB) (wz fd1) (wz fd2) s9 s10 (wz FR) t3b t4b t5b t6b jr Fb fcb m1 FR MODE).
      - exact GM.
      - exact MD.
      - exact MRx.
      - exact ISR'.
      - rewrite US1. exact R8.
      - rewrite US1. exact R56.
      - exact SD1.
      - exact (L_mi _ _ _ _ _ _ _ (proj1 HB1)). }
    intros ms2 (m2 & -> & N40 & _ & MU2 & WM2 & MI2).
    change (lffa_z 40) with (repeat z8 40) in N40.
    pose proof (fwriteJ (kx - 1 * wC) rrm ΣJ1 [] s1 m1 m2 [(shad FR + 86, shad FR + 126)] [] HB1 EGJ1
                  ltac:(rewrite app_nil_r; exact MU2) WM2 MI2 ltac:(constructor; [cbn [fst snd]; lia| constructor])
                  ltac:(constructor)) as EGJ1w.
    destruct (fwrite [] s1 m1 m2 [(shad FR + 86, shad FR + 126)] [] HB1) as [HB2 AO2].
    { rewrite app_nil_r. exact MU2. }
    { exact WM2. }
    { exact MI2. }
    { constructor; [cbn [fst snd]; lia| constructor]. }
    { constructor. }
    assert (DSH : P + N <= shad FR + 86 \/ shad FR + 126 <= P).
    { destruct (fin_frsh _ s1 m1 HB1) as [N0|[H|H]]; [lia| left; lia| right; lia]. }
    pose proof (fcells_clear_run m1 m2 _ MC1 N40 MU2 WM2 AO2 DSH) as MC2.
    assert (JR2 : exists j : list byte, rw_cells psegs m2 (FR + 688) [CB 320 j]).
    { exists jr0. eapply rw_cells_transport; [exact JR1| exact MU2| exact WM2|].
      cbn [cells_size csize disjoint_from]. lia. }
    exact (mf_runAJ fuel fd1 fd2 t0b t1b t2b a2b a3b a4b a5b a6b a7b (wz (FR + 528)) s9 s10 t3b t4b t5b t6b Fb fcb s1 m2 ΣJ1 (kx - 1 * wC) HB2 EGJ1w ltac:(lia) HFU MC2 JR2 FRM1 HF1 HF2).
  - (* not a regular file, or fstat failed: F13n / F13e, then the closes *)
    destruct A0R as [A00|A0M]; subst a0b.
    + assert (NR : lffa_isreg MODE = false).
      { case_eq (lffa_isreg MODE); intro E; [|reflexivity]. exfalso. unfold lffa_isreg in E.
        assert (H : false = true) by (apply RTx; split; [reflexivity| exact E]). discriminate H. }
      pose proof lffa_f13n_proof as F13N. unfold lffa_f13n_stmt in F13N.
      eapply wsJ_evt.
      { apply (F13N (wz lffa_ret_s2) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
                 s2 (wz (shad FR)) (wz FK) (wz SHB) (wz fd2) s9 s10 (wz FR) t3b t4b t5b t6b Fb fcb m1 FR fd1 MODE);
          [exact GM| exact MD| exact MRx| exact NR]. }
      intros ms2 (a1' & ->).
      eapply mf_close12J with (kx := kx - 1 * wC); [exact HB1| exact EGJ1| lia| exact MC1| exact FRM1| lia| lia].
    + pose proof lffa_f13e_proof as F13E. unfold lffa_f13e_stmt in F13E.
      eapply wsJ_evt.
      { apply (F13E (wz lffa_ret_s2) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
                 s2 (wz (shad FR)) (wz FK) (wz SHB) (wz fd2) (wz (FR + 528)) s9 s10 (wz FR) t3b t4b t5b t6b
                 Fb fcb m1 fd1 (-1)); [lia| lia]. }
      intros ms2 ->.
      eapply mf_close12J with (kx := kx - 1 * wC); [exact HB1| exact EGJ1| lia| exact MC1| exact FRM1| lia| lia].
Qed.

(** ** 8. [JK] The front (v6), middle: the first open's return (F8f / F8c), the first fstat (F9e / F9n / F9o), the second
    open (F11, F12x / F12f), each failure a close / free and an exit (F10, F10r, ext_F10q, F26) *)

(** a write to the frame's shadow bytes below the run's (getcwd's byte, the struct stat's 16) keeps the cells *)
Lemma fcells_shw : forall (m m' : mem) jr Wsh, fcells m jr -> munch Wsh m m' -> wmono psegs m m' ->
  agree_outK (Wsh ++ []) fkept m m' -> Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 86) Wsh ->
  (P + N <= shad FR \/ shad FR + 86 <= P) -> fcells m' jr.
Proof.
  intros m m' jr Wsh (TOP & (x0 & HD) & PLC & (j195 & SA) & SB & SC & SD & DAT) MU WM AO HW DSH.
  pose proof fgeo as (SPR & SBd & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR)
    by (destruct ARMG as [(_ & _ & LF)|(_ & _ & LF & _ & H)]; [left; lia| exact H]).
  assert (DJ0 : forall A n, (A + n <= shad FR \/ shad FR + 86 <= A) -> disjoint_from Wsh A n)
    by (intros A n H; apply (ws_dj Wsh (shad FR) (shad FR + 86)); [exact HW| lia]).
  assert (DJ : forall A n, (A + n <= shad FR \/ shad FR + 86 <= A) -> disjoint_from (Wsh ++ []) A n)
    by (intros A n H; rewrite app_nil_r; apply DJ0; exact H).
  split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - unfold RtM2FileA.ftop in *. eapply ao_carryK; [exact AO| exact TOP| |]; rewrite ftop_size.
    + intros x Hx. unfold fkept. left. lia.
    + apply DJ. lia.
  - exists x0. eapply ao_carryK; [exact AO| exact HD| |]; cbn [cells_size csize].
    + intros x Hx. unfold fkept. right; left. lia.
    + apply DJ. lia.
  - eapply ws_plan_ao'; [exact AO| | exact PLC]. apply DJ. lia.
  - exact (fblk_wmono m m' (shad FR) 195 j195 SA WM).
  - intros K0. destruct (SB K0) as [j J]. exact (fblk_wmono m m' (shad FR) 196 j J WM).
  - eapply rw_cells_transport; [exact SC| exact MU| exact WM|]. cbn [cells_size csize]. apply DJ0. lia.
  - eapply rw_cells_transport; [exact SD| exact MU| exact WM|]. cbn [cells_size csize]. apply DJ0. lia.
  - eapply ws_ao_ro; [exact AO| exact DAT| |]; rewrite lfa_c1_size; replace (Z.of_nat (length rest)) with N by lia.
    + intros x Hx. unfold fkept. right; right; right; right. lia.
    + apply DJ. exact DSH.
Qed.

(** a heap block the harness owns lies apart from a run of the frame's first 195 shadow bytes (LA7: the shadow
    byte of a client byte is no owned byte) *)
Lemma fsh_apart1 : forall (p : ptr) k s m, fhb [(p, k)] s m -> forall j0 j1, 0 <= j0 < j1 -> j1 <= 195 ->
  addr p + k <= shad FR + j0 \/ shad FR + j1 <= addr p \/ k <= 0.
Proof.
  intros p k s m HB j0 j1 H0 H1.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  destruct (Z_le_gt_dec (addr p + k) (shad FR + j0)) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec (shad FR + j1) (addr p)) as [L'|L']; [right; left; exact L'|].
  destruct (Z_le_gt_dec k 0) as [K|K]; [right; right; exact K|]. exfalso.
  set (y := Z.max (addr p) (shad FR + j0)).
  assert (Y1 : addr p <= y < addr p + k) by (unfold y; lia).
  assert (Y2 : shad FR + j0 <= y < shad FR + j1) by (unfold y; lia).
  pose proof (LA7 c s m [(p, k)] (wz fsp) tp lo FR 1560 (FR + 8 * (y - shad FR)) (fesp _ s m HB)
                (fcl_at _ s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as H.
  cbn [fp_of map fst snd] in H. apply Forall_inv in H. cbn [fst snd] in H.
  rewrite fshad_add in H. lia.
Qed.

(** close(FD0) (its call, return at ret_cl: a failed second open, F12x), then F26 and the exit *)
Lemma mf_close1J : forall (fd1 : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) jr (Σ : RT_iface.rts RT) (kx : Z),
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + 2 * wC <= kx ->
  fcells m jr -> frm0 fc -> 3 <= fd1 < 2 ^ 31 ->
  JMs (e_close e fd1) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_cl) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd1) a1 a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz FK) s5 s6 s7 s8 s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz lffa_close) fc None m (seg_rom psegs)).
Proof.
  intros fd1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m jr Σ kx HB EGJ0 KX MC FRM HF1.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as GM.
  rewrite <- fpc_close.
  eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (CLOSEK kx rrm [] fd1 ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - split; [reflexivity| lia].
    - rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s2' ΣJ2 ms3 (POST & GLJ2).
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  cbv beta in ENV2.
  destruct (fleaf_call _ [] s s2' m m2 jr HB MC FRAME2 ENV2) as (HB2 & MC2 & AO2).
  pose proof (fretJ _ rrm ΣJ2 _ s2' m2 HB2 GLJ2 (kx - 1 * wC) ltac:(fcost2)) as EGJ2.
  rewrite ret_pc_even by (unfold lffa_ret_cl; first [lia| reflexivity]).
  destruct (fsh_piece m2 _ 66 16 MC2 ltac:(lia)) as [jk3 J66].
  pose proof MC2 as (_ & (x0 & HD2) & _ & _ & _ & J134 & _).
  pose proof LAWS as (L_mi & _).
  pose proof HB2 as (E2 & _).
  pose proof lffa_f26_proof as F26. unfold lffa_f26_stmt in F26.
  eapply evt_cut.
  { apply (F26 (wz lffa_ret_cl) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
             s2 s5 s6 s7 s8 s9 s10 (wz FK) t3c t4c t5c t6c x0 (repeat z8 54) jk3 Fc fcc m2 FR);
      [exact GM| exact J66| exact J134| exact HD2| exact (L_mi _ _ _ _ _ _ _ E2)]. }
  intros ms' (m' & -> & _ & _ & _ & MU & WM & MI').
  rewrite fFKu.
  eapply (fexit_wJ s2' m2 m' ΣJ2 (kx - 1 * wC) jr [(shad FR + 66, shad FR + 82); (shad FR + 134, shad FR + 188)]); fxw.
Qed.

(** from the second open's return (ret_o2, FD1 in a0): F11, free(path), then F12x (refused: close(FD0), exit) or
    F12f (fstat(FD1)) and [mf_stat2] *)
Lemma mf_open2J : forall (fuel : nat) (fd1 fd2 : Z) (pp : ptr)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (s : St) (m : mem) jr (Σ : RT_iface.rts RT) (kx : Z),
  fhb [(pp, N + 1)] s m -> envGk kx rrm Σ c s m [(pp, N + 1)] sp0 tp lo -> kb + rpmax + nmd + 2 * Z.of_nat fuel * wL + 15 * wC <= kx ->
  (fuel <= fuelB)%nat -> fcells m jr -> (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) ->
  (exists j : list byte, rw_cells psegs m (FR + 528) [CB 128 j]) ->
  rw_cells psegs m (shad FR + 66) [CB 16 (repeat z8 16)] ->
  frm0 fc -> 1 <= N -> 3 <= fd1 < 2 ^ 31 -> (3 <= fd2 <= 4096 \/ fd2 = -1) ->
  JMs (e_bind e (e_free e pp) (fun _ =>
                 if fd2 <? 0 then e_close e fd1
                 else e_bind e (e_fstat e fd2) (fun st2 =>
                        if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2)
                        else mfile_runA fuel fd1 fd2))) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_o2) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd2) a1 a2 a3 a4 a5 a6 a7
             (wz (addr pp)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) s7 (wz (FR + 528)) s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz lffa_ret_o2) fc None m (seg_rom psegs)).
Proof.
  intros fuel fd1 fd2 pp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s9 s10 t3 t4 t5 t6 Fr fc s m jr Σ kx HB EGJ0 KX HFU MC [jr0 JR0] [jst JST] Z16
    FRM N1 HF1 HF2.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.
  (* F11: s7 = FD1; on to free(path) *)
  pose proof lffa_f11_proof as F11. unfold lffa_f11_stmt in F11.
  eapply wsJ_evt.
  { apply (F11 (wz lffa_ret_o2) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) a1 a2 a3 a4 a5 a6 a7
             (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) s7 (wz (FR + 528)) s9 s10 (wz FR) t3 t4 t5 t6 Fr fc m
             (addr pp) fd2). }
  intros ms1 ->.
  rewrite <- fpc_free.
  apply febindJ. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2c_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _ _
             (FREEK kx rrm [] [] pp (N + 1) ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - split; [reflexivity| exact (fs_heldK _ _ _ HB)].
    (* KFIX F1: the call's caller frame, its SITE_TRACES row *)
    - apply (RtHarnCf.harn_cf_uw m lffa_ret_fp (wz fsp) sp0 rax s0x);
        [unfold lffa_ret_fp; RtHarnCf.harn_row| unfold lffa_ret_fp; lia| exact HENT| rewrite USP; lia| Z.div_mod_to_equations; lia|
         exact (ftop_fr16 m (proj1 MC))].
    - rewrite USP. pose proof (HCS RCFree). lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ΣJ1 ms2 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & _).
  cbv beta in ENV1.
  destruct (fleaf_call _ [] s s1 m m1 jr HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  assert (JR1 : rw_cells psegs m1 (FR + 688) [CB 320 jr0])
    by (apply (fcarry0 m m1 _ _ AO1 JR0); cbn [cells_size csize]; lia).
  assert (JS1 : rw_cells psegs m1 (FR + 528) [CB 128 jst])
    by (apply (fcarry0 m m1 _ _ AO1 JST); cbn [cells_size csize]; lia).
  assert (Z161 : rw_cells psegs m1 (shad FR + 66) [CB 16 (repeat z8 16)])
    by (apply (fcarry_sh [] m m1 _ _ AO1 Z16); cbn [cells_size csize]; [lia| lia| exact I]).
  rewrite ret_pc_even by (unfold lffa_ret_fp; first [lia| reflexivity]).
  destruct (Z.ltb_spec fd2 0) as [GN|GP].
  - (* F12x: the second open refused: close(FD0), F26 *)
    pose proof lffa_f12x_proof as F12X. unfold lffa_f12x_stmt in F12X.
    eapply wsJ_evt.
    { apply (F12X (wz lffa_ret_fp) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
               (wz (addr pp)) (wz (shad FR)) (wz FK) (wz SHB) (wz (FR + 528)) s9 s10 (wz FR) t3b t4b t5b t6b
               Fb fcb m1 fd1 fd2).
      lia. }
    intros ms3 ->.
    eapply mf_close1J with (kx := kx - 1 * wC); [exact HB1| exact EGJ1| lia| exact MC1| exact FRM1| lia].
  - (* F12f: fstat(FD1) *)
    pose proof lffa_f12f_proof as F12F. unfold lffa_f12f_stmt in F12F.
    eapply wsJ_evt.
    { apply (F12F (wz lffa_ret_fp) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
               (wz (addr pp)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) s9 s10 (wz FR) t3b t4b t5b t6b Fb fcb m1
               FR fd2).
      lia. }
    intros ms3 ->.
    eapply mf_stat2J with (kx := kx - 1 * wC);
      [exact HB1| exact EGJ1| lia| exact HFU| exact MC1| exists jr0; exact JR1| exists jst; exact JS1| exact Z161| exact FRM1
                     | lia| lia| lia].
Qed.

(** close(FD0) (its call at ret_cx: the first fstat refused or no regular file), F10, free(path), F10r, the exit *)
Lemma mf_closefreeJ : forall (fd1 : Z) (pp : ptr) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s7 s8 s9 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) jr (Σ : RT_iface.rts RT) (kx : Z),
  fhb [(pp, N + 1)] s m -> envGk kx rrm Σ c s m [(pp, N + 1)] sp0 tp lo -> kb + 3 * wC <= kx ->
  fcells m jr -> frm0 fc -> 3 <= fd1 < 2 ^ 31 ->
  JMs (e_bind e (e_close e fd1) (fun _ => e_free e pp)) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_cx) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd1) a1 a2 a3 a4 a5 a6 a7
             (wz (addr pp)) (wz (shad FR)) (wz FK) s5 (wz fd1) s7 s8 s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz lffa_close) fc None m (seg_rom psegs)).
Proof.
  intros fd1 pp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m jr Σ kx HB EGJ0 KX MC FRM HF1.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as GM.
  rewrite <- fpc_close.
  apply febindJ. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (CLOSEK kx rrm [(pp, N + 1)] fd1 ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - split; [reflexivity| lia].
    - rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & _).
  cbv beta in ENV1.
  destruct (fleaf_call _ [(pp, N + 1)] s s1 m m1 jr HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  rewrite ret_pc_even by (unfold lffa_ret_cx; first [lia| reflexivity]).
  (* F10: free(path) *)
  pose proof lffa_f10_proof as F10. unfold lffa_f10_stmt in F10.
  eapply wsJ_evt.
  { apply (F10 (wz lffa_ret_cx) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             (wz (shad FR)) (wz FK) s5 (wz fd1) s7 s8 s9 s10 (wz FR) t3b t4b t5b t6b Fb fcb m1 (addr pp)). }
  intros ms2 ->.
  rewrite <- fpc_free.
  eapply JM_mono.
  { apply (GzCallJ.call_contractJ2c_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _ _
             (FREEK (kx - 1 * wC) rrm [] [] pp (N + 1) ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s1 m1 HB1).
    - split; [reflexivity| exact (fs_heldK _ _ _ HB1)].
    (* KFIX F1: the call's caller frame, its SITE_TRACES row *)
    - apply (RtHarnCf.harn_cf_uw m1 lffa_ret_fpx (wz fsp) sp0 rax s0x);
        [unfold lffa_ret_fpx; RtHarnCf.harn_row| unfold lffa_ret_fpx; lia| exact HENT| rewrite USP; lia| Z.div_mod_to_equations; lia|
         exact (ftop_fr16 m1 (proj1 MC1))].
    - rewrite USP. pose proof (HCS RCFree). lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2 ΣJ2 ms3 (POST & GLJ2).
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  cbv beta in ENV2.
  destruct (fleaf_call _ [] s1 s2 m1 m2 jr HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
  pose proof (fretJ _ rrm ΣJ2 _ s2 m2 HB2 GLJ2 (kx - 2 * wC) ltac:(fcost2)) as EGJ2.
  rewrite ret_pc_even by (unfold lffa_ret_fpx; first [lia| reflexivity]).
  (* F10r: the exit *)
  destruct (fsh_piece m2 _ 66 16 MC2 ltac:(lia)) as [jk3 J66].
  pose proof MC2 as (_ & (x0 & HD2) & _ & _ & _ & J134 & _).
  pose proof LAWS as (L_mi & _).
  pose proof HB2 as (E2 & _).
  pose proof lffa_f10r_proof as F10R. unfold lffa_f10r_stmt in F10R.
  eapply evt_cut.
  { apply (F10R (wz lffa_ret_fpx) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
             (wz (addr pp)) s5 (wz fd1) s7 s8 s9 s10 (wz FK) t3c t4c t5c t6c x0 (repeat z8 54) jk3 Fc fcc m2 FR);
      [exact GM| exact J66| exact J134| exact HD2| exact (L_mi _ _ _ _ _ _ _ E2)]. }
  intros ms' (m' & -> & _ & _ & _ & MU & WM & MI').
  rewrite fFKu.
  eapply (fexit_wJ s2 m2 m' ΣJ2 (kx - 2 * wC) jr [(shad FR + 66, shad FR + 82); (shad FR + 134, shad FR + 188)]); fxw.
Qed.

(** from the first fstat's return (ret_s1, its post as premises): F9o (a regular file: open(C) again and
    [mf_open2]) or F9e / F9n ([mf_closefree]) *)
Lemma mf_stat1J : forall (fuel : nat) (fd1 : Z) (pp : ptr) (name : list Z)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (s : St) (m : mem) jr (st1 : bool) (j1 j2 : list byte) (MODE : Z) (Σ : RT_iface.rts RT) (kx : Z),
  fhb [(pp, N + 1)] s m -> envGk kx rrm Σ c s m [(pp, N + 1)] sp0 tp lo -> kb + rpmax + nmd + 2 * Z.of_nat fuel * wL + 16 * wC <= kx ->
  (fuel <= fuelB)%nat -> name = map (fun b => bv_unsigned b) rest ->
  LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Namei.path_has_slash (zbytes name) = false ->
  fcells m jr -> (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) ->
  rw_cells psegs m (shad FR + 66) [CB 16 (repeat z8 16)] -> frm0 fc -> 1 <= N -> 3 <= fd1 < 2 ^ 31 ->
  cstr psegs m (addr pp) name -> rlen name + 1 <= N + 1 -> 0 < addr pp -> addr pp + (N + 1) < 2 ^ 63 ->
  rw_cells psegs m (FR + 528) [CB 16 j1; C4 (wz MODE); CB 108 j2] -> 0 <= MODE < 2 ^ 32 ->
  (a0 = wz 0 \/ a0 = wz (-1)) -> (st1 = true <-> (a0 = wz 0 /\ lffa_isreg MODE = true)) ->
  JMs (if negb st1 then e_bind e (e_close e fd1) (fun _ => e_free e pp)
               else e_bind e (e_open e name) (fun fd2 =>
                 e_bind e (e_free e pp) (fun _ =>
                 if fd2 <? 0 then e_close e fd1
                 else e_bind e (e_fstat e fd2) (fun st2 =>
                        if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2)
                        else mfile_runA fuel fd1 fd2)))) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_s1) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (addr pp)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) s7 (wz (FR + 528)) s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz lffa_ret_s1) fc None m (seg_rom psegs)).
Proof.
  intros fuel fd1 pp name t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s9 s10 t3 t4 t5 t6 Fr fc s m jr st1 j1 j2 MODE Σ kx
    HB EGJ0 KX HFU NAMEQ NSL MC [jr0 JR0] Z16 FRM N1 HF1 CSTR RNL PP0 PPB STC MRx A0 STEQ.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as GM.
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.
  assert (MD : ro_cells psegs m (FR + 544) [C4 (wz MODE)]).
  { pose proof STC as STC'.
    change [CB 16 j1; C4 (wz MODE); CB 108 j2] with ([CB 16 j1] ++ [C4 (wz MODE)] ++ [CB 108 j2]) in STC'.
    apply rwc_app in STC'. destruct STC' as [_ STC']. apply rwc_app in STC'. destruct STC' as [STC' _].
    cbn [cells_size csize] in STC'. eapply roc_eq; [exact (proj1 STC')| lia]. }
  assert (JS : exists j : list byte, rw_cells psegs m (FR + 528) [CB 128 j]).
  { destruct (rw_cells_forget psegs m (FR + 528) _ STC) as [j J]. cbn [cells_size csize] in J. exists j. exact J. }
  destruct A0 as [-> | ->].
  - destruct (lffa_isreg MODE) eqn:IR.
    + (* a regular file: F9o, open(C) again *)
      assert (ST1 : st1 = true) by (apply STEQ; split; [reflexivity| first [exact IR| reflexivity]]).
      subst st1. cbn [negb].
      pose proof lffa_f9o_proof as F9O. unfold lffa_f9o_stmt in F9O.
      eapply wsJ_evt.
      { apply (F9O (wz lffa_ret_s1) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) a1 a2 a3 a4 a5 a6 a7
                 (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) s7 s9 s10 (wz FR) t3 t4 t5 t6 Fr fc m FR (addr pp) MODE);
          [exact GM| exact MD| exact MRx| exact IR]. }
      intros ms1 ->.
      rewrite <- fpc_open.
      apply febindJ. eapply JM_mono.
      { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
                 (OPENK kx rrm [(pp, N + 1)] pp (N + 1) name ltac:(subst name; fcost) ltac:(left; reflexivity) RNL)).
        - eapply fespJ; eassumption.
        - exact (fesp _ s m HB).
        - cbv beta. split; [reflexivity|]. split; [first [reflexivity| vm_compute; reflexivity]|].
          split; [exact CSTR|]. split; [lia|]. split; [exact NSL|]. split; [lia|].
          eapply (acc_in_owned addr env _ _ _ _ _ _ _ pp (N + 1)); [exact LSO| exact (fesp _ s m HB)| | lia| lia].
          left. reflexivity.
        - rewrite USP. lia.
        - rewrite USP. exact G16.
        - exact FRM. }
      intros fd2 s2 ΣJ2 ms2 (POST & GLJ2).
      destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                        & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (OA2 & OR2)).
      subst a0b. cbv beta in ENV2.
      destruct (fleaf_call _ [(pp, N + 1)] s s2 m m2 jr HB MC FRAME2 ENV2) as (HB2 & MC2 & AO2).
      pose proof (fretJ _ rrm ΣJ2 _ s2 m2 HB2 GLJ2 (kx - 1 * wC) ltac:(subst name; fcost2)) as EGJ2.
      destruct JS as [jst JST].
      assert (JR2 : rw_cells psegs m2 (FR + 688) [CB 320 jr0])
        by (apply (fcarry0 m m2 _ _ AO2 JR0); cbn [cells_size csize]; lia).
      assert (JS2 : rw_cells psegs m2 (FR + 528) [CB 128 jst])
        by (apply (fcarry0 m m2 _ _ AO2 JST); cbn [cells_size csize]; lia).
      assert (Z162 : rw_cells psegs m2 (shad FR + 66) [CB 16 (repeat z8 16)])
        by (apply (fcarry_sh [] m m2 _ _ AO2 Z16); cbn [cells_size csize]; [lia| lia| exact I]).
      rewrite ret_pc_even by (unfold lffa_ret_o2; first [lia| reflexivity]).
      eapply mf_open2J with (kx := kx - 1 * wC);
        [exact HB2| exact EGJ2| lia| exact HFU| exact MC2| exists jr0; exact JR2| exists jst; exact JS2| exact Z162| exact FRM2
                       | exact N1| exact HF1| exact OR2].
    + (* no regular file: F9n, close, free, exit *)
      assert (ST1 : st1 = false).
      { destruct st1; [| reflexivity]. destruct (proj1 STEQ eq_refl) as [_ X]. try rewrite IR in X. discriminate X. }
      subst st1. cbn [negb].
      pose proof lffa_f9n_proof as F9N. unfold lffa_f9n_stmt in F9N.
      eapply wsJ_evt.
      { apply (F9N (wz lffa_ret_s1) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) a1 a2 a3 a4 a5 a6 a7
                 (wz (addr pp)) (wz (shad FR)) (wz FK) (wz SHB) s7 s9 s10 (wz FR) t3 t4 t5 t6 Fr fc m FR fd1 MODE);
          [exact GM| exact MD| exact MRx| exact IR]. }
      intros ms1 (a1' & ->).
      eapply mf_closefreeJ with (kx := kx); [exact HB| exact EGJ0| lia| exact MC| exact FRM| lia].
  - (* fstat refused: F9e, close, free, exit *)
    assert (ST1 : st1 = false).
    { destruct st1; [| reflexivity]. exfalso. destruct (proj1 STEQ eq_refl) as [X _].
      apply (f_equal (@bv_unsigned 64)) in X. vm_compute in X. discriminate X. }
    subst st1. cbn [negb].
    pose proof lffa_f9e_proof as F9E. unfold lffa_f9e_stmt in F9E.
    eapply wsJ_evt.
    { apply (F9E (wz lffa_ret_s1) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) a1 a2 a3 a4 a5 a6 a7
               (wz (addr pp)) (wz (shad FR)) (wz FK) (wz SHB) s7 (wz (FR + 528)) s9 s10 (wz FR) t3 t4 t5 t6
               Fr fc m fd1 (-1)); lia. }
    intros ms1 ->.
    eapply mf_closefreeJ with (kx := kx); [exact HB| exact EGJ0| lia| exact MC| exact FRM| lia].
Qed.

(** free(path) (its call at ret_fpo: the first open refused, F8f), then ext_F10q and the exit *)
Lemma mf_freeretJ : forall (pp : ptr) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) jr (Σ : RT_iface.rts RT) (kx : Z),
  fhb [(pp, N + 1)] s m -> envGk kx rrm Σ c s m [(pp, N + 1)] sp0 tp lo -> kb + 2 * wC <= kx ->
  fcells m jr -> frm0 fc ->
  JMs (e_free e pp) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_fpo) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (addr pp)) a1 a2 a3 a4 a5 a6 a7
             (wz (addr pp)) (wz (shad FR)) (wz FK) s5 s6 s7 s8 s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz lffa_free) fc None m (seg_rom psegs)).
Proof.
  intros pp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m jr Σ kx HB EGJ0 KX MC FRM.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as GM.
  rewrite <- fpc_free.
  eapply JM_mono.
  { apply (GzCallJ.call_contractJ2c_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _ _
             (FREEK kx rrm [] [] pp (N + 1) ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - split; [reflexivity| exact (fs_heldK _ _ _ HB)].
    (* KFIX F1: the call's caller frame, its SITE_TRACES row *)
    - apply (RtHarnCf.harn_cf_uw m lffa_ret_fpo (wz fsp) sp0 rax s0x);
        [unfold lffa_ret_fpo; RtHarnCf.harn_row| unfold lffa_ret_fpo; lia| exact HENT| rewrite USP; lia| Z.div_mod_to_equations; lia|
         exact (ftop_fr16 m (proj1 MC))].
    - rewrite USP. pose proof (HCS RCFree). lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s2 ΣJ2 ms3 (POST & GLJ2).
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  cbv beta in ENV2.
  destruct (fleaf_call _ [] s s2 m m2 jr HB MC FRAME2 ENV2) as (HB2 & MC2 & AO2).
  pose proof (fretJ _ rrm ΣJ2 _ s2 m2 HB2 GLJ2 (kx - 1 * wC) ltac:(fcost2)) as EGJ2.
  rewrite ret_pc_even by (unfold lffa_ret_fpo; first [lia| reflexivity]).
  pose proof MC2 as (_ & (x0 & HD2) & _ & _ & _ & J134 & _).
  pose proof LAWS as (L_mi & _).
  pose proof HB2 as (E2 & _).
  pose proof lffa_ext_f10q_proof as F10Q. unfold lffa_ext_f10q_stmt in F10Q.
  eapply evt_cut.
  { apply (F10Q (wz lffa_ret_fpo) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
             (wz (addr pp)) s5 s6 s7 s8 s9 s10 (wz FK) t3c t4c t5c t6c x0 (repeat z8 54) Fc fcc m2 FR);
      [exact GM| exact J134| exact HD2| exact (L_mi _ _ _ _ _ _ _ E2)]. }
  intros ms' (m' & -> & _ & _ & MU & WM & MI').
  rewrite fFKu.
  eapply (fexit_wJ s2 m2 m' ΣJ2 (kx - 1 * wC) jr [(shad FR + 134, shad FR + 188)]); fxw.
Qed.

(** from the first open's return (ret_o1, FD0 in a0, the path copy [pp] owned and holding the NUL-terminated
    name): F8f (refused: free, exit) or F8c (the struct stat's 16 shadow bytes cleared, fstat(FD0)) and
    [mf_stat1] *)
Lemma mf_open1J : forall (fuel : nat) (fd1 : Z) (pp : ptr) (name : list Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (s : St) (m : mem) jr (Σ : RT_iface.rts RT) (kx : Z),
  fhb [(pp, N + 1)] s m -> envGk kx rrm Σ c s m [(pp, N + 1)] sp0 tp lo -> kb + rpmax + nmd + 2 * Z.of_nat fuel * wL + 17 * wC <= kx ->
  (fuel <= fuelB)%nat -> name = map (fun b => bv_unsigned b) rest ->
  LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Namei.path_has_slash (zbytes name) = false ->
  fcells m jr -> (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) ->
  (exists j : list byte, rw_cells psegs m (FR + 528) [CB 128 j]) -> frm0 fc -> 1 <= N ->
  (3 <= fd1 <= 4096 \/ fd1 = -1) ->
  cstr psegs m (addr pp) name -> rlen name + 1 <= N + 1 -> 0 < addr pp -> addr pp + (N + 1) < 2 ^ 63 ->
  JMs (if fd1 <? 0 then e_free e pp else
               e_bind e (e_fstat e fd1) (fun st1 =>
               if negb st1 then e_bind e (e_close e fd1) (fun _ => e_free e pp)
               else e_bind e (e_open e name) (fun fd2 =>
                 e_bind e (e_free e pp) (fun _ =>
                 if fd2 <? 0 then e_close e fd1
                 else e_bind e (e_fstat e fd2) (fun st2 =>
                        if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2)
                        else mfile_runA fuel fd1 fd2))))) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_o1) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd1) a1 a2 a3 a4 a5 a6 a7
             (wz (addr pp)) (wz (shad FR)) (wz FK) (wz SHB) s6 s7 (wz (FR + 528)) s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz lffa_ret_o1) fc None m (seg_rom psegs)).
Proof.
  intros fuel fd1 pp name t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s9 s10 t3 t4 t5 t6 Fr fc s m jr Σ kx HB EGJ0 KX HFU NAMEQ NSL MC [jr0 JR0] [jst JST]
    FRM N1 HF1 CSTR RNL PP0 PPB.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as GM.
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR)
    by (destruct ARMG as [(_ & _ & LF)|(_ & _ & LF & _ & H)]; [left; lia| exact H]).
  pose proof LAWS as (L_mi & _).
  destruct (Z.ltb_spec fd1 0) as [GN|GP].
  - (* F8f: the open refused: free(path), exit *)
    pose proof lffa_f8f_proof as F8F. unfold lffa_f8f_stmt in F8F.
    eapply wsJ_evt.
    { apply (F8F (wz lffa_ret_o1) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) a1 a2 a3 a4 a5 a6 a7
               (wz (shad FR)) (wz FK) (wz SHB) s6 s7 (wz (FR + 528)) s9 s10 (wz FR) t3 t4 t5 t6 Fr fc m (addr pp) fd1).
      lia. }
    intros ms1 ->.
    eapply mf_freeretJ with (kx := kx); [exact HB| exact EGJ0| lia| exact MC| exact FRM].
  - (* F8c: the struct stat's shadow cleared; fstat(FD0, FR + 528) *)
    assert (HF1' : 3 <= fd1 < 2 ^ 31) by lia.
    destruct (fsh_piece m _ 66 16 MC ltac:(lia)) as [jk3 J66].
    pose proof lffa_f8c_proof as F8C. unfold lffa_f8c_stmt in F8C.
    eapply wsJ_evt.
    { apply (F8C (wz lffa_ret_o1) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) a1 a2 a3 a4 a5 a6 a7
               (wz (addr pp)) (wz FK) (wz SHB) s6 s7 s9 s10 (wz FR) t3 t4 t5 t6 jk3 Fr fc m FR fd1);
        [exact GM| lia| exact J66| exact (L_mi _ _ _ _ _ _ _ (proj1 HB))]. }
    intros ms1 (m1 & -> & Z16 & ZS & MU1 & WM1 & MI1).
    change (lffa_z 16) with (repeat z8 16) in Z16.
    pose proof (fwriteJ kx rrm Σ _ s m m1 [(shad FR + 66, shad FR + 82)] [] HB EGJ0
                  ltac:(rewrite app_nil_r; exact MU1) WM1 MI1 ltac:(constructor; [cbn [fst snd]; lia| constructor])
                  ltac:(constructor)) as EGJ0w.
    destruct (fwrite _ s m m1 [(shad FR + 66, shad FR + 82)] [] HB) as [HB1 AO1].
    { rewrite app_nil_r. exact MU1. }
    { exact WM1. }
    { exact MI1. }
    { constructor; [cbn [fst snd]; lia| constructor]. }
    { constructor. }
    assert (DSH : P + N <= shad FR \/ shad FR + 86 <= P).
    { destruct (fin_frsh _ s m HB) as [N0|[H|H]]; [lia| left; lia| right; lia]. }
    assert (MC1 : fcells m1 jr).
    { apply (fcells_shw m m1 jr [(shad FR + 66, shad FR + 82)] MC MU1 WM1 AO1); [| exact DSH].
      constructor; [cbn [fst snd]; lia| constructor]. }
    assert (JR1 : rw_cells psegs m1 (FR + 688) [CB 320 jr0]).
    { eapply rw_cells_transport; [exact JR0| exact MU1| exact WM1|]. cbn [cells_size csize disjoint_from]. lia. }
    assert (JS1 : rw_cells psegs m1 (FR + 528) [CB 128 jst]).
    { eapply rw_cells_transport; [exact JST| exact MU1| exact WM1|]. cbn [cells_size csize disjoint_from]. lia. }
    assert (CSTR1 : cstr psegs m1 (addr pp) name).
    { destruct CSTR as [CB0 CR0]. split; [| exact CR0].
      eapply bytes_at_transport; [exact CB0| exact MU1|].
      cbn [disjoint_from]. split; [| exact I].
      unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold rlen in RNL.
      destruct (fsh_apart1 pp (N + 1) s m HB 66 82 ltac:(lia) ltac:(lia)) as [H|[H|H]]; lia. }
    assert (ZS1 : acc psegs m1 (FR + 528) 128)
      by exact (acc_zero_run psegs m1 (FR + 528) 16 ltac:(Z.div_mod_to_equations; lia) ltac:(lia) ZS).
    rewrite <- fpc_fstat.
    apply febindJ. eapply JM_mono.
    { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
               (FSTATK kx rrm [(pp, N + 1)] fd1 (FR + 528) ltac:(fcost))).
      - eapply fespJ; eassumption.
      - exact (fesp _ s m1 HB1).
      - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
        split; [Z.div_mod_to_equations; lia|]. split; [exists jst; exact JS1|].
        split; [exact (fcl_at _ s m1 HB1 (FR + 528) 128 ltac:(lia) ltac:(lia) ltac:(lia))|].
        split; [exact (fs_heldK _ _ _ HB1)| exact ZS1].
      - rewrite USP. lia.
      - rewrite USP. exact G16.
      - exact FRM. }
    intros st1 s2 ΣJ2 ms2 (POST & GLJ2).
    destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (j1 & j2 & MODE & STC & MRx & A0R & RTx)).
    cbv beta in ENV2.
    destruct (fblk_call _ [(pp, N + 1)] s s2 m1 m2 (FR + 528) 128 _ jr HB1 MC1 FRAME2 ENV2 ltac:(lia) ltac:(lia)
                ltac:(lia) STC ltac:(cbn [cells_size csize]; lia)) as (HB2 & MC2 & AO2).
    pose proof (fretJ _ rrm ΣJ2 _ s2 m2 HB2 GLJ2 (kx - 1 * wC) ltac:(fcost2)) as EGJ2.
    assert (JR2 : rw_cells psegs m2 (FR + 688) [CB 320 jr0]).
    { apply (fcarryX _ m1 m2 _ _ AO2 JR1); cbn [cells_size csize]; [lia| lia|].
      cbn [disjoint_from]. split; [lia| exact I]. }
    assert (Z162 : rw_cells psegs m2 (shad FR + 66) [CB 16 (repeat z8 16)]).
    { apply (fcarry_sh _ m1 m2 _ _ AO2 Z16); cbn [cells_size csize]; [lia| lia|].
      cbn [disjoint_from]. split; [lia| exact I]. }
    assert (CSTR2 : cstr psegs m2 (addr pp) name).
    { destruct CSTR1 as [CB0 CR0]. split; [| exact CR0].
      eapply bytes_at_agree; [exact CB0|].
      eapply keeps_agree_iv; [exact KEEP2| left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold rlen in RNL. lia. }
    rewrite ret_pc_even by (unfold lffa_ret_s1; first [lia| reflexivity]).
    eapply mf_stat1J with (kx := kx - 1 * wC);
      [exact HB2| exact EGJ2| lia| exact HFU| exact NAMEQ| exact NSL| exact MC2| exists jr0; exact JR2| exact Z162| exact FRM2| exact N1| exact HF1'
                     | exact CSTR2| exact RNL| exact PP0| exact PPB| exact STC| exact MRx| exact A0R| exact RTx].
Qed.

(** ** 9. [JK] The front (v6), the path copy: malloc(N + 1), memcpy, the NUL behind ASan's check (F6, F7), the first open *)

(** a one-byte junk cell is a byte cell (plain RtM2File's cb1_c1) *)
Lemma fcb1_c1 : forall (m : mem) A l, rw_cells psegs m A [CB 1 l] -> exists b, rw_cells psegs m A [C1 b].
Proof.
  intros m A l [[Hwf Hb] Hw]. cbn in Hwf. destruct Hwf as [Hl _].
  destruct l as [|b [|b' l']]; cbn in Hl; try discriminate.
  exists b. split; [split; [cbn; tauto|]|].
  - cbn [cells_bytes cbytes] in Hb |- *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

(** a harness write inside the blocks it owns (the path's NUL): env by law_own_write; the cells, the free stack's
    and the input's shadow by the owned blocks' placement (law_stack_sep, law_client_sep, LA7).  The N-11-08 text's
    fown_write on the v6 frame (1568 bytes, 196 shadow bytes) and the v6 cells *)
Lemma fown_write : forall O s m m' jr W,
  fhb O s m -> fcells m jr -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => exists p k, In (p, k) O /\ addr p <= fst iv /\ snd iv <= addr p + k) W ->
  Forall (fun iv => fst iv < snd iv) W ->
  fhb O s m' /\ fcells m' jr /\ agree_outK W fkept m m'.
Proof.
  intros O s m m' jr W HB MC MU WM MI' HW HNE.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof fgeo as (SPR & SBd & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR)
    by (destruct ARMG as [(_ & _ & LF)|(_ & _ & LF & _ & H)]; [left; lia| exact H]).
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
    pose proof MC as (TOP & (x0 & HD) & PLC & (j195 & SA) & SB & SC & SD & DAT).
    (* an owned block misses the frame's first 195 shadow bytes (each is the shadow of a frame byte, LA7) *)
    assert (SHP : forall p k i n, In (p, k) O -> 0 < k -> 0 <= i -> i + n <= 195 -> 0 < n ->
                    shad FR + i + n <= addr p \/ addr p + k <= shad FR + i).
    { intros p k i n Hin Hk Hi Hn H0.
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
    assert (SSH : forall i n, 0 <= i -> i + n <= 195 -> 0 < n -> disjoint_from W (shad FR + i) n).
    { intros i n Hi Hn H0. apply DJ; [| exact HNE]. intros p k Hin Hk. exact (SHP p k i n Hin Hk Hi Hn H0). }
    split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
    + unfold RtM2FileA.ftop in *. eapply rw_cells_transport; [exact TOP| exact MU| exact WM|]. rewrite ftop_size.
      apply DJ; [| exact HNE]. intros p k Hin Hk. pose proof (INO p k Hin) as (H1 & _). lia.
    + exists x0. eapply rw_cells_transport; [exact HD| exact MU| exact WM|]. cbn [cells_size csize].
      apply DJ; [| exact HNE]. intros p k Hin Hk. pose proof (INO p k Hin) as (_ & H1 & _). lia.
    + eapply ws_plan_ao'; [exact AO| | exact PLC]. apply DJ; [| exact HNE]. intros p k Hin Hk.
      pose proof (INO p k Hin) as (_ & H1 & _). lia.
    + exists j195. eapply rw_cells_transport; [exact SA| exact MU| exact WM|]. cbn [cells_size csize].
      replace (shad FR) with (shad FR + 0) by lia. apply (SSH 0 195); lia.
    + (* the real arm's 196th shadow byte: the shadow of FR + 1560, a client byte at the callees' sp *)
      intros K0. destruct (SB K0) as [j196 J196]. exists j196.
      eapply rw_cells_transport; [exact J196| exact MU| exact WM|]. cbn [cells_size csize].
      apply DJ; [| exact HNE]. intros p k Hin Hk.
      destruct ARMG as [(_ & ESP & LF)|(K1 & _)]; [| lia].
      assert (CF : client c s (wz fsp) (FR + 1560) 8) by (eapply L_cown; [exact E| rewrite USP; lia| lia]).
      pose proof (LA7 c s m O (wz fsp) tp lo (FR + 1560) 8 (FR + 1560) (fesp O s m HB) CF ltac:(lia)) as H.
      rewrite Forall_forall in H.
      assert (Hfp : In (addr p, addr p + k) (fp_of addr O))
        by (unfold fp_of; apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k)); exact Hin).
      pose proof (H _ Hfp) as H'. cbn [fst snd] in H'.
      replace (FR + 1560) with (FR + 8 * 195) in H' by lia. rewrite pca_shad_add8 in H'.
      pose proof (SHP p k 0 195 Hin Hk ltac:(lia) ltac:(lia) ltac:(lia)) as H2. lia.
    + eapply rw_cells_transport; [exact SC| exact MU| exact WM|]. cbn [cells_size csize]. apply (SSH 134 54); lia.
    + eapply rw_cells_transport; [exact SD| exact MU| exact WM|]. cbn [cells_size csize]. apply (SSH 86 40); lia.
    + eapply ro_cells_transport; [exact DAT| exact MU|]. rewrite lfa_c1_size.
      replace (Z.of_nat (length rest)) with N by lia. apply DJ; [| exact HNE]. intros p k Hin Hk.
      pose proof (INO p k Hin) as (_ & _ & H1). lia.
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
Lemma mf_copyJ : forall (fuel : nat) (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s6 s8 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) jr (Σ : RT_iface.rts RT) (kx : Z),
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + wP + rpmax + nmd + 2 * Z.of_nat fuel * wL + 19 * wC <= kx ->
  (fuel <= fuelB)%nat -> existsb (Z.eqb 47) (map (fun b => bv_unsigned b) rest) = false ->
  fcells m jr -> (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) ->
  (exists j : list byte, rw_cells psegs m (FR + 528) [CB 128 j]) -> frm0 fc -> 1 <= N ->
  existsb (Z.eqb 0) (map (fun b => bv_unsigned b) rest) = false ->
  JMs (e_bind e (xmalloc e (rlen (map (fun b => bv_unsigned b) rest) + 1)) (fun pp =>
               e_bind e (e_open e (map (fun b => bv_unsigned b) rest)) (fun fd1 =>
               if fd1 <? 0 then e_free e pp else
               e_bind e (e_fstat e fd1) (fun st1 =>
               if negb st1 then e_bind e (e_close e fd1) (fun _ => e_free e pp)
               else e_bind e (e_open e (map (fun b => bv_unsigned b) rest)) (fun fd2 =>
                 e_bind e (e_free e pp) (fun _ =>
                 if fd2 <? 0 then e_close e fd1
                 else e_bind e (e_fstat e fd2) (fun st2 =>
                        if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2)
                        else mfile_runA fuel fd1 fd2))))))) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_mp) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (N + 1)) (wz 0) a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz FK) (wz SHB) s6 (wz N) s8 (wz P) s10 (wz FR) t3 t4 t5 t6)
        Fr (wz lffa_malloc) fc None m (seg_rom psegs)).
Proof.
  intros fuel t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s6 s8 s10 t3 t4 t5 t6 Fr fc s m jr Σ kx HB EGJ0 KX HFU E47 MC [jr0 JR0] [jst JST] FRM N1 E0.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  pose proof LAWS as (L_mi & _).
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.
  set (name := map (fun b => bv_unsigned b) rest) in *.
  assert (LD : rlen name = N) by (unfold name, rlen; rewrite length_map; lia).
  assert (NAMEL : Z.of_nat (length name) = N) by (unfold name; rewrite length_map; lia).
  assert (NAMER : Forall (fun x => 0 <= x < 256) name) by apply ws_bytes_rng.
  pose proof (RtHarnCf.no_slash_of_memchr name NAMER E47) as NSL.
  rewrite LD.
  (* malloc(N + 1): the path copy's block C *)
  rewrite <- fpc_malloc.
  apply fxmallocJ. replace (N + 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  eapply JM_mono.
  { apply (GzCallJ.call_contractJ2c_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _ _
             (MALLOCK kx rrm [] (N + 1) ltac:(fcostP)
                ltac:(pose proof (FNM0 (N + 1)); cbn [length]; lia) ltac:(unfold RT_MALLOC_MAX; lia))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - split; [reflexivity| exact (fs_heldK _ _ _ HB)].
    (* KFIX F1: the call's caller frame, its SITE_TRACES row *)
    - apply (RtHarnCf.harn_cf_uw m lffa_ret_mp (wz fsp) sp0 rax s0x);
        [unfold lffa_ret_mp; RtHarnCf.harn_row| unfold lffa_ret_mp; lia| exact HENT| rewrite USP; lia| Z.div_mod_to_equations; lia|
         exact (ftop_fr16 m (proj1 MC))].
    - rewrite USP. pose proof (HCS RCMalloc). lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [pp|] s1 ΣJ1 ms1 (POST & GLJ1); [| exact I].
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RA0 & RAP & RAB & RWR & RBS & RDJ)).
  subst a0b.
  destruct (fleaf_call _ [(pp, N + 1)] s s1 m m1 _ HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - wP) ltac:(fcost2P)) as EGJ1.
  assert (JR1 : rw_cells psegs m1 (FR + 688) [CB 320 jr0])
    by (apply (fcarry0 m m1 _ _ AO1 JR0); cbn [cells_size csize]; lia).
  assert (JS1 : rw_cells psegs m1 (FR + 528) [CB 128 jst])
    by (apply (fcarry0 m m1 _ _ AO1 JST); cbn [cells_size csize]; lia).
  rewrite ret_pc_even by (unfold lffa_ret_mp; first [lia| reflexivity]).
  set (C := addr pp) in *.
  (* the block malloc gave, as cells: the copy's N bytes and the NUL's byte *)
  destruct RBS as (bs0 & LB0 & BB0).
  assert (RWB : rw_cells psegs m1 C [CB (length bs0) bs0])
    by (apply rw_cells_of_u8arr; split; [exact BB0| rewrite LB0; exact RWR]).
  pose proof (rwc_cut m1 C (length bs0) bs0 0 (length name) RWB ltac:(lia)) as JN.
  pose proof (rwc_cut m1 C (length bs0) bs0 (length name) 1 RWB ltac:(lia)) as J1.
  rewrite Nat2Z.inj_0, Z.add_0_r in JN. rewrite NAMEL in J1.
  destruct (fcb1_c1 m1 (C + N) _ J1) as [xb XB].
  (* F6: on to memcpy(C, P, N) *)
  pose proof lffa_f6_proof as F6. unfold lffa_f6_stmt in F6.
  eapply wsJ_evt.
  { apply (F6 (wz lffa_ret_mp) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
             s2 (wz (shad FR)) (wz FK) (wz SHB) s6 s8 s10 (wz FR) t3b t4b t5b t6b Fb fcb m1 N P C). unfold C; lia. }
  intros ms2 ->.
  (* memcpy(C, P, N): a leaf; the byte past the copy is kept *)
  pose proof HB1 as (E1 & _ & _ & CL1 & AC1 & _).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_csep & _).
  pose proof (L_csep _ _ _ _ _ _ _ _ _ E1 CL1) as CSEP1. cbn [fp_of map fst snd] in CSEP1.
  pose proof (Forall_inv CSEP1) as CSEPC. cbn [fst snd] in CSEPC.
  pose proof MC1 as (_ & _ & _ & _ & _ & _ & _ & DAT1).
  rewrite <- fpc_memcpy.
  apply fttJ. apply fbindJ'. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (MEMCPYK (kx - wP) rrm [] [] pp (N + 1) 0 P name ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s1 m1 HB1).
    - cbv beta. rewrite NAMEL, Z.add_0_r.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      (* KFIX (r-cf2 / r-cf4): the name is the caller's (the input), within the range check, the slot held *)
      split; [pose proof HB1 as (_ & _ & _ & CLx & _); eapply L_cmono; [exact CLx| rewrite USP; lia]|].
      split; [lia|]. split; [exact (fs_heldK _ _ _ HB1)|].
      split; [lia|]. split; [lia|].
      split; [exists (firstn (length name) (skipn 0 bs0)); exact JN|].
      split; [unfold name; rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT1|].
      split; [unfold C in *; lia|]. split; [constructor|].
      split; [eapply (acc_in_owned addr env _ _ _ _ _ _ _ pp (N + 1)); [exact LSO| exact (fesp _ s1 m1 HB1)
                                                                      | left; reflexivity| unfold C; lia| unfold C; lia]|].
      exact AC1.
    - rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ΣJ2 ms3 (POST & GLJ2).
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (CPA & CPB)).
  rewrite Z.add_0_r in CPA, CPB. cbv beta in ENV2.
  destruct (fleaf_call _ [(pp, N + 1)] s1 s2' m1 m2 _ HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
  pose proof (fretJ _ rrm ΣJ2 _ s2' m2 HB2 GLJ2 (kx - wP - 1 * wC) ltac:(fcost2)) as EGJ2.
  assert (JR2 : rw_cells psegs m2 (FR + 688) [CB 320 jr0])
    by (apply (fcarry0 m1 m2 _ _ AO2 JR1); cbn [cells_size csize]; lia).
  assert (JS2 : rw_cells psegs m2 (FR + 528) [CB 128 jst])
    by (apply (fcarry0 m1 m2 _ _ AO2 JS1); cbn [cells_size csize]; lia).
  assert (XB2 : rw_cells psegs m2 (C + N) [C1 xb]).
  { eapply rw_cells_agree; [exact XB|]. eapply keeps_agree_iv; [exact KEEP2| left; reflexivity| |];
      rewrite ?NAMEL, ?Z.add_0_r; cbn [cells_size csize]; unfold C in *; lia. }
  rewrite ret_pc_even by (unfold lffa_ret_cp; first [lia| reflexivity]).
  (* F7: path[N] = 0 behind ASan's byte check; s8 = the struct stat; on to open(C, ..) *)
  assert (ACC2 : acc psegs m2 C (N + 1))
    by (eapply (acc_in_owned addr env _ _ _ _ _ _ _ pp (N + 1)); [exact LSO| exact (fesp _ s2' m2 HB2)| left; reflexivity|
                                                                  unfold C; lia| unfold C; lia]).
  destruct (acc_cell psegs m2 C (N + 1) N ACC2 ltac:(lia) ltac:(lia)) as (bsh & BSH & BOK).
  pose proof MC2 as (TOP2 & _).
  pose proof (ftop_rd m2 TOP2) as (_ & _ & S24 & _).
  pose proof lffa_f7_proof as F7. unfold lffa_f7_stmt in F7.
  eapply wsJ_evt.
  { apply (F7 (wz lffa_ret_cp) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
             (wz (shad FR)) (wz FK) s6 s8 (wz P) s10 (wz FR) t3c t4c t5c t6c Fc fcc m2 xb bsh FR N C (C + N));
      [unfold C; lia| reflexivity| unfold C; lia| lia| exact XB2| exact BSH| exact BOK| rewrite US1; exact S24
      | exact (L_mi _ _ _ _ _ _ _ (proj1 HB2))]. }
  intros ms4 (a2f & m3 & -> & NUL3 & MU3 & WM3 & MI3).
  assert (EGJ2w : envGk (kx - wP - 1 * wC) rrm ΣJ2 c s2' m3 [(pp, N + 1)] sp0 tp lo).
  { apply (fown_writeJ (kx - wP - 1 * wC) rrm ΣJ2 [(pp, N + 1)] s2' m2 m3 [(C + N, C + N + 1)] HB2 EGJ2 MU3 WM3 MI3).
    constructor; [| constructor]. exists pp, (N + 1). split; [left; reflexivity|]. cbn [fst snd]. unfold C. lia. }
  destruct (fown_write [(pp, N + 1)] s2' m2 m3 _ [(C + N, C + N + 1)] HB2 MC2 MU3 WM3 MI3) as (HB3 & MC3 & AO3).
  { constructor; [| constructor]. exists pp, (N + 1). split; [left; reflexivity|]. cbn [fst snd]. unfold C. lia. }
  { constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof (fown_apart _ s2' m2 HB2) as FA. cbn [fp_of map fst snd] in FA. pose proof (Forall_inv FA) as FA1.
  cbn [fst snd] in FA1.
  assert (JR3 : rw_cells psegs m3 (FR + 688) [CB 320 jr0]).
  { eapply rw_cells_transport; [exact JR2| exact MU3| exact WM3|]. cbn [cells_size csize disjoint_from].
    unfold C in *. lia. }
  assert (JS3 : rw_cells psegs m3 (FR + 528) [CB 128 jst]).
  { eapply rw_cells_transport; [exact JS2| exact MU3| exact WM3|]. cbn [cells_size csize disjoint_from].
    unfold C in *. lia. }
  assert (CSTR : cstr psegs m3 C name).
  { split.
    - unfold gz_bytes. rewrite map_app. apply bytes_at_app. split.
      + eapply bytes_at_agree; [exact CPB|]. intros x Hx. apply MU3. cbn [outside]. split; [| exact I].
        unfold zbytes in Hx. rewrite length_map in Hx. unfold C in *. lia.
      + unfold zbytes in *. rewrite length_map. replace (C + Z.of_nat (length name)) with (C + N) by lia.
        destruct NUL3 as [[_ NB] _]. cbn [cells_bytes cbytes app map] in NB |- *. exact NB.
    - rewrite Forall_forall. intros x Hx. rewrite Forall_forall in NAMER. pose proof (NAMER x Hx).
      destruct (Z.eq_dec x 0) as [->|NZ]; [| lia].
      exfalso. assert (EX : existsb (Z.eqb 0) name = true)
        by (apply existsb_exists; exists 0; split; [exact Hx| apply Z.eqb_refl]).
      rewrite E0 in EX. discriminate. }
  (* open(C, ..): the data's descriptor *)
  rewrite <- fpc_open.
  apply febindJ. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (OPENK (kx - wP - 1 * wC) rrm [(pp, N + 1)] pp (N + 1) name ltac:(fcost) ltac:(left; reflexivity) ltac:(lia))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s2' m3 HB3).
    - cbv beta. split; [reflexivity|]. split; [first [reflexivity| vm_compute; reflexivity]|].
      split; [exact CSTR|]. split; [unfold C in *; lia|]. split; [exact NSL|]. split; [unfold C in *; lia|].
      rewrite LD.
      eapply (acc_in_owned addr env _ _ _ _ _ _ _ pp (N + 1)); [exact LSO| exact (fesp _ s2' m3 HB3)| left; reflexivity|
                                                               unfold C; lia| unfold C; lia].
    - rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM2. }
  intros fd1 s4 ΣJ4 ms5 (POST & GLJ4).
  destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                    & m4 & -> & FRM4 & ENV4 & FRAME4 & KEEP4 & (OA & OR)).
  subst a0d. cbv beta in ENV4.
  destruct (fleaf_call _ [(pp, N + 1)] s2' s4 m3 m4 _ HB3 MC3 FRAME4 ENV4) as (HB4 & MC4 & AO4).
  pose proof (fretJ _ rrm ΣJ4 _ s4 m4 HB4 GLJ4 (kx - wP - 2 * wC) ltac:(fcost2)) as EGJ4.
  assert (JR4 : rw_cells psegs m4 (FR + 688) [CB 320 jr0])
    by (apply (fcarry0 m3 m4 _ _ AO4 JR3); cbn [cells_size csize]; lia).
  assert (JS4 : rw_cells psegs m4 (FR + 528) [CB 128 jst])
    by (apply (fcarry0 m3 m4 _ _ AO4 JS3); cbn [cells_size csize]; lia).
  assert (CSTR4 : cstr psegs m4 C name).
  { destruct CSTR as [CB0 CR0]. split; [| exact CR0].
    eapply bytes_at_agree; [exact CB0|].
    eapply keeps_agree_iv; [exact KEEP4| left; reflexivity| cbn [fst snd]; unfold C; lia|].
    cbn [fst snd]. unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold C in *. lia. }
  rewrite ret_pc_even by (unfold lffa_ret_o1; first [lia| reflexivity]).
  eapply mf_open1J with (kx := kx - wP - 2 * wC);
    [exact HB4| exact EGJ4| lia| exact HFU| reflexivity| exact NSL| exact MC4| exists jr0; exact JR4| exists jst; exact JS4
    | exact FRM4| exact N1| exact OR
                   | exact CSTR4| unfold rlen in *; lia| unfold C in *; lia| unfold C in *; lia].
Qed.

(** ** 10. [JK] The front (v6), the names "sys" / "proc": bcmp against the .rodata literal (F2s / ext_F2p call it),
    getcwd(FR + 512, 2) behind its shadow byte 2 (F3g), the errno test (F4e, __errno_location, F5r / F5m), else the
    path copy's malloc (F3m).  The plain v6 RtM2File's mf_cwd / mf_alloc, on the ASan frame *)

(** the model's name test (no section facts) *)
Lemma fa_sysproc_len : forall name : list Z, length name <> 3%nat -> length name <> 4%nat -> rt_sysproc name = false.
Proof.
  intros name H3 H4. unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec name [115; 121; 115]) as [->|_]; [exfalso; apply H3; reflexivity|].
  destruct (list_eq_dec Z.eq_dec name [112; 114; 111; 99]) as [->|_]; [exfalso; apply H4; reflexivity| reflexivity].
Qed.

Lemma fa_sysproc_3 : forall name : list Z, length name = 3%nat -> name <> [115; 121; 115] -> rt_sysproc name = false.
Proof.
  intros name H3 HNE. unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec name [115; 121; 115]) as [E|_]; [contradiction|].
  destruct (list_eq_dec Z.eq_dec name [112; 114; 111; 99]) as [->|_]; [cbn in H3; discriminate H3| reflexivity].
Qed.

Lemma fa_sysproc_4 : forall name : list Z, length name = 4%nat -> name <> [112; 114; 111; 99] -> rt_sysproc name = false.
Proof.
  intros name H4 HNE. unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec name [115; 121; 115]) as [->|_]; [cbn in H4; discriminate H4|].
  destruct (list_eq_dec Z.eq_dec name [112; 114; 111; 99]) as [E|_]; [contradiction| reflexivity].
Qed.

Lemma fa_sysproc_sys : rt_sysproc [115; 121; 115] = true.
Proof.
  unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec [115; 121; 115] [115; 121; 115]) as [_|NE]; [reflexivity| exfalso; apply NE; reflexivity].
Qed.

Lemma fa_sysproc_proc : rt_sysproc [112; 114; 111; 99] = true.
Proof.
  unfold rt_sysproc, leqb.
  destruct (list_eq_dec Z.eq_dec [112; 114; 111; 99] [115; 121; 115]) as [E|_]; [discriminate E|].
  destruct (list_eq_dec Z.eq_dec [112; 114; 111; 99] [112; 114; 111; 99]) as [_|NE];
    [reflexivity| exfalso; apply NE; reflexivity].
Qed.

(** the two .rodata literals bcmp reads (the image's own bytes) *)
Lemma fa_sys_bytes : forall m, mem_inv psegs m -> bytes_at psegs m lffa_sys (zbytes [115; 121; 115]).
Proof.
  intros m MI. unfold lffa_sys.
  apply ro_bytes_at; [exact MI| lia| cbn; lia|].
  unfold zbytes. cbn [map ro_bytes]. unfold ro_byte.
  refine (conj (conj _ _) (conj (conj _ _) (conj (conj _ _) I))); vm_compute; reflexivity.
Qed.

Lemma fa_proc_bytes : forall m, mem_inv psegs m -> bytes_at psegs m lffa_proc (zbytes [112; 114; 111; 99]).
Proof.
  intros m MI. unfold lffa_proc.
  apply ro_bytes_at; [exact MI| lia| cbn; lia|].
  unfold zbytes. cbn [map ro_bytes]. unfold ro_byte.
  refine (conj (conj _ _) (conj (conj _ _) (conj (conj _ _) (conj (conj _ _) I)))); vm_compute; reflexivity.
Qed.

(** UA_rt_entry_file's segment F3m at any non-zero bcmp answer (the segment's statement takes an int; bcmp's
    contract gives a word) *)
Lemma fa_f3m : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N0 : Z) (R : word),
    0 <= N0 < 2 ^ 63 -> bv_unsigned R <> 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_mp) sp gp tp t0 t1 t2 s0 s1 (wz (N0 + 1)) (wz 0) a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 (wz N0) s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 R a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz N0) s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_bc) fc None m (seg_rom psegs)).
Proof using EA_OK HAL0 HFAKE HFK HLEN HLOS HLOSP HN HP HPN.
  unfold lffa_ret_bc, lffa_ret_mp, lffa_malloc. intros until R. intros RN RR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep. try (rewrite (lffa_np1 N0) by lia); cbn [Z.b2z]; rewrite ?Z.add_0_r.
  apply evt_done. reflexivity.
Qed.

(** the getcwd test's two model branches, at JM *)
Lemma fcw_falseJ : forall (name : list Z) (k : bool -> @M St unit) s Q Σ ms,
  rt_sysproc name = false -> JMs (k true) s Q Σ ms ->
  JMs (e_bind e (if rt_sysproc name then e_getcwd e else e_ret e true) k) s Q Σ ms.
Proof.
  intros name k s Q Σ ms H HK. rewrite H. cbv iota. apply febindJ. apply feretJ.
  apply evt_done. exact HK.
Qed.

Lemma fcw_trueJ : forall (name : list Z) (k : bool -> @M St unit) s Q Σ ms,
  rt_sysproc name = true -> JMs (e_bind e (e_getcwd e) k) s Q Σ ms ->
  JMs (e_bind e (if rt_sysproc name then e_getcwd e else e_ret e true) k) s Q Σ ms.
Proof. intros name k s Q Σ ms H HK. rewrite H. exact HK. Qed.

(** the path copy's malloc call (F2m / F3m / F5m end there) leads to the return: [mf_copy]'s statement, for any
    program [KC] *)
Definition fmalloc_okJ (fuel : nat) (KC : @M St unit) : Prop :=
  forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s6 s8 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (s : St) (m : mem) jr (Σ : RT_iface.rts RT) (kx : Z),
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + wP + rpmax + nmd + 2 * Z.of_nat fuel * wL + 19 * wC <= kx ->
  fcells m jr -> (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) ->
  (exists j : list byte, rw_cells psegs m (FR + 528) [CB 128 j]) -> frm0 fc ->
  JMs KC s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_mp) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (N + 1)) (wz 0) a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz FK) (wz SHB) s6 (wz N) s8 (wz P) s10 (wz FR) t3 t4 t5 t6)
        Fr (wz lffa_malloc) fc None m (seg_rom psegs)).

Lemma fmalloc_copyJ : forall (fuel : nat), (fuel <= fuelB)%nat -> 1 <= N ->
  existsb (Z.eqb 47) (map (fun b => bv_unsigned b) rest) = false ->
  existsb (Z.eqb 0) (map (fun b => bv_unsigned b) rest) = false ->
  fmalloc_okJ fuel (e_bind e (xmalloc e (rlen (map (fun b => bv_unsigned b) rest) + 1)) (fun pp =>
               e_bind e (e_open e (map (fun b => bv_unsigned b) rest)) (fun fd1 =>
               if fd1 <? 0 then e_free e pp else
               e_bind e (e_fstat e fd1) (fun st1 =>
               if negb st1 then e_bind e (e_close e fd1) (fun _ => e_free e pp)
               else e_bind e (e_open e (map (fun b => bv_unsigned b) rest)) (fun fd2 =>
                 e_bind e (e_free e pp) (fun _ =>
                 if fd2 <? 0 then e_close e fd1
                 else e_bind e (e_fstat e fd2) (fun st2 =>
                        if negb st2 then e_bind e (e_close e fd1) (fun _ => e_close e fd2)
                        else mfile_runA fuel fd1 fd2))))))).
Proof.
  intros fuel HFU N1 E47 E0 t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s6 s8 s10 t3 t4 t5 t6 Fr fc s m jr Σ kx HB EG KX MC JR JS FRM.
  exact (mf_copyJ fuel t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s6 s8 s10 t3 t4 t5 t6 Fr fc s m jr Σ kx HB EG KX HFU E47 MC JR JS
           FRM N1 E0).
Qed.

(** errno's 4-byte cell, 4-aligned: its shadow byte passes the walk's partial-granule test *)
Lemma fchk4_of_acc : forall (m : mem) A, acc psegs m A 4 -> 0 <= A -> A mod 4 = 0 ->
  exists b, ro_cells psegs m (Z.shiftr A 3 + SHB) [C1 b] /\ lffa_chk4 b A.
Proof.
  intros m A AC A0 A4.
  destruct (acc_cell psegs m A 4 3 AC ltac:(lia) ltac:(lia)) as (b & RB & OK).
  assert (SH : Z.shiftr (A + 3) 3 = Z.shiftr A 3).
  { rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  rewrite SH in RB. exists b. split; [exact RB|].
  unfold lffa_chk4. unfold sh_ok in OK.
  destruct OK as [B0|(B1 & B2)]; [left; exact B0| right].
  split; [lia| Z.div_mod_to_equations; lia].
Qed.

(** getcwd(FR + 512, 2) from its call (F3g wrote the buffer's shadow byte 2), then F4r (a buffer: the exit) or F4e,
    __errno_location, F5r (another errno: the exit) / F5m (ERANGE: the path copy's malloc, [KC]) *)
Lemma mf_cwdJ : forall (fuel : nat) (KC : @M St unit) (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s6 s8 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) jr (j2 : list byte) (Σ : RT_iface.rts RT) (kx : Z),
  fmalloc_okJ fuel KC -> 1 <= N ->
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + wP + rpmax + nmd + 2 * Z.of_nat fuel * wL + 21 * wC <= kx ->
  fcells m jr -> rw_cells psegs m (FR + 512) [CB 2 j2] ->
  (exists j : list byte, rw_cells psegs m (FR + 528) [CB 128 j]) ->
  (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) ->
  rw_cells psegs m (shad FR + 64) [C1 (Z_to_bv 8 2)] -> frm0 fc ->
  JMs (e_bind e (e_getcwd e) (fun cw => if negb cw then e_ret e tt else KC)) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_gc) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 512)) (wz 2) a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz FK) (wz SHB) s6 (wz N) s8 (wz P) s10 (wz FR) t3 t4 t5 t6)
        Fr (wz lffa_getcwd) fc None m (seg_rom psegs)).
Proof.
  intros fuel KC t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s6 s8 s10 t3 t4 t5 t6 Fr fc s m jr j2 Σ kx KOK N1 HB EGJ0 KX MC J2 [jst JST] [jr0 JR0]
    SH2 FRM.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as GM.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  pose proof LAWS as (L_mi & _).
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR)
    by (destruct ARMG as [(_ & _ & LF)|(_ & _ & LF & _ & H)]; [left; lia| exact H]).
  assert (DSH : P + N <= shad FR \/ shad FR + 86 <= P).
  { destruct (fin_frsh _ s m HB) as [N0|[H|H]]; [lia| left; lia| right; lia]. }
  (* getcwd(FR + 512, 2): the buffer is addressable for its 2 bytes (shadow byte 2) *)
  assert (ACB : acc psegs m (FR + 512) 2).
  { apply acc_ushadow; [Z.div_mod_to_equations; lia| lia| lia|].
    replace (shad (FR + 512)) with (shad FR + 64) by (replace (FR + 512) with (FR + 8 * 64) by lia; rewrite fshad_add; lia).
    destruct SH2 as [[_ Hb] _]. cbn [cells_bytes cbytes app] in Hb.
    assert (U2 : ushadow 2 = [Z_to_bv 8 2]) by (vm_compute; reflexivity).
    rewrite U2. exact Hb. }
  rewrite <- fpc_getcwd.
  apply febindJ. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (GETCWDK kx rrm [] (FR + 512) ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [exists j2; exact J2|].
      split; [exact (fcl_at _ s m HB (FR + 512) 2 ltac:(lia) ltac:(lia) ltac:(lia))|].
      (*            (    F2): the held slot, as the memchr calls give it *)
      split; [exact (fs_heldK _ _ _ HB)| exact ACB].
    - rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros cw s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (x & EX & (j2' & J2') & XB & CW & XACC)).
  cbv beta in ENV1.
  destruct (fblk_call _ [] s s1 m m1 (FR + 512) 2 _ jr HB MC FRAME1 ENV1 ltac:(lia) ltac:(lia) ltac:(lia) J2'
              ltac:(cbn [cells_size csize]; lia)) as (HB1 & MC1 & AO1).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  assert (JS1 : rw_cells psegs m1 (FR + 528) [CB 128 jst]).
  { apply (fcarryX _ m m1 _ _ AO1 JST); cbn [cells_size csize]; [lia| lia|].
    cbn [disjoint_from]. split; [lia| exact I]. }
  assert (JR1 : rw_cells psegs m1 (FR + 688) [CB 320 jr0]).
  { apply (fcarryX _ m m1 _ _ AO1 JR0); cbn [cells_size csize]; [lia| lia|].
    cbn [disjoint_from]. split; [lia| exact I]. }
  pose proof (bv_unsigned_in_range 64 a0b) as A0R. unfold bv_modulus in A0R. change (2 ^ Z.of_N 64) with (2 ^ 64) in A0R.
  rewrite ret_pc_even by (unfold lffa_ret_gc; first [lia| reflexivity]).
  destruct (fsh_piece m1 _ 64 1 MC1 ltac:(lia)) as [jb J64]. destruct (fcb1_c1 m1 _ _ J64) as [b64 B64].
  pose proof MC1 as (_ & (x0 & HD1) & _ & _ & _ & J134 & _).
  cbv beta.
  destruct (Z.eq_dec (bv_unsigned a0b) 0) as [A0|A0].
  - (* getcwd answered NULL: F4e, on to __errno_location() *)
    assert (A0Z : a0b = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0b), A0; reflexivity).
    subst a0b.
    pose proof (XACC eq_refl) as XA1.
    pose proof (XB eq_refl) as XR.
    pose proof (bv_unsigned_in_range 64 x) as XRg. unfold bv_modulus in XRg. change (2 ^ Z.of_N 64) with (2 ^ 64) in XRg.
    pose proof lffa_f4e_proof as F4E. unfold lffa_f4e_stmt in F4E.
    eapply wsJ_evt.
    { apply (F4E (wz lffa_ret_gc) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               s2 (wz (shad FR)) (wz FK) (wz SHB) s6 (wz N) s8 (wz P) s10 (wz FR) t3b t4b t5b t6b Fb fcb m1). }
    intros ms2 ->.
    (* __errno_location(): a leaf; the errno cell keeps getcwd's value *)
    rewrite <- fpc_errno.
      apply fttJ. apply fbindJ'. eapply JM_mono.
      { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
                 (ERRNOK (kx - 1 * wC) rrm [] x ltac:(fcost))).
        - eapply fespJ; eassumption.
- exact (fesp _ s1 m1 HB1).
      - cbv beta. split; [exact EX| exact XA1].
      - rewrite USP. lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
      intros [] s2' ΣJ2 ms3 (POST & GLJ2).
destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (EA0 & EX2 & XA2)).
    subst a0c. cbv beta in ENV2.
      destruct (fleaf_call _ [] s1 s2' m1 m2 jr HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
      pose proof (fretJ _ rrm ΣJ2 _ s2' m2 HB2 GLJ2 (kx - 2 * wC) ltac:(fcost2)) as EGJ2.
assert (JS2 : rw_cells psegs m2 (FR + 528) [CB 128 jst])
      by (apply (fcarry0 m1 m2 _ _ AO2 JS1); cbn [cells_size csize]; lia).
    assert (JR2 : rw_cells psegs m2 (FR + 688) [CB 320 jr0])
      by (apply (fcarry0 m1 m2 _ _ AO2 JR1); cbn [cells_size csize]; lia).
    rewrite ret_pc_even by (unfold lffa_ret_er; first [lia| reflexivity]).
    pose proof EA_OK as (EA0 & EA4 & EAB).
    destruct (fchk4_of_acc m2 EA XA2 ltac:(lia) EA4) as (bE & BE & CKE).
    assert (ROX : ro_cells psegs m2 EA [C4 (wz (bv_unsigned x))]) by (rewrite Z_to_bv_bv_unsigned; exact (proj1 EX2)).
    destruct (fsh_piece m2 _ 64 1 MC2 ltac:(lia)) as [jb2 J642]. destruct (fcb1_c1 m2 _ _ J642) as [b642 B642].
    pose proof MC2 as (_ & (x02 & HD2) & _ & _ & _ & J1342 & _).
    destruct (Z.eq_dec (bv_unsigned x) lffa_erange) as [X34|X34].
    + (* errno is ERANGE (the working directory is not the root): F5m, on to malloc(N + 1) *)
      assert (CWT : cw = true).
      { apply CW. split; [reflexivity|]. rewrite <- (Z_to_bv_bv_unsigned x), X34. reflexivity. }
      subst cw. cbn [negb].
      pose proof lffa_f5m_proof as F5M. unfold lffa_f5m_stmt in F5M.
      eapply wsJ_evt.
      { apply (F5M (wz lffa_ret_er) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 s2 (wz FK) s6 s8 (wz P) s10 (wz FR) t3c t4c t5c t6c bE b642 Fc fcc m2 FR N EA);
          [exact GM| lia| lia| exact EA4| exact BE| exact CKE| rewrite <- X34; exact ROX| lia| exact B642
          | exact (L_mi _ _ _ _ _ _ _ (proj1 HB2))]. }
      intros ms4 (a2d & m3 & -> & B643 & MU3 & WM3 & MI3).
        pose proof (fwriteJ (kx - 2 * wC) rrm ΣJ2 [] s2' m2 m3 [(shad FR + 64, shad FR + 65)] [] HB2 EGJ2
                      ltac:(rewrite app_nil_r; exact MU3) WM3 MI3 ltac:(constructor; [cbn [fst snd]; lia| constructor])
                      ltac:(constructor)) as EGJ2w.
        destruct (fwrite [] s2' m2 m3 [(shad FR + 64, shad FR + 65)] [] HB2) as [HB3 AO3].
{ rewrite app_nil_r. exact MU3. }
      { exact WM3. }
      { exact MI3. }
      { constructor; [cbn [fst snd]; lia| constructor]. }
      { constructor. }
      assert (MC3 : fcells m3 jr).
      { apply (fcells_shw m2 m3 jr [(shad FR + 64, shad FR + 65)] MC2 MU3 WM3 AO3); [| exact DSH].
        constructor; [cbn [fst snd]; lia| constructor]. }
      assert (JS3 : rw_cells psegs m3 (FR + 528) [CB 128 jst]).
      { eapply rw_cells_transport; [exact JS2| exact MU3| exact WM3|]. cbn [cells_size csize disjoint_from]. lia. }
      assert (JR3 : rw_cells psegs m3 (FR + 688) [CB 320 jr0]).
      { eapply rw_cells_transport; [exact JR2| exact MU3| exact WM3|]. cbn [cells_size csize disjoint_from]. lia. }
        exact (KOK t0c t1c t2c a2d a3c a4c a5c a6c a7c s2 s6 s8 s10 t3c t4c t5c t6c Fc fcc s2' m3 jr ΣJ2 (kx - 2 * wC)
                 HB3 EGJ2w ltac:(lia) MC3
(ex_intro _ jr0 JR3) (ex_intro _ jst JS3) FRM2).
    + (* another errno: F5r, the exit *)
      assert (CWF : cw = false).
      { destruct cw; [| reflexivity]. exfalso. apply X34. destruct (proj1 CW eq_refl) as [_ X3].
        rewrite X3. reflexivity. }
      subst cw. cbn [negb].
      apply feretJ. apply evt_done.
      pose proof lffa_f5r_proof as F5R. unfold lffa_f5r_stmt in F5R.
      eapply evt_cut.
      { apply (F5R (wz lffa_ret_er) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 s2 s6 (wz N) s8 (wz P) s10 (wz FK) t3c t4c t5c t6c x02 bE b642 (repeat z8 54) Fc fcc m2 FR EA
                 (bv_unsigned x));
          [exact GM| lia| lia| exact EA4| exact BE| exact CKE| exact ROX| lia| exact X34| exact B642| exact J1342
          | exact HD2| exact (L_mi _ _ _ _ _ _ _ (proj1 HB2))]. }
      intros ms' (a2' & m' & -> & _ & _ & _ & MU & WM & MI').
      rewrite fFKu.
        eapply (fexit_wJ s2' m2 m' ΣJ2 (kx - 2 * wC) jr [(shad FR + 64, shad FR + 65); (shad FR + 134, shad FR + 188)]); fxw.
- (* getcwd answered the buffer (the working directory is the root): F4r, the exit *)
    assert (CWF : cw = false).
    { destruct cw; [| reflexivity]. exfalso. apply A0. destruct (proj1 CW eq_refl) as [X0 _].
      rewrite X0. reflexivity. }
    subst cw. cbn [negb].
    apply feretJ. apply evt_done.
    pose proof lffa_f4r_proof as F4R. unfold lffa_f4r_stmt in F4R.
    eapply evt_cut.
    { rewrite <- (Z_to_bv_bv_unsigned a0b).
      apply (F4R (wz lffa_ret_gc) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               s2 (wz SHB) s6 (wz N) s8 (wz P) s10 (wz FK) t3b t4b t5b t6b x0 b64 (repeat z8 54) Fb fcb m1 FR
               (bv_unsigned a0b));
        [exact GM| lia| exact B64| exact J134| exact HD1| exact (L_mi _ _ _ _ _ _ _ (proj1 HB1))]. }
    intros ms' (m' & -> & _ & _ & _ & MU & WM & MI').
    rewrite fFKu.
      eapply (fexit_wJ s1 m1 m' ΣJ1 (kx - 1 * wC) jr [(shad FR + 64, shad FR + 65); (shad FR + 134, shad FR + 188)]); fxw.
Qed.

(** bcmp(name, LIT, K) from its call (F2s: "sys", 3; ext_F2p: "proc", 4); equal: F3g, getcwd ([mf_cwd]); else F3m
    and the path copy's malloc ([KC]) *)
Lemma mf_bcmpJ : forall (fuel : nat) (KC : @M St unit) (K LIT : Z) (lit : list Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 s2 s6 s8 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem) jr
    (Σ : RT_iface.rts RT) (kx : Z),
  fmalloc_okJ fuel KC -> N = K ->
  ((K = 3 /\ LIT = lffa_sys /\ lit = [115; 121; 115]) \/ (K = 4 /\ LIT = lffa_proc /\ lit = [112; 114; 111; 99])) ->
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + wP + rpmax + nmd + 2 * Z.of_nat fuel * wL + 22 * wC <= kx ->
  fcells m jr ->
  (exists j : list byte, rw_cells psegs m (FR + 512) [CB 2 j]) ->
  (exists j : list byte, rw_cells psegs m (FR + 528) [CB 128 j]) ->
  (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) -> frm0 fc ->
  JMs (e_bind e (if rt_sysproc (map (fun b => bv_unsigned b) rest) then e_getcwd e else e_ret e true)
                 (fun cw => if negb cw then e_ret e tt else KC)) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_bc) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz P) (wz LIT) (wz K) a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz FK) (wz SHB) s6 (wz N) s8 (wz P) s10 (wz FR) t3 t4 t5 t6)
        Fr (wz lffa_bcmp) fc None m (seg_rom psegs)).
Proof.
  intros fuel KC K LIT lit t0 t1 t2 a3 a4 a5 a6 a7 s2 s6 s8 s10 t3 t4 t5 t6 Fr fc s m jr Σ kx KOK NK KL HB EGJ0 KX MC [j2 J2] [jst JST]
    [jr0 JR0] FRM.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as GM.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  pose proof LAWS as (L_mi & _).
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR)
    by (destruct ARMG as [(_ & _ & LF)|(_ & _ & LF & _ & H)]; [left; lia| exact H]).
  set (name := map (fun b => bv_unsigned b) rest) in *.
  assert (NAMEL : Z.of_nat (length name) = N) by (unfold name; rewrite length_map; lia).
  assert (NAMER : Forall (fun x => 0 <= x < 256) name) by apply ws_bytes_rng.
  assert (LITL : length lit = length name) by (destruct KL as [(-> & _ & ->)|(-> & _ & ->)]; cbn [length]; lia).
  assert (LITR : Forall (fun x => 0 <= x < 256) lit)
    by (destruct KL as [(_ & _ & ->)|(_ & _ & ->)]; repeat constructor; lia).
  pose proof HB as (E0 & _ & _ & CL0 & AC0 & _).
  pose proof MC as (TOP & _ & _ & _ & _ & _ & _ & DAT).
  pose proof (L_mi _ _ _ _ _ _ _ E0) as MI0.
  assert (BLIT : bytes_at psegs m LIT (zbytes lit)).
  { destruct KL as [(_ & -> & ->)|(_ & -> & ->)]; [exact (fa_sys_bytes m MI0)| exact (fa_proc_bytes m MI0)]. }
  assert (ALIT : acc psegs m LIT (Z.of_nat (length lit))).
  { pose proof (LLIT c s m [] (wz fsp) tp lo (fesp _ s m HB)) as (LS & LP).
    destruct KL as [(_ & -> & ->)|(_ & -> & ->)]; [exact LS| exact LP]. }
  (* bcmp(name, LIT, K): a leaf, zero exactly when the name is the literal *)
  rewrite <- fpc_bcmp.
  apply fttJ. apply fbindJ'. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (MEMCMPK kx rrm [] P LIT name lit ltac:(fcost) (eq_sym LITL))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite NAMEL, NK; reflexivity|].
      (* r-cf4: a nonempty compare within the range check; the name the caller's (slot held), the literal *)
      split; [rewrite NAMEL, NK; destruct KL as [(-> & _)|(-> & _)]; lia|].
      split; [rewrite NAMEL, NK; destruct KL as [(-> & _)|(-> & _)]; lia|].
      split; [unfold RtM2FileDefsJK.fcmp_rngJK; left; split;
              [rewrite NAMEL; pose proof HB as (_ & _ & _ & CLx & _); eapply L_cmono; [exact CLx| rewrite USP; lia]
              | exact (fs_heldK _ _ _ HB)]|].
      split; [unfold RtM2FileDefsJK.fcmp_rngJK; right; right;
              destruct KL as [(-> & -> & ->)|(-> & -> & ->)];
              (split; [first [left; reflexivity| right; reflexivity]| apply Z.leb_le; vm_compute; reflexivity])|].
      split; [unfold name; rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT|].
      split; [exact BLIT|]. split; [exact NAMER|]. split; [exact LITR|].
      split; [rewrite NAMEL; exact AC0| exact ALIT].
    - rewrite USP. pose proof (HCS RCMemcmp). lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & MRx).
  cbv beta in ENV1, MRx.
  destruct (fleaf_call _ [] s s1 m m1 jr HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  assert (J21 : rw_cells psegs m1 (FR + 512) [CB 2 j2])
    by (apply (fcarry0 m m1 _ _ AO1 J2); cbn [cells_size csize]; lia).
  assert (JS1 : rw_cells psegs m1 (FR + 528) [CB 128 jst])
    by (apply (fcarry0 m m1 _ _ AO1 JST); cbn [cells_size csize]; lia).
  assert (JR1 : rw_cells psegs m1 (FR + 688) [CB 320 jr0])
    by (apply (fcarry0 m m1 _ _ AO1 JR0); cbn [cells_size csize]; lia).
  rewrite ret_pc_even by (unfold lffa_ret_bc; first [lia| reflexivity]).
  cbv beta.
  destruct (Z.eq_dec (bv_unsigned a0b) 0) as [A0|A0].
  - (* the name is "sys" / "proc": F3g, getcwd's buffer shadow byte := 2, on to getcwd(FR + 512, 2) *)
    assert (NL : name = lit) by (apply MRx; exact A0).
    assert (SP : rt_sysproc name = true)
      by (rewrite NL; destruct KL as [(_ & _ & ->)|(_ & _ & ->)]; [exact fa_sysproc_sys| exact fa_sysproc_proc]).
      apply (fcw_trueJ name _ s1 _ _ _ SP).
assert (A0Z : a0b = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0b), A0; reflexivity).
    subst a0b.
    destruct (fsh_piece m1 _ 64 1 MC1 ltac:(lia)) as [jb J64]. destruct (fcb1_c1 m1 _ _ J64) as [b64 B64].
    pose proof MC1 as (TOP1 & _).
    pose proof (ftop_rd m1 TOP1) as (_ & S16 & _).
    pose proof lffa_f3g_proof as F3G. unfold lffa_f3g_stmt in F3G.
    eapply wsJ_evt.
    { apply (F3G (wz lffa_ret_bc) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               s2 (wz FK) (wz SHB) s6 (wz N) s8 (wz P) s10 (wz FR) t3b t4b t5b t6b b64 Fb fcb m1 FR);
        [exact GM| rewrite US1; exact S16| exact B64| exact (L_mi _ _ _ _ _ _ _ (proj1 HB1))]. }
    intros ms2 (m2 & -> & SH2 & MU2 & WM2 & MI2).
      pose proof (fwriteJ (kx - 1 * wC) rrm ΣJ1 [] s1 m1 m2 [(shad FR + 64, shad FR + 65)] [] HB1 EGJ1
                    ltac:(rewrite app_nil_r; exact MU2) WM2 MI2 ltac:(constructor; [cbn [fst snd]; lia| constructor])
                    ltac:(constructor)) as EGJ1w.
      destruct (fwrite [] s1 m1 m2 [(shad FR + 64, shad FR + 65)] [] HB1) as [HB2 AO2].
{ rewrite app_nil_r. exact MU2. }
    { exact WM2. }
    { exact MI2. }
    { constructor; [cbn [fst snd]; lia| constructor]. }
    { constructor. }
    assert (DSH : P + N <= shad FR \/ shad FR + 86 <= P).
    { destruct (fin_frsh _ s1 m1 HB1) as [N0|[H|H]]; [lia| left; lia| right; lia]. }
    assert (MC2 : fcells m2 jr).
    { apply (fcells_shw m1 m2 jr [(shad FR + 64, shad FR + 65)] MC1 MU2 WM2 AO2); [| exact DSH].
      constructor; [cbn [fst snd]; lia| constructor]. }
    assert (J22 : rw_cells psegs m2 (FR + 512) [CB 2 j2]).
    { eapply rw_cells_transport; [exact J21| exact MU2| exact WM2|]. cbn [cells_size csize disjoint_from]. lia. }
    assert (JS2 : rw_cells psegs m2 (FR + 528) [CB 128 jst]).
    { eapply rw_cells_transport; [exact JS1| exact MU2| exact WM2|]. cbn [cells_size csize disjoint_from]. lia. }
    assert (JR2 : rw_cells psegs m2 (FR + 688) [CB 320 jr0]).
    { eapply rw_cells_transport; [exact JR1| exact MU2| exact WM2|]. cbn [cells_size csize disjoint_from]. lia. }
      exact (mf_cwdJ fuel KC t0b t1b t2b a2b a3b a4b a5b a6b a7b s2 s6 s8 s10 t3b t4b t5b t6b Fb fcb s1 m2 jr j2 ΣJ1
               (kx - 1 * wC) KOK ltac:(lia) HB2 EGJ1w ltac:(lia) MC2 J22 (ex_intro _ jst JS2) (ex_intro _ jr0 JR2) SH2 FRM1).
  - (* another name: F3m, on to malloc(N + 1) *)
    assert (NL : name <> lit) by (intros H; apply A0; apply MRx; exact H).
    assert (SP : rt_sysproc name = false).
    { destruct KL as [(K3 & _ & ->)|(K4 & _ & ->)].
      - apply fa_sysproc_3; [lia| exact NL].
      - apply fa_sysproc_4; [lia| exact NL]. }
      apply (fcw_falseJ name _ s1 _ _ _ SP). cbn [negb].
eapply wsJ_evt.
    { apply (fa_f3m (wz lffa_ret_bc) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               s2 (wz (shad FR)) (wz FK) (wz SHB) s6 s8 (wz P) s10 (wz FR) t3b t4b t5b t6b Fb fcb m1 N a0b);
        [lia| exact A0]. }
    intros ms2 ->.
      exact (KOK t0b t1b t2b a2b a3b a4b a5b a6b a7b s2 s6 s8 s10 t3b t4b t5b t6b Fb fcb s1 m1 jr ΣJ1 (kx - 1 * wC)
               HB1 EGJ1 ltac:(lia) MC1
(ex_intro _ jr0 JR1) (ex_intro _ jst JS1) FRM1).
Qed.

(** ** 11. [JK] The front (v6), from the mode dispatch: Df0w (no name: the release, the return) or Df, the two memchr
    (F1r / F1c, F2r / F2s / ext_F2p / F2m), then [mf_bcmp] or the path copy's malloc *)

(** the locals at S1 + 56: the plan, the slot x64, the cursor and its length (lfa_df / lfa_df0w read them) *)
Lemma fa_top56 : forall m, ftop m ->
  ro_cells psegs m (S1 + 56) [C8 (wz (FR + 1072)); C8 x64; C8 (wz P); C8 (wz N)].
Proof.
  intros m H. unfold RtM2FileA.ftop, lfa_top_end in H.
  change (CB 8 jA :: C8 (wz (FR + 688)) :: C8 (wz (FR + 512)) :: C8 (wz (FR + 528)) :: C8 (wz (FR + 416))
            :: C8 (wz (FR + 480)) :: C8 (wz (FR + 1120)) :: C8 (wz (FR + 1072)) :: C8 x64 :: C8 (wz P) :: C8 (wz N)
            :: CB (Z.to_nat (bv_unsigned sp0 - 192 - S1)) jg :: fsv)
    with ([CB 8 jA; C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416));
           C8 (wz (FR + 480)); C8 (wz (FR + 1120))]
          ++ [C8 (wz (FR + 1072)); C8 x64; C8 (wz P); C8 (wz N)]
          ++ (CB (Z.to_nat (bv_unsigned sp0 - 192 - S1)) jg :: fsv)) in H.
  apply rwc_app in H. destruct H as [_ H]. apply rwc_app in H. destruct H as [H56 _].
  cbn [cells_size csize] in H56.
  eapply roc_eq; [exact (proj1 H56)| lia].
Qed.

(** the frame's 196 shadow bytes as the dispatch leaves them (m3a_sh_in): fcells' shadow pieces *)
Lemma fa_sh_cells : forall m, rw_cells psegs m (shad FR) m3a_sh_cells ->
  (exists j : list byte, rw_cells psegs m (shad FR) [CB 195 j])
  /\ (exists j : list byte, rw_cells psegs m (shad FR) [CB 196 j])
  /\ rw_cells psegs m (shad FR + 134) [CB 54 (repeat z8 54)]
  /\ rw_cells psegs m (shad FR + 86) [CB 40 (firstn 40 (skipn 86 m3a_sh_in))].
Proof.
  intros m H. unfold m3a_sh_cells in H. apply lfa_c1_to_cb in H.
  assert (L : length m3a_sh_in = 196%nat) by (vm_compute; reflexivity).
  rewrite L in H.
  split.
  { exists (firstn 195 (skipn 0 m3a_sh_in)).
    pose proof (rwc_cut m (shad FR) 196 m3a_sh_in 0 195 H ltac:(lia)) as R.
    cbn [Z.of_nat] in R. rewrite Z.add_0_r in R. exact R. }
  split; [exists m3a_sh_in; exact H|].
  split.
  - pose proof (rwc_cut m (shad FR) 196 m3a_sh_in 134 54 H ltac:(lia)) as R.
    assert (Z54 : firstn 54 (skipn 134 m3a_sh_in) = repeat z8 54) by (vm_compute; reflexivity).
    rewrite Z54 in R. exact R.
  - exact (rwc_cut m (shad FR) 196 m3a_sh_in 86 40 H ltac:(lia)).
Qed.

(** a memchr answer found in the name: the model's existsb test *)
Lemma fa_exb_true : forall (k : Z) (name : list Z), In k name -> existsb (Z.eqb k) name = true.
Proof. intros k name H. apply existsb_exists. exists k. split; [exact H| apply Z.eqb_refl]. Qed.

Lemma fa_exb_false : forall (k : Z) (name : list Z), ~ In k name -> existsb (Z.eqb k) name = false.
Proof.
  intros k name H. destruct (existsb (Z.eqb k) name) eqn:EB; [| reflexivity]. exfalso. apply H.
  apply existsb_exists in EB as (x & Hx & Ex). apply Z.eqb_eq in Ex. subst x. exact Hx.
Qed.

(** a non-zero memchr answer: the byte is in the name (In is decidable on Z) *)
Lemma fa_in_of : forall (k : Z) (name : list Z) (w : Z), (w = 0 <-> ~ In k name) -> w <> 0 -> In k name.
Proof.
  intros k name w H W. destruct (in_dec Z.eq_dec k name) as [I|NI]; [exact I| exfalso; apply W; apply H; exact NI].
Qed.

(** the name checks, from the first memchr's call (lfa_df leaves it): memchr(P, '/', N) (F1r: the exit / F1c),
    memchr(P, 0, N) (F2r: the exit / F2s, ext_F2p: bcmp / F2m: the path copy's malloc) *)
Lemma mf_namesJ : forall (fuel : nat) (t0 t1 t2 a3 a4 a5 a6 a7 s2 s8 t3 t4 t5 t6 : word) (Fr : bvmap 5 word)
    (fc : bv 32) (s : St) (m : mem) jr (Σ : RT_iface.rts RT) (kx : Z),
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + wP + rpmax + nmd + 2 * Z.of_nat fuel * wL + 24 * wC <= kx ->
  (fuel <= fuelB)%nat -> fcells m jr -> (exists j : list byte, rw_cells psegs m (FR + 512) [CB 2 j]) ->
  (exists j : list byte, rw_cells psegs m (FR + 528) [CB 128 j]) ->
  (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) -> frm0 fc -> 1 <= N -> 0 < P ->
  JMs (mstream_file e z pl fuel (map (fun b => bv_unsigned b) rest)) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_mc1) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz P) (wz 47) (wz N) a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz FK) (wz SHB) (wz (FR + 32)) (wz N) s8 (wz P) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
        Fr (wz RTA_MEMCHR) fc None m (seg_rom psegs)).
Proof.
  intros fuel t0 t1 t2 a3 a4 a5 a6 a7 s2 s8 t3 t4 t5 t6 Fr fc s m jr Σ kx HB EGJ0 KX HFU MC [j2 J2] [jst JST] [jr0 JR0] FRM N1 P0.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as GM.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  pose proof LAWS as (L_mi & _).
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.
  set (name := map (fun b => bv_unsigned b) rest) in *.
  assert (NAMEL : Z.of_nat (length name) = N) by (unfold name; rewrite length_map; lia).
  assert (NAMER : Forall (fun x => 0 <= x < 256) name) by apply ws_bytes_rng.
  pose proof HB as (E0 & _ & _ & CL0 & AC0 & _).
  pose proof MC as (_ & _ & _ & _ & _ & _ & _ & DAT).
  assert (BN : bytes_at psegs m P (zbytes name)) by (unfold name; rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT).
  unfold mstream_file.
  replace (rlen name =? 0) with false by (symmetry; apply Z.eqb_neq; unfold rlen; lia).
  cbn [orb].
  (* memchr(P, '/', N) *)
  apply fttJ. apply fbindJ'. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (MEMCHRK kx rrm [] P 47 name ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite NAMEL; reflexivity|].
      split; [exact BN|].
      split; [rewrite NAMEL; pose proof HB as (_ & _ & _ & CLx & _); eapply L_cmono; [exact CLx| rewrite USP; lia]|].
      split; [lia|]. split; [exact (fs_heldK _ _ _ HB)|]. split; [exact NAMER|]. split; [lia|]. split; [lia|]. rewrite NAMEL. exact AC0.
    - rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (MA & MRx)).
  cbv beta in ENV1.
  destruct (fleaf_call _ [] s s1 m m1 jr HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  assert (J21 : rw_cells psegs m1 (FR + 512) [CB 2 j2])
    by (apply (fcarry0 m m1 _ _ AO1 J2); cbn [cells_size csize]; lia).
  assert (JS1 : rw_cells psegs m1 (FR + 528) [CB 128 jst])
    by (apply (fcarry0 m m1 _ _ AO1 JST); cbn [cells_size csize]; lia).
  assert (JR1 : rw_cells psegs m1 (FR + 688) [CB 320 jr0])
    by (apply (fcarry0 m m1 _ _ AO1 JR0); cbn [cells_size csize]; lia).
  rewrite ret_pc_even by (unfold lffa_ret_mc1; first [lia| reflexivity]).
  pose proof (bv_unsigned_in_range 64 a0b) as A0R. unfold bv_modulus in A0R. change (2 ^ Z.of_N 64) with (2 ^ 64) in A0R.
  pose proof MC1 as (_ & (x0 & HD1) & _ & _ & _ & J134 & _).
  cbv beta.
  destruct (Z.eq_dec (bv_unsigned a0b) 0) as [A0|A0].
  - (* no '/': F1c, on to memchr(P, 0, N) *)
    pose proof (fa_exb_false 47 name (proj1 MRx A0)) as E47.
    rewrite E47. cbn [orb].
    assert (A0Z : a0b = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0b), A0; reflexivity).
    clear MA. subst a0b.
    pose proof lffa_f1c_proof as F1C. unfold lffa_f1c_stmt in F1C.
    eapply wsJ_evt.
    { apply (F1C (wz lffa_ret_mc1) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               s2 (wz (shad FR)) (wz FK) (wz SHB) (wz (FR + 32)) s8 (wz (FR + 448)) (wz FR) t3b t4b t5b t6b
               Fb fcb m1 N P). }
    intros ms2 ->.
    pose proof HB1 as (E1 & _ & _ & _ & AC1 & _).
    pose proof MC1 as (_ & _ & _ & _ & _ & _ & _ & DAT1).
    assert (BN1 : bytes_at psegs m1 P (zbytes name))
      by (unfold name; rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT1).
    rewrite <- fpc_memchr.
      apply fttJ. apply fbindJ'. eapply JM_mono.
      { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
                 (MEMCHRK (kx - 1 * wC) rrm [] P 0 name ltac:(fcost))).
        - eapply fespJ; eassumption.
- exact (fesp _ s1 m1 HB1).
      - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite NAMEL; reflexivity|].
        split; [exact BN1|].
        split; [rewrite NAMEL; pose proof HB1 as (_ & _ & _ & CLx & _); eapply L_cmono; [exact CLx| rewrite USP; lia]|].
        split; [lia|]. split; [exact (fs_heldK _ _ _ HB1)|]. split; [exact NAMER|]. split; [lia|]. split; [lia|]. rewrite NAMEL. exact AC1.
      - rewrite USP. lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
      intros [] s2' ΣJ2 ms3 (POST & GLJ2).
destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (MA2 & MR2)).
    cbv beta in ENV2.
      destruct (fleaf_call _ [] s1 s2' m1 m2 jr HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
      pose proof (fretJ _ rrm ΣJ2 _ s2' m2 HB2 GLJ2 (kx - 2 * wC) ltac:(fcost2)) as EGJ2.
assert (J22 : rw_cells psegs m2 (FR + 512) [CB 2 j2])
      by (apply (fcarry0 m1 m2 _ _ AO2 J21); cbn [cells_size csize]; lia).
    assert (JS2 : rw_cells psegs m2 (FR + 528) [CB 128 jst])
      by (apply (fcarry0 m1 m2 _ _ AO2 JS1); cbn [cells_size csize]; lia).
    assert (JR2 : rw_cells psegs m2 (FR + 688) [CB 320 jr0])
      by (apply (fcarry0 m1 m2 _ _ AO2 JR1); cbn [cells_size csize]; lia).
    rewrite ret_pc_even by (unfold lffa_ret_mc2; first [lia| reflexivity]).
    pose proof (bv_unsigned_in_range 64 a0c) as A0R'. unfold bv_modulus in A0R'.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in A0R'.
    pose proof MC2 as (_ & (x02 & HD2) & _ & _ & _ & J1342 & _).
    cbv beta.
    destruct (Z.eq_dec (bv_unsigned a0c) 0) as [A0'|A0'].
    + (* no NUL: the name's length picks bcmp("sys") (F2s), bcmp("proc") (ext_F2p) or malloc (F2m) *)
      pose proof (fa_exb_false 0 name (proj1 MR2 A0')) as NZ.
      rewrite NZ. cbv iota.
      assert (A0Z : a0c = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0c), A0'; reflexivity).
      clear MA2. subst a0c.
      destruct (Z.eq_dec N 3) as [N3|N3]; [| destruct (Z.eq_dec N 4) as [N4|N4]].
      * pose proof lffa_f2s_proof as F2S. unfold lffa_f2s_stmt in F2S.
        eapply wsJ_evt.
        { apply (F2S (wz lffa_ret_mc2) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                   s2 (wz (shad FR)) (wz FK) (wz SHB) (wz (FR + 32)) s8 (wz (FR + 448)) (wz FR) t3c t4c t5c t6c
                   Fc fcc m2 N P N3). }
        intros ms4 ->.
          eapply (mf_bcmpJ fuel _ 3 lffa_sys [115; 121; 115]) with (kx := kx - 2 * wC);
            [| exact N3| left; split; [reflexivity| split; reflexivity]| exact HB2| exact EGJ2| lia| exact MC2| exists j2; exact J22
| exists jst; exact JS2| exists jr0; exact JR2| exact FRM2].
          apply fmalloc_copyJ; [exact HFU| lia| exact E47| exact NZ].
* pose proof lffa_ext_f2p_proof as F2P. unfold lffa_ext_f2p_stmt in F2P.
        eapply wsJ_evt.
        { apply (F2P (wz lffa_ret_mc2) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                   s2 (wz (shad FR)) (wz FK) (wz SHB) (wz (FR + 32)) s8 (wz (FR + 448)) (wz FR) t3c t4c t5c t6c
                   Fc fcc m2 N P N4). }
        intros ms4 ->.
          eapply (mf_bcmpJ fuel _ 4 lffa_proc [112; 114; 111; 99]) with (kx := kx - 2 * wC);
            [| exact N4| right; split; [reflexivity| split; reflexivity]| exact HB2| exact EGJ2| lia| exact MC2| exists j2; exact J22
| exists jst; exact JS2| exists jr0; exact JR2| exact FRM2].
          apply fmalloc_copyJ; [exact HFU| lia| exact E47| exact NZ].
* pose proof lffa_f2m_proof as F2M. unfold lffa_f2m_stmt in F2M.
        eapply wsJ_evt.
        { apply (F2M (wz lffa_ret_mc2) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                   s2 (wz (shad FR)) (wz FK) (wz SHB) (wz (FR + 32)) s8 (wz (FR + 448)) (wz FR) t3c t4c t5c t6c
                   Fc fcc m2 N P); lia. }
        intros ms4 ->.
          apply (fcw_falseJ name _ s2' _ _ _ (fa_sysproc_len name ltac:(lia) ltac:(lia))). cbn [negb].
          pose proof (fmalloc_copyJ fuel HFU ltac:(lia) E47 NZ) as KK. unfold fmalloc_okJ in KK.
          eapply KK with (kx := kx - 2 * wC);
            [exact HB2| exact EGJ2| lia| exact MC2| exists jr0; exact JR2| exists jst; exact JS2| exact FRM2].
+ (* a NUL in the name: F2r, the exit *)
      rewrite (fa_exb_true 0 name (fa_in_of 0 name _ MR2 A0')).
      cbn [orb]. apply feretJ. apply evt_done.
      pose proof lffa_f2r_proof as F2R. unfold lffa_f2r_stmt in F2R.
      eapply evt_cut.
      { rewrite <- (Z_to_bv_bv_unsigned a0c).
        apply (F2R (wz lffa_ret_mc2) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 s2 (wz SHB) (wz (FR + 32)) (wz N) s8 (wz P) (wz (FR + 448)) (wz FK) t3c t4c t5c t6c x02
                 (repeat z8 54) Fc fcc m2 FR (bv_unsigned a0c));
          [exact GM| lia| exact J1342| exact HD2| exact (L_mi _ _ _ _ _ _ _ (proj1 HB2))]. }
      intros ms' (m' & -> & _ & _ & MU & WM & MI').
      rewrite fFKu.
        eapply (fexit_wJ s2' m2 m' ΣJ2 (kx - 2 * wC) jr [(shad FR + 134, shad FR + 188)]); fxw.
- (* a '/' in the name: F1r, the exit *)
    rewrite (fa_exb_true 47 name (fa_in_of 47 name _ MRx A0)).
    cbn [orb]. apply feretJ. apply evt_done.
    pose proof lffa_f1r_proof as F1R. unfold lffa_f1r_stmt in F1R.
    eapply evt_cut.
    { rewrite <- (Z_to_bv_bv_unsigned a0b).
      apply (F1R (wz lffa_ret_mc1) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               s2 (wz SHB) (wz (FR + 32)) (wz N) s8 (wz P) (wz (FR + 448)) (wz FK) t3b t4b t5b t6b x0
               (repeat z8 54) Fb fcb m1 FR (bv_unsigned a0b));
        [exact GM| lia| exact J134| exact HD1| exact (L_mi _ _ _ _ _ _ _ (proj1 HB1))]. }
    intros ms' (m' & -> & _ & _ & MU & WM & MI').
    rewrite fFKu.
      eapply (fexit_wJ s1 m1 m' ΣJ1 (kx - 1 * wC) jr [(shad FR + 134, shad FR + 188)]); fxw.
Qed.

(** The front from the dispatch, on the facts RtM3DefsA's plan_postA gives (each premise one of its conjuncts):
    N = 0: Df0w (the frame's header word, the plan's shadow poisoned), the release, the return; N > 0: Df, then
    [mf_names] *)
Lemma mf_fileSJ : forall (fuel : nat) (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 t3 t4 t5 t6 hd0 hd1 hd2 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (jf : list byte),
  env c s m [] sp0 tp lo -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + wP + rpmax + nmd + 2 * Z.of_nat fuel * wL + 24 * wC <= kx ->
  (fuel <= fuelB)%nat ->
  frame c s00 s m00 m sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsA ffcells c FK FR) ->
  zfree m lo fsp -> client c s sp0 P N -> acc psegs m P N -> f_arm s -> (FK = 0 \/ ffheld c s m FR) ->
  ftop m -> rw_cells psegs m FR ([C8 hd0; C8 hd1; C8 hd2] ++ [CB 1048 jf]) -> plan_cellsA m (FR + 1072) pl ->
  rw_cells psegs m (shad FR) m3a_sh_cells -> ro_cells psegs m P (map C1 rest) ->
  frm0 fc -> p_file pl = true -> 0 < P ->
  JMs (mstream_file e z pl fuel (map (fun b => bv_unsigned b) rest)) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR ra (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz FK) (wz SHB)
             (wz (FR + 32)) s7 s8 s9 (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
        Fr (wz m3a_dispatch) fc None m (seg_rom psegs)).
Proof.
  intros fuel s m Σ kx ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 t3 t4 t5 t6 hd0 hd1 hd2 Fr fc jf
    E EG KX HFU FRA ZF CLI AC ARM HLD TOP HDR PLC SH DAT FRM PF P0.
  assert (HB : fhb [] s m).
  { split; [exact E|]. split; [exact FRA|]. split; [exact ZF|]. split; [exact CLI|]. split; [exact AC|].
    split; [exact ARM| exact HLD]. }
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as GM.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL.
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR)
    by (destruct ARMG as [(_ & _ & LF)|(_ & _ & LF & _ & H)]; [left; lia| exact H]).
  destruct (fa_sh_cells m SH) as (SH195 & SH196 & SH54 & SH40).
  change ([C8 hd0; C8 hd1; C8 hd2] ++ [CB 1048 jf]) with ([C8 hd0] ++ [C8 hd1; C8 hd2] ++ [CB 1048 jf]) in HDR.
  apply rwc_app in HDR. destruct HDR as [HD0 HDR1]. apply rwc_app in HDR1. destruct HDR1 as [_ HJF].
  cbn [cells_size csize] in HJF.
  assert (JF : rw_cells psegs m (FR + 24) [CB 1048 jf]) by (eapply rwc_eq; [exact HJF| lia]).
  assert (J2 : rw_cells psegs m (FR + 512) [CB 2 (firstn 2 (skipn 488 jf))])
    by (eapply rwc_eq; [exact (rwc_cut m (FR + 24) 1048 jf 488 2 JF ltac:(lia))| lia]).
  assert (JS : rw_cells psegs m (FR + 528) [CB 128 (firstn 128 (skipn 504 jf))])
    by (eapply rwc_eq; [exact (rwc_cut m (FR + 24) 1048 jf 504 128 JF ltac:(lia))| lia]).
  assert (JR : rw_cells psegs m (FR + 688) [CB 320 (firstn 320 (skipn 664 jf))])
    by (eapply rwc_eq; [exact (rwc_cut m (FR + 24) 1048 jf 664 320 JF ltac:(lia))| lia]).
  assert (MC : fcells m (firstn 40 (skipn 86 m3a_sh_in))).
  { split; [exact TOP|]. split; [exists hd0; exact HD0|]. split; [exact PLC|]. split; [exact SH195|].
    split; [intros _; exact SH196|]. split; [exact SH54|]. split; [exact SH40| exact DAT]. }
  (* the plan's file-mode word (lfa_df / lfa_df0w read it) *)
  pose proof PLC as (_ & PFM & _).
  rewrite PF in PFM. cbn [Z.b2z] in PFM.
  change [C4 (wz 1); C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]
    with ([C4 (wz 1)] ++ [C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]) in PFM.
  apply rwc_app in PFM. destruct PFM as [PFM0 _].
  assert (ED : m3a_dispatch = lfa_dispatch) by (vm_compute; reflexivity).
  rewrite ED.
  destruct (Z.eq_dec N 0) as [N0|NP].
  - (* no name: Df0w, the release, the return *)
    unfold mstream_file.
    replace (rlen (map (fun b => bv_unsigned b) rest) =? 0) with true
      by (symmetry; apply Z.eqb_eq; unfold rlen; rewrite length_map; lia).
    cbn [orb]. apply feretJ. apply evt_done.
    pose proof (fa_top56 m TOP) as T56. rewrite N0 in T56.
    pose proof UA_rt_df0wA.lfa_df0w_proof as DF0. unfold UA_rt_df0wA.lfa_df0w_stmt in DF0.
    eapply evt_cut.
    { apply (DF0 ra (wz fsp) gp tp t0 t1 t2 sp0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 t3 t4 t5 t6 x64 hd0 (repeat z8 54)
               Fr fc m lo S1 FR P FK 1).
      - exact HGEO.
      - rewrite USP. exact (proj1 (stk_split psegs m lo fsp (bv_unsigned sp0) (L_stk _ _ _ _ _ _ _ E) ltac:(lia))).
      - rewrite USP. lia.
      - intros K. rewrite USP. unfold fsp. destruct (Z.eqb_spec FK 0); [lia| reflexivity].
      - intros K. rewrite USP. unfold fsp. rewrite K. reflexivity.
      - destruct HFK as [(K0 & _)|(K1 & _)]; lia.
      - exact T56.
      - exact HD0.
      - exact SH54.
      - exact (proj1 PFM0).
      - lia.
      - lia.
      - intros r w Hr Hw. destruct Hr as [<-|[]]; destruct Hw as [<-|[]]; cbn [fst snd]; lia.
      - exact (L_mi _ _ _ _ _ _ _ E). }
    intros ms1 (m1 & ARMS & NHD & N54 & STK1 & MU & WM & MI1).
    assert (MU' : munch ([(shad FR + 134, shad FR + 188)] ++ [(FR, FR + 8)]) m m1).
    { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [app outside] in Hx |- *.
      destruct Hx as (H1 & H2 & _). exact (conj H2 (conj H1 I)). }
    pose proof (fwriteJ kx rrm Σ [] s m m1 [(shad FR + 134, shad FR + 188)] [(FR, FR + 8)] HB EG MU' WM MI1
                  ltac:(constructor; [cbn [fst snd]; lia| constructor])
                  ltac:(constructor; [cbn [fst snd]; lia| constructor])) as EG1.
    destruct (fwrite [] s m m1 [(shad FR + 134, shad FR + 188)] [(FR, FR + 8)] HB MU' WM MI1) as [HB1 AO1].
    { constructor; [cbn [fst snd]; lia| constructor]. }
    { constructor; [cbn [fst snd]; lia| constructor]. }
    assert (TOP1 : ftop m1).
    { unfold RtM2FileA.ftop in *. eapply ao_carryK; [exact AO1| exact TOP| |]; rewrite ftop_size.
      - intros x Hx. unfold fkept. left. lia.
      - cbn [app disjoint_from]. lia. }
    assert (SH1 : FK = 0 -> exists j, rw_cells psegs m1 (shad FR) [CB 196 j]).
    { intros _. destruct SH196 as [j J]. exact (fblk_wmono m m1 (shad FR) 196 j J WM). }
    pose proof (frelJ s m1 Σ kx t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 (wz SHB) (wz (FR + 32)) (wz 0) s8 (wz P) (wz (FR + 448))
                  t3 t4 t5 t6 Fr fc HB1 EG1 ltac:(lia) TOP1 FRM SH1) as REL.
    assert (E1 : lfa_ret_ff = lffa_ret_rel1) by (vm_compute; reflexivity).
    assert (E2 : lfa_ret_ms = lffa_ret_rel2) by (vm_compute; reflexivity).
    assert (E3 : lfa_fsfree = lffa_fake_free) by (vm_compute; reflexivity).
    assert (E4 : lfa_memset = lffa_real_free) by (vm_compute; reflexivity).
    destruct ARMS as [(K1 & ->)|(K0 & ->)].
    + replace (FK =? 0) with false in REL by (symmetry; apply Z.eqb_neq; exact K1).
      rewrite E1, E3. exact REL.
    + replace (FK =? 0) with true in REL by (symmetry; apply Z.eqb_eq; exact K0).
      rewrite E2, E4. exact REL.
  - (* a name: Df, on to memchr(P, '/', N) *)
    pose proof lfa_df_proof as DF. unfold lfa_df_stmt in DF.
    eapply wsJ_evt.
    { apply (DF ra (wz fsp) gp tp t0 t1 t2 sp0 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz FK) s7 s8 s9 t3 t4 t5 t6 x64 1 S1 FR P N
               Fr fc m);
        [exact HGEO| exact (fa_top56 m TOP)| exact (proj1 PFM0)| lia| lia| lia]. }
    intros ms1 ->.
    assert (E1 : lfa_ret_mc1 = lffa_ret_mc1) by (vm_compute; reflexivity).
    assert (E2 : lfa_memchr = RTA_MEMCHR) by (vm_compute; reflexivity).
    rewrite E1, E2.
    eapply mf_namesJ with (kx := kx); [exact HB| exact EG| lia| exact HFU| exact MC| exists (firstn 2 (skipn 488 jf)); exact J2
                     | exists (firstn 128 (skipn 504 jf)); exact JS| exists (firstn 320 (skipn 664 jf)); exact JR
                     | exact FRM| lia| exact P0].
Qed.

End SmallJK.

(** the shadow of every address below sp lies below lo (RtM2WholeA's wa_shl_env, on this section's laws) *)
Lemma fa_shl_env : forall c s m (sp tp : word) lo, env c s m [] sp tp lo -> 0 <= lo < bv_unsigned sp ->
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

(** ** 12. [JK] The streaming-file mode: RtM3DefsJK's [m2_file_stmtJK] (the old JK's closing, over the v6
    front: FSITE's v6 bounds, the v6 frame) *)
Theorem m2_fileJK : RtM3DefsJK.m2_file_stmtJK step nexit silent MR RT e z env frame client cstk hstk fcstk fsstk ffr
  ffrel ffcells ffheld glk fscost hneed.
Proof using step nexit silent MR RT St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSP LSA LSOWN LFP LFC LSF LSFREE LFF LSO RCX RCE ROE RCC glk JLAWS LFREL ARTM_ms MR_mat glk_mono cost_rta_malloc_spec need_rta_malloc_spec cost_rta_free_spec cost_rta_memchr_cspec cost_rta_memcpy_cspec cost_rta_open_spec cost_rta_read_spec cost_rta_close_spec cost_rta_run_init_spec need_rta_run_init_spec cost_rta_stream_done_spec cost_rta_run_end_spec need_rta_deflate_step_file_spec cost_rta_fsfree_spec cost_rta_shclr_spec cost_rta_fstat_spec cost_rta_getcwd_spec cost_rta_errno_spec cost_rta_memcmp_spec chkm fscost hneed rpot rpb rps nmd rpmax HRPOT HRPM HRPB HNMD FSITE FNEED CHKM_R MALLOCK FREEK MEMCHRK MEMCPYK OPENK READK CLOSEK RUNINITK SDONEK RUNENDK DSTEPFK FSFREEK SHCLRK LA7 FSTATK MEMCMPK EA GETCWDK ERRNOK EA_OK LLIT.
  unfold RtM3DefsJK.m2_file_stmtJK.
  intros kcr rrm fuel c s00 m00 sp0 gp tp lo bs pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s ms Σ
    HKC HRMX E00 AL SPB ZF0 LO0 LOSP CS HS FC FS PP EG POK IFL PF RL HENT.
  destruct (FSITE pl fuel (map (fun b => bv_unsigned b) rest))
    as (wC & wL & wP & FZC & FZP & FSUM & FWM & FWMN0 & FWF & FWCH & FWCP & FWO & FWR & FWCL & FWI & FWSD & FWE & FWDS & FWFF
        & FWSH & FWST & FWGC & FWER & FWMC).
  destruct (FNEED pl fuel) as (FNM0 & FNM1 & FNM2 & FNRI & FNDS).
  pose proof PP as PP'.
  destruct PP' as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s7 & s8 & s9 & t3 & t4 & t5 & t6 &
                   Fr & fc & m & S1 & FR & FK & P & N & jA & jg & jf & jt & PPb).
  cbv zeta in PPb.
  destruct PPb as (-> & FRM & EPD & ES1 & LOS & GEO & ARM & TOP & HDR & PLC & TL & SH & DAT & LEN & HP & HN & HPN & AC
                   & CLI & E & FRA & ZF & STK & MI & HLD).
  cbn [ms_mem] in EG.
  (* r11: the real arm's release, then the walk's own two-conjunct arm; r3: the arm is the fake one *)
  assert (HREL : FK = 0 -> forall s1 m1, ffrel s1 m1)
    by (intros K0; destruct ARM as [(_ & _ & R)|(EFK & FR0 & _)]; [exact R| lia]).
  assert (HFAKE : FK <> 0) by (intros K0; destruct (LFREL s) as (mz & NZ); exact (NZ (HREL K0 s mz))).
  apply arm_drop in ARM.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (pca_land32 (bv_unsigned sp0 - 192)) as L32. rewrite <- ES1 in L32.
  assert (SB : bv_unsigned sp0 - 223 <= S1 <= bv_unsigned sp0 - 192) by (rewrite L32; Z.div_mod_to_equations; lia).
  pose proof (fa_shl_env c s m sp0 tp lo E ltac:(lia)) as SHL.
  pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  assert (HFK : (FK = 0 /\ FR = S1 - 1568)
                \/ (FK = FR /\ 0 < FR /\ FR + 1568 <= lo /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR))).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)]; [left; split; assumption| right].
    destruct (LFP _ _ _ _ _ _ _ _ E FFR) as (L1 & L2 & L3). unfold rta_ff_size, rta_ff_sh in *.
    split; [exact EFK|]. split; [exact FR0|]. split; [lia| exact L3]. }
  assert (HSHF : shad FR + 196 <= lo).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)].
    - pose proof (SHL (FR + 1567) ltac:(lia)) as H. replace (FR + 1567) with (FR + 8 * 195 + 7) in H by lia.
      assert (E7 : shad (FR + 8 * 195 + 7) = shad FR + 195) by (unfold shad; Z.div_mod_to_equations; lia). lia.
    - destruct (LFP _ _ _ _ _ _ _ _ E FFR) as (L1 & L2 & L3). unfold rta_ff_size, rta_ff_sh in *. lia. }
  assert (HDIN : P + N <= FR \/ FR + 1568 <= P).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & AA & AD)]; lia. }
  assert (HP0 : 0 <= P) by lia.
  assert (HPOK : plan_ok pl /\ iflush_ok pl) by (split; assumption).
  assert (HN29 : N <= 2 ^ 29) by lia.
  (* the locals' d[] cell: the v6 walk's FR + 1120 *)
  replace (FR + 1072 + 48) with (FR + 1120) in TOP by lia.
  (* [U7 r3] the path's malloc at N + 1 = rlen data + 1 *)
  assert (FWMN : forall O, cost_rta_malloc_spec O (N + 1) <= wP).
  { intros O. pose proof (FWMN0 O) as H0. unfold rlen in H0. rewrite length_map in H0.
    replace (Z.of_nat (length rest)) with N in H0 by lia. exact H0. }
  eapply (mf_fileSJ c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x
            jA jg (wz FR) fuel (kcr - fscost pl fuel (map (fun b => bv_unsigned b) rest)) rrm wC wL wP);
    try eassumption; try lia.
Qed.

End FileJK.
