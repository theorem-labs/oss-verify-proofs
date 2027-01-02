(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2FileJK — v6 (          , item JK-1 of FREE-rtas,           ): the streaming-file mode at JM,
      BUDGET-INDEXED, FIRST HALF (sections 0-6), over RtM2FileA v6 (12f5cb00, sections 0-6) and RtM2FileDefsJK v6
      (c5367dcf).  RtM2FileA's pure lemmas and definitions (the kit, the v6 cells, the v6 top cells) are USED, not
      copied: each is a local abbreviation of RtM2FileA's name at this section's arguments (as RtM2FileFrontA does);
      this file proves at JM: the J kit (the invariant [envGk k rrm] beside env: fespJ / fretJ0 / fretJ / fwriteJ),
      the KFIX fake-arm forms (fs_heldK, fhomeJ, fwrite on RtM2FsFF's slot-only LA6), the release and return
      (frelJ, fexit_wJ), the cleanup (mf_endAJ), the tail (mf_tailAJ), the loop (mf_loopAJ) and the run (mf_runAJ),
      each a 3-way merge of the b1 JK text          (             's output over RtM2FileA          plus its later
      edits: U7 budgets wL / wP, KFIX F1 / F2 caller frames, r-cf2 / r-cf4 / r-cf6 premises, HFAKE, HENT, HAL0)
      with the v6 A text.  The front (sections 7-12) and [m2_fileJK : m2_file_stmtJK] are ZL2W/RtM2FileFrontJK
      (          ).
    Budget (Section hypothesis FSITE): ONE per-call budget wC bounding every callee's cost at its site (the release
    included), with [(2 * fuel + 25) * wC <= fscost pl fuel data] (v6: the front makes at most 12 calls before
    run_init;           RULED       ), wL the loop's read and step, wP the path's malloc.  FNEED: the room at each
    allocating site.  CHKM_R: run_init's checked range from the arm. *)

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

Lemma envGk_monoL : forall k k' R Σg c s m O sp tp lo, k' <= k -> envGk k R Σg c s m O sp tp lo -> envGk k' R Σg c s m O sp tp lo.
Proof using RT St ptr Cl glk glk_mono. intros k k' R Σg c s m O sp tp lo H (Σ & G & Q). exists Σ. split; [exact (glk_mono k k' R Σ c s m O sp tp lo H G)| exact Q]. Qed.

Lemma wsJ_evt : forall {A} (act : @M St A) s Q (P : machine_state -> Prop) Σ ms,
  evt psegs P ms -> (forall ms', P ms' -> JMs act s Q Σ ms') -> JMs act s Q Σ ms.
Proof using step nexit silent MR RT St ARTM_ms MR_mat. intros A act s Q P Σ ms H K. exact (@JM_evt step nexit silent MR RT St ARTM_ms MR_mat A act s Q P Σ ms H K). Qed.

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
  glk cost_rta_getcwd_spec ffr ffheld EA. (*         o11 (JK4,     F2): + ffr ffheld, as RtM2FileFrontJK l.227 *)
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
Lemma own_ffJ : forall s, (lo <= FR /\ FR + 1568 <= bv_unsigned sp0) \/ (ffr c s FR /\ 1568 = rta_ff_size) ->
  ffr c s FR /\ 1568 = rta_ff_size.
Proof using St Cl ffr EA c sp0 lo S1 FR FK HFK HFAKE.
  intros s [(H1 & _)|H]; [| exact H]. exfalso.
  destruct HFK as [(K0 & _)|(_ & _ & HL & _)]; [exact (HFAKE K0)| lia].
Qed.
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
Lemma FWRC : forall O1 O2 b k fd want, 0 <= want <= RT_PIECE_MAX -> cost_rta_read_spec O1 O2 b k fd want <= wC.
Proof using ptr cost_rta_read_spec EA EA_OK sp0 lo S1 FR FK P N rest wC wL HLOSP HLOS HFK HFAKE HP HN HPN HLEN HZL FWR. intros O1 O2 b k fd want H. pose proof (FWR O1 O2 b k fd want H). lia. Qed.
Lemma FWDL : forall n, 0 <= n <= RT_PIECE_MAX -> rpb * n + rps <= wL.
Proof using rpb rps HRPB EA EA_OK sp0 lo S1 FR FK P N rest wL HLOSP HLOS HFK HFAKE HP HN HPN HLEN FWDS.
  intros n Hn. pose proof (Z.mul_le_mono_nonneg_l n RT_PIECE_MAX rpb HRPB (proj2 Hn)). lia.
Qed.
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

(** KFIX: the slot is held all along the pass (the fake arm, HFAKE) *)
Lemma fs_heldK : forall O s m, fhb O s m -> exists FF, ffr c s FF /\ ffheld c s m FF.
Proof using St ptr Cl env frame client ffr ffcells ffheld c s00 m00 sp0 tp lo S1 FR FK P N HFAKE.
  intros O s m (_ & _ & _ & _ & _ & ARM & HLD).
  destruct ARM as [(K0 & _)|(EFK & FR0 & FFR & _)]; [exfalso; exact (HFAKE K0)|].
  destruct HLD as [K0|HL]; [exfalso; exact (HFAKE K0)|]. exists FR. split; [exact FFR| exact HL].
Qed.

(** the frame's bytes below its last 8 are client memory of a call at the callees' sp *)
(** r3: a range inside the held slot is the stream home (K r2's shome) *)
Lemma fhomeJ : forall O s m, fhb O s m -> forall A n, FR <= A -> A + n <= FR + 1560 ->
  RtShome.shome ffr ffheld c s m A n.
Proof.
  intros O s m (_ & _ & _ & _ & _ & ARM & HLD) A n H1 H2.
  destruct ARM as [(K0 & _)|(_ & _ & FFR & _)]; [exfalso; exact (HFAKE K0)|].
  destruct HLD as [K0|HL]; [exfalso; exact (HFAKE K0)|].
  exists FR. split; [exact FFR|]. split; [exact HL|]. unfold rta_ff_size. lia.
Qed.

Lemma fwrite : forall O s m m' Wsh Wc,
  fhb O s m -> munch (Wsh ++ Wc) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 195) Wsh ->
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
  { rewrite SOF. intros x Hx. cbn [outside] in Hx. apply (ws_out_iv Wsh (shad FR) (shad FR + 195)); [exact HS| lia]. }
  destruct (LSOWN c s m m1 O sp0 tp lo FR 1568 Wsh E ltac:(lia) OWN MU1 SUB1 WM1 MI1) as [E1 F1].
  assert (F1' : frame c s s m m1 sp0 [sha_of FR 1568; (FR, FR + 1568)]).
  { eapply L_fmono; [exact F1| lia|]. intros x Hx. rewrite SOF in Hx. cbn [outside] in Hx.
    apply (ws_out_iv Wsh (shad FR) (shad FR + 195)); [exact HS| lia]. }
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
      * apply (ws_dj Wsh (shad FR) (shad FR + 195)); [exact HS|].
        destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & _)];
          [pose proof (wa_sh_out FR a F8 ltac:(lia))| pose proof (wa_sh_out FR a F8 ltac:(lia))]; lia.
      * apply (ws_dj Wc FR (FR + 1560)); [exact HC|].
        pose proof (ffree_fr O s m HB a Ha1 Ha2). lia.
    + eapply acc_munch; [exact MU| | exact AC]. intros i Hi. apply ws_dj_app.
      * apply (ws_dj Wsh (shad FR) (shad FR + 195)); [exact HS|].
        pose proof (wa_sh_out FR (P + i) F8 ltac:(lia)). lia.
      * apply (ws_dj Wc FR (FR + 1560)); [exact HC|].
        pose proof (fin_fr O s m HB (P + i) ltac:(lia)). lia.
  - apply ao_munchK. exact MU.
Qed.

Lemma febindJ : forall {A B} (m : @M St A) (f : A -> @M St B) s Q Σ ms,
  JMs m s (fun a s' Σ' ms' => JMs (f a) s' Q Σ' ms') Σ ms -> JMs (e_bind e m f) s Q Σ ms.
Proof.
  intros A B m f s Q Σ ms H. destruct MON as (EB & _). rewrite (EB _ _ m f).
  eapply (JM_bind step nexit silent MR RT); [exact H| intros a s' Σ' ms' H'; exact H'].
Qed.

Lemma feretJ : forall {A} (a : A) s Q Σ ms, evt psegs (Q a s Σ) ms -> JMs (e_ret e a) s Q Σ ms.
Proof.
  intros A a s Q Σ ms H. destruct MON as (_ & ER & _). rewrite ER.
  apply (wsJ_evt _ s Q (Q a s Σ) Σ ms H). intros ms' HQ. apply JM_ret. exact HQ.
Qed.

Lemma feabortJ : forall {A} s (Q : A -> St -> RT_iface.rts RT -> machine_state -> Prop) Σ ms, JMs (e_abort e) s Q Σ ms.
Proof. intros A s Q Σ ms. destruct MON as (_ & _ & _ & EAB). rewrite EAB. apply JM_unr. Qed.

Lemma feunrJ : forall {A} s (Q : A -> St -> RT_iface.rts RT -> machine_state -> Prop) Σ ms, JMs (e_unr e) s Q Σ ms.
Proof. intros A s Q Σ ms. destruct MON as (_ & _ & EU & _). rewrite EU. apply JM_unr. Qed.

(** v6 (          ): the frame record (entry s0, entry ra) at sp0 - 16, from the v6 top cells (fw14_cells: 88 bytes
    from sp0 - 192, then the 13 saves); KFIX F1's premise of RtHarnCf.harn_cf_uw *)
Lemma ftop_fr16 : forall m, ftop m -> rw_cells psegs m (bv_unsigned sp0 - 16) [C8 s0x; C8 rax].
Proof using EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN.
  intros m TOP. destruct (fw14_cells m TOP) as (jk & W).
  unfold RtM2FileA.fsv, m3a_saves in W.
  change ([CB 88 jk] ++ [C8 s11x; C8 s10x; C8 s9x; C8 s8x; C8 s7x; C8 s6x; C8 s5x; C8 s4x; C8 s3x; C8 s2x; C8 s1x;
                         C8 s0x; C8 rax])
    with ([CB 88 jk; C8 s11x; C8 s10x; C8 s9x; C8 s8x; C8 s7x; C8 s6x; C8 s5x; C8 s4x; C8 s3x; C8 s2x; C8 s1x]
          ++ [C8 s0x; C8 rax]) in W.
  apply rwc_app in W. destruct W as [_ W].
  eapply rwc_eq; [exact W|]. cbn [cells_size csize]. lia.
Qed.

(** the release (both arms) and W14f / W14r, from the release call to the harness's return *)
(** J: the invariant at the callees' sp (lawJ_push, no write) *)
Lemma fespJ : forall k R Σ O s m, fhb O s m -> envGk k R Σ c s m O sp0 tp lo -> envGk k R Σ c s m O (wz fsp) tp lo.
Proof using RT St ptr Cl addr env frame client ffr ffcells ffheld LAWS glk JLAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HP HN HPN HLEN.
  intros k R Σ O s m HB EG. pose proof HB as (E & _).
  pose proof fgeo as (SPR & SB & _ & _ & _ & _ & GL & GU & _ & _ & USP).
  pose proof LAWS as (L_mi & _).
  pose proof (JLAWS k R) as (_ & _ & _ & J_push & _).
  eapply J_push; [exact EG| rewrite USP; lia| apply munch_refl| apply wmono_refl| eapply L_mi; exact E].
Qed.

(** J: back at sp0 after a call at the callees' sp (lawJ_pop; the stack [fsp, sp0) from env at sp0) *)
Lemma fretJ0 : forall k R Σ' O' s' m', env c s' m' O' sp0 tp lo -> envGk k R Σ' c s' m' O' (wz fsp) tp lo ->
  envGk k R Σ' c s' m' O' sp0 tp lo.
Proof.
  intros k R Σ' O' s' m' E EG.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL0 & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (JLAWS k R) as (_ & _ & _ & _ & J_pop & _).
  eapply (J_pop Σ' c s' m' O' sp0 (wz fsp) tp lo s' m' O' EG E); [rewrite USP; lia|].
  rewrite USP. pose proof (L_stk _ _ _ _ _ _ _ E) as ST.
  exact (proj2 (stk_split psegs m' lo fsp (bv_unsigned sp0) ST ltac:(lia))).
Qed.

(** J: a callee's post link restarts the invariant (envGJ_of_gl), back at sp0, the floor lowered to any [k' <= k] *)
Lemma fretJ : forall k R Σ' O' s' m', fhb O' s' m' -> glk k R Σ' c s' m' O' (wz fsp) tp lo ->
  forall k', k' <= k -> envGk k' R Σ' c s' m' O' sp0 tp lo.
Proof using RT St ptr Cl addr env frame client ffr ffcells ffheld LAWS glk JLAWS glk_mono EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HP HN HPN HLEN.
  intros k R Σ' O' s' m' HB GL k' HK. pose proof HB as (E & _).
  apply (envGk_monoL k k' R Σ' c s' m' O' sp0 tp lo HK).
  exact (fretJ0 k R Σ' O' s' m' E (GzCallJ.envGJ_of_gl RT (glk k R) Σ' c s' m' O' (wz fsp) tp lo GL)).
Qed.

(** J: a harness write (fwrite's shape): lawJ_sha_own, then lawJ_own_write (real arm) / lawJ_client_write (fake arm) *)
Lemma fwriteJ : forall k R Σ O s m m' Wsh Wc,
  fhb O s m -> envGk k R Σ c s m O sp0 tp lo -> munch (Wsh ++ Wc) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 195) Wsh ->
  Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) Wc ->
  envGk k R Σ c s m' O sp0 tp lo.
Proof using RT St ptr Cl addr env frame client ffr ffcells ffheld LAWS LFC glk JLAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HFAKE HSHF HP HN HPN HLEN HDIN.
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
  { rewrite SOF. intros x Hx. cbn [outside] in Hx. apply (ws_out_iv Wsh (shad FR) (shad FR + 195)); [exact HS| lia]. }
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

(** J: run_init's checked range (the v6 file run at FR + 688), from the arm *)
Lemma fchk_run : forall O s m, fhb O s m -> chkm c s m (wz fsp) (FR + 688) RT_RUN.
Proof.
  intros O s m (E & _ & _ & _ & _ & ARM & HLD).
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & _).
  apply (CHKM_R c s m (wz fsp) (FR + 688) RT_RUN FR); [unfold RT_RUN; lia|].
  destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & FR0 & _)].
  - left. rewrite USP. pose proof (fsp0_utop m (L_stk _ _ _ _ _ _ _ E) (L_mi _ _ _ _ _ _ _ E)) as UT.
    unfold RT_RUN. lia.
  - right. destruct ARM as [(K2 & _)|(EFK & FR0' & FFR & _)]; [lia|].
    destruct HLD as [K2|HL]; [lia|]. split; [exact FFR|]. split; [exact HL|]. unfold rta_ff_size, RT_RUN. lia.
Qed.

(** speed (          ): a callee's stack room at the callees' sp, from its section bound (every call site's stack
    premise; the call sites close it by lia in a context cleared to this one fact) *)
Lemma fstk : forall k, lo + k <= bv_unsigned sp0 - 1792 -> lo + k <= bv_unsigned (wz fsp).
Proof.
  intros k H. pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  rewrite USP. destruct HFK as [(K0 & EFR)|(EFK & FR0 & FL & _)].
  - destruct ARMG as [(_ & ESP & _)|(K1 & _)]; lia.
  - destruct ARMG as [(K1 & _)|(_ & ESP & _)]; lia.
Qed.

(** the release and the return (both arms), from the release call to the harness's return *)

Lemma frelJ : forall (s : St) (m1 : mem) (Σ : RT_iface.rts RT) (kx : Z) (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32),
  fhb [] s m1 -> envGk kx rrm Σ c s m1 [] sp0 tp lo -> kb + wC <= kx -> ftop m1 -> frm0 fc ->
  (FK = 0 -> exists j, rw_cells psegs m1 (shad FR) [CB 196 j]) ->
  evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x
                          s8x s9x s10x s11x s ms2 /\ envGk kb rrm Σ c s (ms_mem ms2) [] sp0 tp lo)
    (MS (mkR (wz (if FK =? 0 then lffa_ret_rel2 else lffa_ret_rel1)) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1)
             (if FK =? 0 then wz (shad FR) else wz FK) (wz (if FK =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz FK) s5 s6 s7 s8 s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz (if FK =? 0 then lffa_real_free else lffa_fake_free)) fc None m1 (seg_rom psegs)).
Proof using RT St ptr Cl addr env frame client fsstk ffr ffrel ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LFC LSF LSFREE LFF glk JLAWS glk_mono cost_rta_fsfree_spec cost_rta_shclr_spec FSFREEK SHCLRK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 kb rrm wC HE0 HSPB HLOSP HFS HS1 HLOS HGEO HFK HFAKE HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0 HKB FWFF FWSH.
  intros s m1 Σ kx t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc HB1 EG1 KXR TOP1 FRM SH196.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof HB1 as (E1 & FRA1 & ZF1 & CL1 & AC1 & ARM & HLD1).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  destruct (Z.eqb_spec FK 0) as [K0|K0].
  - (* the real arm: __asan_set_shadow_00 zeroes the frame's 196 shadow bytes *)
    destruct (SH196 K0) as [j196 J196].
    replace (FK =? 0) with true by (symmetry; apply Z.eqb_eq; exact K0). cbv iota.
    rewrite <- fpc_shclr.
    eapply evt_cut.
    { apply (SHCLRK kx rrm [] (shad FR) ltac:(fcost)
               (wz lffa_ret_rel2) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (shad FR)) (wz 196)
               a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz FK) s5 s6 s7 s8 s9 s10 (wz FR) t3 t4 t5 t6 Fr fc m1 c s lo Σ).
      - exact (fesp [] s m1 HB1).
      - exact (fespJ kx rrm Σ [] s m1 HB1 EG1).
      - split; [reflexivity|]. split; [reflexivity|]. unfold rta_ff_sh.
        split; [pose proof (pca_shad_mono 0 FR ltac:(lia)); unfold shad, SHB in *; lia|].
        split; [lia|]. split; [apply pca_shad_mono; lia|].
        assert (FEQ : fsp = FR) by (destruct ARMG as [(_ & ESP & _)|(K1 & _)]; [exact ESP| lia]).
        rewrite USP. split; [rewrite FEQ; reflexivity|]. split; [clear - G16; Z.div_mod_to_equations; lia|].
        split; [| exists j196; exact J196].
        eapply L_cown; [exact E1| rewrite USP; lia| unfold rta_ff_size; lia].
      - first [pose proof (fstk _ (proj2 HFC)) as FSK; clear - FSK; lia| pose proof (fstk _ (proj2 HFS)) as FSK; clear - FSK; lia| rewrite USP; lia].
      - rewrite USP. exact G16.
      - exact FRM. }
    intros ms2 (POST & GL2).
    destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                      & m2 & -> & FRM2 & E2 & FR2 & KP2 & CLR).
    cbv beta in E2, CLR.
    destruct (fcall_sh [] [] s s m1 m2 [(shad FR, shad FR + rta_ff_sh)] HB1 FR2 E2) as [HB2 AO2].
    { constructor; [cbn [fst snd]; unfold rta_ff_sh; lia| constructor]. }
    pose proof (fretJ0 _ rrm Σ [] s m2 (proj1 HB2) GL2) as EG2.
    assert (TOP2 : ftop m2).
    { unfold RtM2FileA.ftop in *. eapply ao_carryK; [exact AO2| exact TOP1| |]; rewrite ftop_size.
      - intros x Hx. unfold fkept. left. lia.
      - cbn [disjoint_from]. unfold rta_ff_sh. lia. }
    rewrite ret_pc_even by (unfold lffa_ret_rel2; first [reflexivity| lia]).
    destruct (fw14_cells m2 TOP2) as (jk & W14C).
    pose proof HB2 as (E3 & FRA3 & ZF3 & _ & _ & ARM3 & _).
    pose proof (L_stk _ _ _ _ _ _ _ E3) as STK3.
    pose proof lffa_ext_fx2_proof as FX2. unfold lffa_ext_fx2_stmt in FX2.
    specialize (FX2 (wz lffa_ret_rel2) (wz fsp) gp tp t0b t1b t2b (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b s2
                    (wz (shad FR)) (wz FK) s5 s6 s7 s8 s9 s10 (wz FR) t3b t4b t5b t6b
                    rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jk Fb fcb m2 lo (bv_unsigned sp0 - 192)).
    rewrite (Z.sub_add 192 (bv_unsigned sp0)), Z_to_bv_bv_unsigned in FX2.
    eapply evt_cut.
    { apply FX2.
      - exact (proj1 (stk_split psegs m2 lo (bv_unsigned sp0 - 192) (bv_unsigned sp0) STK3 ltac:(lia))).
      - lia.
      - lia.
      - exact W14C.
      - exact (L_mi _ _ _ _ _ _ _ E3). }
    intros ms3 (-> & _).
    apply evt_done.
    split; [| exact (envGk_monoL (kx - cost_rta_shclr_spec [] (shad FR)) kb rrm Σ c s m2 [] sp0 tp lo
                       ltac:(fcost2) EG2)].
    unfold mm_postA.
    exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, Fb, fcb, m2, FR, (@nil (Z * Z)).
    split; [reflexivity|]. split; [exact FRM2|]. split; [exact E3|].
    split; [replace (fcellsA ffcells c FK FR) with (@nil (Z * Z)) in FRA3 by (unfold fcellsA; rewrite K0; reflexivity);
            exact FRA3|].
    split; [apply (fzfree_end s m2 E3 FRA3 ZF3 ARM3); intros _; unfold rta_ff_sh in CLR; exact CLR|].
    split; [exact (HREL K0 s m2)|].
    split; [right; destruct ARMG as [(_ & _ & LF)|(K1 & _)]; [split; [lia| split; [lia| reflexivity]]| lia]| lia].
  - (* the fake arm: __asan_stack_free_5(FR, 1568) *)
    assert (EFK : FK = FR) by (destruct HFK as [(K1 & _)|(K1 & _)]; [lia| exact K1]).
    assert (FFR : ffr c s FR) by (destruct ARM as [(K1 & _)|(_ & _ & FFR & _)]; [lia| exact FFR]).
    assert (HLD1' : ffheld c s m1 FR) by (destruct HLD1 as [K1|H1]; [exfalso; lia| exact H1]).
    replace (FK =? 0) with false by (symmetry; apply Z.eqb_neq; exact K0). cbv iota.
    rewrite <- fpc_fsfree.
    (* fsp is RtM2FileA's, applied to FK here: keep it out of the rewrite (as A's section-local fsp was) *)
    set (fspv := fsp).
    rewrite EFK.
    eapply evt_cut.
    { apply (FSFREEK kx rrm c [] FR ltac:(fcost)
               (wz lffa_ret_rel1) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz FR) (wz 1568)
               a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz FR) s5 s6 s7 s8 s9 s10 (wz FR) t3 t4 t5 t6 Fr fc m1 c s lo Σ).
      - exact (fesp [] s m1 HB1).
      - exact (fespJ kx rrm Σ [] s m1 HB1 EG1).
      - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact FFR| exact HLD1'].
      - first [pose proof (fstk _ (proj2 HFC)) as FSK; clear - FSK; lia| pose proof (fstk _ (proj2 HFS)) as FSK; clear - FSK; lia| rewrite USP; lia].
      - rewrite USP. exact G16.
      - exact FRM. }
    intros ms2 (POST & GL2).
    destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                      & m2 & -> & FRM2 & E2 & FR2 & KP2 & REL).
    cbv beta in E2.
    destruct (frel_step [] [] s s m1 m2 HB1 FR2 E2 K0) as (E3 & FRA3 & ZF3 & AO2).
    pose proof (fretJ0 _ rrm Σ [] s m2 E3 GL2) as EG2.
    assert (TOP2 : ftop m2).
    { unfold RtM2FileA.ftop in *. eapply ao_carryK; [exact AO2| exact TOP1| |]; rewrite ftop_size.
      - intros x Hx. unfold fkept. left. lia.
      - apply ws_dj_app; [cbn [disjoint_from]; lia|].
        eapply (ffcells_dj env client ffr ffcells LF9); [exact E1| exact FFR| lia]. }
    rewrite ret_pc_even by (unfold lffa_ret_rel1; first [reflexivity| lia]).
    destruct (fw14_cells m2 TOP2) as (jk & W14C).
    pose proof (L_stk _ _ _ _ _ _ _ E3) as STK3.
    pose proof lffa_ext_fx1_proof as FX1. unfold lffa_ext_fx1_stmt in FX1.
    specialize (FX1 (wz lffa_ret_rel1) (wz fsp) gp tp t0b t1b t2b (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b s2
                    (wz (shad FR)) (wz FR) s5 s6 s7 s8 s9 s10 (wz FR) t3b t4b t5b t6b
                    rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jk Fb fcb m2 lo (bv_unsigned sp0 - 192)).
    rewrite (Z.sub_add 192 (bv_unsigned sp0)), Z_to_bv_bv_unsigned in FX1.
    eapply evt_cut.
    { apply FX1.
      - exact (proj1 (stk_split psegs m2 lo (bv_unsigned sp0 - 192) (bv_unsigned sp0) STK3 ltac:(lia))).
      - lia.
      - lia.
      - exact W14C.
      - exact (L_mi _ _ _ _ _ _ _ E3). }
    intros ms3 (-> & _).
    apply evt_done.
    split; [| exact (envGk_monoL (kx - cost_rta_fsfree_spec c [] FR) kb rrm Σ c s m2 [] sp0 tp lo
                       ltac:(fcost2) EG2)].
    unfold mm_postA.
    exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, Fb, fcb, m2, FR, (ffcells c FR).
    assert (FCK : fcellsA ffcells c FK FR = ffcells c FR)
      by (unfold fcellsA; destruct (Z.eqb_spec FK 0); [lia| reflexivity]).
    split; [reflexivity|]. split; [exact FRM2|]. split; [exact E3|].
    split; [rewrite FCK in FRA3; exact FRA3|].
    split; [apply (fzfree_end s m2 E3 FRA3 ZF3 ARM); intros K1; lia|].
    split; [exact REL|].
    split; [left; split; [exact FFR| reflexivity]| lia].
Qed.

(** ** 2. The exit (v6): an exit segment's writes, then the release and the return *)

(** an exit segment's writes (shadow bytes of the frame, its header word) and the release and return after it, at JM
    (RtM2FileA's fexit_w with the invariant carried by fwriteJ, then frelJ) *)
Lemma fexit_wJ : forall (s : St) (m m' : mem) (Σ : RT_iface.rts RT) (kx : Z) jr (Wsh : list (Z * Z))
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32),
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + wC <= kx -> fcells m jr -> frm0 fc ->
  munch (Wsh ++ [(FR, FR + 8)]) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 195) Wsh ->
  evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x
                          s8x s9x s10x s11x s ms2 /\ envGk kb rrm Σ c s (ms_mem ms2) [] sp0 tp lo)
    (MS (mkR (wz (if FK =? 0 then lffa_ret_rel2 else lffa_ret_rel1)) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1)
             (if FK =? 0 then wz (shad FR) else wz FK) (wz (if FK =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz FK) s5 s6 s7 s8 s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz (if FK =? 0 then lffa_real_free else lffa_fake_free)) fc None m' (seg_rom psegs)).
Proof using RT St ptr Cl addr env frame client fsstk ffr ffrel ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF glk JLAWS glk_mono cost_rta_fsfree_spec cost_rta_shclr_spec FSFREEK SHCLRK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 kb rrm wC HE0 HSPB HLO0 HLOSP HFS HS1 HLOS HGEO HFK HFAKE HSHF HSHL HP HN HPN HLEN HDIN HREL HZ0 HKB FWFF FWSH.
  intros s m m' Σ kx jr Wsh t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc HB EG KX MC FRM MU WM MI'
    HS.
  pose proof fgeo as (SPR & SBd & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  assert (HC : Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) [(FR, FR + 8)]).
  { constructor; [cbn [fst snd]; lia| constructor]. }
  destruct (fwrite [] s m m' Wsh [(FR, FR + 8)] HB MU WM MI' HS HC) as [HB' AO].
  pose proof (fwriteJ kx rrm Σ [] s m m' Wsh [(FR, FR + 8)] HB EG MU WM MI' HS HC) as EG'.
  pose proof MC as (TOP & _ & _ & _ & SB & _).
  apply (frelJ s m' Σ kx); [exact HB'| exact EG'| exact KX| | exact FRM|].
  - unfold RtM2FileA.ftop in *. eapply ao_carryK; [exact AO| exact TOP| |]; rewrite ftop_size.
    + intros x Hx. unfold fkept. left. lia.
    + apply ws_dj_app.
      * apply (ws_dj Wsh (shad FR) (shad FR + 195)); [exact HS|].
        assert (SHA : shad FR + 196 <= lo) by exact HSHF. lia.
      * cbn [disjoint_from]. split; [lia| exact I].
  - intros K0. destruct (SB K0) as [j J]. exact (fblk_wmono m m' (shad FR) 196 j J WM).
Qed.

(** ** 3. The cleanup, from run_end's call ([fin]): run_end, free(BUF), free(EBUF), close(FD0), close(FD1) (F22 ..
    F25), then the exit F25r, the release, the return *)

Lemma mf_endAJ : forall (fd1 fd2 : Z) (rb eb : ptr) (r : mrun z) (fin : bool)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z),
  fhb ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s m ->
  envGk kx rrm Σ c s m ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) sp0 tp lo -> kb + 6 * wC <= kx ->
  fcells m (repeat z8 40) ->
  rcore r s m (FR + 688) (FR + 1072) -> (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) ->
  rw_cells psegs m (FR + 688 + 296) [C8 (wz (addr eb))] -> 0 < addr eb < 2 ^ 63 ->
  3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 -> frm0 fc ->
  JMs (e_bind e (mrun_end e z r fin) (fun _ => e_bind e (e_free e rb) (fun _ =>
               e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2))))) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_re) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 688)) (wz (Z.b2z fin)) a2 a3 a4 a5 a6 a7
             (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) s8 (wz (addr rb)) s10 (wz FR)
             t3 t4 t5 t6)
        Fr (wz lffa_run_end) fc None m (seg_rom psegs)).
Proof.
  intros fd1 fd2 rb eb r fin t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s10 t3 t4 t5 t6 Fr fc s m Σ kx
    HB EGJ0 KX MC RC [j0 J0] EBC EBR HF1 HF2 FRM.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  pose proof fgeom as GM.
  (* run_end(&r, fin): the client footprint is the run's first RT_ES bytes *)
  rewrite <- fpc_runend.
  apply febindJ. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2c_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _ _
             (RUNENDK kx rrm [(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] r (FR + 688) (FR + 1072) fin ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact RC|]. unfold RT_RUN.
      split; [lia|]. split; [lia|]. split; [exists j0; exact J0|].
      split; [split; [exact (fcl_at _ s m HB (FR + 688) 320 ltac:(lia) ltac:(lia) ltac:(lia))| Z.div_mod_to_equations; lia]|].
      split; [exact (proj1 (frsha m MC))| exact (fhomeJ _ s m HB (FR + 688) 320 ltac:(lia) ltac:(lia))].
    (* KFIX F1 / F2: run_end's caller frame, its SITE_TRACES row (v6: found by computation) *)
    - apply (RtHarnCf.harn_cf_uw m lffa_ret_re (wz fsp) sp0 rax s0x);
        [unfold lffa_ret_re; RtHarnCf.harn_row| unfold lffa_ret_re; lia| exact HENT| rewrite USP; lia|
         Z.div_mod_to_equations; lia| exact (ftop_fr16 m (proj1 MC))].
    - pose proof (fstk _ (proj2 (HHS HRunEnd))) as FSK. clear - FSK. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & [j1 J1]).
  cbv beta in ENV1.
  destruct (frun_call _ _ s s1 m m1 [(FR + 688, FR + 688 + RT_ES)] j1 (repeat z8 40) HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  { constructor; [cbn [fst snd]; unfold RT_ES; lia| constructor]. }
  { exact J1. }
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  assert (EBC1 : rw_cells psegs m1 (FR + 688 + 296) [C8 (wz (addr eb))]).
  { eapply ao_carryK; [exact AO1| exact EBC| |]; cbn [cells_size csize].
    - intros x Hx. unfold fkept. right; left. lia.
    - cbn [disjoint_from]. unfold RT_ES. lia. }
  rewrite ret_pc_even by (unfold lffa_ret_re; first [reflexivity| lia]).
  (* F22: on to free(BUF) *)
  pose proof lffa_f22_proof as F22. unfold lffa_f22_stmt in F22.
  eapply wsJ_evt.
  { apply (F22 (wz lffa_ret_re) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) s8 s10 (wz FR) t3b t4b t5b t6b
             Fb fcb m1 (addr rb)). }
  intros ms2 ->.
  rewrite <- fpc_free.
  apply febindJ. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2c_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _ _
             (FREEK (kx - 1 * wC) rrm [(eb, RT_PIECE_MAX)] [] rb RT_PIECE_MAX ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s1 m1 HB1).
    - split; [reflexivity| exact (fs_heldK _ _ _ HB1)].
    (* KFIX F1: the call's caller frame, its row [ra;        ] *)
    - apply (RtHarnCf.harn_cf_uw m1 lffa_ret_fb (wz fsp) sp0 rax s0x);
        [unfold lffa_ret_fb; RtHarnCf.harn_row| unfold lffa_ret_fb; lia| exact HENT| rewrite USP; lia| Z.div_mod_to_equations; lia|
         exact (ftop_fr16 m1 (proj1 MC1))].
    - pose proof (fstk _ (proj2 (HCS RCFree))) as FSK. clear - FSK. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ΣJ2 ms3 (POST & GLJ2).
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  cbv beta in ENV2.
  destruct (fleaf_call _ [(eb, RT_PIECE_MAX)] s1 s2' m1 m2 (repeat z8 40) HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
  pose proof (fretJ _ rrm ΣJ2 _ s2' m2 HB2 GLJ2 (kx - 2 * wC) ltac:(fcost2)) as EGJ2.
  assert (EBC2 : rw_cells psegs m2 (FR + 688 + 296) [C8 (wz (addr eb))]).
  { eapply ao_carryK; [exact AO2| exact EBC1| |]; cbn [cells_size csize].
    - intros x Hx. unfold fkept. right; left. lia.
    - exact I. }
  rewrite ret_pc_even by (unfold lffa_ret_fb; first [reflexivity| lia]).
  (* F23: on to free(EBUF) *)
  pose proof lffa_f23_proof as F23. unfold lffa_f23_stmt in F23.
  eapply wsJ_evt.
  { apply (F23 (wz lffa_ret_fb) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
             (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) s8 (wz (addr rb)) s10 (wz FR) t3c t4c t5c t6c
             Fc fcc m2 FR (addr eb)); [exact GM| eapply roc_eq; [exact (proj1 EBC2)| lia]| lia]. }
  intros ms4 ->.
  apply febindJ. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2c_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _ _
             (FREEK (kx - 2 * wC) rrm [] [] eb RT_PIECE_MAX ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s2' m2 HB2).
    - split; [reflexivity| exact (fs_heldK _ _ _ HB2)].
    (* KFIX F1: the call's caller frame, its row [ra;        ] *)
    - apply (RtHarnCf.harn_cf_uw m2 lffa_ret_fe (wz fsp) sp0 rax s0x);
        [unfold lffa_ret_fe; RtHarnCf.harn_row| unfold lffa_ret_fe; lia| exact HENT| rewrite USP; lia| Z.div_mod_to_equations; lia|
         exact (ftop_fr16 m2 (proj1 MC2))].
    - pose proof (fstk _ (proj2 (HCS RCFree))) as FSK. clear - FSK. lia.
    - rewrite USP. exact G16.
    - exact FRM2. }
  intros [] s3' ΣJ3 ms5 (POST & GLJ3).
  destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                    & m3 & -> & FRM3 & ENV3 & FRAME3 & KEEP3 & _).
  cbv beta in ENV3.
  destruct (fleaf_call _ [] s2' s3' m2 m3 (repeat z8 40) HB2 MC2 FRAME3 ENV3) as (HB3 & MC3 & AO3).
  pose proof (fretJ _ rrm ΣJ3 _ s3' m3 HB3 GLJ3 (kx - 3 * wC) ltac:(fcost2)) as EGJ3.
  rewrite ret_pc_even by (unfold lffa_ret_fe; first [reflexivity| lia]).
  (* F24: on to close(FD0) *)
  pose proof lffa_f24_proof as F24. unfold lffa_f24_stmt in F24.
  eapply wsJ_evt.
  { apply (F24 (wz lffa_ret_fe) (wz fsp) gp tp t0d t1d t2d sp0 (wz S1) a0d a1d a2d a3d a4d a5d a6d a7d
             (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd2) s8 (wz (addr rb)) s10 (wz FR) t3d t4d t5d t6d
             Fd fcd m3 fd1). }
  intros ms6 ->.
  rewrite <- fpc_close.
  apply febindJ. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (CLOSEK (kx - 3 * wC) rrm [] fd1 ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s3' m3 HB3).
    - split; [reflexivity| lia].
    - first [pose proof (fstk _ (proj2 HFC)) as FSK; clear - FSK; lia| pose proof (fstk _ (proj2 HFS)) as FSK; clear - FSK; lia| rewrite USP; lia].
    - rewrite USP. exact G16.
    - exact FRM3. }
  intros [] s4' ΣJ4 ms7 (POST & GLJ4).
  destruct POST as (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e & Fe & fce
                    & m4 & -> & FRM4 & ENV4 & FRAME4 & KEEP4 & _).
  cbv beta in ENV4.
  destruct (fleaf_call _ [] s3' s4' m3 m4 (repeat z8 40) HB3 MC3 FRAME4 ENV4) as (HB4 & MC4 & AO4).
  pose proof (fretJ _ rrm ΣJ4 _ s4' m4 HB4 GLJ4 (kx - 4 * wC) ltac:(fcost2)) as EGJ4.
  rewrite ret_pc_even by (unfold lffa_ret_c0; first [reflexivity| lia]).
  (* F25: on to close(FD1) *)
  pose proof lffa_f25_proof as F25. unfold lffa_f25_stmt in F25.
  eapply wsJ_evt.
  { apply (F25 (wz lffa_ret_c0) (wz fsp) gp tp t0e t1e t2e sp0 (wz S1) a0e a1e a2e a3e a4e a5e a6e a7e
             (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) s8 (wz (addr rb)) s10 (wz FR) t3e t4e t5e t6e
             Fe fce m4 fd2). }
  intros ms8 ->.
  rewrite <- fpc_close.
  eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (CLOSEK (kx - 4 * wC) rrm [] fd2 ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s4' m4 HB4).
    - split; [reflexivity| lia].
    - first [pose proof (fstk _ (proj2 HFC)) as FSK; clear - FSK; lia| pose proof (fstk _ (proj2 HFS)) as FSK; clear - FSK; lia| rewrite USP; lia].
    - rewrite USP. exact G16.
    - exact FRM4. }
  intros [] s5' ΣJ5 ms9 (POST & GLJ5).
  destruct POST as (t0f & t1f & t2f & a0f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & Ff & fcf
                    & m5 & -> & FRM5 & ENV5 & FRAME5 & KEEP5 & _).
  cbv beta in ENV5.
  destruct (fleaf_call _ [] s4' s5' m4 m5 (repeat z8 40) HB4 MC4 FRAME5 ENV5) as (HB5 & MC5 & AO5).
  pose proof (fretJ _ rrm ΣJ5 _ s5' m5 HB5 GLJ5 (kx - 5 * wC) ltac:(fcost2)) as EGJ5.
  rewrite ret_pc_even by (unfold lffa_ret_c1; first [reflexivity| lia]).
  (* F25r: the exit *)
  destruct (fsh_piece m5 _ 66 16 MC5 ltac:(lia)) as [jk3 J66].
  pose proof MC5 as (_ & (x0 & HD5) & _ & _ & _ & J134 & J86 & _).
  pose proof LAWS as (L_mi & _).
  pose proof HB5 as (E5 & _).
  pose proof lffa_ext_f25r_proof as F25R. unfold lffa_ext_f25r_stmt in F25R.
  eapply evt_cut.
  { apply (F25R (wz lffa_ret_c1) (wz fsp) gp tp t0f t1f t2f sp0 (wz S1) a0f a1f a2f a3f a4f a5f a6f a7f
             (wz (FR + 688)) (wz SHB) (wz fd1) (wz fd2) s8 (wz (addr rb)) s10 (wz FK) t3f t4f t5f t6f x0
             (repeat z8 54) jk3 (repeat z8 40) Ff fcf m5 FR);
      [exact GM| exact J66| exact J86| exact J134| exact HD5| exact (L_mi _ _ _ _ _ _ _ E5)]. }
  intros ms' (m' & -> & _ & _ & _ & _ & MU & WM & MI').
  rewrite fFKu.
  eapply (fexit_wJ s5' m5 m' ΣJ5 (kx - 5 * wC) (repeat z8 40)
            [(shad FR + 66, shad FR + 82); (shad FR + 86, shad FR + 126); (shad FR + 134, shad FR + 188)]);
    [exact HB5| exact EGJ5| lia| exact MC5| exact FRM5| exact MU| exact WM| exact MI'|].
  repeat constructor; cbn [fst snd]; lia.
Qed.

(** ** 4. The tail: stream_done, ebuf used up, read(FD1, EBUF, N) at EOF (F20, F21), then the cleanup *)

Lemma mf_tailAJ : forall (fd1 fd2 : Z) (rb eb : ptr) (r : mrun z) (total : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem)
    (Σ : RT_iface.rts RT) (kx : Z),
  hfA fd1 fd2 rb eb r s m -> envGk kx rrm Σ c s m ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) sp0 tp lo ->
  kb + 8 * wC <= kx -> 0 <= total < 2 ^ 64 -> frm0 fc ->
  JMs (e_bind e (mfile_tail e z r total) (fun y => let (finished, r2) := y in
                 e_bind e (mrun_end e z r2 finished) (fun _ => e_bind e (e_free e rb) (fun _ =>
                 e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2)))))) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_sd) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 688)) (wz total) a2 a3 a4 a5 a6 a7
             (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) (wz total) (wz (addr rb)) s10 (wz FR)
             t3 t4 t5 t6)
        Fr (wz lffa_stream_done) fc None m (seg_rom psegs)).
Proof.
  intros fd1 fd2 rb eb r total t0 t1 t2 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 Fr fc s m Σ kx HF EGJ0 KX TOT FRM.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as GM.
  destruct HF as (HB & MC & RC & [j0 J0] & ES & ((buf & EES) & EBP & EBH & EBW) & II & RBP & RBH & RBW & HF1 & HF2).
  (* stream_done(&r, total): reads the core *)
  rewrite <- fpc_sdone.
  apply febindJ. unfold mfile_tail. apply febindJ. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (SDONEK kx rrm [(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] r (FR + 688) (FR + 1072) total ltac:(fcost))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact RC|]. unfold RT_RUN.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact (proj1 (frsha m MC))|].
      split; [exact (fcl_at _ s m HB (FR + 688) 320 ltac:(lia) ltac:(lia) ltac:(lia))|
              exact (fhomeJ _ s m HB (FR + 688) 320 ltac:(lia) ltac:(lia))].
    - pose proof (fstk _ (proj2 (HHS HStreamDone))) as FSK. clear - FSK. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & RC1).
  cbv beta in ENV1, RC1.
  destruct (fleaf_call _ _ s s1 m m1 (repeat z8 40) HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  assert (EBW1 : wr_at psegs m1 (addr eb) RT_PIECE_MAX).
  { apply (wr_at_keeps_rA _ m m1 (addr eb) RT_PIECE_MAX (addr eb) (addr eb + RT_PIECE_MAX) KEEP1); [| lia| lia| exact EBW].
    cbn [fp_of map fst snd]. left. reflexivity. }
  assert (J1 : rw_cells psegs m1 (FR + 688) [CB 320 j0])
    by (apply (fcarry0 m m1 _ _ AO1 J0); cbn [cells_size csize]; lia).
  rewrite ret_pc_even by (unfold lffa_ret_sd; first [reflexivity| lia]).
  cbv beta. rewrite EES.
  destruct buf as [|b0 buf'].
  2:{ (* ebuf not used up: the model aborts (the C's abort()) *)
      cbn [is_nil negb]. apply feabortJ. }
  cbn [is_nil negb].
  (* ebuf used up: its cells, from es_relA *)
  rewrite EES in ES. cbn [es_relA] in ES. destruct ES as (H & EC1 & EC2 & _ & EHR & _).
  change (rlen (@nil Z)) with 0 in EC2, EHR. rewrite Z.sub_0_r in EC2.
  assert (EC2' : rw_cells psegs m1 (FR + 688 + 296) [C8 (wz (addr eb)); C8 (wz H); C8 (wz H)])
    by (apply (fcarry0 m m1 _ _ AO1 EC2); cbn [cells_size csize]; lia).
  (* F20: on to read(FD1, EBUF, N) *)
  pose proof lffa_f20_proof as F20. unfold lffa_f20_stmt in F20.
  eapply wsJ_evt.
  { apply (F20 (wz lffa_ret_sd) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz total) (wz (addr rb)) s10 (wz FR) t3b t4b t5b t6b
             Fb fcb m1 FR fd2 (addr eb) H);
      [exact GM| eapply roc_eq; [exact (proj1 EC2')| lia]| lia| unfold RT_PIECE_MAX in EHR; lia]. }
  intros ms2 ->.
  rewrite <- fpc_read.
  apply febindJ. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (READK (kx - 1 * wC) rrm [] ((rb, RT_PIECE_MAX) :: rown r) eb RT_PIECE_MAX fd2 RT_PIECE_MAX ltac:(fcost)
                ltac:(unfold RT_PIECE_MAX; lia))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s1 m1 HB1).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [unfold RT_PIECE_MAX; reflexivity|].
      split; [split; [lia| unfold RT_PIECE_MAX; lia]|]. split; [lia|]. split; [lia|]. split; [exact EBW1|].
      eapply (acc_in_owned addr env _ _ _ _ _ _ _ eb RT_PIECE_MAX); [exact LSO| exact (fesp _ s1 m1 HB1)| | lia| lia].
      left. reflexivity.
    - cbv beta. first [pose proof (fstk _ (proj2 HFC)) as FSK; clear - FSK; lia| pose proof (fstk _ (proj2 HFS)) as FSK; clear - FSK; lia| rewrite USP; lia].
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros got s2' ΣJ2 ms3 (POST & GLJ2).
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (_ & RG)).
  cbv beta in ENV2.
  destruct (fleaf_call _ ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s1 s2' m1 m2 (repeat z8 40) HB1 MC1 FRAME2
              ENV2) as (HB2 & MC2 & AO2).
  pose proof (fretJ _ rrm ΣJ2 _ s2' m2 HB2 GLJ2 (kx - 2 * wC) ltac:(fcost2)) as EGJ2.
  assert (RC2 : rcore r s2' m2 (FR + 688) (FR + 1072)).
  { eapply RCC; [exact RC1| exact FRAME2| | exact I|].
    - exact (fcl_at _ s1 m1 HB1 (FR + 688) RT_ES ltac:(lia) ltac:(unfold RT_ES; lia) ltac:(unfold RT_ES; lia)).
    - eapply keeps_incl; [exact KEEP2|]. cbn [app fp_of map]. apply incl_tl. apply incl_refl. }
  assert (J2 : rw_cells psegs m2 (FR + 688) [CB 320 j0])
    by (apply (fcarry0 m1 m2 _ _ AO2 J1); cbn [cells_size csize]; lia).
  assert (EBC2 : rw_cells psegs m2 (FR + 688 + 296) [C8 (wz (addr eb))]).
  { change [C8 (wz (addr eb)); C8 (wz H); C8 (wz H)] with ([C8 (wz (addr eb))] ++ [C8 (wz H); C8 (wz H)]) in EC2'.
    apply rwc_app in EC2'. destruct EC2' as [EBC1 _].
    apply (fcarry0 m1 m2 _ _ AO2 EBC1); cbn [cells_size csize]; lia. }
  rewrite ret_pc_even by (unfold lffa_ret_rd2; first [reflexivity| lia]).
  (* the EOF check: no byte left over (NR <= 0), else the model aborts; F21, on to run_end(&r, 1) *)
  lazymatch goal with
  | |- JM _ _ _ _ _ _ ?sx ?Q1 ?Σx (MS (mkR ?ra' ?sp' ?gp' ?tp' ?t0' ?t1' ?t2' ?s0' ?s1' _ ?a1' ?a2' ?a3' ?a4' ?a5' ?a6' ?a7'
                                ?s2' ?s3' ?s4' ?s5' ?s6' ?s7' ?s8' ?s9' ?s10' ?s11' ?t3' ?t4' ?t5' ?t6')
                           ?F' ?pc' ?fc' ?o' ?m' ?rom') =>
      assert (GO : forall NR, - 2 ^ 63 <= NR <= 0 ->
                JMs (e_ret e (true, r)) sx Q1 Σx
                  (MS (mkR ra' sp' gp' tp' t0' t1' t2' s0' s1' (wz NR) a1' a2' a3' a4' a5' a6' a7'
                           s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6') F' pc' fc' o' m' rom'))
  end.
  { intros NR HNR.
    pose proof lffa_f21_proof as F21. unfold lffa_f21_stmt in F21.
    eapply wsJ_evt.
    { apply (F21 (wz lffa_ret_rd2) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
               (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) (wz total) (wz (addr rb)) s10 (wz FR) t3c t4c t5c t6c
               Fc fcc m2 FR NR); lia. }
    intros ms4 ->.
    apply feretJ. apply evt_done. cbv beta iota.
    apply (mf_endAJ fd1 fd2 rb eb r true t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz total) s10 t3c t4c t5c t6c
             Fc fcc s2' m2 ΣJ2 (kx - 2 * wC)); [exact HB2| exact EGJ2| lia| exact MC2| exact RC2| exists j0; exact J2| exact EBC2| lia| exact HF1| exact HF2|
                              exact FRM2]. }
  destruct got as [bs|].
  - destruct RG as (A0 & RL & _ & _). subst a0c.
    destruct (Z.ltb_spec 0 (rlen bs)) as [GT|LE].
    + (* a byte left over: the file is longer than the run's output, the model aborts *)
      apply feabortJ.
    + apply (GO (rlen bs)). unfold rlen in *. lia.
  - subst a0c. apply (GO (-1)). lia.
Qed.

(** ** 5. The loop (v6): read(FD0, BUF, d[k].in); F17e / F17z / F17p; deflate_step; F18l / F18e / F19s / F19e *)

Lemma mf_loopAJ : forall (fuel : nat) (fd1 fd2 : Z) (rb eb : ptr) (r : mrun z) (total : Z) (dk : nat) (Qs : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem)
    (Σ : RT_iface.rts RT) (kx : Z),
  Qs = FR + 1120 + 24 * ((Z.of_nat dk mod 2 ^ 64) mod Z.of_nat (p_nd pl)) ->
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
         evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x
                                 s7x s8x s9x s10x s11x s'' ms2 /\ envGk kb rrm Σ'' c s'' (ms_mem ms2) [] sp0 tp lo)
           ms'') Σ' ms')
    Σ (MS (mkR (wz lffa_ret_rd) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd1) (wz (addr rb))
             (wz (st_in (dstep pl (Z.to_nat (Z.of_nat dk mod 2 ^ 64))))) a3 a4 a5 a6 a7 (wz Qs) (wz (shad FR)) (wz FK)
             (wz SHB) (wz fd1) (wz fd2) (wz total) (wz (addr rb)) (wz (Z.of_nat dk mod 2 ^ 64)) (wz FR)
             t3 t4 t5 t6)
        Fr (wz lffa_read) fc None m (seg_rom psegs)).
Proof.
  induction fuel as [|f IH].
  { intros. cbn [mfile_loop]. apply feunrJ. }
  intros fd1 fd2 rb eb r total dk Qs t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc s m Σ kx EQs HF EGJ0 KL HFU ITO TOTR DKT DTT FRM.
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat f) wC ltac:(lia) HZC) as NNF. pose proof (Z.mul_nonneg_nonneg (Z.of_nat f) wL ltac:(lia) (proj1 HZL)) as NNFL. (* [U7] *) pose proof (HRPOT r) as RP0. (* [U7] *)
  cbn [mfile_loop].
  set (km := Z.of_nat dk mod 2 ^ 64) in *.
  assert (KMR : 0 <= km < 2 ^ 64) by (unfold km; apply Z.mod_pos_bound; lia).
  assert (KMD : km = Z.of_nat dk) by (unfold km; apply Z.mod_small; lia).
  assert (KM1 : (km + 1) mod 2 ^ 64 = Z.of_nat (S dk) mod 2 ^ 64)
    by (unfold km; rewrite Nat2Z.inj_succ, <- Z.add_1_r, Zplus_mod_idemp_l; reflexivity).
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as FRMG.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  destruct HPOK as [POK IFL].
  destruct HF as (HB & MC & RC & [j0 J0] & ES & ((buf & EES) & EBP & EBH & EBW) & II & RBP & RBH & RBW & HF1 & HF2).
  pose proof MC as (TOP & HDR & PLC & _).
  pose proof RBH as RBH'. pose proof EBH as EBH'. unfold RT_PIECE_MAX in RBH', EBH'.
  destruct (fdstep_slot m (FR + 1072) pl (Z.to_nat km) PLC POK) as (SLOT & (SIN & SOUT & SFL) & SF5 & NDR).
  fold (dstep pl (Z.to_nat km)) in SLOT, SIN, SOUT, SFL, SF5.
  rewrite Z2Nat.id in SLOT by lia.
  set (jj := km mod Z.of_nat (p_nd pl)) in *.
  replace (FR + 1072 + 48 + 24 * jj) with Qs in SLOT by lia.
  assert (JJ : 0 <= jj < 8) by (unfold jj; pose proof (Z.mod_pos_bound km (Z.of_nat (p_nd pl)) ltac:(lia)); lia).
  (* read(fd1, rbuf, d[k].in) *)
  rewrite <- fpc_read.
  apply febindJ. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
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
  destruct (fleaf_call _ ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s s1 m m1 (repeat z8 40) HB MC FRAME1 ENV1)
    as (HB1 & MC1 & AO1).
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
  pose proof MC1 as (TOP1 & _ & PLC1 & _).
  pose proof (ftop_rd m1 TOP1) as (R8a & _ & _ & _ & _).
  destruct (fdstep_slot m1 (FR + 1072) pl (Z.to_nat km) PLC1 POK) as (SLOT1 & _).
  fold (dstep pl (Z.to_nat km)) in SLOT1. rewrite Z2Nat.id in SLOT1 by lia. fold jj in SLOT1.
  replace (FR + 1072 + 48 + 24 * jj) with Qs in SLOT1 by lia.
  assert (EBC1 : rw_cells psegs m1 (FR + 688 + 296) [C8 (wz (addr eb))]).
  { pose proof ES1 as ES1c. rewrite EES in ES1c. cbn [es_relA] in ES1c. destruct ES1c as (H1 & _ & EC & _).
    change [C8 (wz (addr eb)); C8 (wz H1); C8 (wz (H1 - rlen buf))]
      with ([C8 (wz (addr eb))] ++ [C8 (wz H1); C8 (wz (H1 - rlen buf))]) in EC.
    apply rwc_app in EC. destruct EC as [EC _]. exact EC. }
  rewrite ret_pc_even by (unfold lffa_ret_rd; first [reflexivity| lia]).
  (* the cleanup at fin = 0 from run_end's call, for any run r' the harness holds *)
  assert (TO_END : forall r' s' m' (Σ' : RT_iface.rts RT) (kx' : Z) (t0' t1' t2' a2' a3' a4' a5' a6' a7' s8' s10' t3' t4' t5' t6' : word)
                     (F' : bvmap 5 word) (fc' : bv 32),
             fhb ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r') s' m' ->
             envGk kx' rrm Σ' c s' m' ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r') sp0 tp lo -> kb + 6 * wC <= kx' ->
             fcells m' (repeat z8 40) ->
             rcore r' s' m' (FR + 688) (FR + 1072) -> (exists j : list byte, rw_cells psegs m' (FR + 688) [CB 320 j]) ->
             rw_cells psegs m' (FR + 688 + 296) [C8 (wz (addr eb))] -> frm0 fc' ->
             JMs (e_bind e (e_ret e (false, r')) (fun y => let (finished, r2) := y in
               e_bind e (mrun_end e z r2 finished) (fun _ => e_bind e (e_free e rb) (fun _ =>
               e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2)))))) s'
               (fun _ s'' Σ'' ms'' =>
                  evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x
                               s6x s7x s8x s9x s10x s11x s'' ms2 /\ envGk kb rrm Σ'' c s'' (ms_mem ms2) [] sp0 tp lo) ms'')
               Σ' (MS (mkR (wz lffa_ret_re) (wz fsp) gp tp t0' t1' t2' sp0 (wz S1) (wz (FR + 688)) (wz 0)
                        a2' a3' a4' a5' a6' a7' (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) s8'
                        (wz (addr rb)) s10' (wz FR) t3' t4' t5' t6')
                   F' (wz lffa_run_end) fc' None m' (seg_rom psegs))).
  { intros r' s' m' Σ' kx' t0' t1' t2' a2' a3' a4' a5' a6' a7' s8' s10' t3' t4' t5' t6' F' fc'
      HB' EG' KX' MC' RC' J' EBC' FRM'.
    apply febindJ. apply feretJ. apply evt_done. cbv beta iota.
    exact (mf_endAJ fd1 fd2 rb eb r' false t0' t1' t2' a2' a3' a4' a5' a6' a7' s8' s10' t3' t4' t5' t6'
             F' fc' s' m' Σ' kx' HB' EG' KX' MC' RC' J' EBC' ltac:(unfold RT_PIECE_MAX in *; lia) HF1 HF2 FRM'). }
  destruct got as [bs|].
  2:{ (* the read failed: F17e, then run_end(&r, 0) *)
      subst a0b.
      pose proof lffa_f17e_proof as F17E. unfold lffa_f17e_stmt in F17E.
      eapply wsJ_evt.
      { apply (F17E (wz lffa_ret_rd) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
                 (wz Qs) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) (wz total) (wz (addr rb)) (wz km) (wz FR)
                 t3b t4b t5b t6b Fb fcb m1 FR (-1)); [exact FRMG| rewrite US1; exact R8a| lia]. }
      intros ms2 ->.
      apply feretJ. apply evt_done. cbv beta iota.
      eapply TO_END; [exact HB1| exact EGJ1| lia| exact MC1| exact RC1| exists j0; exact J1| exact EBC1| exact FRM1]. }
  destruct RG as (A0 & RL & BB & BR). subst a0b.
  pose proof BB as BBB. apply bytes_at_bound in BBB. unfold zbytes in BBB. rewrite length_map in BBB.
  assert (RLB : 0 <= rlen bs <= RT_PIECE_MAX) by (unfold rlen in *; unfold RT_PIECE_MAX in *; lia).
  pose proof RLB as RLB'. unfold RT_PIECE_MAX in RLB'.
  (* deflate_step's pre, shared by both calls *)
  assert (ZM112 : zshR psegs m1 (bv_unsigned (wz fsp) - 112) 1).
  { rewrite USP. pose proof HB1 as (_ & _ & ZF1 & _). apply ZF1; [lia| lia| Z.div_mod_to_equations; lia]. }
  assert (RSH1 : rsha m1 (FR + 688) (FR + 1072)) by exact (frsha m1 MC1).
  assert (CR1 : client c s1 (wz fsp) (FR + 688) RT_RUN)
    by exact (fcl_at _ s1 m1 HB1 (FR + 688) 320 ltac:(lia) ltac:(lia) ltac:(lia)).
  assert (CP1 : client c s1 (wz fsp) (FR + 1072) 432)
    by exact (fcl_at _ s1 m1 HB1 (FR + 1072) 432 ltac:(lia) ltac:(lia) ltac:(lia)).
  assert (FCM1 : fcmpA z addr fd2 eb r s1 m1 (FR + 688)).
  { split; [exists buf; exact EES|]. split; [lia|]. split; [lia| exact EBW1]. }
  assert (QZ3 : zshR psegs m1 Qs 3).
  { pose proof (fslot_zsh m1 _ jj 0 3 MC1 JJ ltac:(lia) ltac:(lia) ltac:(lia)) as Z3.
    replace (FR + 1120 + 24 * jj + 8 * 0) with Qs in Z3 by lia. exact Z3. }
  assert (Q8 : Qs mod 8 = 0) by (rewrite EQs; Z.div_mod_to_equations; lia).
  destruct (Z.eqb_spec (rlen bs) 0) as [Z0|NZ].
  - (* EOF: the closing step, F17z, deflate_step(&r, rbuf, 0, Z_FINISH, d[k].out) *)
    rewrite Z0. cbn [Z.eqb].
    assert (BS0 : bs = []) by (destruct bs; [reflexivity| unfold rlen in Z0; cbn [length] in Z0; lia]).
    subst bs.
    pose proof lffa_f17z_proof as F17Z. unfold lffa_f17z_stmt in F17Z.
    eapply wsJ_evt.
    { apply (F17Z (wz lffa_ret_rd) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (shad FR)) (wz FK) (wz fd1) (wz fd2) (wz total) (wz km) (wz FR) t3b t4b t5b t6b Fb fcb m1
               FR (addr rb) Qs (st_in (dstep pl (Z.to_nat km))) (st_out (dstep pl (Z.to_nat km)))
               (st_flush (dstep pl (Z.to_nat km)))).
      - exact FRMG.
      - rewrite US1. exact R8a.
      - lia.
      - exact Q8.
      - lia.
      - exact QZ3.
      - exact SLOT1.
      - lia. }
    intros ms2 ->.
    rewrite <- fpc_dstep.
    apply febindJ. eapply JM_mono.
    { eapply GzCallJ3.call_contractJ3_eq. (* [U7] J3 *)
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
        unfold rlen; cbn [length]; lia.
      - pose proof (fstk _ (proj2 (HHS HDeflateStep))) as FSK. clear - FSK. lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
    intros [go r2] s2 ΣJ2 ms3 (POST & GLJ2). pose proof (HRPOT r2) as RP2. (* [U7] *)
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0' & RC2 & ES2 & FC2 & DT2 & II2 & [j2 J2] & IT2 & DTS2)).
    cbn [snd fst] in *.
    destruct (frun_call _ _ s1 s2 m1 m2 [(FR + 688, FR + 688 + RT_RUN)] j2 (repeat z8 40) HB1 MC1 FRAME2 ENV2)
      as (HB2 & MC2 & AO2).
    { constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]. }
    { exact J2. }
    pose proof (fretJ _ rrm ΣJ2 _ s2 m2 HB2 GLJ2 (kx - 2 * wL - rpot r + rpot r2) ltac:(fdst)) as EGJ2.
    assert (EBC2 : rw_cells psegs m2 (FR + 688 + 296) [C8 (wz (addr eb))]).
    { destruct FC2 as ((buf2 & EES2) & _). pose proof ES2 as ES2c. rewrite EES2 in ES2c. cbn [es_relA] in ES2c.
      destruct ES2c as (H2 & _ & EC & _).
      change [C8 (wz (addr eb)); C8 (wz H2); C8 (wz (H2 - rlen buf2))]
        with ([C8 (wz (addr eb))] ++ [C8 (wz H2); C8 (wz (H2 - rlen buf2))]) in EC.
      apply rwc_app in EC. destruct EC as [EC _]. exact EC. }
    rewrite ret_pc_even by (unfold lffa_ret_dsf; first [reflexivity| lia]).
    cbv beta iota.
    destruct go; cbn [negb] in A0'; subst a0c.
    + (* returned 0: F19s, then the tail at stream_done's call *)
      pose proof lffa_f19s_proof as F19S. unfold lffa_f19s_stmt in F19S.
      eapply wsJ_evt.
      { apply (F19S (wz lffa_ret_dsf) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) (wz (addr rb)) (wz km) (wz FR)
                 t3c t4c t5c t6c Fc fcc m2 FR total). }
      intros ms4 ->.
      apply feretJ. apply evt_done. cbv beta iota.
      apply (mf_tailAJ fd1 fd2 rb eb r2 total t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz km)
               t3c t4c t5c t6c Fc fcc s2 m2 ΣJ2 (kx - 2 * wL - rpot r + rpot r2)); [| exact EGJ2| lia| lia| exact FRM2].
      split; [exact HB2|]. split; [exact MC2|]. split; [exact RC2|]. split; [exists j2; exact J2|].
      split; [exact ES2|]. split; [exact FC2|]. split; [exact (II2 eq_refl)|].
      split; [lia|]. split; [lia|].
      split; [apply (wr_at_keeps_rA _ m1 m2 (addr rb) RT_PIECE_MAX (addr rb) (addr rb + RT_PIECE_MAX) KEEP2);
                [left; reflexivity| lia| lia| exact RBW1]|].
      split; lia.
    + (* returned non-zero: F19e, then run_end(&r, 0) *)
      pose proof lffa_f19e_proof as F19E. unfold lffa_f19e_stmt in F19E.
      eapply wsJ_evt.
      { apply (F19E (wz lffa_ret_dsf) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) (wz total) (wz (addr rb)) (wz km) (wz FR)
                 t3c t4c t5c t6c Fc fcc m2 FR 1); [lia| lia]. }
      intros ms4 ->.
      apply feretJ. apply evt_done. cbv beta iota.
      eapply TO_END; [exact HB2| exact EGJ2| lia| exact MC2| exact RC2| exists j2; exact J2| exact EBC2| exact FRM2].
  - (* a piece of NR > 0 bytes: F17p, deflate_step(&r, rbuf, NR, d[k].flush, d[k].out) *)
    replace (rlen bs =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
    destruct (Z.ltb_spec (2 ^ 63 - 1) (total + rlen bs)) as [GOV|GOK]; cbv iota; [apply feabortJ|].
    pose proof lffa_f17p_proof as F17P. unfold lffa_f17p_stmt in F17P.
    eapply wsJ_evt.
    { apply (F17P (wz lffa_ret_rd) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (shad FR)) (wz FK) (wz fd1) (wz fd2) (wz km) (wz FR) t3b t4b t5b t6b Fb fcb m1
               FR (addr rb) total (rlen bs) Qs (st_in (dstep pl (Z.to_nat km))) (st_out (dstep pl (Z.to_nat km)))
               (st_flush (dstep pl (Z.to_nat km)))).
      - exact FRMG.
      - rewrite US1. exact R8a.
      - lia.
      - exact Q8.
      - lia.
      - exact QZ3.
      - exact SLOT1.
      - lia.
      - lia.
      - lia.
      - lia.
      - lia. }
    intros ms2 ->.
    rewrite <- fpc_dstep.
    apply febindJ. eapply JM_mono.
    { eapply GzCallJ3.call_contractJ3_eq. (* [U7] J3 *)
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
        lia.
      - pose proof (fstk _ (proj2 (HHS HDeflateStep))) as FSK. clear - FSK. lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
    intros [go r2] s2 ΣJ2 ms3 (POST & GLJ2). pose proof (HRPOT r2) as RP2. (* [U7] *)
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0' & RC2 & ES2 & FC2 & DT2 & II2 & [j2 J2] & IT2 & DTS2)).
    cbn [snd fst] in *.
    destruct (frun_call _ _ s1 s2 m1 m2 [(FR + 688, FR + 688 + RT_RUN)] j2 (repeat z8 40) HB1 MC1 FRAME2 ENV2)
      as (HB2 & MC2 & AO2).
    { constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]. }
    { exact J2. }
    pose proof (fretJ _ rrm ΣJ2 _ s2 m2 HB2 GLJ2 (kx - 2 * wL - rpot r + rpot r2) ltac:(fdst)) as EGJ2.
    assert (EBC2 : rw_cells psegs m2 (FR + 688 + 296) [C8 (wz (addr eb))]).
    { destruct FC2 as ((buf2 & EES2) & _). pose proof ES2 as ES2c. rewrite EES2 in ES2c. cbn [es_relA] in ES2c.
      destruct ES2c as (H2 & _ & EC & _).
      change [C8 (wz (addr eb)); C8 (wz H2); C8 (wz (H2 - rlen buf2))]
        with ([C8 (wz (addr eb))] ++ [C8 (wz H2); C8 (wz (H2 - rlen buf2))]) in EC.
      apply rwc_app in EC. destruct EC as [EC _]. exact EC. }
    rewrite ret_pc_even by (unfold lffa_ret_ds; first [reflexivity| lia]).
    cbv beta iota.
    destruct go; cbn [negb] in A0'; subst a0c.
    + (* returned 0: F18l, the next read *)
      pose proof MC2 as (TOP2 & _ & PLC2 & _).
      pose proof (ftop_rd m2 TOP2) as (_ & _ & _ & R48 & R56).
      destruct (fplan_flags m2 (FR + 1072) pl PLC2) as [_ FL36].
      replace (FR + 1072 + 36) with (FR + 1108) in FL36 by lia.
      set (km' := (km + 1) mod 2 ^ 64) in *.
      assert (KMR' : 0 <= km' < 2 ^ 64) by (unfold km'; apply Z.mod_pos_bound; lia).
      assert (KM1' : km' = km + 1) by (unfold km'; apply Z.mod_small; lia).
      destruct (fdstep_slot m2 (FR + 1072) pl (Z.to_nat km') PLC2 POK) as (SLOT2 & (SIN2 & _ & _) & _).
      fold (dstep pl (Z.to_nat km')) in SLOT2, SIN2.
      rewrite Z2Nat.id in SLOT2 by lia.
      set (jj' := km' mod Z.of_nat (p_nd pl)) in *.
      replace (FR + 1072 + 48 + 24 * jj') with (FR + 1120 + 24 * jj') in SLOT2 by lia.
      assert (JJ' : 0 <= jj' < 8) by (unfold jj'; pose proof (Z.mod_pos_bound km' (Z.of_nat (p_nd pl)) ltac:(lia)); lia).
      pose proof lffa_f18l_proof as F18L. unfold lffa_f18l_stmt in F18L.
      eapply wsJ_evt.
      { apply (F18L (wz lffa_ret_ds) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz fd2) (wz (rlen bs + total)) (wz FR)
                 t3c t4c t5c t6c Fc fcc m2 FR fd1 (addr rb) km (Z.of_nat (p_nd pl))
                 (FR + 1120 + 24 * jj') (st_in (dstep pl (Z.to_nat km')))).
        - exact FRMG.
        - rewrite US1. exact R48.
        - rewrite US1. exact R56.
        - exact FL36.
        - lia.
        - lia.
        - unfold jj'. rewrite KM1'. reflexivity.
        - pose proof (fslot_zsh m2 _ jj' 0 3 MC2 JJ' ltac:(lia) ltac:(lia) ltac:(lia)) as Z3.
          replace (FR + 1120 + 24 * jj' + 8 * 0) with (FR + 1120 + 24 * jj') in Z3 by lia. exact Z3.
        - exact (fslot_in _ _ _ _ _ SLOT2).
        - lia. }
      intros ms4 ->.
      (* the registers as the next round's: k + 1 and the total, mod 2^64, as the model keeps them *)
      rewrite <- (U_rt_entry_file.lff_wz_mod (km + 1)), <- (U_rt_entry_file.lff_wz_mod (rlen bs + total)).
      replace (rlen bs + total) with (total + rlen bs) by lia.
      unfold jj' in *. unfold km' in *. rewrite KM1 in *.
      assert (TS : (total + rlen bs) mod 2 ^ 64 = total + rlen bs) by (apply Z.mod_small; lia).
      assert (TR' : 0 <= (total + rlen bs) mod 2 ^ 64 < 2 ^ 64) by (rewrite TS; lia).
      assert (DK' : Z.of_nat (S dk) <= (total + rlen bs) mod 2 ^ 64) by (rewrite TS; clear - DKT NZ RLB; lia).
      assert (DT' : 0 <= zc_dtin z (m_ds z r2) <= (total + rlen bs) mod 2 ^ 64)
        by (rewrite TS; clear - DT2 DTS2 DTT RLB; lia).
      pose proof (IH fd1 fd2 rb eb r2 ((total + rlen bs) mod 2 ^ 64) (S dk) (FR + 1120 + 24 * ((Z.of_nat (S dk) mod 2 ^ 64)
               mod Z.of_nat (p_nd pl))) t0c t1c t2c a3c a4c a5c a6c a7c t3c t4c t5c t6c Fc fcc s2 m2 ΣJ2
               (kx - 2 * wL - rpot r + rpot r2) eq_refl) as IH2.
      apply IH2; [| exact EGJ2| lia| lia| exact IT2| exact TR'| exact DK'| exact DT'| exact FRM2].
      clear IH2 TS TR' DK' DT' KM1' KMD.
      split; [exact HB2|]. split; [exact MC2|]. split; [exact RC2|]. split; [exists j2; exact J2|].
      split; [exact ES2|]. split; [exact FC2|]. split; [exact (II2 eq_refl)|].
      split; [lia|]. split; [lia|].
      split; [apply (wr_at_keeps_rA _ m1 m2 (addr rb) RT_PIECE_MAX (addr rb) (addr rb + RT_PIECE_MAX) KEEP2);
                [left; reflexivity| lia| lia| exact RBW1]|].
      split; lia.
    + (* returned non-zero: F18e, then run_end(&r, 0) *)
      pose proof lffa_f18e_proof as F18E. unfold lffa_f18e_stmt in F18E.
      eapply wsJ_evt.
      { apply (F18E (wz lffa_ret_ds) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) (wz (rlen bs + total)) (wz (addr rb)) (wz FR)
                 t3c t4c t5c t6c Fc fcc m2 FR km 1); [lia| lia]. }
      intros ms4 ->.
      apply feretJ. apply evt_done. cbv beta iota.
      eapply TO_END; [exact HB2| exact EGJ2| lia| exact MC2| exact RC2| exists j2; exact J2| exact EBC2| exact FRM2].
Qed.

(** ** 6. From run_init's call: run_init, the read buffer and ebuf (F14 .. F16), the comparison source, the loop *)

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

Lemma mf_runAJ : forall (fuel : nat) (fd1 fd2 : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z),
  fhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo ->
  kb + rpmax + nmd + 2 * Z.of_nat fuel * wL + 13 * wC <= kx -> (fuel <= fuelB)%nat -> fcells m (repeat z8 40) -> (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) ->
  frm0 fc -> 3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 ->
  JMs (mfile_runA fuel fd1 fd2) s
    (fun _ s' Σ' ms' =>
       evt psegs (fun ms2 => mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x
                               s9x s10x s11x s' ms2 /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lffa_ret_ri) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 688)) (wz (FR + 1072)) a2 a3 a4 a5 a6 a7
             (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) s8 s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz lffa_run_init) fc None m (seg_rom psegs)).
Proof using step nexit silent MR RT St ptr Cl e z addr env frame client cstk hstk fcstk fsstk ffr ffrel ffcells ffheld LF8 LF9 rcore rown LAWS MON CLAWS L_cmono L_cown LSA LSOWN LFC LSF LSFREE LFF LSO RCX RCE ROE RCC glk JLAWS ARTM_ms MR_mat glk_mono cost_rta_malloc_spec need_rta_malloc_spec cost_rta_free_spec cost_rta_read_spec cost_rta_close_spec cost_rta_run_init_spec need_rta_run_init_spec cost_rta_stream_done_spec cost_rta_run_end_spec need_rta_deflate_step_file_spec cost_rta_fsfree_spec cost_rta_shclr_spec chkm hneed rpot rpb rps nmd rpmax HRPOT HRPM HRPB HNMD CHKM_R MALLOCK FREEK READK CLOSEK RUNINITK SDONEK RUNENDK DSTEPFK FSFREEK SHCLRK EA EA_OK c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 fuelB kb rrm wC wL HE0 HSPB HLO0 HLOSP HCS HHS HFC HFS HS1 HLOS HGEO HFK HFAKE HENT HAL0 HSHF HSHL HP HN HPN HLEN HDIN HPOK HREL HZ0 HKB HZC HZL FWM FWF FWR FWCL FWI FWSD FWE FWDS FWFF FWSH FNM1 FNM2 FNRI FNDS HRMX.
  intros fuel fd1 fd2 t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m Σ kx HB0 EGJ0 KR HFU MC0 [jr0 JR0] FRM HF1 HF2.
  pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wC ltac:(lia) HZC) as NNF. pose proof (Z.mul_nonneg_nonneg (Z.of_nat fuel) wL ltac:(lia) (proj1 HZL)) as NNFL. (* [U7] *)
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as FRMG.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  pose proof HPOK as [POK IFL].
  pose proof LAWS as (L_mi & _).
  pose proof MC0 as (TOP0 & _ & PLC0 & _).
  unfold mfile_runA.
  (* run_init(&r, &plan) *)
  rewrite <- fpc_runinit.
  apply febindJ. eapply JM_mono.
  { apply (GzCallJ.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (RUNINITK kx rrm [] pl (FR + 688) (FR + 1072) ltac:(fcost)
                ltac:(pose proof (FNRI (FR + 688) (FR + 1072)); cbn [length]; lia))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s m HB0).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exists jr0; exact JR0|].
      split; [exact PLC0|]. split; [exact POK|]. unfold RT_RUN. split; [lia|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [left; lia|].
      split; [exact (fcl_at _ s m HB0 (FR + 688) 320 ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [Z.div_mod_to_equations; lia|].
      split; [exact (fhomeJ _ s m HB0 (FR + 688) 320 ltac:(lia) ltac:(lia))|]. split; [exact (frsha m MC0)|].
      split; [exact (fcl_at _ s m HB0 (FR + 1072) 432 ltac:(lia) ltac:(lia) ltac:(lia))| exact (fchk_run _ s m HB0)].
    - pose proof (fstk _ (proj2 (HHS HRunInit))) as FSK. clear - FSK. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros r0 s1 ΣJ1 ms1 (POST & GLJ1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RC0 & ES0 & EES0 & IO0 & DT0 & II0 & [j1 J1])).
  cbn [app] in ENV1.
  destruct (frun_call [] (rown r0) s s1 m m1 [(FR + 688, FR + 688 + RT_RUN)] j1 (repeat z8 40) HB0 MC0 FRAME1 ENV1)
    as (HB1 & MC1 & _).
  { constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]. }
  { exact J1. }
  pose proof (fretJ _ rrm ΣJ1 _ s1 m1 HB1 GLJ1 (kx - 1 * wC) ltac:(fcost2)) as EGJ1.
  rewrite ret_pc_even by (unfold lffa_ret_ri; first [reflexivity| lia]).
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
  (* F14: on to malloc for the read buffer *)
  pose proof lffa_f14_proof as F14. unfold lffa_f14_stmt in F14.
  eapply wsJ_evt.
  { apply (F14 (wz lffa_ret_ri) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) s8 s9 s10 (wz FR) t3b t4b t5b t6b Fb fcb m1). }
  intros ms2 ->.
  rewrite <- fpc_malloc.
  apply fxmallocJ. replace (RT_PIECE_MAX =? 0) with false by reflexivity.
  eapply JM_mono.
  { apply (GzCallJ.call_contractJ2c_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _ _
             (MALLOCK (kx - 1 * wC) rrm (rown r0) RT_PIECE_MAX ltac:(fcost)
                ltac:(pose proof (FNM1 r0 RT_PIECE_MAX); lia) ltac:(unfold RT_PIECE_MAX, RT_MALLOC_MAX; lia))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s1 m1 HB1).
    - split; [reflexivity| exact (fs_heldK _ _ _ HB1)].
    (* KFIX F1: the call's caller frame, its row [ra;        ] *)
    - apply (RtHarnCf.harn_cf_uw m1 lffa_ret_mb (wz fsp) sp0 rax s0x);
        [unfold lffa_ret_mb; RtHarnCf.harn_row| unfold lffa_ret_mb; lia| exact HENT| rewrite USP; lia| Z.div_mod_to_equations; lia|
         exact (ftop_fr16 m1 (proj1 MC1))].
    - pose proof (fstk _ (proj2 (HCS RCMalloc))) as FSK. clear - FSK. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [rb|] s2' ΣJ2 ms3 (POST & GLJ2); [| exact I].
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (RA0 & RAP & RAB & RWR & RBS & RDJ)).
  subst a0c. pose proof RAB as RAB'. unfold RT_PIECE_MAX in RAB'.
  destruct (fleaf_call _ ((rb, RT_PIECE_MAX) :: rown r0) s1 s2' m1 m2 (repeat z8 40) HB1 MC1 FRAME2 ENV2)
    as (HB2 & MC2 & AO2).
  pose proof (fretJ _ rrm ΣJ2 _ s2' m2 HB2 GLJ2 (kx - 2 * wC) ltac:(fcost2)) as EGJ2.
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
  rewrite ret_pc_even by (unfold lffa_ret_mb; first [reflexivity| lia]).
  (* F15: r.efd = fd2; on to malloc for ebuf *)
  pose proof lffa_f15_proof as F15. unfold lffa_f15_stmt in F15.
  eapply wsJ_evt.
  { apply (F15 (wz lffa_ret_mb) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
             (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) s8 s9 s10 (wz FR) t3c t4c t5c t6c (wz (-1)) Fc fcc m2
             FR fd2 (addr rb)).
    - exact FRMG.
    - replace (FR + 976) with (FR + 688 + 288) by lia. exact C1b2.
    - lia.
    - lia.
    - exact (L_mi _ _ _ _ _ _ _ (proj1 HB2)). }
  intros ms4 (m3 & -> & EFD3 & MU3 & WM3 & MI3).
  replace (FR + 976) with (FR + 688 + 288) in EFD3, MU3 by lia.
  replace (FR + 980) with (FR + 688 + 292) in MU3 by lia.
  destruct (fwrite _ s2' m2 m3 [] [(FR + 688 + 288, FR + 688 + 292)] HB2 MU3 WM3 MI3) as [HB3 AO3].
  { constructor. }
  { constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof (fwriteJ (kx - 2 * wC) rrm ΣJ2 _ s2' m2 m3 [] [(FR + 688 + 288, FR + 688 + 292)] HB2 EGJ2 MU3 WM3 MI3
                ltac:(constructor) ltac:(constructor; [cbn [fst snd]; lia| constructor])) as EGJ2w.
  assert (MC3 : fcells m3 (repeat z8 40)).
  { apply (fcells_ao ([] ++ [(FR + 688 + 288, FR + 688 + 292)]) m2 m3 _ AO3 MC2).
    constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof (fown_apart _ s2' m2 HB2) as OWA2.
  assert (RC3 : rcore r0 s2' m3 (FR + 688) (FR + 1072)).
  { eapply RCX; [exact RC2| exact MU3| exact WM3| exact MI3|].
    unfold apart_iv. constructor; [| constructor].
    constructor; [cbn [fst snd]; unfold RT_ES; lia|].
    pose proof (Forall_inv_tail OWA2) as OWR. eapply Forall_impl; [| exact OWR]. intros [l h]; cbn [fst snd]; lia. }
  assert (XW3 : forall A cs, rw_cells psegs m2 A cs -> A + Z.of_nat (cells_size cs) <= FR + 688 + 288
                  \/ FR + 688 + 292 <= A -> rw_cells psegs m3 A cs).
  { intros A cs H HA. eapply rw_cells_transport; [exact H| exact MU3| exact WM3|]. cbn [disjoint_from]. lia. }
  pose proof (XW3 _ _ C1a2 ltac:(cbn [cells_size csize]; lia)) as C1a3.
  pose proof (XW3 _ _ C2a2 ltac:(cbn [cells_size csize]; lia)) as C2a3.
  pose proof (XW3 _ _ C2b2 ltac:(cbn [cells_size csize]; lia)) as C2b3.
  pose proof (XW3 _ _ JA2 ltac:(cbn [cells_size csize]; lia)) as JA3.
  pose proof (XW3 _ _ JB2 ltac:(cbn [cells_size csize]; lia)) as JB3.
  (* malloc: ebuf *)
  rewrite <- fpc_malloc.
  apply fxmallocJ. replace (RT_PIECE_MAX =? 0) with false by reflexivity.
  eapply JM_mono.
  { apply (GzCallJ.call_contractJ2c_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _ _
             (MALLOCK (kx - 2 * wC) rrm ((rb, RT_PIECE_MAX) :: rown r0) RT_PIECE_MAX ltac:(fcost)
                ltac:(pose proof (FNM2 r0 rb RT_PIECE_MAX RT_PIECE_MAX); cbn [length]; lia)
                ltac:(unfold RT_PIECE_MAX, RT_MALLOC_MAX; lia))).
    - eapply fespJ; eassumption.
    - exact (fesp _ s2' m3 HB3).
    - split; [reflexivity| exact (fs_heldK _ _ _ HB3)].
    (* KFIX F1: the call's caller frame, its row [ra;        ] *)
    - apply (RtHarnCf.harn_cf_uw m3 lffa_ret_me (wz fsp) sp0 rax s0x);
        [unfold lffa_ret_me; RtHarnCf.harn_row| unfold lffa_ret_me; lia| exact HENT| rewrite USP; lia| Z.div_mod_to_equations; lia|
         exact (ftop_fr16 m3 (proj1 MC3))].
    - pose proof (fstk _ (proj2 (HCS RCMalloc))) as FSK. clear - FSK. lia.
    - rewrite USP. exact G16.
    - exact FRM2. }
  intros [eb|] s3' ΣJ3 ms5 (POST & GLJ3); [| exact I].
  destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                    & m4 & -> & FRM4 & ENV4 & FRAME4 & KEEP4 & (EA0 & EAP & EAB & EWR & EBS & EDJ)).
  subst a0d. pose proof EAB as EAB'. unfold RT_PIECE_MAX in EAB'.
  destruct (fleaf_call _ ((eb, RT_PIECE_MAX) :: (rb, RT_PIECE_MAX) :: rown r0) s2' s3' m3 m4 (repeat z8 40) HB3 MC3
              FRAME4 ENV4) as (HB4 & MC4 & AO4).
  pose proof (fretJ _ rrm ΣJ3 _ s3' m4 HB4 GLJ3 (kx - 3 * wC) ltac:(fcost2)) as EGJ3.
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
  rewrite ret_pc_even by (unfold lffa_ret_me; first [reflexivity| lia]).
  (* F16: r.ebuf = ebuf, k = 0, total = 0; on to the loop's first read(fd1, rbuf, d[0].in) *)
  pose proof MC4 as (TOP4 & _ & PLC4 & _).
  pose proof (ftop_rd m4 TOP4) as (_ & _ & _ & R48 & R56).
  destruct (fplan_flags m4 (FR + 1072) pl PLC4) as [_ FL36].
  replace (FR + 1072 + 36) with (FR + 1108) in FL36 by lia.
  destruct (fdstep_slot m4 (FR + 1072) pl 0 PLC4 POK) as (SLOT0 & (SIN0 & SOUT0 & SFL0) & _ & NDR).
  change (Z.of_nat 0) with 0 in SLOT0. rewrite Z.mod_0_l in SLOT0 by lia. rewrite Z.mul_0_r, Z.add_0_r in SLOT0.
  replace (FR + 1072 + 48) with (FR + 1120) in SLOT0 by lia.
  pose proof (fslot_in _ _ _ _ _ SLOT0) as DIN0.
  pose proof lffa_f16_proof as F16. unfold lffa_f16_stmt in F16.
  eapply wsJ_evt.
  { apply (F16 (wz lffa_ret_me) (wz fsp) gp tp t0d t1d t2d sp0 (wz S1) a1d a2d a3d a4d a5d a6d a7d
             (wz (shad FR)) (wz FK) (wz fd2) s8 s10 (wz FR) t3d t4d t5d t6d (wz 0) Fd fcd m4 FR fd1 (addr rb) (addr eb)
             (Z.of_nat (p_nd pl)) (FR + 1120) (st_in (nth (Nat.modulo 0 (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH)))).
    - exact FRMG.
    - replace (FR + 984) with (FR + 688 + 296) by lia. exact C2a4.
    - rewrite US1. exact R48.
    - rewrite US1. exact R56.
    - exact FL36.
    - reflexivity.
    - exact DIN0.
    - pose proof (fslot_zsh m4 _ 0 0 3 MC4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Z3.
      replace (FR + 1120 + 24 * 0 + 8 * 0) with (FR + 1120) in Z3 by lia. exact Z3.
    - lia.
    - lia.
    - lia.
    - exact (L_mi _ _ _ _ _ _ _ (proj1 HB4)). }
  intros ms6 (m5 & -> & EB5 & MU5 & WM5 & MI5).
  replace (FR + 984) with (FR + 688 + 296) in EB5, MU5 by lia.
  replace (FR + 992) with (FR + 688 + 304) in MU5 by lia.
  destruct (fwrite _ s3' m4 m5 [] [(FR + 688 + 296, FR + 688 + 304)] HB4 MU5 WM5 MI5) as [HB5 AO5].
  { constructor. }
  { constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof (fwriteJ (kx - 3 * wC) rrm ΣJ3 _ s3' m4 m5 [] [(FR + 688 + 296, FR + 688 + 304)] HB4 EGJ3 MU5 WM5 MI5
                ltac:(constructor) ltac:(constructor; [cbn [fst snd]; lia| constructor])) as EGJ3w.
  assert (MC5 : fcells m5 (repeat z8 40)).
  { apply (fcells_ao ([] ++ [(FR + 688 + 296, FR + 688 + 304)]) m4 m5 _ AO5 MC4).
    constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof (fown_apart _ s3' m4 HB4) as OWA4.
  assert (RC5 : rcore r0 s3' m5 (FR + 688) (FR + 1072)).
  { eapply RCX; [exact RC4| exact MU5| exact WM5| exact MI5|].
    unfold apart_iv. constructor; [| constructor].
    constructor; [cbn [fst snd]; unfold RT_ES; lia|].
    pose proof (Forall_inv_tail (Forall_inv_tail OWA4)) as OWR. eapply Forall_impl; [| exact OWR].
    intros [l h]; cbn [fst snd]; lia. }
  assert (XW5 : forall A cs, rw_cells psegs m4 A cs -> A + Z.of_nat (cells_size cs) <= FR + 688 + 296
                  \/ FR + 688 + 304 <= A -> rw_cells psegs m5 A cs).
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
  - unfold hfA. rewrite ROE.
    change (m_es z (mset_es z r0 (MFile fd2 eb []))) with (@MFile ptr fd2 eb []).
    change (m_iin z (mset_es z r0 (MFile fd2 eb []))) with (m_iin z r0).
    split; [exact HB5|]. split; [exact MC5|]. split; [apply RCE; exact RC5|]. split; [exact J5|].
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
