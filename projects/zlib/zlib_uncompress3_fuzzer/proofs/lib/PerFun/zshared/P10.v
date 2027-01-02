(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the walks of __libc_free and nontrivial_free written once over each function's
   code facts (each function's code as an item list computed from the plain image; the build's addresses and kit
   definitions as section variables; each kit theorem that a walk uses as a section hypothesis with its statement, and
   the parts of the representation that the walks read as section hypotheses closed by projection; ___errno_location's
   effect as a section hypothesis; the definitions that the walks' statements use renamed with the prefix p10_; lemmas
   renamed with the prefix fw_; helper lemmas carried or adapted to the form that the walk's steps leave; a boolean
   computation (p10_zl) in place of lia on goals with no variable),
   from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_D.v (lines 24-29, 31-39,
   41-56, 58-66, 68-136: testbit_false_ge, lor_lxor_ones64, rfg_post, rntf_fg; adapted from usage_sub_word);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_E.v (lines 22-39, 42-50, 52-88,
   90-186, 188-193, 195-206, 208-216, 218-331: land_mod_pow2, act_mask_le4, rat9c_post, rntf_deqself, rntf_deq,
   rat00_post, rntf_postdeq; adapted from the Ltac rraw_store_finish);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_F.v (lines 23-111, 113-114,
   116-180: zeros32_cells, rntf_seq, rntf_top);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_H.v (lines 33, 36-37, 39-59,
   62-69, 71-81, 83-89, 94-104, 111-113, 115-118, 120-121, 124-144, 146-186, 188-319, 321-372: meta_word_mod32, mr, sc,
   mask, maskw, sp', G, G28, SELF, HD, GUARD, CTXW, PHEAD, POST, RAT, rentry_cases, rentry_post, rmid_ctx, rmaskw_range,
   rpost_common, rntf_notall, rntf_fge, rntf_okchk, rntf_entry; adapted from meta_word_sc52, rmaskw_zero);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocRep.v (lines 62-70, 73-79, 81-86,
   97-102, 104-110, 119-131, 133-134, 161-170, 197-208, 211-221, 223-233, 235-242, 244-249, 411-419, 421-429, 431-475,
   478-502, 595-643, 709-748: the bodies of rsecw, rctx_head_cells; parts of the bodies of rmrep_ctx, rmrep_globals,
   rgroup_rep, rmrep_groups, rshadow_rep, rmrep_shadow, rregions_wf, rmrep; the statements of rctx_head_cells_tl,
   rmrep_meta_chunk, rmrep_wr8, rmrep_wr16, rmrep_shadow_read, rmrep_transport_high, rsize_classes_read, rarea_conc,
   rmrep_set_active, rmrep_group_read, rgroup_conc, rmrep_area_check_read, rmrep_ctx_secret_read);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B.v (lines 118-204, 295-300,
   347-357, 371-377, 379-382, 386-387, 389-398, 400-414, 425-427, 457-481, 484-491: the body of rntf_ret_post; part of
   the body of rfree_fp; the statements of rmeta_slot_bounds, rpres_except_of_munch_cov, rfree_fp_stack,
   rmrep_put_meta_frame, rfree_fp_meta, rfree_fp_ctx, rmrep_ctx_frameW, rmrep_seq_read, rfree_fp_mono, rfree_fp_group);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocTree.v (lines 363-366: the
   statements of rpres_except_trans, rpres_except_mono);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_get_meta.v (lines 35-36, 143-210,
   218-228: the statements of sllw1_word', rget_meta_spec, runlock_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_B.v (lines 23-32, 34-41, 43-123,
   125-180: rftriv_post, rfree_triv, rfree_tocall; the statement of rfree_fp_meta0);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_A.v (lines 24-25, 27-40, 42-48,
   50-60, 62-143, 145-222, 224-359: zx32_wz, meta_word_sc2, meta_word_pg, rfhead_post, rfree_head3, rfree_head2,
   rfree_head); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_C.v (lines 23-31,
   33-66, 68-78, 80-114, 136-156, 158-186: rffin_post, rfree_fin0, rfmun_post, rfree_tomunmap, rfree_fin1; the statement
   of rmrep_transport_frame_errno);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_A.v (lines 23-24, 27-30, 32-37,
   39-46, 49-76, 78-126, 128-137, 139-283: rntf_frame, rntf_ret, rntf_aor, rntf_frame_remerge, rntf_fm; adapted from the
   Ltacs rmeta_open, rmeta_close, rmeta_chunk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B3.v (lines 25-44, 46-65,
   67-85, 87-130, 132-133: the statements of rmrep_set_usage, rmrep_set_seq, rmrep_set_unmap_seq, rmrep_group_hdr_zero,
   rmrep_grp_del_eq); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_C.v (lines
   22-30, 33-41, 43-58, 60-201: rqpath_post, rntf_qpath; the statement of rconc_meta_inj; adapted from the Ltac
   rmeta_close2); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/F_ntf_F.v (lines 28-30,
   32-43, 45-46: the statements of fm_facts_ctx, seq_range_test, unmap_seqs_empty);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/F_ntf_H.v (lines 37-51, 73-75, 77-85:
   part of the body of entry_hyps; the statements of ntf_cond_unfold, okf_unfold);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_G.v (lines 23-32, 34-162,
   164-182: rnest_call_post, rntf_nest_call, rntf_nest_ret), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; and the
   statement of p9_get_meta_walk from projects/zlib/checksum_fuzzer/proofs/lib/zshared/P9.v. *)
(* Modified by Theorem Labs, 2026-12: 17 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 2 comments reworded: they name modules of the builds' Link files in the place of
   files that are gone. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; comments that gave a merged file's
   path give its new place; lines that got too long are broken; 13 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/P10.v, SHA-256
   10eed817a74b40822036db7f67851427ac38c779d827069984f41303f2aa3a9b; without its lists of instruction words, which have
   a file of their own; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P10.v, SHA-256
   ff7833fc1f48dbfc9c3e3b4f984482fef2843a2c980321c24291c1d102633d0b; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals SysStepAndMonadX WalkAndLiaTier0U Arr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  MachineStepsAndNumberGoals.ZBridge
  SysStepAndMonadX.SysStep WalkAndLiaTier0U.Walk Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SFModel_generalAndF_memset_general.
Import SFModel_generalAndF_memset_general.SFModel_general.SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require MallocRep
  MallocTree F_malloc_free MallocKit_AB MallocKit_B3And4More.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc.MallocRep
  MallocTree
  F_malloc_free MallocKit_AB MallocKit_B3And4More.MallocKit_B3 MallocKit_B3And4More.MallocModel_B
  MallocKit_B3And4More.F_ntf_B MallocKit_B3And4More.F_ntf_C.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree
  MallocAnd3More
  MallocCtrl.
Import STree MallocAnd3More.Malloc MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import get_meta_c __unlock_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymStepAndSymAcc
  SharedWalkSteps SymAmoAddAnd5More SymPlainAnd3More SymRet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P10_generalAnd4More.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymAmoAddAnd5More.SymStep1 SymPlainAnd3More.SymPlain SymRet.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_f_malloc_free.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac zs_idioms ::= zs_idioms_sf.
Local Ltac zs_idioms_in H ::= zs_idioms_sf_in H.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P9CodeAnd13More.
Export P9CodeAnd13More.P10Code.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Import P10_generalAnd4More.P10_general.P10.

Section ZFREE.
Variable segs : list Segment.
Variable za : Z.
Variables (s_get_meta s___malloc_size_classes s___libc_p3 s___malloc_lock s___lock s_nontrivial_free s___unlock
  s____errno_location s___munmap : Z).
Hypothesis ZCA : code_at segs za (fill za (__libc_free_items s_get_meta s___malloc_size_classes s___libc_p3
  s___malloc_lock s___lock s_nontrivial_free s___unlock s____errno_location s___munmap)).
Hypothesis ZOK : items_okb za 0 (__libc_free_items s_get_meta s___malloc_size_classes s___libc_p3 s___malloc_lock
  s___lock s_nontrivial_free s___unlock s____errno_location s___munmap) = true.
Variables (d_24 s___malloc_context s___stack_chk_fail_local : Z).
Hypothesis ZCN : code_at segs s_nontrivial_free (fill s_nontrivial_free (nontrivial_free_items d_24
  s___malloc_context s___malloc_size_classes s_get_meta s___stack_chk_fail_local)).
Hypothesis ZOKN : items_okb s_nontrivial_free 0 (nontrivial_free_items d_24 s___malloc_context s___malloc_size_classes
  s_get_meta s___stack_chk_fail_local) = true.
Local Ltac StepFAndExecF.StepF.zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StepFAndExecF.StepF.acc_hint ::= acc_allF.
(* one instruction over the code hypothesis, from an evt goal back to an evt goal *)
Local Ltac MachineStepsAndNumberGoals.Step.step ::= apply (evtF_evt segs allF); pcnorm; sstep8_1 ZCA ZOK; apply
  evt_evtF_allF.
(** After a taken branch the pc reads [za + k + d]; [pcn] writes it [za + k'] before a walk's goal meets a lemma. *)
Local Ltac pcn := apply (evtF_evt segs allF); pcnorm; apply evt_evtF_allF.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __libc_free_items : simpl never.
Local Arguments nontrivial_free_items : simpl never.

Section CANSEC1. Context {rc : runConstT}.
(** The plain malloc kit, in the form of zshared/P9.v: its definitions as Variables, its theorems as Hypotheses with
    the kit's statements (segs for psegs); the parts of rmrep's body that the walk reads, as projections. *)
Variable RMREP : mstate -> (word -> option byte) -> Prop.
Variable RFP : mstate -> Z -> Z -> Z -> Prop.
Variable RPRES : (Z -> Prop) -> (word -> option byte) -> (word -> option byte) -> Prop.
Variable RRES : list (Z * Z).
Variables (IMG_LO SEG_TOP : Z).
Hypothesis H_regions : forall st m, RMREP st m -> forall rid r, (s_regions st) !! rid = Some r ->
  0 < r_base r /\ r_base r mod 4096 = 0 /\ 0 <= r_len r /\ r_base r + round_up_pg (r_len r) <= ATOP
  /\ ranges_free RRES (r_base r) (round_up_pg (r_len r)) = true.
Hypothesis H_shadow : forall st m, RMREP st m -> forall rid r, (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  wr_at segs m (r_base r) (round_up_pg (r_len r))
  /\ forall o v, 0 <= o < round_up_pg (r_len r) -> cell_read (get_shadow st rid) o = Known v ->
       bytes_at segs m (r_base r + o) [b8 v] /\ 0 <= v < 256.
Hypothesis H_meta_bounds : forall st m g, RMREP st m -> meta_slot st g ->
  0 < conc st g /\ conc st g + 40 <= ATOP /\ (conc st g + 40 <= IMG_LO \/ SEG_TOP <= conc st g) /\ conc st g mod 4 = 0
  /\ conc st g mod 4096 >= 24.
Hypothesis H_meta_chunk : forall st m g, RMREP st m -> meta_slot st g ->
  rw_cells segs m (conc st g) (meta_cells st (get_meta_rec st g)).
Hypothesis H_rmrep_wr8 : forall st m p v r,
  RMREP st m -> ticks_ok st ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup -> 0 <= snd p < round_up_pg (r_len r) ->
  (forall b gh, (s_groups st) !! b = Some gh -> fst b = fst p -> ~ (snd b <= snd p < snd b + 9)) ->
  0 <= v < 256 ->
  RMREP (wr8 p v st) (write_to_mem m (wa (r_base r + snd p)) [b8 v]).
Hypothesis H_rmrep_wr16 : forall st m p v r,
  RMREP st m -> ticks_ok st ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup -> 0 <= snd p -> snd p + 2 <= round_up_pg (r_len r) ->
  (forall b gh, (s_groups st) !! b = Some gh -> fst b = fst p -> snd p + 2 <= snd b \/ snd b + 9 <= snd p) ->
  0 <= v < 65536 ->
  RMREP (wr16 p v st) (write_to_mem m (wa (r_base r + snd p)) (le2 (wz v))).
Hypothesis H_munch_cov : forall C W m m',
  munch W m m' -> wmono segs m m' -> ivs_covered C W -> RPRES C m m'.
Hypothesis H_fp_cell : forall st lo sp a rid r v, (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  r_base r <= a < r_base r + round_up_pg (r_len r) -> cell_read (get_shadow st rid) (a - r_base r) = Known v ->
  RFP st lo sp a.
Hypothesis H_fp_stack : forall st lo sp a, lo <= a < sp -> RFP st lo sp a.
Hypothesis H_shadow_read : forall st m rid r o v,
  RMREP st m -> (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  0 <= o < round_up_pg (r_len r) ->
  cell_read (get_shadow st rid) o = Known v ->
  ov_read_bytes segs m (wa (r_base r + o)) 1 = Some [b8 v] /\ 0 <= v < 256.
Hypothesis H_transport_high : forall st m m' W,
  RMREP st m -> munch W m m' -> wmono segs m m' -> W_high W -> RMREP st m'.
Hypothesis H_size_classes : forall m sc, mem_inv segs m -> 0 <= sc < 48 ->
  ov_read_bytes segs m (wa (s___malloc_size_classes + 2 * sc)) 2 = Some (le2 (wz (size_class sc))).
Hypothesis H_pres_trans : forall C m1 m2 m3, RPRES C m1 m2 -> RPRES C m2 m3 -> RPRES C m1 m3.
Hypothesis H_sllw1 : forall i, 0 <= i < 32 -> Z_to_bv 64 (bv_swrap 32 (Z.shiftl 1 (i mod 32))) = wz (sxv (2 ^ i)).
Hypothesis H_need_locks : forall st m, RMREP st m -> rw_cells segs m s___libc_p3 [C1 (b8 0)].
Hypothesis H_put_meta_frame : forall st m m' g mr',
  RMREP st m -> meta_slot st g ->
  munch [(conc st g, conc st g + META_SIZE)] m m' -> wmono segs m m' ->
  rw_cells segs m' (conc st g) (meta_cells st mr') ->
  RMREP (put_meta g mr' st) m'.
Hypothesis H_fp_meta0 : forall st st0 m lo sp q a, RMREP st m -> meta_slot st q -> s_regions st0 = s_regions st ->
  conc st q <= a < conc st q + 40 -> RFP st0 lo sp a.

(** get_meta's contract (Prog/get_meta_c.v's rget_meta_c), with the kit's RMREP in place of the contract file's
    rmrep. *)
Hypothesis H_get_meta : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 F fc m st (p : aptr) r g gh ar (b3 lo hi : Z),
  let sh := get_shadow st (fst p) in
  let po := snd p in
  let off16 := lo + 256 * hi in
  let idx := Z.land b3 31 in
  let base := aadd p (- (UNIT * off16) - UNIT) in
  let mr := get_meta_rec st g in
  RMREP st m -> mem_inv segs m ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup ->
  bv_unsigned a0 = r_base r + po -> po mod 16 = 0 ->
  16 <= po -> 16 * off16 + 16 <= po -> po + 16 <= round_up_pg (r_len r) ->
  cell_read sh (po - 4) = Known 0 -> cell_read sh (po - 3) = Known b3 ->
  cell_read sh (po - 2) = Known lo -> cell_read sh (po - 1) = Known hi ->
  (s_groups st) !! base = Some gh -> g_meta gh = Some g -> meta_slot st g -> 0 <= snd g ->
  m_mem mr = Some base ->
  (s_areas st) !! (area_of g) = Some ar -> a_check ar = c_secret (ctx st) ->
  c_init_done (ctx st) = 1 ->
  0 <= m_avail mr < 2^32 -> 0 <= m_freed mr < 2^32 -> 0 <= c_secret (ctx st) < 2^64 ->
  0 <= m_last_idx mr < 32 -> 0 <= m_freeable mr < 2 -> 0 <= m_sizeclass mr < 64 -> 0 <= m_maplen mr < 2^40 ->
  idx <= m_last_idx mr -> Z.testbit (m_avail mr) idx = false -> Z.testbit (m_freed mr) idx = false ->
  (m_sizeclass mr < 48 -> size_class (m_sizeclass mr) * idx <= off16 < size_class (m_sizeclass mr) * (idx + 1)) ->
  (48 <= m_sizeclass mr -> m_sizeclass mr = 63) ->
  (m_maplen mr <> 0 -> off16 <= m_maplen mr * 256 - 1) ->
  evt segs (rget_meta.rget_meta_post segs ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a6 a7
                                     (wz (conc st g)) off16 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
          (Z_to_bv 64 s_get_meta) fc None m (seg_rom segs)).

(** The thread pointer's value [RATP] and the stack guard's address [RSSP] are parameters; [H_ord] holds the order
    facts of the address parameters (one boolean, which a link proves by computation). *)
Variables (RATP RSSP : Z).
Hypothesis H_ord : (164 <=? RATP) && (RATP <=? ATOP_MIN) && (0 <=? s___malloc_lock) && (s___malloc_lock <? 2^64)
  && (0 <=? RSSP) && (RSSP <? 2^64) && (0 <=? s___malloc_context) && (s___malloc_context + 928 <=? ATOP_MIN)
  && (IMG_LO <=? s___malloc_context) && (s___malloc_context + 928 <=? SEG_TOP) = true.
(* [H_ord] as Props, once for all the walks below *)
Lemma fw_ord : 164 <= RATP /\ RATP <= ATOP_MIN /\ 0 <= s___malloc_lock /\ s___malloc_lock < 2^64 /\ 0 <= RSSP
  /\ RSSP < 2^64 /\ 0 <= s___malloc_context /\ s___malloc_context + 928 <= ATOP_MIN
  /\ IMG_LO <= s___malloc_context /\ s___malloc_context + 928 <= SEG_TOP.
Proof using H_ord.
  ltac2:(PinC.pin_clear [@RATP; @s___malloc_lock; @RSSP; @s___malloc_context; @IMG_LO; @SEG_TOP; @H_ord]).
  pose proof H_ord as RT. rewrite !andb_true_iff in RT.
  destruct RT as [[[[[[[[[R1 R2] R3] R4] R5] R6] R7] R8] R9] R10].
  apply Z.leb_le in R1, R2, R3, R5, R7, R8, R9, R10. apply Z.ltb_lt in R4, R6.
  repeat split; assumption.
Qed.

Hypothesis H_lock : forall st m, RMREP st m -> rw_cells segs m s___malloc_lock [C4 (wz 0)].
Hypothesis H_transport_frame_errno : forall st m m' (sp : Z),
  RMREP st m -> munch [(sp - 48, sp); (RATP - 164, RATP - 160)]%Z m m' -> wmono segs m m' -> ATOP <= sp - 48 ->
  RMREP st m'.
Hypothesis H_unlock : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 F fc m,
  bv_unsigned a0 = s___malloc_lock ->
  rw_cells segs m (bv_unsigned a0) [C4 (wz 0)] ->
  evt segs (runlock.runlock_post segs ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3 t4 t5 t6 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
          (Z_to_bv 64 s___unlock) fc None m (seg_rom segs)).
(* ___errno_location's contract, a callee's: from the call it returns to ra with a0 the thread's errno address, the
   other registers and the memory as they were *)
Hypothesis H_errno : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 F fc m,
  evt segs (fun ms' => exists a0' pc',
                ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                              t5 t6) F pc' fc None m (seg_rom segs)
                /\ a0' = Z_to_bv 64 (errno_addr tp) /\ pc' = ret_pc ra)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
          (Z_to_bv 64 s____errno_location) fc None m (seg_rom segs)).
(* From here a step takes the code hypotheses of the function the pc is in (SymRet's mpc and with_code). *)
Local Ltac MachineStepsAndNumberGoals.Step.step ::= apply (evtF_evt segs allF); mpc; pcnorm; with_code ltac:(fun CA OK
  => sstep8_1 CA OK);
  apply evt_evtF_allF.

(** Module RF_ntf_A's lemmas (nontrivial_free), over nontrivial_free's code hypothesis.  The regions' well-formedness
    [RWF] is a parameter; the guard word, the context's head cells and [RWF] are projections of RMREP; the kit's
    theorems are hypotheses with the kit's statements. *)
Variable RWF : mstate -> Prop.
Local Ltac ord2_facts := pose proof fw_ord as (_ & _ & _ & _ & RS1 & RS2 & RC1 & RC2 & RC3 & RC4);
  unfold ATOP_MIN in RC2.
Local Ltac SymAmo.amo_rng ::= first [ apply rng_allF; lia | assumption ].
Hypothesis H_guard : forall st m, RMREP st m -> rw_cells segs m RSSP [C8 CAN].
Hypothesis H_wf : forall st m, RMREP st m -> RWF st.
Hypothesis H_area_conc : forall st a ar, RWF st -> (s_areas st) !! a = Some ar ->
  exists r, (s_regions st) !! (fst a) = Some r /\ conc st a = r_base r + snd a
            /\ 0 <= snd a /\ snd a + 4096 <= round_up_pg (r_len r) /\ snd a mod 4096 = 0 /\ r_kind r <> RKGroup
            /\ 0 < r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= ATOP.
Hypothesis H_ctx_head : forall st m, RMREP st m ->
  rw_cells segs m s___malloc_context (C8 (wz (SECRET * c_init_done (ctx st))) :: tl (ctx_head_cells st)).
Hypothesis H_fp_meta : forall st m lo sp q a, RMREP st m -> meta_slot st q ->
  conc st q <= a < conc st q + 40 -> RFP st lo sp a.
Hypothesis H_fp_ctx : forall st lo sp a, s___malloc_context <= a < s___malloc_context + 928 -> RFP st lo sp a.
Hypothesis H_ctx_frameW : forall st st' m m' W, RMREP st m -> munch W m m' -> wmono segs m m' ->
  s_regions st' = s_regions st -> s_metas st' = s_metas st -> s_areas st' = s_areas st -> s_groups st' = s_groups st ->
  s_shadow st' = s_shadow st -> (s_atop st', s_secret st', s_reserved st') = (s_atop st, s_secret st, s_reserved st) ->
  (forall lo hi, In (lo, hi) W -> s___malloc_context <= lo /\ hi <= s___malloc_context + 928) ->
  (rw_cells segs m' s___malloc_context (C8 (wz (SECRET * c_init_done (ctx st'))) :: tl (ctx_head_cells st'))
   \/ (C8 (wz (SECRET * c_init_done (ctx st'))) :: tl (ctx_head_cells st')
         = C8 (wz (SECRET * c_init_done (ctx st))) :: tl (ctx_head_cells st)
       /\ forall lo hi, In (lo, hi) W -> s___malloc_context + 80 <= lo \/ hi <= s___malloc_context)) ->
  (u64arr segs m' (s___malloc_context + 80) (actives st') \/ (actives st' = actives st
     /\ forall lo hi, In (lo, hi) W -> s___malloc_context + 464 <= lo \/ hi <= s___malloc_context + 80)) ->
  (u64arr segs m' (s___malloc_context + 464) (usages st') \/ (usages st' = usages st
     /\ forall lo hi, In (lo, hi) W -> s___malloc_context + 848 <= lo \/ hi <= s___malloc_context + 464)) ->
  (u8arr segs m' (s___malloc_context + 848) (unmap_seqs st') \/ (unmap_seqs st' = unmap_seqs st
     /\ forall lo hi, In (lo, hi) W -> s___malloc_context + 880 <= lo \/ hi <= s___malloc_context + 848)) ->
  (u8arr segs m' (s___malloc_context + 880) (bouncess st') \/ (bouncess st' = bouncess st
     /\ forall lo hi, In (lo, hi) W -> s___malloc_context + 912 <= lo \/ hi <= s___malloc_context + 880)) ->
  (rw_cells segs m' (s___malloc_context + 912) (ctx_tail_cells st') \/ (ctx_tail_cells st' = ctx_tail_cells st
     /\ forall lo hi, In (lo, hi) W -> s___malloc_context + 928 <= lo \/ hi <= s___malloc_context + 912)) ->
  RMREP st' m'.
(* Module RF_ntf_A's rmeta_open, rmeta_close and rmeta_chunk over segs and the kit hypotheses *)
Local Ltac fw_meta_open cq MUq WMq :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(cq, cq + 40)]%Z mX) as MUq;
    pose proof (wmono_refl segs mX) as WMq end.
Local Ltac fw_meta_close MRold MSq MUq WMq CH st' MRnew :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRnew : RMREP st' mX)
      by (eapply H_put_meta_frame; [exact MRold | exact MSq | exact MUq | exact WMq |];
          eapply rw_cells_congr; [ | | | exact CH]; [reflexivity | reflexivity | cbn; ftauto]);
    clear MUq WMq CH end.
Local Ltac fw_meta_chunk MR MSq CH :=
  pose proof (H_meta_chunk _ _ _ MR MSq) as CH;
  rewrite ?meta_cells_put_meta in CH; unfold meta_cells in CH;
  rewrite ?get_meta_rec_put_same in CH;
  rewrite ?conc_put_meta, ?pw_put_meta in CH;
  cbn [m_prev m_next m_mem m_avail m_freed m_last_idx m_freeable m_sizeclass m_maplen meta_word meta0
       m_set_prev m_set_next m_set_mem m_set_avail m_set_freed Z.mul Z.add] in CH;
  rewrite ?meta_word_meta0 in CH; unfold pw in CH; cbn [oconc] in CH; unfold wz in CH.

(* The post at nontrivial_free's return is a kit definition (rntf_ret_post): a Variable here, with its defining
   equation over the kit's Variables. *)
Variable RRETP : word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word ->
  word -> word -> word -> bvmap 5 word -> bv 32 -> Z -> mstate -> (word -> option byte) -> mstate -> word -> word ->
  machine_state -> Prop.
Hypothesis H_rretp : RRETP = fun (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (lo : Z) (st : mstate) (m : word -> option byte) (st' : mstate) (a0v a1v : word) =>
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0v a1v a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ RPRES (RFP st lo (bv_unsigned sp)) m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ RMREP st' m'.

Lemma fw_ntf_ret : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
    t6 : word) F fc (m0 m : word -> option byte) (W : list (Z * Z)) (junk : list byte) (raw s0o s1o s2o s3o : word)
    st st' (lo : Z),
  RMREP st' m -> mem_inv segs m ->
  s1 = Z_to_bv 64 RSSP ->
  rw_cells segs m (bv_unsigned sp + -96) [CB 48 junk; C8 CAN; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 raw] ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  munch ((bv_unsigned sp - 96, bv_unsigned sp) :: W) m0 m -> wmono segs m0 m ->
  ivs_covered (RFP st lo (bv_unsigned sp)) W ->
  evt segs (RRETP raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m0 st' a2 a1)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x3a8)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES RSSP ZCN ZOKN H_ord H_guard H_transport_high H_munch_cov H_fp_stack RRETP H_rretp.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @RSSP; @ZCN; @ZOKN; @H_ord; @H_guard; @H_transport_high;
    @H_munch_cov; @H_fp_stack; @RRETP; @H_rretp]).
  intros until lo. intros MR' MI S1 FR ST LO LOLE MU WM COV.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (H_guard st' m MR') as GUARD.
  ord2_facts. atop_facts. subst s1.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp)]%Z m) as MUs. pose proof (wmono_refl segs m) as WMs.
  st1. st1. st1. if_cases K; zify_cond K. { exfalso. apply K. reflexivity. }
  st1. st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR2 : RMREP st' mX)
      by (eapply H_transport_high; [exact MR' | exact MUs | exact WMs | intros l h [E|[]]; inversion E; subst;
          atop_facts; lia]) end.
  clear MR' MUs WMs.
  release_frame FR ST (bv_unsigned sp).
  apply (H_munch_cov (RFP st lo (bv_unsigned sp))) in MU; [|exact WM|].
  2:{ cbn [ivs_covered]. split; [|exact COV]. intros x Hx. apply H_fp_stack. lia. }
  rewrite H_rretp. finish.
Qed.

Lemma fw_frame_remerge : forall m A (j0 : list byte) (z1 z2 z3 z4 z5 : word) rest,
  rw_cells segs m A (CB 8 j0 :: C8 z1 :: C8 z2 :: C8 z3 :: C8 z4 :: C8 z5 :: rest) ->
  rw_cells segs m A (CB 48 (j0 ++ le8 z1 ++ le8 z2 ++ le8 z3 ++ le8 z4 ++ le8 z5) :: rest).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A j0 z1 z2 z3 z4 z5 rest H. pose proof H as [[WF _] _]. destruct WF as [L0 WFr]. cbn in L0.
  eapply rw_cells_congr; [| | | exact H].
  - cbn [cells_bytes cbytes]. rewrite <- !app_assoc. reflexivity.
  - reflexivity.
  - split; [| destruct WFr as (_ & _ & _ & _ & _ & X); exact X]. cbn [cell_wf].
    rewrite !length_app, !length_le8, L0. reflexivity.
Qed.

Lemma fw_ntf_fm : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    : word) F fc (m : word -> option byte) (junk : list byte) (raw s0o s1o s2o s3o : word) st (g : aptr) (lo : Z),
  RMREP st m -> mem_inv segs m -> meta_slot st g ->
  fm_facts st g ->
  s1 = Z_to_bv 64 RSSP ->
  rw_cells segs m (bv_unsigned sp + -96) [CB 48 junk; C8 CAN; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 raw] ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt segs (RRETP raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m (MallocKit_B.fm_st st g) a2 a1)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g)) a1 a2 a3 a4 a5 a6
               a7 (Z_to_bv 64 s___malloc_context) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x2e4)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES IMG_LO SEG_TOP RSSP ZCN ZOKN H_ord H_guard H_transport_high H_munch_cov
    H_fp_stack H_meta_bounds H_meta_chunk H_put_meta_frame H_fp_meta H_ctx_head H_fp_ctx H_ctx_frameW RRETP H_rretp.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @IMG_LO; @SEG_TOP; @RSSP; @ZCN; @ZOKN; @H_ord; @H_guard;
    @H_transport_high; @H_munch_cov; @H_fp_stack; @H_meta_bounds; @H_meta_chunk; @H_put_meta_frame; @H_fp_meta;
    @H_ctx_head; @H_fp_ctx; @H_ctx_frameW; @RRETP; @H_rretp]).
  intros until lo. intros MR MI MSL FMF S1 FR ST LO LOLE.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp); (conc st g, conc st g + 40);
    (s___malloc_context, s___malloc_context + 928)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (H_meta_bounds st m g MR MSL) as GB.
  pose proof FR as [[[LJ _] _] _]. cbn in LJ.
  ord2_facts. atop_facts.
  fw_meta_chunk MR MSL CH.
  pose proof (H_ctx_head st m MR) as C1. unfold ctx_head_cells in C1. cbn [tl] in C1.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp)]%Z m) as MUs.
  st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRf : RMREP st mX)
      by (eapply H_transport_high; [exact MR | exact MUs | exact WM | intros l h [E|[]]; inversion E; subst;
          atop_facts; lia]) end.
  clear MUs.
  fw_meta_open (conc st g) MUg WMg.
  st1. st1.
  st1. st1.
  st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
  lazymatch type of CH with rw_cells _ _ ?A [?c0; ?c1; ?c2; C4 ?va; C4 ?vf; ?c5] =>
    assert (CH' : rw_cells segs mX A [c0; c1; c2; CB 8 (le4 va ++ le4 vf); c5])
      by (eapply rw_cells_congr; [ | | | exact CH]; [cbn [cells_bytes cbytes app]; rewrite <- ?app_assoc; reflexivity
          | reflexivity | cbn -[le4 app]; rewrite ?length_app, ?length_le4; cbn; ftauto]);
    clear CH; rename CH' into CH
  end end.
  st1. st1.
  st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
  lazymatch type of CH with rw_cells _ _ ?A [?c0; ?c1; ?c2; C8 ?z; ?c5] =>
    assert (CH' : rw_cells segs mX A [c0; c1; c2; C4 (wz 0); C4 (wz 0); c5])
      by (eapply rw_cells_congr; [ | | | exact CH]; [reflexivity | reflexivity | cbn; ftauto]);
    clear CH; rename CH' into CH
  end end.
  fw_meta_close MRf MSL MUg WMg CH (put_meta g meta0 st) MR0.
  set (st0 := put_meta g meta0 st) in MR0.
  assert (MSL0 : meta_slot st0 g) by (apply meta_slot_put_meta; exact MSL).
  fw_meta_chunk MR0 MSL0 CH0.
  st1. st1. if_cases K1; zify_cond K1. 2:{ exfalso. apply K1. reflexivity. }
  st1. st1. if_cases K2; zify_cond K2. 2:{ exfalso. apply K2. reflexivity. }
  clear CH0 K1 K2.
  st1. destruct (c_free_meta_head (ctx st)) as [head|] eqn:FMH.
  -
    destruct (FMF head FMH) as (NEh & MSh & pv & Hpv & NEp & MSp).
    pose proof (H_meta_bounds st m head MR MSh) as HB. pose proof (H_meta_bounds st m pv MR MSp) as PB.
    unfold pw, wz; cbn [oconc]. st1. if_cases K; zify_cond K. { exfalso. rewrite ?unsigned_lit in K by lia. lia. }
    clear K.
    fw_meta_open (conc st g) MUg WMg.
    fw_meta_chunk MR0 MSL0 CH.
    st1.
    fw_meta_close MR0 MSL0 MUg WMg CH (put_meta g (m_set_next (Some head) meta0) st0) MRa.
    set (stA := put_meta g (m_set_next (Some head) meta0) st0) in MRa.
    assert (MSha : meta_slot stA head) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSh).
    assert (MSga : meta_slot stA g) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSL).
    assert (MSpa : meta_slot stA pv) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSp).
    fw_meta_chunk MRa MSha CHh. rewrite get_meta_rec_put_other in CHh by exact NEh.
    unfold st0 in CHh. rewrite get_meta_rec_put_other in CHh by exact NEh. rewrite Hpv in CHh. cbn [oconc] in CHh.
    st1.
    clear CHh.
    fw_meta_open (conc st g) MUg WMg.
    fw_meta_chunk MRa MSga CH.
    st1.
    fw_meta_close MRa MSga MUg WMg CH (put_meta g (m_set_prev (Some pv) (m_set_next (Some head) meta0)) stA) MR1.
    unfold stA in MR1. rewrite put_meta_put_meta_same in MR1. clear MRa MSha MSga MSpa stA.
    set (st1 := put_meta g (m_set_prev (Some pv) (m_set_next (Some head) meta0)) st0) in MR1.
    assert (MSh1 : meta_slot st1 head) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSh).
    assert (MSg1 : meta_slot st1 g) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSL).
    assert (MSp1 : meta_slot st1 pv) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSp).
    munch_grow MU (conc st pv, conc st pv + 40). munch_grow MU (conc st head, conc st head + 40).
    fw_meta_open (conc st pv) MUp WMp.
    fw_meta_chunk MR1 MSp1 CH. unfold st1, st0 in CH. rewrite !get_meta_rec_put_other in CH by (exact NEp).
    st1.
    fw_meta_close MR1 MSp1 MUp WMp CH (put_meta pv (m_set_next (Some g) (get_meta_rec st pv)) st1) MR2.
    set (st2 := put_meta pv (m_set_next (Some g) (get_meta_rec st pv)) st1) in MR2.
    assert (MSh2 : meta_slot st2 head) by (apply meta_slot_put_meta; exact MSh1).
    assert (MSg2 : meta_slot st2 g) by (apply meta_slot_put_meta; exact MSg1).
    fw_meta_chunk MR2 MSg2 CH. unfold st2 in CH.
    rewrite get_meta_rec_put_other in CH by (intros E; apply NEp; symmetry; exact E).
    unfold st1 in CH. rewrite get_meta_rec_put_same in CH.
    cbn [m_prev m_next m_mem m_avail m_freed m_last_idx m_freeable m_sizeclass m_maplen meta_word meta0 m_set_prev
         m_set_next Z.mul Z.add oconc] in CH.
    st1. clear CH.
    fw_meta_open (conc st head) MUh WMh.
    fw_meta_chunk MR2 MSh2 CH.
    st1.
    fw_meta_close MR2 MSh2 MUh WMh CH (put_meta head (m_set_prev (Some g) (get_meta_rec st2 head)) st2) MR3.
    assert (EQ3 : MallocKit_B.fm_st st g = put_meta head (m_set_prev (Some g) (get_meta_rec st2 head)) st2).
    { unfold MallocKit_B.fm_st, MallocKit_B.queue_st. cbn [get_head]. rewrite ctx_put_meta, FMH.
      unfold MallocKit_B.fm_link.
      rewrite !upd_meta_put. rewrite (get_meta_rec_put_other st g meta0 head NEh), Hpv. cbn iota. rewrite !upd_meta_put.
      rewrite get_meta_rec_put_same.
      rewrite (get_meta_rec_put_other (put_meta g meta0 st) g _ pv NEp).
      rewrite (get_meta_rec_put_other st g meta0 pv NEp).
      reflexivity. }
    rewrite <- EQ3 in MR3. clear EQ3.
    st1.
    lazymatch goal with H : rw_cells segs _ (bv_unsigned sp + -96) _ |- _ =>
      apply fw_frame_remerge in H; rename H into FR' end.
    eapply fw_ntf_ret; [exact MR3 | assumption | exact S1 | exact FR' | exact ST | atop_facts; lia | lia | exact MU
                       | exact WM |].
    cbn [ivs_covered]. repeat split; intros x Hx.
    + eapply H_fp_meta; [exact MR | exact MSh | lia].
    + eapply H_fp_meta; [exact MR | exact MSp | lia].
    + eapply H_fp_meta; [exact MR | exact MSL | lia].
    + apply H_fp_ctx. lia.
  -
    unfold pw, wz; cbn [oconc]. st1. if_cases K; zify_cond K. 2:{ exfalso. rewrite ?unsigned_lit in K by lia. lia. }
    clear K.
    fw_meta_open (conc st g) MUg WMg.
    fw_meta_chunk MR0 MSL0 CH.
    st1. st1.
    fw_meta_close MR0 MSL0 MUg WMg CH (put_meta g (m_set_prev (Some g) (m_set_next (Some g) meta0)) st0) MRb.
    set (stB := put_meta g (m_set_prev (Some g) (m_set_next (Some g) meta0)) st0) in MRb.
    clear C1. pose proof (H_ctx_head stB _ MRb) as C1. unfold ctx_head_cells in C1. cbn [tl] in C1.
    rewrite FMH in C1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (munch_refl [(s___malloc_context + 16, s___malloc_context + 24)]%Z mX) as MUc;
      pose proof (wmono_refl segs mX) as WMc end.
    st1. st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR3 : RMREP (set_head LFree (Some g) stB) mX) end.
    { eapply (H_ctx_frameW stB _ _ _ _ MRb MUc WMc); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst. lia.
      - left. unfold ctx_head_cells. cbn [tl ctx set_head upd_ctx s_ctx set_free_meta_head c_secret c_init_done
          c_mmap_counter c_free_meta_head c_avail_meta c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift
          c_meta_area_head c_meta_area_tail c_avail_meta_areas].
        unfold pw at 4. cbn [oconc]. unfold wz at 4. exact C1.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia. }
    clear MUc WMc C1.
    assert (EQ3 : MallocKit_B.fm_st st g = set_head LFree (Some g) stB).
    { unfold MallocKit_B.fm_st, MallocKit_B.queue_st. cbn [get_head]. rewrite ctx_put_meta, FMH.
      unfold MallocKit_B.fm_single. rewrite upd_meta_put. fold st0. rewrite get_meta_rec_put_same. reflexivity. }
    rewrite <- EQ3 in MR3. clear EQ3.
    st1.
    lazymatch goal with H : rw_cells segs _ (bv_unsigned sp + -96) _ |- _ =>
      apply fw_frame_remerge in H; rename H into FR' end.
    eapply fw_ntf_ret; [exact MR3 | assumption | exact S1 | exact FR' | exact ST | atop_facts; lia | lia | exact MU
                       | exact WM |].
    cbn [ivs_covered]. repeat split; intros x Hx.
    + eapply H_fp_meta; [exact MR | exact MSL | lia].
    + apply H_fp_ctx. lia.
Qed.

(** The active-list array, a projection of RMREP; the kit's set_active theorem and rconc_meta_inj, hypotheses with the
   kit's statements. *)
Hypothesis H_actives : forall st m, RMREP st m -> u64arr segs m (s___malloc_context + 80) (actives st).
Hypothesis H_set_active : forall st m sc v,
  RMREP st m -> 0 <= sc < 48 ->
  RMREP (set_active sc v st) (write_to_mem m (wa (s___malloc_context + 80 + 8 * sc)) (le8 (pw st v))).
Hypothesis H_conc_inj : forall st m g q, RMREP st m -> meta_slot st g -> meta_slot st q ->
  conc st q = conc st g -> q = g.

(** The usage array, a projection of RMREP; the kit's set_usage theorem, a hypothesis with the kit's statement. *)
Hypothesis H_usages : forall st m, RMREP st m -> u64arr segs m (s___malloc_context + 464) (usages st).
Hypothesis H_set_usage : forall st m sc v,
  RMREP st m -> 0 <= sc < 48 ->
  RMREP (set_usage sc v st) (write_to_mem m (wa (s___malloc_context + 464 + 8 * sc)) (le8 (wz v))).
(* Module RF_ntf_E's rraw_store_finish over segs, with the context's address a Variable *)
Local Ltac fw_raw_store_finish A bs' FR ST MU WM SOK :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX ?a ?bs) _) =>
    replace (write_to_mem mX a bs) with (write_to_mem mX (wa A) bs')
      by (f_equal; try reflexivity; try (rewrite le1_lit by lia; reflexivity); unfold wa; f_equal; lia);
    let L := fresh "LEN" in
    assert (L : Z.of_nat (length bs') = Z.of_nat (length bs')) by reflexivity;
    rewrite ?length_le8, ?length_le4, ?length_le2 in L at 1; cbn [length] in L;
    apply (rw_cells_frame segs mX _ _ A bs') in FR;
      [| lia | rewrite <- L; lia | rewrite <- L; cbn [cells_size csize Nat.add]; lia];
    apply (stk_write segs mX _ _ A bs') in ST; [| lia | rewrite <- L; lia];
    apply (munch_write _ _ mX A bs') in MU; [| lia | rewrite <- L; lia | rewrite <- L; cbn [inside]; lia];
    apply (wmono_write segs _ mX (wa A) bs') in WM;
    lazymatch goal with HI : mem_inv segs mX |- _ =>
      apply (mem_inv_store segs mX (wa A) bs') in HI;
      [| first [ exact SOK | rewrite <- ?L; replace (wa A) with a by (unfold wa; f_equal; lia); exact SOK ] ]
    end;
    clear L SOK;
    let m' := fresh "m" in remember (write_to_mem mX (wa A) bs') as m' eqn:Em'; clear Em'
  end.

(** The kit's group read theorem, a hypothesis with the kit's statement. *)
Hypothesis H_group_read : forall st m b gh,
  RMREP st m -> (s_groups st) !! b = Some gh ->
  ov_read_bytes segs m (wa (conc st b)) 8 = Some (le8 (pw st (g_meta gh)))
  /\ exists w8 : byte, ov_read_bytes segs m (wa (conc st b + 8)) 1 = Some [w8]
                       /\ Z.land (bv_unsigned w8) 31 = g_active_idx gh.

(** Module RF_ntf_F's walks (nontrivial_free's sequence counts).  The kit's theorems are hypotheses with the kit's
    statements, and so are three lemmas of Malloc/MallocFacts_BpresAnd13More.v (module F_ntf_F) (fm_facts_ctx,
    seq_range_test and unmap_seqs_empty) with theirs: this file does not import Malloc/MallocFacts_BpresAnd13More.v
    (module F_ntf_F). *)
Hypothesis H_unmap_seqs : forall st m, RMREP st m -> u8arr segs m (s___malloc_context + 848) (unmap_seqs st).
Hypothesis H_ctx_tail : forall st m, RMREP st m -> rw_cells segs m (s___malloc_context + 912) (ctx_tail_cells st).
Hypothesis H_set_seq : forall st m v,
  RMREP st m -> 0 <= v < 256 ->
  RMREP (upd_ctx (set_seq v) st) (write_to_mem m (wa (s___malloc_context + 912)) [b8 v]).
Hypothesis H_set_unmap_seq : forall st m i v,
  RMREP st m -> 0 <= i < 32 ->
  RMREP (upd_ctx (fun c => set_unmap_seq_map (<[i := v]> (c_unmap_seq c)) c) st)
    (write_to_mem m (wa (s___malloc_context + 848 + i)) [b8 v]).
Hypothesis H_seq_read : forall st m a, RMREP st m -> a = wa (s___malloc_context + 912) ->
  ov_read_bytes segs m a 1 = Some [b8 (c_seq (ctx st))].
Hypothesis H_pres_mono : forall (C C' : Z -> Prop) m m', RPRES C m m' -> (forall a, C a -> C' a) -> RPRES C' m m'.
Hypothesis H_fp_mono : forall st st' lo sp sp' a,
  s_regions st' = s_regions st -> s_shadow st' = s_shadow st ->
  (forall b gh, (s_groups st') !! b = Some gh -> (s_groups st) !! b = Some gh) ->
  sp' <= sp ->
  RFP st' lo sp' a -> RFP st lo sp a.
Hypothesis H_fm_facts_ctx : forall st f g,
  c_free_meta_head (f (s_ctx st)) = c_free_meta_head (s_ctx st) -> fm_facts st g -> fm_facts (upd_ctx f st) g.
Hypothesis H_seq_range_test : forall sc, 0 <= sc <= 63 ->
  (31 < Z.land (sc + -7) 18446744073709551615 <-> sc_in_seq_range sc = false).
Hypothesis H_unmap_seqs_empty : forall st, unmap_seqs (upd_ctx (fun c => set_unmap_seq_map ∅ c) st) = zeros 32.

Lemma fw_ntf_seq : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F
    fc (m0 m : word -> option byte) (junk : list byte) (raw s0o s1o s2o s3o : word) st0 st (g p : aptr) (sc ns lo : Z),
  let mr := get_meta_rec st g in
  RMREP st m -> mem_inv segs m -> meta_slot st g -> mw_ok mr ->
  sc = m_sizeclass mr -> m_mem mr = Some p -> 0 <= ns < 256 ->
  fm_facts st g ->
  s1 = Z_to_bv 64 RSSP ->
  s_regions st = s_regions st0 -> s_shadow st = s_shadow st0 -> s_groups st = s_groups st0 ->
  munch [(bv_unsigned sp - 96, bv_unsigned sp); (s___malloc_context, s___malloc_context + 928)] m0 m ->
  wmono segs m0 m ->
  rw_cells segs m (bv_unsigned sp + -96) [CB 48 junk; C8 CAN; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 raw] ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt segs (RRETP raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st0 m0
              (MallocKit_B.fm_st (record_seq sc (upd_ctx (set_seq ns) st)) g) (Z_to_bv 64 (conc st p))
              (Z_to_bv 64 (m_maplen mr * 4096)))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g)) (Z_to_bv 64 sc)
               (Z_to_bv 64 ns) a3 a4 a5 a6 a7 (Z_to_bv 64 s___malloc_context) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x2bc)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES IMG_LO SEG_TOP RSSP ZCN ZOKN H_ord H_guard H_transport_high H_munch_cov H_fp_stack
    H_meta_bounds H_meta_chunk H_put_meta_frame H_fp_meta H_ctx_head H_fp_ctx H_ctx_frameW RRETP H_rretp H_pres_trans
    H_unmap_seqs H_ctx_tail H_set_seq H_set_unmap_seq H_pres_mono H_fp_mono H_fm_facts_ctx H_seq_range_test.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @IMG_LO; @SEG_TOP; @RSSP; @ZCN; @ZOKN; @H_ord; @H_guard;
    @H_transport_high; @H_munch_cov; @H_fp_stack; @H_meta_bounds; @H_meta_chunk; @H_put_meta_frame; @H_fp_meta;
    @H_ctx_head; @H_fp_ctx; @H_ctx_frameW; @RRETP; @H_rretp; @H_pres_trans; @H_unmap_seqs; @H_ctx_tail; @H_set_seq;
    @H_set_unmap_seq; @H_pres_mono; @H_fp_mono; @H_fm_facts_ctx; @H_seq_range_test]).
  intros until lo. intros mr MR MI MSL MW HSC Hmem NS FMF S1 ER ES EG MU WM FR ST LO LOLE. subst mr.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (H_meta_bounds st m g MR MSL) as GB.
  pose proof (meta_word_range _ MW) as MWR. pose proof MW as (LI & FB & SCR & ML).
  pose proof FR as [[[LJ _] _] _]. cbn in LJ.
  ord2_facts. atop_facts.
  st1. rewrite ?(unsigned_lit sc) by lia. st1.
  pose proof (H_ctx_tail st m MR) as C6.
  pose proof (rw_cells_store_ok_at segs m _ _ 0 (C1 (b8 (c_seq (ctx st)))) 1 (Z_to_bv 64 (s___malloc_context + 912))
                C6 eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as SOK.
  clear C6.
  st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (H_set_seq st mX ns MR NS) as MR1 end.
  fw_raw_store_finish (s___malloc_context + 912) [b8 ns] FR ST MU WM SOK.
  set (st1 := upd_ctx (set_seq ns) st) in MR1.
  st1.
  assert (JOIN : forall m2 (a1' : word),
    RMREP (record_seq sc (upd_ctx (set_seq ns) st)) m2 -> mem_inv segs m2 ->
    munch [(bv_unsigned sp - 96, bv_unsigned sp); (s___malloc_context, s___malloc_context + 928)] m0 m2 ->
    wmono segs m0 m2 -> stk segs m2 lo (bv_unsigned sp + -96) ->
    rw_cells segs m2 (bv_unsigned sp + -96) [CB 48 junk; C8 CAN; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 raw] ->
    evt segs (RRETP raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st0 m0
                (MallocKit_B.fm_st (record_seq sc (upd_ctx (set_seq ns) st)) g) (Z_to_bv 64 (conc st p))
                (Z_to_bv 64 (m_maplen (get_meta_rec st g) * 4096)))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g)) a1'
               (Z_to_bv 64 ns) (Z_to_bv 64 31) a4 a5 a6 a7 (Z_to_bv 64 s___malloc_context) s3 s4 s5 s6 s7 s8 s9 s10
               s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x2d4)) fc None m2 (seg_rom segs))).
  { intros m2 a1' MR2 MI2 MU2 WM2 ST2 FR2.
    assert (MS2 : meta_slot (record_seq sc (upd_ctx (set_seq ns) st)) g)
      by (rewrite record_seq_eq; destruct (sc_in_seq_range sc); exact MSL).
    fw_meta_chunk MR2 MS2 CH.
    assert (Hc2 : forall q, conc (record_seq sc (upd_ctx (set_seq ns) st)) q = conc st q)
      by (intros; rewrite record_seq_eq; destruct (sc_in_seq_range sc); reflexivity).
    assert (Hr2 : forall q, get_meta_rec (record_seq sc (upd_ctx (set_seq ns) st)) q = get_meta_rec st q)
      by (intros; rewrite record_seq_eq; destruct (sc_in_seq_range sc); reflexivity).
    assert (Ho2 : forall q, oconc (record_seq sc (upd_ctx (set_seq ns) st)) q = oconc st q)
      by (intros [q|]; [apply Hc2|reflexivity]).
    rewrite !Hc2, !Hr2, !Ho2 in CH. rewrite Hmem in CH. cbn [oconc] in CH.
    st1. st1. st1. st1. clear CH.
    rewrite ?(unsigned_lit (meta_word _)) by lia. rewrite land_pgmask by lia. rewrite (meta_word_pg _ MW).
    replace (4096 * m_maplen (get_meta_rec st g)) with (m_maplen (get_meta_rec st g) * 4096) by lia.
    replace (Z_to_bv 64 (conc st g)) with (Z_to_bv 64 (conc (record_seq sc (upd_ctx (set_seq ns) st)) g))
      by (f_equal; apply Hc2).
    eapply evt_mono.
    { eapply (fw_ntf_fm ra sp gp tp t0 t1 t2 s0 s1 _ _ _ a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m2
                junk raw s0o s1o s2o s3o (record_seq sc (upd_ctx (set_seq ns) st)) g lo);
        first [exact MR2 | exact MI2 | exact MS2 | exact S1 | exact FR2 | exact ST2 | atop_facts; lia | lia | idtac].
      rewrite record_seq_eq. destruct (sc_in_seq_range sc); repeat apply H_fm_facts_ctx; try reflexivity; exact FMF. }
    intros ms' PO. rewrite H_rretp in PO |- *.
    destruct PO as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & m' & -> & PE & WM' & MI' & ST'
                    & MR').
    do 14 eexists. split; [cbv delta [mkR]; reflexivity|].
    split.
    { eapply H_pres_trans.
      - apply (H_munch_cov (RFP st0 lo (bv_unsigned sp))) in MU2; [exact MU2|exact WM2|].
        cbn [ivs_covered]. repeat split; intros x Hx; [apply H_fp_stack; lia | apply H_fp_ctx; lia].
      - eapply H_pres_mono; [exact PE|]. intros a Ha.
        eapply (H_fp_mono st0 (record_seq sc (upd_ctx (set_seq ns) st)) lo (bv_unsigned sp) (bv_unsigned sp) a);
          try exact Ha; try lia;
          rewrite record_seq_eq; destruct (sc_in_seq_range sc); cbn; rewrite <- ?ER, <- ?ES, <- ?EG; try reflexivity;
          auto. }
    split; [eapply wmono_trans; [exact WM2|exact WM']|]. split; [exact MI'|]. split; [exact ST'|exact MR']. }
  if_cases K; zify_cond K.
  -
    assert (NR : sc_in_seq_range sc = false) by (apply (proj1 (H_seq_range_test sc ltac:(lia))); exact K).
    pcn. eapply JOIN; try eassumption. rewrite record_seq_eq, NR. exact MR1.
  - assert (SR : sc_in_seq_range sc = true).
    { destruct (sc_in_seq_range sc) eqn:E; [reflexivity|]. exfalso.
      apply (proj2 (H_seq_range_test sc ltac:(lia))) in E. lia. }
    assert (SR' : 7 <= sc < 39).
    { unfold sc_in_seq_range in SR. apply andb_true_iff in SR. destruct SR as [Sa Sb]. apply Z.leb_le in Sa.
      apply Z.ltb_lt in Sb. lia. }
    st1.
    pose proof (H_unmap_seqs _ _ MR1) as US.
    pose proof (u8arr_store_ok segs _ _ (unmap_seqs st1) (sc - 7) (Z_to_bv 64 (s___malloc_context + (sc + -7) + 848))
                  US ltac:(rewrite unmap_seqs_length; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
    clear US.
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
      pose proof (H_set_unmap_seq st1 mX (sc - 7) ns MR1 ltac:(lia)) as MR2 end.
    fw_raw_store_finish (s___malloc_context + 848 + (sc - 7)) [b8 ns] FR ST MU WM SOK.
    eapply JOIN; try eassumption.
    rewrite record_seq_eq, SR. unfold st1 in MR2.
    match type of MR2 with RMREP ?S _ => replace (upd_ctx _ (upd_ctx (set_seq ns) st)) with S; [exact MR2|] end.
    unfold upd_ctx. cbn. reflexivity.
Qed.

Lemma fw_ntf_top : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m0 m : word -> option byte) (junk : list byte) (raw s0o s1o s2o s3o : word) st0 st (g p : aptr) (sc lo : Z),
  let mr := get_meta_rec st g in
  RMREP st m -> mem_inv segs m -> meta_slot st g -> mw_ok mr ->
  sc = m_sizeclass mr -> m_mem mr = Some p -> m_maplen mr <> 0 ->
  0 <= c_seq (ctx st) < 256 ->
  fm_facts st g ->
  s1 = Z_to_bv 64 RSSP ->
  s_regions st = s_regions st0 -> s_shadow st = s_shadow st0 -> s_groups st = s_groups st0 ->
  munch [(bv_unsigned sp - 96, bv_unsigned sp); (s___malloc_context, s___malloc_context + 928)] m0 m ->
  wmono segs m0 m ->
  rw_cells segs m (bv_unsigned sp + -96) [CB 48 junk; C8 CAN; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 raw] ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt segs (RRETP raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st0 m0
              (MallocKit_B.fm_st (record_seq sc (step_seq st)) g) (Z_to_bv 64 (conc st p))
              (Z_to_bv 64 (m_maplen mr * 4096)))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g)) (Z_to_bv 64 sc)
               (wz (meta_word mr)) a3 a4 a5 a6 a7 (Z_to_bv 64 s___malloc_context) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x25c)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES IMG_LO SEG_TOP RSSP ZCN ZOKN H_ord H_guard H_transport_high H_munch_cov H_fp_stack
    H_meta_bounds H_meta_chunk H_put_meta_frame H_fp_meta H_ctx_head H_fp_ctx H_ctx_frameW RRETP H_rretp H_pres_trans
    H_unmap_seqs H_ctx_tail H_set_seq H_set_unmap_seq H_pres_mono H_fp_mono H_fm_facts_ctx H_seq_range_test
    H_seq_read H_unmap_seqs_empty.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @IMG_LO; @SEG_TOP; @RSSP; @ZCN; @ZOKN; @H_ord; @H_guard;
    @H_transport_high; @H_munch_cov; @H_fp_stack; @H_meta_bounds; @H_meta_chunk; @H_put_meta_frame; @H_fp_meta;
    @H_ctx_head; @H_fp_ctx; @H_ctx_frameW; @RRETP; @H_rretp; @H_pres_trans; @H_unmap_seqs; @H_ctx_tail; @H_set_seq;
    @H_set_unmap_seq; @H_pres_mono; @H_fp_mono; @H_fm_facts_ctx; @H_seq_range_test; @H_seq_read;
    @H_unmap_seqs_empty]).
  intros until lo. intros mr MR MI MSL MW HSC Hmem HML SEQ FMF S1 ER ES EG MU WM FR ST LO LOLE. subst mr.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (meta_word_range _ MW) as MWR. pose proof MW as (LI & FB & SCR & ML).
  pose proof (meta_word_maplen _ MW) as M12.
  pose proof FR as [[[LJ _] _] _]. cbn in LJ.
  ord2_facts. atop_facts.
  st1. rewrite M12. st1. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia. 2:{ exfalso. lia. } clear K.
  pose proof (H_seq_read st m (wa (s___malloc_context + 912)) MR eq_refl) as RDS. unfold wa in RDS.
  st1. clear RDS. st1.
  st1. if_cases K; zify_cond K; rewrite ?wz_unsigned in K by lia.
  -
    st1.
    replace (record_seq sc (step_seq st)) with (record_seq sc (upd_ctx (set_seq (c_seq (ctx st) + 1)) st)).
    2:{ rewrite (step_seq_eq st). replace (c_seq (ctx st) =? 255) with false by (symmetry; apply Z.eqb_neq; lia).
        reflexivity. }
    eapply (fw_ntf_seq ra sp gp tp t0 t1 t2 s0 s1 _ a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0 m junk
              raw s0o s1o s2o s3o st0 st g p sc (c_seq (ctx st) + 1) lo);
      first [exact MR | exact MI | exact MSL | exact MW | exact HSC | exact Hmem | exact FMF | exact S1 | exact ER
            | exact ES | exact EG | exact MU | exact WM | exact FR | exact ST | atop_facts; lia].
  -
    pose proof (H_unmap_seqs st m MR) as US.
    pose proof (rw_cells_of_u8arr segs m _ _ US) as UB. rewrite unmap_seqs_length in UB. clear US.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (munch_refl [(s___malloc_context + 848, s___malloc_context + 880)]%Z mX) as MUz;
      pose proof (wmono_refl segs mX) as WMz end.
    st1. st1. st1. st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (UA' : u8arr segs mX (s___malloc_context + 848) (zeros 32))
        by (apply (u8arr_of_rw_cells segs mX _ 32); eapply rw_cells_congr; [| | | exact UB];
            [exact zeros32_cells| reflexivity| cbn; tauto]) end.
    clear UB.
    set (stz := upd_ctx (fun c => set_unmap_seq_map ∅ c) st).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) => assert (MRz : RMREP stz mX) end.
    { eapply (H_ctx_frameW st stz m _ _ MR MUz WMz); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; lia].
      - right. split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; lia].
      - right. split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; lia].
      - left. unfold stz. rewrite H_unmap_seqs_empty. exact UA'.
      - right. split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; lia].
      - right. split; [| intros lo' hi' [E|[]]; inversion E; subst; lia].
        unfold ctx_tail_cells, brk_word, ctx, stz. cbn [s_ctx upd_ctx c_seq c_brk set_unmap_seq_map]. reflexivity. }
    st1. st1.
    replace (record_seq sc (step_seq st)) with (record_seq sc (upd_ctx (set_seq 1) stz)).
    2:{ unfold stz. rewrite (step_seq_eq st). fold (ctx st).
        replace (c_seq (ctx st) =? 255) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity. }
    replace (Z_to_bv 64 (conc st g)) with (Z_to_bv 64 (conc stz g)) by reflexivity.
    replace (conc st p) with (conc stz p) by reflexivity.
    change (get_meta_rec st g) with (get_meta_rec stz g).
    eapply (fw_ntf_seq ra sp gp tp t0 t1 t2 s0 s1 _ a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0 _ junk
              raw s0o s1o s2o s3o st0 stz g p sc 1 lo);
      first [exact MRz | assumption | exact MSL | exact MW | exact HSC | exact Hmem | exact S1 | exact ER | exact ES
            | exact EG | exact FR | exact ST | atop_facts; p10_zl
            | apply H_fm_facts_ctx; [reflexivity| exact FMF] ].
Qed.

(** nontrivial_free's entry condition. This file does not import Malloc/F_ntf_HAnd2More.v (module F_ntf_H): its
    definitions ntf_cond and
   entry_hyps are parameters here ([NTFC], [EHP]), and its lemmas ntf_cond_unfold and okf_unfold and fields of
   entry_hyps are hypotheses. The stack guard's GOT slot and the context's bounce counts are projections of RMREP. *)
Variable NTFC : mstate -> aptr -> Z -> bool.
Variable EHP : mstate -> aptr -> Z -> Prop.
Hypothesis H_ntf_cond_unfold : forall st g i,
  NTFC st g i = ((Z.lor (m_freed (get_meta_rec st g)) (m_avail (get_meta_rec st g)) + bit i
                  =? mask_upto (m_last_idx (get_meta_rec st g))) && okay_to_free st g)%bool.
Hypothesis H_okf_unfold : forall st g,
  okay_to_free st g =
    if m_freeable (get_meta_rec st g) =? 0 then false
    else if (48 <=? m_sizeclass (get_meta_rec st g))
            || (get_stride (get_meta_rec st g) <? UNIT * size_class (m_sizeclass (get_meta_rec st g))) then true
    else if m_maplen (get_meta_rec st g) =? 0 then true
    else if negb (optr_eqb (m_next (get_meta_rec st g)) (Some g)) then true
    else if negb (is_bouncing (m_sizeclass (get_meta_rec st g)) st) then true
    else if (9 * (m_last_idx (get_meta_rec st g) + 1) <=? usage st (m_sizeclass (get_meta_rec st g)))
            && (m_last_idx (get_meta_rec st g) + 1 <? 20) then true else false.
Hypothesis H_eh_slot : forall st g i, EHP st g i -> meta_slot st g.
Hypothesis H_eh_mw : forall st g i, EHP st g i -> mw_ok (get_meta_rec st g).
Hypothesis H_eh_avail : forall st g i, EHP st g i -> 0 <= m_avail (get_meta_rec st g) < 2^32.
Hypothesis H_eh_freed : forall st g i, EHP st g i -> 0 <= m_freed (get_meta_rec st g) < 2^32.
Hypothesis H_eh_i : forall st g i, EHP st g i -> 0 <= i <= m_last_idx (get_meta_rec st g).
Hypothesis H_eh_sc : forall st g i, EHP st g i ->
  m_sizeclass (get_meta_rec st g) < 48 \/ m_sizeclass (get_meta_rec st g) = 63.
Hypothesis H_eh_next : forall st g i, EHP st g i ->
  forall nx, m_next (get_meta_rec st g) = Some nx -> meta_slot st nx.
Hypothesis H_eh_ctx : forall st g i, EHP st g i ->
  (forall j, 0 <= bounces st j < 256)
  /\ (m_sizeclass (get_meta_rec st g) < 48 -> 0 <= usage st (m_sizeclass (get_meta_rec st g)) < 2^64).
Hypothesis H_eh_g50 : forall st g i, EHP st g i ->
  NTFC st g i = true -> m_next (get_meta_rec st g) <> None -> m_sizeclass (get_meta_rec st g) < 48.
Hypothesis H_got : forall st m, RMREP st m -> rw_cells segs m d_24 [C8 (wz RSSP)].
Hypothesis H_bounces : forall st m, RMREP st m -> u8arr segs m (s___malloc_context + 880) (bouncess st).

(** Order facts on the stack guard's GOT slot [d_24] and on the guard's end: a second boolean, which a link proves by
    computation, so that the walks above (which do not take [d_24]) keep [H_ord] as it is *)
Hypothesis H_ord3 : (0 <=? d_24) && (d_24 + 8 <=? ATOP_MIN) && (RSSP + 8 <=? ATOP_MIN) = true.

(** get_meta's walk, p9_get_meta_walk of zshared/P9.v: a hypothesis here with its statement (get_meta's address for its
   za). The kit's group, area and context theorems are hypotheses with the kit's statements; the groups' header cells
   are a projection of RMREP. *)
Hypothesis H_get_meta_walk : forall (Kc : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2
    s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (P G B A : Z)
    (b3 off16 avail freed last_idx freeable sc maplen secret : Z) (prev next : word),
  let idx := Z.land b3 31 in
  let mword := last_idx + 32 * freeable + 64 * sc + 4096 * maplen in
  bv_unsigned a0 = P -> P mod 16 = 0 -> 16 * off16 + 16 <= P -> P + 16 <= 2^64 ->
  B = P - 16 * off16 - 16 -> A = G - G mod 4096 -> 0 <= G -> G + 40 <= 2^64 ->
  ov_read_bytes segs m (wa (P - 4)) 1 = Some [b8 0] ->
  ov_read_bytes segs m (wa (P - 3)) 1 = Some [b8 b3] ->
  ov_read_bytes segs m (wa (P - 2)) 2 = Some (le2 (wz off16)) ->
  ov_read_bytes segs m (wa B) 8 = Some (le8 (wz G)) ->
  rw_cells segs m G [C8 prev; C8 next; C8 (wz B); C4 (wz avail); C4 (wz freed); C8 (wz mword)] ->
  ov_read_bytes segs m (wa A) 8 = Some (le8 (wz secret)) ->
  ov_read_bytes segs m (wa s___malloc_context) 8 = Some (le8 (wz secret)) ->
  (sc < 48 -> ov_read_bytes segs m (wa (s___malloc_size_classes + 2 * sc)) 2 = Some (le2 (wz (size_class sc)))) ->
  0 <= b3 < 256 -> 0 <= off16 < 65536 -> 0 <= avail < 2^32 -> 0 <= freed < 2^32 -> 0 <= secret < 2^64 ->
  0 <= last_idx < 32 -> 0 <= freeable < 2 -> 0 <= sc < 64 -> 0 <= maplen < 2^40 ->
  idx <= last_idx -> Z.testbit avail idx = false -> Z.testbit freed idx = false ->
  (sc < 48 -> size_class sc * idx <= off16 < size_class sc * (idx + 1)) ->
  (48 <= sc -> sc = 63) ->
  (maplen <> 0 -> off16 <= maplen * 256 - 1) ->
  (forall a2 a3 a4 a5 : word,
     Kc (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) (wz off16) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
              t6) F (ret_pc ra) fc None m (seg_rom segs))) ->
  evt segs Kc
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
          (Z_to_bv 64 s_get_meta) fc None m (seg_rom segs)).
Hypothesis H_group_conc : forall st b gh, RWF st -> (s_groups st) !! b = Some gh ->
  exists r, (s_regions st) !! (fst b) = Some r /\ conc st b = r_base r + snd b
            /\ r_kind r = RKGroup /\ 0 <= snd b /\ snd b + 16 <= round_up_pg (r_len r) /\ snd b mod 16 = 0
            /\ 0 < r_base r /\ r_base r + round_up_pg (r_len r) <= ATOP.
Hypothesis H_groups : forall st m, RMREP st m -> forall b gh, (s_groups st) !! b = Some gh ->
  exists w8 : byte, rw_cells segs m (conc st b) [C8 (pw st (g_meta gh)); C1 w8]
                    /\ Z.land (bv_unsigned w8) 31 = g_active_idx gh.
Hypothesis H_area_check_read : forall st m a ar,
  RMREP st m -> (s_areas st) !! a = Some ar ->
  ov_read_bytes segs m (wa (conc st a)) 8 = Some (le8 (wz SECRET)).
Hypothesis H_ctx_secret_read : forall st m,
  RMREP st m -> ov_read_bytes segs m (wa s___malloc_context) 8 = Some (le8 (wz (SECRET * c_init_done (ctx st)))).
Hypothesis H_group_hdr_zero : forall st m p gh bs,
  RMREP st m -> (s_groups st) !! p = Some gh ->
  (forall o, 0 <= o < 12 -> exists h, cell_read (get_shadow st (fst p)) (snd p + o) = Unknown h) ->
  length bs = 8%nat ->
  RMREP (del_group p st) (write_to_mem m (wa (conc st p)) bs).
Hypothesis H_grp_del_eq : forall st m g p, RMREP (del_group p st) m -> RMREP (grp_del st g p) m.
Hypothesis H_fp_group : forall st lo sp a b gh, (s_groups st) !! b = Some gh -> conc st b <= a < conc st b + 8 ->
  RFP st lo sp a.

End CANSEC1.
End ZFREE.
