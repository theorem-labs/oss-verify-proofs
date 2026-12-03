(* reloc-zl14c 14bd748441def681bb6d4f26b0f033fc *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require BackingAlgebra.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require NodesA_madv.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow R_sizeclass.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout RT_iface R_cache_defs R_prim_defs R_thread R_m2s R_poison R_leaves R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc RT_state TopA_iodefs.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_rep () := "C46Stdlib5Lists4List2hdI47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state5batchK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6rt_sig01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C46Stdlib5Lists4List6filterI47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes4list01K47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state4vposC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes8list_indC4ELinuxProcessSemantics?LinuxProcessSem5State:map_removeC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes4negbK47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4bool02I46Stdlib7Sorting;Permutation;Permutation00K46Stdlib7Sorting;Permutation;Permutation01K46Stdlib7Sorting;Permutation;Permutation02K46Stdlib7Sorting;Permutation;Permutation03C46Stdlib7Sorting;Permutation@Permutation_reflC46Stdlib7Sorting;PermutationAPermutation_transC46Stdlib7Sorting;Permutation?Permutation_indc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep<perm_filter'C47Corelib4Init9Datatypes3sndC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltC47Corelib4Init5Logic5proj2K47Corelib7Numbers7BinNums1Z01C46Stdlib5Lists4List2InC46Stdlib5Lists4List=Forall_forallI47Corelib4Init5Logic3and00C46Stdlib5Lists4List9filter_InI46Stdlib5Lists4List6Exists00C46Stdlib5Lists4List7existsbI47Corelib7Numbers7BinNums1Z00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep?filter_cons_posC47Corelib5Lists7ListDef:Forall_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>BackingAlgebra7coveredC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>BackingAlgebra5in_ivC47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6ltb_geC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z4of_NC56Stdlib6ZArith6BinInt1Z3powC46Stdlib9micromega;ZifyClasses6eq_iffC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3addC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z6leb_leK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03C47Corelib4Init5Logic6eq_indC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1N00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadC47Corelib4Init5Logic3notK47Corelib4Init5Logic3and01K46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z7add_0_rI47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state5rt_wfC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state3layc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep:consts_repc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep8prim_repc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep9cache_repc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep9chunk_repc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep7sec_repc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep8quar_repC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state3depc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep7dep_repc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep6fs_repc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep6ia_repc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep:shadow_repC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state9rtA_allowc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep7vis_repC47Corelib4Init5Logic5proj1I47Corelib4Init9Datatypes6option00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep5ART_AI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state4rtsA00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state6creditC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state8chargeΣC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state<rt_wf_chargec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep6ARTM_AI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00C56Stdlib6ZArith6BinInt1Z=add_le_mono_rC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z;div_le_monoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3mrdK47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2ex00K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsK47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state6reg_wfc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep7shw_repC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs2rbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs2faC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state7r_muserC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state<reg_wf_muserc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep<shad_le_monoc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep7stk_subI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state5regst00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state7USERWIN".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition cpw (c i : Z) : word := Z_to_bv 64 ((i * ClassSize c) / 16).

Definition icells_rep (L : layoutA) (m : mem) : Prop :=
  rw_cells bsegs m (l_T L + 0xc60) [C1 (Z_to_bv 8 0)]
  /\ ro_cells bsegs m 0x15939d [C1 (Z_to_bv 8 0)] /\ ro_cells bsegs m 0x1593a4 [C1 (Z_to_bv 8 1)]
  /\ ro_cells bsegs m 0xbe6a8 [C8 (Z_to_bv 64 0xc4f78)] /\ ro_cells bsegs m 0xbe6d8 [C8 (Z_to_bv 64 0xc0510)]
  /\ ro_cells bsegs m 0xc0510 [C8 (Z_to_bv 64 0xb77b8)] /\ ro_cells bsegs m 0xc4f95 [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m 0xc847c [C4 (Z_to_bv 64 30)] /\ ro_cells bsegs m 0x1592ca [C1 (Z_to_bv 8 1)]

  /\ ro_cells bsegs m 0xbf328 [C8 (Z_to_bv 64 0xbe3e0)] /\ ro_cells bsegs m 0xbf340 [C8 (Z_to_bv 64 0x61a798)]

  /\ ro_cells bsegs m 0xbf218 [C8 (Z_to_bv 64 0xc8459)] /\ ro_cells bsegs m 0xc8459 [C1 (Z_to_bv 8 1)]
  /\ ro_cells bsegs m 0xc0518 [C8 (Z_to_bv 64 0xb7bbc)] /\ ro_cells bsegs m 0xc03d8 [C8 (Z_to_bv 64 0xb76bc)]
  /\ ro_cells bsegs m 0xc04c0 [C8 (Z_to_bv 64 0xb8044)] /\ ro_cells bsegs m 0xc03b8 [C8 (Z_to_bv 64 0xb7e08)]
  /\ ro_cells bsegs m 0x1593a3 [C1 (Z_to_bv 8 1)]

  /\ rw_cells bsegs m 0xc4f38 [C8 (Z_to_bv 64 (2 ^ 40))] /\ rw_cells bsegs m 0xc4f40 [C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 2048)]
  /\ rw_cells bsegs m 0x1499e2 [C1 (Z_to_bv 8 0)] /\ rw_cells bsegs m 0x1592ca [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m 0xbe6a8 [C8 (Z_to_bv 64 0xc4f78)] /\ rw_cells bsegs m (0xc4f78 + 44) [C4 (Z_to_bv 64 4096)]
  /\ rw_cells bsegs m (0xc4f78 + 52) [C4 (Z_to_bv 64 190)] /\ rw_cells bsegs m (0xc4f78 + 85) [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m (0x5fa758 + 16) [C4 (Z_to_bv 64 0)] /\ rw_cells bsegs m 0xbf308 [C8 (Z_to_bv 64 16)]
  /\ rw_cells bsegs m 0x159240 [C8 (Z_to_bv 64 0)] /\ rw_cells bsegs m 0xc6fdc [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m (l_TCX L + 8) [C4 (Z_to_bv 64 0)]
  /\ stk bsegs m (l_T L + 2768) (l_T L + 3168)

  /\ rw_cells bsegs m (l_T L) [C8 (Z_to_bv 64 (l_TCX L))]

  /\ rw_cells bsegs m (g_MFHooks + 8) [C8 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m i_q_max [C8 (Z_to_bv 64 0x10000000); C8 (Z_to_bv 64 0xE666661); C8 (Z_to_bv 64 0x100000)]
  /\ rw_cells bsegs m (g_asan_flags + 48) [C4 (Z_to_bv 64 0)]

  /\ rw_cells bsegs m 0xbe6f0 [C8 (Z_to_bv 64 1)] /\ rw_cells bsegs m 0x159383 [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m 0x15939c [C1 (Z_to_bv 8 1)] /\ rw_cells bsegs m 0xbf340 [C8 (Z_to_bv 64 0x61a798)]
  /\ rw_cells bsegs m 0x61aa18 [C8 (Z_to_bv 64 4096)]

  /\ Forall (fun p => rw_cells bsegs m (fst p) (snd p)) io_rw /\ Forall (fun p => ro_cells bsegs m (fst p) (snd p)) io_ro.

Definition consts_rep (L : layoutA) (m : mem) : Prop :=
  inst_cells (l_SB L) m /\ mm_gcells m /\ thread_cells (l_TCX L) (l_T L) m /\ m2s_cells m /\ ps_cells m
  /\ stack_cells (l_T L) (l_top L) (l_top L - 0x800000) m /\ client_consts m /\ icells_rep L m.

Definition shw_rep (SB c : Z) (m : mem) : Prop :=
  stk bsegs m (shad (rb SB c)) (shad (rb SB c + USERWIN)) /\ stk bsegs m (shad (fa SB c)) (shad (rb SB c + 2 ^ 32)).

Definition reg_rep (SB c : Z) (r : regst) (m : mem) : Prop :=
  let R := rinfo (RIS_of SB) c in
  let auser := ClassSize c * Z.of_nat (length (r_st r)) in
  ri_lock m R 0 /\ ri_core m R (Z.of_nat (length (r_fl r))) (r_mfa r) auser (r_muser r)
  /\ (exists rand exh pad nal nfr r0 r1 r2 r3, ri_tail m R rand exh pad nal nfr r0 r1 r2 r3)
  /\ (exists ws, fl_arr m SB c ws /\ 4 * Z.of_nat (length ws) = r_mfa r /\ firstn (length (r_fl r)) ws = map (cpw c) (r_fl r))
  /\ stk bsegs m (rb SB c + auser) (rb SB c + r_muser r)
  /\ bytes_at bsegs m (shad (rb SB c + auser)) (farun ((r_muser r - auser) / 8))
  /\ shw_rep SB c m.
Definition prim_rep (Σ : rtsA) (m : mem) : Prop := forall c, 1 <= c <= 31 -> reg_rep (l_SB (lay Σ)) c (pr Σ c) m.

Definition pclass_rep (T c : Z) (init : bool) (l : list Z) (m : mem) : Prop :=
  pc_cells m (pc_addr T c) (Z.of_nat (length l)) (if init then MaxCount c else 0) (if init then ClassSize c else 0)
  /\ exists chs, u32arr bsegs m (pc_addr T c + 16) chs /\ length chs = 16%nat /\ firstn (length l) chs = map (cpw c) l.
Definition cache_rep (Σ : rtsA) (m : mem) : Prop :=
  forall c, 1 <= c <= 31 -> pclass_rep (l_T (lay Σ)) c (ca_init Σ) (ca Σ c) m.

Definition pchunk (SB c : Z) (i : nat) (st : ckst) (m : mem) : Prop :=
  let AB := p_abeg SB c i in let S := ClassSize c in
  match st with
  | CkIdle => stk bsegs m AB (AB + S) /\ pshadow_idle m AB S
  | CkBatch => pshadow_idle m AB S
  | CkAlloc n => wr_at bsegs m AB S /\ ahdr m (AB + rz_size n - 16) n /\ lch_if m AB (AB + rz_size n - 16) n
                 /\ pshadow_alloc m AB S n
  | CkQuar n => wr_at bsegs m AB S /\ qhdr3 m (AB + rz_size n - 16) n /\ lch_if m AB (AB + rz_size n - 16) n
                /\ pshadow_quar m AB S n
  end.

Definition schunk (k : nat) (s : secst) (m : mem) : Prop :=
  let mb := s_mb s in let msz := smsz (s_n s) in let AB := mb + 4096 in let M := AB + 2032 in let n := s_n s in
  shdr m mb msz (needed n + rz_size n) (Z.of_nat k) /\ wr_at bsegs m mb msz /\ lch m AB M
  /\ (if s_quar s then qhdr3 m M n else ahdr m M n)
  /\ stk bsegs m (shad mb) (shad (mb + msz))
  /\ bytes_at bsegs m (shad mb) (farun ((4096 + 2048) / 8))
  /\ bytes_at bsegs m (shad (AB + 2048)) (if s_quar s then fdrun (ru8 n / 8) else ushadow n)
  /\ bytes_at bsegs m (shad (AB + 2048 + ru8 n)) (farun ((msz - 4096 - 2048 - ru8 n) / 8)).
Definition chunk_rep (Σ : rtsA) (m : mem) : Prop :=
  (forall c i st, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st -> pchunk (l_SB (lay Σ)) c i st m)
  /\ (forall k s, nth_error (sec Σ) k = Some s -> schunk k s m).

Definition sec_rep (Σ : rtsA) (m : mem) : Prop :=
  sec_core m (l_PAB (lay Σ)) (sec_nres Σ) (Z.of_nat (length (sec Σ))) /\ sec_pad m
  /\ (exists ws, u64arr bsegs m (l_PAB (lay Σ)) ws /\ Z.of_nat (length ws) = sec_nres Σ
                 /\ firstn (length (sec Σ)) ws = map (fun s => Z_to_bv 64 (s_mb s)) (sec Σ))
  /\ sec_page m /\ sec_range m (l_PAB (lay Σ)) /\ sec_junk m /\ name_cells m     .

Definition quar_rep (Σ : rtsA) (m : mem) : Prop :=
  qcache_rep m (qcacheT (l_T (lay Σ))) (ql Σ) /\ qcache_rep m i_q_global (qg Σ)
  /\ rw_cells bsegs m i_q_cmutex [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0)].

Definition dep_rep (L : layoutA) (d : depot) (m : mem) : Prop := depot_rep d (DEP_BK (hash_of (d_hs d) 1)) (l_DNB L) (l_SSB L) m.

Definition fs_cls_rep (FSB c : Z) (f : fsst) (m : mem) : Prop :=
  fs_hint FSB c m (fss_hint f) /\ fs_flags FSB c m (fss_flags f) /\ fs_free_frames FSB c m (fss_flags f).

Definition fs_busy (L : layoutA) (frs : list (Z * nat)) (m : mem) : Prop :=
  Forall (fun fk => exists p, fst fk = frame_addr (l_FSB L) (Z.of_nat (snd fk)) p
            /\ wr_at bsegs m (fst fk) (fs_size (snd fk)) /\ wr_at bsegs m (shad (fst fk)) (fs_size (snd fk) / 8)
            /\ rw_cells bsegs m (fst fk + fs_size (snd fk) - 8) [C8 (Z_to_bv 64 (fl_base (l_FSB L) (Z.of_nat (snd fk)) + p))]) frs.
Definition fs_rep (Σ : rtsA) (m : mem) : Prop :=
  let L := lay Σ in let FSB := l_FSB L in
  fs_const FSB m /\ fs_cls_rep FSB 0 (fs0 Σ) m /\ fs_cls_rep FSB 2 (fs2 Σ) m /\ fs_cls_rep FSB 1 (fs4 Σ) m
  /\ rw_cells bsegs m tpA [C8 (Z_to_bv 64 FSB)]
  /\ (exists dtvbeg, 0 < dtvbeg < 2 ^ 64 /\ tga_cells (l_DTV L) dtvbeg m)
  /\ (exists tb te, ttls_cells (l_T L) m tb te)
  /\ fs_busy L (frames Σ) m.

Definition ia_rep (Σ : rtsA) (m : mem) : Prop := exists b, ia_state b m.

Definition CS_W : list (Z * Z) :=
  [(0xbe320, 0xbe3c0); (0xbe3e0, 0xbe430); (0xbe460, 0xbe480); (0xbe4a0, 0xbe4c0); (0xbe4e0, 0xbe500); (0xc2c28, 0xc4118); (0x5e9dd0, 0x5f9dd0); (0x5f9dd0, 0x5f9e04); (0x5f9e20, 0x5f9e28); (0x5f9e40, 0x5fa700); (0x5fa708, 0x5fa750); (0x5fa770, 0x5fa778); (0x5fa788, 0x61aa18); (0x61aa20, 0x61bb00); (0x61bb08, 0x61c038)].

Definition CS_ACC : list (Z * Z) :=
  [(0xbe320, 0xbe3c0); (0xbe3e0, 0xbe430); (0xbe460, 0xbe480); (0xbe4a0, 0xbe4c0); (0xbe4e0, 0xbe500); (0xc2c28, 0xc2f60); (0xc40a0, 0xc4118); (0x5e9dd0, 0x5f9dd0); (0x5f9dd0, 0x5f9e04); (0x5f9e20, 0x5f9e28); (0x5f9e40, 0x5fa700); (0x5fa708, 0x5fa750); (0x5fa770, 0x5fa778); (0x5fa788, 0x61aa18); (0x61aa20, 0x61bb00); (0x61bb08, 0x61c038);

   (0x20f60, 0x20f64); (0x20f80, 0x20f8e); (0x20fa0, 0x20fac); (0x20fc0, 0x20fd0); (0x20fe0, 0x20ff4); (0x21020, 0x21030); (0x21040, 0x21050); (0x21060, 0x2108a); (0x210c0, 0x210cb); (0x210e0, 0x210ec); (0x21100, 0x2110e); (0x21120, 0x2112b); (0x21140, 0x21158); (0x21200, 0x21210); (0x21220, 0x2122b); (0x21240, 0x21241); (0x21260, 0x2126b); (0x21280, 0x2128d); (0x212a0, 0x212ab); (0x212c0, 0x212d4); (0x21300, 0x2130d); (0x21320, 0x21335); (0x213a0, 0x217a0); (0x218a0, 0x228a0); (0x22ce0, 0x22ee0); (0x22f60, 0x23060); (0x230a0, 0x23520); (0x23640, 0x236b8); (0x236e0, 0x23754); (0x23780, 0x237f8); (0x23820, 0x2386c); (0x238a0, 0x238b3); (0x238e0, 0x23954); (0x23980, 0x239f8); (0x23ae0, 0x23b06); (0x23b40, 0x23b57); (0x23b80, 0x23b9b); (0x23bc0, 0x23bd4); (0x23c00, 0x23c19); (0x23c40, 0x23c54); (0x23c80, 0x23c93); (0x23cc0, 0x23cdd); (0x23d00, 0x23d24); (0x23d60, 0x23d79); (0x23da0, 0x23dba); (0x23de0, 0x23e05); (0x23e40, 0x23e5c); (0x23e80, 0x23e96); (0x23ec0, 0x23edc); (0x23f00, 0x23f16); (0x23f40, 0x23f5e); (0x23f80, 0x23f95); (0x23fc0, 0x23fd7); (0x241c0, 0x249c0); (0x24bc0, 0x24c40); (0x24040, 0x2407e); (0x240a0, 0x240de); (0x24100, 0x24140); (0x24160, 0x241a0); (0x24ca0, 0x24cbe); (0x24ce0, 0x24cf6); (0x24d20, 0x24d3c);

   (0x10b6c, 0x10b76); (0x1483e, 0x14842); (0x158c2, 0x158d3); (0x15898, 0x15940); (0x19785, 0x197a6); (0x1d834, 0x1d849); (0x1d849, 0x1d860); (0x1f9c0, 0x1fa40); (0x2079c, 0x207a3); (0x26248, 0x26258); (0x5e9dc0, 0x5e9dd0); (0xbe5a8, 0xbe5b0)].

Definition static_acc (m : mem) : Prop := Forall (fun r => acc bsegs m (fst r) (snd r - fst r)) CS_ACC.

Definition shadow_rep (L : layoutA) (m : mem) : Prop :=
  bytes_at bsegs m (shad (l_ACEIL L)) (zrun ((2 ^ 47 - l_ACEIL L) / 8))
  /\ stk bsegs m (shad (l_ACEIL L)) (shad (2 ^ 47))
  /\ stk bsegs m (pg_dn (shad 0x10000)) (shad SEGTOP_A)
  /\ static_acc m.

Definition shreg (z : Z) : Prop := (K_LOW_SHADOW_lo <= z < K_LOW_SHADOW_hi) \/ (K_HIGH_SHADOW_lo <= z < K_HIGH_SHADOW_hi).

Definition vis_rep (L : layoutA) (A : list (Z * Z)) (m : mem) : Prop :=
  forall a : word, shreg (bv_unsigned a) -> page_allowedb A (page_base a) = true ->
    bv_unsigned a < shad (pg_dn (l_ACEIL L)) ->
    (forall e, In e (l_maps0 L) -> ~ (shad (bv_unsigned (fst e)) <= bv_unsigned a < shad (bv_unsigned (fst e) + bv_unsigned (snd e)))) ->
    m a <> None.

Lemma vis_rep_wmono : forall {L} A (m m' : mem), vis_rep L A m -> wmono bsegs m m' -> vis_rep L A m'.
Proof.
  intros L A m m' H WM a Hs Hp Hlo Hx. pose proof (H a Hs Hp Hlo Hx) as Ha.
  assert (NS : find_segment bsegs (bv_unsigned a) 1 = None).
  { unfold bsegs, Tgt_example_large_fuzzer_both.M.loaded_segments, Tgt_example_large_fuzzer_both.Tgt_example_large_fuzzer_both_loaded_segments.
    cbn [find_segment].
    unfold Tgt_example_large_fuzzer_both.Tgt_example_large_fuzzer_both_segment_000, Tgt_example_large_fuzzer_both.Tgt_example_large_fuzzer_both_segment_001,
      Tgt_example_large_fuzzer_both.Tgt_example_large_fuzzer_both_segment_002, Tgt_example_large_fuzzer_both.Tgt_example_large_fuzzer_both_segment_003.
    cbn [seg_base seg_size]. unfold shreg, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in Hs.
    destruct Hs as [Hs|Hs];
      repeat match goal with |- context [Z.leb ?x ?y] =>
        first [ rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia ]; cbn [andb] end; reflexivity. }
  assert (W0 : wview bsegs m a <> None) by (unfold wview; destruct (m a); [discriminate | congruence]).
  pose proof (WM a W0) as W1. unfold wview in W1. destruct (m' a) eqn:E; [discriminate|]. rewrite NS in W1. exact W1.
Qed.

Definition ART_A (Σ : rtsA) (m : mem) : Prop :=
  rt_wf Σ /\ consts_rep (lay Σ) m /\ prim_rep Σ m /\ cache_rep Σ m /\ chunk_rep Σ m /\ sec_rep Σ m /\ quar_rep Σ m
  /\ dep_rep (lay Σ) (dep Σ) m /\ fs_rep Σ m /\ ia_rep Σ m /\ shadow_rep (lay Σ) m /\ vis_rep (lay Σ) (rtA_allow Σ) m.

Definition lazy_in_maps_A (mo : Model) : Prop :=
  forall iv, In iv (m_vm_lazy mo) -> 0 < bv_unsigned (snd iv) ->
    exists e, In e (vm_maps (m_vmmaps mo)) /\ bv_unsigned (fst e) <= bv_unsigned (fst iv)
              /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= bv_unsigned (fst e) + bv_unsigned (snd e).
Definition iv_apart (p q : word * word) : Prop :=
  bv_unsigned (fst p) + bv_unsigned (snd p) <= bv_unsigned (fst q) \/ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned (fst p).

Definition confined0 (Σ : rtsA) (mo : Model) : Prop :=
  forall z, BackingAlgebra.covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) z = true -> BackingAlgebra.covered (l_maps0 (lay Σ)) z = true.

Definition shadow_lazy (mo : Model) : Prop :=
  forall a : word, shreg (bv_unsigned a) ->
    page_in_ranges (page_base a) (m_vm_lazy mo) = true /\ BackingAlgebra.covered (vm_noaccess (m_vmmaps mo)) (bv_unsigned a) = false.

Definition maps_zbound (mo : Model) : Prop :=
  Z.of_nat (length (vm_maps (m_vmmaps mo))) <= Z.of_nat (length (List.filter vpos (vm_maps (m_vmmaps mo)))) + 1.
Definition artm_sys (Σ : rtsA) (mo : Model) : Prop :=
  BackingAlgebra.model_ivs_wf mo /\ lazy_in_maps_A mo /\ ForallOrdPairs iv_apart (vm_maps (m_vmmaps mo))
  /\ bv_unsigned (vm_init_sp (m_vmmaps mo)) = l_sp0 (lay Σ) /\ confined0 Σ mo /\ shadow_lazy mo /\ maps_zbound mo

  /\ NodesA_madv.noaccess_pos mo.

Definition ARTM_A (Σ : rtsA) (mo : Model) : Prop :=
  Permutation (List.filter vpos (vm_maps (m_vmmaps mo))) (rt_maps Σ)
  /\ (exists rx, vm_reserved (m_vmmaps mo) = segments_reserved bsegs ++ rx
        /\ Forall (fun iv => 0 < bv_unsigned (snd iv) /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                             /\ SEGTOP_A <= bv_unsigned (fst iv) /\ 0x10007fff8000 + 4096 <= bv_unsigned (fst iv)
                             /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= 2 ^ 47) rx
        /\ (length rx <= 2)%nat /\ live_bytes rx <= 81920
        /\ incl (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) (vm_reserved (m_vmmaps mo))
        (* (M1): every map is apart from every reserved range (the passed rows' am_mres; the core's cs_ok co_mres;
           iv_apart above is APS.iv_disjoint's body): what a MAP_FIXED request inside one of the runtime's own maps
           needs to miss the launch's tail, wherever the kernel put that map *)
        /\ Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo)))
  /\ VMLIMIT <= vm_limit (m_vmmaps mo) /\ eager_used mo <= E0_MAX + rt_eager Σ /\ artm_sys Σ mo.

Lemma artm_res_keep : forall mo mo' : Model,
  vm_reserved (m_vmmaps mo') = vm_reserved (m_vmmaps mo) ->
  m_kernel mo' = m_kernel mo ->
  vm_mmap_base (m_vmmaps mo') = vm_mmap_base (m_vmmaps mo) ->
  vm_init_sp (m_vmmaps mo') = vm_init_sp (m_vmmaps mo) ->
  Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo')) ->
  (exists rx, vm_reserved (m_vmmaps mo) = segments_reserved bsegs ++ rx
        /\ Forall (fun iv => 0 < bv_unsigned (snd iv) /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                             /\ SEGTOP_A <= bv_unsigned (fst iv) /\ 0x10007fff8000 + 4096 <= bv_unsigned (fst iv)
                             /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= 2 ^ 47) rx
        /\ (length rx <= 2)%nat /\ live_bytes rx <= 81920
        /\ incl (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) (vm_reserved (m_vmmaps mo))
        /\ Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo))) ->
  (exists rx, vm_reserved (m_vmmaps mo') = segments_reserved bsegs ++ rx
        /\ Forall (fun iv => 0 < bv_unsigned (snd iv) /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                             /\ SEGTOP_A <= bv_unsigned (fst iv) /\ 0x10007fff8000 + 4096 <= bv_unsigned (fst iv)
                             /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= 2 ^ 47) rx
        /\ (length rx <= 2)%nat /\ live_bytes rx <= 81920
        /\ incl (vdso_reserved (m_kernel mo') (vdso_top (m_vmmaps mo'))) (vm_reserved (m_vmmaps mo'))
        /\ Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo'))) (vm_maps (m_vmmaps mo'))).
Proof.
  intros mo mo' E1 E2 E3 E4 HM (rx & H1 & H2 & H3 & H4 & H5 & _).
  assert (Et : vdso_top (m_vmmaps mo') = vdso_top (m_vmmaps mo))
    by (unfold vdso_top, mmap_top, alloc_top; rewrite E3, E4; reflexivity).
  exists rx. rewrite E1, E2, Et. exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 HM))))).
Qed.

(* (2) Its last part by name: every map is apart from every reserved range. *)
Lemma artm_res_mres : forall mo : Model,
  (exists rx, vm_reserved (m_vmmaps mo) = segments_reserved bsegs ++ rx
        /\ Forall (fun iv => 0 < bv_unsigned (snd iv) /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                             /\ SEGTOP_A <= bv_unsigned (fst iv) /\ 0x10007fff8000 + 4096 <= bv_unsigned (fst iv)
                             /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= 2 ^ 47) rx
        /\ (length rx <= 2)%nat /\ live_bytes rx <= 81920
        /\ incl (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) (vm_reserved (m_vmmaps mo))
        /\ Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo))) ->
  Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo)).
Proof.
  intros mo (rx & _ & _ & _ & _ & _ & HM). exact HM.
Qed.

(* (3) The image's ranges are in the reserved list (what the old equation gave its users). *)
Lemma artm_res_segs : forall (mo : Model) (rx : list (word * word)),
  vm_reserved (m_vmmaps mo) = segments_reserved bsegs ++ rx ->
  incl (segments_reserved bsegs) (vm_reserved (m_vmmaps mo)).
Proof.
  intros mo rx H. rewrite H. apply incl_appl. apply incl_refl.
Qed.

Definition RTA : rt_sig := mkRTS rtsA ART_A ARTM_A rtA_live rtA_frames rtA_allow rtA_sp0 rtA_credit.

Lemma filter_map_remove : forall (l : list (word * word)) (a : word), List.filter vpos (map_remove l a) = map_remove (List.filter vpos l) a.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "p'0h02Evh11bi001bh21ph31lh42Ebh52IHh61ah71ep;1p;2p;3p;6p;5p-1R0p10000p4p710p8P0p1000Gp4p710p8P0g000hR1p4p710p8P0P1p4p7210p8p1001Ep4p70p1002ep4p710p8g004Hj17Tg004mj1BTg005Kj1=Tg005nj2<Tg006Nj1ATP1j35Tg006nj31Tg007Ij30Tg007cj1;Tg008Cj29Tg008]j34Tg009=R1j18Tg00:\j66Tg00;:j5@Tg00;\j2:Tg00<Uj3>Tg00=Bj1?Tf2R0f1R2f0R33>#?p=3A1213p=2g00=`#7#7#7#7#7#7#BR1#=R4/<4R5#AR6P5A5443R7=310X25R8=153,251253R99158506X36A3172X25%;5,25515,96f3R89317X25R:=153,25A15:9506A5440=318g00>ER:19:3R9A5448f4R;531=0:3P:f5R<9544f6R=531=0:3P:P6P2f8R>9317X25R?=15<R@945=P@n0100000020000,25P:P6%8=R@125<RA945=PAn0100000020000915?506]4P2A544;=31<R?g00>eRA50:%8<R<P:P9A0:@3R@P:%8>RB=0:3RCf9RDf;9317X25RE=15>RF545,25P:P6P2125>RG945DPGn0100000020000915ERH506]0P2f7RI#8RJ=0:ARKP:PAP:P6%8D125FRF945DRLPFn0100000020000P:P6P3A15EGRG945DREPGn0100000020000RM506X1:P:PAP:P6P3PLPFn0100000020000RL=06EX1:P6f:9317X25RA125IRN515ROA45D3=06EX36A45>O,96A15AIRI,25REP=E6PBP3E6A544>=31DRDP8E6A45>I,25RIA45>N915ARA506eW0g00?ERN90:JRJP:PNA06LGX1:P6POA063GX36196OPEP=E6R=PBP3E6A06IOeW0n0110001020101P3O1b0b1W4A0:?NP<P:P9P@P:A06FH^0CP2P:PNA06FMX1:P=PDP8E6A06EAeX0KP=A06EOeX0Jn0110001020101P3O1b0b1W4n0110001020101P3O1b4b1A317;X25R;A4502R0515,251250915;506eW5X36X75P2D@1:23,251252/:3506eX64W3o"). Qed.

Lemma perm_filter' : forall {T : Type} (f : T -> bool) (l l' : list T), Permutation l l' -> Permutation (List.filter f l) (List.filter f l').
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "p'0h01lh11bi001bh22l'h31Hh41xh52H1h62H2h72IHh83IH1h93IH2h:1Th;1fh<3l''h=1yp;1p;3p;5p;4p;2p;6p;9p200R0g00?eR1p4p710p8P0g006nR2p4p710p8g006Nj13TP1j30TP2j32Tg00@Pj15Tg007cj1:Tg008]j31Tg00A;j59Tg00Afj46Tg00BQj24Tg00C?j67Tg00Cnl98Tf0R2g00>ER1[f1R3#3f2R4#3f3R5?032f4R6%36R7f5R8#3R9f6R:A2:83A2:8230W2W0%56%:69265R;=06;e%3:R;f7R<?032f8R=A2=<4R>A2=<330P=P6O1P1P1f;R?P1f<#3R@P2f:RA=2?8RB91?:PBn0100000020000P1P@P2A2?A6R@91?:P@n010000002000030P2PAP8f9RC=2A6RDA2AC5REP3D9P3n0110000020000b1A1C6592C=A1C6492C=50CeW7W3W2X09X46P:P4O1P1P1P1%3ARFP=P5O1RGP1PFP2A2C=4RH91C6RIPHn0100000020000RJ91C5PJn0100000020000P1PFP2P1PFPGA1C5HRGPHn0100000020000RF91C6PFn010000002000050CP2P<P4O1RFP1P1P1%3?RJP2A1A8ERK91A6PKn0100000020000P1PJP2A1A6EPEn0100000020000RJ91A850AP2PCP6P5PHC6A1C5IA1C6G50Ce14CIA0CIIen0110000020000b1PFP1P1A0AJJP214CGA0CGGe14CHA0CHHen0110000020000b1n0110000020000b1A1<4291<392<:A1<3291<492<:50<eX0;X=8X46A0<43A2=<5=0=>A0C54A0ADEP?A2?A:RAPBP@P4P2E7A0?A@eW9W6W8W5X<;X29X07P4P3P2M98W3W2W0W;X:0o"). Qed.

Lemma perm_map_remove : forall (l l' : list (word * word)) (a : word), Permutation l l' -> Permutation (map_remove l a) (map_remove l' a).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h01Hh11ah21lh32l'h41pp;1p;2p;3p;5g004Hj10Tg004mj1:Tg005Kj14Tg005nj23Tg006Nj19Tg00?ej32Tg000hj38Tg00<Uj35Tg00=Bj16Tg00D[j57Tg00;\j21Tg00=`#0#0#0#0#0#0#:R0#4R1/31R2#9R3f2R4f1R5522P2f0R69811=504#6X42f3R0P4P6D711051145522eW0X11X33W2o"). Qed.

Lemma filter_cons_pos : forall (e : word * word) (l : list (word * word)), 0 < bv_unsigned (snd e) -> List.filter vpos (e :: l) = e :: List.filter vpos l.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h01eh11Hh21bh31lp;1p;2p;3p;4p;6g004Hj10Tg004mj1@Tg005Kj19Tg005nj28Tg006Nj1?Tg00F@j35Tg00F]j24Tg00GGj27Tg00Gcj26Tg006nj32Tg008]j33Tg007Ij31Tg008Cj2:Tg00H@j2>Tg00H`j4=Tg00:\j6<Tg009=R0j1;Tg00=`#0#0#0#0#0#0#@R1#9R2/82R3%?3R4g00I;R5f1R69522,41'7g00>ER7g00>eR8P7P4f0R9f3R:A5229,41,65X03R;f2R<523R=533R>P=n0100000020000=14>X27A23;6933<,:4A522<,41R;,65R>A17>8A522:,41R1,75[175;1651=178[1>5;P9C=E<P7P4%;<A2306R7933<R9P7n0100000020000=149eA33<69230=149eW1W3W0o"). Qed.

Lemma filter_vpos_pos : forall (l : list (word * word)), Forall (fun e => 0 < bv_unsigned (snd e)) (List.filter vpos l).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h01lh11Ah22Heh31xh41Hh51Ph61eh71fh81mh91nh:2_Hp;1p;2p;3p;4g004Hj12Tg004mj1BTg005Kj1>Tg005nj2<Tg006Nj1:Tg000Gj39Tg00IYj30Tg00J0j3=Tg00F@j37Tg00F]j26Tg00GGj23Tg006nj34Tg00JRR0j25Tg00Jmj4ATg009=R1j18Tg00Gcj2;Tg00H@j2@Tg007Ij3?Tg00>ER2f0R3g00>e3?p=1g00=`#2#2#2#2#2#2#BR4#>R5/<5R6#:g00KKp4p710R7p-0\3R8f1R9#:R:P0f2R;?993f3R<f4R=?03;P=P9O1[]3R>[A0<39P<P9O1[^3;A9<;9[R?A9=<;\>A=;93P3n2001000000120000000W0W5W1P?^0:^58^17P3P6g00I;R7A7553,64'3X66A4619A461;9063g00Khp4p710R8P2\3R2%:;R:P0A4<;390<9A0=;9P<P;O1#1'5[R?A0<93P;P9O1#1'5A4=<990=;R>[f5R@?0<;P=P<O1#1'5\>P<P;P9P3CAP9n2001000000120000000W0X39W7W1P?^0:^39^72^18P3P6P1P;P=P9O5A06;=%8;#1'5P0A06<@%8<#1A755=,64,37P3f7906@f6#8#1g00LDR@P01;93#113;9[R013931;;9#1R=[13<;\=1@93P9n2001000000120000000X8@W9P0^8@^9@P3P7f89755,64R4P9O31374P3b2b4W2W:P9P3O2n2001000000120000000b2b4W2X66O4b4W0o"). Qed.

Lemma filter_vpos_id : forall (l : list (word * word)), Forall (fun e => 0 < bv_unsigned (snd e)) l -> List.filter vpos l = l.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h01lh11eh21Hh32Heh42IHh52_Hp;1p;2p;3p;6p;7g004Hj10Tg004mj1@Tg005Kj1<Tg005nj2;Tg006Nj1?Tg00F@j38Tg00F]j27Tg00GGj25Tg000Gj36Tg006nj31Tg007Ij33Tg007cj1:Tg008Cj24Tg008]j32Tg00:\j69Tg00Lbj3>Tg00NJj7=Tg00=`#0#0#0#0#0#0#@R0#<R1/;1R2#?R3g00I;R4f0R59811,70'5X12R6=625P2P6g009=R7=125=335X03%:2,43f1R89811,70,54A6268f2R69127=336P3f4R4f3R09127R1522f5R9=224R:9335X03P3P0A2295=33:X03A2240R:,43P1P5E9A127:A>406E9W4W5W3X03X12P8P5F=W2W0o"). Qed.

Lemma covered_filter_vpos : forall (l : list (word * word)) (z : Z), BackingAlgebra.covered (List.filter vpos l) z = BackingAlgebra.covered l z.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "p'0h02E2h11ch21bi001bh32E1h42Evh51mh61nh71xh81Hh94__p1h:4__x1h;1lh<1yh=2Hah>7__arithh?4__ffh@6__sat1hA8__varmaphB5__withC4__x2hD1zhE2HrhF3Hr0hG2IHhH6__sat0hI1ep&0p;1p;2p;3p;6p;4p;<p;7p;5p;Bp;8g004Hj1ATg004mk100Tg005Kj1hTg005nj2`Tg006Nj1WTg006nj3HTg00Nmj21Tg007cj1PTg008Cj22Tg009=R0j1GTg008]j3CTg00PVj2BTg00Khj37Tg00R=j2FTg00:\j6STg00Gcj24Tg00RZj28Tg00S6j2jTg00F@j3@Tg00F]j2<Tg00SVj2eTg00TIj1cTg00GGR1j23Tg00JRR2j2ITg00U2j1RTg00UPR3j1QTg00UnR4j2KTg007Ij3:Tg00VKj3_Tg00W1j1^Tg00WOj4]Tg00X2l<ZTg00XWj6YTg00Y@j4XTg00Ygj2~Tg00ZOj3}Tg00[3j2|Tg00[Tj2UTg00\2j1{Tg00\Pj1zTg00];j2uTg00]^j2OTg00^Aj7qTg00^ej1pTg00_Gj4NTg00`2j2oTg00`Tj2nTg00a@j3lTg00a_j4kTg00bQj26Tg00bnj2MTg00cKj2>Tg00cij2iTg00H@j2mTg00dIj1gTg00dgj4VTg00eEj1fTg00ejj3rTg00fMj6sTg00;:j5dTg00fil<vTg00gNlBwTg00h4j7bTg00hXj6xTg00i<j8yTg000hj3aTg00>ER5f1R6f0R73:p=0g00>eR89:57p=9g00?ER99:57p=Dg00I;R:/87p==g00i`R;g00LDR<P<P<P3P3f5R3f4R=f3R>f2R?P6P7M<vp=\P<P<P<P<P<P<P4P7P6P?P4P>P=P3f6R4f7R@f8RAf9RBMBwp=[P<P6g00j>P7CNp=LP6g00jeRCg00kDRDPDg00kdREP7g00lDFbp=EP6PCPDPDPEP7Exp=TP>PCPDPDPEP?P6P7Gyp=JAa?67,<>p=51>?6/F79:5>p=;1M7:p=?1F679:5?p=tg00=`RF#ARG#ARH#A#A#A#ARI$00RJ#hRK/`KRL#WRMPLAHL07RN/161176'0X;M%PL/17,2511N?117?'0%G?P51257RN%G>/07P5%G3/07P5PMP6AHL03RO9CL4POn0100000020000/1@ACL43/1@'0]4P6%G=RO#9P51B7@X1LRP=7L=RQ1B4@RR/F71B7AX1L=7L3,FRRR'0X251B34/FQ,25AHL0=RS97LPRTP>ESACL3SRU97LPACL3=R397LPRP'0e11U41134R3'0eW4%DOP5PQ107RX25P21467RR#D186?RQ[RO187614?6RU#DRV[18?>\V1j67P6n2001000000120000000X<<X7<PO^<<^7<P7P:A@KK4,<JROP6O318O:A@KK@RO,eJ1<JORO#=%cJ,3O'IA@KKA,<JRO#=RV%RGRG%QJRW'KRX,3ORY'I%RIRI,KGRZ,3O,IVR[PVPYPVP7X7<RYPIO1R\,KGR],3Op-0R^/2VA:^VVe9_VVP<P<P1PYP11367R1#^X<<X7<POPO12<OPXP]PYPYPYP<P<g00ld1K67C],2<X5<X6<PGPG12<GPWP\PYPY%Q7,2<X7;PJPI12<IE\M:[M<ZEYP7CXP[1~GI13:GR[%=I13:Z[R;[%=GRYg00mHR\A}GI6UW=%=Z\\^=YP6g00md1|:G'2P[eO1P;g00nJR;#PR[%W;R;1U<6RG%{<RY%z<R\P\PCPDPDPE1u<:RC1O<FRI'L,E\1T\>Fq%pDRDP\1LIC,E\PDP<PCg00o6PICN,E\CJCJ1o\EREP7P?12581n7?#9dAl<:6CkRIb?bAbBX:<X9^%=7/I6186:A:<:?[[^:<^9^P7f=RW9@KK,<JR]/3ZP]P=P4O4b>b@bHb@bFA:<:OP<P:PJPKPKP7C5R:f<RO'6A@KK7,<J,M:R],4O'>X1L=7LBRZPJPKPKf:RXC5RVf;R_'6R`1MV7,4_PZC;XD<PJPKPKPBC5/6XP5PN10`7P5PJPKPKPOC5R`/6W/07f?RZ,6:14Z]'>X1L=7LORVP6f>RaPJPKPKPWC5#?'4RbPVC;]3P6PJPKPKP_C5/6ORO#9%?`,4WRWP5PN10b7RbP5f@R`PJPKPKPZC5#?'4/07R_fBRV,6:14V]'>X1L=7LZRcP8P6PcC;]0P6PJPKPKPaC5#?,4ZRZ#9RdP21667#918?6[Re186716?6#9Rf[18>?\f1i67P6n2001000000120000000X5<X6<Pe^5<^6<P7PJPKPKP`C5R`fAReP=O318`eP2%9R13?6[RR%9URU\113>?\U1m67P6n2001000000120000000X5<X6<PR^5<^6<P7fCRRPJPKPKPVC5#?RVP>O313RVP[P;P<P<1U<?P?%g<CVP?PGCVPYP\P<1O<HRHg00o]%fF,O<RF=r<CCN,E\PDP\1LFH,E\PD1T\=CJCJPEPIb?bAbBX:<XC<X9^%?7,36P=\Q[^:<^C<^9^P7fFR^,6:14^]'>X1L=7LR#9fEPJPKPKfDC5P6P>O5b>b0b8b3b816:e14e]'>X1L=7LaRaP8P8PaC;eW0%DZRZ125aRePaP8P9PaC;eW0n0110001020101P7O1b0b2W3%DOPWP5PNPbP5PcP9P6PcC;^0_P6PePaP9P8PaC;eX0dPePaP9P9PaC;eX0Zn0110001020101P7O1b0b2W3n0110001020101P7O1b3b2A@KKB,<JP7Esb81B7XX1L=7L@R@1BAB;t@ebEb4b8PTP>ES10TPe11S4/03eW4n0110000020101P7O1b4b2ACL?6R?9HL0/1>11?>'0eWGX;MXILP6DdXD<W;o"). Qed.

Lemma vis_premise_filter : forall (l : list (word * word)) (x : Z),
  (forall e, In e (List.filter vpos l) -> ~ (shad (bv_unsigned (fst e)) <= x < shad (bv_unsigned (fst e) + bv_unsigned (snd e)))) ->
  forall e, In e l -> ~ (shad (bv_unsigned (fst e)) <= x < shad (bv_unsigned (fst e) + bv_unsigned (snd e))).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "p'0h01xh12Evh24__x1h31yh42H0h52Hah67__arithh74__ffh84__p1h96__sat1h:8__varmaph;5__with<4__x2h=1eh>1zh?1Hh@2HehA2HrhB3Hr0hC6__sat0hD1bi001bhE1lhF1mhG1np;1p;2p;3p;4p;<p;6p;Bp;7p;8g004Hj1:Tg004mj1vTg005Kj1]Tg005nj2VTg006Nj1MTg006nj3DTg00IYj38Tg000hj3?Tg00F]j22Tg010Dj15Tg00RZj24Tg00F@j37Tg00bnj2=Tg00GGR0j20Tg00JRR1j21Tg011aj1@Tg009=R2j1;Tg008Cj23Tg007Ij36Tg00Jmj4_Tg012:j4^Tg00H`j4\Tg00Gcj2GTg00S6j2YTg00SVj2XTg00TIj1WTg00U2j1FTg00UPR3j1JTg00UnR4j2>Tg00VKj3UTg00W1j1TTg00WOj4OTg00X2l<NTg00XWj6RTg00Y@j4STg00Ygj2uTg00ZOj3tTg00[3j2sTg007cj1rTg00[Tj2KTg00\2j1qTg00\Pj1gTg00];j2fTg00]^j2ITg00hXj6dTg00^ej1cTg00_Gj4CTg00`2j2bTg00`Tj2eTg00a@j3aTg00a_j4`Tg00dIj1hTg00dgj4iTg012Uj6jTg0139j1kTg00:\j6lTg00fMj6mTg00fil<nTg00gNlB[Tg00h4j7oTg00^Aj7pTg00i<j8ZTg00>ER5f0R6g00>eR736p=Ag00?E9656p=Eg00I;R8/46p=9g00i`R9g00LDR:P:P:P3P3f5R3f4R;f3R<f2R=f1R>P6M<np=PP:P:P:P:P:P:P4P6P>P=P4P<P;P3f6R4f7R?f8R@f9RAMB[p=QP:P>g00j>P6CCp=BP>g00jeRBg00kDRCPCg00kdRDP6g00lDFop=<P=PBPCPCPDP>P6Fpp=HP<PBPCPCPDP=P>P6GZp=Lg00=`RE#:RF#:#:#:#:#:RG#vRH#]RI/VIRJ#MADJ2=98J6A?II>,2HRK#5/4=A7II>,2H,=K#5,0='1#@[^=JA8J6<%;>P51356%;==656P5%;;RK=656A?II3,2HRL#5/4?A7II3,2HRM,=L#5,0?'1#@]1P>%;<RL#AP3P;ADJ2?98J;A8J3@%;3#A'1[A8J;?RN%AKRK'1ADJ2@98J3[PJP2P;P?C_PNPKP<P6C^C\O2W1%ELP11G>6#E14>=[R1146>RL1G=>#ERK[14=<\K1Y>6P>n2001000000120000000X3:X0:P1^3:^0:P6P8PMP>O314M8A7II4RM,XH12HMRM#9%WH,0M'1A7II?,2HR?#9RM%FFR1%JHRK'>RN,0?R2'1%FGRG,>1R3,0?,1MROPMP2PMP6X0:R2PGO1RP,>1RQ,0?p-0RR/3MA6RMMe9UMMP:P:P0P2P010>6R0#TX3:X0:P?P?13:?PNPQP2P2P2P:P:g00ld1>>6CO,3:XF:XG:P1P113:1PKPPP2P2%J6,3:X09PHPG13:GEPM:QM<NERP6CSPO1u1G1081RO%9G1083[R9[%91R2g00mHRPAt1G>UW5%93\P^52P>g00md1s81'3POeO1P9g00nJR9#rRO%M9R91K:>%q:R1%g:R21f:8RP1I:ERE'B,<2P2PBPCPCPDP<Ed5H2%cCR<P21BEP,<2P<P:PPg00o6PECC,<2CLCL1b2DRPP6P=13571e6=#AdAa:8>C`R7b7b:b;X2:X8R%96/1>14>8A6:8=[[^2:^8RP6f<97II,2HRR/03PRP;P4O4b6b9bCb9bBA6:8?P:P8A?IIA,2HRA#5R?f;R4'4R;1=A6#5,04'1#@X>:P:A?II@,2HRA%56,04,1;#@X>:POP9P:1K:=P>%h:CiP1P2PBPCPCPD1I:FRF,BE,<2P:PFg00o]PECC,<25H2EjPPP7b7b:b;X2:X<:11L0g013Z[^2:^<:P6P4P?O2b61=A8%kAElA7II@,2HP6Emb4bAb1b4W1n0110000020101P6O1b1bDW@X=JW?X0:WEo"). Qed.

Section Proj.
Variables (Σ : rtsA) (m : mem).
Hypothesis HA : ART_A Σ m.
Lemma ART_wf : rt_wf Σ.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;1p;2p;3g0147j1ATg015Wj1@Tg0175j23Tg018Xj22Tg01:9j2?Tg01;[j2;Tg01==j2:Tg01>]j24Tg01@>j15Tg01A\j36Tg01C<j27Tg01D[j28Tg01F:j29Tg01G]j1>Tg01IAj3=Tg01Jaj3<Tg00JRj21Tf2f1f0'1'1p=0p,2ΣR0#A%@0R1p,1mR2'312021?021;021:021402%50=612170218021912%>0==123030303030p,2HA3<o"). Qed.
Lemma ART_consts : consts_rep (lay Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;1p;2p;3g015Wj1BTg0175j2ATg018Xj23Tg01:9j22Tg01;[j2@Tg01==j2;Tg01>]j2:Tg01@>j14Tg01A\j35Tg01C<j26Tg01D[j27Tg01F:j28Tg01G]j19Tg01IAj3?Tg00JRj20Tg0147j1<Tg00H`j3=Tg01Jaj3>Tf2f1f0'0'0p=1p,2ΣR0#BR1p,1mR2'AR3130212021@021;021:02%40=512160217021812%90=?12'031313131R2%<01032p,2HA3=3>o"). Qed.
Lemma ART_prim : prim_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g018Xj2ATg01:9j2@Tg01;[j23Tg01==j22Tg01>]j2?Tg015Wj1;Tg01@>j1:Tg01A\j34Tg01C<j25Tg01D[j26Tg01F:j27Tg01G]j18Tg01IAj39Tg00JRj20Tg0175j2>Tg0147j1<Tg00H`j31Tg01Jaj3=Tp,2ΣR0p,1mR1'AR21@01130112011?01%;0R3%:0;41150116011731%80=931'0'0'0'0'0'0'0'0R41>31R31024R4%<01034p,2HA31313=o"). Qed.
Lemma ART_cache : cache_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g01:9j2ATg01;[j2@Tg01==j23Tg01>]j22Tg015Wj1?Tg01@>j1:Tg01A\j39Tg01C<j24Tg01D[j25Tg01F:j26Tg01G]j17Tg01IAj38Tg00JRj20Tg018Xj2>Tg0175j2<Tg0147j1;Tg00H`j31Tg01Jaj3=Tp,2ΣR0p,1mR1'AR21@0113011201%?0R3%:0;91140115011631%70=831'0'0'0'0'0'0'0R41>01R51024R41<31R31054R4%;01034p,2HA3131313=o"). Qed.
Lemma ART_chunk : chunk_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g01;[j2ATg01==j2@Tg01>]j23Tg015Wj12Tg01@>j1?Tg01A\j3:Tg01C<j28Tg01D[j24Tg01F:j25Tg01G]j16Tg01IAj37Tg00JRj20Tg01:9j29Tg018Xj2>Tg0175j2<Tg0147j1;Tg00H`j31Tg01Jaj3=Tp,2ΣR0p,1mR1'AR21@011301%20R3%?0;:1180114011531%60=731'0'0'0'0'0'0R41901R51024R41>01R21054R41<31R31024R4%;01034p,2HA313131313=o"). Qed.
Lemma ART_sec : sec_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g01==j2ATg01>]j2@Tg015Wj13Tg01@>j12Tg01A\j3?Tg01C<j2:Tg01D[j27Tg01F:j24Tg01G]j15Tg01IAj36Tg00JRj20Tg01;[j28Tg01:9j29Tg018Xj2>Tg0175j2<Tg0147j1;Tg00H`j31Tg01Jaj3=Tp,2ΣR0p,1mR1'AR21@01%30R3%20;?11:0117011431%50=631'0'0'0'0'0R41801R51024R41901R21054R41>01R51024R41<31R31054R4%;01034p,2HA31313131313=o"). Qed.
Lemma ART_quar : quar_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g01>]j2ATg015Wj1@Tg01@>j13Tg01A\j32Tg01C<j2?Tg01D[j2:Tg01F:j26Tg01G]j14Tg01IAj35Tg00JRj20Tg01==j27Tg01;[j28Tg01:9j29Tg018Xj2>Tg0175j2<Tg0147j1;Tg00H`j31Tg01Jaj3=Tp,2ΣR0p,1mR1'AR2%@0R3%30;211?011:011631%40=531'0'0'0'0R41701R51024R41801R21054R41901R51024R41>01R21054R41<31R31024R4%;01034p,2HA3131313131313=o"). Qed.
Lemma ART_dep : dep_rep (lay Σ) (dep Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;1p;3p;2g015Wj1ATg01@>j1@Tg01A\j33Tg01C<j22Tg01D[j2?Tg01F:j2:Tg01G]j15Tg01IAj34Tg00JRj20Tg01>]j26Tg01==j27Tg01;[j28Tg01:9j29Tg018Xj2>Tg0175j2<Tg0147j1;Tg00H`j31Tg01Jaj3=Tp,2ΣR0#AR1%@0p,1mR233R312021?021:12%50=412'0'0'0R41602R51034R41702R31054R41802R51034R41902R31054R41>02R51034R41<12R21054R4%;01024p,2HA313131313131313=o"). Qed.
Lemma ART_fs : fs_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g01C<j2ATg01D[j2@Tg015Wj13Tg01F:j22Tg01G]j1?Tg01IAj3:Tg00JRj20Tg01@>j14Tg01A\j35Tg01>]j26Tg01==j27Tg01;[j28Tg01:9j29Tg018Xj2>Tg0175j2<Tg0147j1;Tg00H`j31Tg01Jaj3=Tp,2ΣR0p,1mR1'AR21@01%30R3/21%?0=:31'0'0R4%40=531R51024R41601R21054R41701R51024R41801R21054R41901R51024R41>01R21054R41<31R31024R4%;01034p,2HA31313131313131313=o"). Qed.
Lemma ART_ia : ia_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g01D[j2BTg015Wj1ATg01F:j24Tg01G]j13Tg01IAj3@Tg00JRj20Tg01C<j2;Tg01@>j15Tg01A\j36Tg01>]j27Tg01==j28Tg01;[j29Tg01:9j2:Tg018Xj2?Tg0175j2>Tg0147j1=Tg00H`j32Tg01Jaj3<Tf4f3f2f1f03232p=1p,2ΣR0p,1mR1'BR2%A0R3/41%30=@31'0R41;01R51024R4%50=631R21054R41701R51024R41801R21054R41901R51024R41:01R21054R41?01R51024R41>31R31054R4%=01034p,2HA32D1D1D1D13<o"). Qed.
Lemma ART_shadow : shadow_rep (lay Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;1p;2p;3g015Wj1BTg01F:j2ATg01G]j14Tg01IAj33Tg01D[j2@Tg00JRj20Tg01C<j2;Tg01@>j15Tg01A\j36Tg01>]j27Tg01==j28Tg01;[j29Tg01:9j2:Tg018Xj2?Tg0175j2>Tg0147j1=Tg01Jaj3<Tg00H`j32Tf4f3f2f1f03232p=1p,2ΣR0#BR1p,1mR2'AR3%40=312R41@02R51034R41;02R31054R4%50=612R51034R41702R31054R41802R51034R41902R31054R41:02R51034R41?02R31054R41>12R21034R4%=01024p,2HAD1D1D1D1D13<o"). Qed.
Lemma ART_vis : vis_rep (lay Σ) (rtA_allow Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;1p;2p;3g015Wj1ATg01F:j2@Tg01G]j14Tg01IAj33Tg01D[j2?Tg00JRj20Tg01C<j2;Tg01@>j15Tg01A\j36Tg01>]j27Tg01==j28Tg01;[j29Tg01:9j2:Tg018Xj2>Tg0175j2=Tg0147j1<Tg00H`j32Tf4f3f2f1f03232p=1p,2ΣR0#AR1p,1mR2'@R3%40=312R41?02R51034R41;02R31054R4%50=612R51034R41702R31054R41802R51034R41902R31054R41:02R51034R41>02R31054R41=12R21034R4%<01024p,2HA32D1D1D1D1D1o"). Qed.
End Proj.

Lemma ART_intro : forall Σ m, rt_wf Σ -> consts_rep (lay Σ) m -> prim_rep Σ m -> cache_rep Σ m -> chunk_rep Σ m ->
  sec_rep Σ m -> quar_rep Σ m -> dep_rep (lay Σ) (dep Σ) m -> fs_rep Σ m -> ia_rep Σ m -> shadow_rep (lay Σ) m ->
  vis_rep (lay Σ) (rtA_allow Σ) m -> ART_A Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h01mh12Σp;1p;2p;3p;4g004Hj11Tg004mj1DTg005Kj1;Tg01K<j1ETg0147j1CTg015Wj12Tg0175j2<Tg018Xj2:Tg01:9j27Tg01;[j26Tg01==j25Tg01>]j28Tg01@>j19Tg01A\j3BTg01C<j2ATg01D[j2@Tg01F:j2=Tg01G]j1>Tg01IAj3?Tg00JRj20Tg012:j44Tg01K^j2FTf6R0f5R1f4R2f3R3f2R4f1R5f0R6C4C4p=3g01M<g00=`#1#1#1R7#1#1#1#D#;%D7#;#E[%C5%24/<51:34172316121501f7R7/80f8R8#2%98;B7f9R9/A8f:R:/@9f;R;#2/=:f<R<#2%><;?;f=R=#C%2=R>/<<R?1:=<R@17=<RA16=<RB15=<RC18=<RD%9==B><RE1A=<RF1@=<RG1=><RH%>==?><R>'0RI'0RJ'0RK'0RL'0RM'0RN'0RO'0RP'0RQ'0P;P?PQP:P@PPP9PAPOP8PBPNP7PCPMP0PDPLP1PEPKP2PFPJP3PGPIP4PHP>P5P6C4F3F3F3F3F31F=<eUUUUUUUUUUUUW0W1o"). Qed.

Lemma ART_charge : forall Σ m k, ART_A Σ m -> 0 <= k <= credit Σ -> ART_A (chargeΣ Σ k) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h01Hh12HAh22Hkh34RESTh41Wh51kh61mh72Σp;1p;2p;3p;4g004Hj11Tg004mj1FTg005Kj1DTg01K<j1HTg01K^j2CTg00RZj2GTg01N]j1KTg00JRR0j20Tg0147j17Tg015Wj16Tg0175j23Tg018Xj28Tg01:9j29Tg01;[j2BTg01==j2?Tg01>]j2<Tg01@>j1;Tg01A\j3=Tg01C<j2>Tg01D[j2:Tg01F:j2@Tg01G]j15Tg01IAj34Tg01P>j2ETg01Qaj4JTg012:j4ITf2R1f1R2f0R3'0'0p=Af4R4f3R51023,01'0'0p=2g01M<g00=`#1#1#1R6#1#1#1#F#D%F6#D#H[g00LD1C12g00I;/G2%K5,G2'0P21C45P0f5R0#7%60R5/34180419041B041?041<04%;0==541>041:041@54%50=4543AD2D2f6/E4/C0P3f7R4#7f8R5#6R1/34185419541B541?541<54%;5==141>541:541@14%55=4143AD2D2f9R1/E4R6#7%66R7/35186519651B651?651<65%;6==751>651:651@75%56=4753AD2D2P1P4P2P0CJP3CIW3W4P2P3O2n2001000000120000000b0W2W1W5W6W7o"). Qed.

Lemma ARTM_charge : forall Σ mo k, ARTM_A Σ mo -> ARTM_A (chargeΣ Σ k) mo.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h01Hh11kh22moh32Σp;2g01SHj20Tg01M<g01Tgg00LDf2f1'0f0W0W1W2W3o"). Qed.

Lemma shad_le_mono : forall x y, x <= y -> shad x <= shad y.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h07__arithh14__ffh28__varmaph35__with44__x1h54__x2h61mh71nh81ph91Hh:2H0h;1xh<1yp;2p;3p;1p;4p;8p;5p;7g00RZj20Tg00bnj21Tg01U]j3=Tg004Hj12Tg00U2j1LTg01VDj25Tg007cj1>Tg006Nj1<Tg00dIj1;Tg00\2j1:Tg00\Pj19Tg00];j26Tg00_Gj43Tg00`2j2KTg008Cj2JTg00`Tj2HTg007Ij3GTg00a@j3CTg00a_j4?Tg00GGj2@Tg00[Tj2ATg00dgj4BTg00]^j24Tg00^ej1DTg00i<j8ETg01Vaj5FTg010Dj17Tg00h4j7ITf1R0g00jeR1g00kDR2P2g00kdR3f0R4g00lDFIp=8g00LDR51004g00JRf2R6/00f3R7/101160'0[R811641104'01076R9[f4R:/161176'0\9A=604P0n2001000000120000000X85X65X75P8^85^65^75P4g00=`R8#2R9#2#2#LR;,57156;g01WFP7P6P;g00nJR<#>R=%<<R<%;5R>%:5R?%95R@P5g00I;RA,65g00o]165;C3'81K@3RBP4P6g00>ERCg00>eRD'J1H46=GCDdAC5A0C?RDb1b2b31@A;P4b0P=P<P51A56P0P>CBP?P@P1P2P2P3P51458g00j>1459C3,8@R@%D2P@GEPBPDb1b2b3X45X5510401006[^45^55P4P7P:P6O3b0DFO4b:%76%70'0eW9X<5W;o"). Qed.

Lemma stk_sub : forall (m : mem) lo hi lo' hi', stk bsegs m lo hi -> lo <= lo' -> hi' <= hi -> stk bsegs m lo' hi'.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h06__sat4h14__x1h24__x2h31ah41bh52Hah67__arithh74__ffh86__sat3h98__varmaph:5__with;2H0h<4__x3h=4__x4h>4__x5h?1Hh@2H1hA2H2hB2HbhC2HxhD2hihE3hi'hF2lohG3lo'hH1mp;1p;4p;2p;3p;7p;8g004Hj18Tg004mj1RTg005Kj1KTg01K<j1VTg01Xbj4FTg00U2j1LTg00Unj2ZTg00GGj24Tg01Z?j1ITg01[Yj3?Tg00^ej1GTg007Ij31Tg011aj1>Tg01\Vj3<Tg01^1j2_Tg01^Sj2;Tg00JRR0j25Tg00RZj20Tg00Ygj2\Tg00ZOj3[Tg00[3j2YTg008Cj2JTg01^mj1ATg01_Lj2:Tg01`5j39Tg01`^j2DTg007cj1XTg008]j3CTg006Nj1WTg00[Tj2BTg00dIj1UTg00dgj4@Tg00\2j1TTg00\Pj1STg00]^j2=Tg00];j2HTg00`2j2dTg00`Tj2cTg00a@j3bTg00a_j4aTg00eEj1PTg01aJj3`Tg00_Gj4ETg012:j4NTg00h4j7QTg00i<j8^Tg00^Aj7]Tg00I;R1f0R2'0p=7f2R3f1R4'0/52p=3P3g00jeR5g00kDR6P6g00kdR7g00LDR8P4g00j>P2CEg00lDR9FQp=2f3R:P5P6P6P7P3P4P2G^p=6P4P5P6P6P7P2P9FQp=OP3P5P6P6P7P4P2F]p=Mg00=`R5#8R9#8R;#8R<#8#8#8R=#RR>#K%R<#KR<#VR?[g01amR@f4RAP:P3CFP0%7A%L9RB%L=R='ZRCf5RD142A732f7RE%I4RF5?@%G<RG51?#>f8RH%I3RI5<@1_<2RJ51?X4<,;<'5[^3853:10D:RK10:DP@PHPDPACF[[P2f6RL#7142E93H2f:RM=?@F=1?G#>f;RN=<@I=1?JX4<,;<'5[^3893LCP010ECf9R0142H732A?@NF=1?G#>f<RO=<@I=1?JX4<,;<'5[^38100E10E0P@POP0PHCF[[P2100C142N93O2f>=?@F=1?G#>f?R0=<@I=1?JX4<,;<'5[^3810OM10MO%7O10NCRMf=142O732ROfARH=?@F=1?G#>fBRG=<@I=1?JX4<,;<'5[^38R<'51\B=RJ141BR?%7=141C[RI[R@%7BRFg00mHRPA[B=4UW5R=%7C\P^5FRFP4g00md1Y1B'JP?eO1R?PIg00nJRPg01cMRQ#ARR#ARS,:8RT1:8R1:8QRQ598RR598g01clRU'D%XPRV3CRW%WPRXP81B83RYP4%U8RZC@%T8R[%S8R\1=89R]1=85R^52\%G6R6P\1H81R_=2\]P6A2\_^C6C61d\7R7P2P3g00>ER_g00>eR`'J1c23=1_`dAb814CaR1b7b9b:X18X281042%73R`P`[[^18^28P2PGf@PDPNO4b6b0b8b0PMP<PJP@P=PFP?PIPWPXP8PZP4PYC@P[P\%P5,=8R592\^P6P\1H8B=`8>R>92\5P6A2\^>C6C6P7P1b7b9b:X18X281024103CRCPC[[^18^28P2PHP0PAPEO4b6b0b8b0PAP4PJP@P=PFP?PI%ASRS,:8A98TQ598/DU%AS,:8=98R/DU=CPV5CPPXP8P81B8AP3PZC@P4P81B8DP:PZC@C@P[P\1=8;R;=2\]P8P]g00o]R[%P9,=8R9CE,O\5M\P6P\A2\95P6P\A2\^;P6A2\^]P8P]P[P5CE,O\5M\C6C6C6P7P1b7b9b:X18X28X<8X=8X>8144A93:4103D14AD93:A[\K[^18^28^<8^=8^>8P2PHPGfCPDfDPAPLPEO8b6b0b8b0O2XCOX38CNCNWBW5W?WAP4P2O2n2001000000121000000W;W@P4P2O2n2001000000121000000W;XE8XG8XD8XF8WHo"). Qed.

Lemma shw_user : forall SB c r m, 1 <= c <= 31 -> reg_wf c r -> shw_rep SB c m ->
  stk bsegs m (shad (rb SB c)) (shad (rb SB c + r_muser r)) /\ stk bsegs m (shad (rb SB c)) (shad (rb SB c + r_muser r + 2 ^ 16)).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h06__sat3h14__x1h24__x2h34__x3h47__arithh54__ffh66__sat2h78__varmaph85__with91Hh:2Hah;2HWh<2Hch=2M0h>2M1h?2SBh@1UhA2_HhB1chC1mhD1rp;1p;2p;3p;4p;8p;7g004Hj17Tg004mj1@Tg005Kj1BTg01K<j1NTg00U2j18Tg00RZj22Tg00eEj1:Tg00JRR0j2<Tg01dXj2XTg01f9j3UTg01gYj25Tg010Dj11Tg00bnj20Tg01i9j2JTg00Unj2GTg01jYj13Tg01l;j4\Tg00Ygj2[Tg00GGj2CTg00ZOj3ZTg00[3j2YTg008Cj2ATg007cj1WTg006Nj1VTg00[Tj2?Tg00\2j1TTg00\Pj1QTg00]^j2>Tg00`2j2MTg00`Tj2LTg007Ij3OTg00a@j3PTg00a_j4KTg00dgj4RTg00];j2STg01aJj3bTg00ejj3=Tg00^ej1aTg01mbj3HTg01oGj8DTg012:j4`Tg01Xbj4FTg00_Gj4_Tg00h4j7^Tg00i<j8]Tg01amR1f2R2f1R3f0R4#1CFp=4g00I;R5/24p=6P1P2P3P4CFp=Eg00LDR1P3g00j>P4C_p=9P3g00jeR6g00kDR7P7g00kdR8P4g00lDF^p=;f3R9P6P7P7P8P2P3P4G]p=Ig020gg00=`R6#7R:#7#7R;#7R<#7R=#7#@#B%@;#B#N[%86/22%:6R;#:#:#:#8,22'<1X92f5R>f4R?;U2P0f6R@/5>RA#1g022IRB,0A5491J@>#1%8:RC%8='GR=,0A549f7RA/5@RD#1RE%3>,0DRD54?%8<RF,GCRG,0D94?E'<P4f8RE/5ARA#110AB54>f9RA/JE#115AE/0=54@PAPEP@P>C\%3ERE#610EG/2B'<P0%3AR0#6100G/2Bf<R0f;RE'5R>#1R=f:#3,0>R>54A10>G94A='<P4%3E#6%30/0G/2Bf?f>'5RE#1R=f=#3,0ERA#1R>5E010AGRD#1RH9E0=P0P=10EBRE#1RIP=P>P@1[CFR>1C5CRJ%6F1C5G[RK[RL%6CRMg00mHRNAZCF3UW:RF%6G\N^:MRMP3g00md1Y5C'APJeO1RJPKg00nJRN#WRO%VNRN1?13%T1RP%Q1RQ1>16R6/96';1MQ8R8P4P2g00>ERRg00>eRS'A1L42=ORSdAP153CKR5b5b7b8X111244^11P4fCfB'5RS#1O1b4b0b6b0RRP>PLPFPMPJPKPOPNP11?12P31?19CRRTPPPQ1>1:R:1S1C%@<5b1R<5=11>1;R;'9,;QRC%a7R7A=16:R:A=16;R;'9,;QCIP8P5b5b7b8X11X21X31103G/22R61032R21039R9'2[^11^21^31P4PBfA#3PSP?O4R?b4b0b6b09HAEGDP0P=PIP=PHP@PRP>PLPFPMPJPKPOPNPTPPPQPCP7A=1:</9;,;QCIP8P5b5b7b8X11X21X31102G/29\6^11^21^31P?b4b0b6b09HDEGDC`W>W=P3P4O2n2001000000121000000b9WAW@P3P4O2n2001000000121000000W9W;W<WCWDXB1X?1o"). Qed.

