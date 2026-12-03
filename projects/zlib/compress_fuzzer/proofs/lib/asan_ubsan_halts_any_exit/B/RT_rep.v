(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (ARTM_A's reserved clause now admits a tail of at most two regions kept apart from every tracked mapping; new lemmas artm_rf_apart, artm_res_free_in_maps, artm_res_cons and artm_res_incl for it); internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/RT_rep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 123 of its 289 lines of code are new or changed and 128 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require BackingAlgebra.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require NodesA_madv.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow R_sizeclass.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface R_cache_defs R_prim_defs R_thread R_m2s R_poison R_leaves R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc RT_state TopA_iodefs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_rep () := "C46Stdlib5Lists4List2hdI47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5batchK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6rt_sig01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C46Stdlib5Lists4List6filterI47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes4list01K47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4vposC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes8list_indC4ELinuxProcessSemantics?LinuxProcessSem5State:map_removeC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes4negbK47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4bool02C47Corelib4Init9Datatypes3sndC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltC47Corelib4Init5Logic5proj2K47Corelib7Numbers7BinNums1Z01C46Stdlib5Lists4List2InC46Stdlib5Lists4List=Forall_forallI47Corelib4Init5Logic3and00C46Stdlib5Lists4List9filter_InI46Stdlib5Lists4List6Exists00C46Stdlib5Lists4List7existsbI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS>BackingAlgebra7coveredC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS>BackingAlgebra5in_ivC47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6ltb_geC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z4of_NC56Stdlib6ZArith6BinInt1Z3powC46Stdlib9micromega;ZifyClasses6eq_iffC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3addC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z6leb_leK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03C47Corelib4Init5Logic6eq_indC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1N00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow4shadC47Corelib4Init5Logic3notK47Corelib4Init5Logic3and01K46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z7add_0_rI47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5rt_wfC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state3layc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep:consts_repc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep8prim_repc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep9cache_repc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep9chunk_repc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep7sec_repc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep8quar_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state3depc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep7dep_repc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep6fs_repc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep6ia_repc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep:shadow_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state9rtA_allowc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep7vis_repC47Corelib4Init5Logic5proj1I47Corelib4Init9Datatypes6option00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep5ART_AI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4rtsA00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state6creditC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state8chargeΣC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state<rt_wf_chargeC56Stdlib6ZArith6BinInt1Z=add_le_mono_rC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z;div_le_monoC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3SHBC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3mrdK47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2ex00K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsK47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state6reg_wfc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep7shw_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B;R_prim_defs2rbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B;R_prim_defs2faC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7r_muserC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state<reg_wf_muserc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep<shad_le_monoc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep7stk_subI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5regst00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7USERWIN".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition cpw (c i : Z) : word := Z_to_bv 64 ((i * ClassSize c) / 16).

Definition icells_rep (L : layoutA) (m : mem) : Prop :=
  rw_cells bsegs m (l_T L + 0xc60) [C1 (Z_to_bv 8 0)]
  /\ ro_cells bsegs m 0x158edd [C1 (Z_to_bv 8 0)] /\ ro_cells bsegs m 0x158ee4 [C1 (Z_to_bv 8 1)]
  /\ ro_cells bsegs m 0xbe3e8 [C8 (Z_to_bv 64 0xc4ab8)] /\ ro_cells bsegs m 0xbe418 [C8 (Z_to_bv 64 0xc0258)]
  /\ ro_cells bsegs m 0xc0258 [C8 (Z_to_bv 64 0xb74fc)] /\ ro_cells bsegs m 0xc4ad5 [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m 0xc7fbc [C4 (Z_to_bv 64 30)] /\ ro_cells bsegs m 0x158e0a [C1 (Z_to_bv 8 1)]

  /\ ro_cells bsegs m 0xbf068 [C8 (Z_to_bv 64 0xbe120)] /\ ro_cells bsegs m 0xbf080 [C8 (Z_to_bv 64 0x61a2d8)]

  /\ ro_cells bsegs m 0xbef58 [C8 (Z_to_bv 64 0xc7f99)] /\ ro_cells bsegs m 0xc7f99 [C1 (Z_to_bv 8 1)]
  /\ ro_cells bsegs m 0xc0260 [C8 (Z_to_bv 64 0xb7900)] /\ ro_cells bsegs m 0xc0120 [C8 (Z_to_bv 64 0xb7400)]
  /\ ro_cells bsegs m 0xc0208 [C8 (Z_to_bv 64 0xb7d88)] /\ ro_cells bsegs m 0xc00f8 [C8 (Z_to_bv 64 0xb7b4c)]
  /\ ro_cells bsegs m 0x158ee3 [C1 (Z_to_bv 8 1)]

  /\ rw_cells bsegs m 0xc4a78 [C8 (Z_to_bv 64 (2 ^ 40))] /\ rw_cells bsegs m 0xc4a80 [C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 2048)]
  /\ rw_cells bsegs m 0x149522 [C1 (Z_to_bv 8 0)] /\ rw_cells bsegs m 0x158e0a [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m 0xbe3e8 [C8 (Z_to_bv 64 0xc4ab8)] /\ rw_cells bsegs m (0xc4ab8 + 44) [C4 (Z_to_bv 64 4096)]
  /\ rw_cells bsegs m (0xc4ab8 + 52) [C4 (Z_to_bv 64 190)] /\ rw_cells bsegs m (0xc4ab8 + 85) [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m (0x5fa298 + 16) [C4 (Z_to_bv 64 0)] /\ rw_cells bsegs m 0xbf048 [C8 (Z_to_bv 64 16)]
  /\ rw_cells bsegs m 0x158d80 [C8 (Z_to_bv 64 0)] /\ rw_cells bsegs m 0xc6b1c [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m (l_TCX L + 8) [C4 (Z_to_bv 64 0)]
  /\ stk bsegs m (l_T L + 2768) (l_T L + 3168)

  /\ rw_cells bsegs m (l_T L) [C8 (Z_to_bv 64 (l_TCX L))]

  /\ rw_cells bsegs m (g_MFHooks + 8) [C8 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m i_q_max [C8 (Z_to_bv 64 0x10000000); C8 (Z_to_bv 64 0xE666661); C8 (Z_to_bv 64 0x100000)]
  /\ rw_cells bsegs m (g_asan_flags + 48) [C4 (Z_to_bv 64 0)]

  /\ rw_cells bsegs m 0xbe430 [C8 (Z_to_bv 64 1)] /\ rw_cells bsegs m 0x158ec3 [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m 0x158edc [C1 (Z_to_bv 8 1)] /\ rw_cells bsegs m 0xbf080 [C8 (Z_to_bv 64 0x61a2d8)]
  /\ rw_cells bsegs m 0x61a558 [C8 (Z_to_bv 64 4096)]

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
  [(0xbe060, 0xbe100); (0xbe120, 0xbe170); (0xbe1a0, 0xbe1c0); (0xbe1e0, 0xbe200); (0xbe220, 0xbe240); (0xc2970, 0xc3c58); (0x5e9910, 0x5f9910); (0x5f9910, 0x5f9948); (0x5f9960, 0x5f9968); (0x5f9980, 0x5fa240); (0x5fa248, 0x5fa290); (0x5fa2b0, 0x5fa2b8); (0x5fa2c8, 0x61a558); (0x61a560, 0x61b640); (0x61b648, 0x61bb78)].

Definition CS_ACC : list (Z * Z) :=
  [(0xbe060, 0xbe100); (0xbe120, 0xbe170); (0xbe1a0, 0xbe1c0); (0xbe1e0, 0xbe200); (0xbe220, 0xbe240); (0xc2970, 0xc2cb0); (0xc3bf0, 0xc3c58); (0x5e9910, 0x5f9910); (0x5f9910, 0x5f9948); (0x5f9960, 0x5f9968); (0x5f9980, 0x5fa240); (0x5fa248, 0x5fa290); (0x5fa2b0, 0x5fa2b8); (0x5fa2c8, 0x61a558); (0x61a560, 0x61b640); (0x61b648, 0x61bb78);

   (0x21000, 0x21016); (0x21040, 0x21055); (0x21080, 0x210a4); (0x210e0, 0x210e4); (0x20fcb, 0x21000); (0x210e0, 0x210e4); (0x21160, 0x21170); (0x21180, 0x2118b); (0x211a0, 0x211a1); (0x211c0, 0x211cb); (0x211e0, 0x211ed); (0x21200, 0x2120b); (0x21220, 0x21234); (0x21260, 0x2126d); (0x21280, 0x21295); (0x21300, 0x21700); (0x21800, 0x22800); (0x22c40, 0x22e40); (0x22ec0, 0x22fc0); (0x23000, 0x23480); (0x235a0, 0x23618); (0x23640, 0x236b4); (0x236e0, 0x23758); (0x23780, 0x237cc); (0x23800, 0x23813); (0x23840, 0x238b4); (0x238e0, 0x23958); (0x239c0, 0x239c4); (0x23aa0, 0x23ac6); (0x23b00, 0x23b17); (0x23b40, 0x23b5b); (0x23b80, 0x23b94); (0x23bc0, 0x23bd9); (0x23c00, 0x23c14); (0x23c40, 0x23c53); (0x23c80, 0x23c9d); (0x23cc0, 0x23ce4); (0x23d20, 0x23d39); (0x23d60, 0x23d7a); (0x23da0, 0x23dc5); (0x23e00, 0x23e1c); (0x23e40, 0x23e56); (0x23e80, 0x23e9c); (0x23ec0, 0x23ed6); (0x23f00, 0x23f1e); (0x23f40, 0x23f55); (0x23f80, 0x23f97); (0x24180, 0x24980); (0x24b80, 0x24c00); (0x24000, 0x2403e); (0x24060, 0x2409e); (0x240c0, 0x24100); (0x24120, 0x24160); (0x24c60, 0x24c7e); (0x24ca0, 0x24cb6); (0x24ce0, 0x24cfc);

   (0x10b74, 0x10b7e); (0x14885, 0x14889); (0x1590e, 0x1591f); (0x15900, 0x15980); (0x197bc, 0x197dd); (0x1d880, 0x1d895); (0x1d895, 0x1d8ac); (0x1fa00, 0x1fa80); (0x2081b, 0x20822); (0x26200, 0x26210); (0x5e9900, 0x5e9910); (0xbe2e8, 0xbe2f0)].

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
  { unfold bsegs, Tgt_compress_fuzzer_both.M.loaded_segments, Tgt_compress_fuzzer_both.Tgt_compress_fuzzer_both_loaded_segments.
    cbn [find_segment].
    unfold Tgt_compress_fuzzer_both.Tgt_compress_fuzzer_both_segment_000, Tgt_compress_fuzzer_both.Tgt_compress_fuzzer_both_segment_001,
      Tgt_compress_fuzzer_both.Tgt_compress_fuzzer_both_segment_002, Tgt_compress_fuzzer_both.Tgt_compress_fuzzer_both_segment_003.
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
  (* the launch reserves the vDSO / vvar pair beside
     the image (State.init_reserved), so the reserved ledger is the image's ranges followed by a tail rx: at most 2
     ranges, at most 81920 bytes, each nonempty, page-aligned, above the image and a page above the shadow's high
     end (KHI = 0x10007fff8000), below 2 ^ 47; and it holds the vDSO pair. This is am_reserved
     (the core's cs_ok co_res + co_vdso) with APS.resx_entry_ok unfolded at this image's table. *)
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

(* three facts about ARTM_A's reserved conjunct, for the proofs that keep or use it.
   (1) It speaks of the reserved list, the kernel build, vdso_top (= page_round_down_Z (mmap_top h): the mmap base
       and the initial sp) and the map list: a step that keeps the first four keeps it, once its new maps are apart
       from the reserved ranges. *)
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
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "p'0h02Evh11bi001bh21ph31lh42Ebh52IHh61ah71ep;1p;2p;3p;6p;5p-1R0p10000p4p710p8P0p1000Gp4p710p8P0g000hR1p4p710p8P0P1p4p7210p8p1001Ep4p70p1002\p4p710p8g0046j17Tg004[j1BTg0059j1=Tg005\j2<Tg006<j1ATP1j35Tg006\j31Tg0077j30Tg007Qj1;Tg0081j29Tg008Kj34Tg008kR1j18Tg00:Aj66Tg00:_j5@Tg00;Aj2:Tg00<:j3>Tg00<gj1?Tf2R0f1R2f0R33>#?p=3A1213p=2g00=E#7#7#7#7#7#7#BR1#=R4/<4R5#AR6P5A5443R7=310X25R8=153,251253R99158506X36A3172X25%;5,25515,96f3R89317X25R:=153,25A15:9506A5440=318g00=jR:19:3R9A5448f4R;531=0:3P:f5R<9544f6R=531=0:3P:P6P2f8R>9317X25R?=15<R@945=P@n0100000020000,25P:P6%8=R@125<RA945=PAn0100000020000915?506]4P2A544;=31<R?g00>JRA50:%8<R<P:P9A0:@3R@P:%8>RB=0:3RCf9RDf;9317X25RE=15>RF545,25P:P6P2125>RG945DPGn0100000020000915ERH506]0P2f7RI#8RJ=0:ARKP:PAP:P6%8D125FRF945DRLPFn0100000020000P:P6P3A15EGRG945DREPGn0100000020000RM506X1:P:PAP:P6P3PLPFn0100000020000RL=06EX1:P6f:9317X25RA125IRN515ROA45D3=06EX36A45>O,96A15AIRI,25REP=E6PBP3E6A544>=31DRDP8E6A45>I,25RIA45>N915ARA506eW0g00>jRN90:JRJP:PNA06LGX1:P6POA063GX36196OPEP=E6R=PBP3E6A06IOeW0n0110001020101P3O1b0b1W4A0:?NP<P:P9P@P:A06FH^0CP2P:PNA06FMX1:P=PDP8E6A06EAeX0KP=A06EOeX0Jn0110001020101P3O1b0b1W4n0110001020101P3O1b4b1A317;X25R;A4502R0515,251250915;506eW5X36X75P2D@1:23,251252/:3506eX64W3o"). Qed.

Lemma filter_cons_pos : forall (e : word * word) (l : list (word * word)), 0 < bv_unsigned (snd e) -> List.filter vpos (e :: l) = e :: List.filter vpos l.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h01eh11Hh21bh31lp;1p;2p;3p;4p;6g0046j10Tg004[j1@Tg0059j19Tg005\j28Tg006<j1?Tg00?Jj35Tg00?gj24Tg00@Qj27Tg00@mj26Tg006\j32Tg008Kj33Tg0077j31Tg0081j2:Tg00AJj2>Tg00Ajj4=Tg00:Aj6<Tg008kR0j1;Tg00=E#0#0#0#0#0#0#@R1#9R2/82R3%?3R4g00BER5f1R69522,41'7g00=jR7g00>JR8P7P4f0R9f3R:A5229,41,65X03R;f2R<523R=533R>P=n0100000020000=14>X27A23;6933<,:4A522<,41R;,65R>A17>8A522:,41R1,75[175;1651=178[1>5;P9C=E<P7P4%;<A2306R7933<R9P7n0100000020000=149eA33<69230=149eW1W3W0o"). Qed.

Lemma filter_vpos_pos : forall (l : list (word * word)), Forall (fun e => 0 < bv_unsigned (snd e)) (List.filter vpos l).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h01lh11Ah22Heh31xh41Hh51Ph61eh71fh81mh91nh:2_Hp;1p;2p;3p;4g0046j12Tg004[j1BTg0059j1>Tg005\j2<Tg006<j1:Tg000Gj39Tg00Bcj30Tg00C:j3=Tg00?Jj37Tg00?gj26Tg00@Qj23Tg006\j34Tg00C\R0j25Tg00D7j4ATg008kR1j18Tg00@mj2;Tg00AJj2@Tg0077j3?Tg00=jR2f0R3g00>J3?p=1g00=E#2#2#2#2#2#2#BR4#>R5/<5R6#:g00DUp4p710R7p-0\3R8f1R9#:R:P0f2R;?993f3R<f4R=?03;P=P9O1[]3R>[A0<39P<P9O1[^3;A9<;9[R?A9=<;\>A=;93P3n2001000000120000000W0W5W1P?^0:^58^17P3P6g00BER7A7553,64'3X66A4619A461;9063g00E2p4p710R8P2\3R2%:;R:P0A4<;390<9A0=;9P<P;O1#1'5[R?A0<93P;P9O1#1'5A4=<990=;R>[f5R@?0<;P=P<O1#1'5\>P<P;P9P3CAP9n2001000000120000000W0X39W7W1P?^0:^39^72^18P3P6P1P;P=P9O5A06;=%8;#1'5P0A06<@%8<#1A755=,64,37P3f7906@f6#8#1g00ENR@P01;93#113;9[R013931;;9#1R=[13<;\=1@93P9n2001000000120000000X8@W9P0^8@^9@P3P7f89755,64R4P9O31374P3b2b4W2W:P9P3O2n2001000000120000000b2b4W2X66O4b4W0o"). Qed.

Lemma covered_filter_vpos : forall (l : list (word * word)) (z : Z), BackingAlgebra.covered (List.filter vpos l) z = BackingAlgebra.covered l z.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "p'0h02E2h11ch21bi001bh32E1h42Evh51mh61nh71xh81Hh94__p1h:4__x1h;1lh<1yh=2Hah>7__arithh?4__ffh@6__sat1hA8__varmaphB5__withC4__x2hD1zhE2HrhF3Hr0hG2IHhH6__sat0hI1ep&0p;1p;2p;3p;6p;4p;<p;7p;5p;Bp;8g0046j1ATg004[k100Tg0059j1hTg005\j2`Tg006<j1WTg006\j3HTg00Elj21Tg007Qj1PTg0081j22Tg008kR0j1GTg008Kj3CTg00GLj2BTg00E2j37Tg00Hjj2FTg00:Aj6STg00@mj24Tg00IGj28Tg00Icj2jTg00?Jj3@Tg00?gj2<Tg00JCj2eTg00K6j1cTg00@QR1j23Tg00C\R2j2ITg00K_j1RTg00L=R3j1QTg00L[R4j2KTg0077j3:Tg00M8j3_Tg00M^j1^Tg00N<j4]Tg00N_l<ZTg00ODj6YTg00Omj4XTg00PTj2~Tg00Q<j3}Tg00Q`j2|Tg00RAj2UTg00R_j1{Tg00S=j1zTg00Shj2uTg00TKj2OTg00Tnj7qTg00URj1pTg00V4j4NTg00V_j2oTg00WAj2nTg00Wmj3lTg00XLj4kTg00Y>j26Tg00Y[j2MTg00Z8j2>Tg00ZVj2iTg00AJj2mTg00[6j1gTg00[Tj4VTg00\2j1fTg00\Wj3rTg00]:j6sTg00:_j5dTg00]Vl<vTg00^;lBwTg00^aj7bTg00_Ej6xTg00_ij8yTg000hj3aTg00=jR5f1R6f0R73:p=0g00>JR89:57p=9g00>jR99:57p=Dg00BER:/87p==g00`MR;g00ENR<P<P<P3P3f5R3f4R=f3R>f2R?P6P7M<vp=\P<P<P<P<P<P<P4P7P6P?P4P>P=P3f6R4f7R@f8RAf9RBMBwp=[P<P6g00`kP7CNp=LP6g00aRRCg00b1RDPDg00bQREP7g00c1Fbp=EP6PCPDPDPEP7Exp=TP>PCPDPDPEP?P6P7Gyp=JAa?67,<>p=51>?6/F79:5>p=;1M7:p=?1F679:5?p=tg00=ERF#ARG#ARH#A#A#A#ARI$00RJ#hRK/`KRL#WRMPLAHL07RN/161176'0X;M%PL/17,2511N?117?'0%G?P51257RN%G>/07P5%G3/07P5PMP6AHL03RO9CL4POn0100000020000/1@ACL43/1@'0]4P6%G=RO#9P51B7@X1LRP=7L=RQ1B4@RR/F71B7AX1L=7L3,FRRR'0X251B34/FQ,25AHL0=RS97LPRTP>ESACL3SRU97LPACL3=R397LPRP'0e11U41134R3'0eW4%DOP5PQ107RX25P21467RR#D186?RQ[RO187614?6RU#DRV[18?>\V1j67P6n2001000000120000000X<<X7<PO^<<^7<P7P:A@KK4,<JROP6O318O:A@KK@RO,eJ1<JORO#=%cJ,3O'IA@KKA,<JRO#=RV%RGRG%QJRW'KRX,3ORY'I%RIRI,KGRZ,3O,IVR[PVPYPVP7X7<RYPIO1R\,KGR],3Op-0R^/2VA:^VVe9_VVP<P<P1PYP11367R1#^X<<X7<POPO12<OPXP]PYPYPYP<P<g00cQ1K67C],2<X5<X6<PGPG12<GPWP\PYPY%Q7,2<X7;PJPI12<IE\M:[M<ZEYP7CXP[1~GI13:GR[%=I13:Z[R;[%=GRYg00d5R\A}GI6UW=%=Z\\^=YP6g00dQ1|:G'2P[eO1P;g00e7R;#PR[%W;R;1U<6RG%{<RY%z<R\P\PCPDPDPE1u<:RC1O<FRI'L,E\1T\>Fq%pDRDP\1LIC,E\PDP<PCg00ecPICN,E\CJCJ1o\EREP7P?12581n7?#9dAl<:6CkRIb?bAbBX:<X9^%=7/I6186:A:<:?[[^:<^9^P7f=RW9@KK,<JR]/3ZP]P=P4O4b>b@bHb@bFA:<:OP<P:PJPKPKP7C5R:f<RO'6A@KK7,<J,M:R],4O'>X1L=7LBRZPJPKPKf:RXC5RVf;R_'6R`1MV7,4_PZC;XD<PJPKPKPBC5/6XP5PN10`7P5PJPKPKPOC5R`/6W/07f?RZ,6:14Z]'>X1L=7LORVP6f>RaPJPKPKPWC5#?'4RbPVC;]3P6PJPKPKP_C5/6ORO#9%?`,4WRWP5PN10b7RbP5f@R`PJPKPKPZC5#?'4/07R_fBRV,6:14V]'>X1L=7LZRcP8P6PcC;]0P6PJPKPKPaC5#?,4ZRZ#9RdP21667#918?6[Re186716?6#9Rf[18>?\f1i67P6n2001000000120000000X5<X6<Pe^5<^6<P7PJPKPKP`C5R`fAReP=O318`eP2%9R13?6[RR%9URU\113>?\U1m67P6n2001000000120000000X5<X6<PR^5<^6<P7fCRRPJPKPKPVC5#?RVP>O313RVP[P;P<P<1U<?P?%g<CVP?PGCVPYP\P<1O<HRHg00fJ%fF,O<RF=r<CCN,E\PDP\1LFH,E\PD1T\=CJCJPEPIb?bAbBX:<XC<X9^%?7,36P=\Q[^:<^C<^9^P7fFR^,6:14^]'>X1L=7LR#9fEPJPKPKfDC5P6P>O5b>b0b8b3b816:e14e]'>X1L=7LaRaP8P8PaC;eW0%DZRZ125aRePaP8P9PaC;eW0n0110001020101P7O1b0b2W3%DOPWP5PNPbP5PcP9P6PcC;^0_P6PePaP9P8PaC;eX0dPePaP9P9PaC;eX0Zn0110001020101P7O1b0b2W3n0110001020101P7O1b3b2A@KKB,<JP7Esb81B7XX1L=7L@R@1BAB;t@ebEb4b8PTP>ES10TPe11S4/03eW4n0110000020101P7O1b4b2ACL?6R?9HL0/1>11?>'0eWGX;MXILP6DdXD<W;o"). Qed.

Lemma vis_premise_filter : forall (l : list (word * word)) (x : Z),
  (forall e, In e (List.filter vpos l) -> ~ (shad (bv_unsigned (fst e)) <= x < shad (bv_unsigned (fst e) + bv_unsigned (snd e)))) ->
  forall e, In e l -> ~ (shad (bv_unsigned (fst e)) <= x < shad (bv_unsigned (fst e) + bv_unsigned (snd e))).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "p'0h01xh12Evh24__x1h31yh42H0h52Hah67__arithh74__ffh84__p1h96__sat1h:8__varmaph;5__with<4__x2h=1eh>1zh?1Hh@2HehA2HrhB3Hr0hC6__sat0hD1bi001bhE1lhF1mhG1np;1p;2p;3p;4p;<p;6p;Bp;7p;8g0046j1:Tg004[j1vTg0059j1]Tg005\j2VTg006<j1MTg006\j3DTg00Bcj38Tg000hj3?Tg00?gj22Tg00g1j15Tg00IGj24Tg00?Jj37Tg00Y[j2=Tg00@QR0j20Tg00C\R1j21Tg00hEj1@Tg008kR2j1;Tg0081j23Tg0077j36Tg00D7j4_Tg00h^j4^Tg00Ajj4\Tg00@mj2GTg00Icj2YTg00JCj2XTg00K6j1WTg00K_j1FTg00L=R3j1JTg00L[R4j2>Tg00M8j3UTg00M^j1TTg00N<j4OTg00N_l<NTg00ODj6RTg00Omj4STg00PTj2uTg00Q<j3tTg00Q`j2sTg007Qj1rTg00RAj2KTg00R_j1qTg00S=j1gTg00Shj2fTg00TKj2ITg00_Ej6dTg00URj1cTg00V4j4CTg00V_j2bTg00WAj2eTg00Wmj3aTg00XLj4`Tg00[6j1hTg00[Tj4iTg00i9j6jTg00i]j1kTg00:Aj6lTg00]:j6mTg00]Vl<nTg00^;lB[Tg00^aj7oTg00Tnj7pTg00_ij8ZTg00=jR5f0R6g00>JR736p=Ag00>j9656p=Eg00BER8/46p=9g00`MR9g00ENR:P:P:P3P3f5R3f4R;f3R<f2R=f1R>P6M<np=PP:P:P:P:P:P:P4P6P>P=P4P<P;P3f6R4f7R?f8R@f9RAMB[p=QP:P>g00`kP6CCp=BP>g00aRRBg00b1RCPCg00bQRDP6g00c1Fop=<P=PBPCPCPDP>P6Fpp=HP<PBPCPCPDP=P>P6GZp=Lg00=ERE#:RF#:#:#:#:#:RG#vRH#]RI/VIRJ#MADJ2=98J6A?II>,2HRK#5/4=A7II>,2H,=K#5,0='1#@[^=JA8J6<%;>P51356%;==656P5%;;RK=656A?II3,2HRL#5/4?A7II3,2HRM,=L#5,0?'1#@]1P>%;<RL#AP3P;ADJ2?98J;A8J3@%;3#A'1[A8J;?RN%AKRK'1ADJ2@98J3[PJP2P;P?C_PNPKP<P6C^C\O2W1%ELP11G>6#E14>=[R1146>RL1G=>#ERK[14=<\K1Y>6P>n2001000000120000000X3:X0:P1^3:^0:P6P8PMP>O314M8A7II4RM,XH12HMRM#9%WH,0M'1A7II?,2HR?#9RM%FFR1%JHRK'>RN,0?R2'1%FGRG,>1R3,0?,1MROPMP2PMP6X0:R2PGO1RP,>1RQ,0?p-0RR/3MA6RMMe9UMMP:P:P0P2P010>6R0#TX3:X0:P?P?13:?PNPQP2P2P2P:P:g00cQ1>>6CO,3:XF:XG:P1P113:1PKPPP2P2%J6,3:X09PHPG13:GEPM:QM<NERP6CSPO1u1G1081RO%9G1083[R9[%91R2g00d5RPAt1G>UW5%93\P^52P>g00dQ1s81'3POeO1P9g00e7R9#rRO%M9R91K:>%q:R1%g:R21f:8RP1I:ERE'B,<2P2PBPCPCPDP<Ed5H2%cCR<P21BEP,<2P<P:PPg00ecPECC,<2CLCL1b2DRPP6P=13571e6=#AdAa:8>C`R7b7b:b;X2:X8R%96/1>14>8A6:8=[[^2:^8RP6f<97II,2HRR/03PRP;P4O4b6b9bCb9bBA6:8?P:P8A?IIA,2HRA#5R?f;R4'4R;1=A6#5,04'1#@X>:P:A?II@,2HRA%56,04,1;#@X>:POP9P:1K:=P>%h:CiP1P2PBPCPCPD1I:FRF,BE,<2P:PFg00fJPECC,<25H2EjPPP7b7b:b;X2:X<:11L0g00j>[^2:^<:P6P4P?O2b61=A8%kAElA7II@,2HP6Emb4bAb1b4W1n0110000020101P6O1b1bDW@X=JW?X0:WEo"). Qed.

Section Proj.
Variables (Σ : rtsA) (m : mem).
Hypothesis HA : ART_A Σ m.
Lemma ART_wf : rt_wf Σ.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;1p;2p;3g00j[j1ATg00l2j1@Tg00mGj23Tg00naj22Tg0109j2?Tg011Rj2;Tg012kj2:Tg014Bj24Tg015Zj15Tg016oj36Tg018Fj27Tg019\j28Tg01;2j29Tg01<Lj1>Tg01=gj3=Tg01?>j3<Tg00C\j21Tf2f1f0'1'1p=0p,2ΣR0#A%@0R1p,1mR2'312021?021;021:021402%50=612170218021912%>0==123030303030p,2HA3<o"). Qed.
Lemma ART_consts : consts_rep (lay Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;1p;2p;3g00l2j1BTg00mGj2ATg00naj23Tg0109j22Tg011Rj2@Tg012kj2;Tg014Bj2:Tg015Zj14Tg016oj35Tg018Fj26Tg019\j27Tg01;2j28Tg01<Lj19Tg01=gj3?Tg00C\j20Tg00j[j1<Tg00Ajj3=Tg01?>j3>Tf2f1f0'0'0p=1p,2ΣR0#BR1p,1mR2'AR3130212021@021;021:02%40=512160217021812%90=?12'031313131R2%<01032p,2HA3=3>o"). Qed.
Lemma ART_prim : prim_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g00naj2ATg0109j2@Tg011Rj23Tg012kj22Tg014Bj2?Tg00l2j1;Tg015Zj1:Tg016oj34Tg018Fj25Tg019\j26Tg01;2j27Tg01<Lj18Tg01=gj39Tg00C\j20Tg00mGj2>Tg00j[j1<Tg00Ajj31Tg01?>j3=Tp,2ΣR0p,1mR1'AR21@01130112011?01%;0R3%:0;41150116011731%80=931'0'0'0'0'0'0'0'0R41>31R31024R4%<01034p,2HA31313=o"). Qed.
Lemma ART_cache : cache_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g0109j2ATg011Rj2@Tg012kj23Tg014Bj22Tg00l2j1?Tg015Zj1:Tg016oj39Tg018Fj24Tg019\j25Tg01;2j26Tg01<Lj17Tg01=gj38Tg00C\j20Tg00naj2>Tg00mGj2<Tg00j[j1;Tg00Ajj31Tg01?>j3=Tp,2ΣR0p,1mR1'AR21@0113011201%?0R3%:0;91140115011631%70=831'0'0'0'0'0'0'0R41>01R51024R41<31R31054R4%;01034p,2HA3131313=o"). Qed.
Lemma ART_chunk : chunk_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g011Rj2ATg012kj2@Tg014Bj23Tg00l2j12Tg015Zj1?Tg016oj3:Tg018Fj28Tg019\j24Tg01;2j25Tg01<Lj16Tg01=gj37Tg00C\j20Tg0109j29Tg00naj2>Tg00mGj2<Tg00j[j1;Tg00Ajj31Tg01?>j3=Tp,2ΣR0p,1mR1'AR21@011301%20R3%?0;:1180114011531%60=731'0'0'0'0'0'0R41901R51024R41>01R21054R41<31R31024R4%;01034p,2HA313131313=o"). Qed.
Lemma ART_sec : sec_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g012kj2ATg014Bj2@Tg00l2j13Tg015Zj12Tg016oj3?Tg018Fj2:Tg019\j27Tg01;2j24Tg01<Lj15Tg01=gj36Tg00C\j20Tg011Rj28Tg0109j29Tg00naj2>Tg00mGj2<Tg00j[j1;Tg00Ajj31Tg01?>j3=Tp,2ΣR0p,1mR1'AR21@01%30R3%20;?11:0117011431%50=631'0'0'0'0'0R41801R51024R41901R21054R41>01R51024R41<31R31054R4%;01034p,2HA31313131313=o"). Qed.
Lemma ART_quar : quar_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g014Bj2ATg00l2j1@Tg015Zj13Tg016oj32Tg018Fj2?Tg019\j2:Tg01;2j26Tg01<Lj14Tg01=gj35Tg00C\j20Tg012kj27Tg011Rj28Tg0109j29Tg00naj2>Tg00mGj2<Tg00j[j1;Tg00Ajj31Tg01?>j3=Tp,2ΣR0p,1mR1'AR2%@0R3%30;211?011:011631%40=531'0'0'0'0R41701R51024R41801R21054R41901R51024R41>01R21054R41<31R31024R4%;01034p,2HA3131313131313=o"). Qed.
Lemma ART_dep : dep_rep (lay Σ) (dep Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;1p;3p;2g00l2j1ATg015Zj1@Tg016oj33Tg018Fj22Tg019\j2?Tg01;2j2:Tg01<Lj15Tg01=gj34Tg00C\j20Tg014Bj26Tg012kj27Tg011Rj28Tg0109j29Tg00naj2>Tg00mGj2<Tg00j[j1;Tg00Ajj31Tg01?>j3=Tp,2ΣR0#AR1%@0p,1mR233R312021?021:12%50=412'0'0'0R41602R51034R41702R31054R41802R51034R41902R31054R41>02R51034R41<12R21054R4%;01024p,2HA313131313131313=o"). Qed.
Lemma ART_fs : fs_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g018Fj2ATg019\j2@Tg00l2j13Tg01;2j22Tg01<Lj1?Tg01=gj3:Tg00C\j20Tg015Zj14Tg016oj35Tg014Bj26Tg012kj27Tg011Rj28Tg0109j29Tg00naj2>Tg00mGj2<Tg00j[j1;Tg00Ajj31Tg01?>j3=Tp,2ΣR0p,1mR1'AR21@01%30R3/21%?0=:31'0'0R4%40=531R51024R41601R21054R41701R51024R41801R21054R41901R51024R41>01R21054R41<31R31024R4%;01034p,2HA31313131313131313=o"). Qed.
Lemma ART_ia : ia_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g019\j2BTg00l2j1ATg01;2j24Tg01<Lj13Tg01=gj3@Tg00C\j20Tg018Fj2;Tg015Zj15Tg016oj36Tg014Bj27Tg012kj28Tg011Rj29Tg0109j2:Tg00naj2?Tg00mGj2>Tg00j[j1=Tg00Ajj32Tg01?>j3<Tf4f3f2f1f03232p=1p,2ΣR0p,1mR1'BR2%A0R3/41%30=@31'0R41;01R51024R4%50=631R21054R41701R51024R41801R21054R41901R51024R41:01R21054R41?01R51024R41>31R31054R4%=01034p,2HA32D1D1D1D13<o"). Qed.
Lemma ART_shadow : shadow_rep (lay Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;1p;2p;3g00l2j1BTg01;2j2ATg01<Lj14Tg01=gj33Tg019\j2@Tg00C\j20Tg018Fj2;Tg015Zj15Tg016oj36Tg014Bj27Tg012kj28Tg011Rj29Tg0109j2:Tg00naj2?Tg00mGj2>Tg00j[j1=Tg01?>j3<Tg00Ajj32Tf4f3f2f1f03232p=1p,2ΣR0#BR1p,1mR2'AR3%40=312R41@02R51034R41;02R31054R4%50=612R51034R41702R31054R41802R51034R41902R31054R41:02R51034R41?02R31054R41>12R21034R4%=01024p,2HAD1D1D1D1D13<o"). Qed.
Lemma ART_vis : vis_rep (lay Σ) (rtA_allow Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;1p;2p;3g00l2j1ATg01;2j2@Tg01<Lj14Tg01=gj33Tg019\j2?Tg00C\j20Tg018Fj2;Tg015Zj15Tg016oj36Tg014Bj27Tg012kj28Tg011Rj29Tg0109j2:Tg00naj2>Tg00mGj2=Tg00j[j1<Tg00Ajj32Tf4f3f2f1f03232p=1p,2ΣR0#AR1p,1mR2'@R3%40=312R41?02R51034R41;02R31054R4%50=612R51034R41702R31054R41802R51034R41902R31054R41:02R51034R41>02R31054R41=12R21034R4%<01024p,2HA32D1D1D1D1D1o"). Qed.
End Proj.

Lemma ART_intro : forall Σ m, rt_wf Σ -> consts_rep (lay Σ) m -> prim_rep Σ m -> cache_rep Σ m -> chunk_rep Σ m ->
  sec_rep Σ m -> quar_rep Σ m -> dep_rep (lay Σ) (dep Σ) m -> fs_rep Σ m -> ia_rep Σ m -> shadow_rep (lay Σ) m ->
  vis_rep (lay Σ) (rtA_allow Σ) m -> ART_A Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h01mh12Σp;1p;2p;3p;4g0046j11Tg004[j1DTg0059j1;Tg01?Yj1ETg00j[j1CTg00l2j12Tg00mGj2<Tg00naj2:Tg0109j27Tg011Rj26Tg012kj25Tg014Bj28Tg015Zj19Tg016oj3BTg018Fj2ATg019\j2@Tg01;2j2=Tg01<Lj1>Tg01=gj3?Tg00C\j20Tg00h^j44Tg01@;j2FTf6R0f5R1f4R2f3R3f2R4f1R5f0R6C4C4p=3g01APg00=E#1#1#1R7#1#1#1#D#;%D7#;#E[%C5%24/<51:34172316121501f7R7/80f8R8#2%98;B7f9R9/A8f:R:/@9f;R;#2/=:f<R<#2%><;?;f=R=#C%2=R>/<<R?1:=<R@17=<RA16=<RB15=<RC18=<RD%9==B><RE1A=<RF1@=<RG1=><RH%>==?><R>'0RI'0RJ'0RK'0RL'0RM'0RN'0RO'0RP'0RQ'0P;P?PQP:P@PPP9PAPOP8PBPNP7PCPMP0PDPLP1PEPKP2PFPJP3PGPIP4PHP>P5P6C4F3F3F3F3F31F=<eUUUUUUUUUUUUW0W1o"). Qed.

Lemma ART_charge : forall Σ m k, ART_A Σ m -> 0 <= k <= credit Σ -> ART_A (chargeΣ Σ k) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h01Hh12HAh22Hkh34RESTh41Wh51kh61mh72Σp;1p;2p;3p;4g0046j11Tg004[j1FTg0059j1DTg01?Yj1HTg01@;j2CTg00IGj2GTg01Bhj1KTg00C\R0j20Tg00j[j17Tg00l2j16Tg00mGj23Tg00naj28Tg0109j29Tg011Rj2BTg012kj2?Tg014Bj2<Tg015Zj1;Tg016oj3=Tg018Fj2>Tg019\j2:Tg01;2j2@Tg01<Lj15Tg01=gj34Tg01D@j2ETg01EZj4JTg00h^j4ITf2R1f1R2f0R3'0'0p=Af4R4f3R51023,01'0'0p=2g01APg00=E#1#1#1R6#1#1#1#F#D%F6#D#H[g00EN1C12g00BE/G2%K5,G2'0P21C45P0f5R0#7%60R5/34180419041B041?041<04%;0==541>041:041@54%50=4543AD2D2f6/E4/C0P3f7R4#7f8R5#6R1/34185419541B541?541<54%;5==141>541:541@14%55=4143AD2D2f9R1/E4R6#7%66R7/35186519651B651?651<65%;6==751>651:651@75%56=4753AD2D2P1P4P2P0CJP3CIW3W4P2P3O2n2001000000120000000b0W2W1W5W6W7o"). Qed.

Lemma shad_le_mono : forall x y, x <= y -> shad x <= shad y.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h07__arithh14__ffh28__varmaph35__with44__x1h54__x2h61mh71nh81ph91Hh:2H0h;1xh<1yp;2p;3p;1p;4p;8p;5p;7g00IGj20Tg00Y[j21Tg01G8j3=Tg0046j12Tg00K_j1LTg01G_j25Tg007Qj1>Tg006<j1<Tg00[6j1;Tg00R_j1:Tg00S=j19Tg00Shj26Tg00V4j43Tg00V_j2KTg0081j2JTg00WAj2HTg0077j3GTg00Wmj3CTg00XLj4?Tg00@Qj2@Tg00RAj2ATg00[Tj4BTg00TKj24Tg00URj1DTg00_ij8ETg01H<j5FTg00g1j17Tg00^aj7ITf1R0g00aRR1g00b1R2P2g00bQR3f0R4g00c1FIp=8g00ENR51004g00C\f2R6/00f3R7/101160'0[R811641104'01076R9[f4R:/161176'0\9A=604P0n2001000000120000000X85X65X75P8^85^65^75P4g00=ER8#2R9#2#2#LR;,57156;g01HaP7P6P;g00e7R<#>R=%<<R<%;5R>%:5R?%95R@P5g00BERA,65g00fJ165;C3'81K@3RBP4P6g00=jRCg00>JRD'J1H46=GCDdAC5A0C?RDb1b2b31@A;P4b0P=P<P51A56P0P>CBP?P@P1P2P2P3P51458g00`k1459C3,8@R@%D2P@GEPBPDb1b2b3X45X5510401006[^45^55P4P7P:P6O3b0DFO4b:%76%70'0eW9X<5W;o"). Qed.

Lemma stk_sub : forall (m : mem) lo hi lo' hi', stk bsegs m lo hi -> lo <= lo' -> hi' <= hi -> stk bsegs m lo' hi'.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h06__sat4h14__x1h24__x2h31ah41bh52Hah67__arithh74__ffh86__sat3h98__varmaph:5__with;2H0h<4__x3h=4__x4h>4__x5h?1Hh@2H1hA2H2hB2HbhC2HxhD2hihE3hi'hF2lohG3lo'hH1mp;1p;4p;2p;3p;7p;8g0046j18Tg004[j1RTg0059j1KTg01?Yj1VTg01J4j4FTg00K_j1LTg00L[j2ZTg00@Qj24Tg01KHj1ITg01LYj3?Tg00URj1GTg0077j31Tg00hEj1>Tg01MVj3<Tg01Nhj2_Tg01OJj2;Tg00C\R0j25Tg00IGj20Tg00PTj2\Tg00Q<j3[Tg00Q`j2YTg0081j2JTg01Odj1ATg01PCj2:Tg01Plj39Tg01QUj2DTg007Qj1XTg008Kj3CTg006<j1WTg00RAj2BTg00[6j1UTg00[Tj4@Tg00R_j1TTg00S=j1STg00TKj2=Tg00Shj2HTg00V_j2dTg00WAj2cTg00Wmj3bTg00XLj4aTg00\2j1PTg01RAj3`Tg00V4j4ETg00h^j4NTg00^aj7QTg00_ij8^Tg00Tnj7]Tg00BER1f0R2'0p=7f2R3f1R4'0/52p=3P3g00aRR5g00b1R6P6g00bQR7g00ENR8P4g00`kP2CEg00c1R9FQp=2f3R:P5P6P6P7P3P4P2G^p=6P4P5P6P6P7P2P9FQp=OP3P5P6P6P7P4P2F]p=Mg00=ER5#8R9#8R;#8R<#8#8#8R=#RR>#K%R<#KR<#VR?[g01RdR@f4RAP:P3CFP0%7A%L9RB%L=R='ZRCf5RD142A732f7RE%I4RF5?@%G<RG51?#>f8RH%I3RI5<@1_<2RJ51?X4<,;<'5[^3853:10D:RK10:DP@PHPDPACF[[P2f6RL#7142E93H2f:RM=?@F=1?G#>f;RN=<@I=1?JX4<,;<'5[^3893LCP010ECf9R0142H732A?@NF=1?G#>f<RO=<@I=1?JX4<,;<'5[^38100E10E0P@POP0PHCF[[P2100C142N93O2f>=?@F=1?G#>f?R0=<@I=1?JX4<,;<'5[^3810OM10MO%7O10NCRMf=142O732ROfARH=?@F=1?G#>fBRG=<@I=1?JX4<,;<'5[^38R<'51\B=RJ141BR?%7=141C[RI[R@%7BRFg00d5RPA[B=4UW5R=%7C\P^5FRFP4g00dQ1Y1B'JP?eO1R?PIg00e7RPg01T;RQ#ARR#ARS,:8RT1:8R1:8QRQ598RR598g01TZRU'D%XPRV3CRW%WPRXP81B83RYP4%U8RZC@%T8R[%S8R\1=89R]1=85R^52\%G6R6P\1H81R_=2\]P6A2\_^C6C61d\7R7P2P3g00=jR_g00>JR`'J1c23=1_`dAb814CaR1b7b9b:X18X281042%73R`P`[[^18^28P2PGf@PDPNO4b6b0b8b0PMP<PJP@P=PFP?PIPWPXP8PZP4PYC@P[P\%P5,=8R592\^P6P\1H8B=`8>R>92\5P6A2\^>C6C6P7P1b7b9b:X18X281024103CRCPC[[^18^28P2PHP0PAPEO4b6b0b8b0PAP4PJP@P=PFP?PI%ASRS,:8A98TQ598/DU%AS,:8=98R/DU=CPV5CPPXP8P81B8AP3PZC@P4P81B8DP:PZC@C@P[P\1=8;R;=2\]P8P]g00fJR[%P9,=8R9CE,O\5M\P6P\A2\95P6P\A2\^;P6A2\^]P8P]P[P5CE,O\5M\C6C6C6P7P1b7b9b:X18X28X<8X=8X>8144A93:4103D14AD93:A[\K[^18^28^<8^=8^>8P2PHPGfCPDfDPAPLPEO8b6b0b8b0O2XCOX38CNCNWBW5W?WAP4P2O2n2001000000121000000W;W@P4P2O2n2001000000121000000W;XE8XG8XD8XF8WHo"). Qed.

Lemma shw_user : forall SB c r m, 1 <= c <= 31 -> reg_wf c r -> shw_rep SB c m ->
  stk bsegs m (shad (rb SB c)) (shad (rb SB c + r_muser r)) /\ stk bsegs m (shad (rb SB c)) (shad (rb SB c + r_muser r + 2 ^ 16)).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h06__sat3h14__x1h24__x2h34__x3h47__arithh54__ffh66__sat2h78__varmaph85__with91Hh:2Hah;2HWh<2Hch=2M0h>2M1h?2SBh@1UhA2_HhB1chC1mhD1rp;1p;2p;3p;4p;8p;7g0046j17Tg004[j1@Tg0059j1BTg01?Yj1NTg00K_j18Tg00IGj22Tg00\2j1:Tg00C\R0j2<Tg01UFj2XTg01V^j3UTg01X5j25Tg00g1j11Tg00Y[j20Tg01YLj2JTg00L[j2GTg01Zcj13Tg01\<j4\Tg00PTj2[Tg00@Qj2CTg00Q<j3ZTg00Q`j2YTg0081j2ATg007Qj1WTg006<j1VTg00RAj2?Tg00R_j1TTg00S=j1QTg00TKj2>Tg00V_j2MTg00WAj2LTg0077j3OTg00Wmj3PTg00XLj4KTg00[Tj4RTg00Shj2STg01RAj3bTg00\Wj3=Tg00URj1aTg01]Zj3HTg01_6j8DTg00h^j4`Tg01J4j4FTg00V4j4_Tg00^aj7^Tg00_ij8]Tg01RdR1f2R2f1R3f0R4#1CFp=4g00BER5/24p=6P1P2P3P4CFp=Eg00ENR1P3g00`kP4C_p=9P3g00aRR6g00b1R7P7g00bQR8P4g00c1F^p=;f3R9P6P7P7P8P2P3P4G]p=Ig01`Mg00=ER6#7R:#7#7R;#7R<#7R=#7#@#B%@;#B#N[%86/22%:6R;#:#:#:#8,22'<1X92f5R>f4R?;U2P0f6R@/5>RA#1g01afRB,0A5491J@>#1%8:RC%8='GR=,0A549f7RA/5@RD#1RE%3>,0DRD54?%8<RF,GCRG,0D94?E'<P4f8RE/5ARA#110AB54>f9RA/JE#115AE/0=54@PAPEP@P>C\%3ERE#610EG/2B'<P0%3AR0#6100G/2Bf<R0f;RE'5R>#1R=f:#3,0>R>54A10>G94A='<P4%3E#6%30/0G/2Bf?f>'5RE#1R=f=#3,0ERA#1R>5E010AGRD#1RH9E0=P0P=10EBRE#1RIP=P>P@1[CFR>1C5CRJ%6F1C5G[RK[RL%6CRMg00d5RNAZCF3UW:RF%6G\N^:MRMP3g00dQ1Y5C'APJeO1RJPKg00e7RN#WRO%VNRN1?13%T1RP%Q1RQ1>16R6/96';1MQ8R8P4P2g00=jRRg00>JRS'A1L42=ORSdAP153CKR5b5b7b8X111244^11P4fCfB'5RS#1O1b4b0b6b0RRP>PLPFPMPJPKPOPNP11?12P31?19CRRTPPPQ1>1:R:1S1C%@<5b1R<5=11>1;R;'9,;QRC%a7R7A=16:R:A=16;R;'9,;QCIP8P5b5b7b8X11X21X31103G/22R61032R21039R9'2[^11^21^31P4PBfA#3PSP?O4R?b4b0b6b09HAEGDP0P=PIP=PHP@PRP>PLPFPMPJPKPOPNPTPPPQPCP7A=1:</9;,;QCIP8P5b5b7b8X11X21X31102G/29\6^11^21^31P?b4b0b6b09HDEGDC`W>W=P3P4O2n2001000000121000000b9WAW@P3P4O2n2001000000121000000W9W;W<WCWDXB1X?1o"). Qed.

