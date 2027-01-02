(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/RT_rep.v, source md5                                 , mover md5                                 , kr md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta                                  *)
(* [comment removed for export] *)

(* L1a (            ,           ,           s2): the two-world form. The original asan image is named only as Tgt_compress_roundtrip_full_fuzzer_asan.M and by position (ImgOS.AsanOSegs), so this file builds at mat-gz1 and at the patched materials alike *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.ImgOS.AsanOSegs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.BackingAlgebra.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame
  ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.NodesA_madv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_poison.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_leaves.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_sec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_tlsgetaddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_intalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.TopA_iodefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA. Local Notation symaddr x :=
  ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.AS.AsanPlanCore
  AsanOnly.W5A.AS.AsanPlanSound.
(*             (    item 1, the B line of          ): AsanPlanSound's file-level Zify flag toggles end at false and leak
   into every file that loads it; restore the value RT_rep's users had before G12a2 (true). Proof engine setting only. *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation asegs := RtImageA.rta_psegs.
Ltac2 kr_t_RT_rep () := "C46Stdlib5Lists4List2hdI47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5batchK:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface6rt_sig01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C46Stdlib5Lists4List6filterI47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes4list01K47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state4vposC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes8list_indC4ELinuxProcessSemantics?LinuxProcessSem5State:map_removeC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes4negbK47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4bool02C47Corelib4Init9Datatypes3sndC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltC47Corelib4Init5Logic5proj2K47Corelib7Numbers7BinNums1Z01C46Stdlib5Lists4List2InC46Stdlib5Lists4List=Forall_forallI47Corelib4Init5Logic3and00C46Stdlib5Lists4List9filter_InI46Stdlib5Lists4List6Exists00C46Stdlib5Lists4List7existsbI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees2AS>BackingAlgebra7coveredC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees2AS>BackingAlgebra5in_ivC47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6ltb_geC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z4of_NC56Stdlib6ZArith6BinInt1Z3powC46Stdlib9micromega;ZifyClasses6eq_iffC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3addC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z6leb_leK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03C47Corelib4Init5Logic6eq_indC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1N00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees1A6Shadow4shadC47Corelib4Init5Logic3notK47Corelib4Init5Logic3and01K46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z7add_0_rI47Corelib4Init5Logic5False00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5rt_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state3layc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep:consts_repc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep8prim_repc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep9cache_repc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep9chunk_repc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep7sec_repc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep8quar_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state3depc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep7dep_repc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep6fs_repc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep6ia_repc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep:shadow_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state9rtA_allowc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep7vis_repC47Corelib4Init5Logic5proj1I47Corelib4Init9Datatypes6option00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep5ART_AI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state4rtsA00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state6creditC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state8chargeΣC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state<rt_wf_chargeC56Stdlib6ZArith6BinInt1Z=add_le_mono_rC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z;div_le_monoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees1A6Shadow3SHBC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Frame3stkC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib3Mem3mrdK47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2ex00K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees4ZL2W8RtImageA9rta_psegsK47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state6reg_wfc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep7shw_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;R_prim_defs2rbC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;R_prim_defs2faC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state7r_muserC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state<reg_wf_muserc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep<shad_le_monoc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep7stk_subI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5regst00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state7USERWIN".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition cpw (c i : Z) : word := Z_to_bv 64 ((i * ClassSize c) / 16).

Definition icells_rep (L : layoutA) (m : mem) : Prop :=
  rw_cells asegs m (l_T L + 0xc60) [C1 (Z_to_bv 8 0)]
  /\ ro_cells asegs m 0x15919d [C1 (Z_to_bv 8 0)] /\ ro_cells asegs m 0x1591a4 [C1 (Z_to_bv 8 1)]
  /\ ro_cells asegs m 0xbe628 [C8 (Z_to_bv 64 0xc4d78)] /\ ro_cells asegs m 0xbe658 [C8 (Z_to_bv 64 0xc04a0)]
  /\ ro_cells asegs m 0xc04a0 [C8 (Z_to_bv 64 0xb7648)] /\ ro_cells asegs m 0xc4d95 [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m 0xc827c [C4 (Z_to_bv 64 30)] /\ ro_cells asegs m 0x1590ca [C1 (Z_to_bv 8 1)]

  (*                    (          s2,                    ): at 1.4 only z_errmsg is a zlib GOT load, from        
     (word        ); the static trees, zcalloc and zcfree are pc-relative, so the 1.3.1 5-word row at         is gone *)
  /\ ro_cells asegs m 0xbf2a8 [C8 (Z_to_bv 64 0xbe360)] /\ ro_cells asegs m 0xbf2c0 [C8 (Z_to_bv 64 0x5fa5d8)]

  /\ ro_cells asegs m 0xbf198 [C8 (Z_to_bv 64 0xc8259)] /\ ro_cells asegs m 0xc8259 [C1 (Z_to_bv 8 1)]
  /\ ro_cells asegs m 0xc04a8 [C8 (Z_to_bv 64 0xb7a4c)] /\ ro_cells asegs m 0xc0360 [C8 (Z_to_bv 64 0xb754c)]
  /\ ro_cells asegs m 0xc0450 [C8 (Z_to_bv 64 0xb7ed4)] /\ ro_cells asegs m 0xc0338 [C8 (Z_to_bv 64 0xb7c98)]
  /\ ro_cells asegs m 0x1591a3 [C1 (Z_to_bv 8 1)]

  /\ rw_cells asegs m 0xc4d38 [C8 (Z_to_bv 64 (2 ^ 40))] /\ rw_cells asegs m 0xc4d40 [C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 2048)]
  /\ rw_cells asegs m 0x1497e2 [C1 (Z_to_bv 8 0)] /\ rw_cells asegs m 0x1590ca [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m 0xbe628 [C8 (Z_to_bv 64 0xc4d78)] /\ rw_cells asegs m (0xc4d78 + 44) [C4 (Z_to_bv 64 4096)]
  /\ rw_cells asegs m (0xc4d78 + 52) [C4 (Z_to_bv 64 190)] /\ rw_cells asegs m (0xc4d78 + 85) [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m (0x5fa550 + 16) [C4 (Z_to_bv 64 0)] /\ rw_cells asegs m 0xbf288 [C8 (Z_to_bv 64 16)]
  /\ rw_cells asegs m 0x159040 [C8 (Z_to_bv 64 0)] /\ rw_cells asegs m 0xc6ddc [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m (l_TCX L + 8) [C4 (Z_to_bv 64 0)]
  /\ stk asegs m (l_T L + 2768) (l_T L + 3168)

  /\ rw_cells asegs m (l_T L) [C8 (Z_to_bv 64 (l_TCX L))]

  /\ rw_cells asegs m (g_MFHooks + 8) [C8 (Z_to_bv 64 0)]
  /\ rw_cells asegs m i_q_max [C8 (Z_to_bv 64 0x10000000); C8 (Z_to_bv 64 0xE666661); C8 (Z_to_bv 64 0x100000)]
  /\ rw_cells asegs m (g_asan_flags + 48) [C4 (Z_to_bv 64 0)]

  /\ rw_cells asegs m 0xbe670 [C8 (Z_to_bv 64 1)] /\ rw_cells asegs m 0x159183 [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m 0x15919c [C1 (Z_to_bv 8 1)] /\ rw_cells asegs m 0xbf2c0 [C8 (Z_to_bv 64 0x5fa5d8)]
  /\ rw_cells asegs m 0x5fa858 [C8 (Z_to_bv 64 4096)]

  /\ Forall (fun p => rw_cells asegs m (fst p) (snd p)) io_rw /\ Forall (fun p => ro_cells asegs m (fst p) (snd p)) io_ro.

Definition consts_rep (L : layoutA) (m : mem) : Prop :=
  inst_cells (l_SB L) m /\ mm_gcells m /\ thread_cells (l_TCX L) (l_T L) m /\ m2s_cells m /\ ps_cells m
  /\ stack_cells (l_T L) (l_top L) (l_top L - 0x800000) m /\ client_consts m /\ icells_rep L m.

(* road (c) step 3 (          ): the class shadow owned is the MAPPED part only (user [rb, rb + r_muser) and the
   revealed free-array part [fa, fa + famax)), each capped by the old whole window so it never claims more. *)
(* the free-array extent owned: nothing before the first carve; after it, famax plus one 2^18 map unit, so a drain
   that grows the array to round_fa (4 * (nf + MaxCount / 2)) stays inside it (nf <= length r_st, MaxCount <= 16) *)
Definition faext (r : regst) : Z := if (length (r_st r) =? 0)%nat then 0 else famax r + 0x40000.
Definition shw_rep (SB c : Z) (r : regst) (m : mem) : Prop :=
  stk asegs m (shad (rb SB c)) (shad (rb SB c + Z.min (r_muser r) USERWIN))
  /\ stk asegs m (shad (fa SB c)) (shad (fa SB c + Z.min (faext r) kFaCap)).

Definition reg_rep (SB c : Z) (r : regst) (m : mem) : Prop :=
  let R := rinfo (RIS_of SB) c in
  let auser := ClassSize c * Z.of_nat (length (r_st r)) in
  ri_lock m R 0 /\ ri_core m R (Z.of_nat (length (r_fl r))) (r_mfa r) auser (r_muser r)
  /\ (exists rand exh pad nal nfr r0 r1 r2 r3, ri_tail m R rand exh pad nal nfr r0 r1 r2 r3)
  /\ (exists ws, fl_arr m SB c ws /\ 4 * Z.of_nat (length ws) = r_mfa r /\ firstn (length (r_fl r)) ws = map (cpw c) (r_fl r))
  /\ stk asegs m (rb SB c + auser) (rb SB c + r_muser r)
  /\ bytes_at asegs m (shad (rb SB c + auser)) (farun ((r_muser r - auser) / 8))
  /\ shw_rep SB c r m.
Definition prim_rep (Σ : rtsA) (m : mem) : Prop := forall c, 1 <= c <= 31 -> reg_rep (l_SB (lay Σ)) c (pr Σ c) m.

Definition pclass_rep (T c : Z) (init : bool) (l : list Z) (m : mem) : Prop :=
  pc_cells m (pc_addr T c) (Z.of_nat (length l)) (if init then MaxCount c else 0) (if init then ClassSize c else 0)
  /\ exists chs, u32arr asegs m (pc_addr T c + 16) chs /\ length chs = 16%nat /\ firstn (length l) chs = map (cpw c) l.
Definition cache_rep (Σ : rtsA) (m : mem) : Prop :=
  forall c, 1 <= c <= 31 -> pclass_rep (l_T (lay Σ)) c (ca_init Σ) (ca Σ c) m.

Definition pchunk (SB c : Z) (i : nat) (st : ckst) (m : mem) : Prop :=
  let AB := p_abeg SB c i in let S := ClassSize c in
  match st with
  | CkIdle => stk asegs m AB (AB + S) /\ pshadow_idle m AB S
  | CkBatch => pshadow_idle m AB S
  | CkAlloc n => wr_at asegs m AB S /\ ahdr m (AB + rz_size n - 16) n /\ lch_if m AB (AB + rz_size n - 16) n
                 /\ pshadow_alloc m AB S n
  | CkQuar n => wr_at asegs m AB S /\ qhdr3 m (AB + rz_size n - 16) n /\ lch_if m AB (AB + rz_size n - 16) n
                /\ pshadow_quar m AB S n
  end.

Definition schunk (k : nat) (s : secst) (m : mem) : Prop :=
  let mb := s_mb s in let msz := smsz (s_n s) in let AB := mb + 4096 in let M := AB + 2032 in let n := s_n s in
  shdr m mb msz (needed n + rz_size n) (Z.of_nat k) /\ wr_at asegs m mb msz /\ lch m AB M
  /\ (if s_quar s then qhdr3 m M n else ahdr m M n)
  /\ stk asegs m (shad mb) (shad (mb + msz))
  /\ bytes_at asegs m (shad mb) (farun ((4096 + 2048) / 8))
  /\ bytes_at asegs m (shad (AB + 2048)) (if s_quar s then fdrun (ru8 n / 8) else ushadow n)
  /\ bytes_at asegs m (shad (AB + 2048 + ru8 n)) (farun ((msz - 4096 - 2048 - ru8 n) / 8)).
Definition chunk_rep (Σ : rtsA) (m : mem) : Prop :=
  (forall c i st, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st -> pchunk (l_SB (lay Σ)) c i st m)
  /\ (forall k s, nth_error (sec Σ) k = Some s -> schunk k s m).

Definition sec_rep (Σ : rtsA) (m : mem) : Prop :=
  sec_core m (l_PAB (lay Σ)) (sec_nres Σ) (Z.of_nat (length (sec Σ))) /\ sec_pad m
  /\ (exists ws, u64arr asegs m (l_PAB (lay Σ)) ws /\ Z.of_nat (length ws) = sec_nres Σ
                 /\ firstn (length (sec Σ)) ws = map (fun s => Z_to_bv 64 (s_mb s)) (sec Σ))
  /\ sec_page m /\ sec_range m (l_PAB (lay Σ)) /\ sec_junk m /\ name_cells m     .

Definition quar_rep (Σ : rtsA) (m : mem) : Prop :=
  qcache_rep m (qcacheT (l_T (lay Σ))) (ql Σ) /\ qcache_rep m i_q_global (qg Σ)
  /\ rw_cells asegs m i_q_cmutex [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0)].

Definition dep_rep (L : layoutA) (d : depot) (m : mem) : Prop := depot_rep d (DEP_BK (hash_of (d_hs d) 1)) (l_DNB L) (l_SSB L) m.

Definition fs_cls_rep (FSB c : Z) (f : fsst) (m : mem) : Prop :=
  fs_hint FSB c m (fss_hint f) /\ fs_flags FSB c m (fss_flags f) /\ fs_free_frames FSB c m (fss_flags f).

Definition fs_busy (L : layoutA) (frs : list (Z * nat)) (m : mem) : Prop :=
  Forall (fun fk => exists p, fst fk = frame_addr (l_FSB L) (Z.of_nat (snd fk)) p
            /\ wr_at asegs m (fst fk) (fs_size (snd fk)) /\ wr_at asegs m (shad (fst fk)) (fs_size (snd fk) / 8)
            /\ rw_cells asegs m (fst fk + fs_size (snd fk) - 8) [C8 (Z_to_bv 64 (fl_base (l_FSB L) (Z.of_nat (snd fk)) + p))]) frs.
Definition fs_rep (Σ : rtsA) (m : mem) : Prop :=
  let L := lay Σ in let FSB := l_FSB L in
  fs_const FSB m /\ fs_cls_rep FSB 0 (fs0 Σ) m /\ fs_cls_rep FSB 2 (fs2 Σ) m /\ fs_cls_rep FSB 1 (fs4 Σ) m
  /\ rw_cells asegs m tpA [C8 (Z_to_bv 64 FSB)]
  /\ (exists dtvbeg, 0 < dtvbeg < 2 ^ 64 /\ tga_cells (l_DTV L) dtvbeg m)
  /\ (exists tb te, ttls_cells (l_T L) m tb te)
  /\ fs_busy L (frames Σ) m.

Definition ia_rep (Σ : rtsA) (m : mem) : Prop := exists b, ia_state b m.

Definition CS_W : list (Z * Z) :=
  [(0xbe2a0, 0xbe340); (0xbe360, 0xbe3b0); (0xbe3e0, 0xbe400); (0xbe420, 0xbe440); (0xbe460, 0xbe480); (0xc2bb8, 0xc3f18); (0x5e9bd0, 0x5f9bd0); (0x5f9bd0, 0x5f9bf8); (0x5f9bf8, 0x5f9c00); (0x5f9c00, 0x5fa4f8); (0x5fa500, 0x5fa548); (0x5fa568, 0x5fa570); (0x5fa580, 0x5fa858); (0x5fa860, 0x5fb940); (0x5fb948, 0x5fbe78)].

Definition CS_ACC : list (Z * Z) :=
  [(0xbe2a0, 0xbe340); (0xbe360, 0xbe3b0); (0xbe3e0, 0xbe400); (0xbe420, 0xbe440); (0xbe460, 0xbe480); (0xc2bb8, (symaddr RtSymsA.sec_asan_globals)); ((symaddr (RtSymsA.sec_asan_globals + RtSymsA.secsz_asan_globals)), 0xc3f18); (0x5e9bd0, 0x5f9bd0); (0x5f9bd0, 0x5f9bf8); (0x5f9bf8, 0x5f9c00); (0x5f9c00, 0x5fa4f8); (0x5fa500, 0x5fa548); (0x5fa568, 0x5fa570); (0x5fa580, 0x5fa858); (0x5fa860, 0x5fb940); (0x5fb948, 0x5fbe78);

   (0x21340, 0x2134d); (0x213a0, 0x213b5); (0x21440, 0x21464); (0x21440, 0x21463); (0x21400, 0x21435); (0x21420, 0x21426); (0x21240, 0x21250); (0x21260, 0x2126b); (0x21280, 0x21281); (0x212a0, 0x212ab); (0x212c0, 0x212cd); (0x212e0, 0x212eb); (0x21300, 0x21314); (0x21340, 0x2134d); (0x21360, 0x21375); (0x21400, 0x21800); (0x21900, 0x22900); (0x22d60, 0x22f60); (0x22fe0, 0x230e0); (0x23120, 0x235a0); (0x236c0, 0x23738); (0x23760, 0x237d4); (0x23800, 0x23878); (0x238a0, 0x238ec); (0x23920, 0x23933); (0x23960, 0x239d4); (0x23a00, 0x23a78); (0x23b00, 0x23b04); (0x23c00, 0x23c26); (0x23c60, 0x23c77); (0x23ca0, 0x23cbb); (0x23ce0, 0x23cf4); (0x23d20, 0x23d39); (0x23d60, 0x23d74); (0x23da0, 0x23db3); (0x23de0, 0x23dfd); (0x23e20, 0x23e44); (0x23e80, 0x23e99); (0x23ec0, 0x23eda); (0x23f00, 0x23f25); (0x23f60, 0x23f7c); (0x23fa0, 0x23fb6); (0x23fe0, 0x23ffc); (0x24020, 0x24036); (0x24060, 0x2407e); (0x240a0, 0x240b5); (0x240e0, 0x240f7); (0x24300, 0x24b00); (0x24d00, 0x24d80); (0x24180, 0x241be); (0x241e0, 0x2421e); (0x24240, 0x24280); (0x242a0, 0x242e0); (0x24e00, 0x24e1e); (0x24e40, 0x24e56); (0x24e80, 0x24e9c);

   (0x10b74, 0x10b7e); (0x147c8, 0x147df); (0x15864, 0x15875); (0x15840, 0x158c0); (0x1971f, 0x19740); (0x1d7ed, 0x1d802); (0x1d802, 0x1d819); (0x1f980, 0x1fa00); (0x2081c, 0x20823); (0x26360, 0x26370); (0x5e9bc0, 0x5e9bd0); (0xbe528, 0xbe530);

   (0x13812, 0x13824); (0x14220, 0x14221); (0x16f9e, 0x16fa1); (0x18e78, 0x18e7b); (0x1df2d, 0x1df30); (0x1e9b1, 0x1e9b4);

   (0x21020, 0x21034); (0x20fe0, 0x20ff4); (0x21080, 0x21094); (0x25354, 0x2535a);

   (0x212a0, 0x212a7); (0x212c0, 0x212c3); (0x212e0, 0x212e3); (0x21340, 0x2134d); (0x213a0, 0x213c2); (0x21440, 0x21467); (0x23da0, 0x23db3); (0x23de0, 0x23dfd); (0x23e20, 0x23e44); (0x23e80, 0x23e97); (0x23f60, 0x23f7c);

   (*         (gzio k1r RT edition,           item 3 and        item 2): HACC, musl's error-message table errmsgstr
      (       , 1960 bytes, I_strerror's GZA_ERRMSGSTR); HLIT, gz_decomp's "internal error: inflate stream corrupt"
      and its NUL (RDecompGA's GDA_MSG_CORRUPT, 39 bytes) *)
   (0x256a0, 0x25e48); (0x23ec0, 0x23eda); (0x21180, 0x21184);

   (*                         (          section 4,              ): H_VER, the version bytes at         (6 bytes),
      for g-residue's dinit bridge; witnessed by the start-up's computed shadow check (      ) *)
   (*         1.4: "1.4" + NUL is 4 bytes (the image's descriptor row 4, size 0x4) *)
   ((symaddr (RtSymsA.sec_rodata + 0x10e20)), (symaddr (RtSymsA.sec_rodata + 0x10e24)));

   (*             (          ,               LLIT): the file walk's two bcmp literals in .rodata of the v6 image,
      "sys" (3 bytes, ZL2W/UA_rt_entry_file.lffa_sys) and "proc" (4 bytes, lffa_proc); each starts a granule;
      witnessed by the start-up's computed shadow check (hs_static_ok over CS_ACC) *)
   ((symaddr (RtSymsA.sec_rodata + 0x10e00)), (symaddr (RtSymsA.sec_rodata + 0x10e00 + 3)));
   ((symaddr (RtSymsA.sec_rodata + 0x10de0)), (symaddr (RtSymsA.sec_rodata + 0x10de0 + 4)))].

Definition static_acc (m : mem) : Prop := Forall (fun r => acc asegs m (fst r) (snd r - fst r)) CS_ACC.

Definition shadow_rep (L : layoutA) (m : mem) : Prop :=
  (l_ACEIL L <= l_ceil L /\ bytes_at asegs m (shad (l_ACEIL L)) (zrun ((l_ceil L - l_ACEIL L) / 8) ++ l_vsh L))
  /\ stk asegs m (shad (l_ACEIL L)) (shad (2 ^ 47))
  /\ stk asegs m (pg_dn (shad 0x10000)) (shad SEGTOP_A)
  /\ static_acc m.

Definition shreg (z : Z) : Prop := (K_LOW_SHADOW_lo <= z < K_LOW_SHADOW_hi) \/ (K_HIGH_SHADOW_lo <= z < K_HIGH_SHADOW_hi).

(* road (c) step 4 (          ): the shadow of a class window is covered too, although PRB is an l_maps0 entry, so
   the refill reveal knows that every already-allowed page of the next class extent is visible. *)
Definition cls_shad (L : layoutA) (z : Z) : Prop :=
  exists c, 1 <= c <= 31 /\ shad (rb (l_SB L) c) <= z < shad (rb (l_SB L) c + 2 ^ 32).

Definition vis_rep (L : layoutA) (A : list (Z * Z)) (m : mem) : Prop :=
  forall a : word, shreg (bv_unsigned a) -> page_allowedb A (page_base a) = true ->
    bv_unsigned a < shad (pg_dn (l_ACEIL L)) ->
    ((forall e, In e (l_maps0 L) -> ~ (shad (bv_unsigned (fst e)) <= bv_unsigned a < shad (bv_unsigned (fst e) + bv_unsigned (snd e))))
     \/ cls_shad L (bv_unsigned a)) ->
    m a <> None.

Lemma vis_rep_wmono : forall {L} A (m m' : mem), vis_rep L A m -> wmono asegs m m' -> vis_rep L A m'.
Proof.
  intros L A m m' H WM a Hs Hp Hlo Hx. pose proof (H a Hs Hp Hlo Hx) as Ha.
  assert (NS : find_segment asegs (bv_unsigned a) 1 = None).
  { unfold asegs. rewrite AsanOSegs.aosegs_rec.
    cbn [find_segment].
    cbn [seg_base seg_size]. unfold shreg, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in Hs.
    destruct Hs as [Hs|Hs];
      repeat match goal with |- context [Z.leb ?x ?y] =>
        first [ rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia ]; cbn [andb] end; reflexivity. }
  assert (W0 : wview asegs m a <> None) by (unfold wview; destruct (m a); [discriminate | congruence]).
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
(**         (    route a): every map entry is non-empty and apart from the whole reserved ledger: the launch facts cs_ok.co_bounds (its first conjunct) and cs_ok.co_mres (W5A/AS/AsanPlanSound). vm_reserved never changes after execve (lps State.v), so only the steps that change vm_maps re-prove it. Non-empty entries make the lps munmap cut (maps_subtract) equal to map_remove of the one entry (Lib/NodesA_mm.ast_munmap). *)
Definition maps_res_apart (mo : Model) : Prop :=
  Forall (fun iv => 0 < bv_unsigned (snd iv) /\ Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo)).
Definition artm_sys (Σ : rtsA) (mo : Model) : Prop :=
  BackingAlgebra.model_ivs_wf mo /\ lazy_in_maps_A mo /\ ForallOrdPairs iv_apart (vm_maps (m_vmmaps mo))
  /\ bv_unsigned (vm_init_sp (m_vmmaps mo)) = l_sp0 (lay Σ) /\ confined0 Σ mo /\ shadow_lazy mo /\ maps_zbound mo

  /\ NodesA_madv.noaccess_pos mo /\ maps_res_apart mo
  (* the launch kernel's THP flag, kept in the layout (lps keeps m_kernel) *)
  /\ kb_thp (m_kernel mo) = l_thp (lay Σ).

Definition ARTM_A (Σ : rtsA) (mo : Model) : Prop :=
  Permutation (List.filter vpos (vm_maps (m_vmmaps mo))) (rt_maps Σ) /\ (exists rx : list (word * word), vm_reserved (m_vmmaps mo) = segments_reserved asegs ++ rx
      /\ Forall APS.resx_ok rx /\ (length rx <= APC.RESX_N)%nat /\ APS.sum_sizes rx <= APC.RESX_BYTES)
  /\ VMLIMIT <= vm_limit (m_vmmaps mo) /\ eager_used mo <= E0_MAX + rt_eager Σ /\ artm_sys Σ mo.

Definition RTA : rt_sig := mkRTS rtsA ART_A ARTM_A rtA_live rtA_frames rtA_allow rtA_sp0 rtA_credit (fun Σ => l_vsh (lay Σ)).

Lemma filter_map_remove : forall (l : list (word * word)) (a : word), List.filter vpos (map_remove l a) = map_remove (List.filter vpos l) a.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "p'0h02Evh11bi001bh21ph31lh42Ebh52IHh61ah71ep;1p;2p;3p;6p;5p-1R0p10000p4p710p8P0p1000Gp4p710p8P0g000hR1p4p710p8P0P1p4p7210p8p1001Ep4p70p1002ap4p710p8g004@j17Tg004ej1BTg005Cj1=Tg005fj2<Tg006Fj1ATP1j35Tg006fj31Tg007Aj30Tg007[j1;Tg008;j29Tg008Uj34Tg0095R1j18Tg00:Pj66Tg00:nj5@Tg00;Pj2:Tg00<Ij3>Tg00=6j1?Tf2R0f1R2f0R33>#?p=3A1213p=2g00=T#7#7#7#7#7#7#BR1#=R4/<4R5#AR6P5A5443R7=310X25R8=153,251253R99158506X36A3172X25%;5,25515,96f3R89317X25R:=153,25A15:9506A5440=318g00>9R:19:3R9A5448f4R;531=0:3P:f5R<9544f6R=531=0:3P:P6P2f8R>9317X25R?=15<R@945=P@n0100000020000,25P:P6%8=R@125<RA945=PAn0100000020000915?506]4P2A544;=31<R?g00>YRA50:%8<R<P:P9A0:@3R@P:%8>RB=0:3RCf9RDf;9317X25RE=15>RF545,25P:P6P2125>RG945DPGn0100000020000915ERH506]0P2f7RI#8RJ=0:ARKP:PAP:P6%8D125FRF945DRLPFn0100000020000P:P6P3A15EGRG945DREPGn0100000020000RM506X1:P:PAP:P6P3PLPFn0100000020000RL=06EX1:P6f:9317X25RA125IRN515ROA45D3=06EX36A45>O,96A15AIRI,25REP=E6PBP3E6A544>=31DRDP8E6A45>I,25RIA45>N915ARA506eW0g00?9RN90:JRJP:PNA06LGX1:P6POA063GX36196OPEP=E6R=PBP3E6A06IOeW0n0110001020101P3O1b0b1W4A0:?NP<P:P9P@P:A06FH^0CP2P:PNA06FMX1:P=PDP8E6A06EAeX0KP=A06EOeX0Jn0110001020101P3O1b0b1W4n0110001020101P3O1b4b1A317;X25R;A4502R0515,251250915;506eW5X36X75P2D@1:23,251252/:3506eX64W3o"). Qed.

Lemma filter_cons_pos : forall (e : word * word) (l : list (word * word)), 0 < bv_unsigned (snd e) -> List.filter vpos (e :: l) = e :: List.filter vpos l.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h01eh11Hh21bh31lp;1p;2p;3p;4p;6g004@j10Tg004ej1@Tg005Cj19Tg005fj28Tg006Fj1?Tg00?Yj35Tg00@6j24Tg00@`j27Tg00A<j26Tg006fj32Tg008Uj33Tg007Aj31Tg008;j2:Tg00AYj2>Tg00B9j4=Tg00:Pj6<Tg0095R0j1;Tg00=T#0#0#0#0#0#0#@R1#9R2/82R3%?3R4g00BTR5f1R69522,41'7g00>9R7g00>YR8P7P4f0R9f3R:A5229,41,65X03R;f2R<523R=533R>P=n0100000020000=14>X27A23;6933<,:4A522<,41R;,65R>A17>8A522:,41R1,75[175;1651=178[1>5;P9C=E<P7P4%;<A2306R7933<R9P7n0100000020000=149eA33<69230=149eW1W3W0o"). Qed.

Lemma filter_vpos_pos : forall (l : list (word * word)), Forall (fun e => 0 < bv_unsigned (snd e)) (List.filter vpos l).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h01lh11Ah22Heh31xh41Hh51Ph61eh71fh81mh91nh:2_Hp;1p;2p;3p;4g004@j12Tg004ej1BTg005Cj1>Tg005fj2<Tg006Fj1:Tg000Gj39Tg00C2j30Tg00CIj3=Tg00?Yj37Tg00@6j26Tg00@`j23Tg006fj34Tg00CkR0j25Tg00DFj4ATg0095R1j18Tg00A<j2;Tg00AYj2@Tg007Aj3?Tg00>9R2f0R3g00>Y3?p=1g00=T#2#2#2#2#2#2#BR4#>R5/<5R6#:g00Ddp4p710R7p-0\3R8f1R9#:R:P0f2R;?993f3R<f4R=?03;P=P9O1[]3R>[A0<39P<P9O1[^3;A9<;9[R?A9=<;\>A=;93P3n2001000000120000000W0W5W1P?^0:^58^17P3P6g00BTR7A7553,64'3X66A4619A461;9063g00EAp4p710R8P2\3R2%:;R:P0A4<;390<9A0=;9P<P;O1#1'5[R?A0<93P;P9O1#1'5A4=<990=;R>[f5R@?0<;P=P<O1#1'5\>P<P;P9P3CAP9n2001000000120000000W0X39W7W1P?^0:^39^72^18P3P6P1P;P=P9O5A06;=%8;#1'5P0A06<@%8<#1A755=,64,37P3f7906@f6#8#1g00E]R@P01;93#113;9[R013931;;9#1R=[13<;\=1@93P9n2001000000120000000X8@W9P0^8@^9@P3P7f89755,64R4P9O31374P3b2b4W2W:P9P3O2n2001000000120000000b2b4W2X66O4b4W0o"). Qed.

Lemma covered_filter_vpos : forall (l : list (word * word)) (z : Z), BackingAlgebra.covered (List.filter vpos l) z = BackingAlgebra.covered l z.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "p'0h02E2h11ch21bi001bh32E1h42Evh51mh61nh71xh81Hh94__p1h:4__x1h;1lh<1yh=2Hah>7__arithh?4__ffh@6__sat1hA8__varmaphB5__withC4__x2hD1zhE2HrhF3Hr0hG2IHhH6__sat0hI1ep&0p;1p;2p;3p;6p;4p;<p;7p;5p;Bp;8g004@j1ATg004ek100Tg005Cj1hTg005fj2`Tg006Fj1WTg006fj3HTg00F;j21Tg007[j1PTg008;j22Tg0095R0j1GTg008Uj3CTg00G\j2BTg00EAj37Tg00I;j2FTg00:Pj6STg00A<j24Tg00IXj28Tg00J4j2jTg00?Yj3@Tg00@6j2<Tg00JTj2eTg00KGj1cTg00@`R1j23Tg00CkR2j2ITg00L0j1RTg00LNR3j1QTg00LlR4j2KTg007Aj3:Tg00MIj3_Tg00Moj1^Tg00NMj4]Tg00O0l<ZTg00OUj6YTg00P>j4XTg00Pej2~Tg00QMj3}Tg00R1j2|Tg00RRj2UTg00S0j1{Tg00SNj1zTg00T9j2uTg00T\j2OTg00U?j7qTg00Ucj1pTg00VEj4NTg00W0j2oTg00WRj2nTg00X>j3lTg00X]j4kTg00YOj26Tg00Ylj2MTg00ZIj2>Tg00Zgj2iTg00AYj2mTg00[Gj1gTg00[ej4VTg00\Cj1fTg00\hj3rTg00]Kj6sTg00:nj5dTg00]gl<vTg00^LlBwTg00_2j7bTg00_Vj6xTg00`:j8yTg000hj3aTg00>9R5f1R6f0R73:p=0g00>YR89:57p=9g00?9R99:57p=Dg00BTR:/87p==g00`^R;g00E]R<P<P<P3P3f5R3f4R=f3R>f2R?P6P7M<vp=\P<P<P<P<P<P<P4P7P6P?P4P>P=P3f6R4f7R@f8RAf9RBMBwp=[P<P6g00a<P7CNp=LP6g00acRCg00bBRDPDg00bbREP7g00cBFbp=EP6PCPDPDPEP7Exp=TP>PCPDPDPEP?P6P7Gyp=JAa?67,<>p=51>?6/F79:5>p=;1M7:p=?1F679:5?p=tg00=TRF#ARG#ARH#A#A#A#ARI$00RJ#hRK/`KRL#WRMPLAHL07RN/161176'0X;M%PL/17,2511N?117?'0%G?P51257RN%G>/07P5%G3/07P5PMP6AHL03RO9CL4POn0100000020000/1@ACL43/1@'0]4P6%G=RO#9P51B7@X1LRP=7L=RQ1B4@RR/F71B7AX1L=7L3,FRRR'0X251B34/FQ,25AHL0=RS97LPRTP>ESACL3SRU97LPACL3=R397LPRP'0e11U41134R3'0eW4%DOP5PQ107RX25P21467RR#D186?RQ[RO187614?6RU#DRV[18?>\V1j67P6n2001000000120000000X<<X7<PO^<<^7<P7P:A@KK4,<JROP6O318O:A@KK@RO,eJ1<JORO#=%cJ,3O'IA@KKA,<JRO#=RV%RGRG%QJRW'KRX,3ORY'I%RIRI,KGRZ,3O,IVR[PVPYPVP7X7<RYPIO1R\,KGR],3Op-0R^/2VA:^VVe9_VVP<P<P1PYP11367R1#^X<<X7<POPO12<OPXP]PYPYPYP<P<g00cb1K67C],2<X5<X6<PGPG12<GPWP\PYPY%Q7,2<X7;PJPI12<IE\M:[M<ZEYP7CXP[1~GI13:GR[%=I13:Z[R;[%=GRYg00dFR\A}GI6UW=%=Z\\^=YP6g00db1|:G'2P[eO1P;g00eHR;#PR[%W;R;1U<6RG%{<RY%z<R\P\PCPDPDPE1u<:RC1O<FRI'L,E\1T\>Fq%pDRDP\1LIC,E\PDP<PCg00f4PICN,E\CJCJ1o\EREP7P?12581n7?#9dAl<:6CkRIb?bAbBX:<X9^%=7/I6186:A:<:?[[^:<^9^P7f=RW9@KK,<JR]/3ZP]P=P4O4b>b@bHb@bFA:<:OP<P:PJPKPKP7C5R:f<RO'6A@KK7,<J,M:R],4O'>X1L=7LBRZPJPKPKf:RXC5RVf;R_'6R`1MV7,4_PZC;XD<PJPKPKPBC5/6XP5PN10`7P5PJPKPKPOC5R`/6W/07f?RZ,6:14Z]'>X1L=7LORVP6f>RaPJPKPKPWC5#?'4RbPVC;]3P6PJPKPKP_C5/6ORO#9%?`,4WRWP5PN10b7RbP5f@R`PJPKPKPZC5#?'4/07R_fBRV,6:14V]'>X1L=7LZRcP8P6PcC;]0P6PJPKPKPaC5#?,4ZRZ#9RdP21667#918?6[Re186716?6#9Rf[18>?\f1i67P6n2001000000120000000X5<X6<Pe^5<^6<P7PJPKPKP`C5R`fAReP=O318`eP2%9R13?6[RR%9URU\113>?\U1m67P6n2001000000120000000X5<X6<PR^5<^6<P7fCRRPJPKPKPVC5#?RVP>O313RVP[P;P<P<1U<?P?%g<CVP?PGCVPYP\P<1O<HRHg00f[%fF,O<RF=r<CCN,E\PDP\1LFH,E\PD1T\=CJCJPEPIb?bAbBX:<XC<X9^%?7,36P=\Q[^:<^C<^9^P7fFR^,6:14^]'>X1L=7LR#9fEPJPKPKfDC5P6P>O5b>b0b8b3b816:e14e]'>X1L=7LaRaP8P8PaC;eW0%DZRZ125aRePaP8P9PaC;eW0n0110001020101P7O1b0b2W3%DOPWP5PNPbP5PcP9P6PcC;^0_P6PePaP9P8PaC;eX0dPePaP9P9PaC;eX0Zn0110001020101P7O1b0b2W3n0110001020101P7O1b3b2A@KKB,<JP7Esb81B7XX1L=7L@R@1BAB;t@ebEb4b8PTP>ES10TPe11S4/03eW4n0110000020101P7O1b4b2ACL?6R?9HL0/1>11?>'0eWGX;MXILP6DdXD<W;o"). Qed.

Lemma vis_premise_filter : forall (l : list (word * word)) (x : Z),
  (forall e, In e (List.filter vpos l) -> ~ (shad (bv_unsigned (fst e)) <= x < shad (bv_unsigned (fst e) + bv_unsigned (snd e)))) ->
  forall e, In e l -> ~ (shad (bv_unsigned (fst e)) <= x < shad (bv_unsigned (fst e) + bv_unsigned (snd e))).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "p'0h01xh12Evh24__x1h31yh42H0h52Hah67__arithh74__ffh84__p1h96__sat1h:8__varmaph;5__with<4__x2h=1eh>1zh?1Hh@2HehA2HrhB3Hr0hC6__sat0hD1bi001bhE1lhF1mhG1np;1p;2p;3p;4p;<p;6p;Bp;7p;8g004@j1:Tg004ej1vTg005Cj1]Tg005fj2VTg006Fj1MTg006fj3DTg00C2j38Tg000hj3?Tg00@6j22Tg00gBj15Tg00IXj24Tg00?Yj37Tg00Ylj2=Tg00@`R0j20Tg00CkR1j21Tg00hWj1@Tg0095R2j1;Tg008;j23Tg007Aj36Tg00DFj4_Tg00i0j4^Tg00B9j4\Tg00A<j2GTg00J4j2YTg00JTj2XTg00KGj1WTg00L0j1FTg00LNR3j1JTg00LlR4j2>Tg00MIj3UTg00Moj1TTg00NMj4OTg00O0l<NTg00OUj6RTg00P>j4STg00Pej2uTg00QMj3tTg00R1j2sTg007[j1rTg00RRj2KTg00S0j1qTg00SNj1gTg00T9j2fTg00T\j2ITg00_Vj6dTg00Ucj1cTg00VEj4CTg00W0j2bTg00WRj2eTg00X>j3aTg00X]j4`Tg00[Gj1hTg00[ej4iTg00iKj6jTg00ioj1kTg00:Pj6lTg00]Kj6mTg00]gl<nTg00^LlB[Tg00_2j7oTg00U?j7pTg00`:j8ZTg00>9R5f0R6g00>YR736p=Ag00?99656p=Eg00BTR8/46p=9g00`^R9g00E]R:P:P:P3P3f5R3f4R;f3R<f2R=f1R>P6M<np=PP:P:P:P:P:P:P4P6P>P=P4P<P;P3f6R4f7R?f8R@f9RAMB[p=QP:P>g00a<P6CCp=BP>g00acRBg00bBRCPCg00bbRDP6g00cBFop=<P=PBPCPCPDP>P6Fpp=HP<PBPCPCPDP=P>P6GZp=Lg00=TRE#:RF#:#:#:#:#:RG#vRH#]RI/VIRJ#MADJ2=98J6A?II>,2HRK#5/4=A7II>,2H,=K#5,0='1#@[^=JA8J6<%;>P51356%;==656P5%;;RK=656A?II3,2HRL#5/4?A7II3,2HRM,=L#5,0?'1#@]1P>%;<RL#AP3P;ADJ2?98J;A8J3@%;3#A'1[A8J;?RN%AKRK'1ADJ2@98J3[PJP2P;P?C_PNPKP<P6C^C\O2W1%ELP11G>6#E14>=[R1146>RL1G=>#ERK[14=<\K1Y>6P>n2001000000120000000X3:X0:P1^3:^0:P6P8PMP>O314M8A7II4RM,XH12HMRM#9%WH,0M'1A7II?,2HR?#9RM%FFR1%JHRK'>RN,0?R2'1%FGRG,>1R3,0?,1MROPMP2PMP6X0:R2PGO1RP,>1RQ,0?p-0RR/3MA6RMMe9UMMP:P:P0P2P010>6R0#TX3:X0:P?P?13:?PNPQP2P2P2P:P:g00cb1>>6CO,3:XF:XG:P1P113:1PKPPP2P2%J6,3:X09PHPG13:GEPM:QM<NERP6CSPO1u1G1081RO%9G1083[R9[%91R2g00dFRPAt1G>UW5%93\P^52P>g00db1s81'3POeO1P9g00eHR9#rRO%M9R91K:>%q:R1%g:R21f:8RP1I:ERE'B,<2P2PBPCPCPDP<Ed5H2%cCR<P21BEP,<2P<P:PPg00f4PECC,<2CLCL1b2DRPP6P=13571e6=#AdAa:8>C`R7b7b:b;X2:X8R%96/1>14>8A6:8=[[^2:^8RP6f<97II,2HRR/03PRP;P4O4b6b9bCb9bBA6:8?P:P8A?IIA,2HRA#5R?f;R4'4R;1=A6#5,04'1#@X>:P:A?II@,2HRA%56,04,1;#@X>:POP9P:1K:=P>%h:CiP1P2PBPCPCPD1I:FRF,BE,<2P:PFg00f[PECC,<25H2EjPPP7b7b:b;X2:X<:11L0g00jP[^2:^<:P6P4P?O2b61=A8%kAElA7II@,2HP6Emb4bAb1b4W1n0110000020101P6O1b1bDW@X=JW?X0:WEo"). Qed.

Section Proj.
Variables (Σ : rtsA) (m : mem).
Hypothesis HA : ART_A Σ m.
Lemma ART_wf : rt_wf Σ.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;1p;2p;3g00jmj1ATg00lIj1@Tg00mcj23Tg00oBj22Tg010_j2?Tg012=j2;Tg013[j2:Tg0157j24Tg016Tj15Tg017nj36Tg019Jj27Tg01:ej28Tg01<@j29Tg01=_j1>Tg01??j3=Tg01@[j3<Tg00Ckj21Tf2f1f0'1'1p=0p,2ΣR0#A%@0R1p,1mR2'312021?021;021:021402%50=612170218021912%>0==123030303030p,2HA3<o"). Qed.
Lemma ART_consts : consts_rep (lay Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;1p;2p;3g00lIj1BTg00mcj2ATg00oBj23Tg010_j22Tg012=j2@Tg013[j2;Tg0157j2:Tg016Tj14Tg017nj35Tg019Jj26Tg01:ej27Tg01<@j28Tg01=_j19Tg01??j3?Tg00Ckj20Tg00jmj1<Tg00B9j3=Tg01@[j3>Tf2f1f0'0'0p=1p,2ΣR0#BR1p,1mR2'AR3130212021@021;021:02%40=512160217021812%90=?12'031313131R2%<01032p,2HA3=3>o"). Qed.
Lemma ART_prim : prim_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g00oBj2ATg010_j2@Tg012=j23Tg013[j22Tg0157j2?Tg00lIj1;Tg016Tj1:Tg017nj34Tg019Jj25Tg01:ej26Tg01<@j27Tg01=_j18Tg01??j39Tg00Ckj20Tg00mcj2>Tg00jmj1<Tg00B9j31Tg01@[j3=Tp,2ΣR0p,1mR1'AR21@01130112011?01%;0R3%:0;41150116011731%80=931'0'0'0'0'0'0'0'0R41>31R31024R4%<01034p,2HA31313=o"). Qed.
Lemma ART_cache : cache_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g010_j2ATg012=j2@Tg013[j23Tg0157j22Tg00lIj1?Tg016Tj1:Tg017nj39Tg019Jj24Tg01:ej25Tg01<@j26Tg01=_j17Tg01??j38Tg00Ckj20Tg00oBj2>Tg00mcj2<Tg00jmj1;Tg00B9j31Tg01@[j3=Tp,2ΣR0p,1mR1'AR21@0113011201%?0R3%:0;91140115011631%70=831'0'0'0'0'0'0'0R41>01R51024R41<31R31054R4%;01034p,2HA3131313=o"). Qed.
Lemma ART_chunk : chunk_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g012=j2ATg013[j2@Tg0157j23Tg00lIj12Tg016Tj1?Tg017nj3:Tg019Jj28Tg01:ej24Tg01<@j25Tg01=_j16Tg01??j37Tg00Ckj20Tg010_j29Tg00oBj2>Tg00mcj2<Tg00jmj1;Tg00B9j31Tg01@[j3=Tp,2ΣR0p,1mR1'AR21@011301%20R3%?0;:1180114011531%60=731'0'0'0'0'0'0R41901R51024R41>01R21054R41<31R31024R4%;01034p,2HA313131313=o"). Qed.
Lemma ART_sec : sec_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g013[j2ATg0157j2@Tg00lIj13Tg016Tj12Tg017nj3?Tg019Jj2:Tg01:ej27Tg01<@j24Tg01=_j15Tg01??j36Tg00Ckj20Tg012=j28Tg010_j29Tg00oBj2>Tg00mcj2<Tg00jmj1;Tg00B9j31Tg01@[j3=Tp,2ΣR0p,1mR1'AR21@01%30R3%20;?11:0117011431%50=631'0'0'0'0'0R41801R51024R41901R21054R41>01R51024R41<31R31054R4%;01034p,2HA31313131313=o"). Qed.
Lemma ART_quar : quar_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g0157j2ATg00lIj1@Tg016Tj13Tg017nj32Tg019Jj2?Tg01:ej2:Tg01<@j26Tg01=_j14Tg01??j35Tg00Ckj20Tg013[j27Tg012=j28Tg010_j29Tg00oBj2>Tg00mcj2<Tg00jmj1;Tg00B9j31Tg01@[j3=Tp,2ΣR0p,1mR1'AR2%@0R3%30;211?011:011631%40=531'0'0'0'0R41701R51024R41801R21054R41901R51024R41>01R21054R41<31R31024R4%;01034p,2HA3131313131313=o"). Qed.
Lemma ART_dep : dep_rep (lay Σ) (dep Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;1p;3p;2g00lIj1ATg016Tj1@Tg017nj33Tg019Jj22Tg01:ej2?Tg01<@j2:Tg01=_j15Tg01??j34Tg00Ckj20Tg0157j26Tg013[j27Tg012=j28Tg010_j29Tg00oBj2>Tg00mcj2<Tg00jmj1;Tg00B9j31Tg01@[j3=Tp,2ΣR0#AR1%@0p,1mR233R312021?021:12%50=412'0'0'0R41602R51034R41702R31054R41802R51034R41902R31054R41>02R51034R41<12R21054R4%;01024p,2HA313131313131313=o"). Qed.
Lemma ART_fs : fs_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g019Jj2ATg01:ej2@Tg00lIj13Tg01<@j22Tg01=_j1?Tg01??j3:Tg00Ckj20Tg016Tj14Tg017nj35Tg0157j26Tg013[j27Tg012=j28Tg010_j29Tg00oBj2>Tg00mcj2<Tg00jmj1;Tg00B9j31Tg01@[j3=Tp,2ΣR0p,1mR1'AR21@01%30R3/21%?0=:31'0'0R4%40=531R51024R41601R21054R41701R51024R41801R21054R41901R51024R41>01R21054R41<31R31024R4%;01034p,2HA31313131313131313=o"). Qed.
Lemma ART_ia : ia_rep Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;2p;1p;3g01:ej2BTg00lIj1ATg01<@j24Tg01=_j13Tg01??j3@Tg00Ckj20Tg019Jj2;Tg016Tj15Tg017nj36Tg0157j27Tg013[j28Tg012=j29Tg010_j2:Tg00oBj2?Tg00mcj2>Tg00jmj1=Tg00B9j32Tg01@[j3<Tf4f3f2f1f03232p=1p,2ΣR0p,1mR1'BR2%A0R3/41%30=@31'0R41;01R51024R4%50=631R21054R41701R51024R41801R21054R41901R51024R41:01R21054R41?01R51024R41>31R31054R4%=01034p,2HA32D1D1D1D13<o"). Qed.
Lemma ART_shadow : shadow_rep (lay Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;1p;2p;3g00lIj1BTg01<@j2ATg01=_j14Tg01??j33Tg01:ej2@Tg00Ckj20Tg019Jj2;Tg016Tj15Tg017nj36Tg0157j27Tg013[j28Tg012=j29Tg010_j2:Tg00oBj2?Tg00mcj2>Tg00jmj1=Tg01@[j3<Tg00B9j32Tf4f3f2f1f03232p=1p,2ΣR0#BR1p,1mR2'AR3%40=312R41@02R51034R41;02R31054R4%50=612R51034R41702R31054R41802R51034R41902R31054R41:02R51034R41?02R31054R41>12R21034R4%=01024p,2HAD1D1D1D1D13<o"). Qed.
Lemma ART_vis : vis_rep (lay Σ) (rtA_allow Σ) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) ["Proj"] "p;1p;2p;3g00lIj1ATg01<@j2@Tg01=_j14Tg01??j33Tg01:ej2?Tg00Ckj20Tg019Jj2;Tg016Tj15Tg017nj36Tg0157j27Tg013[j28Tg012=j29Tg010_j2:Tg00oBj2>Tg00mcj2=Tg00jmj1<Tg00B9j32Tf4f3f2f1f03232p=1p,2ΣR0#AR1p,1mR2'@R3%40=312R41?02R51034R41;02R31054R4%50=612R51034R41702R31054R41802R51034R41902R31054R41:02R51034R41>02R31054R41=12R21034R4%<01024p,2HA32D1D1D1D1D1o"). Qed.
End Proj.

Lemma ART_intro : forall Σ m, rt_wf Σ -> consts_rep (lay Σ) m -> prim_rep Σ m -> cache_rep Σ m -> chunk_rep Σ m ->
  sec_rep Σ m -> quar_rep Σ m -> dep_rep (lay Σ) (dep Σ) m -> fs_rep Σ m -> ia_rep Σ m -> shadow_rep (lay Σ) m ->
  vis_rep (lay Σ) (rtA_allow Σ) m -> ART_A Σ m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h01mh12Σp;1p;2p;3p;4g004@j11Tg004ej1DTg005Cj1;Tg01A6j1ETg00jmj1CTg00lIj12Tg00mcj2<Tg00oBj2:Tg010_j27Tg012=j26Tg013[j25Tg0157j28Tg016Tj19Tg017nj3BTg019Jj2ATg01:ej2@Tg01<@j2=Tg01=_j1>Tg01??j3?Tg00Ckj20Tg00i0j44Tg01AXj2FTf6R0f5R1f4R2f3R3f2R4f1R5f0R6C4C4p=3g01C2g00=T#1#1#1R7#1#1#1#D#;%D7#;#E[%C5%24/<51:34172316121501f7R7/80f8R8#2%98;B7f9R9/A8f:R:/@9f;R;#2/=:f<R<#2%><;?;f=R=#C%2=R>/<<R?1:=<R@17=<RA16=<RB15=<RC18=<RD%9==B><RE1A=<RF1@=<RG1=><RH%>==?><R>'0RI'0RJ'0RK'0RL'0RM'0RN'0RO'0RP'0RQ'0P;P?PQP:P@PPP9PAPOP8PBPNP7PCPMP0PDPLP1PEPKP2PFPJP3PGPIP4PHP>P5P6C4F3F3F3F3F31F=<eUUUUUUUUUUUUW0W1o"). Qed.

Lemma ART_charge : forall Σ m k, ART_A Σ m -> 0 <= k <= credit Σ -> ART_A (chargeΣ Σ k) m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h01Hh12HAh22Hkh34RESTh41Wh51kh61mh72Σp;1p;2p;3p;4g004@j11Tg004ej1FTg005Cj1DTg01A6j1HTg01AXj2CTg00IXj2GTg01DOj1KTg00CkR0j20Tg00jmj17Tg00lIj16Tg00mcj23Tg00oBj28Tg010_j29Tg012=j2BTg013[j2?Tg0157j2<Tg016Tj1;Tg017nj3=Tg019Jj2>Tg01:ej2:Tg01<@j2@Tg01=_j15Tg01??j34Tg01Elj2ETg01GKj4JTg00i0j4ITf2R1f1R2f0R3'0'0p=Af4R4f3R51023,01'0'0p=2g01C2g00=T#1#1#1R6#1#1#1#F#D%F6#D#H[g00E]1C12g00BT/G2%K5,G2'0P21C45P0f5R0#7%60R5/34180419041B041?041<04%;0==541>041:041@54%50=4543AD2D2f6/E4/C0P3f7R4#7f8R5#6R1/34185419541B541?541<54%;5==141>541:541@14%55=4143AD2D2f9R1/E4R6#7%66R7/35186519651B651?651<65%;6==751>651:651@75%56=4753AD2D2P1P4P2P0CJP3CIW3W4P2P3O2n2001000000120000000b0W2W1W5W6W7o"). Qed.

Lemma shad_le_mono : forall x y, x <= y -> shad x <= shad y.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h07__arithh14__ffh28__varmaph35__with44__x1h54__x2h61mh71nh81ph91Hh:2H0h;1xh<1yp;2p;3p;1p;4p;8p;5p;7g00IXj20Tg00Ylj21Tg01Hnj3=Tg004@j12Tg00L0j1LTg01IUj25Tg007[j1>Tg006Fj1<Tg00[Gj1;Tg00S0j1:Tg00SNj19Tg00T9j26Tg00VEj43Tg00W0j2KTg008;j2JTg00WRj2HTg007Aj3GTg00X>j3CTg00X]j4?Tg00@`j2@Tg00RRj2ATg00[ej4BTg00T\j24Tg00Ucj1DTg00`:j8ETg01J2j5FTg00gBj17Tg00_2j7ITf1R0g00acR1g00bBR2P2g00bbR3f0R4g00cBFIp=8g00E]R51004g00Ckf2R6/00f3R7/101160'0[R811641104'01076R9[f4R:/161176'0\9A=604P0n2001000000120000000X85X65X75P8^85^65^75P4g00=TR8#2R9#2#2#LR;,57156;g01JWP7P6P;g00eHR<#>R=%<<R<%;5R>%:5R?%95R@P5g00BTRA,65g00f[165;C3'81K@3RBP4P6g00>9RCg00>YRD'J1H46=GCDdAC5A0C?RDb1b2b31@A;P4b0P=P<P51A56P0P>CBP?P@P1P2P2P3P51458g00a<1459C3,8@R@%D2P@GEPBPDb1b2b3X45X5510401006[^45^55P4P7P:P6O3b0DFO4b:%76%70'0eW9X<5W;o"). Qed.

Lemma stk_sub : forall (m : mem) lo hi lo' hi', stk asegs m lo hi -> lo <= lo' -> hi' <= hi -> stk asegs m lo' hi'.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_rep ()) [] "h06__sat4h14__x1h24__x2h31ah41bh52Hah67__arithh74__ffh86__sat3h98__varmaph:5__with;2H0h<4__x3h=4__x4h>4__x5h?1Hh@2H1hA2H2hB2HbhC2HxhD2hihE3hi'hF2lohG3lo'hH1mp;1p;4p;2p;3p;7p;8g004@j18Tg004ej1RTg005Cj1KTg01A6j1VTg01Kkj4FTg00L0j1LTg00Llj2ZTg00@`j24Tg01M@j1ITg01NRj3?Tg00Ucj1GTg007Aj31Tg00hWj1>Tg01OOj3<Tg01Pbj2_Tg01QDj2;Tg00CkR0j25Tg00IXj20Tg00Pej2\Tg00QMj3[Tg00R1j2YTg008;j2JTg01Q^j1ATg01R=j2:Tg01Rfj39Tg01SOj2DTg007[j1XTg008Uj3CTg006Fj1WTg00RRj2BTg00[Gj1UTg00[ej4@Tg00S0j1TTg00SNj1STg00T\j2=Tg00T9j2HTg00W0j2dTg00WRj2cTg00X>j3bTg00X]j4aTg00\Cj1PTg01T;j3`Tg00VEj4ETg00i0j4NTg00_2j7QTg00`:j8^Tg00U?j7]Tg00BTR1f0R2'0p=7f2R3f1R4'0/52p=3P3g00acR5g00bBR6P6g00bbR7g00E]R8P4g00a<P2CEg00cBR9FQp=2f3R:P5P6P6P7P3P4P2G^p=6P4P5P6P6P7P2P9FQp=OP3P5P6P6P7P4P2F]p=Mg00=TR5#8R9#8R;#8R<#8#8#8R=#RR>#K%R<#KR<#VR?[g01T^R@f4RAP:P3CFP0%7A%L9RB%L=R='ZRCf5RD142A732f7RE%I4RF5?@%G<RG51?#>f8RH%I3RI5<@1_<2RJ51?X4<,;<'5[^3853:10D:RK10:DP@PHPDPACF[[P2f6RL#7142E93H2f:RM=?@F=1?G#>f;RN=<@I=1?JX4<,;<'5[^3893LCP010ECf9R0142H732A?@NF=1?G#>f<RO=<@I=1?JX4<,;<'5[^38100E10E0P@POP0PHCF[[P2100C142N93O2f>=?@F=1?G#>f?R0=<@I=1?JX4<,;<'5[^3810OM10MO%7O10NCRMf=142O732ROfARH=?@F=1?G#>fBRG=<@I=1?JX4<,;<'5[^38R<'51\B=RJ141BR?%7=141C[RI[R@%7BRFg00dFRPA[B=4UW5R=%7C\P^5FRFP4g00db1Y1B'JP?eO1R?PIg00eHRPg01V=RQ#ARR#ARS,:8RT1:8R1:8QRQ598RR598g01V\RU'D%XPRV3CRW%WPRXP81B83RYP4%U8RZC@%T8R[%S8R\1=89R]1=85R^52\%G6R6P\1H81R_=2\]P6A2\_^C6C61d\7R7P2P3g00>9R_g00>YR`'J1c23=1_`dAb814CaR1b7b9b:X18X281042%73R`P`[[^18^28P2PGf@PDPNO4b6b0b8b0PMP<PJP@P=PFP?PIPWPXP8PZP4PYC@P[P\%P5,=8R592\^P6P\1H8B=`8>R>92\5P6A2\^>C6C6P7P1b7b9b:X18X281024103CRCPC[[^18^28P2PHP0PAPEO4b6b0b8b0PAP4PJP@P=PFP?PI%ASRS,:8A98TQ598/DU%AS,:8=98R/DU=CPV5CPPXP8P81B8AP3PZC@P4P81B8DP:PZC@C@P[P\1=8;R;=2\]P8P]g00f[R[%P9,=8R9CE,O\5M\P6P\A2\95P6P\A2\^;P6A2\^]P8P]P[P5CE,O\5M\C6C6C6P7P1b7b9b:X18X28X<8X=8X>8144A93:4103D14AD93:A[\K[^18^28^<8^=8^>8P2PHPGfCPDfDPAPLPEO8b6b0b8b0O2XCOX38CNCNWBW5W?WAP4P2O2n2001000000121000000W;W@P4P2O2n2001000000121000000W;XE8XG8XD8XF8WHo"). Qed.

Lemma shw_user : forall SB c r m, 1 <= c <= 31 -> reg_wf c r -> shw_rep SB c r m ->
  stk asegs m (shad (rb SB c)) (shad (rb SB c + r_muser r)).
Proof.
  intros SB c r m Hc HW [H _].
  pose proof (reg_wf_muser c r Hc HW) as [_ Hu].
  rewrite Z.min_l in H by lia. exact H.
Qed.

