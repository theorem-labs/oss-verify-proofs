(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/A/RT_freeN.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 4 of its 37 lines of code are new or changed and 211 lines of the source are left out. *)



From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit R_sizeclass R_cache_defs R_prim_defs
  R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc
  R_quar_defs R_qput R_qenqueue R_qenqueue_N R_qenqueue_F R_qenqueue_M R_qenqueue_MF R_asan_free R_prim_kit R_refill
  RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate RT_freeA RT_freeA2
  RT_freestmt RT_freeC RT_freeD RT_freeF RT_freeG RT_freeE RT_freeH RT_freeI RT_freeJ RT_freeK RT_freeL RT_freeM
  RT_refillstmt RT_refillst RT_refillwf RT_rfkit RT_refillrun RT_count RT_refill RT_sys_stmt.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_freeN () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A<RT_freestate6free_pC56Stdlib6ZArith6BinInt1Z8eqb_specC56Stdlib6ZArith6BinInt1Z3eqbI47Corelib4Init9Datatypes7reflect00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state2prK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state4ckst03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;RT_malstate7upd_regC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state7r_muserC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state5r_mfaI47Corelib4Init5Logic3and00K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state4r_stC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Arr3updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state4r_flK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state5regst01C47Corelib4Init5Logic8eq_ind_rC47Corelib4Init5Logic3notI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state3secC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state8sec_nresC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_freeK<rt_eager_extI47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state4rtsA00I47Corelib4Init9Datatypes3nat00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A<R_depot_defs5depot00I47Corelib4Init9Datatypes4bool00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state5regst00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state4ckst00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state5secst00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition mf_post (Σ : rtsA) (c : Z) (i : nat) (n : Z) (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms => exists (tr : list Z) (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m5 : mem) (jf : list byte),
    ms = refill_entry_st (Z_to_bv 64 qenq_refill_ret) (Z_to_bv 64 (bv_unsigned sp + -2208 + -64)) gp t0' t1' t2'
           (Z_to_bv 64 (pc_addr (l_T (lay Σ)) 24)) (Z_to_bv 64 (cacheT (l_T (lay Σ)))) a4' a5' a6' a7'
           (Z_to_bv 64 (p_abeg (l_SB (lay Σ)) c i + rz_size n - 16)) (Z_to_bv 64 (qcacheT (l_T (lay Σ)))) (Z_to_bv 64 (bv_unsigned sp + -2128))
           (Z_to_bv 64 n) (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc (l_T (lay Σ)) 24 m5
    /\ ARTc (free_p Σ c i n (p_abeg (l_SB (lay Σ)) c i + rz_size n) (fst (depot_put (dep Σ) tr))) m5
    /\ (In tr T_MAIN /\ (1 <= length tr <= 5)%nat)
    /\ mem_inv asegs m5 /\ wmono asegs m m5 /\ stk asegs m5 lo (bv_unsigned sp + -2208 + -64)
    /\ rt_pres (live_remove (p_abeg (l_SB (lay Σ)) c i + rz_size n) (live Σ)) (frames Σ) (bv_unsigned sp) m m5
    /\ icpt_frame m5 (bv_unsigned sp) ra s0 s1 s2 s3 s4 s5
    /\ qput_frame m5 (bv_unsigned sp + -2208) (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 0x56c00)
         (Z_to_bv 64 (bv_unsigned sp)) (Z_to_bv 64 (p_abeg (l_SB (lay Σ)) c i + rz_size n - 16 + 16)) (Z_to_bv 64 0x56b90) (Z_to_bv 64 1)
         (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) s6
    /\ rw_cells asegs m5 (bv_unsigned sp + -2208 + -64)
         [CB 8 jf; C8 (Z_to_bv 64 (p_abeg (l_SB (lay Σ)) c i + rz_size n - 16)); C8 (Z_to_bv 64 (l_T (lay Σ) + 208));
          C8 (Z_to_bv 64 (bv_unsigned sp + -2128)); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 (l_T (lay Σ) + 80)); C8 (Z_to_bv 64 QUAR);
          C8 (Z_to_bv 64 0x39d90)].

Lemma rt_eager_fp : forall Σ c i n p D', rt_eager (free_p Σ c i n p D') = rt_eager Σ.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_freeN ()) [] "p'0h02k'h12D'h22_Hh31bi001bh41ch51ei011eh61ih71ni021nh81ph91ri031rh:2Σp;6p;2p;1p;3p;4p;5g0000j6:Tg001Kj2GTg001mj26Tg002JR0j2FTg002mj23Tg004@j19Tg005Wj38Tg0072j11Tg008Jj12Tg009`j25Tg00:;j24Tg00:Uj47Tg00;0j1ETg00<Ej4DTg00=Vj1CTg00>kj4@Tg00@Cj6?Tg00@aj1>Tg00A:j1=Tg00AZj1ATg00Bnj1BTg00DGj5<Tg00Edj3;Tg00F>R1f1R2f0R33;p=0g00F\g00H3g00HRf5R4P4f4R5f3R6f2R7P2P3E:1G3410341634'Ff6R8,62g00InR9P0f7R0,07P9g00JNP2f:R9f9R:'3R;f8R<%90R038R=1395R>n0100000020000R?#1%1>R@'0%2?%2>R>'0'5P2106<R?P1P:f;RA/39%9<78:R:#113A3RA#1'0%2:%2A'0'5X01%1;RA/0A%2;R:/0:141A141:C7PAP:g00Kf%E;P<P0CD%C;C@R;#1/0A%2;/0:'5e%1=/0A%2=/0:'5eP5P3E?W5P3O1%>?10@@10>>141@141>C7W2P3O1n10210010300021010110102b3b9P8P4P5P6P7P2E:/33R2#11383R8#1'0%22%28'0'5eX01g00M=#=%A4'4%B4,41D<W1X81X71W6X41W:o"). Qed.

