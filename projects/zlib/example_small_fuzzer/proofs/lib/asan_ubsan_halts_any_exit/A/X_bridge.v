(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import CatSim ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode RelSpec RzCPS NodesA NodesA_wv.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_X_bridge () := "C47Corelib7Classes9Morphisms6ProperC47Corelib7Classes?RelationClasses9ReflexiveC47Corelib7Program6Basics4flipC35stdpp7tactics<f_equal_helpC46Stdlib5LogicHFunctionalExtensionalityIfunctional_extensionalityC47Corelib7Classes9MorphismsKrespectful_per_obligation_1C46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib5Lists7ListDef3mapc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A8X_bridge2TTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree9itree_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree5ebindC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg8wr_indexC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg5t_altC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic6eq_indI:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree3Exc3exc00I47Corelib4Init9Datatypes4list00K47Corelib4Init5Logic2eq01K:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree3Exc3exc01K:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree3Exc3exc02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C46Stdlib5Lists4List6concatC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4eff0K47Corelib4Init9Datatypes4list02K4ELinuxProcessSemantics?LinuxProcessSem5State5event02K47Corelib4Init9Datatypes3nat02I47Corelib4Init5Peano2le00C47Corelib4Init9Datatypes6lengthI47Corelib4Init5Logic3and00C47Corelib4Init6Specif9proj1_sigC47Corelib5Lists7ListDef6firstnC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg6t_emitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes6efferrK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree5itree02I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree5itree00I47Corelib4Init5Logic2eq00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree5itree01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree4bindI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem5State5event00I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree4respK47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes3nat00K47Corelib4Init9Datatypes3nat01C4ELinuxProcessSemantics?LinuxProcessSem5State6ENOTTYI47Corelib7Numbers7BinNums1Z00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A8X_bridge3tokC47Corelib4Init5Logic9False_indK47Corelib4Init9Datatypes4list01K47Corelib4Init5Logic3and01C46Stdlib5Lists4List2InI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS3ASTI47Corelib4Init5Logic2ex00K4ELinuxProcessSemantics?LinuxProcessSem3Run6config01C4ELinuxProcessSemantics?LinuxProcessSem3Run9cfg_modelC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS5macctC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS3HIDC4ELinuxProcessSemantics?LinuxProcessSem3Run6cfg_msC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct8restrictC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS2HZK47Corelib4Init5Logic2ex01I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS:mat_stableC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS5nretAI47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_lookupK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6NodesA7AST_offC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct>H_off_segmentsK47Corelib4Init9Datatypes6option01I4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome00K4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS6io_effC4ELinuxProcessSemantics?LinuxProcessSem5StateGsyscall_effect_accessesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib9NodesA_wvBwritev_at_transferK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C45stdpp9bitvector;definitions4BvWfK45stdpp9bitvector;definitions2bv01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes;iovec_bytesC47Corelib4Init9Datatypes3sndC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z2leC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memC47Corelib4Init5Peano2ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atI46Stdlib5Lists4List7Forall200I47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC56Stdlib6ZArith6BinInt1Z3mulC46Stdlib5Lists4List<Forall2_implC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes=iovs_ok_of_atC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<ms_read_byteC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes6iov_okC46Stdlib5Lists4List>Forall2_lengthC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall5w_is0K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes7at_nodeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4aregC4ELinuxProcessSemantics?LinuxProcessSem3Run9sys_inputC4ELinuxProcessSemantics?LinuxProcessSem5State6in_argC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall4fd32C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs9ReadWrite;writev_specC4ELinuxProcessSemantics?LinuxProcessSem5Specs<syscall_specC47Corelib7Classes9Morphisms?eq_proper_proxyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7RelSpec?syscall_spec_66C47Corelib4Init5Logic3iffC47Corelib7Classes?RelationClasses;reflexivityC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC45stdpp9bitvector;definitions;bv_unsignedK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega7EnvRing5PExpr01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall7fd32_idC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes8in_a2_siC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes8in_a1_siC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes8in_a0_siC56Stdlib6ZArith6BinInt1Z6moduloK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula03C56Stdlib6ZArith6BinInt1Z9mod_smallC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs9ReadWrite8iovcnt32C4ELinuxProcessSemantics?LinuxProcessSem5State6in_memC4ELinuxProcessSemantics?LinuxProcessSem5State=import_iovecsK4ELinuxProcessSemantics?LinuxProcessSem5State:iov_import01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes;bytes_at_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes8bytes_inC46Stdlib9micromega;ZifyClasses;rew_iff_revK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5NodesFimport_iovecs_bytes_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes>wa_unsigned_idC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes9in_mem_siC4ELinuxProcessSemantics?LinuxProcessSem5State:iovs_totalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes=iovs_total_okC4ELinuxProcessSemantics?LinuxProcessSem5StateFimport_iovecs_accessesK4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01C4ELinuxProcessSemantics?LinuxProcessSem5State<with_copyinsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS7vm_sameC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct<ranges_avoidC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7RelSpecHwritev_chan_zero_outcomeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6NodesA<vm_same_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6NodesA?io_eff_mkEffectC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6NodesA>io_eff_copyinsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3mrdC46Stdlib5Lists4List9nth_errorC47Corelib4Init3Nat3mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5NodesBlength_iovec_bytesC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib9NodesA_wvLimport_iovecs_accesses_avoidC47Corelib4Init9Datatypes3appC46Stdlib5Lists4List9app_nil_rC4ELinuxProcessSemantics?LinuxProcessSem5State;eff_copyinsC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_writesC4ELinuxProcessSemantics?LinuxProcessSem5State>write_accessesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6NodesA=nretA_copyinsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6NodesA9ast_node1C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingC47Corelib4Init9Datatypes3fstC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_romC46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08C47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismK46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkappI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00I4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem5State<MAX_RW_COUNTC56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205C47Corelib7Classes?RelationClasses>iff_TransitiveK46Stdlib9micromega=RingMicromega3Op201C56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC56Stdlib6ZArith4Znat5Nat2Z6inj_ltK47Corelib4Init5Logic4True01I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes4bool01C4ELinuxProcessSemantics?LinuxProcessSem5State9TASK_SIZEI4ELinuxProcessSemantics?LinuxProcessSem5State<SyscallInput00C47Corelib7Classes?RelationClasses=iff_ReflexiveK46Stdlib9micromega:ZMicromega;ZArithProof01I4ELinuxProcessSemantics?LinuxProcessSem5State:iov_import00I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00C46Stdlib9micromega8ZifyInst7Inj_Z_ZC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree4implC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree5epostI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg8realizes00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A8X_bridge:AST_unpackC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS7ast_evtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree4nretc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A8X_bridge;ast_writev0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib9NodesA_wv:ast_writevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib9NodesA_wv5wnodeK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node02K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node03K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node04K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6NodesA9ast_ioctlK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node07K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node08K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node09K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node0:K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node0;C56Stdlib6ZArith4Znat5Nat2Z8inj_succK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node06".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Fixpoint TT {X : Type} (t : itree node (exc X)) (T : X -> TSet) : TSet :=
  match t with
  | Ret Unr => fun _ => False
  | Ret (Ok x) => T x
  | Vis n k =>
      match n with
      | NWritev fd bufs =>
          match concat bufs with
          | [] => TT (k (eff0 (Z_to_bv 64 0))) T
          | b :: bs => t_alt (fun i : wr_index (b :: bs) =>
                         t_emit (map (WriteEv (Z_to_bv 64 fd)) (firstn (proj1_sig i) (b :: bs)))
                                (TT (k (eff0 (Z_to_bv 64 (Z.of_nat (proj1_sig i))))) T))
          end
      | NIoctl fd req => TT (k (efferr ENOTTY)) T
      | _ => fun _ => False
      end
  end.

Fixpoint tok {X : Type} (chans : list Z) (t : itree node (exc X)) : Prop :=
  match t with
  | Ret Unr => False
  | Ret (Ok _) => True
  | Vis n k =>
      match n with
      | NWritev fd bufs => In fd chans
          /\ (concat bufs = [] -> tok chans (k (eff0 (Z_to_bv 64 0))))
          /\ (forall i, (1 <= i <= length (concat bufs))%nat -> tok chans (k (eff0 (Z_to_bv 64 (Z.of_nat i)))))
      | NIoctl fd req => In fd chans /\ tok chans (k (efferr ENOTTY))
      | _ => False
      end
  end.

Lemma TT_ebind : forall {X Y} (t : itree node (exc X)) (f : X -> itree node (exc Y)) (T : Y -> TSet),
  TT (ebind t f) T = TT t (fun x => TT (f x) T).
Proof.
ltac2:(KReplay.run1 (kr_t_X_bridge ()) [] "p'0h01xi001xh11ih21ri011rh32fdi022fdh44addri034addrh53leni043lenh61ni051nh74proti064proth83reqi073reqh91th:2IHh;1Th<1Xh=1Yh>1bi081bh?2bsi092bsh@3bufi0:3bufhA4bufsi0;4bufshB4codei0<4codehC5counti0=5counthD1fhE5flagsi0>5flagshF1khG1li0?1lhH4pathi0@4pathi0A1ai0B1ep;1p;3p;2p;4p;8p;5p;6p-1R0p10000p4p710p9P0p1000Sp4p710p9P0p1001?R1p4p710p9P0P1p4p7210p9P0P1p4p73110p9P0g001]R1p4p710R2p9P0P1p4p7210R3p9P0g002:R4p4p7210R5p9P0p1003<p4p710p9p10044p4p710p1004Qp4p710R0p8p1004op4p70R6g005]R7p4p7210p8P6P2p8P6P3p8P6P5p8p200R5g0069R6p4p710R3p8P5g007RR8p4p7210p8P5g0091R9p4p7210p8p201R:P3p8P:P9p4p73110p8g00:LR3p4p711R;P2p8P;P4p4p710p8P;g00;lR;p4p710p8p100=Ip4p7210R2p100>5p4p710p8P2P0p8g00>QR0j11TP6j30Tg00@0R6j1@Tg00@Pj2<Tg00@jj19Tg00BIj2ITg00Chj16Tg00DMj1BTg00Dkj1ETg00ENj2YTg00Eij2:Tg00FOj1DTg00Gij3?TP3j1VTg00HIj1>Tg00I?j1UTg00I^j2ATg00J8j2OTg00JXj2NTg00K3j3MTg00KSj3LTP7j4=Tg00L2j1KTg00LRj25j1GTP;j2;j1HTg00N0j1JTP1j8CTP4j5FTg00OLj4PTP8j6QTg00Pij2RTP9j5STg00RFj3TTg00R`j3XTg00T=j5WTg00UWR9f0R8'Rp=2P9f3R4f2R1f1R;P8DSp=7g00W3R7?T;8p=3AX9;8p=4P9P4P1P;P8DWp=8%1;#2%11#2\1P7\1P9f4R3#1R2%22f5R<P3P8P1C7=03;P4P8O1=0<1X0<R=90<8'3W9P0P<f6R>P<%1>R?/48R@P4C7=0<1P3P8O1=0>4RAX0>90>@'3P8g00XOR@#@g00YEURB,<7RCP<P3%1<%9<'4RDP1C7=03;A0<D='3e1<7Af7RAP>%1ARD1IA8'4R=P3C7=0>4P<P8O1=0A3X0ARE90A='3eX0>P8O1n10110B0002001010AX22g00YbR2%2?[PAP>P;P8O1R?P3C7=0>4A0A?E'3\2P9P9P7P8P6g00[<#6#6#6R2#B#ER?P71Y?8R=f9RFf:RG#1RH%1FRIP3%62#6#6#BR2g00[a':#DRJO1RKP0f;RL%1L#2P8%9G,4HPFP8O1n1011010002001010AX2HRMC8;0>A??;8#VRNP?P@1:23#>g00\?ROg00\^#U/A8A??41,O?,A8'NX6O;M8ROA??1;5L?RPC=RQf<RRf=RS#1RT%1RRUPA%KO,:2#DROO1RVP0f>RW%1W#2P8%9S,4TPRP8O1n1011010002001010AX2TRXC8;0F'5X1N';n10110000020020108109PBPBPBPHPIP3g00]=#JO1RIPMC8=0F>PBPBPBPBPBPBn01105000;2110210;1010@3010210:10=1010220102107001010<101074010310410610>2010310430103104106P9P7P8P6P?P7P=f8P8O1=0GAX0GRM90GKPLP8O1=0SGX0SRK90SV,5QX1N,;Nn10110000020020108109PBPBPBA0GIMPBPBPBPBPBPBn01105000;2010210;1010@3010210:10=1010220102107001010<101074010310410610>2010310430103104106'3P1g00^2RB%@?RM#@P=PMP6P?P6P?P7P8PTPUPAPJO1RUPXC8=0RFP?P@1:2>#>PPC=RFf?RXf@RT#1R=%1XPGPOO1RGP0fARQ%1QRV#2P8%9T,4=PXP8O1RXn1011010002001010AX2=C8;0R'5X1N,;Nn10110000020020108109P6P?P7P8A0SUKPWP8O1=0TSX0T90TG,5FX1N,;Nn10110000020020108109'3P8P<PJO1P7\NRJP7%HNR<P<P?P@1:2A#>PPC=RPPVP=PLPOO1ROP0fBR0%10#2P8%9Q,4VPTP8O1n1011010002001010AX2VC8=0TSRT'5X1NRSA0QXWX0Q90QORO,5PX1NRQP7\J/<<PNP7PSPQP7P7%GPRPPPPTPOP7\7/<PPGGCX1NDFGCX?MX>?P;P8O2n10110?0102002110810?bGWAW3P;P8O2PCXHMP8O1PCXCBX@BX3BP1P;P8O3PCX3BP8O1PIX8BX3BP;P8O2PCPCXBBP8O1PCX8BP8O1PCXEBX7BX5BX4BP4P1P;P8O4PCX5BX4BP;P8O2PCX7BX5BX4BP1P;P8O3n01105010;2110210;1010@3010210:10=1010220102107001010<101074010310410610>2010310430103104106PAP>P9PDP1P;CPR;P3C7=0>4A0A;E'3eW:WFX69P1EQW;WDW9X=:X<5o"). Qed.

Lemma tok_ebind : forall {X Y} chans (t : itree node (exc X)) (f : X -> itree node (exc Y)),
  tok chans t -> (forall x, tok chans (f x)) -> tok chans (ebind t f).
Proof.
ltac2:(KReplay.run1 (kr_t_X_bridge ()) [] "p'0h02Hth11ih21ri001rh32fdi012fdh44addri024addrh53leni033lenh61Hh73Hfdh84proti044proth93reqi053reqh:1th;1xh<1Eh=2H0h>2H1h?2Hfh@2HihA2IHhB1XhC1YhD3bufi063bufhE4bufsi074bufshF5chanshG4codei084codehH5counti095counthI1fhJ5flagsi0:5flagshK1khL1ni0;1nhM4pathi0<4pathi0=1ai0>1ep;1p;3p;2p;4p;7p;5p200R0g00^PR1p4p710R2p8P0g007RR3p4p7210p8P0g00T=R4p4p7210p8P0g0091R5p4p7210p8p201R6P2p8P6P4p4p73110p8P6P5p4p73110p8g00@0j1>Tg00>QR2j11TP1j30Tg00_jj2NTg00BIj2ATg00OLj4@Tg00Chj1:Tg00DMj1?Tg00Dkj1RTg00ENj26Tg00`Ij1QTg00RFj38Tg00Eij2ETg00FOj1DTg00I?j1PTg00I^j2CTg00L2j1MTg00JXR1j22Tg00N0j1LTg00`ij4=TP3j7KTg00Pij2ITP5j5JTg00R`j3BTg00@jj1HTg00aDj3GTg00J8j2OTP4j5FTg00UWR4f0R5'Ip=3P4f3R3f2R7f1R8P5DJp=;AB485p=<%H59B48p=4g00^2R9?G85p=71O85,C7,23p=9f5R:f4R;P4P3P7P8P5DF30p=5%>9%17#3%13#3\3A0;78P7P5O1R<90:;^;:P4f6R=#1R>%3>f7R??0:5f8R@P?P8P;C;90?=]0W:P2P?%1@RA/<590@=f9RBP@%1BRC/<8P:C;90@?]0P5%1?/4?90?:g00YERD/N5REP@P?14A@P;C;90?=eW01AB5,<C90B?P;P8O1f:RFPB%1FRG1AF8'<P=C;90B@eW0X;@P5O1n10110>0002001010=X2>g00YbR>%3A[P8P5O190B?PFPBP7P8O1P=C;90B@]0\>P4PCP7P8C@90B?P4P4p-0RCP5f;R>,78RAg00[<#:#:#:RH#?#RRI#>RJ16I5%QIRK38RLf>RMf<RNP=%:H#:#:#?RHg00[a'E#DROO130[g00\?RPg00\^#P/C5RQP5PI16I8RRC9RSf?RTf=RUP?%M8,EH#DRHO130[]1'2'2PDPDPDP:g00]=#LRVO190U>,2APDPDPDPDPDPDn0110;000;201011071010<3010110610910101201011050010108101054010210310410:2010210330102103104P4PCP8178NRCPMPU%1TRA%1MRWP?POO1RXP2f@RY%1YRZ#3P514ATPUP5O1n1011000002001010=X2AE5\LPTPMPZPAP@PHO1R[P2fAR\%1\R]#3P514ZYPMP5O1n1011000002001010=X2ZR^E5\S^1P'2'2PDPDPDPUPNPW%1UP=PVO1R_P2PT%3AP514WMPNP5O1n1011000002001010=X2WE5,2CPDPDPDPDPDPDn0110;000;201011071010<3010110610910101201011050010108101054010210310410:2010210330102103104]0P3%>JA0TUX\LA0YM[\S^1P'2,2CP1177URSA8JRKP@POO190YM[PQP5PI16I7RRC9PBPHO190\T[^1P'2173MR[A8JRKPYPTP]PZPBPOO1P2fBRR%1RRL#3P514]\PTP5O1n1011000002001010=X2]E5[PQP5PI16I3C9P\PYPLP]PFPHO1P2fCR]%1]RX#3P514LRPYP5O1n1011000002001010=X2LE5[^1P'2'2P517;TRW16I;=8JKP>POO190]\[PQP5PI16I:R;C9fDR`PNPHO170R[^1P'2P1A8J;KPNPOO190`R[PQP5PI16I=R;C9fERaPUPHO170][^1P17?RA8J;KP`P]%1aR;%1`RbPUPOO1P2fFRc%1cRd#3P514;aP]P5O1n1011000002001010=X2;E5[PQP5PI16I?ReC9PaP`PdP;PMPHO1P2fGR;%1;Rf#3P514dcP`P5O1n1011000002001010=X2dE5[^1P'2'2P5A8JeKPMPOO190c`[PQP5PI16IBReC9fHRdPYPHO170c[^1P17FaA8JeKReP;Pc%1dRKPfPYPOO1P2fIRf%1fRa#3P514KdPcP5O1n1011000002001010=X2KE5[RcPQP5PI16IFC9RIPdP;PaPKP\PHO1P2fJRK%1K#3P514afP;P5O1n1011000002001010=X2aE5[^1PRa'2P:PcPaPTPOP<O2X<ePYPHP7P8P5O2O2X@IX1PC=C=W>W=P8P5O2n2001000000121000000W6W7P8P5O2n2001000000121000000W0WEX39P8P5O2PEX0DRDXMJP5O1PDXH9XD9X39P7P8P5O3PDX39P5O1A0MN_,2CP1PSP?PVO190TUPTPMPZPAP@PVO1P^E5,2[P5PFPVO190RY17=\PRP\PXPLP>PVO1P2P`%3bP514X]P\P5O1n1011000002001010=X2XE5P8PFPVP5O2C=W6X7WP8P5O2n2001000000120000000W0X99X39P8P5O2PDPDXG9P5O1PDX99P5O1PDXJ9X89X59X49P3P7P8P5O4PDX59X49P8P5O2PDX89X59X49P7P8P5O3n0110;010;211011071010<3010110610910101201011050010108101054010210310410:2010210330102103104P5O1PFPBP4PGP3P7C@P=C;90B@eW0WAWKXL4P3P8FKW?W0WIW:WFXC6XB0o"). Qed.


Lemma writev0_node_char : forall L (H : word -> bool) m mo fd bufs iovs,
  wv_facts L H m fd bufs iovs ->
  concat bufs = [] ->
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel (Z_to_bv 64 fd)) ->
  ms_svc_pending m = Some (Z_to_bv 64 66) /\
  exists CA,
    (forall o, syscall_spec (sys_input L m (Z_to_bv 64 66)) mo o <->
       o = Monad.Ok (with_copyins CA (mkEffect (Z_to_bv 64 0) [] [])) mo []) /\
    ranges_avoid H CA.
Proof.
  intros L H m mo fd bufs iovs (Hat' & Hiov & Hvisa & HF) Hnb Hfdl.
  pose proof Hat' as (Hsvc & Hfd & Ha0 & Ha2 & Hcnt & Htot & Hrom & Hiotop & _).
  unfold MAX_RW_COUNT in Htot.
  assert (Hbufs : Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                               bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                               bytes_at L (ms_mem m) (bv_unsigned (fst iov)) bs) iovs bufs).
  { eapply Forall2_impl; [|exact HF]. intros iov bs (Hl & Ht & Hb & _). auto. }
  destruct (iovs_ok_of_at L _ _ _ Hrom Hbufs ltac:(lia)) as [Hok HlenT].
  pose proof (Forall2_length Hbufs) as Hleq.
  assert (Hw : w_is0 (Z_to_bv 64 fd) = false) by (destruct Hfd as [-> | ->]; reflexivity).
  set (i := sys_input L m (Z_to_bv 64 66)).
  assert (Hsp : forall o, syscall_spec i mo o <->
            writev_spec (Z_to_bv 64 fd) (areg m 11) (Z_to_bv 64 (Z.of_nat (length iovs))) i mo o).
  { intros o. subst i. rewrite syscall_spec_66 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha2, Hleq.
    rewrite fd32_id by (rewrite unsigned_lit; destruct Hfd; lia). reflexivity. }
  assert (Hcnt32 : iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs))) = Z_to_bv 64 (Z.of_nat (length iovs))).
  { unfold iovcnt32, abi_low32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. }
  assert (Himp : import_iovecs (in_mem i) (areg m 11) (iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs)))) = ImpOk iovs).
  { rewrite Hcnt32. subst i. rewrite in_mem_si. rewrite <- (wa_unsigned_id (areg m 11)).
    pose proof (bytes_at_in _ _ _ _ Hrom Hiov) as Hin.
    apply (import_iovecs_bytes_in iovs bufs); [exact Hin| exact HlenT| lia | unfold TASK_SIZE; lia | unfold MAX_RW_COUNT; lia]. }
  assert (Htotal : iovs_total iovs = 0).
  { rewrite (iovs_total_ok _ _ _ Hok), Hnb. reflexivity. }
  set (CA := import_iovecs_accesses (in_mem i) (areg m 11) (iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs))))).
  split; [exact Hsvc|]. exists CA. split.
  { intros o. rewrite Hsp. exact (writev_chan_zero_outcome _ _ _ i mo o (Z_to_bv 64 fd) iovs Hfdl Hw Himp Htotal). }
  subst CA. rewrite Hcnt32. rewrite <- (wa_unsigned_id (areg m 11)). pose proof Hiov as (Hb0 & Hb1 & _).
  rewrite length_iovec_bytes in Hb1, Hvisa.
  apply import_iovecs_accesses_avoid; [lia| lia| lia|]. intros k Hk. apply Hvisa. lia.
Qed.

Section Rules.
Variable segs : list Segment.
Variable segtop : Z.
Hypothesis Hwx : wx_segs_nowrap segs.
Hypothesis Hsegs : segs_below_b segs segtop = true.

Lemma AST_unpack : forall A Pm PM c, AST segtop A Pm PM c -> exists ms, Pm ms /\ AST segtop A (eq ms) PM c.
Proof.
ltac2:(KReplay.run1 (kr_t_X_bridge ()) ["Rules"] "p'0h02msh11Hh21Ah32H1h42H2h52H3h62H4h72PMh82Pmh91ci001ch:2moi019cfg_modeli026cfg_msp;2p;1p;5p;3p;4g00a[j2@Tg00@0j1?Tg00b;j53Tg00RFj2;j3>Tg00JXR0j20Tg00cTj29Tg00cnj21Tg00dcj12Tg00eYj3:Tg00g4j25Tg00hMj17Tg00i@j26Tg00j`j24Tg00@Pj2=Tg00`ij48Tg00l8j4<Tg00^2R1/@1#?g00lRR1p-0R2[g00mYR3P2[g00nOR2P2p,6segtopR2f4R4f3R5f2R6f0R7D3f5R8P7O1P2f6R91;17R:P4P6D3'0X01,91[P7P2f7R;P9P8f1R</17D3P0f8R=116<R6#2R>5:2P;15=>%76'6O1P9P>O114=6'0'0f9R6P7O1P2f:R>P:P=1145R5D3'0X01,91P7%259:2>P>f;R51184R4#2R?'5%74'6O1P6P?O11454'0'0P0P5f<R41198R9#2R?'5%79'6O1P>P?O11449'0f=R9P7O1P2f>R?P:P411=;R;D3'0X01,91P7P9%2;,5?%7;'6O1P9116=R=#2O1f?R;/4='0P0P?11>6R>#2O1f@R0/4>fAP7O1P2fBR>P:P01145R5D3'0X01,91P7P0%25O1fCR51194'4P1fDR4P7O1P2fEP:P511;?D3'0X011549/6?R;P5P;O1P2P41;1;P>11?9R?D3P8%2?R89:241548%7?'6R29>1;R;P>P8O1R8144?R?'0R4'0P6P;P41=12P8P?P<P7C8C8C8C8C<W6W5P<P7O2n2001000000120000000W1W4P<P7O2n2001000000121000000W1W3P<P7O2n2001000000121000000W1X:3X01P<P7O2n01100000121102101W9W7W8W2o"). Qed.

Theorem ast_writev0 : forall A Pm PM K KM fd bufs,
  concat bufs = [] -> mat_stable KM ->
  (forall ms, Pm ms -> at_node segs (NWritev fd bufs) ms /\ K (nretA ms (eff0 (Z_to_bv 64 0)))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel (Z_to_bv 64 fd)) /\ KM mo) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  
  intros A Pm PM K KM fd bufs Hnb HKM Hm HM. apply (ast_node1 segs segtop Hwx Hsegs); [exact HKM|].
  intros ms mo Hc. pose proof (AST_off segs segtop Hsegs A Pm PM _ Hc) as HH. pose proof Hc as (Hmc & HPm & HPM & _).
  cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hat & HK). destruct (HM _ HPM) as (Hfdl & HKMm).
  destruct (writev_at_transfer segs _ ms fd bufs HH Hat) as [Hat' (iovs & Hiov & Hvisa & HF)].
  assert (Hw0 : wv_facts segs (HID A mo) ms fd bufs iovs).
  { split; [exact Hat'|]. split; [exact Hiov|]. split; [exact Hvisa| exact HF]. }
  exists (Z_to_bv 64 66).
  split; [exact (proj1 (writev0_node_char segs (HID A mo) ms mo fd bufs iovs Hw0 Hnb Hfdl))|].
  intros tail Htail.
  destruct (writev0_node_char (segs ++ tail) (HID A mo) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) mo fd bufs iovs
              (wv_facts_lift segs tail (HID A mo) ms fd bufs iovs Hw0) Hnb Hfdl) as (_ & CA & Hchar & HavCA).
  exists (with_copyins CA (mkEffect (Z_to_bv 64 0) [] [])), mo.
  split; [exact Hchar|].
  split; [apply vm_same_refl|]. split; [apply io_eff_copyins, io_eff_mkEffect|].
  split.
  { unfold syscall_effect_accesses. cbn [eff_copyins eff_writes write_accesses with_copyins]. rewrite app_nil_r.
    exact HavCA. }
  split; [| exact HKMm]. rewrite nretA_copyins. exact HK.
Qed.

Theorem impl_realizes : forall {X : Type} (chans : list Z) (t : itree node (exc X)) A PM (Q : X -> machine_state -> Prop)
    (T : X -> TSet) ms c,
  mat_stable PM ->
  (forall mo fd, PM mo -> In fd chans -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel (Z_to_bv 64 fd))) ->
  tok chans t -> AST segtop A (eq ms) PM c -> impl segs (at_node segs) t (epost Q) ms ->
  (forall x ms' c', Q x ms' -> AST segtop A (eq ms') PM c' -> rz segs c' (T x)) ->
  rz segs c (TT t T).
Proof using Hwx Hsegs.
  intros X chans t A PM Q T. induction t as [[|x]|n k IH]; intros ms c HPM HFD Htok Hc Him HK; cbn [tok] in Htok.
  - contradiction.
  - cbn [impl epost] in Him. cbn [TT].
    apply (ast_evt segs segtop Hwx Hsegs A (eq ms) PM (Q x) HPM (fun ms0 E => eq_ind ms (fun z => evt segs (Q x) z) Him ms0 E) (T x) c Hc).
    intros c' Hc'. destruct (AST_unpack _ _ _ c' Hc') as (ms' & HQ & Hc''). exact (HK x ms' c' HQ Hc'').
  - cbn [impl] in Him.
    apply (ast_evt segs segtop Hwx Hsegs A (eq ms) PM _ HPM (fun ms0 E => eq_ind ms (fun z => evt segs _ z) Him ms0 E) _ c Hc).
    intros c1 Hc1. destruct (AST_unpack _ _ _ c1 Hc1) as (ms1 & (Hat & Hk) & Hc1').
    destruct n; try contradiction.
    +
      destruct Htok as (Hfd & Htok0 & Htok1). cbn [TT].
      destruct (concat bufs) as [|b bs] eqn:Eb.
      * apply (ast_writev0 A (eq ms1) PM (eq (nretA ms1 (eff0 (Z_to_bv 64 0)))) PM fd bufs Eb HPM); [| | exact Hc1'|].
        -- intros ms0 <-. split; [exact Hat| reflexivity].
        -- intros mo HPMmo. split; [| exact HPMmo]. exact (HFD mo fd HPMmo Hfd).
        -- intros c2 Hc2. apply (IH _ _ c2 HPM HFD (Htok0 eq_refl) Hc2 (Hk _) HK).
      * assert (W : wnode segs (AST segtop A (eq ms1) PM) (Z_to_bv 64 fd) (b :: bs)
                      (fun j => AST segtop A (eq (nretA ms1 (eff0 (Z_to_bv 64 (Z.of_nat j))))) PM)).
        { assert (Hnb : (1 <= length (concat bufs))%nat).
          { lazymatch type of Eb with ?cb = _ => change (1 <= length cb)%nat end. rewrite Eb. cbn. lia. }
          pose proof (ast_writev segs segtop Hwx Hsegs A (eq ms1) PM (fun j => eq (nretA ms1 (eff0 (Z_to_bv 64 (Z.of_nat j))))) PM
                        fd bufs Hnb HPM) as W0.
          rewrite <- Eb. apply W0.
          - intros ms0 <-. split; [exact Hat|]. intros j Hj. reflexivity.
          - intros mo HPMmo. split; [| exact HPMmo]. exact (HFD mo fd HPMmo Hfd). }
        apply (W (fun j => TT (k (eff0 (Z_to_bv 64 (Z.of_nat j)))) T) c1 Hc1').
        intros j c2 Hj Hc2. apply (IH _ _ c2 HPM HFD (Htok1 j ltac:(first [exact Hj| rewrite Eb; exact Hj])) Hc2 (Hk _) HK).
    +
      destruct Htok as (Hfd & Htok'). cbn [TT].
      pose proof Hat as (Hsvc & Hfd2 & Hreq & Ha0 & Ha1).
      apply (ast_ioctl segs segtop Hwx Hsegs A (eq ms1) PM (eq (nretA ms1 (efferr ENOTTY))) PM fd Hfd2 HPM); [| | exact Hc1'|].
      * intros ms0 <-. split; [exact Hsvc|]. split; [exact Ha0|]. split; [rewrite Ha1, Hreq; reflexivity| reflexivity].
      * intros mo HPMmo. split; [| exact HPMmo]. exists (Z_to_bv 64 fd). exact (HFD mo fd HPMmo Hfd).
      * intros c2 Hc2. apply (IH _ _ c2 HPM HFD Htok' Hc2 (Hk _) HK).
Qed.

End Rules.

