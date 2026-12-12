(* w5-carry r2 (unit-d): MallocP/RASlot_M6.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Image asan_agrees.Lib.ZBridge asan_agrees.Lib.SysStep asan_agrees.Lib.SFModel asan_agrees.Lib.ITree asan_agrees.Lib.Nodes asan_agrees.Lib.Decode asan_agrees.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_agrees.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Malloc.F_malloc_free plain_halts.Malloc.F_malloc_fast plain_halts.Malloc.F_malloc_entry plain_halts.Malloc.F_malloc_enframe plain_halts.Malloc.MallocTree plain_halts.Malloc.MallocFacts_A plain_halts.Malloc.MallocHINV plain_halts.Malloc.MallocKit_A plain_halts.Malloc.MallocKit_AB plain_halts.Malloc.MallocKit_A2 plain_halts.Malloc.MallocKit_A3 plain_halts.Malloc.MallocKit_B plain_halts.Malloc.MallocKit_B3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.STree asan_agrees.Spec.Malloc asan_agrees.Spec.MallocCtrl asan_agrees.Spec.Monad plain_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Malloc Require Import Malloc_fp MallocNat MallocFacts_AS ASlot_W0 ASlot_W1 ASlot_W9 ASlot_I ASlot_M0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMallocRep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMallocTree.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RF_get_meta.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMallocKit_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMallocKit_B2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMallocKit_B3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMallocKit_A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMallocKit_A2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMalloc_fp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RAllocSlot_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RASlot_I.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RASlot_W2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RASlot_W4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RASlot_W9.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RASlot_M0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RASlot_M1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RASlot_M2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RASlot_M3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RASlot_M4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RASlot_M5D.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RASlot_M5F.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RASlot_M5S.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RASlot_M5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Malloc Require MallocFacts_inv4.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Malloc.CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Theorem ralloc_slot_ok (ram_pre : mstate -> Prop) :
  ralloc_meta_stmt ram_pre -> RAMP_AS ram_pre -> forall f, ralloc_slot_stmt2 f.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros AM AMP f. induction f as [|f IHf].
  - intros R k bail o s Q ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st0 st lo sc req errv
           PRE MR TK UA BL AUX ST CLO LO ERR MI TP A0 A1 HK.
    cbn [alloc_slot]. apply rimplT_undef.
  - intros R k bail o s Q ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st0 st lo sc req errv
           PRE MR TK UA BL AUX ST CLO LO ERR MI TP A0 A1 HK.
    destruct PRE as ((LB & AR & IS) & ER & AC & SC & RQ & FIT).
    pose proof (MallocFacts_inv4.ist_facts_proof st0 LB st AR IS) as F0.
    pose proof (RAS_STACK_ge sc) as ASG.
    rewrite (alloc_slot_S full_lay f sc req k bail st). subst a0.
    eapply (rta_phase (as_k full_lay f sc req k bail) bail o s Q st m sc lo ra sp gp tp t2 s0 s1 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              (rtaf_of_facts st LB sc F0 SC) SC CLO ltac:(lia)).
    +
      intros stX g3 msk kk m' t0' t1' a1' a2' a3' a4' a5' a6' a7' TR HA GM MSK MR0 LBK KK MR' MI' ST' PE.
      exact (rhk1_ok f k bail o s Q ra sp gp tp t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st0 st LB lo sc req errv
                AR IS ER AC SC RQ FIT MR TK UA BL AUX CLO LO ERR TP HK stX g3 msk kk m' t0' t1' a1' a2' a3' a4' a5' a6' a7' TR HA GM MSK MR0 LBK KK MR' MI' ST' PE).
    + reflexivity.
    + exact MR.
    + exact MI.
    + exact ST.
    +
      intros st1 m' t0' t1' a0' a1' a2' a3' a4' a5' a6' a7' junk TF TR ACT0 MR1 MI1 FR1 ST1 PE1.
      unfold as_k. cbn [Z.eqb negb].
      eapply (rag_phase f k bail o s Q ra sp gp tp t2 s0 s1 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st0 st LB lo sc req errv
                AR IS ER AC SC MR TK UA BL AUX CLO LO ERR TP HK ram_pre AM AMP); [| exact TF| exact TR| exact ACT0| exact MR1| exact MI1| exact FR1| exact ST1| exact PE1].

      refine (rhag_ok f k bail o s Q ra sp gp tp s0 s1 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st0 st LB lo sc req AR SC RQ FIT _ _).
      *
        exact (rhmm_ok k bail o s Q ra sp gp tp s0 s1 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st0 st LB lo sc req
                 AR ER SC RQ FIT MR AUX CLO LO TP A1 HK).
      *
        refine (rhnest_ok f k bail o s Q ra sp gp tp s0 s1 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st0 st LB lo sc AR ER SC MR CLO LO TP IHf _ _).
        -- exact (rnfail_ok f k bail o s Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st0 st LB lo sc req errv
                   AR IS ER SC RQ MR AUX CLO LO ERR TP HK).
        -- exact (rnsucc_ok f k bail o s Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st0 st LB lo sc req errv
                   AR IS ER SC RQ FIT MR AUX CLO LO ERR TP HK).
Qed.
End WithCeiling0.
