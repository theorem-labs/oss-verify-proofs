(*            (shared C5               , rules               ):                           ,                 11-15 text                    (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* S17 (         ,           , the D2 rebase): every image constant in this file is set 17's, moved from set 16 by
                     over the measured s16 -> s17 bands (.rodata +0, code +0x30 / +0x44 / +0x1d4 around dsl_step's
   D2 change and dslp_params_d2, .init/.fini_array +0x1d0, the rest of RELRO and all data +0x1c0, shadows with them;
   checked: ASAN_GLOBALS_A and UDESCS_A equal the s17 ELF's tables, artcells' static cells the s17 ELF's .data).
   'set-16' / 's16' in the comments below name the build they were first written for. *)
(*           (ASan line, heap side, r0           , note refusefit2       ): what the refusal blocks' first call,
   __asan_handle_no_return, needs beyond the sites' premises, as two laws of the heap interface that the refusal's proof
   (       's A_refuseS) carries as Section hypotheses, as D6A/FrameA.fake_release_a and DUA/FrameFlagA.fake_flag_a:
   - [hnr_law_a]: D6A/CalleeHnr6a.hnr_run6aF over the interface's AHEAP, with the post's heap dropped ([hnr_postN]);
     exit(DSL_REFUSE) after it takes no heap. Proved for the instance: [hnr_law_AI_of].
   - [hnr_env_a]: the heap predicate carries the two runtime facts the call reads or writes outside every client view:
     AsanThread::fake_stack_ (D6A/ThreadA.thread_hnrA, al_t + 72) and the stack's shadow above ATOP, writable (the call
     unpoisons up to stack_top_). The shadow part rides every heap call (AMalloc_iface.aclient_addr holds shad a' for
     ATOP <= a' < 2^47); the thread cell is runtime memory. Its proof for the instance is the heap side's: AHEAP_P (or
     ARep.athread) carries both, and the start-up's first AHEAP_P has them from ASan's init.
   Statements, and the one instance proof that needs no new heap fact. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Step Mem Frame MState PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstance. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstanceF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ThreadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeHnr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanHnr6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section HnrEnvA.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

(** CalleeHnr6a.hnr_post without its heap disjunct: back at ra, callee-saved kept, the memory changed only in the
    call's stack page, the stack's shadow from hnr_bottom sp to stack_top_ (now zero) and needs_gc_ *)
Definition hnr_postN (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (m : word -> option byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (m' : word -> option byte),
    let B := CalleeHnr6a.hnr_bottom (bv_unsigned sp) in
    let SZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - B in
    ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.MS
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.ret_pc ra) fc None m'
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs)
    /\ agree_out (stk_out (bv_unsigned sp) 4096
                  ++ [(OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad B, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen SZ);
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 96, 1)]) m m'
    /\ (forall x, m x <> None -> m' x <> None)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs m'
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad B)
         [CB (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen SZ))
             (repeat (Z_to_bv 8 0) (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen SZ)))].

(** the law: __asan_handle_no_return over the interface's heap (CalleeHnr6a.hnr_run6aF's premises, word for word) *)
Definition hnr_law_a (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface) : Prop :=
  forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint)
    (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate) (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock)
    (m : word -> option byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (fs lo : Z) (junk : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    thread_hnrA L m fs ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs m ->
    ATOP + 12288 <= bv_unsigned sp -> bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
    mapped m (bv_unsigned sp - 4096) 4096 ->
    tp = Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ATP ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad (CalleeHnr6a.hnr_bottom (bv_unsigned sp)))
      [CB (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - CalleeHnr6a.hnr_bottom (bv_unsigned sp)))) junk] ->
    lo <= CalleeHnr6a.hnr_bottom (bv_unsigned sp) -> lo mod 8 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad lo)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs RNG
      (hnr_postN L m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         FR (Z_to_bv 64 AddrA.f___asan_handle_no_return) fc None m
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs)).

(** the law: the heap predicate carries fake_stack_ and the stack's shadow above ATOP, writable *)
Definition hnr_env_a (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface) : Prop :=
  forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint)
    (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate) (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock)
    (m : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    (exists fs, thread_hnrA L m fs)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs m
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad ATOP)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - ATOP)).

(** the instance meets hnr_law_a: hnr_run6aF_ok, its post's heap dropped *)
Theorem hnr_law_AI_of : forall FREE, hnr_law_a (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of FREE).
Proof.
  intros FREE L RNG st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc fs lo junk H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_E in H. intros.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_mono.
  - eapply AsanHnr6a.hnr_run6aF_ok; eassumption.
  - intros ms' (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & m' & E & AG & GR & MI & RW & _).
    exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, m'.
    split; [exact E|]. split; [exact AG|]. split; [exact GR|]. split; [exact MI| exact RW].
Qed.

End HnrEnvA.
