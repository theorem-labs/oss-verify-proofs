(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem Frame MState PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AImg AHeapP AInstance.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Import ThreadA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

 
Definition hnr_bottom (spz : Z) : Z := (spz - 4160) - (spz - 4160) mod 4096.

Definition hnr_post (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.alayout)
    (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate)
    (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablock) (m : word -> option byte) (fs : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (m' : word -> option byte),
    let B := hnr_bottom (bv_unsigned sp) in
    let SZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top L - B in
    ms' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc ra) fc None m'
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AImg.asegs)
    /\ agree_out (stk_out (bv_unsigned sp) 4096
                  ++ [(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad B, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen SZ);
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 96, 1)]) m m'
    /\ (forall x, m x <> None -> m' x <> None)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AImg.asegs m'
     
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AImg.asegs m'
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad B)
         [CB (Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen SZ))
             (repeat (Z_to_bv 8 0) (Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen SZ)))]
    /\ ((fs = 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AHeapP.AHEAP_P OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AInstance.AHI L RNG st LB m')
        \/ (fs = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_fake L /\ AHEAP_P_ngc L RNG st LB m')).



Definition hnr_run6aF : Prop :=
  forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
    (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablock)
    (m : word -> option byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (fs lo : Z) (junk : list byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AHeapP.AHEAP_P OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AInstance.AHI L RNG st LB m ->
    thread_hnrA L m fs ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AImg.asegs m ->
    ATOP + 12288 <= bv_unsigned sp -> bv_unsigned sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
    mapped m (bv_unsigned sp - 4096) 4096 ->
    tp = Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ATP ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (hnr_bottom (bv_unsigned sp)))
      [CB (Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top L - hnr_bottom (bv_unsigned sp)))) junk] ->
    lo <= hnr_bottom (bv_unsigned sp) -> lo mod 8 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad lo)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AImg.asegs RNG
      (hnr_post L RNG st LB m fs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         FR (Z_to_bv 64 AddrA.f___asan_handle_no_return) fc None m
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AImg.asegs)).

End FXG.
