(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiCopyP ZiCopyWalkP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import HookP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).



Definition IE_STACK_P : Z := 16384.

 
Definition zs4_cells (state za zf opq : Z) : list cell :=
  [C8 (Z_to_bv 64 state); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 opq)].

 
Lemma ie_layout_ok : IST_SIZE = 7176 /\ IS_STRM = 0 /\ AddrPS.o_inflate_state__mode = 8 /\ IS_WINDOW = 88
  /\ AddrPS.o_z_stream__state = 56 /\ AddrPS.o_z_stream__zalloc = 64 /\ AddrPS.o_z_stream__zfree = 72
  /\ AddrPS.o_z_stream__opaque = 80.
Proof. vm_compute. repeat split. Qed.

 
Definition ie_frees (s : inflate_state) : list N :=
  match is_window_blk s with Some b => [b; is_self_blk s] | None => [is_self_blk s] end.

Section ZiEndWalkP.
  Context {rc : runConstT}.

  Definition end_walkP : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word)
           (s : inflate_state) (z : zstrm) (pv S W : Z) (opq mode : Z),
       
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) ->
      rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + IE_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
       
      rw_cells psegsS m (pv + 56) (zs4_cells S AddrPS.f_fa_zalloc_hook AddrPS.f_fa_zfree_hook opq) ->
      0 < pv -> pv + ZS_SIZE <= 2^47 -> pv mod 8 = 0 -> rclient_range LB (bv_unsigned sp) pv ZS_SIZE -> pv + ZS_SIZE <= ab ->
       
      rw_cells psegsS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] -> rw_cells psegsS m (S + 88) [C8 (Z_to_bv 64 W)] ->
      0 < S -> S + IST_SIZE <= 2^47 -> S mod 8 = 0 ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) S IST_SIZE ->
      is_mode s = mode -> Inflate.inflateStateCheck s = false ->
       
      (exists bS, bmap (d_blocks d) LBL (is_self_blk s) = Some bS /\ S = blk_addr bS + HOOK_HDR) ->
      match is_window_blk s with
      | Some bw => exists bW, bmap (d_blocks d) LBL bw = Some bW /\ W = blk_addr bW + HOOK_HDR /\ bw <> is_self_blk s
      | None => W = 0
      end ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateEnd_m hk s (mkZCall [] 0 z)) d) st
        (fun r st' ms' => let '(zr, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7'
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ frm0 fc' /\ zr = zret0 z Z_OK
              
             /\ d' = sd_alloc_n (sd_blocks d (brems (ie_frees s) (d_blocks d))) (d_alloc_n d)
              
             /\ RHEAP st' (LB ++ lrems (ie_frees s) (d_blocks d) LBL) m' /\ ps_so st' = ps_so st
             /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
              
             /\ rw_cells psegsS m' (pv + 56) (zs4_cells 0 AddrPS.f_fa_zalloc_hook AddrPS.f_fa_zfree_hook opq)
             /\ rpres (LB ++ lrems (ie_frees s) (d_blocks d) LBL) (bv_unsigned sp)
                  (fun a => pv + AddrPS.o_z_stream__state <= a < pv + AddrPS.o_z_stream__state + 8) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrPS.f_inflateEnd) fc None m (seg_rom psegsS)).
End ZiEndWalkP.
