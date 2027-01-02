(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk Frame Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCloseSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word) (FR:bvmap 5 word)
  (fc:bv 32) (a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6:word) (m:mem) lo : machine_state -> Prop :=
 fun ms=>exists a1 a2 a3 mx,
  ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-2)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      FR (ret_pc ra) fc None mx (seg_rom psegsAUS) /\
  munch [(bv_unsigned sp-32,bv_unsigned sp)] m mx /\ wmono psegsAUS m mx /\ mem_inv psegsAUS mx /\ stk psegsAUS mx lo (bv_unsigned sp).

Definition call (reader:bool) : Prop :=
 forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
   (FR:bvmap 5 word) (fc:bv 32) (m:mem) (p:Z) (RNG:footprint) lo,
 bv_unsigned a0=p -> 0<p ->
 rw_cells psegsAUS m (p+24) [C4 (wz (if reader then GZ_WRITE else GZ_READ))] ->
 mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) ->
 GzCloseSAU.gzc_geoA 32 (bv_unsigned sp) lo -> GzCloseSAU.gzc_fpA RNG 32 (bv_unsigned sp) ->
 (p+28<=bv_unsigned sp-32 \/ bv_unsigned sp<=p) ->
 shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
 evtF psegsAUS RNG (post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
   (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     FR (wz (if reader then AddrAUS.f_gzclose_r else AddrAUS.f_gzclose_w)) fc None m (seg_rom psegsAUS)).
