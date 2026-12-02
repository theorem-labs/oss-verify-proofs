(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLookHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz:=(Z_to_bv 64). Local Notation image:=psegsAUS.
Definition link:=wz (AddrAUS.f_gz_fetch+692).
Theorem call p size dst top lo R m previous gp tp t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
    a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc oldptr :
  let sp:=top-192 in
  c3=wz (p+72) -> c8=wz (shadow_of p+9) -> c10=wz (shadow_of p+7) -> c5=wz SHB ->
  rw_cells image m (sp+80) [C8 (wz (shadow_of p+5))] -> 0<size<=65536 ->
  gz_blkA m p -> gz_fpA R p -> rw_cells image m (p+72) [C4 (wz 1)] ->
  rw_cells image m (p+40) [C4 (wz size)] -> rw_cells image m (p+56) [C8 dst] -> rw_cells image m (p+8) [C8 oldptr] ->
  nrl_geoA 192 top lo -> nrl_fpA R 192 top -> mem_inv image m -> p+248<=lo ->
  evtF image R (fun last=>exists mf,
     last=MS (mkR link (wz sp) gp tp t0 t1 t2 (wz p) c1 (wz p) dst (wz (2*size)) (wz p) a4 a5 a6 a7
       c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_load) fc None mf (seg_rom image) /\
     rw_cells image mf (p+8) [C8 dst] /\ munch [(p+8,p+16)] m mf /\ wmono image m mf /\ mem_inv image mf)
    (MS (mkR previous (wz sp) gp tp t0 t1 t2 (wz p) c1 a0 a1 a2 a3 a4 a5 a6 a7 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6)
       fr (wz (AddrAUS.f_gz_fetch+324)) fc None m (seg_rom image)).
Proof.
  intros sp -> -> -> -> addr_shadow range (AL & SZ & RV) (FPB & FPS) mode sized out ptr
    (low & align & high & floor & img) (RIMG & RSTK) MI apart.
  pose proof (munch_refl [(p+8,p+16)] m) as MU. pose proof (wmono_refl image m) as WM.
  assert (shadow_apart:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold sp,HIGHMEM_LO,shadow_of in *. GzipFetchLookHeadAU.shadow_address p AL SZ RV FPS.
  GzipReadFrameA.shz_rd SZ 9. do 2 zstep. if_false. zstep. rewrite (sx32_small 1) by lia.
  zstep. if_false. do 2 zstep. if_true. do 2 zstep. if_false.
  GzipReadFrameA.shz_rd SZ 7. do 2 zstep. if_false.
  do 3 (zstep;GzipFetchLookHeadAU.addresses p AL SV ESV).
  GzipReadFrameA.shz_rd SZ 1. do 2 zstep. if_false. do 2 zstep.
  zstep. GzipReadFrameA.shz_rd SZ 5. do 2 zstep. if_false.
  zstep. rewrite (sx32_small size) by lia. zstep.
  rewrite ?Z.shiftl_mul_pow2,?GzDcW.swrap32_small by lia. do 3 zstep.
  unfold id in ESV;subst SV. apply evtF_done;eexists;split;[replace (2*size) with (size*2) by ring;reflexivity|].
  exact (conj ptr (conj MU (conj WM MI))).
Qed.
