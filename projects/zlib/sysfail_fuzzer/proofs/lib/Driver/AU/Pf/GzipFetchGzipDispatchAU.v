(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLookHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
Local Notation image:=psegsAUS.
Definition writes p := [(p+160,p+168);(p+168,p+172)].

Theorem call p size dst top lo R m link gp tp t0 t1 t2 current1 current2 current3 current4 current5 current6 current7 current8 current9 current10 current11
    a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc oldptr oldcap :
  let sp:=top-192 in
  current3=wz (p+72) -> current8=wz (shadow_of p+9) ->
  current4=wz (p+168) -> current10=wz (shadow_of p+7) -> current1=wz (shadow_of p+20) ->
  rw_cells image m (sp+56) [C8 (wz (shadow_of p+21))] ->
  rw_cells image m (sp+80) [C8 (wz (shadow_of p+5))] -> rw_cells image m (sp+72) [C8 (wz (p+40))] ->
  rw_cells image m (sp+64) [C8 (wz (p+56))] -> 0<size<=65536 ->
  gz_blkA m p -> gz_fpA R p -> rw_cells image m (p+72) [C4 (wz 2)] ->
  rw_cells image m (p+40) [C4 (wz size)] -> rw_cells image m (p+56) [C8 dst] ->
  rw_cells image m (p+160) [C8 oldptr] -> rw_cells image m (p+168) [C4 oldcap] ->
  nrl_geoA 192 top lo -> nrl_fpA R 192 top -> mem_inv image m -> p+248<=lo ->
  evtF image R (fun last=>exists mf b1,
     last=MS (mkR (wz (AddrAUS.f_gz_fetch+424)) (wz sp) gp tp t0 t1 t2 (wz p) current1 (wz p) b1 a2 a3 a4 a5 a6 a7
       current2 current3 current4 current5 current6 current7 current8 current9 current10 current11 t3 t4 t5 t6)
       fr (wz AddrAUS.f_gz_decomp) fc None mf (seg_rom image) /\
     rw_cells image mf (p+160) [C8 dst] /\ rw_cells image mf (p+168) [C4 (wz (2*size))] /\
     munch (writes p) m mf /\ wmono image m mf /\ mem_inv image mf)
    (MS (mkR link (wz sp) gp tp t0 t1 t2 (wz p) current1 a0 a1 a2 a3 a4 a5 a6 a7
       current2 current3 current4 current5 current6 current7 current8 current9 current10 current11 t3 t4 t5 t6)
       fr (wz (AddrAUS.f_gz_fetch+324)) fc None m (seg_rom image)).
Proof.
  intros sp -> -> -> -> -> cap_shadow addr_shadow addr_size addr_output range (AL & SZ & RV) (FPB & FPS)
    mode sized out ptr cap (low & align & high & floor & img) (RIMG & RSTK) MI apart.
  try subst current9. pose proof (munch_refl (writes p) m) as MU. pose proof (wmono_refl image m) as WM.
  assert (shadow_apart:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold writes in MU. unfold sp,HIGHMEM_LO,shadow_of in *. GzipFetchLookHeadAU.shadow_address p AL SZ RV FPS.
  GzipReadFrameA.shz_rd SZ 9. do 2 zstep. if_false. zstep. rewrite (sx32_small 2) by lia.
  zstep. if_false. do 2 zstep. if_false.
  zstep. GzipReadFrameA.shz_rd SZ 5. do 2 zstep. if_false.
  zstep. GzipReadFrameA.shz_rd SZ 21. do 3 zstep. rewrite (sx32_small size) by lia.
  zstep. if_false. zstep.
  try rewrite Z.shiftl_mul_pow2 by lia.
  zstep. GzipReadFrameA.shz_rd SZ 7. do 2 zstep. if_false.
  GzipReadFrameA.shz_rd SZ 20. do 2 zstep. if_false. do 5 zstep.
  apply evtF_done;do 2 eexists;split;[reflexivity|]. split;[exact ptr|]. split;[|exact (conj MU (conj WM MI))].
  replace (2*size) with (size*2) by ring;exact cap.
Qed.
