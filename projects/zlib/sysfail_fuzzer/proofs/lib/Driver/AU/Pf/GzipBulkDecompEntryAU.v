(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadFrameAU GzipFetchLookHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module F:=GzipBulkReadFrameAU.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Definition link:=wz (AddrAUS.f_gz_read+828).
Definition writes p:=[(p+168,p+172);(p+160,p+168)].

Lemma start p dst n got remain top lo R m oldptr oldcap ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc :
  let q:=top-240 in 0<n<=32768 -> F.locals q p m -> gz_blkA m p -> gz_fpA R p ->
  rw_cells image m (p+160) [C8 oldptr] -> rw_cells image m (p+168) [C4 oldcap] ->
  nrl_geoA 240 top lo -> nrl_fpA R 240 top -> mem_inv image m -> p+248<=lo ->
  evtF image R (fun last=>exists mf b1 b2,
     last=MS (F.registers link (wz q) gp tp t0 t1 t2 p got remain (wz p) b1 b2 a3 a4 a5 a6 a7 temp (wz dst) t3 t4 t5 t6)
       fr (wz AddrAUS.f_gz_decomp) fc None mf (seg_rom image) /\
     rw_cells image mf (p+160) [C8 (wz dst)] /\ rw_cells image mf (p+168) [C4 (wz n)] /\
     munch (writes p) m mf /\ wmono image m mf /\ mem_inv image mf)
    (MS (F.registers ra (wz q) gp tp t0 t1 t2 p got remain (wz n) a1 a2 a3 a4 a5 a6 a7 temp (wz dst) t3 t4 t5 t6)
       fr (wz (AddrAUS.f_gz_read+784)) fc None m (seg_rom image)).
Proof.
  intros q size slots (AL & SZ & RV) (FPB & FPS) ptr cap (low & align & high & floor & img) (RIMG & RSTK) MI apart.
  destruct (F.decompressor_slots q p m slots) as (pointer_shadow & count_shadow & count_address).
  pose proof (munch_refl (writes p) m) as MU. pose proof (wmono_refl image m) as WM.
  assert (shadow_apart:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold q,HIGHMEM_LO,shadow_of in *. unfold F.registers,link,writes in *.
  GzipFetchLookHeadAU.shadow_address p AL SZ RV FPS.
  replace (Z.shiftr (p+168) 3+SHB) with (SV+21) in count_shadow
    by (pose proof (GzipReadFrameA.shr3_offL p 21 0 AL ltac:(lia) ltac:(lia) ltac:(lia)) as shift;
        change (Z.shiftr (p+168) 3=Z.shiftr p 3+21) in shift;unfold id in ESV;lia).
  replace (Z.shiftr (p+160) 3+SHB) with (SV+20) in pointer_shadow
    by (pose proof (GzipReadFrameA.shr3_offL p 20 0 AL ltac:(lia) ltac:(lia) ltac:(lia)) as shift;
        change (Z.shiftr (p+160) 3=Z.shiftr p 3+20) in shift;unfold id in ESV;lia).
  GzipReadFrameA.shz_rd SZ 21. do 3 zstep. if_false. do 2 zstep.
  GzipReadFrameA.shz_rd SZ 20. do 3 zstep. if_false. do 3 zstep.
  unfold id in ESV;subst SV. apply evtF_done;do 3 eexists.
  split;[reflexivity|]. exact (conj ptr (conj cap (conj MU (conj WM MI)))).
Qed.
