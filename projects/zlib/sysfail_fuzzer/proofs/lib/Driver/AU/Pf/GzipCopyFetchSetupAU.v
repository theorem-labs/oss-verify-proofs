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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.

Definition registers p (current1 current2 current3 current4 current5 current6 current7 current8 current9 current10 current11:word) :=
  current3=wz (p+72) /\ current8=wz (shadow_of p+9) /\ current11=wz (shadow_of p) /\
  current4=wz (p+168) /\ current10=wz (shadow_of p+7) /\ current1=wz (shadow_of p+20) /\
  current7=wz (p+144) /\ current2=wz (shadow_of p+18) /\ current6=wz (p+88) /\ current9=wz (shadow_of p+11) /\ current5=wz SHB.
Definition locals p sp m:=
  rw_cells image m (sp+80) [C8 (wz (shadow_of p+5))] /\ rw_cells image m (sp+72) [C8 (wz (p+40))] /\
  rw_cells image m (sp+64) [C8 (wz (p+56))] /\ rw_cells image m (sp+56) [C8 (wz (shadow_of p+21))].

Theorem prepare p top lo link gp tp t0 t1 t2 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 a3 a4 a5 a6 a7
     t3 t4 t5 t6 fr fc m R junk ra k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 :
  let sp:=top + -192 in let saved:=grd_savedA k11 k10 k9 k8 k7 k6 k5 k4 k3 k2 k1 k0 ra in
  s5=wz SHB -> gz_blkA m p -> gz_fpA R p -> nrl_geoA 192 top lo -> nrl_fpA R 192 top ->
  mem_inv image m -> (p+248<=sp \/ top<=p) -> rw_cells image m sp (CB 88 junk::saved) ->
  evtF image R (fun ms=>exists mf j b0 b1 b2 b3 b4 b5 b6 b7 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11,
     ms=MS (mkR link (wz sp) gp tp t0 t1 t2 (wz p) c1 b0 b1 b2 b3 b4 b5 b6 b7 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6)
          fr (wz (AddrAUS.f_gz_fetch+324)) fc None mf (seg_rom image) /\
     rw_cells image mf sp (CB 88 j::saved) /\ munch [(sp,top)] m mf /\ wmono image m mf /\ mem_inv image mf /\
     registers p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 /\ locals p sp mf)
    (MS (mkR link (wz sp) gp tp t0 t1 t2 (wz p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (wz (AddrAUS.f_gz_fetch+144)) fc None m (seg_rom image)).
Proof.
  intros sp saved -> (AL & SZ & RV) (FPB & FPS) (low & aligned & high & floor & img) (RIMG & RSTK) MI apart FR.
  pose proof (munch_refl [(sp,top)] m) as MU. pose proof (wmono_refl image m) as WM.
  assert (SV1:Z.shiftr p 3+SHB+31<=sp) by (unfold sp,amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold sp,HIGHMEM_LO in *. GzipFetchLookHeadAU.shadow_address p AL SZ RV FPS.
  apply (rw_cells_split_CB image _ _ [] 88 _ saved [8;8;8;8;8;8;8;8;8;8;8]%nat) in FR;[|reflexivity].
  unfold saved,grd_savedA in FR. cbn [mk_CB_cells app] in FR.
  do 45 (zstep;GzipFetchLookHeadAU.addresses p AL SV ESV).
  lazymatch type of FR with rw_cells _ ?mf ?q ?cs =>
    let cells:=eval cbn [firstn] in (firstn 11 cs) in
    pose proof (rw_cells_merge image mf q [] cells saved FR) as merged end.
  apply evtF_done;do 21 eexists;split;[reflexivity|]. split;[exact merged|]. split;[exact MU|]. split;[exact WM|]. split;[exact MI|].
  unfold registers,locals,shadow_of,id in *;subst SV;split;[repeat split;reflexivity|].
  repeat match goal with |- _ /\ _=>split end; lazymatch goal with |- rw_cells _ ?mf (?q+?offset) [?x] =>
    let index:=eval vm_compute in (Z.to_nat (offset/8)) in
    exact (GzqRepCellsP.rw_cells_slice image mf q _ index 1 FR) end.
Qed.
