(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
Ltac addresses p AL SV ESV :=
  try rewrite (GzipReadFrameA.land7_al8L p ltac:(lia) AL);
  repeat match goal with |- context [Z.land (p+?c) 7] =>
    let r:=eval vm_compute in (c mod 8) in rewrite (GzipReadFrameA.land7_offL p c AL); change (c mod 8) with r end;
  repeat match goal with |- context [Z.shiftr (p+?c) 3] =>
    let k:=eval vm_compute in (c/8) in let r:=eval vm_compute in (c mod 8) in
    replace (Z.shiftr (p+c) 3) with (Z.shiftr p 3+k)
      by (rewrite <- (GzipReadFrameA.shr3_offL p k r) by lia;reflexivity) end;
  repeat match goal with |- context [Z.shiftr p 3+?k+SHB] =>
    replace (Z.shiftr p 3+k+SHB) with (SV+k) by (unfold id in ESV;lia) end;
  try (unfold id in ESV;rewrite <-ESV).

Ltac shadow_address p AL SZ RV FPS :=
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia);
  pose proof (nshz_248 p ltac:(lia) AL) as N31;
  unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
  rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  unfold shadow_of;
  set (SV := Z.shiftr p 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity; clearbody SV.

Definition mode_registers p ms :=
  reg_get (ms_regs ms) (Z_to_bv 5 20)=wz (p+72) /\
  reg_get (ms_regs ms) (Z_to_bv 5 27)=wz (shadow_of p+9) /\
  reg_get (ms_regs ms) (Z_to_bv 5 26)=wz (shadow_of p).

Theorem tracked p top lo link gp tp t0 t1 t2 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 a3 a4 a5 a6 a7
     t3 t4 t5 t6 fr fc m R junk ra k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 :
  let sp:=top + -208 in let saved:=grd_savedA k11 k10 k9 k8 k7 k6 k5 k4 k3 k2 k1 k0 ra in
  s3=wz SHB -> gz_blkA m p -> gz_fpA R p -> nrl_geoA 208 top lo -> nrl_fpA R 208 top ->
  mem_inv psegsAS m -> (p+248<=sp \/ top<=p) -> rw_cells psegsAS m sp (CB 104 junk::saved) ->
  rw_cells psegsAS m (p+72) [C4 (wz 0)] ->
  evtF psegsAS R (fun ms=>(exists mf j v1 v2 v3 v4 v5 v6 v7 k1' k2' k3' k4' k5' k6' k7' k8' k9' k10' k11',
     ms=MS (mkR (wz (AddrAS.f_gz_fetch+440)) (wz sp) gp tp t0 t1 t2 (wz p) k1' (wz p) v1 v2 v3 v4 v5 v6 v7
         k2' k3' k4' k5' k6' k7' k8' k9' k10' k11' t3 t4 t5 t6) fr (wz AddrAS.f_gz_look) fc None mf (seg_rom psegsAS) /\
     rw_cells psegsAS mf sp (CB 104 j::saved) /\ munch [(sp,top)] m mf /\ wmono psegsAS m mf /\ mem_inv psegsAS mf) /\ mode_registers p ms)
    (MS (mkR link (wz sp) gp tp t0 t1 t2 (wz p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (wz (AddrAS.f_gz_fetch+136)) fc None m (seg_rom psegsAS)).
Proof.
  intros sp saved -> (AL & SZ & RV) (FPB & FPS) (low & aligned & high & floor & img) (RIMG & RSTK) MI apart FR how.
  pose proof (munch_refl [(sp,top)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (SV1:Z.shiftr p 3+SHB+31<=sp)
    by (unfold sp,amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold sp,HIGHMEM_LO in *. shadow_address p AL SZ RV FPS.
  apply (rw_cells_split_CB psegsAS _ _ [] 104 _ saved [8;8;8;8;8;8;8;8;8;8;8;8;8]%nat) in FR;[|reflexivity].
  unfold saved,grd_savedA in FR. cbn [mk_CB_cells app] in FR.
  do 47 (zstep;addresses p AL SV ESV).
  GzipReadFrameA.shz_rd SZ 9. do 2 zstep. if_false. zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true. do 2 zstep.
  lazymatch type of FR with rw_cells _ ?mf ?q ?cs =>
    let cells:=eval cbn [firstn] in (firstn 13 cs) in
    pose proof (rw_cells_merge psegsAS mf q [] cells saved FR) as merged end.
  apply evtF_done;split.
  - do 20 eexists;split;[reflexivity|]. exact (conj merged (conj MU (conj WM MI))).
  - unfold mode_registers,shadow_of,id in *;subst SV;repeat split;reflexivity.
Qed.

Lemma prepare p top lo link gp tp t0 t1 t2 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 a3 a4 a5 a6 a7
     t3 t4 t5 t6 fr fc m R junk ra k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 :
  let sp:=top + -208 in let saved:=grd_savedA k11 k10 k9 k8 k7 k6 k5 k4 k3 k2 k1 k0 ra in
  s3=wz SHB -> gz_blkA m p -> gz_fpA R p -> nrl_geoA 208 top lo -> nrl_fpA R 208 top ->
  mem_inv psegsAS m -> (p+248<=sp \/ top<=p) -> rw_cells psegsAS m sp (CB 104 junk::saved) ->
  rw_cells psegsAS m (p+72) [C4 (wz 0)] ->
  evtF psegsAS R (fun ms=>exists mf j v1 v2 v3 v4 v5 v6 v7 k1' k2' k3' k4' k5' k6' k7' k8' k9' k10' k11',
     ms=MS (mkR (wz (AddrAS.f_gz_fetch+440)) (wz sp) gp tp t0 t1 t2 (wz p) k1' (wz p) v1 v2 v3 v4 v5 v6 v7
         k2' k3' k4' k5' k6' k7' k8' k9' k10' k11' t3 t4 t5 t6) fr (wz AddrAS.f_gz_look) fc None mf (seg_rom psegsAS) /\
     rw_cells psegsAS mf sp (CB 104 j::saved) /\ munch [(sp,top)] m mf /\ wmono psegsAS m mf /\ mem_inv psegsAS mf)
    (MS (mkR link (wz sp) gp tp t0 t1 t2 (wz p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (wz (AddrAS.f_gz_fetch+136)) fc None m (seg_rom psegsAS)).
Proof.
  intros sp saved shadow block fp geo range valid apart cells how.
  eapply evtF_mono;[eapply tracked;eassumption|intros ms both;exact (proj1 both)].
Qed.
