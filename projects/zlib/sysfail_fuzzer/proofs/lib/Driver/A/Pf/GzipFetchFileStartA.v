(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzipReadFileEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).

Definition slots p junk : list cell :=
  [CB 8 junk;C8 (wz (p+160));C8 (wz 3);C8 (wz 3);C8 (wz 3);C8 (wz 3);C8 (wz 3);C8 (wz 3);
   C8 (wz (p+56));C8 (wz (p+40));C8 (wz (shadow_of p+5));C8 (wz (shadow_of p+11));C8 (wz (p+88))].

Lemma merge_slots m q p j saved :
  rw_cells psegsAS m q (slots p j++saved) -> exists junk,rw_cells psegsAS m q (CB 104 junk::saved).
Proof.
  intros frame. pose proof (rw_cells_merge psegsAS m q [] (slots p j) saved frame) as merged.
  eexists;exact merged.
Qed.

Definition errno_state pc p out sz total link sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m :=
  MS (mkR link sp gp tp t0 t1 t2 (wz p) (wz (shadow_of p+9)) a0 a1 a2 a3 a4 a5 a6 a7
     (wz (shadow_of p+20)) (wz SHB) (wz sz) (wz (p+168)) (wz (p+76)) (wz out)
     total (wz (shadow_of p+21)) (wz (shadow_of p)) (wz (shadow_of p+9)) t3 t4 t5 t6)
    fr (wz pc) fc None m (seg_rom psegsAS).

Local Ltac addresses p AL SV ESV :=
  try rewrite (land7_al8L p ltac:(lia) AL);
  repeat match goal with |- context [Z.land (p+?c) 7] =>
    let r:=eval vm_compute in (c mod 8) in rewrite (land7_offL p c AL); change (c mod 8) with r end;
  repeat match goal with |- context [Z.shiftr (p+?c) 3] =>
    let k:=eval vm_compute in (c/8) in let r:=eval vm_compute in (c mod 8) in
    replace (Z.shiftr (p+c) 3) with (Z.shiftr p 3+k)
      by (rewrite <- (shr3_offL p k r) by lia;reflexivity) end;
  repeat match goal with |- context [Z.shiftr p 3+?k+SHB] =>
    replace (Z.shiftr p 3+k+SHB) with (SV+k) by (unfold id in ESV;lia) end;
  try (unfold id in ESV;rewrite <-ESV).

Lemma prepare p out sz link top gp tp t0 t1 t2 s1 s2 s4 s5 s6 s7 total s9 s10 s11
     a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m R lo junk ra k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 oldnext oldagain :
  let sp:=top + -208 in let saved:=grd_savedA k11 k10 k9 k8 k7 k6 k5 k4 k3 k2 k1 k0 ra in
  gz_blkA m p -> gz_fpA R p -> nrl_geoA 208 top lo -> nrl_fpA R 208 top -> mem_inv psegsAS m ->
  (p+248<=sp \/ top<=p) -> rw_cells psegsAS m sp (CB 104 junk::saved) ->
  rw_cells psegsAS m (p+72) [C4 (wz 1)] -> rw_cells psegsAS m (p+40) [C4 (wz sz)] -> 0<=sz<2^31 ->
  rw_cells psegsAS m (p+56) [C8 (wz out)] -> rw_cells psegsAS m (p+8) [C8 oldnext] ->
  rw_cells psegsAS m (p+76) [C4 oldagain] ->
  evtF psegsAS R (fun ms=>exists j b2 b3 b4 b5 b6 b7 mf,
    ms=errno_state AddrAS.f___errno_location p out sz total (wz (AddrAS.f_gz_fetch+700)) (wz sp) gp tp
      t0 t1 t2 (wz 0) (wz 0) b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 fr fc mf /\
    rw_cells psegsAS mf sp (slots p j++saved) /\ rw_cells psegsAS mf (p+8) [C8 (wz out)] /\
    rw_cells psegsAS mf (p+76) [C4 (wz 0)] /\ munch [(sp,top);(p+8,p+16);(p+76,p+80)] m mf /\
    wmono psegsAS m mf /\ mem_inv psegsAS mf)
   (MS (mkR link (wz sp) gp tp t0 t1 t2 (wz p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz SHB) s4 s5 s6 s7
      total s9 s10 s11 t3 t4 t5 t6) fr (wz (AddrAS.f_gz_fetch+136)) fc None m (seg_rom psegsAS)).
Proof.
  intros sp saved (AL & SZ & RV) (FPB & FPS) (low & aligned & high & floor & img) (RIMG & RSTK) MI
    apart FR how size width outptr next again.
  pose proof (munch_refl [(sp,top);(p+8,p+16);(p+76,p+80)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
  assert (SV1:Z.shiftr p 3+SHB+31<=sp)
    by (unfold sp,amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold sp,HIGHMEM_LO in *. gr_sv p AL SZ RV FPS.
  apply (rw_cells_split_CB psegsAS _ _ [] 104 _ saved [8;8;8;8;8;8;8;8;8;8;8;8;8]%nat) in FR;[|reflexivity].
  unfold saved,grd_savedA in FR. cbn [mk_CB_cells app] in FR.
  do 47 (zstep;addresses p AL SV ESV).
  shz_rd SZ 9. do 2 zstep. if_false. zstep. rewrite (sx32_small 1) by lia.
  zstep. if_false. do 2 zstep. if_true. do 2 zstep. if_false.
  shz_rd SZ 7. do 2 zstep. if_false. do 3 zstep. addresses p AL SV ESV.
  shz_rd SZ 1. do 2 zstep. if_false. do 3 zstep.
  shz_rd SZ 5. do 2 zstep. if_false. do 3 zstep. addresses p AL SV ESV.
  shz_rd SZ 9. do 2 zstep. rewrite (sx32_small sz) by lia.
  zstep. if_false. do 2 zstep.
  unfold id in ESV;subst SV;apply evtF_done;unfold errno_state,slots,shadow_of.
  do 8 eexists. split;[reflexivity|]. exact (conj FR (conj next (conj again (conj MU (conj WM MI))))).
Qed.

Lemma allowed p err retry link sp gp tp t0 t1 t2 s1 s2 s4 s5 s6 s7 s8 s9 s10 s11 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m R :
  gz_blkA m p -> gz_fpA R p -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  -2^31<=err<2^31 -> (err=0 \/ err= -5 \/ retry<>0) ->
  -2^31<=retry<2^31 -> rw_cells psegsAS m (p+76) [C4 (wz retry)] ->
  evtF psegsAS R (fun ms=>exists b0 b1,ms=MS (mkR link sp gp tp t0 t1 t2 (wz p) s1 b0 b1 a2 a3 a4 a5 a6 a7
       s2 (wz SHB) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz (AddrAS.f_gz_fetch+136)) fc None m (seg_rom psegsAS))
    (MS (mkR link sp gp tp t0 t1 t2 (wz p) s1 (wz err) (wz (-5)) a2 a3 a4 a5 a6 a7
       s2 (wz SHB) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz (AddrAS.f_gz_fetch+100)) fc None m (seg_rom psegsAS)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG er pass rr again.
  destruct (Z.eq_dec err (-5)) as [->|ne5].
  - zstep. if_true. apply evtF_done;do 2 eexists;reflexivity.
  - pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 err (-5) er ltac:(lia) ne5) as n5.
    rewrite sx32_small in n5 by lia. zstep. rewrite n5.
    destruct (Z.eq_dec err 0) as [->|ne0].
    + zstep. if_true. apply evtF_done;do 2 eexists;reflexivity.
    + pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 err 0 er ltac:(lia) ne0) as n0.
      assert (nonzero:retry<>0) by tauto.
      pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 retry 0 rr ltac:(lia) nonzero) as keep.
      rewrite sx32_small in n0 by lia. zstep. rewrite n0.
      gr_sv p AL SZ RV FPS. do 3 zstep. vsh p 76 SV ESV. shz_rd SZ 9. do 2 zstep. if_false.
      do 2 zstep. rewrite keep. apply evtF_done;do 2 eexists;reflexivity.
Qed.

 
Lemma resume p out sz total link top lo gp tp t0 t1 t2 E a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m R ev old :
  let sp:=top + -208 in
  gz_blkA m p -> gz_fpA R p -> nrl_geoA 208 top lo -> nrl_fpA R 208 top -> mem_inv psegsAS m ->
  rw_cells psegsAS m E [C4 (wz ev)] -> grd_errnoA p E m R (top+64) ->
  rw_cells psegsAS m p [C4 old] -> 0<2*sz<2^31 ->
  evtF psegsAS R (fun ms=>exists b0 b1 mf,
    ms=GzipFetchFileA.load_state (AddrAS.f_gz_fetch+760) p out (2*sz) link (wz sp) gp tp t0 t1 t2 E
        b0 b1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf /\
    rw_cells psegsAS mf E [C4 (wz 0)] /\ rw_cells psegsAS mf p [C4 (wz 0)] /\
    munch [(E,E+4);(p,p+4)] m mf /\ wmono psegsAS m mf /\ mem_inv psegsAS mf)
   (errno_state (AddrAS.f_gz_fetch+700) p out sz total link (wz sp) gp tp t0 t1 t2
      (wz E) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros sp (AL & SZ & RV) (FPB & FPS) (low & aligned & high & floor & img) (RIMG & RSTK)
     MI err (SE & E4 & RE & EFR & EBL & FPE & FPSE) have width.
  pose proof (munch_refl [(E,E+4);(p,p+4)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (SVE:Z.shiftr p 3+SHB+31<=E \/ E+4<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  ge_facts p E (top+64) SE E4 RE FPSE. ge_rd E SE RDE.
  unfold errno_state,sp,HIGHMEM_LO in *. gr_sv p AL SZ RV FPS.
  do 4 zstep. destruct RO as [zero|(covered & nonzero)].
  1: rewrite zero;zstep;if_false.
  2: rewrite (sxb_smallL r0) by lia;zstep;brF_t branch.
  2: do 2 zstep.
  2: replace (Z.land E 7) with (E mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia;reflexivity).
  2: assert (covered_word:E mod 8+3<r0) by (Z.div_mod_to_equations;lia).
  2: assert (offset:0<=E mod 8<8) by (apply Z.mod_pos_bound;lia).
  2: zstep;lts_t.
  all: zstep;shz_rd0 SZ SV;do 2 zstep;if_false.
  all: zstep;rewrite Z.shiftl_mul_pow2 by lia;change (2^1) with 2;rewrite swrap32_smallL by lia;
       replace (sz*2) with (2*sz) by ring.
  all: do 6 (zstep;addresses p AL SV ESV);unfold id in ESV;subst SV;
       apply evtF_done;unfold GzipFetchFileA.load_state,shadow_of;do 3 eexists;split;[reflexivity|];
       exact (conj err (conj have (conj MU (conj WM MI)))).
Qed.
