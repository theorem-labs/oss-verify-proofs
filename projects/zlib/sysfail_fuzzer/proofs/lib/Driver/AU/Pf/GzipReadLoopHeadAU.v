(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadFrameAU GzipReadFieldsAU GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module F:=GzipBulkReadFrameAU. Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation pc off:=(wz (AddrAUS.f_gz_read+off)). Local Notation regs:=F.registers.

Lemma pending p got remain have top lo old R m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6 fr fc :
  let q:=top-240 in 0<remain<=32768 -> 0<=have<2^31 -> p+248<=lo ->
  gz_blkA m p -> gz_fpA R p -> nrl_geoA 240 top lo -> nrl_fpA R 240 top ->
  rw_cells image m (q+132) [C4 old] -> rw_cells image m p [C4 (wz have)] -> mem_inv image m -> stk image m lo q ->
  evtF image R (fun ms=>exists mf, ms=MS (regs ra (wz q) gp tp t0 t1 t2 p got remain (wz remain) (wz have)
    a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6) fr (pc (if have=?0 then 636 else 408)) fc None mf (seg_rom image) /\
    rw_cells image mf (q+132) [C4 (wz remain)] /\ munch [(q+132,q+136)] m mf /\
    wmono image m mf /\ mem_inv image mf /\ stk image mf lo q)
    (MS (regs ra (wz q) gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
      fr (pc 376) fc None m (seg_rom image)).
Proof.
  intros q width count floor (AL & SZ & RV) (FPB & FPS) (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) amount HV MI ST.
  pose proof (munch_refl [(q+132,q+136)] m) as MU. pose proof (wmono_refl image m) as WM.
  assert (shade:Z.shiftr p 3+SHB+31<=top-240)
    by (unfold HIGHMEM_LO,amem_rng,SHB in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  unfold q,HIGHMEM_LO,regs in *. GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  do 2 zstep. brF_t below;clear below. zstep. GzipReadFieldsAU.first_shadow SZ SV. do 2 zstep. if_false.
  zstep. rewrite sx32_small by lia. zstep. destruct (Z.eqb_spec have 0) as [->|present].
  - if_true. apply evtF_done;eexists;unfold id in ESV;subst SV;split;[reflexivity|exact (conj amount (conj MU (conj WM (conj MI ST))))].
  - brF_f buffered;clear buffered. apply evtF_done;eexists;unfold id in ESV;subst SV;split;[reflexivity|exact (conj amount (conj MU (conj WM (conj MI ST))))].
Qed.

Local Ltac local_cell q slots i dst :=
  pose proof (GzqRepCellsP.rw_cells_slice image _ q _ i 1 slots) as dst.
Local Ltac shade_cell p off k h SV ESV AL :=
  replace (Z.shiftr (p+off) 3+SHB) with (SV+k) in h by
    (pose proof (GzipReadFrameA.shr3_offL p k 0 AL ltac:(lia) ltac:(lia) ltac:(lia)) as same;
     change (Z.shiftr (p+off) 3=Z.shiftr p 3+k) in same;unfold id in ESV;lia).

Local Lemma notzero z : -2^31<=z<2^31 -> z<>0 -> bv_eqb (wz z) (wz 0)=false.
Proof.
  intros width nonzero. destruct (Z_lt_le_dec z 0) as [negative|positive].
  - rewrite <- (GzipReadFrameA.z2bv_wrapL z). unfold bv_eqb;rewrite !wa_unsigned by lia;apply Z.eqb_neq;lia.
  - unfold bv_eqb;rewrite !wa_unsigned by lia;apply Z.eqb_neq;lia.
Qed.

Definition available eof avail:Z:=if (eof=?0) || negb (avail=?0) then 684 else 996.

Lemma empty p got remain eof avail top lo R m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6 fr fc :
  let q:=top-240 in -2^31<=eof<2^31 -> 0<=avail<2^31 -> gz_blkA m p -> gz_fpA R p ->
  F.locals q p m -> nrl_geoA 240 top lo -> nrl_fpA R 240 top ->
  rw_cells image m (p+88) [C4 (wz eof)] -> rw_cells image m (p+144) [C4 (wz avail)] ->
  evtF image R (fun ms=>exists b1,ms=MS (regs ra (wz q) gp tp t0 t1 t2 p got remain a0 b1
    a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6) fr (pc (available eof avail)) fc None m (seg_rom image))
    (MS (regs ra (wz q) gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
      fr (pc 636) fc None m (seg_rom image)).
Proof.
  intros q signed range (AL & SZ & RV) (FPB & FPS) slots (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) eofcell availcell.
  local_cell q slots 14%nat se. local_cell q slots 15%nat pe. local_cell q slots 11%nat sa. local_cell q slots 12%nat pa.
  change (rw_cells image m (q+112) [C8 (wz (shadow_of (p+88)))]) in se.
  change (rw_cells image m (q+120) [C8 (wz (p+88))]) in pe.
  change (rw_cells image m (q+88) [C8 (wz (shadow_of (p+144)))]) in sa.
  change (rw_cells image m (q+96) [C8 (wz (p+144))]) in pa.
  unfold q,HIGHMEM_LO,shadow_of in *. unfold regs. GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  shade_cell p 88 11 se SV ESV AL. shade_cell p 144 18 sa SV ESV AL.
  GzWKitAU.shz_rd SZ 11. do 3 zstep. if_false. do 2 zstep. rewrite sx32_small by lia. zstep.
  unfold available. destruct (Z.eqb_spec eof 0) as [->|ended].
  - if_true. apply evtF_done;eexists;unfold id in ESV;subst SV;reflexivity.
  - rewrite (notzero eof signed ended). GzWKitAU.shz_rd SZ 18. do 3 zstep. if_false. do 2 zstep. rewrite sx32_small by lia. zstep.
    destruct (Z.eqb_spec avail 0) as [->|live].
    + if_true. apply evtF_done;eexists;unfold id in ESV;subst SV;reflexivity.
    + brF_f pending_input;clear pending_input. apply evtF_done;eexists;unfold id in ESV;subst SV;reflexivity.
Qed.

Definition report how err:bool:=(how=?2) && (err=?0).
Definition message:=AddrAUS.d_gzread____str__3.

Lemma exhausted p got remain how err top lo R m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6 fr fc :
  let q:=top-240 in 0<=how<=2 -> -2^31<=err<2^31 -> gz_blkA m p -> gz_fpA R p ->
  F.locals q p m -> nrl_geoA 240 top lo -> nrl_fpA R 240 top ->
  rw_cells image m (p+72) [C4 (wz how)] -> rw_cells image m (p+120) [C4 (wz err)] ->
  evtF image R (fun ms=>if report how err then ms=MS
    (regs (pc 1064) (wz q) gp tp t0 t1 t2 p got remain (wz p) (wz (-5)) (wz message) a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
    fr (wz AddrAUS.f_gz_error) fc None m (seg_rom image)
    else exists b0 b1,ms=MS (regs ra (wz q) gp tp t0 t1 t2 p got remain b0 b1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
    fr (pc 1064) fc None m (seg_rom image))
    (MS (regs ra (wz q) gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
      fr (pc 996) fc None m (seg_rom image)).
Proof.
  intros q mode signed (AL & SZ & RV) (FPB & FPS) slots (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) hcell error.
  local_cell q slots 13%nat sh. change (rw_cells image m (q+104) [C8 (wz (shadow_of (p+72)))]) in sh.
  unfold q,HIGHMEM_LO,shadow_of in *. unfold regs. GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  shade_cell p 72 9 sh SV ESV AL. GzWKitAU.shz_rd SZ 9. do 3 zstep. if_false. zstep.
  rewrite sx32_small by lia. do 2 zstep. unfold report. destruct (Z.eqb_spec how 2) as [->|other].
  - if_false. do 2 zstep. GzWKitAU.vsh p 120 SV ESV. GzWKitAU.shz_rd SZ 15. do 2 zstep. if_false. zstep.
    rewrite sx32_small by lia. zstep. destruct (Z.eqb_spec err 0) as [->|failed].
    + if_false. do 5 zstep. unfold message. apply evtF_done;unfold id in ESV;subst SV;reflexivity.
    + rewrite (notzero err signed failed). apply evtF_done;do 2 eexists;unfold id in ESV;subst SV;reflexivity.
  - brF_t other_mode;clear other_mode. apply evtF_done;do 2 eexists;unfold id in ESV;subst SV;reflexivity.
Qed.

Lemma past p got remain eof old top lo R m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6 fr fc :
  let q:=top-240 in -2^31<=eof<2^31 -> p+248<=lo -> gz_blkA m p -> gz_fpA R p ->
  F.locals q p m -> nrl_geoA 240 top lo -> nrl_fpA R 240 top -> mem_inv image m -> stk image m lo q ->
  rw_cells image m (p+88) [C4 (wz eof)] -> rw_cells image m (p+92) [C4 (wz old)] ->
  evtF image R (fun ms=>exists b0 b1 mf,ms=MS (regs ra (wz q) gp tp t0 t1 t2 p got remain b0 b1
    a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6) fr (pc 1116) fc None mf (seg_rom image) /\
    rw_cells image mf (p+92) [C4 (wz (if eof=?0 then old else 1))] /\ munch [(p+92,p+96)] m mf /\
    wmono image m mf /\ mem_inv image mf /\ stk image mf lo q)
    (MS (regs ra (wz q) gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
      fr (pc 1064) fc None m (seg_rom image)).
Proof.
  intros q signed floor (AL & SZ & RV) (FPB & FPS) slots (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) MI ST eofcell PA.
  pose proof (munch_refl [(p+92,p+96)] m) as MU. pose proof (wmono_refl image m) as WM.
  local_cell q slots 14%nat se. local_cell q slots 15%nat pe.
  change (rw_cells image m (q+112) [C8 (wz (shadow_of (p+88)))]) in se. change (rw_cells image m (q+120) [C8 (wz (p+88))]) in pe.
  unfold q,HIGHMEM_LO,shadow_of in *. unfold regs. GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  shade_cell p 88 11 se SV ESV AL. GzWKitAU.shz_rd SZ 11. do 3 zstep. if_false. do 2 zstep.
  rewrite sx32_small by lia. zstep. destruct (Z.eqb_spec eof 0) as [->|ended].
  - if_true. apply evtF_done;do 3 eexists;unfold id in ESV;subst SV;split;[reflexivity|exact (conj PA (conj MU (conj WM (conj MI ST))))].
  - rewrite (notzero eof signed ended). do 3 zstep. GzWKitAU.vsh p 92 SV ESV. GzWKitAU.shz_rd SZ 11. do 2 zstep. if_false.
    do 2 zstep. apply evtF_done;do 3 eexists;unfold id in ESV;subst SV;split;[reflexivity|exact (conj PA (conj MU (conj WM (conj MI ST))))].
Qed.
