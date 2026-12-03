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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWKitAU GzipReadFieldsAU GzCompPf7AU GzZeroPf2AU GzipGetsLineCopyAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module F:=GzipBulkReadFrameAU.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Definition link:=wz (AddrAUS.f_gz_read+452).

Local Notation pc n := (wz (AddrAUS.f_gz_read+n)).
Local Notation regs := F.registers.

Lemma start p dest cursor got remain n top lo R m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc :
  let q:=top-240 in 0<n<2^31 -> gz_blkA m p -> gz_fpA R p ->
  rw_cells image m (p+8) [C8 (wz cursor)] -> rw_cells image m (q+132) [C4 (wz n)] ->
  nrl_geoA 240 top lo -> nrl_fpA R 240 top ->
  evtF image R (fun last=>last=MS
    (regs link (wz q) gp tp t0 t1 t2 p got remain (wz dest) (wz cursor) (wz n) a3 a4 a5 a6 a7
      (wz (shadow_of (p+8))) (wz dest) t3 t4 t5 t6) fr (wz AddrAUS.f___asan_memcpy) fc None m (seg_rom image))
    (MS (regs ra (wz q) gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 temp (wz dest)
      t3 t4 t5 t6) fr (pc 420) fc None m (seg_rom image)).
Proof.
  intros q count (AL & SZ & RV) (FPB & FPS) pointer amount (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK).
  unfold q,HIGHMEM_LO,shadow_of in *. unfold regs,link.
  GzipFetchLookHeadAU.shadow_address p AL SZ RV FPS.
  do 2 zstep. GzWKitAU.vsh p 8 SV ESV. GzipReadFrameA.shz_rd SZ 1. do 2 zstep. if_false. do 2 zstep.
  rewrite GzipReadFrameA.zx32_smallL by lia. do 2 zstep. apply evtF_done.
  unfold id in ESV. subst SV. reflexivity.
Qed.

Lemma select p dest got remain have top lo R m ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc :
  let q:=top-240 in let n:=Z.min remain have in
  0<remain<=32768 -> 0<have<2^31 -> nrl_geoA 240 top lo -> nrl_fpA R 240 top ->
  rw_cells image m (q+132) [C4 (wz remain)] -> mem_inv image m -> stk image m lo q ->
  evtF image R (fun ms=>exists mf,ms=MS (regs ra (wz q) gp tp t0 t1 t2 p got remain (wz remain) (wz have)
    a2 a3 a4 a5 a6 a7 temp (wz dest) t3 t4 t5 t6) fr (pc 420) fc None mf (seg_rom image) /\
    rw_cells image mf (q+132) [C4 (wz n)] /\ munch [(q+132,q+136)] m mf /\
    wmono image m mf /\ mem_inv image mf /\ stk image mf lo q)
    (MS (regs ra (wz q) gp tp t0 t1 t2 p got remain (wz remain) (wz have) a2 a3 a4 a5 a6 a7 temp
      (wz dest) t3 t4 t5 t6) fr (pc 408) fc None m (seg_rom image)).
Proof.
  intros q n limit count (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) amount MI ST.
  pose proof (munch_refl [(q+132,q+136)] m) as MU. pose proof (wmono_refl image m) as WM.
  unfold q,HIGHMEM_LO in *. unfold regs,n. zstep. rewrite GzipReadFrameA.swrap32_smallL by lia. replace (remain+0) with remain by ring. zstep.
  destruct (Z_le_dec remain have) as [fits|partial].
  - brF_t enough;clear enough. rewrite Z.min_l by lia. apply evtF_done;eexists;split;[reflexivity|].
    exact (conj amount (conj MU (conj WM (conj MI ST)))).
  - brF_f short;clear short. zstep. rewrite Z.min_r by lia. apply evtF_done;eexists;split;[reflexivity|].
    exact (conj amount (conj MU (conj WM (conj MI ST)))).
Qed.

Local Notation after_copy ra sp gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 dest t3 t4 t5 t6 :=
  (regs ra sp gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of (p+8))) (wz dest) t3 t4 t5 t6).

Lemma fields p dest cursor have err got remain n top lo R m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let q:=top-240 in 0<n<=have -> have<2^31 -> 0<cursor -> cursor+n<2^64 -> -2^31<=err<2^31 ->
  p+248<=lo -> gz_blkA m p -> gz_fpA R p -> nrl_geoA 240 top lo -> nrl_fpA R 240 top ->
  rw_cells image m (q+132) [C4 (wz n)] -> rw_cells image m (p+8) [C8 (wz cursor)] ->
  rw_cells image m p [C4 (wz have)] -> rw_cells image m (p+120) [C4 (wz err)] ->
  mem_inv image m -> stk image m lo q ->
  evtF image R (fun ms=>exists b1 b2 b3 mf,
    ms=MS (after_copy ra (wz q) gp tp t0 t1 t2 p got remain (wz err) b1 b2 b3 a4 a5 a6 a7 dest t3 t4 t5 t6)
      fr (pc 536) fc None mf (seg_rom image) /\
    rw_cells image mf (p+8) [C8 (wz (cursor+n))] /\ rw_cells image mf p [C4 (wz (have-n))] /\
    munch [(p,p+4);(p+8,p+16)] m mf /\ wmono image m mf /\ mem_inv image mf /\ stk image mf lo q)
    (MS (after_copy ra (wz q) gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 dest t3 t4 t5 t6)
      fr (pc 452) fc None m (seg_rom image)).
Proof.
  intros q size width nonnull cap signed floor (AL & SZ & RV) (FPB & FPS)
    (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) amount NX HV ER MI ST.
  pose proof (munch_refl [(p,p+4);(p+8,p+16)] m) as MU. pose proof (wmono_refl image m) as WM.
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  unfold q,HIGHMEM_LO,regs in *. GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  GzWKitAU.vsh p 8 SV ESV.
  zstep. rewrite GzipReadFrameA.zx32_smallL by lia. do 3 zstep. brF_f wrap;clear wrap.
  do 4 zstep. rewrite GzCompPf7AU.ovf_xor by lia. if_false.
  GzWKitAU.shz_rd SZ 1. do 2 zstep. if_false. zstep.
  GzipReadFieldsAU.first_shadow SZ SV. do 2 zstep. if_false. zstep. rewrite sx32_small by lia.
  zstep. rewrite GzipReadFrameA.swrap32_smallL by lia. do 3 zstep.
  GzWKitAU.vsh p 120 SV ESV. GzWKitAU.shz_rd SZ 15. do 2 zstep. if_false. zstep.
  rewrite sx32_small by lia. apply evtF_done. do 4 eexists. unfold id in ESV;subst SV.
  split;[reflexivity|]. exact (conj NX (conj HV (conj MU (conj WM (conj MI ST))))).
Qed.

Definition status err : Z:=if err=?0 then 0 else -1.

Lemma status_word p dest got remain err top R m ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  -2^31<=err<2^31 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  evtF image R (fun ms=>ms=MS (after_copy ra (wz (top-240)) gp tp t0 t1 t2 p got remain (wz (status err))
    a1 a2 a3 a4 a5 a6 a7 dest t3 t4 t5 t6) fr (pc 544) fc None m (seg_rom image))
    (MS (after_copy ra (wz (top-240)) gp tp t0 t1 t2 p got remain (wz err)
    a1 a2 a3 a4 a5 a6 a7 dest t3 t4 t5 t6) fr (pc 536) fc None m (seg_rom image)).
Proof.
  intros signed RIMG. unfold regs,status. destruct (Z.eqb_spec err 0) as [->|nonzero].
  - do 2 zstep. apply evtF_done;reflexivity.
  - destruct (Z_lt_le_dec err 0) as [negative|positive].
    1: rewrite <- (GzipReadFrameA.z2bv_wrapL err).
    1: assert (wrapped:0<=err+2^64<2^64) by lia.
    all: do 2 zstep.
    all: match goal with |- context [Z.b2z (?x <? 1)] =>
           replace (x <? 1) with false by (symmetry;apply Z.ltb_ge;lia) end.
    all: cbn [Z.b2z];apply evtF_done;reflexivity.
Qed.

Definition next remain n err : Z:=if remain=?n then 1116 else if err=?0 then 376 else 1064.
Definition destination dest remain n:=if remain=?n then dest else dest+n.

Lemma advance_from p dest pos err got remain n top lo R m ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc :
  let q:=top-240 in 0<=n<=remain -> remain<=32768 -> 0<dest -> dest+n<2^64 -> -2^63<=pos -> pos+n<2^63 ->
  p+248<=lo -> gz_blkA m p -> gz_fpA R p -> nrl_geoA 240 top lo -> nrl_fpA R 240 top ->
  rw_cells image m (q+132) [C4 (wz n)] -> rw_cells image m (p+16) [C8 (wz pos)] ->
  mem_inv image m -> stk image m lo q ->
  evtF image R (fun ms=>exists b3 b4 b5 b6 mf,
    ms=MS (regs ra (wz q) gp tp t0 t1 t2 p (got+n) (remain-n) (wz (status err)) (wz (dest+n)) (wz n)
      b3 b4 b5 b6 a7 temp (wz (destination dest remain n)) t3 t4 t5 t6) fr (pc (next remain n err)) fc None mf (seg_rom image) /\
    rw_cells image mf (p+16) [C8 (wz (pos+n))] /\ munch [(p+16,p+24)] m mf /\
    wmono image m mf /\ mem_inv image mf /\ stk image mf lo q)
    (MS (regs ra (wz q) gp tp t0 t1 t2 p got remain (wz (status err)) a1 a2 a3 a4 a5 a6 a7 temp (wz dest) t3 t4 t5 t6)
      fr (pc 544) fc None m (seg_rom image)).
Proof.
  intros q size width nonnull cap minimum maximum floor (AL & SZ & RV) (FPB & FPS)
    (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) amount PS MI ST.
  pose proof (munch_refl [(p+16,p+24)] m) as MU. pose proof (wmono_refl image m) as WM.
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  unfold q,HIGHMEM_LO,regs in *. GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  zstep. rewrite GzipReadFrameA.zx32_smallL by lia. do 2 zstep. brF_f wrap;clear wrap.
  do 4 zstep. rewrite GzCompPf7AU.ovf_xor by lia. if_false.
  do 2 zstep. GzWKitAU.vsh p 16 SV ESV. GzWKitAU.shz_rd SZ 2. do 2 zstep. if_false.
  do 5 zstep. rewrite !GzipGetsLineCopyAU.signed_order_key by lia. rewrite (GzZeroPf2AU.lxs63 n) by lia.
  rewrite (GzZeroPf2AU.ltb_add_false (pos+n) pos) by lia. rewrite (GzZeroPf2AU.ltb_add_false0 n) by lia. if_false.
  GzWKitAU.shz_rd SZ 2. do 2 zstep. if_false. do 4 zstep.
  replace (remain+ -n) with (remain-n) by ring. unfold next,destination. destruct (Z.eqb_spec remain n) as [->|more].
  - rewrite Z.sub_diag. if_false. zstep. apply evtF_done;do 5 eexists. unfold id in ESV;subst SV.
    split;[reflexivity|exact (conj PS (conj MU (conj WM (conj MI ST))))].
  - brF_t again;clear again. do 2 zstep. unfold status. destruct (err=?0).
    + if_false. apply evtF_done;do 5 eexists. unfold id in ESV;subst SV.
      split;[reflexivity|exact (conj PS (conj MU (conj WM (conj MI ST))))].
    + if_true. apply evtF_done;do 5 eexists. unfold id in ESV;subst SV.
      split;[reflexivity|exact (conj PS (conj MU (conj WM (conj MI ST))))].
Qed.

Lemma advance p dest pos err got remain n top lo R m ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let q:=top-240 in 0<n<=remain -> remain<=32768 -> 0<dest -> dest+n<2^64 -> -2^63<=pos -> pos+n<2^63 ->
  p+248<=lo -> gz_blkA m p -> gz_fpA R p -> nrl_geoA 240 top lo -> nrl_fpA R 240 top ->
  rw_cells image m (q+132) [C4 (wz n)] -> rw_cells image m (p+16) [C8 (wz pos)] ->
  mem_inv image m -> stk image m lo q ->
  evtF image R (fun ms=>exists b3 b4 b5 b6 mf,
    ms=MS (after_copy ra (wz q) gp tp t0 t1 t2 p (got+n) (remain-n) (wz (status err)) (wz (dest+n)) (wz n)
      b3 b4 b5 b6 a7 (destination dest remain n) t3 t4 t5 t6) fr (pc (next remain n err)) fc None mf (seg_rom image) /\
    rw_cells image mf (p+16) [C8 (wz (pos+n))] /\ munch [(p+16,p+24)] m mf /\
    wmono image m mf /\ mem_inv image mf /\ stk image mf lo q)
    (MS (after_copy ra (wz q) gp tp t0 t1 t2 p got remain (wz (status err)) a1 a2 a3 a4 a5 a6 a7 dest t3 t4 t5 t6)
      fr (pc 544) fc None m (seg_rom image)).
Proof. intros q size;apply advance_from;lia. Qed.

Lemma restore p got remain temp dest top lo R m ra caller_ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  let q:=top-240 in nrl_geoA 240 top lo -> nrl_fpA R 240 top ->
  rw_cells image m (q+136) (GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 caller_ra) ->
  evtF image R (fun ms=>ms=MS (mkR caller_ra (wz top) gp tp t0 t1 t2 s0 s1 (wz got) a1 a2 a3 a4 a5 a6 a7
     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc caller_ra) fc None m (seg_rom image))
    (MS (regs ra (wz q) gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
      fr (pc 1116) fc None m (seg_rom image)).
Proof.
  intros q (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) FR.
  unfold q,HIGHMEM_LO,GzipReadFrameAU.grd_savedA in *. unfold regs. do 16 zstep.
  replace (top-240+240) with top by lia. apply evtF_done;reflexivity.
Qed.
