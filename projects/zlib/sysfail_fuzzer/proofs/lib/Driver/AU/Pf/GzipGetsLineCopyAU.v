(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipGetsLineCopyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFieldsAU GzWKitAU GzCompPf7AU GzZeroPf2AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc n := (wz (AddrAUS.f_gzgets+n)).
Local Notation found_at := GzipGetsLineCopyA.found_at.
Local Notation count := GzipGetsLineCopyA.count.

Lemma select {rc:runConstT} R m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 dst s6 s7 s9 s11
    a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc cursor cap index :
  0<cursor -> cursor+cap<2^64 -> 0<cap<=32768 -> (forall i,index=Some i -> 0<=i<cap) ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  let mark:=wz (found_at cursor index) in let n:=wz (count cap index) in
  evtF psegsAUS R (fun ms=>ms=MS (mkR (pc 516) sp gp tp t0 t1 t2 s0 s1 dst (wz cursor) n a3 a4 a5 a6 a7
      s2 s3 s4 dst mark n (wz cursor) s9 n s11 t3 t4 t5 t6) fr (wz AddrAUS.f___asan_memcpy) fc None m (seg_rom psegsAUS))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 mark a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 dst s6 s7 (wz cursor) s9 (wz cap) s11 t3 t4 t5 t6) fr (pc 476) fc None m (seg_rom psegsAUS)).
Proof.
  intros nonnull address capacity valid RIMG. destruct index as [i|];cbn [found_at count].
  - specialize (valid i eq_refl). zstep. zstep.
    brF_f BFhit;clear BFhit.
    zstep. rewrite GzipReadFrameA.swrap32_smallL by lia. zstep.
    replace (cursor+i-cursor+1) with (i+1) by lia.
    do 2 zstep. GzipReadFrameA.zx32_id. do 4 zstep. apply evtF_done;reflexivity.
  - zstep. zstep. if_true. do 2 zstep. GzipReadFrameA.zx32_id. do 4 zstep. apply evtF_done;reflexivity.
Qed.

Definition fields pc' p top ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    dest mark n cursor left t3 t4 t5 t6 fr fc m :=
  MS (mkR ra (wz (top-144)) gp tp t0 t1 t2 (wz left) (wz (shadow_of (p+16)))
    a0 a1 a2 a3 a4 a5 a6 a7 (wz p) (wz (p+8)) (wz (p+16)) (wz dest) (wz mark) (wz n) (wz cursor)
    (wz (shadow_of p)) (wz n) (wz (shadow_of (p+8))) t3 t4 t5 t6) fr pc' fc None m (seg_rom psegsAUS).

Local Lemma signed_order_key x : -2^63<=x<2^63 ->
  Z.lxor (Z.land x 18446744073709551615) 9223372036854775808=x+2^63.
Proof.
  intros bound. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z_lt_dec x 0) as [negative|nonnegative].
  - replace (x mod 2^64) with (x+2^64) by
      (apply Z.mod_unique with (q:=(-1));[left;lia|lia]).
    replace (x+2^64) with (Z.lxor (x+2^63) 9223372036854775808) by
      (rewrite GzZeroPf2AU.lxs63 by lia;change ((x+2^63)+2^63=x+2^64);lia).
    rewrite Z.lxor_assoc,Z.lxor_nilpotent,Z.lxor_0_r;reflexivity.
  - rewrite Z.mod_small by lia. apply GzZeroPf2AU.lxs63;lia.
Qed.

Definition next_offset mark left k := if (mark=?0) && negb (left-k=?0) then 380 else 732.
Definition remaining mark left k := if mark=?0 then left-k else left.

Lemma advance {rc:runConstT} R m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    p top lo dest mark k cursor left have pos :
  0<k<=have -> have<2^31 -> 0<=mark<2^64 -> (mark=0 -> 0<=left-k<2^31) ->
  0<cursor -> cursor+k<2^64 -> 0<dest -> dest+k<2^64 -> -2^63<=pos -> pos+k<2^63 ->
  p+248<=lo -> lo<=top-144 -> gz_blkA m p -> gz_fpA R p -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  mem_inv psegsAUS m -> stk psegsAUS m lo (top-144) ->
  rw_cells psegsAUS m p [C4 (wz have)] -> rw_cells psegsAUS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAUS m (p+16) [C8 (wz pos)] ->
  evtF psegsAUS R (fun ms=>exists y1 y2 mf, ms=fields (pc (next_offset mark left k)) p top ra gp tp t0 t1 t2 (wz (dest+k)) y1 y2 a3 a4 a5 a6 a7
      (if mark=?0 then dest+k else dest) mark k cursor (remaining mark left k) t3 t4 t5 t6 fr fc mf /\
    rw_cells psegsAUS mf p [C4 (wz (have-k))] /\ rw_cells psegsAUS mf (p+8) [C8 (wz (cursor+k))] /\
    rw_cells psegsAUS mf (p+16) [C8 (wz (pos+k))] /\ munch [(p,p+4);(p+8,p+24)] m mf /\
    wmono psegsAUS m mf /\ mem_inv psegsAUS mf /\ stk psegsAUS mf lo (top-144))
    (fields (pc 516) p top ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      dest mark k cursor left t3 t4 t5 t6 fr fc m).
Proof.
  intros amount width pointer ends src0 srclim dst0 dstlim pos0 poslim below floor (AL & SZ & RV) (FPB & FPS) RIMG MI ST HV NX PS.
  pose proof (munch_refl [(p,p+4);(p+8,p+24)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  unfold fields. GzipReadFieldsAU.gr_sv p AL SZ RV FPS. GzipReadFieldsAU.first_shadow SZ SV.
  zstep. zstep. if_false. zstep. rewrite sx32_small by lia.
  zstep. rewrite GzipReadFrameA.swrap32_smallL by lia. zstep.
  GzWKitAU.vsh p 8 SV ESV. GzWKitAU.shz_rd SZ 1. zstep. zstep. if_false.
  zstep. zstep. replace (k+cursor) with (cursor+k) by lia. zstep. brF_f over;clear over.
  do 4 zstep. rewrite GzCompPf7AU.ovf_xor by lia. if_false.
  GzWKitAU.shz_rd SZ 1. zstep. zstep. if_false. zstep.
  GzWKitAU.vsh p 16 SV ESV. GzWKitAU.shz_rd SZ 2. zstep. zstep. if_false.
  do 5 zstep. rewrite !signed_order_key by lia. rewrite (GzZeroPf2AU.lxs63 k) by lia.
  rewrite (GzZeroPf2AU.ltb_add_false (pos+k) pos) by lia.
  rewrite (GzZeroPf2AU.ltb_add_false0 k) by lia. if_false.
  GzWKitAU.shz_rd SZ 2. zstep. zstep. if_false. zstep. replace (k+dest) with (dest+k) by lia.
  zstep. zstep. brF_f null;clear null. zstep. brF_f wrap;clear wrap. zstep.
  destruct (Z.eq_dec mark 0) as [->|nonzero].
  - specialize (ends eq_refl). if_false. zstep. rewrite GzipReadFrameA.swrap32_smallL by lia.
    unfold next_offset,remaining;rewrite Z.eqb_refl;cbn [andb]. zstep. zstep.
    destruct (Z.eq_dec (left-k) 0) as [done|more].
    + rewrite done,Z.eqb_refl. change (bv_eqb (wz 0) (wz 0)) with true. cbn [negb]. zstep. unfold id in ESV;subst SV. apply evtF_done;do 3 eexists;split;[reflexivity|].
      exact (conj HV (conj NX (conj PS (conj MU (conj WM (conj MI ST)))))).
    + rewrite (proj2 (Z.eqb_neq _ _) more). cbn [negb]. brF_t next;clear next. unfold id in ESV;subst SV. apply evtF_done;do 3 eexists;split;[reflexivity|].
      exact (conj HV (conj NX (conj PS (conj MU (conj WM (conj MI ST)))))).
  - brF_t hit;clear hit. unfold next_offset,remaining. rewrite (proj2 (Z.eqb_neq mark 0) nonzero).
    unfold id in ESV;subst SV. apply evtF_done;do 3 eexists;split;[reflexivity|].
    exact (conj HV (conj NX (conj PS (conj MU (conj WM (conj MI ST)))))).
Qed.

Lemma consume {rc:runConstT} R m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    p top lo dest mark k cursor left have pos :
  0<k<=have -> have<2^31 -> 0<=mark<2^64 -> (mark=0 -> k=left) ->
  0<cursor -> cursor+k<2^64 -> 0<dest -> dest+k<2^64 -> -2^63<=pos -> pos+k<2^63 ->
  p+248<=lo -> lo<=top-144 -> gz_blkA m p -> gz_fpA R p -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  mem_inv psegsAUS m -> stk psegsAUS m lo (top-144) ->
  rw_cells psegsAUS m p [C4 (wz have)] -> rw_cells psegsAUS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAUS m (p+16) [C8 (wz pos)] ->
  evtF psegsAUS R (fun ms=>exists y1 y2 mf, ms=fields (pc 732) p top ra gp tp t0 t1 t2 (wz (dest+k)) y1 y2 a3 a4 a5 a6 a7
      (if mark=?0 then dest+k else dest) mark k cursor (if mark=?0 then 0 else left) t3 t4 t5 t6 fr fc mf /\
    rw_cells psegsAUS mf p [C4 (wz (have-k))] /\ rw_cells psegsAUS mf (p+8) [C8 (wz (cursor+k))] /\
    rw_cells psegsAUS mf (p+16) [C8 (wz (pos+k))] /\ munch [(p,p+4);(p+8,p+24)] m mf /\
    wmono psegsAUS m mf /\ mem_inv psegsAUS mf /\ stk psegsAUS mf lo (top-144))
    (fields (pc 516) p top ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      dest mark k cursor left t3 t4 t5 t6 fr fc m).
Proof.
  intros amount width pointer ends src0 srclim dst0 dstlim pos0 poslim below floor block fp rom valid stack old cursor0 poscell.
  pose proof (advance R m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    p top lo dest mark k cursor left have pos amount width pointer ltac:(intros q;rewrite (ends q);lia)
    src0 srclim dst0 dstlim pos0 poslim below floor block fp rom valid stack old cursor0 poscell) as walk.
  unfold next_offset,remaining in walk. destruct (Z.eqb_spec mark 0) as [zero|nonzero].
  - specialize (ends zero). subst k. rewrite Z.sub_diag,Z.eqb_refl in walk;exact walk.
  - exact walk.
Qed.
