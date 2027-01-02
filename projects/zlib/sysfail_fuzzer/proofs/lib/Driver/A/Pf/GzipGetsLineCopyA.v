(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc n := (wz (AddrAS.f_gzgets+n)).
Definition found_at (cursor:Z) (index:option Z) := match index with Some i=>cursor+i | None=>0 end.
Definition count (cap:Z) (index:option Z) := match index with Some i=>i+1 | None=>cap end.

Lemma select {rc:runConstT} R m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 dst s6 s7 s9 s11
    a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc cursor cap index :
  0<cursor -> cursor+cap<2^64 -> 0<cap<=32768 -> (forall i,index=Some i -> 0<=i<cap) ->
  rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  let mark:=wz (found_at cursor index) in let n:=wz (count cap index) in
  evtF psegsAS R (fun ms=>ms=MS (mkR (pc 996) sp gp tp t0 t1 t2 s0 s1 dst (wz cursor) n a3 a4 a5 a6 a7
      s2 s3 s4 dst mark n (wz cursor) s9 n s11 t3 t4 t5 t6) fr (wz AddrAS.f___asan_memcpy) fc None m (seg_rom psegsAS))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 mark a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 dst s6 s7 (wz cursor) s9 (wz cap) s11 t3 t4 t5 t6) fr (pc 956) fc None m (seg_rom psegsAS)).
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
  MS (mkR ra (wz (top-176)) gp tp t0 t1 t2 (wz (shadow_of (p+16))) (wz (shadow_of (p+8)))
    a0 a1 a2 a3 a4 a5 a6 a7 (wz p) (wz (p+8)) (wz (p+16)) (wz dest) (wz mark) (wz n) (wz cursor)
    (wz (shadow_of p)) (wz n) (wz left) t3 t4 t5 t6) fr pc' fc None m (seg_rom psegsAS).

Definition next_offset mark left k :=
  if (mark=?0) && negb (left-k=?0) then 860 else 1148.
Definition left_after mark left k := if mark=?0 then left-k else left.

Lemma advance {rc:runConstT} R m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    p top lo dest mark k cursor left have pos :
  0<k<=have -> have<2^31 -> 0<=mark<2^64 -> (mark=0 -> 0<=left-k<2^31) ->
  p+248<=lo -> lo<=top-176 -> gz_blkA m p -> gz_fpA R p -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  mem_inv psegsAS m -> stk psegsAS m lo (top-176) ->
  rw_cells psegsAS m p [C4 (wz have)] -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAS m (p+16) [C8 (wz pos)] ->
  evtF psegsAS R (fun ms=>exists v mf, ms=fields (pc (next_offset mark left k)) p top ra gp tp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7
      (dest+k) mark k cursor (left_after mark left k) t3 t4 t5 t6 fr fc mf /\
    rw_cells psegsAS mf p [C4 (wz (have-k))] /\ rw_cells psegsAS mf (p+8) [C8 (wz (cursor+k))] /\
    rw_cells psegsAS mf (p+16) [C8 (wz (pos+k))] /\ munch [(p,p+4);(p+8,p+24)] m mf /\
    wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo (top-176))
    (fields (pc 996) p top ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      dest mark k cursor left t3 t4 t5 t6 fr fc m).
Proof.
  intros amount width pointer ends below floor (AL & SZ & RV) (FPB & FPS) RIMG MI ST HV NX PS.
  pose proof (munch_refl [(p,p+4);(p+8,p+24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  unfold fields. GzipReadFrameA.gr_sv p AL SZ RV FPS. GzipReadFrameA.shz_rd0 SZ SV.
  zstep. zstep. if_false. zstep. rewrite sx32_small by lia.
  zstep. rewrite GzipReadFrameA.swrap32_smallL by lia. zstep.
  GzipReadFrameA.vsh p 8 SV ESV. GzipReadFrameA.shz_rd SZ 1. zstep. zstep. if_false.
  do 3 zstep. GzipReadFrameA.vsh p 16 SV ESV. GzipReadFrameA.shz_rd SZ 2. zstep. zstep. if_false.
  do 4 zstep. zstep. destruct (Z.eq_dec mark 0) as [->|nonzero].
  - specialize (ends eq_refl). if_false. zstep. rewrite GzipReadFrameA.swrap32_smallL by lia.
    unfold next_offset,left_after. rewrite Z.eqb_refl. cbn [andb].
    destruct (Z.eq_dec (left-k) 0) as [zero|more].
    + rewrite zero,Z.eqb_refl. zstep. brF_f finished;clear finished. zstep.
      unfold id in ESV;subst SV;apply evtF_done;do 2 eexists;split;[reflexivity|].
      exact (conj HV (conj NX (conj PS (conj MU (conj WM (conj MI ST)))))).
    + rewrite (proj2 (Z.eqb_neq _ _) more). zstep. brF_t remains;clear remains.
      unfold id in ESV;subst SV;apply evtF_done;do 2 eexists;split;[reflexivity|].
      exact (conj HV (conj NX (conj PS (conj MU (conj WM (conj MI ST)))))).
  - brF_t BFhit;clear BFhit. unfold next_offset,left_after. rewrite (proj2 (Z.eqb_neq mark 0) nonzero).
    unfold id in ESV;subst SV. apply evtF_done;do 2 eexists;split;[reflexivity|].
    exact (conj HV (conj NX (conj PS (conj MU (conj WM (conj MI ST)))))).
Qed.
