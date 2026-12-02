(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipGetsOneWalkA GzipGetsBufferedEntryA GzipGetsRefillStartA
  GzipGetsRefillWalkA GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Module E := GzipGetsBufferedEntryA.
Module Gr := GzipReadFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Definition writes top p := [(top-176,top);(p,p+4);(p+8,p+24);(p+112,p+120)].

Ltac prepare_seek p FR regs AL SV ESV :=
  cbn [app] in FR; apply (rw_cells_split_CB psegsAS _ _ [] 32 _ _ [8;8;8;8]%nat) in FR;[|reflexivity];
  unfold regs,Gr.grd_savedA in FR; cbn [mk_CB_cells app] in FR;
  do 23 (zstep;
    try rewrite (Gr.land7_al8L p ltac:(lia) AL);
    try rewrite (Gr.land7_offL p 88 AL);try change (88 mod 8) with 0;
    try rewrite (Gr.land7_offL p 144 AL);try change (144 mod 8) with 0;
    repeat match goal with |- context [Z.shiftr (p+?c) 3] =>
      Gr.vsh p c SV ESV end;
    repeat match goal with |- context [Z.shiftr p 3+?k+SHB] =>
      replace (Z.shiftr p 3+k+SHB) with (SV+k) by (unfold id in ESV;lia) end;
    try replace (Z.shiftr p 3+SHB) with SV by (unfold id in ESV;lia)).

Lemma skip_have R m top lo p len have sk cursor pos junk saved_ra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ra gp tp t0 t1 t2
    s5 s7 s8 s9 s10 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let sp:=top + -176 in let regs:=Gr.grd_savedA c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 saved_ra in
  gz_blkA m p -> gz_fpA R p -> GzRdOpsNrLeafPfA.nrl_geoA 176 top lo -> GzRdOpsNrLeafPfA.nrl_fpA R 176 top ->
  p+248<=top-176 -> mem_inv psegsAS m -> stk psegsAS m lo sp ->
  rw_cells psegsAS m sp (E.slots junk p len (p+120)++regs) ->
  rw_cells psegsAS m p [C4 (wz have)] -> rw_cells psegsAS m (p+112) [C8 (wz sk)] ->
  rw_cells psegsAS m (p+8) [C8 (wz cursor)] -> rw_cells psegsAS m (p+16) [C8 (wz pos)] ->
  0<sk<=have -> have<2^31 ->
  evtF psegsAS R (fun ms=>exists final junk' r0 r1 b0 b1 b2 b3 r5 r7 r8 r9 r10 r11,
    ms=E.setup_state 796 p ra (wz sp) gp tp t0 t1 t2 r0 r1 b0 b1 b2 b3 (wz (-5)) a5 a6 a7
        r5 r7 r8 r9 r10 r11 t3 t4 t5 t6 fr fc final /\
    rw_cells psegsAS final sp (E.slots junk' p len (p+120)++regs) /\
    rw_cells psegsAS final p [C4 (wz (have-sk))] /\ rw_cells psegsAS final (p+8) [C8 (wz (cursor+sk))] /\
    rw_cells psegsAS final (p+16) [C8 (wz (pos+sk))] /\ rw_cells psegsAS final (p+112) [C8 (wz 0)] /\
    munch (writes top p) m final /\ wmono psegsAS m final /\ mem_inv psegsAS final /\ stk psegsAS final lo sp)
    (E.branch_state sk p len ra (wz sp) gp tp t0 t1 t2 s5 s7 s8 s9 s10 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros sp regs (AL & SZ & RV) (FPB & FPS) (floor & alignment & upper & lower & img) (RIMG & RSTK)
    APART MI ST FR CV CK CX CP covered width.
  pose proof (munch_refl (writes top p) m) as MU. unfold writes in MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (SV1:Z.shiftr p 3+SHB+31<=sp)
    by (unfold sp,amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold sp,HIGHMEM_LO in *. unfold E.branch_state,E.setup_state,E.slots in *.
  rewrite (proj2 (Z.eqb_neq sk 0) ltac:(lia)). Gr.gr_sv p AL SZ RV FPS.
  prepare_seek p FR regs AL SV ESV.
  Gr.shz_rd0 SZ SV. zstep. zstep. if_false.
  zstep. rewrite (Gr.zx32_smallL have) by lia. zstep. brF_f have_live;clear have_live.
  Gr.shz_rd SZ 14. zstep. zstep. if_false. do 3 zstep.
  destruct (Z.eq_dec sk have) as [equal|strict];[subst have;Gr.lts_f;zstep|Gr.lts_t].
  all: zstep;zstep;if_false;zstep;rewrite Gr.swrap32_smallL by lia;zstep.
  all: Gr.shz_rd SZ 1;zstep;zstep;if_false;do 3 zstep;Gr.zx32_id;do 2 zstep.
  all: Gr.shz_rd SZ 2;zstep;zstep;if_false;do 3 zstep.
  all: Gr.shz_rd SZ 14;zstep;zstep;if_false;do 3 zstep;zstep;brF_t done_skip;clear done_skip.
  all: replace (sk + -sk) with 0 in CK by ring.
  all: lazymatch type of FR with rw_cells _ ?mf ?addr (?a::?b::?c::?d::?rest) =>
    pose proof (rw_cells_merge psegsAS mf addr [] [a;b;c;d] rest FR) as merged end.
  all: unfold id in ESV;subst SV;apply evtF_done;do 14 eexists;split;[reflexivity|].
  all: exact (conj merged (conj CV (conj CX (conj CP (conj CK (conj MU (conj WM (conj MI ST)))))))).
Qed.

Module W := GzipGetsRefillWalkA.
Definition selected p top have cursor len gp tp t0 t1 t2 a3 a5 a6 a7 s7 s8 t3 t4 t5 t6 fr fc m :=
  let left:=len-1 in let amount:=Z.min have left in
  if have=?0 then MS (W.loop_regs p top (wz (AddrAS.f_gzgets+884)) gp tp t0 t1 t2 (wz p) (wz SHB) (wz io)
      a3 (wz (-5)) a5 a6 a7 (wz io) (wz (p+112)) s7 s8 (wz 0) left t3 t4 t5 t6) fr (wz AddrAS.f_gz_fetch) fc None m (seg_rom psegsAS)
  else MS (W.loop_regs p top (wz (AddrAS.f_gzgets+956)) gp tp t0 t1 t2 (wz cursor) (wz 10) (wz amount)
      a3 (wz (-5)) a5 a6 a7 (wz io) (wz (p+112)) s7 (wz cursor) (wz amount) left t3 t4 t5 t6)
      fr (wz AddrAS.f___interceptor_trampoline_memchr) fc None m (seg_rom psegsAS).

Lemma select R m p top have cursor len ra gp tp t0 t1 t2 a3 a5 a6 a7 s7 s8 s10 t3 t4 t5 t6 fr fc :
  gz_blkA m p -> gz_fpA R p -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  rw_cells psegsAS m p [C4 (wz have)] -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  0<=have<2^31 -> 1<len<=32768 ->
  evtF psegsAS R (fun ms=>ms=selected p top have cursor len gp tp t0 t1 t2 a3 a5 a6 a7 s7 s8 t3 t4 t5 t6 fr fc m)
    (MS (W.loop_regs p top ra gp tp t0 t1 t2 (wz 3) (wz SHB) (wz io) a3 (wz (-5)) a5 a6 a7
      (wz io) (wz (p+112)) s7 s8 s10 (len-1) t3 t4 t5 t6) fr (wz (AddrAS.f_gzgets+860)) fc None m (seg_rom psegsAS)).
Proof.
  intros block hfp image havecell nextcell range width. unfold selected;destruct (Z.eqb_spec have 0) as [->|positive].
  - apply W.call_empty;assumption.
  - eapply W.occupied;first [eassumption|lia].
Qed.

 
Lemma finish_one_at a4 R m top lo p junk old link ra gp tp t0 t1 t2 r0 r1 b0 b1 b2 b3
    a5 a6 a7 r5 r7 r8 r9 r10 r11 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc :
  GzRdOpsNrLeafPfA.nrl_geoA 176 top lo -> GzRdOpsNrLeafPfA.nrl_fpA R 176 top ->
  rw_cells psegsAS m (top-176) (E.slots junk p 1 (p+120)++Gr.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells psegsAS m io [C1 old] -> u8ro psegsAS m (shadow_of io) [Z_to_bv 8 0] -> rng R (shadow_of io) 1 ->
  mem_inv psegsAS m -> stk psegsAS m lo (top-176) ->
  evtF psegsAS R (fun ms=>exists final,ms=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz io) (wz SHB) (wz io) b3 a4
    a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None final (seg_rom psegsAS) /\
    rw_cells psegsAS final io [C1 (Z_to_bv 8 0)] /\ munch [(io,io+1);(top-176,top)] m final /\
    wmono psegsAS m final /\ mem_inv psegsAS final /\ stk psegsAS final lo top)
    (E.setup_state 796 p link (wz (top-176)) gp tp t0 t1 t2 r0 r1 b0 b1 b2 b3 a4 a5 a6 a7
      r5 r7 r8 r9 r10 r11 t3 t4 t5 t6 fr fc m).
Proof.
  intros (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) FR DST SD RF MI ST.
  pose proof (munch_refl [(io,io+1);(top-176,top)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (ios:0<io /\ io+1<=AddrAS.img_hi /\ shadow_of io+1<=HIGHMEM_LO)
    by (repeat split;apply Z.leb_le || apply Z.ltb_lt;reflexivity).
  change (shadow_of io) with 2148267884 in SD,RF,ios. unfold HIGHMEM_LO in SPL.
  unfold E.setup_state,E.slots,Gr.grd_savedA in *;cbn [app] in FR.
  do 5 zstep;if_true. do 3 zstep;GzipGetsOneWalkA.terminate_one SD FR ST top.
  replace (top-176+176) with top by ring. apply evtF_done;eexists;split;[reflexivity|].
  exact (conj DST (conj MU (conj WM (conj MI ST)))).
Qed.

Definition finish_one := finish_one_at (wz (-5)).
