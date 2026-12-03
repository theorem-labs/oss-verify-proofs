(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCloseKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipGetsOneWalkA GzipGetsBufferedEntryA GzipGetsRefillStartA
  GzipGetsRefillWalkA GzipGetsSkipBufferA GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Module E := GzipGetsBufferedEntryA.
Module Gr := GzipReadFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation writes := GzipGetsSkipBufferA.writes.
Local Notation pc k := (wz (AddrAS.f_gzgets+k)).
Local Notation sh := shadow_of.

Definition seek_regs p top link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  mkR link (wz (top-176)) gp tp t0 t1 t2 (wz (sh p+1)) (wz (sh p+11)) a0 a1 a2 a3 a4 a5 a6 a7
    (wz p) (wz (p+8)) (wz (p+16)) (wz (sh p+18)) (wz (p+112)) (wz (p+88)) (wz (p+144))
    (wz (sh p)) (wz (sh p+2)) (wz (sh p+14)) t3 t4 t5 t6.

Lemma start_at a1 a2 a3 a4 R m top lo p len sk junk saved_ra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ra gp tp t0 t1 t2
    s5 s7 s8 s9 s10 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let sp:=top + -176 in let regs:=Gr.grd_savedA c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 saved_ra in
  gz_blkA m p -> gz_fpA R p -> GzRdOpsNrLeafPfA.nrl_geoA 176 top lo -> GzRdOpsNrLeafPfA.nrl_fpA R 176 top ->
  p+248<=top-176 -> mem_inv psegsAS m -> stk psegsAS m lo sp ->
  rw_cells psegsAS m sp (E.slots junk p len (p+120)++regs) ->
  evtF psegsAS R (fun ms=>exists final junk',
    ms=MS (seek_regs p top ra gp tp t0 t1 t2 (wz 3) (wz 3) (wz SHB) a3 a4 a5 a6 a7 t3 t4 t5 t6)
          fr (pc 408) fc None final (seg_rom psegsAS) /\
    rw_cells psegsAS final sp (E.slots junk' p len (p+120)++regs) /\
    munch [(top-176,top)] m final /\ wmono psegsAS m final /\ mem_inv psegsAS final /\ stk psegsAS final lo sp)
    (E.setup_state 312 p ra (wz sp) gp tp t0 t1 t2 (wz SHB) (wz(p+120)) (wz sk) a1 a2 a3 a4 a5 a6 a7
      s5 s7 s8 s9 s10 (wz(sh p+14)) t3 t4 t5 t6 fr fc m).
Proof.
  intros sp regs (AL & SZ & RV) (FPB & FPS) (floor & alignment & upper & lower & img) (RIMG & RSTK)
    APART MI ST FR.
  pose proof (munch_refl [(top-176,top)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (SV1:Z.shiftr p 3+SHB+31<=sp)
    by (unfold sp,amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold sp,HIGHMEM_LO in *. unfold E.setup_state,E.slots in *.
  Gr.gr_sv p AL SZ RV FPS.
  GzipGetsSkipBufferA.prepare_seek p FR regs AL SV ESV.
  lazymatch type of FR with rw_cells _ ?mf ?addr (?a::?b::?c::?d::?rest) =>
    pose proof (rw_cells_merge psegsAS mf addr [] [a;b;c;d] rest FR) as merged end.
  unfold id in ESV;subst SV;apply evtF_done;do 2 eexists;split;[reflexivity|].
  exact (conj merged (conj MU (conj WM (conj MI ST)))).
Qed.

Lemma start R m top lo p len sk junk saved_ra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ra gp tp t0 t1 t2
    s5 s7 s8 s9 s10 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let sp:=top + -176 in let regs:=Gr.grd_savedA c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 saved_ra in
  gz_blkA m p -> gz_fpA R p -> GzRdOpsNrLeafPfA.nrl_geoA 176 top lo -> GzRdOpsNrLeafPfA.nrl_fpA R 176 top ->
  p+248<=top-176 -> mem_inv psegsAS m -> stk psegsAS m lo sp ->
  rw_cells psegsAS m sp (E.slots junk p len (p+120)++regs) -> sk<>0 ->
  evtF psegsAS R (fun ms=>exists final junk',
    ms=MS (seek_regs p top ra gp tp t0 t1 t2 (wz 3) (wz 3) (wz SHB) (wz io) (wz (-5)) a5 a6 a7 t3 t4 t5 t6)
          fr (pc 408) fc None final (seg_rom psegsAS) /\
    rw_cells psegsAS final sp (E.slots junk' p len (p+120)++regs) /\
    munch [(top-176,top)] m final /\ wmono psegsAS m final /\ mem_inv psegsAS final /\ stk psegsAS final lo sp)
    (E.branch_state sk p len ra (wz sp) gp tp t0 t1 t2 s5 s7 s8 s9 s10 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros sp regs block fp geo area apart valid stack cells pending.
  unfold E.branch_state;rewrite (proj2 (Z.eqb_neq sk 0) pending).
  eapply start_at;first [exact block|exact fp|exact geo|exact area|exact apart|exact valid|exact stack|exact cells].
Qed.

Lemma call_fetch R m p top ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc eof available :
  gz_blkA m p -> gz_fpA R p -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  rw_cells psegsAS m p [C4 (wz 0)] -> rw_cells psegsAS m (p+88) [C4 (wz eof)] ->
  rw_cells psegsAS m (p+144) [C4 (wz available)] -> -2^31<=eof<2^31 -> 0<=available<2^32 ->
  eof=0 \/ available<>0 ->
  evtF psegsAS R (fun ms=>ms=MS (seek_regs p top (pc 572) gp tp t0 t1 t2 (wz p) (wz 0) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
    fr (wz AddrAS.f_gz_fetch) fc None m (seg_rom psegsAS))
    (MS (seek_regs p top ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
      fr (pc 408) fc None m (seg_rom psegsAS)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG have ef ag efr agr live. unfold seek_regs.
  Gr.gr_sv p AL SZ RV FPS. Gr.shz_rd0 SZ SV.
  zstep. zstep. if_false. zstep. zstep. if_true.
  Gr.shz_rd SZ 11. zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep.
  destruct (Z.eq_dec eof 0) as [->|before].
  - if_true. zstep. zstep. unfold id in ESV;subst SV. apply evtF_done;reflexivity.
  - rewrite (GzipReadWrapperStatusA.distinct eof 0) by lia;cbv iota.
    Gr.shz_rd SZ 18. zstep. zstep. if_false. zstep. zstep.
    assert (nz:bv_eqb (sx32 (wz available)) (wz 0)=false).
    { destruct (Z_lt_dec available (2^31)).
      - rewrite sx32_small by lia;apply GzipReadWrapperStatusA.distinct;intuition lia.
      - rewrite GzCloseKitP.sx32_big by lia;apply GzipReadWrapperStatusA.distinct;intuition lia. }
    rewrite nz;cbv iota.
    zstep. zstep. unfold id in ESV;subst SV. apply evtF_done;reflexivity.
Qed.

Lemma drain R m p top lo ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc have sk cursor pos :
  0<have<sk -> have<2^31 -> sk<2^63 -> p+248<=lo -> gz_blkA m p -> gz_fpA R p ->
  rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) -> mem_inv psegsAS m -> stk psegsAS m lo (top-176) ->
  rw_cells psegsAS m p [C4 (wz have)] -> rw_cells psegsAS m (p+112) [C8 (wz sk)] ->
  rw_cells psegsAS m (p+8) [C8 (wz cursor)] -> rw_cells psegsAS m (p+16) [C8 (wz pos)] ->
  evtF psegsAS R (fun ms=>exists final,
    ms=MS (seek_regs p top ra gp tp t0 t1 t2 (wz (sk-have)) (wz have) (wz 0) (wz (cursor+have))
      a4 a5 a6 a7 t3 t4 t5 t6) fr (pc 408) fc None final (seg_rom psegsAS) /\
    rw_cells psegsAS final p [C4 (wz 0)] /\ rw_cells psegsAS final (p+112) [C8 (wz (sk-have))] /\
    rw_cells psegsAS final (p+8) [C8 (wz (cursor+have))] /\ rw_cells psegsAS final (p+16) [C8 (wz (pos+have))] /\
    munch [(p,p+4);(p+8,p+24);(p+112,p+120)] m final /\ wmono psegsAS m final /\
    mem_inv psegsAS final /\ stk psegsAS final lo (top-176))
    (MS (seek_regs p top ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
      fr (pc 408) fc None m (seg_rom psegsAS)).
Proof.
  intros amount width signed below (AL & SZ & RV) (FPB & FPS) RIMG MI ST CV CK CX CP.
  pose proof (munch_refl [(p,p+4);(p+8,p+24);(p+112,p+120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold seek_regs. Gr.gr_sv p AL SZ RV FPS. Gr.shz_rd0 SZ SV. zstep. zstep. if_false.
  zstep. rewrite (Gr.zx32_smallL have) by lia. zstep. brF_f live;clear live.
  Gr.shz_rd SZ 14. zstep. zstep. if_false. do 3 zstep. Gr.lts_f. zstep.
  zstep. zstep. if_false. zstep. rewrite Gr.swrap32_smallL by lia. zstep.
  Gr.shz_rd SZ 1. zstep. zstep. if_false. do 3 zstep. Gr.zx32_id. do 2 zstep.
  Gr.shz_rd SZ 2. zstep. zstep. if_false. do 3 zstep.
  Gr.shz_rd SZ 14. zstep. zstep. if_false. do 3 zstep. zstep. brF_f pending;clear pending.
  replace (have-have) with 0 in CV by ring. unfold id in ESV;subst SV.
  apply evtF_done;eexists;split;[reflexivity|].
  exact (conj CV (conj CK (conj CX (conj CP (conj MU (conj WM (conj MI ST))))))).
Qed.
