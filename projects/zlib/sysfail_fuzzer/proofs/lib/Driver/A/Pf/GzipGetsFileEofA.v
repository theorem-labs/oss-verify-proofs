(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzRepsCA GzReadSA GzCallA GzCallInstSA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchCallerFrameA GzipGetsBufferedEntryA
  GzipGetsRefillWalkA GzipReadFrameA GzRdOpsNrLeafPfA GzipUngetcCallA GzipGetcIdleA
  GzipReadFileStartFrameA GzipReadBufferLoopFrameA GzipReadBufferLoopEndA GzipGetsBufferedEndA GzipGetsBufferedInputsA
  CharNativeRepresentationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Module E := GzipGetsBufferedEntryA.
Module W := GzipGetsRefillWalkA.
Module FC := GzipFetchCallerFrameA.
Module N := GzRdOpsNrLeafPfA.
Local Notation zero := (Z_to_bv 8 0).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation pc offset := (wz (AddrAS.f_gzgets+offset)).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation post := GzipGetcIdleA.native_post.
Local Notation window d lib p g n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).

Local Lemma leave R m p top lo n junk link ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r6 r7 r8 t3 t4 t5 t6
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc :
  1<n<=32768 -> N.nrl_geoA 176 top lo -> N.nrl_fpA R 176 top ->
  rw_cells psegsAS m (top-176) (E.slots junk p n 3++GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  mem_inv psegsAS m -> stk psegsAS m lo (top-176) ->
  evtF psegsAS R (fun ms=> ms=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz 0) (wz n) (wz io) a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None m (seg_rom psegsAS) /\ stk psegsAS m lo top)
    (MS (W.loop_regs p top link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (wz io) r6 r7 r8 (wz 0) (n-1) t3 t4 t5 t6) fr (pc 1148) fc None m (seg_rom psegsAS)).
Proof.
  intros width (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) FR MI ST.
  unfold W.loop_regs,E.slots,GzipReadFrameA.grd_savedA in *;cbn [app] in FR.
  do 3 zstep. brF_f distinct_len;clear distinct_len. do 2 zstep. if_false. do 2 zstep.
  do 14 zstep. release_frame FR ST top;zstep. replace (top-176+176) with top by lia.
  apply evtF_done;exact (conj eq_refl ST).
Qed.

Local Lemma mark {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n junk ra sp gp tp
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 dest r6 r7 r8 r10 left t3 t4 t5 t6
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc :
  let top:=bv_unsigned sp in let regs:=GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4368<=D -> 1<n<=32768 -> gz_mode g=GZ_READ -> gz_have g=0 ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  FC.saved FC.gzgets p m R top lo (E.slots junk p n 3++regs) ->
  evtF psegsAS R (fun ms=>exists final,
    ms=MS (W.loop_regs p top (pc 884) gp tp t0 t1 t2 (wz (p+92)) (wz 1) (wz SHB) a3 a4 a5 a6 a7
      dest r6 r7 r8 (wz 0) left t3 t4 t5 t6) fr (pc 1148) fc None final (seg_rom psegsAS) /\
    handle final d lib p (gz_set_past 1 g) /\ rw_cells psegsAS final (p+92) [C4 (wz 1)] /\
    munch [(p+92,p+96)] m final /\ wmono psegsAS m final /\ mem_inv psegsAS final /\ stk psegsAS final lo (top-176) /\
    rw_cells psegsAS final (top-176) (E.slots junk p n 3++regs))
    (MS (W.loop_regs p top (pc 884) gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7
      dest r6 r7 r8 r10 left t3 t4 t5 t6) fr (pc 884) fc None m (seg_rom psegsAS)).
Proof.
  intros top regs depth width mode empty parent hand (block & (slots & free & valid & geo & fp) & apart & hfp).
  change (rw_cells psegsAS m (top-176) (E.slots junk p n 3++regs)) in slots.
  change (stk psegsAS m lo (top-176)) in free.
  destruct (GzipReadBufferLoopEndA.fields m _ p g (proj1 (proj1 hand)) mode) as (have & _ & past & _).
  rewrite empty in have.
  pose proof (GzipUngetcCallA.field m (top-176) _ 64%nat _ slots eq_refl) as base.
  eapply evtF_mono;[eapply W.file_eof;[exact block|exact hfp|exact (proj1 fp)|exact have|exact past|exact (proj2 fp)|exact base|exact valid]|].
  intros cut (final & -> & flag & changes & wm & valid').
  pose proof (GzipReadBufferLoopFrameA.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth parent hand)
    as (above & upper & floor & stack & _). fold top in stack.
  assert (frame:rw_cells psegsAS final (top-176) (E.slots junk p n 3++regs)).
  { eapply rw_cells_transport;[exact slots|exact changes|exact wm|].
    change (disjoint_from [(p+92,p+96)] (top-176) 176). cbn [disjoint_from];intuition lia. }
  assert (free':stk psegsAS final lo (top-176)) by (eapply A_dkitF.stk_wmonoA;[exact free|change (AddrAS.img_hi<=lo);lia|exact wm]).
  assert (hand':handle final d lib p (gz_set_past 1 g)).
  { exact (GzipReadBufferLoopEndA.restore_past false resv D T L R m final st d lb lib fk ra sp tp fc lo B p g
      depth parent hand mode changes wm flag). }
  exists final;exact (conj eq_refl (conj hand' (conj flag (conj changes (conj wm (conj valid' (conj free' frame))))))).
Qed.

Local Lemma finish_fetch {rc:runConstT} (failed:bool) resv D T L R m st d lb lib fk lo B p g n junk ra sp gp tp
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 dest r6 r7 r8 r10 left t3 t4 t5 t6
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc :
  let top:=bv_unsigned sp in let regs:=GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4368<=D -> 1<n<=32768 -> gz_mode g=GZ_READ -> gz_have g=0 ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  FC.saved FC.gzgets p m R top lo (E.slots junk p n 3++regs) ->
  evtF psegsAS R (fun ms=>exists final,
    ms=MS (W.loop_regs p top (pc 884) gp tp t0 t1 t2 (if failed then wz (-1) else wz (p+92)) (if failed then wz (-1) else wz 1) (if failed then a2 else wz SHB) a3 a4 a5 a6 a7
      dest r6 r7 r8 (wz 0) left t3 t4 t5 t6) fr (pc 1148) fc None final (seg_rom psegsAS) /\
    handle final d lib p (if failed then g else gz_set_past 1 g) /\ rw_cells psegsAS final (p+92) [C4 (wz (if failed then gz_past g else 1))] /\
    munch [(p+92,p+96)] m final /\ wmono psegsAS m final /\ mem_inv psegsAS final /\ stk psegsAS final lo (top-176) /\
    rw_cells psegsAS final (top-176) (E.slots junk p n 3++regs))
    (MS (W.loop_regs p top (pc 884) gp tp t0 t1 t2 (wz (if failed then -1 else 0)) a1 a2 a3 a4 a5 a6 a7
      dest r6 r7 r8 r10 left t3 t4 t5 t6) fr (pc 884) fc None m (seg_rom psegsAS)).
Proof.
  destruct failed;cbn beta iota zeta.
  2:{ apply mark. }
  intros depth width mode empty parent hand (block & (frame & stack & valid & geo & fp) & apart & hfp).
  destruct (GzipReadBufferLoopEndA.fields m _ p g (proj1 (proj1 hand)) mode) as (have & _ & past & _).
  rewrite empty in have. eapply evtF_mono;[eapply W.failed_empty;[exact block|exact hfp|exact (proj1 fp)|exact have]|].
  intros ms ->. exists m. exact (conj eq_refl (conj hand (conj past (conj (munch_refl _ _) (conj (wmono_refl _ _)
    (conj valid (conj stack frame))))))).
Qed.

Theorem empty_result {rc:runConstT} (failed:bool) resv D T L R m st d lb lib fk lo B p g n junk ra sp gp tp
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 r6 r7 r8 t3 t4 t5 t6
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc :
  let top:=bv_unsigned sp in let regs:=GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4368<=D -> 1<n<=32768 -> gz_mode g=GZ_READ -> gz_have g=0 ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  FC.saved FC.gzgets p m R top lo (E.slots junk p n 3++regs) ->
  evtF psegsAS R (fun ms=>exists final,
    ms=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz 0) (wz n) (wz io) a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None final (seg_rom psegsAS) /\
    handle final d lib p (if failed then g else gz_set_past 1 g) /\ rw_cells psegsAS final (p+92) [C4 (wz (if failed then gz_past g else 1))] /\
    munch [(p+92,p+96)] m final /\ wmono psegsAS m final /\ mem_inv psegsAS final /\ stk psegsAS final lo top /\
    (forall old,rw_cells psegsAS m io [CB 32769 old] -> rw_cells psegsAS final io [CB 32769 old]) /\
    post D sp tp L R lb lib fk (window d lib p g n) lo m st d final lib fc B R)
    (MS (W.loop_regs p top (pc 884) gp tp t0 t1 t2 (wz (if failed then -1 else 0)) a1 a2 a3 a4 a5 a6 a7
      (wz io) r6 r7 r8 (wz 0) (n-1) t3 t4 t5 t6) fr (pc 884) fc None m (seg_rom psegsAS)).
Proof.
  intros top regs depth width mode empty parent hand caller.
  pose proof caller as (block & (_ & _ & _ & geo & fp) & _).
  eapply evtF_cut;[exact (finish_fetch failed resv D T L R m st d lb lib fk lo B p g n junk ra sp gp tp
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz io) r6 r7 r8 (wz 0) (n-1) t3 t4 t5 t6
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc depth width mode empty parent hand caller)|].
  intros cut (final & -> & hand' & flag & changes & wm & valid' & free' & frame).
  pose proof (GzipReadBufferLoopFrameA.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth parent hand)
    as (above & _).
  eapply evtF_mono;[eapply leave;first [eassumption|lia]|].
  intros returned (-> & stack').
  exists final. split;[reflexivity|]. split;[exact hand'|]. split;[exact flag|]. split;[exact changes|].
  split;[exact wm|]. split;[exact valid'|]. split;[exact stack'|]. split.
  - intros old before. eapply rw_cells_transport;[exact before|exact changes|exact wm|].
    assert (io+32769<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity).
    change (disjoint_from [(p+92,p+96)] io 32769). cbn [disjoint_from];intuition lia.
  - eapply GzipReadBufferLoopFrameA.caller;first [eassumption|lia|idtac].
    eapply munch_weaken;[|exact changes]. intros a away;cbn [outside] in *;intuition lia.
Qed.

 
Theorem prefix_result {rc:runConstT} (failed:bool) resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 r6 r7 r8 r10 t3 t4 t5 t6
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc :
  let top:=bv_unsigned sp in let off:=count prior in let left:=n-off-1 in
  let regs:=GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4368<=D -> 0<off<n -> n<=32768 -> gz_mode g=GZ_READ -> gz_have g=0 ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  FC.saved FC.gzgets p m R top lo (E.slots junk p n 3++regs) ->
  GzReadSA.buf_bytesA io prior m -> rw_cells psegsAS m io [CB 32769 old] ->
  evtF psegsAS R (fun ms=>exists v1 v2 final,
    ms=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz io) v1 v2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None final (seg_rom psegsAS) /\
    handle final d lib p (if failed then g else gz_set_past 1 g) /\ rw_cells psegsAS final (p+92) [C4 (wz (if failed then gz_past g else 1))] /\
    GzReadSA.buf_bytesA io (prior++[0]) final /\
    rw_cells psegsAS final io [CB 32769 (GzStateP.zbytes (prior++[0])++skipn (S (length prior)) old)] /\
    munch [(p+92,p+96);(io+off,io+off+1)] m final /\ wmono psegsAS m final /\
    mem_inv psegsAS final /\ stk psegsAS final lo top /\
    post D sp tp L R lb lib fk (window d lib p g n) lo m st d final lib fc B R)
    (MS (W.loop_regs p top (pc 884) gp tp t0 t1 t2 (wz (if failed then -1 else 0)) a1 a2 a3 a4 a5 a6 a7
      (wz (io+off)) r6 r7 r8 r10 left t3 t4 t5 t6) fr (pc 884) fc None m (seg_rom psegsAS)).
Proof.
  intros top off left regs depth used width mode empty parent hand caller prefix full.
  pose proof caller as (block & (_ & _ & _ & geo & fp) & _).
  assert (image:0<io /\ io+32769<=AddrAS.img_hi /\ AddrAS.img_hi<SHB /\ SHB<HIGHMEM_LO)
    by (repeat split;apply Z.leb_le || apply Z.ltb_lt;reflexivity).
  pose proof (GzipReadBufferLoopFrameA.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth parent hand)
    as (above & upper & floor & stack & _).
  destruct (GzipGetsBufferedInputsA.terminator_at resv D T L R m st d lb lib fk ra sp tp fc lo B old off
    parent (proj1 fp) ltac:(lia) full) as (b & byte & byte_window & sh & shadow_window).
  eapply evtF_cut;[exact (finish_fetch failed resv D T L R m st d lb lib fk lo B p g n junk ra sp gp tp
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz (io+off)) r6 r7 r8 r10 left t3 t4 t5 t6
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc depth ltac:(lia) mode empty parent hand caller)|].
  intros marked (mid & -> & active & flag & past_write & past_mono & mid_valid & mid_stack & frame).
  assert (byte_mid:rw_cells psegsAS mid (io+off) [C1 b]).
  { eapply rw_cells_transport;[exact byte|exact past_write|exact past_mono|].
    change (disjoint_from [(p+92,p+96)] (io+off) 1);cbn [disjoint_from];intuition lia. }
  assert (sh_mid:u8ro psegsAS mid (shadow_of (io+off)) [zero]).
  { eapply u8ro_transport;[exact sh|exact past_write|].
    change (disjoint_from [(p+92,p+96)] (shadow_of (io+off)) 1).
    pose proof block as (_ & _ & area). clear -image width used area.
    unfold amem_rng,shadow_of,SHB,HIGHMEM_LO in *;cbn [disjoint_from].
    rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;intuition lia. }
  unfold E.slots in frame. replace (shadow_of p+15) with (shadow_of (p+120)) in frame
    by (unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  eapply evtF_mono;[exact (GzipGetsBufferedEndA.finish_regs R mid p top lo n off junk b r6 r7 r8 (wz 0) left
    (pc 884) ra gp tp t0 t1 t2 (if failed then wz (-1) else wz (p+92)) (if failed then wz (-1) else wz 1) (if failed then a2 else wz SHB) a3 a4 a5 a6 a7 t3 t4 t5 t6
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc used width geo fp frame byte_mid byte_window sh_mid shadow_window mid_valid mid_stack)|].
  intros returned (v1 & v2 & final & -> & nul & nul_write & nul_mono & valid & free).
  assert (changes:munch [(p+92,p+96);(io+off,io+off+1)] m final).
  { eapply munch_trans;eapply munch_weaken;[|exact past_write| |exact nul_write];intros a away;cbn [outside] in *;tauto. }
  pose proof (wmono_trans _ _ _ _ past_mono nul_mono) as mono.
  assert (flag':rw_cells psegsAS final (p+92) [C4 (wz (if failed then gz_past g else 1))]).
  { eapply rw_cells_transport;[exact flag|exact nul_write|exact nul_mono|].
    change (disjoint_from [(io+off,io+off+1)] (p+92) 4);cbn [disjoint_from];intuition lia. }
  assert (represented:handle final d lib p (if failed then g else gz_set_past 1 g)).
  { eapply (CharNativeRepresentationA.handle_kept mid final d lb lib fk p _ active nul_mono).
    pose proof parent as [(heap & _) _].
    intros id addr len member. pose proof (AMalloc_iface.AI_block_bounds AInstanceFSA.AI_SA _ _ _ _ _ _ heap member) as (low & _ & high).
    pose proof (AMalloc_iface.AI_block AInstanceFSA.AI_SA _ _ _ _ _ _ _ _ heap member) as (positive & _).
    change (AddrAS.img_hi<=addr) in low. change (addr+len<=ATOP) in high.
    split;[lia|]. intros x inside. pose proof (@ATOP_hi rc).
    assert (shadow:SHB<=shadow_of x<HIGHMEM_LO)
      by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    split;apply nul_write;rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in *;lia);
      cbn [outside];intuition lia. }
  assert (prior':GzReadSA.buf_bytesA io prior final).
  { eapply rw_cells_transport;[exact prefix|exact changes|exact mono|].
    cbn [cells_size csize];rewrite Nat.add_0_r;fold off;cbn [disjoint_from];intuition lia. }
  assert (cell:rw_cells psegsAS final (io+off) [CB 1 [zero]]).
  { destruct nul as ((_ & bytes) & writable);split;[split;[cbn;auto|exact bytes]|exact writable]. }
  assert (out:GzReadSA.buf_bytesA io (prior++[0]) final).
  { unfold GzReadSA.buf_bytesA,GzStateP.zbytes;rewrite length_app,map_app.
    apply stage_siteSA_io_proof.rw_cells_CB_appA;[exact prior'|exact cell]. }
  set (used_n:=S (length prior)). set (remaining:=(32769-used_n)%nat).
  assert (nz:Z.of_nat used_n=off+1) by (unfold used_n,off;lia).
  assert (fits:(used_n<=32769)%nat) by (apply Nat2Z.inj_le;rewrite nz;change (off+1<=32769);lia).
  assert (size:(used_n+remaining)%nat=32769%nat) by (unfold remaining;rewrite Nat.add_comm;apply Nat.sub_add;exact fits).
  assert (array:rw_cells psegsAS final io [CB 32769 (GzStateP.zbytes (prior++[0])++skipn used_n old)]).
  { rewrite <-size. apply stage_siteSA_io_proof.rw_cells_CB_appA.
    - unfold GzReadSA.buf_bytesA in out. replace used_n with (length (prior++[0])) by (unfold used_n;rewrite length_app;cbn;lia);exact out.
    - eapply rw_cells_transport;[apply stage_siteSA_io_proof.rw_cells_CB_suffixA;rewrite size;exact full|exact changes|exact mono|].
      pose proof (f_equal Z.of_nat size) as total;rewrite Nat2Z.inj_add,nz in total.
      change (off+1+Z.of_nat remaining=32769) in total. cbn [cells_size csize];rewrite Nat.add_0_r,nz.
      cbn [disjoint_from];intuition lia. }
  exists v1,v2,final. split;[reflexivity|]. split;[exact represented|]. split;[exact flag'|].
  split;[exact out|]. split;[exact array|]. split;[exact changes|]. split;[exact mono|].
  split;[exact valid|]. split;[exact free|].
  eapply GzipReadBufferLoopFrameA.caller;first [exact parent|eassumption|lia|idtac].
  eapply munch_weaken;[|exact changes]. intros a away;cbn [outside] in *;intuition lia.
Qed.

Definition run {rc:runConstT} := @empty_result rc false.
Definition run_prefix {rc:runConstT} := @prefix_result rc false.
