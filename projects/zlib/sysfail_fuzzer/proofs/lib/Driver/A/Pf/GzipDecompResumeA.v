(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipInputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipFreshStatement GzInflCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipInflateLiftA GzipInflateReturnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamInitStaticA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateHead InflateCarDef GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvCall.
Import -(notations) ZIface InflateState GzHeader.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflCtx6a.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation psa_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m.
#[local] Abbreviation psa_so := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
#[local] Abbreviation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation to_ablockS := GzCallA.to_ablockS.
#[local] Abbreviation bmapA := LibBlkMapA.bmapA.
Local Notation wz z := (Z_to_bv 64 z).


#[local] Abbreviation inf_blksS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks.

Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc.GzipFreshStatement.
Module Lift := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipInflateLiftA.
Module Returns := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipInflateReturnA.
Import GzInflCallSA.
Local Abbreviation AI := AInstanceFSA.AI_SA.
Local Abbreviation gz_infrep := GzRepsCA.gz_infrepCA.
Local Abbreviation sm_freeS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free.
Local Abbreviation ck_tabs_shz0S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmt.ck_tabs_shz0.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzDecompWalkPfA GzRdOpsNrLeafPfA.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzDecompWalkPfA.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcUwhookA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_uwhookA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
Module N := GzRdOpsNrLeafPfA.
Module H := GzHandleSA.
Module Malloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module Cells := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_uwhookA.

Section Resume.
Context {rc : runConstT}.
Variables (L : alayout) (RNG : footprint) (d : DSA) (s : PStateA)
  (LB LBL : list ablk3) (FK : list ablock) (m : mem) (gp tp s3 last : word)
  (SP p had lo inp outp out_cap : Z) (inb : list Z) (ist : inflate_state).

Local Notation returned := (gzi_postA AI gz_infrep (wz (AddrAS.f_gz_decomp + 232)) (wz (SP + -144)) gp tp (wz p) (wz (p + 68)) (wz (p + 168)) (s3) (wz (p + 144)) (wz (p + 136)) (wz (shadow_of p + 18)) (wz (-3)) (wz SHB) (wz had) (wz (shadow_of p + 21)) (last) L RNG d s LB LBL FK lo (p + 136) inp outp out_cap
           inb ist m).
Local Notation resume := (wz (AddrAS.f_gz_decomp + 232)).
Local Notation image := psegsAS.
Local Notation left zr := (out_cap - zlength (zr_output zr)).

Definition protected a :=
  0 <= a < 2^64 /\
  Malloc.aclient_addr (Malloc.aci AI) (map to_ablockS (LB ++ LBL) ++ FK)
    (bv_unsigned (wz (SP + -144))) a /\
  ~ gzi_xA (bmapA (DState.d_blocks d) LBL) (p+136) ist outp out_cap a.

Lemma inspect st zr header ds ps footprint' ms :
  returned (((st,zr),header),ds) ps footprint' ms ->
  H.gz_blkA m p -> H.gz_fpA RNG p -> N.nrl_fpA RNG 144 SP ->
  gzi_in_blocksA (LB ++ LBL) p 248 ->
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc m',
    ms = Walk.gdc_at_msA (AddrAS.f_gz_decomp + 232) p had s3 last resume gp tp
      t0 t1 t2 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc m' SP /\
    rw_cells image m' (p+168) [C4 (wz (left zr))] /\
    H.gz_blkA m' p /\ H.gz_fpA footprint' p /\ N.nrl_fpA footprint' 144 SP /\
    Mem.mem_inv image m' /\ stk image m' lo (bv_unsigned (wz (SP + -144))) /\
    LazyCallRegion.agrees image protected m m'.
Proof.
  intros (growth & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
    FR & fc & m' & nb & NL & machine & frm & shape & err & count & ids & unique & related & heap & so &
    cells & inv & runtime & errcell & stk & shadow & frame & rc_bound & perm & represented & cursors & rest)
    (aligned & _ & area) (hf & hs) (code & sf) (b & listed & low & high).
  assert (block : H.gz_blkA m' p).
  { split; [exact aligned|]. split; [|exact area].
    assert (member : In (to_ablockS b) (map to_ablockS (LB ++ NL ++ LBL) ++ FK)).
    { apply in_or_app. left. apply in_map. apply in_app_or in listed as [found|found].
      - apply in_or_app. now left.
      - apply in_or_app. right. apply in_or_app. now right. }
    destruct b as [[id base] size].
    eapply (ZcUwhookA.shz0_blkU AI L footprint' _ _ m' id base size p 248 heap member);
      first [exact low|exact high|exact aligned|reflexivity|lia]. }
  assert (hfp : H.gz_fpA footprint' p) by
    (split; eapply ITreeAU2.rng_fp_le; eassumption).
  assert (sfp : N.nrl_fpA footprint' 144 SP) by
    (split; eapply ITreeAU2.rng_fp_le; eassumption).
  destruct cursors as (_ & _ & _ & output).
  replace (p+136+AddrAS.o_z_stream__avail_out) with (p+168) in output by
    (change AddrAS.o_z_stream__avail_out with 32; lia).
  subst ms. assert (pc : ret_pc resume = resume) by (apply bv_eq; vm_compute; reflexivity). rewrite pc.
  exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,FR,fc,m'.
  split; [reflexivity|]. split; [exact output|]. split; [exact block|]. split; [exact hfp|].
  split; [exact sfp|]. split; [exact inv|]. split; [exact stk|].
  intros a (range & client & outside). exact (frame a range client outside).
Qed.

Lemma no_new_output st zr header ds ps footprint' ms :
  returned (((st,zr),header),ds) ps footprint' ms ->
  H.gz_blkA m p -> H.gz_fpA RNG p -> N.nrl_fpA RNG 144 SP ->
  gzi_in_blocksA (LB ++ LBL) p 248 ->
  0 <= had -> had <= left zr -> left zr < 2^31 ->
  evtF image footprint'
    (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc m',
      ms' = Walk.gdc_at_msA (AddrAS.f_gz_decomp + 268) p had s3 (wz (zr_rc zr))
        resume gp tp t0 t1 t2 (wz (left zr)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc m' SP /\
      ms_mem ms = m' /\ H.gz_blkA m' p /\ H.gz_fpA footprint' p /\ N.nrl_fpA footprint' 144 SP)
    ms.
Proof.
  intros result block0 hf sf owned h0 hn htop.
  destruct (inspect _ _ _ _ _ _ _ result block0 hf sf owned) as
    (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR & fc & m' &
     -> & output & block & hfp & sfp & _).
  eapply evtF_mono.
  - eapply (Walk.gz_decomp_infl_noout_walkA s3 last resume gp tp t0 t1 t2 (wz (zr_rc zr))
      a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc m' p had (left zr) footprint' SP output block sfp hfp h0 hn htop).
  - intros ms' [scratch ->]. exists t0,t1,t2,scratch,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,FR,fc,m'.
    exact (conj eq_refl (conj eq_refl (conj block (conj hfp sfp)))).
Qed.

Section Output.
Variables (junk : list byte) (ra0 s0 s1 s2 s3' s4 s5 s6 s7 s8 s9 s10 s11 : word).
Local Notation saved := (Walk.gdc_spillA junk p ++ Walk.gdc_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3' s2 s1 s0 ra0).

Lemma made_output st zr header ds ps footprint' ms hw :
  returned (((st,zr),header),ds) ps footprint' ms ->
  H.gz_blkA m p -> H.gz_fpA RNG p -> N.nrl_fpA RNG 144 SP ->
  gzi_in_blocksA (LB ++ LBL) p 248 ->
  0 <= left zr < had -> had < 2^31 -> N.nrl_geoA 144 SP lo ->
  (p+248 <= SP-144 \/ SP <= p) ->
  rw_cells image m (SP + -144) saved -> rw_cells image m (p+68) [C4 (wz hw)] ->
  (forall a, SP-144 <= a < SP \/ p+68 <= a < p+72 -> protected a) ->
  evtF image footprint'
    (fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc before,
      ms_mem ms = before /\ LazyCallRegion.agrees image protected m before /\
      Walk.gdc_out_postA p
        (fun scratch after => Walk.gdc_at_msA (AddrAS.f_gz_decomp+268) p had s3 (wz (zr_rc zr))
          resume gp tp t0 t1 t2 (wz (left zr)) scratch a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc after SP)
        saved before SP lo ms') ms.
Proof.
  intros result block0 hf sf owned [low less] size geo apart saved0 mode0 caller.
  destruct (inspect _ _ _ _ _ _ _ result block0 hf sf owned) as
    (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR & fc & m' &
     -> & output & block & hfp & sfp & inv & stack & preserved).
  assert (sfr : rw_cells image m' (SP + -144) saved).
  { eapply Cells.rw_cells_eqonU; [exact saved0|].
    intros a range. apply preserved, caller. left.
    change (Z.of_nat (cells_size saved)) with 144 in range. lia. }
  assert (mode : rw_cells image m' (p+68) [C4 (wz hw)]).
  { eapply Cells.rw_cells_eqonU; [exact mode0|].
    intros a range. apply preserved, caller. right. change (p+68 <= a < p+68+4) in range. lia. }
  assert (spval : bv_unsigned (wz (SP + -144)) = SP + -144).
  { apply Mem.wa_unsigned. destruct geo as (_ & _ & upper & lower & _). unfold HIGHMEM_LO in lower. lia. }
  rewrite spval in stack.
  eapply evtF_mono.
  - eapply (Walk.gz_decomp_infl_out_walkA s3 last resume gp tp t0 t1 t2 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
      t3 t4 t5 t6 FR fc m' p had (left zr) hw footprint' SP lo junk ra0 s0 s1 s2 s3' s4 s5 s6 s7 s8 s9 s10 s11).
    exact (conj low (conj less (conj size (conj output (conj mode (conj block
      (conj (conj sfr (conj stack (conj inv (conj geo sfp)))) (conj apart hfp)))))))).
  - intros ms' post. exists t0,t1,t2,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,FR,fc,m'.
    exact (conj eq_refl (conj preserved post)).
Qed.
End Output.
End Resume.
