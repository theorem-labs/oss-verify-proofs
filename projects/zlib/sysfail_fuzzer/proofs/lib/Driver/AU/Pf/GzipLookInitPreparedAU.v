(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Tac Arr InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState ZHooksS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA ArmStmtSAU GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA ShadowKitA GzipInitLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA Callee6a CalleeF6a AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInitStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitNativeAU GzipLookInitInputAU GzipLookResetPreAU
  GzipAvailFrameAU StreamAccessAU GzipLookInitLiftAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU. Module I:=GzipLookInitInputAU. Module Zc:=UncompressInitStmtA.
Module Lift:=GzipLookInitLiftAU.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation alloc:=ModelA.amallocD. Local Notation free:=ModelA.afreeD.

Theorem call {rc:runConstT} resv
  D T L R m st d lb lib fk ra sp gp tp fc lo B p pid n HA t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr :
  Zc.IIZ_LO_A<=D -> 1<=T -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> In (pid,p,n) lib -> 248<=n -> gz_blkA m p -> gz_fpA R p ->
  rw_cells image m (p+136) [C8 (wz 0)] -> rw_cells image m (p+144) [C4 (wz 0)] ->
  rw_cells image m (p+200) [C8 (wz 0)] -> rw_cells image m (p+208) [C8 (wz 0)] -> rw_cells image m (p+216) [C8 (wz 0)] ->
  exists j2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R
    (ZHooksS.zliftS (alloc resv) free ZHooksD.G0 (fun hk=>Lift.model ZHooksS.zgS (ZHooksS.gh_z hk)) d) st
    (fun r ps Rx final=>exists raw,snd r=Lift.returned d raw /\
       Zc.iiz_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R d st lb lib fk HA lo (p+136) j2 m
         (wz (DslZlibS.zt_errno (DState.d_t d))) (fst r,raw) ps Rx final)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (p+136)) (wz 31) (wz I.version_address) (wz 112) a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_inflateInit2_) fc None m (seg_rom image)).
Proof.
  intros depth ticks pre0 wf live extent (al & shadow & arange) (bodyfp & shfp) nxt cnt za zf opq.
  pose proof pre0 as [(h0 & _ & _ & _ & _ & sys & errno & _ & _ & _ & _ & global & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rows & _)].
  assert (width:0<Zc.IIZ_STACK_A<=D).
  { assert (0<Zc.IIZ_STACK_A<=Zc.IIZ_LO_A) by (split;apply Z.leb_le || apply Z.ltb_lt;reflexivity);lia. }
  pose proof (GzipLookResetPreAU.hook resv D T L R m st d lb lib fk ra sp tp fc lo B Zc.IIZ_STACK_A width ticks pre0)
    as (hp & reserve & clients & rel & aef & sched & tick & room & cfg & ids & inv & runtime & stack & page & high & _ & ceiling & aligned & stkshadow &
      thread & even & fmt & stkregion & stkshr & ireg & ishr).
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor).
  assert (member:In (GzCallAU.to_ablockS (pid,p,n)) (GzCallAU.gz_blocksA lb lib fk))
    by (apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp member) as above;change (AddrAUS.img_hi<=p) in above.
  pose proof (proj2 (proj2 (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp member))) as below;change (p+n<=ATOP) in below.
  pose proof (@ATOP_hi rc). assert (pos:0<=p) by (assert (0<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity);lia).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ hp member) as (_ & _ & _ & _ & _ & writable & _).
  change (wr_at image m p n) in writable.
  assert (w248:wr_at image m p 248) by (eapply wr_at_sub;[exact writable|lia|lia]).
  destruct (I.cells m p above w248 nxt cnt za zf opq) as (j1 & j2 & stream).
  destruct (I.version m inv global) as [version version_shadow].
  assert (sh:shz0 image m (p+136) 112) by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub image m p 248);first [exact shadow|lia]).
  assert (fp:rng R (p+136) 112) by (eapply rng_sub;[exact bodyfp|lia|lia]).
  assert (shregion:rng R (shadow_of (p+136)) (Z.of_nat (nshz (p+136) 112))).
  { eapply rng_sub;[exact shfp| |].
    all:unfold shadow_of,SHB;rewrite !Z.shiftr_div_pow2 by lia;rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia;Z.div_mod_to_equations;lia. }
  assert (sl:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (p+136+40) 16 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng R (p+136+40) 16).
  { first [pose proof (StreamAccessAU.slice L R _ _ m pid p n (p+136+40) 16 hp member ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & aw & _ & range)|
           pose proof (StreamAccessAU.slice AI L R _ _ m pid p n (p+136+40) 16 hp member ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & aw & _ & range)];exact (conj aw range). }
  destruct sl as [aw range].
  pose proof (GzipLookInitNativeAU.call AI resv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeF6a.asan_memset_run6aF_ok GzipInitLayoutA.errno) as native.
  exists j2. eapply Lift.run;[exact wf|]. eapply (native L R d st lb lib fk HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    fr fc lo (p+136) I.version_address (wz 0) j1 j2 (wz (DslZlibS.zt_errno (DState.d_t d)))).
  all:try eassumption.
  - pose proof (proj1 errno) as cell;rewrite thread in cell;exact cell.
  - lia.
  - exact (I.trace L rows).
  - split;[apply Z.leb_le|apply Z.ltb_lt];reflexivity.
  - Z.div_mod_to_equations;lia.
  - lia.
  - unfold amem_rng,HIGHMEM_LO,SHB in arange |- *;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.ZSTRM_SIZE_A;lia.
  - lia.
  - change (p+136+112<=lo);lia.
  - exists (GzCallAU.to_ablockS (pid,p,n));split;[exact member|]. change (p+16<=p+136 /\ p+136+112<=p+n);lia.
Qed.
