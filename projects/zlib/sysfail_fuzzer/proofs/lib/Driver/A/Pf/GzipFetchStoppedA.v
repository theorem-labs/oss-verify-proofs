(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells MState Frame Step Tac Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA DslZlibS GzReadRun GzReadM GzReadFuel GzReadFuelSPf GzErrorS StrError GzBoundS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchModelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2 GzWriteSA GzRepsCA GzCallA ZliftTblA GzDpostMonoA GzDpostSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchCyclePublicA GzipFetchSeriousA GzipReadModeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzEntryKitA GzStateA GzStateKeepA GzRepsCKeepA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
Import ListNotations. Local Open Scope Z_scope.
Module S:=GzipFetchCycleStateA. Module F:=S.F. Module Base:=S.Base. Module W:=GzReadSAW2.
Local Notation img:=psegsAS. Local Notation wz:=(Z_to_bv 64).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation gd:=GzRepsCA.gz_defrepCA. Local Notation gi:=GzRepsCA.gz_infrepCA.
Local Notation hand:=(GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinA.pin img AciLocaleSA.LOCP_SA).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.
Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Module C:=GzCallInstSA.
Section Public.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (L:Base.alayout) (lb:list block) (fk:list Base.ablock) (lo B p:Z)
 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word)
 (R:footprint) (m:word->option byte) (d:DS) (st:ModelA.PStateA) (lib:list block) (g:gzst) (fc:bv 32).
Local Notation top:=(bv_unsigned sp).
Local Notation q:=(top-208).
Local Notation ticks:=GzReadPW2.GZFETCH_TICKS_W.
Theorem run f t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  4368<=D -> F.pre resv D ticks L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g -> W.rd_f2sA g d ->
  gz_mode g=GZ_READ -> bv_unsigned a0=p -> gz_err g<>0 -> gz_err g<> -5 -> gz_again g=0 ->
  GzipFetchCyclePublicA.implementation resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m d st lib g fc f
     t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr.
Proof.
  intros deep parent initial file read addr ne0 ne5 retry. pose proof initial as [[physical rest] live].
  assert (owned:GzStateBlkA.gz_in_heapA (table d lib) g (lb++lib)).
  { destruct live as (ids & members & apart). split;[exact ids|]. split;[|exact apart]. intros id in_.
    destruct (members id in_) as (k & hit & member);exists k;split;[exact hit|apply in_or_app;now right]. }
  destruct (GzAvailIdlePfA.fr_entryA _ _ _ _ _ _ _ _ _ _ _ _ _ _ C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AInstanceFSA.AI_SA)
    (C.gzc_aheap_fp_lawA AInstanceFSA.AI_SA) C.gzc_rt_shbase_lawA D ticks 208 L R m st d lb lib fk ra sp tp fc lo B p g
    ltac:(lia) parent physical owned) as (valid & stack & geo & foot & apart & shadow & cover & _ & _ & _ & bounds).
  destruct (GzAvailIdlePfA.gzrepA_avail_cellsA _ _ m _ p g physical read) as (err & eof & block_).
  pose proof physical as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
    self & data & _ & _ & _ & _ & range & _).
  pose proof (GzqRepCellsP.rw_cells_slice img m p _ 14 1 data) as again.
  change (rw_cells img m (p+76) [C4 (wz (gz_again g))]) in again;rewrite retry in again.
  assert (err_range:gz_s32 (gz_err g)) by (unfold gz_ranges in range;tauto).
  unfold GzipFetchCyclePublicA.implementation.
  eapply ZliftSKitA.zliftS_idleA with (r:=(-1,g)).
  - unfold GzReadM.gz_fetch_m,GzReadM.gz_serious;change ZIface.Z_OK with 0;change GzReadM.Z_BUF_ERROR with (-5).
    apply Z.eqb_neq in ne0,ne5;now rewrite ne0,ne5,retry.
  - assert (pw:wz p=a0) by (rewrite <-addr;apply Z_to_bv_bv_unsigned).
    eapply evtF_mono.
    + rewrite <-pw. replace sp with (wz top) at 1 by apply Z_to_bv_bv_unsigned.
      eapply GzipFetchSeriousA.read with (lo:=lo)(err:=gz_err g);eassumption.
    + intros last (mx & -> & writes & mono & valid1 & stack1). rewrite Z_to_bv_bv_unsigned.
      pose proof parent as [(_ & _ & _ & _ & _ & sys & _ & _ & floor & _) _].
      destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). change (ATOP+4096<=lo) in floor.
      pose proof (GzEntryKitA.gz_chg_of_munchA m mx lo top 208 ltac:(lia) ltac:(lia) writes mono) as changed.
      assert (rep1:GzStateA.gzrepA gd gi mx (table d lib) p g).
      { eapply GzStateA.gzrepA_stk_chg with (lo:=lo)(sp:=top).
        - apply GzStateKeepA.gz_defrep_frame_of_keepA,GzRepsCKeepA.gz_defrepCA_keepA.
        - apply GzStateKeepA.gz_infrep_frame_of_keepA,GzRepsCKeepA.gz_infrepCA_keepA.
        - exact physical.
        - exact owned.
        - exact bounds.
        - lia.
        - exact mono.
        - exact (proj2 changed). }
      assert (hand1:hand mx d lib p g).
      { split;[|exact live]. split;[exact rep1|]. split;[exact (proj1 rest)|intros wr;unfold GZ_READ,GZ_WRITE in *;lia]. }
      assert (after:F.post D sp tp L R lb lib fk (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.in_buf AddrAS.d_sc_io 0 a)
        lo m st d mx lib fc B R).
      { eapply GzDpostSeqA.gz_call_post_frameA;try first [eassumption|GzipReadModeA.frame_law]. }
      eapply (GzipFetchCyclePublicA.publish resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m d st lib g fc parent initial).
      do 18 eexists;split;[reflexivity|]. split.
      * split;[eapply S.Chain.F.start;exact after|]. split;[intros id e named;now left|]. exact (conj eq_refl (conj eq_refl (proj1 (proj2 after)))).
      * exact (conj hand1 (conj read (conj file (GzipGetcInvokeA.msgok m d lib p g initial)))).
Qed.
End Public.
