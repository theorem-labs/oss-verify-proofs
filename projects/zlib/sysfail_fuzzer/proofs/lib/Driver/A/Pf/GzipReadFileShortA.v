(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipReadFileEofModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzCallA GzStateA GzRepsCA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileSuccessA GzipReadFileStartFrameA
  GzipReadFileTurnsA GzipReadFileRetryExitA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module P := TrampSysStmt.
Module Turns := GzipReadFileTurnsA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation tab := (P.PLAN_TAB AddrAS.d_fabsent).
Local Notation fin := (P.SYS_END AddrAS.d_fabsent).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation octets bs := (map (Z_to_bv 8) bs).
Local Notation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Local Notation pin := (GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).

Theorem run {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n
  ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk r bytes sy err :
  let SP:=bv_unsigned sp in let lm:=bmapA (DState.d_blocks d) lib in
  4416<=D -> 0<n<=32768 -> 2*gz_size g<=n -> gz_mode g=GZ_READ -> gz_how g=COPY ->
  gz_skip g=0 -> gz_have g=0 -> gz_again g=0 -> gz_eof g=0 ->
  bv_unsigned a0=p -> GzipReadFileStartFrameA.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  rep m lm p g -> gz_in_heapA lm g (lb++lib) -> rw_cells psegsAS m io [CB (Z.to_nat n) junk] ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,sy,err) ->
  r=0 -> gz_avail_in g=0 ->
  evtF psegsAS R (fun ret=>exists i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 mf,
    ret=MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz (count bytes)) y1 y2 y3 y4 y5 y6 y7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr (ret_pc ra) fc None mf (seg_rom psegsAS) /\
    rw_cells psegsAS mf io [CB (length bytes) (octets bytes)] /\
    (exists all,rw_cells psegsAS mf io [CB (Z.to_nat n) all]) /\
    rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos g+count bytes))] /\
    rw_cells psegsAS mf (p+88) [C4 (wz 1)] /\ rw_cells psegsAS mf (p+92) [C4 (wz 1)] /\
    C.gzc_sys_cellsA mf sy /\ rw_cells psegsAS mf (C.gzc_errno_addrA tp) [C4 (wz err)] /\
    munch [(io,io+n);(SP-4416,SP);(tab,fin);P.errno_ivl tp;(p+16,p+24);(p+88,p+96)] m mf /\
    wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo SP)
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros SP lm deep width direct mode copy skip empty again eof file entry pinned represented owned data model -> avail.
  pose proof entry as [(_ & _ & _ & _ & _ & sys & _) _].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (syscells & _).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ syscells) as wf.
  pose proof (GzipReadFileEofModel.short_length _ _ n [] _ _ _ _ _ ltac:(cbn;lia) wf model) as short.
  eapply (GzipReadFileSuccessA.from_entry resv D T L R m st d lb lib fk lo B p g n ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk 0 bytes sy err _ deep width direct mode copy skip empty again
    eof file entry pinned represented owned data model).
  intros mid j0 ms above bound kept frame _ ended buf first wm.
  eapply evtF_mono.
  - exact (GzipReadFileRetryExitA.finish resv T L R st d lb lib fk lo B p g 0 n [] bytes sy err 0 j0 ra sp gp tp fr fc mid
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms eq_refl (proj1 width) ltac:(lia) ltac:(lia) (fun _=>short)
      mode copy empty eof (fun _=>avail) above bound kept frame
      (stage_siteSA_io_proof.rw_cells_CB_prefixA mid io 0 (Z.to_nat n) junk buf) ended).
  - intros ret (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mf & -> &
      filled & buffer & advanced & flags & sys' & errno' & rest & wm' & valid & stack).
    exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,mf. split;[now rewrite Z.add_0_l|].
    rewrite Z.add_0_l in buffer. destruct (flags eq_refl) as (eof' & past').
    split;[exact filled|]. split;[exact buffer|]. split;[exact advanced|]. split;[exact eof'|]. split;[exact past'|].
    split;[exact sys'|]. split;[exact errno'|]. split.
    + eapply munch_trans;[|exact rest]. intros x off;apply first;unfold P.errno_ivl in *;cbn [outside] in *;intuition lia.
    + exact (conj (wmono_trans _ _ _ _ wm wm') (conj valid stack)).
Qed.
