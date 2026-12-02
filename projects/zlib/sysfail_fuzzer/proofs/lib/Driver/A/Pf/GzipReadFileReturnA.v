(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Frame Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipReadFileModel GzipReadFileEofModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzCallA GzStateA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileSuccessA GzipReadFileShortA GzipReadFileStartFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module P := TrampSysStmt.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Local Notation count bs := (Z.of_nat (length bs)).
Definition flags r m p := if r=?0 then rw_cells psegsAS m (p+88) [C4 (wz 1)] /\ rw_cells psegsAS m (p+92) [C4 (wz 1)] else True.
Definition fields r p := (p+16,p+24)::(if r=?0 then [(p+88,p+96)] else []).
Definition returned r g got := if r=?0 then GzipReadFileEofModel.returned g got else GzipReadFileModel.advance g got.

Theorem run {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n
  ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk r bytes sy err :
  let SP:=bv_unsigned sp in let lm:=bmapA (DState.d_blocks d) lib in
  4416<=D -> 0<n<=32768 -> 2*gz_size g<=n -> gz_mode g=GZ_READ -> gz_how g=COPY ->
  gz_skip g=0 -> gz_have g=0 -> gz_again g=0 -> gz_eof g=0 -> gz_avail_in g=0 ->
  bv_unsigned a0=p -> GzipReadFileStartFrameA.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA m tp -> rep m lm p g -> gz_in_heapA lm g (lb++lib) ->
  rw_cells psegsAS m io [CB (Z.to_nat n) junk] ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,sy,err) ->
  0<=r ->
  evtF psegsAS R (fun ms=>exists i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 mf,
    ms=MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz (count bytes)) y1 y2 y3 y4 y5 y6 y7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr (ret_pc ra) fc None mf (seg_rom psegsAS) /\
    rw_cells psegsAS mf io [CB (length bytes) (map (Z_to_bv 8) bytes)] /\ (exists all,rw_cells psegsAS mf io [CB (Z.to_nat n) all]) /\
    rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos g+count bytes))] /\ flags r mf p /\
    C.gzc_sys_cellsA mf sy /\ rw_cells psegsAS mf (C.gzc_errno_addrA tp) [C4 (wz err)] /\
    munch ((io,io+n)::(SP-4416,SP)::(P.PLAN_TAB AddrAS.d_fabsent,P.SYS_END AddrAS.d_fabsent)::P.errno_ivl tp::fields r p) m mf /\
    wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo SP)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros SP lm deep width large mode how skip have again eof avail file entry pin cell owned buf model nonnegative.
  destruct (Z.eq_dec r 0) as [->|positive].
  - eapply evtF_mono;[exact (GzipReadFileShortA.run resv D T L R m st d lb lib fk lo B p g n ra sp gp tp t0 t1 t2 s0 s1 a0
      a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk 0 bytes sy err deep width large mode how
      skip have again eof file entry pin cell owned buf model eq_refl avail)|].
    intros ms (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mf & -> & data & whole & pos & endf & past & rest).
    exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,mf;split;[reflexivity|].
    exact (conj data (conj whole (conj pos (conj (conj endf past) rest)))).
  - pose proof entry as [(_ & _ & _ & _ & _ & sys & _) _].
    pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (cells & _).
    pose proof (GzipReadFileModel.full_length (S (Z.to_nat n)) (gz_fd g) n [] _ 0 r bytes sy err ltac:(cbn;lia)
      (SysCellsP.sys_cells_wf _ _ _ _ cells) ltac:(lia) model) as total.
    eapply evtF_mono;[exact (GzipReadFileSuccessA.run resv D T L R m st d lb lib fk lo B p g n ra sp gp tp t0 t1 t2 s0 s1 a0
      a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk r bytes sy err deep width large mode how
      skip have again eof file entry pin cell owned buf model ltac:(lia))|].
    intros ms (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mf & -> & data & pos & rest).
    exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,mf. unfold flags,fields;rewrite (proj2 (Z.eqb_neq _ _) positive),total.
    split;[reflexivity|]. split;[exact data|]. split;[|exact (conj pos (conj I rest))].
    exists (map (Z_to_bv 8) bytes). replace (Z.to_nat n) with (length bytes) by lia. exact data.
Qed.
