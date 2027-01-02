(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Exec ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS StrError GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallP GzWriteS GzWriteDS GzWriteSc GzCallConcP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWriteIfacePc.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Definition GWR_70 : Z := (addr! (AddrPS.f_gz_write + 0x70)).     
Definition GWR_110 : Z := (addr! (AddrPS.f_gz_write + 0x110)).   

Section GzWriteIface.
  Context {rc : runConstT}.

  #[local] Abbreviation WH := (GzWriteS.gz_whandle PS GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC).
  #[local] Abbreviation WPOST := (GzWriteS.gz_w_post PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
                                    GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep
                                    GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok WH).
  #[local] Abbreviation CPRE := (@GzCallP.gz_call_pre rc PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
                                   GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_rauxv_ok
                                   GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0).
  #[local] Abbreviation CPOST := (GzCallP.gz_call_post PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
                                    GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
                                    GzCallConcP.gzc_rauxv_ok).

   
  Definition wr_buf_z (g : gzst) (src : list Z) (len : Z) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
      (fun hk => GzWrite_m.wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (S (Z.to_nat (2 * len)))) g src len len).
  Definition wr_dir_m (hk : ZHooksS.gzhooks ZHooksS.zgS) (g : gzst) (a : Z) (src : list Z) (len : Z) :=
    ZIface.sbind (if gz_avail_in g =? 0 then ZIface.sret (0, g)
                  else GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g GzWrite_m.ZW_NO_FLUSH)
      (fun rg => let '(r2, g) := rg in
                 if r2 =? -1 then ZIface.sret (0, g)
                 else GzWrite_m.wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat len))
                        (gz_set_next_in (GpAt a) g) src len len).
  Definition wr_dir_z (g : gzst) (a : Z) (src : list Z) (len : Z) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wr_dir_m hk g a src len).

   
  Lemma gz_write_m_parts : forall (hk : ZHooksS.gzhooks ZHooksS.zgS) (g : gzst) (a : Z) (src : list Z) (len : Z),
    GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len =
    if len =? 0 then ZIface.sret (0, g)
    else ZIface.sbind (if gz_size g =? 0 then GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g else ZIface.sret (0, g))
           (fun rg => let '(r0, g) := rg in
              if r0 =? -1 then ZIface.sret (0, g)
              else ZIface.sbind (if gz_skip g =? 0 then ZIface.sret (0, g)
                                 else GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g)
                     (fun rg => let '(r1, g) := rg in
                        if r1 =? -1 then ZIface.sret (0, g)
                        else if len <? gz_size g
                             then GzWrite_m.wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m
                                    (S (S (Z.to_nat (2 * len)))) g src len len
                             else wr_dir_m hk g a src len)).
  Proof. intros hk g a src len. reflexivity. Qed.

  

  Definition wr_inv (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (m : mem) (st : PState)
      (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (buf len : Z) (src : list Z) (lo B : Z)
      (m1 : mem) (st1 : PState) (d1 : DS) (LBL1 : list block) (g1 : gzst) (fc1 : bv 32) (j : list byte) : Prop :=
     
    CPRE GzWriteDS.GZWRITE_DEPTH_P GzWriteDS.GZWRITE_TICKS_D m st d LB LBL ra sp tp fc lo B
     
    /\ mem_inv PS m1 /\ stk PS m1 lo (bv_unsigned sp - 64)
    /\ rw_cells PS m1 (bv_unsigned sp - 64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
     
    /\ CPOST sp tp LB LBL (gzfp (Lof d LBL) p g) lo m st1 d1 m1 LBL1 fc1 B
    /\ GzCallP.gz_bkeep d d1 LBL (gzfp (Lof d LBL) p g) /\ GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d1 LBL LBL1
     
    /\ WH m1 d1 LBL1 p g1 /\ gz_size g1 <> 0
     
    /\ DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 2 * GzWriteDS.GZ_RUN_TICKS_D
     
    /\ 0 < len < 2 ^ 31 /\ 0 < buf /\ buf + len < 2 ^ 63 /\ len <= Z.of_nat (length src)
    /\ Forall (fun b => 0 <= b < 256) src /\ bytes_at PS m1 buf (zbytes src)
     
    /\ bytes_at PS m buf (zbytes src)
    /\ GzCallP.gz_str_kept GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rclient LB sp tp buf
         (Z.of_nat (length src))
    /\ (forall x, buf <= x < buf + Z.of_nat (length src) -> ~ gzfp (Lof d1 LBL1) p g1 x)
     
    /\ (forall x, buf <= x < buf + Z.of_nat (length src) -> ~ gzfp (Lof d LBL) p g x)
     
    /\ gz_pos g1 + gz_skip g1 + gz_have g1 + len <= GZ_OFF_MAX
    

    /\ (exists mp : mem,
          GzWriteIfacePc.Hnd.gzw_entry GzCallConcP.gzc_RHEAP GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep
            GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 m st d LB LBL ra sp tp fc lo B mp
          /\ GzWriteIfacePc.Hnd.INVW GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel
               GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
               GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
               d LB LBL sp tp lo B p g ra s0 s1 s2 s3 s4 s5 j mp m1 st1 d1 LBL1 fc1 g1).

   
  Definition wr_buf_stmt : Prop :=
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (m : mem) (st : PState) (d : DS)
           (LB LBL : list block) (p : Z) (g : gzst) (buf len : Z) (src : list Z) (lo B : Z)
           (m1 : mem) (st1 : PState) (d1 : DS) (LBL1 : list block) (g1 : gzst) (fc1 : bv 32) (j : list byte)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F1 : bvmap 5 word),
      wr_inv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g buf len src lo B
        m1 st1 d1 LBL1 g1 fc1 j ->
      len < gz_size g1 ->
      implM PS (wr_buf_z g1 src len d1) st1
        (WPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR x1 (wz (bv_unsigned sp - 64)) gp tp x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17
                 (wz buf) s3 (wz len) (wz (-1)) s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
            F1 (wz GWR_70) fc1 None m1 (seg_rom PS)).

   
  Definition wr_dir_stmt : Prop :=
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (m : mem) (st : PState) (d : DS)
           (LB LBL : list block) (p : Z) (g : gzst) (buf len : Z) (src : list Z) (lo B : Z)
           (m1 : mem) (st1 : PState) (d1 : DS) (LBL1 : list block) (g1 : gzst) (fc1 : bv 32) (j : list byte)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F1 : bvmap 5 word),
      wr_inv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g buf len src lo B
        m1 st1 d1 LBL1 g1 fc1 j ->
      gz_size g1 <= len ->
      implM PS (wr_dir_z g1 buf src len d1) st1
        (WPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR x1 (wz (bv_unsigned sp - 64)) gp tp x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17
                 (wz buf) s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
            F1 (wz GWR_110) fc1 None m1 (seg_rom PS)).

   
  Definition wr_head_stmt : Prop :=
    wr_buf_stmt -> wr_dir_stmt ->
    @GzWriteSc.gz_write_stmtPc rc PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC.
End GzWriteIface.
