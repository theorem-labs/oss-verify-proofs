(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzWriteDSU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzWriteSUc GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require WriteStateU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GWR_7c : Z := (addr! (AddrUS.f_gz_write + 0x7c)).
Definition GWR_16c : Z := (addr! (AddrUS.f_gz_write + 0x16c)).

Section GzWriteIface.
  Context {rc : runConstT}.

  #[local] Abbreviation WH := (GzWriteS.gz_whandle PS GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC).
  #[local] Abbreviation WPOST := (GzWriteS.gz_w_post PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
                                    GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU
                                    GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU WH).
  #[local] Abbreviation CPRE := (@GzCallP.gz_call_pre rc PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                                   GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU
                                   GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U).
  #[local] Abbreviation CPOST := (GzCallP.gz_call_post PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
                                    GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                                    GzCallConcU.gzc_rauxv_okU).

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
      (m1 : mem) (st1 : PState) (d1 : DS) (LBL1 : list block) (g1 : gzst) (fc1 : bv 32) (j : word) : Prop :=

    CPRE GzWriteDSU.GZWRITE_DEPTH_U GzWriteDS.GZWRITE_TICKS_D m st d LB LBL ra sp tp fc lo B

    /\ mem_inv PS m1 /\ stk PS m1 lo (bv_unsigned sp - 64)
    /\ rw_cells PS m1 (bv_unsigned sp - 64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]

    /\ CPOST sp tp LB LBL (gzfp (Lof d LBL) p g) lo m st1 d1 m1 LBL1 fc1 B
    /\ GzCallP.gz_bkeep d d1 LBL (gzfp (Lof d LBL) p g) /\ GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d1 LBL LBL1

    /\ WH m1 d1 LBL1 p g1 /\ gz_size g1 <> 0

    /\ DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 2 * GzWriteDS.GZ_RUN_TICKS_D

    /\ 0 < len < 2 ^ 31 /\ 0 < buf /\ buf + len < 2 ^ 63 /\ len <= Z.of_nat (length src)
    /\ Forall (fun b => 0 <= b < 256) src /\ bytes_at PS m1 buf (zbytes (GzWrite_m.zfirst len src))

    /\ bytes_at PS m buf (zbytes src)
    /\ GzCallP.gz_str_kept GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rclientU LB sp tp buf len
    /\ (forall x, buf <= x < buf + len -> ~ gzfp (Lof d1 LBL1) p g1 x)

    /\ (forall x, buf <= x < buf + len -> ~ gzfp (Lof d LBL) p g x)

    /\ gz_pos g1 + gz_skip g1 + gz_have g1 + len <= GZ_OFF_MAX

    /\ (exists mp : mem,
          WriteStateU.Hnd.gzw_entry GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU
            GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U m st d LB LBL ra sp tp fc lo B mp
          /\ WriteStateU.Hnd.INVW GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
               GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
               GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
               d LB LBL sp tp lo B p g ra s0 s1 s2 s3 s4 s5 s6 mp m1 st1 d1 LBL1 fc1 g1).

  Definition wr_buf_stmt : Prop :=
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (m : mem) (st : PState) (d : DS)
           (LB LBL : list block) (p : Z) (g : gzst) (buf len : Z) (src : list Z) (lo B : Z)
           (m1 : mem) (st1 : PState) (d1 : DS) (LBL1 : list block) (g1 : gzst) (fc1 : bv 32) (j : word)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F1 : bvmap 5 word),
      wr_inv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g buf len src lo B
        m1 st1 d1 LBL1 g1 fc1 j ->
      GzHandleSU.gz_ptrU p -> GzBoundS.gz_lowU g1 ->
      len < gz_size g1 ->
      implM PS (wr_buf_z g1 src len d1) st1
        (WPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR x1 (wz (bv_unsigned sp - 64)) gp tp x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17
                 (wz buf) s3 (wz len) (wz (-1)) s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
            F1 (wz GWR_7c) fc1 None m1 (seg_rom PS)).

  Definition wr_dir_stmt : Prop :=
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (m : mem) (st : PState) (d : DS)
           (LB LBL : list block) (p : Z) (g : gzst) (buf len : Z) (src : list Z) (lo B : Z)
           (m1 : mem) (st1 : PState) (d1 : DS) (LBL1 : list block) (g1 : gzst) (fc1 : bv 32) (j : word)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F1 : bvmap 5 word),
      wr_inv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g buf len src lo B
        m1 st1 d1 LBL1 g1 fc1 j ->
      GzHandleSU.gz_ptrU p -> GzBoundS.gz_lowU g1 ->
      gz_size g1 <= len ->
      implM PS (wr_dir_z g1 buf src len d1) st1
        (WPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR x1 (wz (bv_unsigned sp - 64)) gp tp x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17
                 (wz buf) s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
            F1 (wz GWR_16c) fc1 None m1 (seg_rom PS)).

  Definition wr_head_stmt : Prop :=
    wr_buf_stmt -> wr_dir_stmt ->
    @GzWriteSUc.gz_write_stmtU rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
End GzWriteIface.
