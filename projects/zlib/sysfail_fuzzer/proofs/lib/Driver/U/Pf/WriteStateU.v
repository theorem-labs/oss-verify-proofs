(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzWriteDSU.
From Stdlib Require ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From Stdlib Require ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Step MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzWrite_m GzWriteRun SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzWriteS GzWriteDS GzRpresFreshP GzBmapLawsP GzKeepSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.

Module Buf.
Import ZArith NArith List Lia Bool.
Import BvBase RiscvSemantics MemImageType State Run.
Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
Import MallocBlocks.
Import GzStateS.
Import GzStateP.
Import DUSImg.
Import ListNotations.
Open Scope Z_scope.

Definition gwf_cells_get_stmt : Prop :=
  forall (m : word -> option byte) (p : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z)
         (pad1 pad2 zr1 zr2 : list byte),
    rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    0 <= p /\ p + 248 <= 2 ^ 64
    /\ rw_cells psegsUS m (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g))]
    /\ rw_cells psegsUS m (p + 136) [C8 (Z_to_bv 64 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)))]
    /\ rw_cells psegsUS m (p + 48) [C8 (Z_to_bv 64 ia)]
    /\ rw_cells psegsUS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))]
    /\ rw_cells psegsUS m (p + 16) [C8 (Z_to_bv 64 (gz_pos g))]
    /\ rw_cells psegsUS m (p + 76) [C4 (Z_to_bv 64 (gz_again g))].

Definition gwf_cells_la0_stmt : Prop :=
  forall (m m' : word -> option byte) (p : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z)
         (pad1 pad2 zr1 zr2 : list byte),
    gz_avail_in g = 0 ->
    rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    munch [(p + 136, p + 144)] m m' -> wmono psegsUS m m' ->
    rw_cells psegsUS m' (p + 136) [C8 (Z_to_bv 64 ia)] ->
    rw_cells psegsUS m' p (gz_cells (gz_set_next_in (GpBuf 0) g) pa ma ia oa nx st jk hw ef rs fn ia no ao
                             pad1 pad2 zr1 zr2).

Definition gwf_cells_lcu_stmt : Prop :=
  forall (m m' : word -> option byte) (p : Z) (g : gzst) (o : option (N * list Z)) (copy : Z)
         (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    0 <= gz_avail_in g -> 0 <= copy -> (gz_avail_in g = 0 -> ni = gz_ptr_val ia (gz_next_in g)) ->
    rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    munch [(p + 144, p + 148); (p + 16, p + 24)] m m' -> wmono psegsUS m m' ->
    rw_cells psegsUS m' (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g + copy))] ->
    rw_cells psegsUS m' (p + 16) [C8 (Z_to_bv 64 (gz_pos g + copy))] ->
    rw_cells psegsUS m' p
      (gz_cells (gz_set_pos (SysState.s64 (gz_pos (gz_set_in o g) + copy))
                   (gz_set_avail_in (gz_avail_in (gz_set_in o g) + copy) (gz_set_in o g)))
         pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).

Definition gwf_in_addr_stmt : Prop :=
  forall (gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state
                      -> Prop)
         (gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state
                      -> Prop)
         (m : word -> option byte) (L : N -> option block) (p : Z) (g : gzst) (pa ma ia oa : Z),
    gzrest psegsUS gz_defrep gz_infrep m L p g pa ma ia oa -> GzWrite_m.gz_wok g -> gz_size g <> 0 ->
    (forall b s k, gz_in g = Some (b, s) -> L b = Some k -> 0 < blk_addr k) ->
    0 < ia /\ ia + 2 * gz_want g <= 2 ^ 64.

Definition gwf_head_bounds_stmt : Prop :=
  forall (g : gzst) (ia bse t n : Z),
    GzWrite_m.gz_wok g -> gz_size g <> 0 -> 0 < ia -> ia + 2 * gz_want g <= 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    (gz_avail_in g <> 0 -> bse = gz_ptr_val ia (gz_next_in g) /\ t = bse + gz_avail_in g) ->
    (gz_avail_in g = 0 -> bse = ia /\ t = ia) ->
    let g1 := if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g in
    let have := GzWrite_m.ptr_off (gz_next_in g1) + gz_avail_in g1 in
    (gz_avail_in g <> 0 -> 0 < gz_avail_in g < 2 ^ 32 /\ 0 <= bse /\ bse + gz_avail_in g < 2 ^ 64)
    /\ 0 <= ia < 2 ^ 64
    /\ 0 < bse < 2 ^ 64 /\ 0 < t < 2 ^ 64 /\ ia + (t - ia) mod 2 ^ 32 < 2 ^ 64
    /\ 0 <= gz_size g < 2 ^ 31 /\ (t - ia) mod 2 ^ 32 <= gz_size g
    /\ (t - ia) mod 2 ^ 32 = have
    /\ Z.min n (gz_size g - (t - ia) mod 2 ^ 32) = Z.min ((gz_size g1 - have) mod (GzWrite_m.UINT_MAX + 1)) n.

Definition gwf_upd_bounds_stmt : Prop :=
  forall (g : gzst) (copy n cur : Z),
    GzWrite_m.gz_wok g -> gz_size g <> 0 -> gz_posbound g -> gz_have g = 0 ->
    0 <= n -> gz_pos g + n <= GZ_OFF_MAX -> 0 < cur -> cur + n < 2 ^ 64 ->
    let g1 := if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g in
    let have := GzWrite_m.ptr_off (gz_next_in g1) + gz_avail_in g1 in
    copy = Z.min ((gz_size g1 - have) mod (GzWrite_m.UINT_MAX + 1)) n ->
    0 <= gz_avail_in g1 /\ 0 <= copy <= n /\ gz_avail_in g1 + copy < 2 ^ 31
    /\ 0 <= gz_pos g1 /\ gz_pos g1 + copy < 2 ^ 63 /\ cur + copy < 2 ^ 64
    /\ (gz_avail_in g1 = 0 -> GzWrite_m.ptr_off (gz_next_in g1) = 0)
    /\ (gz_avail_in g1 <> 0 -> exists q, gz_next_in g1 = GpBuf q /\ 0 <= q).
End Buf.

Module Dir.
Import ZArith NArith List Bool Lia.
Import BvBase RiscvSemantics MemImageType State Run.
Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
Import Mem Step MState Frame.
Import MallocBlocks Malloc_iface ProgDeps.
Import GzStateS.
Import GzStateP.
Import DUSImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section GzWriteBridgeDir.

  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation whandle := (GzWriteS.gz_whandle psegsUS bmapS gz_defrep gz_infrep).
  #[local] Abbreviation whandle_c := (GzWriteS.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep).
  #[local] Abbreviation FDH := (GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep).
  #[local] Abbreviation FIH := (GZ_INFREP_HEAP_FRAME psegsUS gz_infrep).

  Definition gwc_in_at (d : DS) (LBL : list block) (g : gzst) (ia : Z) : Prop :=
    exists b s k, gz_in g = Some (b, s) /\ Lof d LBL b = Some k /\ blk_addr k = ia.

  Definition gwc_cells_rd_stmt : Prop :=
    forall (m : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst),
      whandle_c m d LBL p g ->
      p + 248 <= 2^64
      /\ rw_cells psegsUS m (p + 16) [C8 (wz (gz_pos g))]
      /\ rw_cells psegsUS m (p + 40) [C4 (wz (gz_size g))]
      /\ rw_cells psegsUS m (p + 76) [C4 (wz (gz_again g))]
      /\ rw_cells psegsUS m (p + 112) [C8 (wz (gz_skip g))]
      /\ rw_cells psegsUS m (p + 144) [C4 (wz (gz_avail_in g))]
      /\ (exists w : word, rw_cells psegsUS m (p + 136) [C8 w])
      /\ (exists ia, rw_cells psegsUS m (p + 48) [C8 (wz ia)] /\ (gz_size g <> 0 -> gwc_in_at d LBL g ia)).

  Definition gwc_bounds_stmt : Prop :=
    forall (m : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst),
      whandle_c m d LBL p g ->
      0 <= gz_size g < 2^31 /\ 0 <= gz_avail_in g < 2^32 /\ 0 <= gz_skip g < 2^63 /\ 0 <= gz_pos g < 2^63
      /\ (gz_again g = 0 \/ gz_again g = 1) /\ gz_have g = 0
      /\ gz_pos g + gz_skip g <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_OFF_MAX.

  Definition gwc_wbounds_stmt : Prop :=
    forall (m : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst),
      whandle m d LBL p g -> 0 <= gz_avail_in g <= gz_size g.

  Definition gwc_frame_c_stmt : Prop :=
    forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst),
      FDH -> FIH -> whandle_c m d LBL p g -> wmono psegsUS m m' ->
      (forall a, gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a)) ->
      whandle_c m' d LBL p g.
  Definition gwc_frame_stmt : Prop :=
    forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst),
      FDH -> FIH -> whandle m d LBL p g -> wmono psegsUS m m' ->
      (forall a, gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a)) ->
      whandle m' d LBL p g.

  Definition gwd_set_ni_stmt : Prop :=
    forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst) (buf : Z),
      FDH -> FIH -> whandle_c m d LBL p g -> gz_size g <> 0 -> 0 <= buf < 2^64 ->
      (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) -> ~ (p + 136 <= a < p + 144) ->
         m' (wa a) = m (wa a)) -> wmono psegsUS m m' ->
      rw_cells psegsUS m' (p + 136) [C8 (wz buf)] ->
      whandle_c m' d LBL p (gz_set_next_in (GpAt buf) g).

  Definition gwd_set_ai_stmt : Prop :=
    forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst) (a n : Z),
      FDH -> FIH -> whandle_c m d LBL p g -> gz_size g <> 0 -> gz_next_in g = GpAt a -> 0 <= n < 2^32 ->
      (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) -> ~ (p + 144 <= a < p + 148) ->
         m' (wa a) = m (wa a)) -> wmono psegsUS m m' ->
      rw_cells psegsUS m' (p + 144) [C4 (wz n)] ->
      whandle_c m' d LBL p (gz_set_avail_in n g).

  Definition gwd_set_pos_stmt : Prop :=
    forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst) (k : Z),
      FDH -> FIH -> whandle_c m d LBL p g -> 0 <= k ->
      gz_pos g + gz_skip g + k <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_OFF_MAX ->
      (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) -> ~ (p + 16 <= a < p + 24) ->
         m' (wa a) = m (wa a)) -> wmono psegsUS m m' ->
      rw_cells psegsUS m' (p + 16) [C8 (wz (gz_pos g + k))] ->
      whandle_c m' d LBL p (gz_set_pos (SysState.s64 (gz_pos g + k)) g).

  Definition gwd_exit_ok_stmt : Prop :=
    forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst) (ia : Z),
      FDH -> FIH -> whandle_c m d LBL p g -> gz_size g <> 0 -> gz_avail_in g = 0 -> gwc_in_at d LBL g ia ->
      (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) -> ~ (p + 136 <= a < p + 144) ->
         m' (wa a) = m (wa a)) -> wmono psegsUS m m' ->
      rw_cells psegsUS m' (p + 136) [C8 (wz ia)] ->
      whandle m' d LBL p (gz_set_next_in (GpBuf 0) g).

  Definition gwd_exit_err_stmt : Prop :=
    forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst) (ia : Z),
      FDH -> FIH -> whandle_c m d LBL p g -> gz_size g <> 0 -> gwc_in_at d LBL g ia ->
      (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) -> ~ (p + 136 <= a < p + 148) ->
         m' (wa a) = m (wa a)) -> wmono psegsUS m m' ->
      rw_cells psegsUS m' (p + 136) [C8 (wz ia)] -> rw_cells psegsUS m' (p + 144) [C4 (wz 0)] ->
      whandle m' d LBL p (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)).
End GzWriteBridgeDir.
End Dir.

Module Hnd.
Import ZArith NArith List Bool Lia.
Import BvBase RiscvSemantics MemImageType State Run.
Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
Import MallocBlocks Malloc_iface ProgDeps.
Import PState Monad.
Import GzStateS.
Import GzStateP.
Import DUSImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section WriteHandleU.
  Context {rc : runConstT}.

  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation whandle := (GzWriteS.gz_whandle psegsUS bmapS gz_defrep gz_infrep).
  #[local] Abbreviation whandle_c := (GzWriteS.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep).
  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                    rauxv_okS).
  #[local] Abbreviation wpost := (GzWriteS.gz_w_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp
                                    rauxv_okS whandle).

  Definition GZW_FP_KEEP_S : Prop :=
    forall (st' : PState) (d d' : DS) (LB LBL LBL' : list block) (m' : mem) (p : Z) (gc g2 : gzst) (X : Z -> Prop),
      RHEAP st' (LB ++ LBL') m' ->
      lbl_relS (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
      lbl_relS (DState.d_blocks d') LBL' -> List.NoDup (map fst (DState.d_blocks d')) ->
      (forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)) ->
      GzCallP.gz_bkeep d d' LBL X ->
      GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d) ->
      gz_self g2 = gz_self gc ->
      (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
      forall a, gzfp (Lof d' LBL') p g2 a -> gzfp (Lof d LBL) p gc a \/ X a \/ ~ GzCallP.gz_in_blks (LB ++ LBL) a.

  Definition GZW_LAWS : Prop :=
    @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP /\ @GzCallP.GZ_RHEAP_BELOW rc RHEAP
    /\ @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS /\ GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp
    /\ @GzCallP.GZ_SCHED_BELOW rc sched_fp /\ @GzCallP.GZ_RPRES_STK rc psegsUS rpresS
    /\ GzDpostSeqP.GZ_RPRES_WEAKEN rpresS /\ GzDpostSeqP.GZ_RPRES_TRANS rpresS /\ GzDpostSeqP.GZ_RPRES_LIST rpresS
    /\ GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS /\ GzCallP.GZ_RCLIENT_ABOVE rclientS
    /\ GzCallP.GZ_RCLIENT_MONO rclientS /\ @GzCallP.GZ_RCLIENT_SPLIT rc rclientS
    /\ @GzCallP.GZ_PRELRO_FRAME rc psegsUS prelro0S /\ @GzCallP.GZ_TLS_BELOW rc RATPS
    /\ GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S
    /\ GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS /\ GzCallP.GZ_RHEAP_TLS RHEAP RATPS
    /\ @GzCallP.GZ_RHEAP_HSTORE rc psegsUS RHEAP /\ @GzCallP.GZ_RAUXV_HSTORE rc psegsUS RHEAP rauxv_okS
    /\ @GzCallP.GZ_RPRES_X rc psegsUS rpresS /\ GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS
    /\ @GzCallP.GZ_RPRES_SHIFT rc rpresS
    /\ GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS /\ GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS
    /\ GzCallP.BMAP_IN bmapS /\ GzCallP.GZ_BMAP_KEEP lbl_relS bmapS /\ GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS
    /\ GzBmapLawsP.GZ_RHEAP_NODUP RHEAP /\ GzCallP.GZ_RHEAP_DISJ RHEAP /\ GzCallP.GZ_RHEAP_POS RHEAP
    /\ GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep /\ GZ_INFREP_HEAP_FRAME psegsUS gz_infrep
    /\ GZW_FP_KEEP_S.

  Definition gzw_spk (sp : word) : word := Z_to_bv 64 (bv_unsigned sp + -64).

  Definition gzw_frame (ra s0 s1 s2 s3 s4 s5 : word) (j : word) : list cell :=
    [C8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
  Definition gzw_Xe (d0 : DS) (LBL0 : list block) (p : Z) (g0 : gzst) (a : Z) : Prop := gzfp (Lof d0 LBL0) p g0 a.
  Definition gzw_Fr (LB LBL0 : list block) (sp : word) (a : Z) : Prop :=
    ~ rclientS (LB ++ LBL0) (bv_unsigned sp + -64) a /\ ~ GzCallP.gz_in_blks LBL0 a.
  Definition gzw_Xc (d0 : DS) (LB LBL0 : list block) (sp : word) (p : Z) (g0 : gzst) (a : Z) : Prop :=
    gzw_Xe d0 LBL0 p g0 a \/ gzw_Fr LB LBL0 sp a.

  Definition gzw_entry (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (fc0 : bv 32)
      (lo B : Z) (m1 : mem) : Prop :=
    cpre GzWriteDSU.GZWRITE_DEPTH_U GzWriteDS.GZWRITE_TICKS_D m0 st0 d0 LB LBL0 ra sp tp fc0 lo B
    /\ Frame.munch [(bv_unsigned sp + -64, bv_unsigned sp)] m0 m1 /\ Frame.wmono psegsUS m0 m1 /\ mem_inv psegsUS m1
    /\ stk psegsUS m1 lo (bv_unsigned sp + -64).

  Definition INVW (d0 : DS) (LB LBL0 : list block) (sp tp : word) (lo B p : Z) (g0 : gzst)
      (ra s0 s1 s2 s3 s4 s5 : word) (j : word) (m1 : mem)
      (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst) : Prop :=
    (forall (D T : Z) (ra' : word), 0 <= D -> D + 64 <= GzWriteDSU.GZWRITE_DEPTH_U -> 0 <= T ->
       DState.d_alloc_n d + T < 2^31 -> bv_unsigned ra' mod 2 = 0 -> cpre D T m st d LB LBL ra' (gzw_spk sp) tp fc lo B)
    /\ cpost (gzw_spk sp) tp LB LBL0 (gzw_Xc d0 LB LBL0 sp p g0) lo m1 st d m LBL fc B
    /\ GzCallP.gz_bkeep d0 d LBL0 (gzw_Xe d0 LBL0 p g0)
    /\ GzCallP.gz_lkeep bmapS d0 d LBL0 LBL
    /\ (forall a, gzfp (Lof d LBL) p g a -> gzw_Xe d0 LBL0 p g0 a \/ ~ GzCallP.gz_in_blks (LB ++ LBL0) a)
    /\ rw_cells psegsUS m (bv_unsigned sp + -64) (gzw_frame ra s0 s1 s2 s3 s4 s5 j)
    /\ (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a)
    /\ DState.d_alloc_n d0 <= DState.d_alloc_n d.

  Definition gzw_g1 (g : gzst) : gzst := if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g.
  Definition gzw_have (g : gzst) : Z := GzWrite_m.ptr_off (gz_next_in (gzw_g1 g)) + gz_avail_in (gzw_g1 g).
  Definition gzw_copy (g : gzst) (len : Z) : Z :=
    Z.min ((gz_size (gzw_g1 g) - gzw_have g) mod (GzWrite_m.UINT_MAX + 1)) len.
  Definition gzw_bstep (g : gzst) (src : list Z) (len : Z) : gzst :=
    let g1 := gzw_g1 g in
    let g2 := gz_set_in (GzWrite_m.buf_set (gz_in g1)
                           (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_in g1)) (gzw_have g)
                              (GzWrite_m.zfirst (gzw_copy g len) src))) g1 in
    gz_set_pos (SysState.s64 (gz_pos g2 + gzw_copy g len)) (gz_set_avail_in (gz_avail_in g2 + gzw_copy g len) g2).

  Definition gzw_depths_stmt : Prop :=
    0 <= GzWriteDSU.GZINIT_DEPTH_U /\ GzWriteDSU.GZINIT_DEPTH_U + 64 <= GzWriteDSU.GZWRITE_DEPTH_U
    /\ 0 <= GzWriteDSU.GZZERO_DEPTH_U /\ GzWriteDSU.GZZERO_DEPTH_U + 64 <= GzWriteDSU.GZWRITE_DEPTH_U
    /\ 0 <= GzWriteDSU.GZCOMP_DEPTH_U /\ GzWriteDSU.GZCOMP_DEPTH_U + 64 <= GzWriteDSU.GZWRITE_DEPTH_U
    /\ 64 <= GzWriteDSU.GZWRITE_DEPTH_U.

  Definition gzw_ra_even_stmt : Prop :=
    forall o, In o [0x40; 0x58; 0xcc; 0xfc; 0x124; 0x158] ->
      bv_unsigned (Z_to_bv 64 (AddrUS.f_gz_write + o)) mod 2 = 0.

  Definition gzw_inv_init_stmt : Prop :=
    GZW_LAWS ->
    forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (fc0 : bv 32) (lo B p : Z)
           (g0 : gzst) (s0 s1 s2 s3 s4 s5 : word) (j : word) (m1 : mem),
      gzw_entry m0 st0 d0 LB LBL0 ra sp tp fc0 lo B m1 -> whandle m0 d0 LBL0 p g0 ->
      rw_cells psegsUS m1 (bv_unsigned sp + -64) (gzw_frame ra s0 s1 s2 s3 s4 s5 j) ->
      INVW d0 LB LBL0 sp tp lo B p g0 ra s0 s1 s2 s3 s4 s5 j m1 m1 st0 d0 LBL0 fc0 g0
      /\ whandle m1 d0 LBL0 p g0.

  Definition gzw_inv_pre_stmt : Prop :=
    forall (d0 : DS) (LB LBL0 : list block) (sp tp : word) (lo B p : Z) (g0 : gzst) (ra s0 s1 s2 s3 s4 s5 : word) (j : word)
           (m1 m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst) (D T : Z) (ra' : word),
      INVW d0 LB LBL0 sp tp lo B p g0 ra s0 s1 s2 s3 s4 s5 j m1 m st d LBL fc g ->
      0 <= D -> D + 64 <= GzWriteDSU.GZWRITE_DEPTH_U -> 0 <= T -> DState.d_alloc_n d + T < 2^31 ->
      bv_unsigned ra' mod 2 = 0 ->
      cpre D T m st d LB LBL ra' (gzw_spk sp) tp fc lo B.

  Definition gzw_inv_store_stmt : Prop :=
    GZW_LAWS ->
    forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (fc0 : bv 32) (lo B p : Z)
           (g0 : gzst) (s0 s1 s2 s3 s4 s5 : word) (j : word) (m1 m m' : mem) (st : PState) (d : DS) (LBL : list block)
           (fc : bv 32) (g g' : gzst),
      gzw_entry m0 st0 d0 LB LBL0 ra sp tp fc0 lo B m1 ->
      INVW d0 LB LBL0 sp tp lo B p g0 ra s0 s1 s2 s3 s4 s5 j m1 m st d LBL fc g ->
      Frame.wmono psegsUS m m' -> mem_inv psegsUS m' ->
      (forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m' x = m x) ->
      gz_self g' = gz_self g -> gz_blks g' = gz_blks g ->
      INVW d0 LB LBL0 sp tp lo B p g0 ra s0 s1 s2 s3 s4 s5 j m1 m' st d LBL fc g'.

  Definition gzw_inv_store_in_stmt : Prop :=
    GZW_LAWS ->
    forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (fc0 : bv 32) (lo B p : Z)
           (g0 : gzst) (s0 s1 s2 s3 s4 s5 : word) (j : word) (m1 m m' : mem) (st : PState) (d : DS) (LBL : list block)
           (fc : bv 32) (g g' : gzst) (b : N) (s : list Z) (k : block),
      gzw_entry m0 st0 d0 LB LBL0 ra sp tp fc0 lo B m1 ->
      INVW d0 LB LBL0 sp tp lo B p g0 ra s0 s1 s2 s3 s4 s5 j m1 m st d LBL fc g ->
      whandle_c m d LBL p g -> gz_in g = Some (b, s) -> Lof d LBL b = Some k ->
      Frame.wmono psegsUS m m' -> mem_inv psegsUS m' ->
      (forall x : word, ~ (p <= bv_unsigned x < p + 248) ->
         ~ (blk_addr k <= bv_unsigned x < blk_addr k + blk_size k) -> m' x = m x) ->
      gz_self g' = gz_self g -> gz_blks g' = gz_blks g ->
      INVW d0 LB LBL0 sp tp lo B p g0 ra s0 s1 s2 s3 s4 s5 j m1 m' st d LBL fc g'.

  Definition gzw_inv_post_stmt : Prop :=
    GZW_LAWS ->
    forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (fc0 : bv 32) (lo B p : Z)
           (g0 : gzst) (s0 s1 s2 s3 s4 s5 : word) (j : word) (m1 m : mem) (st : PState) (d : DS) (LBL : list block)
           (fc : bv 32) (gc : gzst) (m' : mem) (st' : PState) (d' : DS) (LBL' : list block) (fc' : bv 32) (g2 : gzst),
      gzw_entry m0 st0 d0 LB LBL0 ra sp tp fc0 lo B m1 ->
      INVW d0 LB LBL0 sp tp lo B p g0 ra s0 s1 s2 s3 s4 s5 j m1 m st d LBL fc gc ->
      whandle_c m d LBL p gc ->
      cpost (gzw_spk sp) tp LB LBL (gzfp (Lof d LBL) p gc) lo m st' d' m' LBL' fc' B ->
      GzCallP.gz_bkeep d d' LBL (gzfp (Lof d LBL) p gc) -> GzCallP.gz_lkeep bmapS d d' LBL LBL' ->
      GzKeepSeqP.gz_oldkeep d d' ->
      whandle_c m' d' LBL' p g2 -> gz_self g2 = gz_self gc ->
      (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
      DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
      DState.d_alloc_n d <= DState.d_alloc_n d' ->
      INVW d0 LB LBL0 sp tp lo B p g0 ra s0 s1 s2 s3 s4 s5 j m1 m' st' d' LBL' fc' g2.

  Definition gzw_inv_bytes_stmt : Prop :=
    GZW_LAWS ->
    forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (fc0 : bv 32) (lo B p : Z)
           (g0 : gzst) (s0 s1 s2 s3 s4 s5 : word) (j : word) (m1 m : mem) (st : PState) (d : DS) (LBL : list block)
           (fc : bv 32) (g : gzst) (a : Z) (bs : list byte),
      gzw_entry m0 st0 d0 LB LBL0 ra sp tp fc0 lo B m1 ->
      INVW d0 LB LBL0 sp tp lo B p g0 ra s0 s1 s2 s3 s4 s5 j m1 m st d LBL fc g ->
      bytes_at psegsUS m0 a bs ->
      GzCallP.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LB sp tp a (Z.of_nat (length bs)) ->
      (forall x, a <= x < a + Z.of_nat (length bs) -> ~ gzw_Xe d0 LBL0 p g0 x) ->
      bytes_at psegsUS m a bs.

  Definition gzw_bytes_skip_stmt : Prop :=
    forall (m : mem) (a : Z) (bs : list byte) (j : nat), bytes_at psegsUS m a bs -> (j <= length bs)%nat ->
      bytes_at psegsUS m (a + Z.of_nat j) (skipn j bs).

  Definition gzw_comp_pre_strict_stmt : Prop :=
    forall (m : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst) (LB : list block) (sp tp : word),
      whandle m d LBL p g ->
      whandle_c m d LBL p g
      /\ (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
            0 < a /\ gz_avail_in g < 2 ^ 31 /\ a + gz_avail_in g < 2 ^ 63
            /\ bytes_at psegsUS m a (zbytes (GzWrite_m.zfirst (gz_avail_in g) [])) /\ GzWrite_m.byte_list []
            /\ gz_avail_in g <= Z.of_nat (length (@nil Z))
            /\ GzCallP.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LB sp tp a (gz_avail_in g)
            /\ (forall x, a <= x < a + gz_avail_in g -> ~ gzfp (Lof d LBL) p g x)).

  Definition gzw_comp_pre_dir_stmt : Prop :=
    GZW_LAWS ->
    forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (fc0 : bv 32) (lo B p : Z)
           (g0 : gzst) (s0 s1 s2 s3 s4 s5 : word) (j : word) (m1 m : mem) (st : PState) (d : DS) (LBL : list block)
           (fc : bv 32) (g : gzst) (buf len a left : Z) (ext : list Z),
      gzw_entry m0 st0 d0 LB LBL0 ra sp tp fc0 lo B m1 ->
      INVW d0 LB LBL0 sp tp lo B p g0 ra s0 s1 s2 s3 s4 s5 j m1 m st d LBL fc g ->
      whandle_c m d LBL p g -> gz_next_in g = GpAt a -> 0 < gz_avail_in g <= left ->
      0 < buf -> buf <= a -> a + left <= buf + len -> len < 2 ^ 31 -> buf + len < 2 ^ 63 ->
      bytes_at psegsUS m a (zbytes ext) -> GzWrite_m.byte_list ext -> left <= Z.of_nat (length ext) ->
      GzCallP.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LB sp tp buf len ->
      (forall x, buf <= x < buf + len -> ~ gzw_Xe d0 LBL0 p g0 x) ->
      (forall a', gz_next_in g = GpAt a' -> 0 < gz_avail_in g ->
         0 < a' /\ gz_avail_in g < 2 ^ 31 /\ a' + gz_avail_in g < 2 ^ 63
         /\ bytes_at psegsUS m a' (zbytes (GzWrite_m.zfirst (gz_avail_in g) ext)) /\ GzWrite_m.byte_list ext
         /\ gz_avail_in g <= Z.of_nat (length ext)
         /\ GzCallP.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LB (gzw_spk sp) tp a' (gz_avail_in g)
         /\ (forall x, a' <= x < a' + gz_avail_in g -> ~ gzfp (Lof d LBL) p g x))
      /\ ((forall a', gz_next_in g <> GpAt a') \/ gz_avail_in g = 0 -> ext = []).

  Definition gzw_memcpy_pre_stmt : Prop :=
    GZW_LAWS ->
    forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (fc0 : bv 32) (lo B p : Z)
           (g0 : gzst) (s0 s1 s2 s3 s4 s5 : word) (j : word) (m1 m : mem) (st : PState) (d : DS) (LBL : list block)
           (fc : bv 32) (g : gzst) (pa ma ia oa : Z) (q copy a : Z) (ext : list Z),
      gzw_entry m0 st0 d0 LB LBL0 ra sp tp fc0 lo B m1 ->
      INVW d0 LB LBL0 sp tp lo B p g0 ra s0 s1 s2 s3 s4 s5 j m1 m st d LBL fc g ->
      whandle m d LBL p g -> gz_size g <> 0 -> gzrest psegsUS gz_defrep gz_infrep m (Lof d LBL) p g pa ma ia oa ->
      gz_next_in g = GpBuf q -> 0 <= copy -> q + gz_avail_in g + copy <= gz_size g ->
      bytes_at psegsUS m a (zbytes ext) -> copy <= Z.of_nat (length ext) ->
      GzCallP.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LB sp tp a copy ->
      (forall x, a <= x < a + copy -> ~ gzw_Xe d0 LBL0 p g0 x) ->
      (exists junk : list byte, rw_cells psegsUS m (ia + q + gz_avail_in g) [CB (Z.to_nat copy) junk])
      /\ bytes_at psegsUS m a (firstn (Z.to_nat copy) (zbytes ext))
      /\ length (firstn (Z.to_nat copy) (zbytes ext)) = Z.to_nat copy
      /\ (a + copy <= ia + q + gz_avail_in g \/ ia + q + gz_avail_in g + copy <= a)
      /\ 0 < ia /\ ia + q + gz_avail_in g + copy < 2 ^ 64
      /\ mem_inv psegsUS m.

  Definition gzw_rep_buf_stmt : Prop :=
    GZW_LAWS ->
    forall (st : PState) (LB : list block) (m m3 : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst) (src : list Z)
           (len : Z) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
      RHEAP st (LB ++ LBL) m ->
      whandle m d LBL p g -> gz_size g <> 0 ->
      rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
      gzrest psegsUS gz_defrep gz_infrep m (Lof d LBL) p g pa ma ia oa ->
      0 < len -> GzWrite_m.byte_list src -> gzw_copy g len <= Z.of_nat (length src) ->
      gz_pos g + gz_skip g + gzw_copy g len <= GZ_OFF_MAX ->
      Frame.wmono psegsUS m m3 ->
      (forall a, 0 <= a < 2 ^ 64 -> ~ (ia + gzw_have g <= a < ia + gzw_have g + gzw_copy g len) -> ~ gz_state_w p a ->
         m3 (Mem.wa a) = m (Mem.wa a)) ->
      rw_cells psegsUS m3 (ia + gzw_have g)
        [CB (Z.to_nat (gzw_copy g len)) (zbytes (GzWrite_m.zfirst (gzw_copy g len) src))] ->
      rw_cells psegsUS m3 p (gz_cells (gzw_bstep g src len) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
      whandle m3 d LBL p (gzw_bstep g src len).

  Definition gzw_rep_cursor_stmt : Prop :=
    GZW_LAWS ->
    forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g g2 : gzst)
           (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
      whandle_c m d LBL p g -> gz_size g <> 0 ->
      g2 = gz_set_pos (gz_pos g2) (gz_set_avail_in (gz_avail_in g2) (gz_set_next_in (gz_next_in g2) g)) ->
      ((exists a, gz_next_in g2 = GpAt a) \/ (gz_next_in g2 = GpBuf 0 /\ gz_avail_in g2 = 0)) ->
      gz_u32 (gz_avail_in g2) -> gz_s64 (gz_pos g2) -> gz_posbound g2 ->
      rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
      gzrest psegsUS gz_defrep gz_infrep m (Lof d LBL) p g pa ma ia oa ->
      Frame.wmono psegsUS m m' ->
      (forall a, 0 <= a < 2 ^ 64 -> ~ gz_state_w p a -> m' (Mem.wa a) = m (Mem.wa a)) ->
      rw_cells psegsUS m' p (gz_cells g2 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
      rw_cells psegsUS m' (p + 136) [c8 (gz_ptr_val ia (gz_next_in g2))] ->
      whandle_c m' d LBL p g2 /\ (gz_next_in g2 = GpBuf 0 -> whandle m' d LBL p g2).

  Definition gzw_inv_exit_stmt : Prop :=
    GZW_LAWS ->
    forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
           (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : word) (m1 : mem)
           (r : Z) (gF : gzst) (mF : mem) (stF : PState) (dF : DS) (LBLF : list block) (fcF : bv 32)
           (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word),
      gzw_entry m0 st0 d0 LB LBL0 ra sp tp fc0 lo B m1 ->
      INVW d0 LB LBL0 sp tp lo B p g0 ra s0 s1 s2 s3 s4 s5 j m1 mF stF dF LBLF fcF gF ->
      whandle mF dF LBLF p gF ->
      wpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL0 lo B p m0 g0 d0 ((r, gF), dF) stF
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            F' (ret_pc ra) fcF None mF (seg_rom psegsUS)).
End WriteHandleU.
End Hnd.
