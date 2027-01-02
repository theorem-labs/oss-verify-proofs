(* SPDX-License-Identifier: MIT *)
From Stdlib Require ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA GzLeafStateAU GzWriteSAU GzCallAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.

Module Buf.
Import ZArith NArith List Lia Bool.
Import BvBase RiscvSemantics MemImageType State Run.
Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
Import MallocBlocks.
Import GzStateS.
Import GzStateP.
Import DAUSImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Definition gwf_cells_get_stmt : Prop :=
  forall (m : word -> option byte) (p : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z)
         (pad1 pad2 zr1 zr2 : list byte),
    rw_cells psegsAUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    0 <= p /\ p + 248 <= 2 ^ 64
    /\ rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g))]
    /\ rw_cells psegsAUS m (p + 136) [C8 (Z_to_bv 64 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)))]
    /\ rw_cells psegsAUS m (p + 48) [C8 (Z_to_bv 64 ia)]
    /\ rw_cells psegsAUS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))]
    /\ rw_cells psegsAUS m (p + 16) [C8 (Z_to_bv 64 (gz_pos g))]
    /\ rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 (gz_again g))].

Definition gwf_cells_la0_stmt : Prop :=
  forall (m m' : word -> option byte) (p : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z)
         (pad1 pad2 zr1 zr2 : list byte),
    gz_avail_in g = 0 ->
    rw_cells psegsAUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    munch [(p + 136, p + 144)] m m' -> wmono psegsAUS m m' ->
    rw_cells psegsAUS m' (p + 136) [C8 (Z_to_bv 64 ia)] ->
    rw_cells psegsAUS m' p (gz_cells (gz_set_next_in (GpBuf 0) g) pa ma ia oa nx st jk hw ef rs fn ia no ao
                             pad1 pad2 zr1 zr2).

Definition gwf_cells_lcu_stmt : Prop :=
  forall (m m' : word -> option byte) (p : Z) (g : gzst) (o : option (N * list Z)) (copy : Z)
         (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    0 <= gz_avail_in g -> 0 <= copy -> (gz_avail_in g = 0 -> ni = gz_ptr_val ia (gz_next_in g)) ->
    rw_cells psegsAUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    munch [(p + 144, p + 148); (p + 16, p + 24)] m m' -> wmono psegsAUS m m' ->
    rw_cells psegsAUS m' (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g + copy))] ->
    rw_cells psegsAUS m' (p + 16) [C8 (Z_to_bv 64 (gz_pos g + copy))] ->
    rw_cells psegsAUS m' p
      (gz_cells (gz_set_pos (SysState.s64 (gz_pos (gz_set_in o g) + copy))
                   (gz_set_avail_in (gz_avail_in (gz_set_in o g) + copy) (gz_set_in o g)))
         pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).

Definition gwf_in_addr_stmt : Prop :=
  forall (gz_defrep : (word -> option byte) -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state
                      -> Prop)
         (gz_infrep : (word -> option byte) -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state
                      -> Prop)
         (m : word -> option byte) (L : N -> option ablk3) (p : Z) (g : gzst) (pa ma ia oa : Z),
    GzLeafStateAU.gzrestA gz_defrep gz_infrep m L p g pa ma ia oa -> GzWrite_m.gz_wok g -> gz_size g <> 0 ->
    (forall b s k, gz_in g = Some (b, s) -> L b = Some k -> 0 < LibBlkMapA.ab3_addr k) ->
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
Import DAUSImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section GzWriteBridgeDir.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Notation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).
  #[local] Abbreviation whandle := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Abbreviation whandle_c := (GzWriteSAU.gz_whandle_cAU gz_defrep gz_infrep).
  #[local] Abbreviation FDH := (GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep).
  #[local] Abbreviation FIH := (GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep).
  #[local] Abbreviation gzfp := GzStateBlkA.gzfpA.
  #[local] Abbreviation gz_blks_fp := GzStateBlkA.gz_blks_fpA.
  #[local] Abbreviation gz_owned := GzStateBlkA.gz_ownedA.
  #[local] Abbreviation shadow_of := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of.

  Definition gwc_in_at (d : DS) (LBL : list ablk3) (g : gzst) (ia : Z) : Prop :=
    exists b s k, gz_in g = Some (b, s) /\ Lof d LBL b = Some k /\ LibBlkMapA.ab3_addr k = ia.

  Definition gwc_cells_rd_stmt : Prop :=
    forall (m : mem) (d : DS) (LBL : list ablk3) (p : Z) (g : gzst),
      whandle_c m d LBL p g ->
      p + 248 <= 2^64
      /\ rw_cells psegsAUS m (p + 16) [C8 (wz (gz_pos g))]
      /\ rw_cells psegsAUS m (p + 40) [C4 (wz (gz_size g))]
      /\ rw_cells psegsAUS m (p + 76) [C4 (wz (gz_again g))]
      /\ rw_cells psegsAUS m (p + 112) [C8 (wz (gz_skip g))]
      /\ rw_cells psegsAUS m (p + 144) [C4 (wz (gz_avail_in g))]
      /\ (exists w : word, rw_cells psegsAUS m (p + 136) [C8 w])
      /\ (exists ia, rw_cells psegsAUS m (p + 48) [C8 (wz ia)] /\ (gz_size g <> 0 -> gwc_in_at d LBL g ia)).

  Definition gwc_bounds_stmt : Prop :=
    forall (m : mem) (d : DS) (LBL : list ablk3) (p : Z) (g : gzst),
      whandle_c m d LBL p g ->
      0 <= gz_size g < 2^31 /\ 0 <= gz_avail_in g < 2^32 /\ 0 <= gz_skip g < 2^63 /\ 0 <= gz_pos g < 2^63
      /\ (gz_again g = 0 \/ gz_again g = 1) /\ gz_have g = 0
      /\ gz_pos g + gz_skip g <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_OFF_MAX.

  Definition gwc_wbounds_stmt : Prop :=
    forall (m : mem) (d : DS) (LBL : list ablk3) (p : Z) (g : gzst),
      whandle m d LBL p g -> 0 <= gz_avail_in g <= gz_size g.

  Definition gwc_frame_c_stmt : Prop :=
    forall (m m' : mem) (d : DS) (LBL : list ablk3) (p : Z) (g : gzst),
      FDH -> FIH -> whandle_c m d LBL p g -> wmono psegsAUS m m' ->
      GzLeafStateAU.gz_keepA (Lof d LBL) p g m m' ->
      whandle_c m' d LBL p g.
  Definition gwc_frame_stmt : Prop :=
    forall (m m' : mem) (d : DS) (LBL : list ablk3) (p : Z) (g : gzst),
      FDH -> FIH -> whandle m d LBL p g -> wmono psegsAUS m m' ->
      GzLeafStateAU.gz_keepA (Lof d LBL) p g m m' ->
      whandle m' d LBL p g.

  Definition gwd_set_ni_stmt : Prop :=
    forall (m m' : mem) (d : DS) (LBL : list ablk3) (p : Z) (g : gzst) (buf : Z),
      FDH -> FIH -> whandle_c m d LBL p g -> gz_size g <> 0 -> 0 <= buf < 2^64 ->
      (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) -> ~ (p + 136 <= a < p + 144) ->
         m' (wa a) = m (wa a)) -> wmono psegsAUS m m' ->
      (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) ->
         m' (wa (shadow_of a)) = m (wa (shadow_of a))) ->
      (forall b k, In b (gz_blks g) -> Lof d LBL b = Some k ->
         m' (wa (shadow_of (LibBlkMapA.ab3_addr k))) = m (wa (shadow_of (LibBlkMapA.ab3_addr k)))) ->
      rw_cells psegsAUS m' (p + 136) [C8 (wz buf)] ->
      whandle_c m' d LBL p (gz_set_next_in (GpAt buf) g).

  Definition gwd_set_ai_stmt : Prop :=
    forall (m m' : mem) (d : DS) (LBL : list ablk3) (p : Z) (g : gzst) (a n : Z),
      FDH -> FIH -> whandle_c m d LBL p g -> gz_size g <> 0 -> gz_next_in g = GpAt a -> 0 <= n < 2^32 ->
      (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) -> ~ (p + 144 <= a < p + 148) ->
         m' (wa a) = m (wa a)) -> wmono psegsAUS m m' ->
      (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) ->
         m' (wa (shadow_of a)) = m (wa (shadow_of a))) ->
      (forall b k, In b (gz_blks g) -> Lof d LBL b = Some k ->
         m' (wa (shadow_of (LibBlkMapA.ab3_addr k))) = m (wa (shadow_of (LibBlkMapA.ab3_addr k)))) ->
      rw_cells psegsAUS m' (p + 144) [C4 (wz n)] ->
      whandle_c m' d LBL p (gz_set_avail_in n g).

  Definition gwd_set_pos_stmt : Prop :=
    forall (m m' : mem) (d : DS) (LBL : list ablk3) (p : Z) (g : gzst) (k : Z),
      FDH -> FIH -> whandle_c m d LBL p g -> 0 <= k ->
      gz_pos g + gz_skip g + k <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_OFF_MAX ->
      (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) -> ~ (p + 16 <= a < p + 24) ->
         m' (wa a) = m (wa a)) -> wmono psegsAUS m m' ->
      (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) ->
         m' (wa (shadow_of a)) = m (wa (shadow_of a))) ->
      (forall b k, In b (gz_blks g) -> Lof d LBL b = Some k ->
         m' (wa (shadow_of (LibBlkMapA.ab3_addr k))) = m (wa (shadow_of (LibBlkMapA.ab3_addr k)))) ->
      rw_cells psegsAUS m' (p + 16) [C8 (wz (gz_pos g + k))] ->
      whandle_c m' d LBL p (gz_set_pos (SysState.s64 (gz_pos g + k)) g).

  Definition gwd_exit_ok_stmt : Prop :=
    forall (m m' : mem) (d : DS) (LBL : list ablk3) (p : Z) (g : gzst) (ia : Z),
      FDH -> FIH -> whandle_c m d LBL p g -> gz_size g <> 0 -> gz_avail_in g = 0 -> gwc_in_at d LBL g ia ->
      (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) -> ~ (p + 136 <= a < p + 144) ->
         m' (wa a) = m (wa a)) -> wmono psegsAUS m m' ->
      (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) ->
         m' (wa (shadow_of a)) = m (wa (shadow_of a))) ->
      (forall b k, In b (gz_blks g) -> Lof d LBL b = Some k ->
         m' (wa (shadow_of (LibBlkMapA.ab3_addr k))) = m (wa (shadow_of (LibBlkMapA.ab3_addr k)))) ->
      rw_cells psegsAUS m' (p + 136) [C8 (wz ia)] ->
      whandle m' d LBL p (gz_set_next_in (GpBuf 0) g).

  Definition gwd_exit_err_stmt : Prop :=
    forall (m m' : mem) (d : DS) (LBL : list ablk3) (p : Z) (g : gzst) (ia : Z),
      FDH -> FIH -> whandle_c m d LBL p g -> gz_size g <> 0 -> gwc_in_at d LBL g ia ->
      (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) -> ~ (p + 136 <= a < p + 148) ->
         m' (wa a) = m (wa a)) -> wmono psegsAUS m m' ->
      (forall a, (p <= a < p + 248 \/ gz_blks_fp (Lof d LBL) (gz_owned g) a) ->
         m' (wa (shadow_of a)) = m (wa (shadow_of a))) ->
      (forall b k, In b (gz_blks g) -> Lof d LBL b = Some k ->
         m' (wa (shadow_of (LibBlkMapA.ab3_addr k))) = m (wa (shadow_of (LibBlkMapA.ab3_addr k)))) ->
      rw_cells psegsAUS m' (p + 136) [C8 (wz ia)] -> rw_cells psegsAUS m' (p + 144) [C4 (wz 0)] ->
      whandle m' d LBL p (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)).
End GzWriteBridgeDir.
End Dir.
