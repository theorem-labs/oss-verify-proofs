(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg GzHandleSU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsUS := DUSImg.psegsUS.

Section GzReadSU.
  Context {rc : runConstT}.
   
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
   
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
   
  Variables GZAVAIL_DEPTH_SU GZLOOK_DEPTH_SU GZDECOMP_DEPTH_SU GZFETCH_DEPTH_SU GZREAD_DEPTH_SU GZREADX_DEPTH_SU
            GZLOAD_DEPTH_SU GZSKIP_DEPTH_SU : Z.

   
  Local Notation rdcU := (@GzReadP.rd_contract rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                            rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep _).
  Local Notation rdoU := (@GzReadP.rdo_contract rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                            rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep _).
  Local Notation repU := (GzReadP.rep psegsUS gz_defrep gz_infrep).
  Local Notation hpostU := (@GzReadP.rd_hpost psegsUS gz_defrep gz_infrep _).
  Local Notation buf_preU := (GzReadP.buf_pre psegsUS AddrUS.d_fabsent sched_fp).
  Local Notation buf_bytesU := (GzReadP.buf_bytes psegsUS).
  Local Notation strerr := StrError.strerror_m.
  Local Notation gzerr := (@GzErrorS.gz_error_h).

   
  Definition gz_avail_stmtSU : Prop :=
    forall p g a1 a2,
      rdcU GZAVAIL_DEPTH_SU GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_avail (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) fst
        p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ 0 < gz_size g) (fun _ _ tp => errno_addr tp mod 4 = 0)
        GzReadP.no_buf (hpostU snd p).

   
  Definition gz_look_stmtSU : Prop :=
    forall p g a1 a2,
      rdcU GZLOOK_DEPTH_SU GzReadP.GZLOOK_TICKS_S AddrUS.f_gz_look (fun hk => GzReadFuel.rd_look strerr hk g) fst p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rinv g) (fun _ _ tp => errno_addr tp mod 4 = 0) GzReadP.no_buf
        (hpostU snd p).

   
  Definition gz_decomp_out_stmtSU : Prop :=
    forall p g a1 a2, exists f0, forall f, (f0 <= f)%nat ->
      rdcU GZDECOMP_DEPTH_SU GzReadP.GZDECOMP_TICKS_S AddrUS.f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToOut (2 * gz_size g))
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rinv g /\ gz_how g = GZIP)
        (fun m L tp => errno_addr tp mod 4 = 0 /\ exists bo oo k, gz_out g = Some (bo, oo) /\ L bo = Some k
           /\ rw_cells psegsUS m (p + 160) [C8 (GzReadP.wz (blk_addr k))]
           /\ rw_cells psegsUS m (p + 168) [C4 (GzReadP.wz (2 * gz_size g))])
        GzReadP.no_buf (hpostU snd p).

   
  Definition gz_decomp_user_stmtSU : Prop :=
    forall p g a1 a2 b n, 0 < n -> exists f0, forall f, (f0 <= f)%nat ->
      rdcU GZDECOMP_DEPTH_SU GzReadP.GZDECOMP_TICKS_S AddrUS.f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rinv g /\ gz_how g = GZIP)
        (fun m L tp => 0 < b /\ errno_addr tp mod 4 = 0
           /\ rw_cells psegsUS m (p + 160) [C8 (GzReadP.wz b)] /\ rw_cells psegsUS m (p + 168) [C4 (GzReadP.wz n)]
           /\ buf_preU p g b n m L tp)
        (GzReadP.in_buf b n)
        (fun r m' L' => let '(_, bytes, g') := r in
           GzReadP.rep_hn psegsUS gz_defrep gz_infrep m' L' p g' (Z.of_nat (length bytes)) b
           /\ GzReadM.gz_rhinv (gz_set_have 0 g') /\ gz_have g' = Z.of_nat (length bytes) /\ buf_bytesU b bytes m').

   
  Definition gz_fetch_stmtSU : Prop :=
    forall p g a1 a2, exists f0, forall f, (f0 <= f)%nat ->
      rdcU GZFETCH_DEPTH_SU GzReadP.GZFETCH_TICKS_S AddrUS.f_gz_fetch
        (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
        fst p g a1 a2 (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rinv g) (fun _ _ tp => errno_addr tp mod 4 = 0)
        GzReadP.no_buf (hpostU snd p).

   
  Definition gz_read_stmtSU : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 = len -> exists f0, forall f, (f0 <= f)%nat ->
      rdcU GZREAD_DEPTH_SU GzReadP.GZREAD_TICKS_S AddrUS.f_gz_read
        (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f f f len g)
        (fun r => Z.of_nat (length (fst r))) p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzBoundS.gz_bndU g)
        (fun m L tp => 0 < b /\ errno_addr tp mod 4 = 0 /\ buf_preU p g b len m L tp) (GzReadP.in_buf b len)
        (fun r m' L' => hpostU snd p r m' L' /\ buf_bytesU b (fst r) m').

   
  Definition gzread_stmtSU : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len -> exists f0, forall f, (f0 <= f)%nat ->
      rdcU GZREADX_DEPTH_SU GzReadP.GZREADX_TICKS_S AddrUS.f_gzread
        (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f f f len g)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzBoundS.gz_bndU g)
        (fun m L tp => 0 < b /\ errno_addr tp mod 4 = 0 /\ buf_preU p g b len m L tp) (GzReadP.in_buf b len)
        (fun r m' L' => let '(_, bytes, g') := r in hpostU (fun _ => g') p r m' L' /\ buf_bytesU b bytes m').

   
  Definition gz_skip_stmtSU : Prop :=
    forall p g a1 a2, exists f0, forall f, (f0 <= f)%nat ->
      rdcU GZSKIP_DEPTH_SU GzReadP.GZREAD_TICKS_S AddrUS.f_gz_skip
        (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f g)
        fst p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ 0 < gz_skip g /\ GzBoundS.gz_bndU g)
        (fun _ _ tp => errno_addr tp mod 4 = 0) GzReadP.no_buf (hpostU snd p).

  

  Definition gz_load_stmtSU : Prop :=
    forall p g (a1 a2 a3 : word) b len hv, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len -> bv_unsigned a3 = hv ->
      0 < len ->
      rdoU GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_load (fun hk => GzReadM.gz_load_m strerr gzerr hk g len)
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g)
        (fun m L tp => 0 < b /\ buf_preU p g b len m L tp /\ errno_addr tp mod 4 = 0
           /\ hv mod 4 = 0 /\ (exists w, rw_cells psegsUS m hv [C4 w])
           /\ forall a, hv <= a < hv + 4 ->
                ~ GzStateP.gzfp L p g a /\ ~ GzReadP.in_buf b len a /\ ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a)
        (fun a => GzReadP.in_buf b len a \/ (hv <= a < hv + 4))
        (fun r _ _ m' L' => let '(_, bytes, g') := r in
           repU m' L' p g' /\ GzReadM.gz_rhinv g' /\ buf_bytesU b bytes m'
           /\ rw_cells psegsUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]).

  

  Definition gz_load_in_stmtSU : Prop :=
    forall p g (a1 a2 a3 : word) bi ii hv, gz_in g = Some (bi, ii) -> Z.of_nat (length ii) = gz_size g ->
      bv_unsigned a2 mod 4294967296 = gz_size g - gz_avail_in g -> bv_unsigned a3 = hv ->
      rdoU GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_load
        (fun hk => GzReadM.gz_load_m strerr gzerr hk g (gz_size g - gz_avail_in g))
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => GzHandleSU.gz_ptrU p /\ 0 < gz_size g)
        (fun m L tp => (exists k, L bi = Some k /\ bv_unsigned a1 = blk_addr k + gz_avail_in g
                          /\ rw_cells psegsUS m (blk_addr k)
                               [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))])
           /\ errno_addr tp mod 4 = 0
           /\ hv mod 4 = 0 /\ (exists w, rw_cells psegsUS m hv [C4 w])
           /\ forall a, hv <= a < hv + 4 -> ~ GzStateP.gzfp L p g a /\ ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a)
        (fun a => hv <= a < hv + 4)
        (fun r _ _ m' L' => let '(_, bytes, g1) := r in
           repU m' L' p (gz_set_in (Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bytes)) g1)
           /\ (exists k, L' bi = Some k
                 /\ rw_cells psegsUS m' (blk_addr k)
                      [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))]
                 /\ rw_cells psegsUS m' (blk_addr k + gz_avail_in g) [CB (length bytes) (GzStateP.zbytes bytes)])
           /\ rw_cells psegsUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]).

  

  Definition gz_load_xhave_stmtSU : Prop :=
    forall p g (a1 a2 a3 : word) bo oo, gz_out g = Some (bo, oo) ->
      bv_unsigned a2 = 2 * gz_size g -> bv_unsigned a3 = p ->
      rdoU GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_load
        (fun hk => GzReadM.gz_load_m strerr gzerr hk (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g)
                     (2 * gz_size g))
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ gz_how g = COPY /\ gz_have g = 0)
        (fun m L tp => (exists k, L bo = Some k /\ bv_unsigned a1 = blk_addr k
                          /\ rw_cells psegsUS m (p + 8) [C8 (GzReadP.wz (blk_addr k))])
           /\ errno_addr tp mod 4 = 0)
        GzReadP.no_buf
        (fun r _ _ m' L' => let '(_, bytes, g1) := r in
           let g2 := gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1) in
           repU m' L' p g2 /\ GzReadM.gz_rhinv g2).

  

  Definition gz_load_A_stmtSU : Prop :=
    forall p g (a1 a2 a3 : word) b len hv, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> bv_unsigned a3 = hv ->
      0 < len ->
      rdoU GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_load (fun hk => GzReadM.gz_load_m strerr gzerr hk g len)
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g)
        (fun m L tp => 0 < b /\ buf_preU p g b len m L tp /\ errno_addr tp mod 4 = 0
           /\ hv mod 4 = 0 /\ (exists w, rw_cells psegsUS m hv [C4 w])
           /\ forall a, hv <= a < hv + 4 ->
                ~ GzStateP.gzfp L p g a /\ ~ GzReadP.in_buf b len a /\ ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a)
        (fun a => GzReadP.in_buf b len a \/ (hv <= a < hv + 4))
        (fun r _ _ m' L' => let '(_, bytes, g') := r in
           repU m' L' p g' /\ GzReadM.gz_rhinv g' /\ buf_bytesU b bytes m'
           /\ rw_cells psegsUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]).

  Definition gz_load_in_A_stmtSU : Prop :=
    forall p g (a1 a2 a3 : word) bi ii hv, gz_in g = Some (bi, ii) -> Z.of_nat (length ii) = gz_size g ->
      bv_unsigned a2 mod 4294967296 = gz_size g - gz_avail_in g ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> bv_unsigned a3 = hv ->
      rdoU GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_load
        (fun hk => GzReadM.gz_load_m strerr gzerr hk g (gz_size g - gz_avail_in g))
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => GzHandleSU.gz_ptrU p /\ 0 < gz_size g)
        (fun m L tp => (exists k, L bi = Some k /\ bv_unsigned a1 = blk_addr k + gz_avail_in g
                          /\ rw_cells psegsUS m (blk_addr k)
                               [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))])
           /\ errno_addr tp mod 4 = 0
           /\ hv mod 4 = 0 /\ (exists w, rw_cells psegsUS m hv [C4 w])
           /\ forall a, hv <= a < hv + 4 -> ~ GzStateP.gzfp L p g a /\ ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a)
        (fun a => hv <= a < hv + 4)
        (fun r _ _ m' L' => let '(_, bytes, g1) := r in
           repU m' L' p (gz_set_in (Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bytes)) g1)
           /\ (exists k, L' bi = Some k
                 /\ rw_cells psegsUS m' (blk_addr k)
                      [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))]
                 /\ rw_cells psegsUS m' (blk_addr k + gz_avail_in g) [CB (length bytes) (GzStateP.zbytes bytes)])
           /\ rw_cells psegsUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]).
End GzReadSU.
