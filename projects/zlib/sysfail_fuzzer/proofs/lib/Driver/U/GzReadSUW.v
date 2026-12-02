(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzBoundS GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP GzReadP GzReadPW GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzReadRunW2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsUS := DUSImg.psegsUS.

Section GzReadSUW.
  Context {rc : runConstT}.
   
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
   
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variables GZAVAIL_DEPTH_SU GZLOOK_DEPTH_SU GZDECOMP_DEPTH_SU GZFETCH_DEPTH_SU GZREAD_DEPTH_SU GZREADX_DEPTH_SU
            GZLOAD_DEPTH_SU GZSKIP_DEPTH_SU : Z.

   
  Local Notation rdcBU := (@GzReadP.rd_contractB rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                             rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep _).
  Local Notation rdoBU := (@GzReadP.rdo_contractB rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                             rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep _).
  Local Notation hpostWU := (@GzReadPW.rd_hpostW psegsUS gz_defrep gz_infrep _).
  Local Notation repU := (GzReadP.rep psegsUS gz_defrep gz_infrep).
  Local Notation buf_preU := (GzReadP.buf_pre psegsUS AddrUS.d_fabsent sched_fp).
  Local Notation buf_bytesU := (GzReadP.buf_bytes psegsUS).
  Local Notation strerr := StrError.strerror_m.
  Local Notation gzerr := (@GzErrorS.gz_error_h).

  Definition gz_decomp_user_stmtSUW : Prop :=
    forall p g a1 a2 b n, 0 < n -> n < 2 ^ 32 -> exists f0, forall f, (f0 <= f)%nat ->
      rdcBU GZDECOMP_DEPTH_SU GzReadP.GZDECOMP_TICKS_S AddrUS.f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rinv g /\ gz_how g = GZIP /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g)
        (fun m L tp => 0 < b /\ errno_addr tp mod 4 = 0
           /\ rw_cells psegsUS m (p + 160) [C8 (GzReadP.wz b)] /\ rw_cells psegsUS m (p + 168) [C4 (GzReadP.wz n)]
           /\ buf_preU p g b n m L tp)
        (GzReadP.in_buf b n)
        (fun r m' L' => let '(_, bytes, g') := r in
           GzReadP.rep_hn psegsUS gz_defrep gz_infrep m' L' p g' (Z.of_nat (length bytes)) b
           /\ GzReadM.gz_rhinv (gz_set_have 0 g') /\ GzReadRun.gz_wq g' /\ GzReadRun.gz_ui g'
           /\ gz_have g' = Z.of_nat (length bytes) /\ buf_bytesU b bytes m').

  Definition gz_read_stmtSUW : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 = len -> exists f0, forall f, (f0 <= f)%nat ->
      rdcBU GZREAD_DEPTH_SU GzReadP.GZREAD_TICKS_S AddrUS.f_gz_read
        (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f f f len g)
        (fun r => Z.of_nat (length (fst r))) p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzBoundS.gz_bndU g)
        (fun m L tp => 0 < b /\ errno_addr tp mod 4 = 0 /\ buf_preU p g b len m L tp) (GzReadP.in_buf b len)
        (fun r m' L' => hpostWU snd p r m' L' /\ buf_bytesU b (fst r) m').

  Definition gzread_stmtSUW : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> exists f0, forall f, (f0 <= f)%nat ->
      rdcBU GZREADX_DEPTH_SU GzReadP.GZREADX_TICKS_S AddrUS.f_gzread
        (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f f f len g)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzBoundS.gz_bndU g)
        (fun m L tp => 0 < b /\ errno_addr tp mod 4 = 0 /\ buf_preU p g b len m L tp) (GzReadP.in_buf b len)
        (fun r m' L' => let '(_, bytes, g') := r in hpostWU (fun _ => g') p r m' L' /\ buf_bytesU b bytes m').

  Definition gz_skip_stmtSUW : Prop :=
    forall p g a1 a2, exists f0, forall f, (f0 <= f)%nat ->
      rdcBU GZSKIP_DEPTH_SU GzReadP.GZREAD_TICKS_S AddrUS.f_gz_skip
        (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f g)
        fst p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ 0 < gz_skip g /\ GzBoundS.gz_bndU g)
        (fun _ _ tp => errno_addr tp mod 4 = 0) GzReadP.no_buf (hpostWU snd p).

  Definition gz_load_B_stmtSU : Prop :=
    forall p g (a1 a2 a3 : word) b len hv, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> bv_unsigned a3 = hv ->
      0 < len ->
      rdoBU GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_load (fun hk => GzReadM.gz_load_m strerr gzerr hk g len)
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

  Definition gz_load_in_B_stmtSU : Prop :=
    forall p g (a1 a2 a3 : word) bi ii hv, gz_in g = Some (bi, ii) -> Z.of_nat (length ii) = gz_size g ->
      bv_unsigned a2 mod 4294967296 = gz_size g - gz_avail_in g ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> bv_unsigned a3 = hv ->
      rdoBU GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_load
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

  

  Definition gz_load_B2_stmtSU : Prop :=
    forall p g (a1 a2 a3 : word) b len hv, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> bv_unsigned a3 = hv ->
      0 < len ->
      rdoBU GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_load (fun hk => GzReadM.gz_load_m strerr gzerr hk g len)
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g)
        (fun m L tp => 0 < b /\ buf_preU p g b len m L tp /\ errno_addr tp mod 4 = 0
           /\ (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
           /\ hv mod 4 = 0 /\ (exists w, rw_cells psegsUS m hv [C4 w])
           /\ (forall a, hv <= a < hv + 4 ->
                ~ GzStateP.gzfp L p g a /\ ~ GzReadP.in_buf b len a /\ ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a
                /\ ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
           /\ (forall m1 m2 : mem, prelro0S m1 -> (forall x : word, ~ (GzReadP.in_buf b len (bv_unsigned x) \/ (hv <= bv_unsigned x < hv + 4)) -> m2 x = m1 x)
                 -> prelro0S m2))
        (fun a => GzReadP.in_buf b len a \/ (hv <= a < hv + 4))
        (fun r _ _ m' L' => let '(_, bytes, g') := r in
           repU m' L' p g' /\ GzReadM.gz_rhinv g' /\ buf_bytesU b bytes m'
           /\ rw_cells psegsUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]).

  Definition gz_load_in_B2_stmtSU : Prop :=
    forall p g (a1 a2 a3 : word) bi ii hv, gz_in g = Some (bi, ii) -> Z.of_nat (length ii) = gz_size g ->
      bv_unsigned a2 mod 4294967296 = gz_size g - gz_avail_in g ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> bv_unsigned a3 = hv ->
      rdoBU GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_load
        (fun hk => GzReadM.gz_load_m strerr gzerr hk g (gz_size g - gz_avail_in g))
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => GzHandleSU.gz_ptrU p /\ 0 < gz_size g /\ GzPathS.gz_path_ok g)
        (fun m L tp => (exists k, L bi = Some k /\ bv_unsigned a1 = blk_addr k + gz_avail_in g
                          /\ rw_cells psegsUS m (blk_addr k)
                               [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))])
           /\ errno_addr tp mod 4 = 0
           /\ hv mod 4 = 0 /\ (exists w, rw_cells psegsUS m hv [C4 w])
           /\ (forall a, hv <= a < hv + 4 -> ~ GzStateP.gzfp L p g a /\ ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a
                /\ ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
           /\ (forall m1 m2 : mem, prelro0S m1 -> (forall x : word, ~ (hv <= bv_unsigned x < hv + 4) -> m2 x = m1 x)
                 -> prelro0S m2))
        (fun a => hv <= a < hv + 4)
        (fun r _ _ m' L' => let '(_, bytes, g1) := r in
           repU m' L' p (gz_set_in (Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bytes)) g1)
           /\ (exists k, L' bi = Some k
                 /\ rw_cells psegsUS m' (blk_addr k)
                      [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))]
                 /\ rw_cells psegsUS m' (blk_addr k + gz_avail_in g) [CB (length bytes) (GzStateP.zbytes bytes)])
           /\ rw_cells psegsUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]).

  

  Local Notation rdcBKU := (@GzReadPW2.rd_contractBK rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                              sched_fp rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep _).
  Local Notation rdcBKDU := (@GzReadPW2.rd_contractBKD rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                               sched_fp rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep _).
  Local Notation rdcBKDHU := (@GzReadPW2.rd_contractBKDH rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                                sched_fp rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep _).
  Local Notation rdcBKDBU := (@GzReadPW2.rd_contractBKDB rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                                sched_fp rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep _).
  Local Notation rdoBKDHU := (@GzReadPW2.rdo_contractBKDH rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                                sched_fp rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep _).
  Local Notation hpostW2U := (@GzReadPW2.rd_hpostW2 psegsUS gz_defrep gz_infrep _).
  

  Definition gz_load_in_B2K_stmtSU : Prop :=
    forall p g (a1 a2 a3 : word) bi ii hv, gz_in g = Some (bi, ii) -> Z.of_nat (length ii) = gz_size g ->
      bv_unsigned a2 mod 4294967296 = gz_size g - gz_avail_in g ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> bv_unsigned a3 = hv ->
      rdoBKDHU GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_load
        (fun hk => GzReadM.gz_load_m strerr gzerr hk g (gz_size g - gz_avail_in g))
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => GzHandleSU.gz_ptrU p /\ 0 < gz_size g /\ GzPathS.gz_path_ok g)
        (fun _ => True)
        (fun m L tp => (exists k, L bi = Some k /\ bv_unsigned a1 = blk_addr k + gz_avail_in g
                          /\ rw_cells psegsUS m (blk_addr k)
                               [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))])
           /\ errno_addr tp mod 4 = 0
           /\ hv mod 4 = 0 /\ (exists w, rw_cells psegsUS m hv [C4 w])
           /\ (forall a, hv <= a < hv + 4 -> ~ GzStateP.gzfp L p g a /\ ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a
                /\ ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
           /\ (forall m1 m2 : mem, prelro0S m1 -> (forall x : word, ~ (hv <= bv_unsigned x < hv + 4) -> m2 x = m1 x)
                 -> prelro0S m2))
        (fun a => hv <= a < hv + 4)
        (fun r => gz_set_in (Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) (snd (fst r)))) (snd r))
        (fun _ _ => True)
        (fun r m L m' L' => let '(_, bytes, g1) := r in
           repU m' L' p (gz_set_in (Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bytes)) g1)
           /\ (exists k, L' bi = Some k
                 /\ rw_cells psegsUS m' (blk_addr k)
                      [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))]
                 /\ rw_cells psegsUS m' (blk_addr k + gz_avail_in g) [CB (length bytes) (GzStateP.zbytes bytes)])
           /\ rw_cells psegsUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]
           /\ GzReadPW2.blk_mkeep g (gz_set_in (Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bytes)) g1) L L'
           /\ (forall a, p + 160 <= a < p + 172 -> m' (Mem.wa a) = m (Mem.wa a))
           /\ (forall bo oo k, gz_out g = Some (bo, oo) -> L bo = Some k ->
                 forall a, blk_addr k <= a < blk_addr k + blk_size k -> m' (Mem.wa a) = m (Mem.wa a))).
  

  

  Definition gz_load_B2K_stmtSU : Prop :=
    forall p g (a1 a2 a3 : word) b len hv, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> bv_unsigned a3 = hv ->
      0 < len ->
      rdoBKDHU GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_load (fun hk => GzReadM.gz_load_m strerr gzerr hk g len)
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g)
        (fun _ => True)
        (fun m L tp => 0 < b /\ buf_preU p g b len m L tp /\ errno_addr tp mod 4 = 0
           /\ (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
           /\ hv mod 4 = 0 /\ (exists w, rw_cells psegsUS m hv [C4 w])
           /\ (forall a, hv <= a < hv + 4 ->
                ~ GzStateP.gzfp L p g a /\ ~ GzReadP.in_buf b len a /\ ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a
                /\ ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
           /\ (forall m1 m2 : mem, prelro0S m1 -> (forall x : word, ~ (GzReadP.in_buf b len (bv_unsigned x) \/ (hv <= bv_unsigned x < hv + 4)) -> m2 x = m1 x)
                 -> prelro0S m2))
        (fun a => GzReadP.in_buf b len a \/ (hv <= a < hv + 4))
        (fun r => snd r)
        (fun _ _ => True)
        (fun r m L m' L' => let '(_, bytes, g') := r in
           repU m' L' p g' /\ GzReadM.gz_rhinv g' /\ buf_bytesU b bytes m'
           /\ rw_cells psegsUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]
           /\ GzReadPW2.blk_mkeep g g' L L'
           /\ (exists junk', rw_cells psegsUS m' (b + Z.of_nat (length bytes))
                 [CB (Z.to_nat (len - Z.of_nat (length bytes))) junk'])).
  

  Definition GZDECOMP_TICKS_WU : Z := 4.
  Lemma GZDECOMP_TICKS_WU_ok : GzReadP.GZDECOMP_TICKS_S + ZiStmt2DU.ZI2_TICKS <= GZDECOMP_TICKS_WU.
  Proof. vm_compute. discriminate. Qed.
  Definition gz_decomp_user_stmtSUW2 : Prop :=
    forall p g a1 a2 b n, 0 < n -> n < 2 ^ 32 -> 0 <= n <= GzReadM.GZ_RD_LEN_MAX ->
      forall f : nat, (GzReadM.GZ_RD_FUEL <= f)%nat ->
      rdcBKDHU GZDECOMP_DEPTH_SU GZDECOMP_TICKS_WU AddrUS.f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rinv g /\ gz_how g = GZIP /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g)
        (GzReadPW2.rd_f2s g)
        (fun m L tp => 0 < b /\ errno_addr tp mod 4 = 0
           /\ rw_cells psegsUS m (p + 160) [C8 (GzReadP.wz b)] /\ rw_cells psegsUS m (p + 168) [C4 (GzReadP.wz n)]
           /\ buf_preU p g b n m L tp
           /\ (forall a, b <= a < b + n -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
           /\ (forall m1 m2 : mem, prelro0S m1 -> (forall x : word, ~ GzReadP.in_buf b n (bv_unsigned x) -> m2 x = m1 x)
                 -> prelro0S m2))
        (GzReadP.in_buf b n)
        (fun r => snd r) (fun r d' => GzReadPW2.rd_f2s (snd r) d')
        (fun r L m' L' => let '(_, bytes, g') := r in
           GzReadPW2.rep_hnW psegsUS gz_defrep gz_infrep m' L' p g' (Z.of_nat (length bytes)) b
           /\ GzReadM.gz_rhinv (gz_set_have 0 g') /\ GzReadRun.gz_wq g' /\ GzReadRun.gz_ui g'
           /\ gz_have g' = Z.of_nat (length bytes) /\ buf_bytesU b bytes m'
           /\ (GzStateS.gz_how g' = GzStateS.COPY -> GzStateS.gz_avail_in g' = 0)
           /\ GzReadPW2.blk_mkeep g g' L L'
           /\ GzReadRun.gz_msgok g' /\ GzReadRun.gz_rdWB g'
           /\ (exists junk, rw_cells psegsUS m' b [CB (Z.to_nat n) junk])).

  Definition gz_read_stmtSUW2 : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 = len -> 0 <= len <= GzReadM.GZ_RD_LEN_MAX ->
      forall f sf : nat, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      rdcBKDBU GZREAD_DEPTH_SU GzReadPW2.GZREAD_TICKS_W AddrUS.f_gz_read
        (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f sf f len g)
        (fun r => Z.of_nat (length (fst r))) p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
           /\ GzBoundS.gz_bndU g
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0))
        (GzReadPW2.rd_f2s g)
        (fun m L tp => errno_addr tp mod 4 = 0 /\ buf_preU p g b len m L tp
           /\ (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)) /\ 0 < b
           /\ (forall m1 m2 : mem, prelro0S m1 -> (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> m2 x = m1 x)
                 -> prelro0S m2))
        (GzReadP.in_buf b len) (fun r => snd r)
        (fun r L m' L' => hpostW2U snd p r m' L' /\ buf_bytesU b (fst r) m' /\ GzReadPW2.blk_mkeep g (snd r) L L'
           /\ (exists junk, rw_cells psegsUS m' b [CB (Z.to_nat len) junk]) /\ Z.of_nat (length (fst r)) <= len).

  Definition gzread_stmtSUW2 : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> 0 <= len <= GzReadM.GZ_RD_LEN_MAX ->
      forall f sf : nat, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      rdcBKDBU GZREADX_DEPTH_SU GzReadPW2.GZREADX_TICKS_W AddrUS.f_gzread
        (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f sf f len g)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
           /\ GzBoundS.gz_bndU g
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0))
        (GzReadPW2.rd_f2s g)
        (fun m L tp => errno_addr tp mod 4 = 0 /\ buf_preU p g b len m L tp
           /\ (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)) /\ 0 < b
           /\ (forall m1 m2 : mem, prelro0S m1 -> (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> m2 x = m1 x)
                 -> prelro0S m2))
        (GzReadP.in_buf b len) (fun r => snd r)
        (fun r L m' L' => let '(_, bytes, g') := r in
           hpostW2U (fun _ => g') p r m' L' /\ buf_bytesU b bytes m' /\ GzReadPW2.blk_mkeep g g' L L'
           /\ (exists junk, rw_cells psegsUS m' b [CB (Z.to_nat len) junk])).

  

  Definition GZSKIP_TICKS_WU : Z := 15.
  Lemma GZSKIP_TICKS_WU_ok : 6 + GzReadPW2.GZFETCH_TICKS_W <= GZSKIP_TICKS_WU.
  Proof. vm_compute. discriminate. Qed.
   
  Lemma gz_skip_run_bound_src : GzReadRunW2.gz_skip_runW2_stmt ->
    forall g f sf, GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g ->
      GzRunFacts.gz_runL 6 6 ZHooksD.G0
        (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f g)
        (gz_blks g) (GzReadRun.rrelW g).
  Proof. intros H. exact H. Qed.
  Definition gz_avail_stmtSUW2 : Prop :=
    forall p g a1 a2,
      rdoBKDHU GZAVAIL_DEPTH_SU GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_avail (fun hk => GzReadM.gz_avail_m strerr gzerr hk g)
        fst p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ 0 < gz_size g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ gz_how g <> COPY)
        (fun _ => True)
        (fun _ _ tp => errno_addr tp mod 4 = 0) GzReadP.no_buf
        snd (fun _ _ => True)
        (fun r m L m' L' => hpostW2U snd p r m' L' /\ GzReadPW2.blk_mkeep g (snd r) L L'
           /\ (forall a, p + 160 <= a < p + 172 -> m' (Mem.wa a) = m (Mem.wa a))
           /\ (forall bo oo k, gz_out g = Some (bo, oo) -> L bo = Some k ->
                 forall a, blk_addr k <= a < blk_addr k + blk_size k -> m' (Mem.wa a) = m (Mem.wa a))).

  Definition gz_look_stmtSUW2 : Prop :=
    forall p g a1 a2,
      rdcBKDHU GZLOOK_DEPTH_SU GzReadP.GZLOOK_TICKS_S AddrUS.f_gz_look (fun hk => GzReadFuel.rd_look strerr hk g) fst p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g /\ gz_how g = LOOK
           /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP)
        (GzReadPW2.rd_f2s g)
        (fun _ _ tp => errno_addr tp mod 4 = 0) GzReadP.no_buf
        snd (fun r d' => GzReadPW2.rd_f2s (snd r) d')
        (fun r L m' L' => hpostW2U snd p r m' L' /\ GzReadPW2.blk_mkeep g (snd r) L L'
           /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r)).

  Definition gz_decomp_out_stmtSUW2 : Prop :=
    forall p g a1 a2 (f : nat), (GzReadM.GZ_RD_FUEL <= f)%nat ->
      rdcBKDHU GZDECOMP_DEPTH_SU GZDECOMP_TICKS_WU AddrUS.f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToOut (2 * gz_size g))
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rinv g /\ gz_how g = GZIP /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP)
        (GzReadPW2.rd_f2s g)
        (fun m L tp => errno_addr tp mod 4 = 0 /\ exists bo oo k, gz_out g = Some (bo, oo) /\ L bo = Some k
           /\ rw_cells psegsUS m (p + 160) [C8 (GzReadP.wz (blk_addr k))]
           /\ rw_cells psegsUS m (p + 168) [C4 (GzReadP.wz (2 * gz_size g))])
        GzReadP.no_buf
        snd (fun r d' => GzReadPW2.rd_f2s (snd r) d')
        (fun r L m' L' => hpostW2U snd p r m' L' /\ GzReadPW2.blk_mkeep g (snd r) L L'
           /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r)).

  Definition gz_fetch_stmtSUW2 : Prop :=
    forall p g a1 a2 (f : nat), (GzReadM.GZ_RD_FUEL <= f)%nat ->
      rdcBKDHU GZFETCH_DEPTH_SU GzReadPW2.GZFETCH_TICKS_W AddrUS.f_gz_fetch
        (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
        fst p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ (gz_how g = COPY -> gz_avail_in g = 0)
           /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0))
        (GzReadPW2.rd_f2s g)
        (fun _ _ tp => errno_addr tp mod 4 = 0) GzReadP.no_buf
        snd (fun r d' => GzReadPW2.rd_f2s (snd r) d')
        (fun r L m' L' => hpostW2U snd p r m' L' /\ GzReadPW2.blk_mkeep g (snd r) L L'
           /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r)).

  Definition gz_skip_stmtSUW2 : Prop :=
    forall p g a1 a2 (f sf : nat), (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      rdcBKDHU GZSKIP_DEPTH_SU GZSKIP_TICKS_WU AddrUS.f_gz_skip
        (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f g)
        fst p g a1 a2
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ 0 < gz_skip g /\ (gz_how g = COPY -> gz_avail_in g = 0)
           /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
           /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0))
        (GzReadPW2.rd_f2s g)
        (fun _ _ tp => errno_addr tp mod 4 = 0) GzReadP.no_buf
        snd (fun r d' => GzReadPW2.rd_f2s (snd r) d')
        (fun r L m' L' => hpostW2U snd p r m' L' /\ GzReadPW2.blk_mkeep g (snd r) L L'
           /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r)).
End GzReadSUW.
