(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRdOpsM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP GzReadP GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsUS := DUSImg.psegsUS.

Section GzRdOpsSU.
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
   
  Variables GZGETC_DEPTH_SU GZFREAD_DEPTH_SU GZUNGETC_DEPTH_SU : Z.
   
  Variable rclientS : list block -> Z -> Z -> Prop.

   
  Local Notation rdoU := (@GzReadP.rdo_contract rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                            rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep _).
  Local Notation repU := (GzReadP.rep psegsUS gz_defrep gz_infrep).
  Local Notation hpostU := (@GzRdOpsP.rdo_hpost psegsUS gz_defrep gz_infrep _).
  Local Notation nrpostU := (@GzRdOpsP.rdo_nrpost psegsUS gz_defrep gz_infrep _).
  Local Notation buf_preU := (GzReadP.buf_pre psegsUS AddrUS.d_fabsent sched_fp).
  Local Notation buf_pre_nlU := (GzRdOpsP.buf_pre_nl psegsUS AddrUS.d_fabsent sched_fp).
  Local Notation buf_bytesU := (GzReadP.buf_bytes psegsUS).
  Local Notation strerr := StrError.strerror_m.
  Local Notation gzerr := (@GzErrorS.gz_error_h).
  Local Notation wz := GzReadP.wz.

   
  Definition gzgetc_stmtSU : Prop :=
    forall p g, exists f0, forall f, (f0 <= f)%nat ->
      rdoU GZGETC_DEPTH_SU GzRdOpsP.GZGETC_TICKS_S AddrUS.f_gzgetc
        (fun hk => GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f g) fst p g
        (GzRdOpsP.no_args3 p) (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzBoundS.gz_bndU g)
        (fun _ _ tp => errno_addr tp mod 4 = 0) GzReadP.no_buf (hpostU snd p).

   
  Definition gzfread_stmtSU : Prop :=
    forall p g b size nitems, exists f0, forall f, (f0 <= f)%nat ->
      rdoU GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_S AddrUS.f_gzfread
        (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f size nitems g)
        (fun r => fst (fst r)) p g
        (fun a0 a1 a2 a3 => bv_unsigned a0 = b /\ bv_unsigned a1 = size /\ bv_unsigned a2 = nitems /\ bv_unsigned a3 = p)
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzBoundS.gz_bndU g)
        (fun m L tp => 0 < b /\ errno_addr tp mod 4 = 0 /\ buf_preU p g b (GzRdOpsP.fread_len size nitems) m L tp)
        (GzReadP.in_buf b (GzRdOpsP.fread_len size nitems))
        (fun r _ _ m' L' => let '(_, bytes, g') := r in
           repU m' L' p g' /\ GzReadM.gz_rhinv g' /\ buf_bytesU b bytes m').

   
  Definition gzungetc_stmtSU : Prop :=
    forall p g c, -2147483648 <= c < 2147483648 -> exists f0, forall f, (f0 <= f)%nat ->
      rdoU GZUNGETC_DEPTH_SU GzRdOpsP.GZUNGETC_TICKS_S AddrUS.f_gzungetc
        (fun hk => GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f c g) fst p g
        (fun a0 a1 _ _ => a0 = wz c /\ bv_unsigned a1 = p)
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzBoundS.gz_bndU g /\ GzHandleSU.gz_rbufU g)
        (fun _ _ tp => errno_addr tp mod 4 = 0) GzReadP.no_buf (hpostU snd p).

   
  Local Notation hpostWU := (@GzRdOpsP.rdo_hpostW psegsUS gz_defrep gz_infrep _).

  Definition gzfread_stmtW_U : Prop :=
    forall p g b size nitems, exists f0, forall f, (f0 <= f)%nat ->
      rdoU GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W AddrUS.f_gzfread
        (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f size nitems g)
        (fun r => fst (fst r)) p g
        (fun a0 a1 a2 a3 => bv_unsigned a0 = b /\ bv_unsigned a1 = size /\ bv_unsigned a2 = nitems /\ bv_unsigned a3 = p)
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadRun.gz_rdW g /\ GzBoundS.gz_bndU g)
        (fun m L tp => 0 < b /\ errno_addr tp mod 4 = 0 /\ buf_preU p g b (GzRdOpsP.fread_len size nitems) m L tp)
        (GzReadP.in_buf b (GzRdOpsP.fread_len size nitems))
        (fun r _ _ m' L' => let '(_, bytes, g') := r in
           repU m' L' p g' /\ GzReadRun.gz_rdW g' /\ buf_bytesU b bytes m').

  Definition gzungetc_stmtW_U : Prop :=
    forall p g c, -2147483648 <= c < 2147483648 -> exists f0, forall f, (f0 <= f)%nat ->
      rdoU GZUNGETC_DEPTH_SU GzRdOpsP.GZUNGETC_TICKS_W AddrUS.f_gzungetc
        (fun hk => GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f c g) fst p g
        (fun a0 a1 _ _ => a0 = wz c /\ bv_unsigned a1 = p)
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadRun.gz_rdW g /\ GzBoundS.gz_bndU g /\ GzHandleSU.gz_rbufU g)
        (fun _ _ tp => errno_addr tp mod 4 = 0) GzReadP.no_buf (hpostWU snd p).

  

  Local Notation rdoKDU := (@GzRdOpsP.rdo_contractKD rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                              rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep _).
  Local Notation rdoKBU := (@GzRdOpsP.rdo_contractKB rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                              rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep rclientS _).
  Local Notation hpostWRKU := (@GzRdOpsP.rdo_hpostWRK psegsUS gz_defrep gz_infrep _).

  Definition gzgetc_stmtW2_U : Prop :=
    forall p g f sf, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      rdoKDU (GzRdOpsP.rd_file_ok g) GZGETC_DEPTH_SU GzRdOpsP.GZGETC_TICKS_W AddrUS.f_gzgetc
        (fun hk => GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f sf f g) fst p g
        (GzRdOpsP.no_args3 p)
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_rdW g /\ GzReadRun.gz_msgok g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0)
           /\ GzBoundS.gz_bndU g)
        (fun _ _ tp => errno_addr tp mod 4 = 0) GzReadP.no_buf
        (fun res m L m' L' => hpostWRKU snd p res m L m' L' /\ -1 <= fst res <= 255).

  Definition gzfread_stmtW2_U : Prop :=
    forall p g b size nitems f sf, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      (size * nitems <= GzReadM.GZ_RD_LEN_MAX \/ 2 ^ 64 <= size * nitems) ->
      rdoKBU (GzRdOpsP.rd_file_ok g) GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W AddrUS.f_gzfread
        (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f sf f size nitems g)
        (fun r => fst (fst r)) p g
        (fun a0 a1 a2 a3 => bv_unsigned a0 = b /\ bv_unsigned a1 = size /\ bv_unsigned a2 = nitems /\ bv_unsigned a3 = p
           /\ 0 < p /\ 0 < b)
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_rdW g /\ GzReadRun.gz_msgok g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0)
           /\ GzBoundS.gz_bndU g)
        (fun m L tp => errno_addr tp mod 4 = 0 /\ buf_pre_nlU p g b (GzRdOpsP.fread_len size nitems) m L tp
           /\ (forall m1 m2 : mem, prelro0S m1
                 -> (forall x : word, ~ GzReadP.in_buf b (GzRdOpsP.fread_len size nitems) (bv_unsigned x) -> m2 x = m1 x)
                 -> prelro0S m2))
        (GzReadP.in_buf b (GzRdOpsP.fread_len size nitems))
        (fun r _ _ m' L' => let '(_, bytes, g') := r in
           repU m' L' p g' /\ GzReadM.gz_rhinv g' /\ GzReadRun.gz_rdW g'
           /\ (GzStateS.gz_how g' = GzStateS.COPY -> GzStateS.gz_avail_in g' = 0)
           /\ buf_bytesU b bytes m'
           /\ (exists junk', rw_cells psegsUS m' b [CB (Z.to_nat (GzRdOpsP.fread_len size nitems)) junk'])
           /\ Z.of_nat (length bytes) <= GzRdOpsP.fread_len size nitems).

  Definition gzungetc_stmtW2_U : Prop :=
    forall p g c f sf, -2147483648 <= c < 2147483648 ->
      (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      rdoKDU (GzRdOpsP.rd_file_ok g) GZUNGETC_DEPTH_SU GzRdOpsP.GZUNGETC_TICKS_W AddrUS.f_gzungetc
        (fun hk => GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f c g) fst p g
        (fun a0 a1 _ _ => a0 = wz c /\ bv_unsigned a1 = p)
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_rdW g /\ GzReadRun.gz_msgok g /\ GzHandleSU.gz_rbufU g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0)
           /\ GzBoundS.gz_bndU g)
        (fun _ _ tp => errno_addr tp mod 4 = 0) GzReadP.no_buf
        (fun res m L m' L' => hpostWRKU snd p res m L m' L'
           /\ (GzStateS.gz_size (snd res) = 0 -> GzStateS.gz_how (snd res) = GzStateS.LOOK /\ GzStateS.gz_again (snd res) = 0)).

   
  Definition gzgetc_nr_stmtSU : Prop :=
    forall p g,
      rdoU GZGETC_DEPTH_SU 0 AddrUS.f_gzgetc
        (fun hk => GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 0 g) fst p g
        (GzRdOpsP.no_args3 p) (fun g => GzHandleSU.gz_ptrU p /\ gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (nrpostU (-1, g) snd p g).
  Definition gzfread_nr_stmtSU : Prop :=
    forall p g b size nitems,
      rdoU GZFREAD_DEPTH_SU 0 AddrUS.f_gzfread
        (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 0 size nitems g)
        (fun r => fst (fst r)) p g
        (fun a0 a1 a2 a3 => bv_unsigned a0 = b /\ bv_unsigned a1 = size /\ bv_unsigned a2 = nitems /\ bv_unsigned a3 = p)
        (fun g => GzHandleSU.gz_ptrU p /\ gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (nrpostU (0, [], g) snd p g).
  Definition gzungetc_nr_stmtSU : Prop :=
    forall p g c, -2147483648 <= c < 2147483648 ->
      rdoU GZUNGETC_DEPTH_SU 0 AddrUS.f_gzungetc
        (fun hk => GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 c g) fst p g
        (fun a0 a1 _ _ => a0 = wz c /\ bv_unsigned a1 = p)
        (fun g => GzHandleSU.gz_ptrU p /\ gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (nrpostU (-1, g) snd p g).
End GzRdOpsSU.
