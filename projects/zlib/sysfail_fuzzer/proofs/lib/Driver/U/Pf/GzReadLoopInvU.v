(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap StrError GzErrorS GzReadM
  GzReadFuel GzReadRun GzBoundS GzRunFacts GzRdSFuel GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzKeepSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzCallConcU GzRocDSU GzWriteDSU GzOpenSU GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Notation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
#[local] Abbreviation RCLU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr.
#[local] Abbreviation defrepU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation infrepU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Notation wz := (Z_to_bv 64).

Section ReadInvU.
  Context {rc : runConstT}.
   
  Variables (Dr Tr : Z).
  

  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (b len : Z) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (m1 : mem).
   
  Variable f : nat.
   
  Hypothesis HPRL : forall (ma mb : mem), GzCallConcU.gzc_prelro0U ma ->
    (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> mb x = ma x) -> GzCallConcU.gzc_prelro0U mb.

  #[local] Notation spk := (Z_to_bv 64 (bv_unsigned sp + -80)).

   
  Definition ZCPREU (D T : Z) :=
    @GzCallP.gz_call_pre rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
      GzCallConcU.gzc_prelro0U D T.
  Definition ZCPOSTCU :=
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU.

  

  Definition grd_frameU (m : mem) : Prop :=
    exists j, rw_cells PS m (bv_unsigned sp + -80) [CB 16 j; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

   
  Definition Xe (a : Z) : Prop := gzfp (Lof d0 LBL0) p g0 a \/ GzReadP.in_buf b len a.
   
  Definition Fr (a : Z) : Prop := ~ RCLU (LB ++ LBL0) (bv_unsigned spk) a /\ ~ GzCallP.gz_in_blks LBL0 a.
  

  Definition NF (a : Z) : Prop := bv_unsigned sp - 68 <= a < bv_unsigned sp - 64.
  Definition Xc (a : Z) : Prop := Xe a \/ Fr a \/ NF a.

   
  Definition RHND (m : mem) (d : DS) (LBL : list block) (g : gzst) : Prop :=
    GzReadP.rep PS defrepU infrepU m (Lof d LBL) p g
    /\ GzStateP.gz_in_heap (Lof d LBL) g (LB ++ LBL)
    /\ GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g
    /\ (gz_how g = COPY -> gz_avail_in g = 0)
    /\ GzReadPW2.rd_f2s g d
    /\ (gz_how g <> COPY -> gz_eof g <> 0 -> gz_again g = 0 \/ gz_avail_in g = 0)
    /\ (gz_size g = 0 -> gz_how g = LOOK /\ gz_again g = 0).
   
  Definition BUFR (m : mem) (acc : list Z) : Prop :=
    GzReadP.buf_bytes PS b acc m
    /\ (exists junk, rw_cells PS m (b + Z.of_nat (length acc)) [CB (Z.to_nat (len - Z.of_nat (length acc))) junk])
    /\ Z.of_nat (length acc) <= len.
   
  Definition POSR (g : gzst) (acc : list Z) : Prop :=
    GzBoundS.gz_lowU g /\ gz_pos g + gz_skip g <= GzBoundS.GZ_BND + Z.of_nat (length acc).

   
  Definition INVK (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst) : Prop :=
    (forall (D T : Z) (ra' : word), 0 <= D -> D + 80 <= Dr -> 0 <= T -> DState.d_alloc_n d + T < 2^31 ->
       bv_unsigned ra' mod 2 = 0 -> ZCPREU D T m st d LB LBL ra' spk tp fc lo B)
    /\ ZCPOSTCU spk tp LB LBL0 Xc lo m1 st d m LBL fc B
    /\ (forall k, In k LBL0 -> In k LBL \/
          (forall a, blk_addr k <= a < blk_addr k + blk_size k -> gzfp (Lof d0 LBL0) p g0 a \/ Fr a))
    /\ GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d0 d LBL0 LBL
    /\ (forall a, gzfp (Lof d LBL) p g a -> gzfp (Lof d0 LBL0) p g0 a \/ ~ GzCallP.gz_in_blks (LB ++ LBL0) a)
    /\ grd_frameU m
    /\ DState.d_alloc_n d0 <= DState.d_alloc_n d
    /\ GzReadPW2.blk_mkeep g0 g (Lof d0 LBL0) (Lof d LBL)
    /\ DState.d_alloc_n d <= DState.d_alloc_n d0 + GzReadP.GZREAD_TICKS_S
    /\ GzCallP.gz_bkeep d0 d LBL0 (gzfp (Lof d0 LBL0) p g0).

   
  Definition BAPART (d : DS) (LBL : list block) (g : gzst) : Prop :=
    forall a, GzReadP.in_buf b len a -> ~ gzfp (Lof d LBL) p g a.

   
  Definition INVR (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst) (acc : list Z) : Prop :=
    INVK m st d LBL fc g /\ RHND m d LBL g /\ BUFR m acc /\ POSR g acc /\ BAPART d LBL g.

  

  Definition ENTRYF : Prop :=
    0 < p /\ p mod 8 = 0 /\ p + 248 <= lo /\ AddrUS.img_hi <= lo /\ lo <= bv_unsigned sp - 80 /\ bv_unsigned sp < 2^63
    /\ 0 <= len <= GzReadM.GZ_RD_LEN_MAX /\ 0 < b /\ b + len < 2^64
    /\ (forall a, GzReadP.in_buf b len a -> ~ (p <= a < p + 248))
    /\ (forall a, GzReadP.in_buf b len a -> ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a)
    /\ (forall a, GzReadP.in_buf b len a -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
    /\ (forall a, GzReadP.in_buf b len a -> GzCallConcU.gzc_rclientU (LB ++ LBL0) (bv_unsigned sp) a)
    /\ (forall a, GzReadP.in_buf b len a -> ~ gzfp (Lof d0 LBL0) p g0 a)
    /\ (GzReadM.GZ_RD_FUEL <= f)%nat
    /\ GzRocDSU.GZFETCH_DEPTH_U + 80 <= Dr /\ GzRocDSU.GZDECOMP_DEPTH_U + 80 <= Dr
    /\ GzWriteDSU.GZERROR_DEPTH_U + 80 <= Dr /\ GzRocDSU.GZSKIP_DEPTH_U + 80 <= Dr /\ GzRocDSU.GZLOAD_DEPTH_U + 80 <= Dr
    /\ (forall a, GzReadP.in_buf b len a -> ~ (lo <= a < bv_unsigned sp))
    /\ DState.d_alloc_n d0 + GzReadPW2.GZREAD_TICKS_W < 2^31
    /\ (forall a, GzReadP.in_buf b len a -> a < B).

   
  Definition ROSTR (a n : Z) : Prop := forall i, 0 <= i < n -> Mem.ro_addr PS (Mem.wa (a + i)) = true.

   
  Definition FUELR (fuel : nat) (lenl : Z) (g : gzst) (d : DS) : Prop :=
    GzReadFuelSPf.fj g (ZHooksS.gs0 d) /\ GzReadFuelSPf.rphi lenl g (ZHooksS.gs0 d) < Z.of_nat fuel.

   
  Definition TICKB {A : Type} (mr : GH -> SMG A) (d : DS) : Prop :=
    exists r gh, mr (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, gh)
      /\ ZHooksS.gs_tick gh <= DState.d_alloc_n d0 + GzReadP.GZREAD_TICKS_S.

   
   
  Definition MAINMS (ms : machine_state) (lenl bufc got : Z) (m : mem) (fc : bv 32) : Prop :=
    exists (F' : bvmap 5 word) ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
      ms = MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz p) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
                   (wz lenl) (wz bufc) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F' (wz GzReadWalkU.GR_64) fc None m (seg_rom PS).
   
  Definition SKIPMS (ms : machine_state) (rem : Z) (m : mem) (fc : bv 32) : Prop :=
    exists (F' : bvmap 5 word) ra' t0 t1 t2 x9 a3 a4 a5 a6 a7 x20 x21 x22 t3 t4 t5 t6,
      ms = MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz p) x9 (wz rem) (wz b) (wz len) a3 a4 a5 a6 a7
                   (wz len) (wz b) x20 x21 x22 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F' (wz GzReadWalkU.GR_40) fc None m (seg_rom PS).
   
  Definition EXITMS (ms : machine_state) (lenl bufc got : Z) (m : mem) (fc : bv 32) : Prop :=
    exists (F' : bvmap 5 word) ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 t3 t4 t5 t6,
      ms = MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz p) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
                   (wz lenl) (wz bufc) x20 x21 x22 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F' (wz GzReadWalkU.GR_1bc) fc None m (seg_rom PS).
  

  Definition EXITMS1 (ms : machine_state) (lenl bufc got : Z) (m : mem) (fc : bv 32) : Prop :=
    exists (F' : bvmap 5 word) ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 t3 t4 t5 t6,
      ms = MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz p) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
                   (wz lenl) (wz bufc) x20 x21 x22 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F' (wz GzReadWalkU.GR_1c0) fc None m (seg_rom PS).
   
  Definition PGRPMS (ms : machine_state) (lenl bufc got k fl : Z) (m : mem) (fc : bv 32) : Prop :=
    exists (F' : bvmap 5 word) ra' t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
      ms = MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz p) (wz got) (wz fl) (wz k) a2 a3 a4 a5 a6 a7
                   (wz lenl) (wz bufc) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F' (wz GzReadWalkU.GR_dc) fc None m (seg_rom PS).
   
  Definition RETMS (ms : machine_state) (r : Z) (m : mem) (fc : bv 32) : Prop :=
    exists (F' : bvmap 5 word) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
      ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F' (ret_pc ra) fc None m (seg_rom PS).

   
  

  Definition QEXIT (r : (list Z * gzst) * DS) (st' : PState) (ms' : machine_state) : Prop :=
    let '((acc', g'), d') := r in
    exists m' LBL' fc', INVR m' st' d' LBL' fc' g' acc'
      /\ (EXITMS ms' (len - Z.of_nat (length acc')) (b + Z.of_nat (length acc')) (Z.of_nat (length acc')) m' fc'
          \/ (0 < len - Z.of_nat (length acc')
              /\ EXITMS1 ms' (len - Z.of_nat (length acc')) (b + Z.of_nat (length acc')) (Z.of_nat (length acc')) m' fc')).
  

  Definition PGRPINV (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g1 : gzst) (acc bytes : list Z)
      : Prop :=
    INVK m st d LBL fc g1 /\ RHND m d LBL g1 /\ BUFR m (acc ++ bytes) /\ POSR g1 acc /\ BAPART d LBL g1.

   
  #[local] Notation LOOP fuel lenl acc g :=
    (fun hk => GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                 fuel f lenl acc g).
  Definition LOOP_OK_stmt (fuel : nat) : Prop :=
    forall (acc : list Z) (g : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32) (m : mem) (ms : machine_state),
      INVR m st d LBL fc g acc -> 0 < len - Z.of_nat (length acc) -> FUELR fuel (len - Z.of_nat (length acc)) g d ->
      TICKB (LOOP fuel (len - Z.of_nat (length acc)) acc g) d ->
      MAINMS ms (len - Z.of_nat (length acc)) (b + Z.of_nat (length acc)) (Z.of_nat (length acc)) m fc ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (LOOP fuel (len - Z.of_nat (length acc)) acc g) d) st
        QEXIT ms.
   
  Definition TURN_stmt (C : Z -> gzst -> Prop) : Prop :=
    forall fuel : nat, LOOP_OK_stmt fuel ->
    forall (acc : list Z) (g : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32) (m : mem) (ms : machine_state),
      INVR m st d LBL fc g acc -> 0 < len - Z.of_nat (length acc) -> FUELR (S fuel) (len - Z.of_nat (length acc)) g d ->
      TICKB (LOOP (S fuel) (len - Z.of_nat (length acc)) acc g) d ->
      C (len - Z.of_nat (length acc)) g ->
      MAINMS ms (len - Z.of_nat (length acc)) (b + Z.of_nat (length acc)) (Z.of_nat (length acc)) m fc ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (LOOP (S fuel) (len - Z.of_nat (length acc)) acc g) d) st
        QEXIT ms.
   
  Definition C_HAVE (lenl : Z) (g : gzst) : Prop := gz_have g <> 0.
  Definition C_EOF (lenl : Z) (g : gzst) : Prop := gz_have g = 0 /\ gz_eof g <> 0 /\ gz_avail_in g = 0.
  Definition C_FETCH (lenl : Z) (g : gzst) : Prop :=
    gz_have g = 0 /\ ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) /\ (gz_how g = LOOK \/ Z.min lenl 4294967295 < 2 * gz_size g).
  Definition C_COPYD (lenl : Z) (g : gzst) : Prop :=
    gz_have g = 0 /\ ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) /\ gz_how g <> LOOK /\ 2 * gz_size g <= Z.min lenl 4294967295
    /\ gz_how g = COPY.
  Definition C_GZIPD (lenl : Z) (g : gzst) : Prop :=
    gz_have g = 0 /\ ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) /\ gz_how g <> LOOK /\ 2 * gz_size g <= Z.min lenl 4294967295
    /\ gz_how g <> COPY.

  

  Definition PROG (fuel : nat) (lenl : Z) (acc : list Z) (n : Z) (bytes : list Z) (er : bool) (g1 : gzst)
      : GH -> SMG (list Z * gzst) :=
    fun hk =>
      let g2 := GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + n)) (gz_skip g1) g1 in
      if (lenl - n =? 0) || er then ZIface.sret (acc ++ bytes, g2)
      else GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
             fuel f (lenl - n) (acc ++ bytes) g2.
   
  Definition PGRP_stmt : Prop :=
    forall fuel : nat, LOOP_OK_stmt fuel ->
    forall (acc bytes : list Z) (rc1 : Z) (g1 : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32) (m : mem)
           (ms : machine_state),
      PGRPINV m st d LBL fc g1 acc bytes -> 0 < len - Z.of_nat (length acc) ->
      (rc1 = 0 \/ rc1 = -1) ->
      PGRPMS ms (len - Z.of_nat (length acc)) (b + Z.of_nat (length acc)) (Z.of_nat (length acc))
        (Z.of_nat (length bytes)) rc1 m fc ->
      (Z.of_nat (length bytes) < len - Z.of_nat (length acc) -> rc1 = 0 ->
         FUELR fuel (len - Z.of_nat (length acc) - Z.of_nat (length bytes))
           (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (gz_pos g1 + Z.of_nat (length bytes)) (gz_skip g1) g1) d) ->
      TICKB (PROG fuel (len - Z.of_nat (length acc)) acc (Z.of_nat (length bytes)) bytes (rc1 =? -1) g1) d ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                  (PROG fuel (len - Z.of_nat (length acc)) acc (Z.of_nat (length bytes)) bytes (rc1 =? -1) g1) d) st
        QEXIT ms.
  

  Definition EXIT_stmt : Prop :=
    forall (acc : list Z) (g : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32) (m : mem) (ms : machine_state),
      INVR m st d LBL fc g acc ->
      (EXITMS ms (len - Z.of_nat (length acc)) (b + Z.of_nat (length acc)) (Z.of_nat (length acc)) m fc
       \/ (0 < len - Z.of_nat (length acc)
           /\ EXITMS1 ms (len - Z.of_nat (length acc)) (b + Z.of_nat (length acc)) (Z.of_nat (length acc)) m fc)) ->
      evt PS (fun ms' => exists m',
                INVR m' st d LBL fc
                  (if (negb (len - Z.of_nat (length acc) =? 0)) && (negb (gz_eof g =? 0)) then gz_set_past 1 g else g) acc
                /\ RETMS ms' (Z.of_nat (length acc)) m' fc) ms.

  

  Definition COPYD_LOAD_stmt : Prop :=
    forall {Bt : Type} (K : (Z * list Z * gzst) -> GH -> SMG Bt) (Q : Bt * DS -> PState -> machine_state -> Prop)
           (n2 j2 : Z) (own2 : (Z * list Z * gzst) -> list N) (R2 : (Z * list Z * gzst) -> Bt -> list N -> Prop),
      (forall r1, GzReadRun.gz_rhinvE (snd r1) /\ GzReadRun.gz_rdW (snd r1) ->
         GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (K r1) (own2 r1) (R2 r1)) ->
      (forall r1, GzRunFacts.gz_lfr ZHooksD.G0 (K r1)) ->
      n2 <= 2^31 ->
      forall (acc : list Z) (g : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32) (m : mem) (ms : machine_state),
        (forall rc1 bytes g1 d1 st1 LBL1 fc1 m' ms1 gh1,
           GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS ZHooksD.G0) g (Z.min (len - Z.of_nat (length acc)) 4294967295)
             (ZHooksS.gs0 d) = Prog.MRet ((rc1, bytes, g1), gh1) ->
           DState.d_alloc_n d1 = ZHooksS.gs_tick gh1 -> DState.d_sched32 d1 = ZHooksS.gs_sched32 gh1 ->
           DState.d_cfg d1 = ZHooksS.gs_cfg gh1 -> DslZlibS.zt_sys (DState.d_t d1) = ZHooksS.gs_sys gh1 ->
           DslZlibS.zt_errno (DState.d_t d1) = ZHooksS.gs_errno gh1 ->
           PGRPINV m' st1 d1 LBL1 fc1 g1 acc bytes ->
           PGRPMS ms1 (len - Z.of_nat (length acc)) (b + Z.of_nat (length acc)) (Z.of_nat (length acc))
             (Z.of_nat (length bytes)) rc1 m' fc1 ->
           TICKB (K (rc1, bytes, g1)) d1 ->
           implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K (rc1, bytes, g1)) d1) st1 Q ms1) ->
        INVR m st d LBL fc g acc -> 0 < len - Z.of_nat (length acc) -> C_COPYD (len - Z.of_nat (length acc)) g ->
        MAINMS ms (len - Z.of_nat (length acc)) (b + Z.of_nat (length acc)) (Z.of_nat (length acc)) m fc ->
        TICKB (fun hk => ZIface.sbind (GzReadM.gz_load_m strerr gzerr hk g (Z.min (len - Z.of_nat (length acc)) 4294967295))
                           (fun r => K r hk)) d ->
        implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (GzReadM.gz_load_m strerr gzerr hk g (Z.min (len - Z.of_nat (length acc)) 4294967295))
                                 (fun r => K r hk)) d) st Q ms.

  

  Definition SKIP_OK_stmt : Prop :=
    forall {Bt : Type} (K : (Z * gzst) -> GH -> SMG Bt) (Q : Bt * DS -> PState -> machine_state -> Prop)
           (n2 j2 : Z) (own2 : (Z * gzst) -> list N) (R2 : (Z * gzst) -> Bt -> list N -> Prop),
      (forall r1, GzReadRun.gz_rhinvE (snd r1) /\ GzReadRun.gz_rdW (snd r1) ->
         GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (K r1) (own2 r1) (R2 r1)) ->
      (forall r1, GzRunFacts.gz_lfr ZHooksD.G0 (K r1)) ->
      n2 <= 2^30 ->
      (forall g1 d1 st1 LBL1 fc1 m' ms1,
         INVR m' st1 d1 LBL1 fc1 g1 [] -> gz_skip g1 = 0 -> MAINMS ms1 len b 0 m' fc1 ->
         TICKB (K (0, g1)) d1 ->
         implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K (0, g1)) d1) st1 Q ms1) ->
      (forall rc1 g1 d1 st1 LBL1 fc1 m' ms1,
         rc1 = -1 -> INVR m' st1 d1 LBL1 fc1 g1 [] -> RETMS ms1 0 m' fc1 ->
         TICKB (K (rc1, g1)) d1 ->
         implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K (rc1, g1)) d1) st1 Q ms1) ->
      forall (sfuel : nat) (g : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32) (m : mem) (ms : machine_state),
        INVR m st d LBL fc g [] -> DState.d_alloc_n d = DState.d_alloc_n d0 ->
        0 < gz_skip g -> (GzRdSFuel.GZ_RD_SFUEL g <= sfuel)%nat ->
        GzReadFuelSPf.fj g (ZHooksS.gs0 d) ->
        SKIPMS ms (gz_skip g) m fc ->
        TICKB (fun hk => ZIface.sbind (GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr)
                                         (@GzReadFuel.rd_decomp strerr f) hk sfuel f g)
                           (fun r => K r hk)) d ->
        implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr)
                                               (@GzReadFuel.rd_decomp strerr f) hk sfuel f g)
                                 (fun r => K r hk)) d) st Q ms.

  

  Definition INIT_stmt : Prop :=
    Frame.munch [(bv_unsigned sp - 80, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 -> mem_inv PS m1 ->
    stk PS m1 lo (bv_unsigned sp + -80) ->
    grd_frameU m1 ->
    GzReadP.rep PS defrepU infrepU m0 (Lof d0 LBL0) p g0 ->
    GzStateP.gz_in_heap (Lof d0 LBL0) g0 (LB ++ LBL0) ->
    GzReadM.gz_rhinv g0 -> GzReadRun.gz_wq g0 -> GzReadRun.gz_ui g0 -> GzReadRun.gz_msgok g0 -> GzReadRun.gz_rdWB g0 ->
    (gz_how g0 = COPY -> gz_avail_in g0 = 0) ->
    (gz_how g0 <> COPY -> gz_eof g0 <> 0 -> gz_again g0 = 0 \/ gz_avail_in g0 = 0) ->
    GzBoundS.gz_bndU g0 -> (gz_size g0 = 0 -> gz_how g0 = LOOK /\ gz_again g0 = 0) ->
    GzReadPW2.rd_f2s g0 d0 ->
    (exists junk, rw_cells PS m0 b [CB (Z.to_nat len) junk]) ->
    INVR m1 st0 d0 LBL0 fc0 g0 [].

   
  

  Definition INV_CALLEE_stmt : Prop :=
    forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst)
           (m' : mem) (st' : PState) (d' : DS) (LBL' : list block) (fc' : bv 32) (g' : gzst) (Wc : Z -> Prop),
      INVK m st d LBL fc g -> RHND m d LBL g -> BAPART d LBL g ->
      (forall a, Wc a -> gzfp (Lof d LBL) p g a \/ GzReadP.in_buf b len a) ->
      (forall a, GzReadP.in_buf b len a -> Wc a -> wview PS m' (wa a) <> None) ->
      ZCPOSTCU spk tp LB LBL Wc lo m st' d' m' LBL' fc' B ->
      GzCallP.gz_bkeep d d' LBL (gzfp (Lof d LBL) p g) ->
      GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d' LBL LBL' ->
      GzKeepSeqP.gz_oldkeep d d' ->
      RHND m' d' LBL' g' -> gz_self g' = gz_self g ->
      (forall b0, In b0 (gz_blks g') -> In b0 (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b0) ->
      DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
      DState.d_alloc_n d <= DState.d_alloc_n d' ->
      DState.d_alloc_n d' <= DState.d_alloc_n d0 + GzReadP.GZREAD_TICKS_S ->
      GzReadPW2.blk_mkeep g g' (Lof d LBL) (Lof d' LBL') ->
      INVK m' st' d' LBL' fc' g'.
   
  Definition BAPART_CALLEE_stmt : Prop :=
    forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst),
      INVK m st d LBL fc g -> RHND m d LBL g -> BAPART d LBL g.
   
  Definition INV_STORE_stmt : Prop :=
    forall (m m' : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g g' : gzst),
      INVK m st d LBL fc g -> RHND m d LBL g -> Frame.wmono PS m m' -> mem_inv PS m' ->
      stk PS m' lo (bv_unsigned sp + -80) ->
      (forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m' x = m x) ->
      gz_self g' = gz_self g -> gz_blks g' = gz_blks g -> INVK m' st d LBL fc g'.
  

  Definition INV_NSTORE_stmt : Prop :=
    forall (m m' : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst) (w : word),
      INVK m st d LBL fc g -> Frame.wmono PS m m' -> mem_inv PS m' ->
      (forall x : word, ~ (bv_unsigned sp - 68 <= bv_unsigned x < bv_unsigned sp - 64) -> m' x = m x) ->
      rw_cells PS m' (bv_unsigned sp - 68) [C4 w] ->
      INVK m' st d LBL fc g.
  

  Definition INV_BSTORE_stmt : Prop :=
    forall (m m' : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst) (lo' hi' : Z),
      INVK m st d LBL fc g -> Frame.wmono PS m m' -> mem_inv PS m' -> stk PS m' lo (bv_unsigned sp + -80) ->
      b <= lo' -> hi' <= b + len ->
      (forall x : word, ~ (lo' <= bv_unsigned x < hi') -> m' x = m x) ->
      INVK m' st d LBL fc g.

  

  Definition FETCH_HYP_U : Prop :=
    @GzReadSUW.gz_fetch_stmtSUW2 rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
      GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU defrepU infrepU GzRocDSU.GZFETCH_DEPTH_U.
  Definition DECU_HYP_U : Prop :=
    @GzReadSUW.gz_decomp_user_stmtSUW2 rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
      GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU defrepU infrepU GzRocDSU.GZDECOMP_DEPTH_U.
  Definition SKIP_HYP_U : Prop :=
    @GzReadSUW.gz_skip_stmtSUW2 rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
      GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU defrepU infrepU GzRocDSU.GZSKIP_DEPTH_U.
  Definition LOADK_HYP_U : Prop :=
    @GzReadSUW.gz_load_B2K_stmtSU rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
      GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU defrepU infrepU GzRocDSU.GZLOAD_DEPTH_U.
  Definition GZERR_HYP_U (str_out : Z -> Z -> Prop) : Prop :=
    @GzOpenSU.gz_error_spec_sU_stmtD rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU str_out GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
      (addr! AddrUS.f_gz_error) GzCallConcU.gzc_bmapU defrepU infrepU GzRocDSU.GZERROR_STACK_INST_U.
End ReadInvU.
