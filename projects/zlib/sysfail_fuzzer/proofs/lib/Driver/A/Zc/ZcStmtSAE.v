(* Machine-generated data computed from the task's compiled program image. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA DeflPremA TreesApiF6a FrameOccA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ImgShKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition in_blocksSAE (LBk : list ablk3) (P n : Z) : Prop :=
  exists b, In b LBk /\ ab3_addr b <= P /\ P + n <= ab3_addr b + ab3_size b.
Definition in_fake_listSAE (FK : list ablock) (P n : Z) : Prop :=
  exists c A k, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake c) A k) FK
                /\ A <= P /\ P + n <= A + k.
Definition D2W_FREE_RAS_SAE : list Z :=
  [AddrAS.f_deflateEnd + 0x14c; AddrAS.f_deflateEnd + 0x19c; AddrAS.f_deflateEnd + 0x1ec; AddrAS.f_deflateEnd + 0x23c;
   AddrAS.f_deflateEnd + 0x270].
Definition slice_okSAE (RNG : footprint) (m : mem) (A k : Z) : Prop :=
  forall P n, A <= P -> P + n <= A + k -> 0 < n ->
    shz psegsAS m P n /\ Callee6a.asan_win m P n /\ rng RNG P n /\ CalleeF6a.win_shad_rng RNG P n.

Definition A_COMPRESS2 : Z := AddrAS.f_compress2.
Definition A_COMPRESS : Z := AddrAS.f_compress.
Definition A_UNCOMPRESS2 : Z := AddrAS.f_uncompress2.
Definition A_UNCOMPRESS : Z := AddrAS.f_uncompress.

Definition ZC_STACK_A : Z := 65536.

Definition ZC_TICKS_A : Z := 5.

Definition ZC_DMALLOCS : list Z :=
  [AddrAS.f_deflateInit2_ + 0x1c0; AddrAS.f_deflateInit2_ + 0x35c; AddrAS.f_deflateInit2_ + 0x3a4;
   AddrAS.f_deflateInit2_ + 0x3ec; AddrAS.f_deflateInit2_ + 0x478].

Definition UNZ_MALLOCS : list Z := [AddrAS.f_inflateInit2_ + 0x13c].

Definition ZC_VER_C : Z := AddrAS.d_compress____str.
Definition ZC_VER_U : Z := AddrAS.d_uncompr____str.

Definition UNZ_FREE_RAS : list Z := [AddrAS.f_inflateEnd + 0x128; AddrAS.f_inflateEnd + 0x15c].

Definition zcXA (dst dcap dlc slc a : Z) : Prop :=
  (dst <= a < dst + dcap) \/ (dlc <= a < dlc + 8) \/ (slc <> 0 /\ slc <= a < slc + 8)
  \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.hook_XA a \/ (RERRNO_A <= a < RERRNO_A + 4).

Section ZcStmtSAE.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Variable INF_IMG : mem -> Prop.

  Definition zc_clientA (LB : list ablk3) (FK : list ablock) (sp a n : Z) : Prop :=
    forall x, a <= x < a + n ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock LB ++ FK) sp x.

  Definition zc_preA_e (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
      (m : mem) (errv : word) (ra sp tp : word) (fc : bv 32) (lo : Z) (MALLOCS FREES : list Z) (vp : Z) : Prop :=
    AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L RESV
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.hook_ciA CI
    /\ LibRepA.lbl_relA (d_blocks d) LBL /\ aef_cells psegsAS PAEF_BLOCK PAEF_EXT m d
    /\ 0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + ZC_TICKS_A < 2^31
    /\ Forall (fun b => 0 <= b < 256) (d_cfg d) /\ ids_ok (d_blocks d) (d_alloc_n d)

    /\ AFake_iface.afake_rng L RNG

    /\ uar_on psegsAS m /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 2

    /\ mem_inv psegsAS m /\ RtCellsA.rt_cellsA m /\ rw_cells psegsAS m RERRNO_A [C4 errv]
    /\ stk psegsAS m lo (bv_unsigned sp) /\ ATOP + 4096 <= lo /\ HIGHMEM_LO <= lo /\ lo + ZC_STACK_A <= bv_unsigned sp
    /\ bv_unsigned sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L /\ bv_unsigned sp mod 16 = 0
    /\ stk_shz0 psegsAS m (bv_unsigned sp) ZC_STACK_A /\ ShadowWrA.stk_shw psegsAS m (bv_unsigned sp) ZC_STACK_A
    /\ tp = wz RATP_A /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc

    /\ Forall (fun r => In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; r]
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L)) MALLOCS
    /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L)
    /\ Forall (fun r => In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; r]
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L)) FREES

    /\ bytes_at psegsAS m vp [Z_to_bv 8 49]
    /\ (exists vk, u8ro psegsAS m (shadow_of vp) [Z_to_bv 8 vk] /\ addr_ok vp vk /\ 0 <= vk < 256)

    /\ rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo)
    /\ rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L) - shadow_of lo)
    /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
    /\ rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo).

  Definition zc_postA_e (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem) (errv : word) (den : bool) (lo dst dcap dlc slc : Z)
      (rcv : Z) (out : list Z) (dlen' slen' : Z) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk L RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (junk' : list byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsAS)
      /\ frm0 fc'

      /\ d' = sd_alloc_n d (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZC_TICKS_A

      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' d'

      /\ mem_inv psegsAS m' /\ RtCellsA.rt_cellsA m' /\ rw_cells psegsAS m' RERRNO_A [C4 (if den then Z_to_bv 64 12 else errv)]
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m m'
      /\ stk psegsAS m' lo (bv_unsigned sp)
      /\ stk_shz0 psegsAS m' (bv_unsigned sp) ZC_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ zcXA dst dcap dlc slc a ->
            m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None))

      /\ zlength out <= dcap /\ Forall (fun b => 0 <= b < 256) out
      /\ rw_cells psegsAS m' dst [CB (length out) (Stdio.to_bytes out); CB (Z.to_nat (dcap - zlength out)) junk']
      /\ rw_cells psegsAS m' dlc [C8 (wz dlen')]
      /\ (slc <> 0 -> rw_cells psegsAS m' slc [C8 (wz slen')])
      /\ -2^31 <= rcv < 2^31 /\ dlen' = zlength out /\ 0 <= slen' < 2^64.

  Definition zc_postuA_e (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem) (errv : word) (den : bool) (lo dst dcap dlc slc : Z)
      (rcv : Z) (out : list Z) (dlen' slen' : Z) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk L RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (junk' : list byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsAS)
      /\ frm0 fc'
      /\ d' = sd_alloc_n d (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZC_TICKS_A
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegsAS m' /\ RtCellsA.rt_cellsA m' /\ rw_cells psegsAS m' RERRNO_A [C4 (if den then Z_to_bv 64 12 else errv)]
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m m'
      /\ stk psegsAS m' lo (bv_unsigned sp)
      /\ stk_shz0 psegsAS m' (bv_unsigned sp) ZC_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ zcXA dst dcap dlc slc a ->
            m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None))
      /\ zlength out <= dcap /\ Forall (fun b => 0 <= b < 256) out
      /\ rw_cells psegsAS m' dst [CB (length out) (Stdio.to_bytes out); CB (Z.to_nat (dcap - zlength out)) junk']
      /\ rw_cells psegsAS m' dlc [C8 (wz dlen')]
      /\ (slc <> 0 -> rw_cells psegsAS m' slc [C8 (wz slen')])
      /\ -2^31 <= rcv < 2^31 /\ (rcv = 0 -> dlen' = zlength out) /\ 0 <= dlen' <= dcap /\ 0 <= slen' < 2^64.

  Definition zc_cbufsA (RNG : footprint) (m : mem) (LB : list ablk3) (FK : list ablock) (sp : word)
      (dst dlc src dlen : Z) (inb : list Z) (junk : list byte) : Prop :=
    bytes_at psegsAS m src (Stdio.to_bytes inb) /\ Forall (fun b => 0 <= b < 256) inb /\ zlength inb < 2^31 /\ 0 < src
    /\ rw_cells psegsAS m dst [CB (Z.to_nat dlen) junk] /\ 0 <= dlen < 2^31 /\ 0 < dst
    /\ rw_cells psegsAS m dlc [C8 (wz dlen)] /\ dlc mod 8 = 0
    /\ zc_clientA LB FK (bv_unsigned sp) (src - 1) (zlength inb + 1)
    /\ zc_clientA LB FK (bv_unsigned sp) (dst - 1) (dlen + 1) /\ zc_clientA LB FK (bv_unsigned sp) dlc 8
    /\ (src + zlength inb <= dst - 1 \/ dst + dlen <= src - 1) /\ (dlc + 8 <= dst \/ dst + dlen <= dlc)
    /\ (dlc + 8 <= src \/ src + zlength inb <= dlc)
    /\ AddrAS.img_hi <= src - 1 /\ AddrAS.img_hi <= dst - 1 /\ AddrAS.img_hi <= dlc
    /\ src + zlength inb <= 2^47 /\ dst + dlen <= 2^47 /\ dlc + 8 <= 2^47
    /\ slice_okSAE RNG m src (Z.max 1 (zlength inb)) /\ slice_okSAE RNG m dst (Z.max 1 dlen)
    /\ slice_okSAE RNG m dlc 8

    /\ (exists p A n, In (p, A, n) LB /\ A <= src - 1 /\ src + zlength inb <= A + n)
    /\ (exists p A n, In (p, A, n) LB /\ A <= dst - 1 /\ dst + dlen <= A + n)
    /\ in_fake_listSAE FK dlc 8.

  Definition compress2_stmtSAE : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src dlen level : Z) (inb : list Z) (junk : list byte) (errv : word),
      zc_preA_e L RNG d s LB LBL FK m errv ra sp tp fc lo ZC_DMALLOCS D2W_FREE_RAS_SAE ZC_VER_C ->
      TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> Ck6aStmt.ck_tabs_shz0 m ->
      zc_cbufsA RNG m LB FK sp dst dlc src dlen inb junk -> -1 <= level <= 9 ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
           zc_postA_e ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m errv
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d)) lo dst dlen dlc 0
             rcv out dlen' 0 d' s' RNG' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz (zlength inb)) (wz level) a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_COMPRESS2) fc None m (seg_rom psegsAS)).

  Definition compress_stmtSAE : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      zc_preA_e L RNG d s LB LBL FK m errv ra sp tp fc lo ZC_DMALLOCS D2W_FREE_RAS_SAE ZC_VER_C ->
      TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> Ck6aStmt.ck_tabs_shz0 m ->
      zc_cbufsA RNG m LB FK sp dst dlc src dlen inb junk ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => Deflate.compress_m hk dlen inb) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
           zc_postA_e ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m errv
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => Deflate.compress_m hk dlen inb) d)) lo dst dlen dlc 0
             rcv out dlen' 0 d' s' RNG' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz (zlength inb)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_COMPRESS) fc None m (seg_rom psegsAS)).

  Definition uncompress2_stmtSAE : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src slc dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      zc_preA_e L RNG d s LB LBL FK m errv ra sp tp fc lo UNZ_MALLOCS UNZ_FREE_RAS ZC_VER_U -> INF_IMG m ->
      bytes_at psegsAS m src (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      0 < src -> bytes_at psegsAS m (src - 4) (Stdio.to_bytes [0; 0; 0; 0]) ->
      rw_cells psegsAS m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegsAS m dlc [C8 (wz dlen)] -> dlc mod 8 = 0 ->
      rw_cells psegsAS m slc [C8 (wz (zlength inb))] -> slc mod 8 = 0 -> 0 < slc ->
      zc_clientA LB FK (bv_unsigned sp) (src - 4) (zlength inb + 4) -> zc_clientA LB FK (bv_unsigned sp) dst dlen ->
      zc_clientA LB FK (bv_unsigned sp) dlc 8 -> zc_clientA LB FK (bv_unsigned sp) slc 8 ->

      in_blocksSAE LB (src - 4) (zlength inb + 4) ->
      (in_blocksSAE LB dst dlen
       \/ in_fake_listSAE FK dst dlen) ->
      (src + zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) ->
      (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) ->
      (slc + 8 <= dst \/ dst + dlen <= slc) -> (slc + 8 <= src - 4 \/ src + zlength inb <= slc) ->
      (slc + 8 <= dlc \/ dlc + 8 <= slc) ->
      AddrAS.img_hi <= src - 4 -> AddrAS.img_hi <= dst -> AddrAS.img_hi <= dlc -> AddrAS.img_hi <= slc ->
      src + zlength inb <= 2^47 -> dst + dlen <= 2^47 -> dlc + 8 <= 2^47 -> slc + 8 <= 2^47 ->
      slice_okSAE RNG m (src - 4) (zlength inb + 4) -> slice_okSAE RNG m dst (Z.max 1 dlen) ->
      slice_okSAE RNG m dlc 8 -> slice_okSAE RNG m slc 8 ->

      in_fake_listSAE FK dlc 8 ->

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0 ->

      (forall ri, In ri [AddrAS.f_uncompress2_z + 0x3a8; AddrAS.f_uncompress2_z + 0x3ec] ->
         In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_updatewindow + 0xd8; ri;
             AddrAS.f_uncompress2 + 0x68]
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L)) ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_zc G0
           (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
           zc_postuA_e ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m errv
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d)) lo dst dlen dlc slc
             rcv out dlen' slen' d' s' RNG' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz slc) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_UNCOMPRESS2) fc None m (seg_rom psegsAS)).

  Definition uncompress_stmtSAE : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      zc_preA_e L RNG d s LB LBL FK m errv ra sp tp fc lo UNZ_MALLOCS UNZ_FREE_RAS ZC_VER_U -> INF_IMG m ->
      bytes_at psegsAS m src (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      0 < src -> bytes_at psegsAS m (src - 4) (Stdio.to_bytes [0; 0; 0; 0]) ->
      rw_cells psegsAS m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegsAS m dlc [C8 (wz dlen)] -> dlc mod 8 = 0 ->
      zc_clientA LB FK (bv_unsigned sp) (src - 4) (zlength inb + 4) -> zc_clientA LB FK (bv_unsigned sp) dst dlen ->
      zc_clientA LB FK (bv_unsigned sp) dlc 8 ->
      in_blocksSAE LB (src - 4) (zlength inb + 4) ->
      (in_blocksSAE LB dst dlen
       \/ in_fake_listSAE FK dst dlen) ->
      (src + zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) ->
      (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) ->
      AddrAS.img_hi <= src - 4 -> AddrAS.img_hi <= dst -> AddrAS.img_hi <= dlc ->
      src + zlength inb <= 2^47 -> dst + dlen <= 2^47 -> dlc + 8 <= 2^47 ->
      slice_okSAE RNG m (src - 4) (zlength inb + 4) -> slice_okSAE RNG m dst (Z.max 1 dlen) ->
      slice_okSAE RNG m dlc 8 ->

      in_fake_listSAE FK dlc 8 ->

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0 ->

      (forall ri, In ri [AddrAS.f_uncompress2_z + 0x3a8; AddrAS.f_uncompress2_z + 0x3ec] ->
         In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_updatewindow + 0xd8; ri;
             AddrAS.f_uncompress + 0x48]
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L)) ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_zc G0
           (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
           zc_postuA_e ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m errv
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d)) lo dst dlen dlc 0
             rcv out dlen' slen' d' s' RNG' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz (zlength inb)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_UNCOMPRESS) fc None m (seg_rom psegsAS)).

    Record zc_libSAE : Prop := mkZcLibSAE {
    zc_compress2SAE : compress2_stmtSAE;
    zc_uncompress2SAE : uncompress2_stmtSAE;
    zc_compressSAE : compress_stmtSAE;
    zc_uncompressSAE : uncompress_stmtSAE
  }.
End ZcStmtSAE.
