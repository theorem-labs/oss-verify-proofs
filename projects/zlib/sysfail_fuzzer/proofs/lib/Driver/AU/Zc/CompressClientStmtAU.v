(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA DeflPremA TreesApiF6a FrameOccA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AKitDefs.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition in_blocksSAE (LBk : list ablk3) (P n : Z) : Prop :=
  exists b, In b LBk /\ ab3_addr b <= P /\ P + n <= ab3_addr b + ab3_size b.
Definition in_fake_listSAE (FK : list ablock) (P n : Z) : Prop :=
  exists c A k, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) A k) FK
                /\ A <= P /\ P + n <= A + k.
Definition D2W_FREE_RAS_SAE : list Z := AKitDefs.D2W_FREE_RAS.
Definition slice_okSAE (RNG : footprint) (m : mem) (A k : Z) : Prop :=
  forall P n, A <= P -> P + n <= A + k -> 0 < n ->
    shz psegsAUS m P n /\ Callee6a.asan_win m P n /\ rng RNG P n /\ CalleeF6a.win_shad_rng RNG P n.

Definition A_COMPRESS2 : Z := AddrAUS.f_compress2.
Definition A_COMPRESS : Z := AddrAUS.f_compress.

Definition ZC_STACK_A : Z := 65536.

Definition ZC_TICKS_A : Z := 5.

Definition ZC_DMALLOCS : list Z := ZcStmtA.ZC_DMALLOCS.


Definition ZC_VER_C : Z := AddrAUS.d_compress____str.


Definition zcXA (dst dcap dlc slc a : Z) : Prop :=
  (dst <= a < dst + dcap) \/ (dlc <= a < dlc + 8) \/ (slc <> 0 /\ slc <= a < slc + 8)
  \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA a \/ (RERRNO_A <= a < RERRNO_A + 4).

Section CompressClientStmtAU.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).


  Definition zc_clientA (LB : list ablk3) (FK : list ablock) (sp a n : Z) : Prop :=
    forall x, a <= x < a + n ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock LB ++ FK) sp x.

  Definition zc_preA_e (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
      (m : mem) (errv : word) (ra sp tp : word) (fc : bv 32) (lo : Z) (MALLOCS FREES : list Z) (vp : Z) : Prop :=
    AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_ciA CI
    /\ LibRepA.lbl_relA (d_blocks d) LBL /\ aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d
    /\ 0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + ZC_TICKS_A < 2^31
    /\ Forall (fun b => 0 <= b < 256) (d_cfg d) /\ ids_ok (d_blocks d) (d_alloc_n d)

    /\ AFake_iface.afake_rng L RNG

    /\ uar_on psegsAUS m /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 2

    /\ mem_inv psegsAUS m /\ RtCellsA.rt_cellsA m /\ rw_cells psegsAUS m RERRNO_A [C4 errv]
    /\ stk psegsAUS m lo (bv_unsigned sp) /\ ATOP + 4096 <= lo /\ HIGHMEM_LO <= lo /\ lo + ZC_STACK_A <= bv_unsigned sp
    /\ bv_unsigned sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L /\ bv_unsigned sp mod 16 = 0
    /\ stk_shz0 psegsAUS m (bv_unsigned sp) ZC_STACK_A /\ ShadowWrA.stk_shw psegsAUS m (bv_unsigned sp) ZC_STACK_A
    /\ tp = wz RATP_A /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc

    /\ Forall (fun r => In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; r]
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)) MALLOCS
    /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)
    /\ Forall (fun r => In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; r]
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)) FREES

    /\ bytes_at psegsAUS m vp [Z_to_bv 8 49]
    /\ (exists vk, u8ro psegsAUS m (shadow_of vp) [Z_to_bv 8 vk] /\ addr_ok vp vk /\ 0 <= vk < 256)

    /\ rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo)
    /\ rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L) - shadow_of lo)
    /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo).

  Definition zc_postA_e (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem) (errv : word) (den : bool) (lo dst dcap dlc slc : Z)
      (rcv : Z) (out : list Z) (dlen' slen' : Z) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk L RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (junk' : list byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
      /\ frm0 fc'

      /\ d' = sd_alloc_n d (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZC_TICKS_A

      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d'

      /\ mem_inv psegsAUS m' /\ RtCellsA.rt_cellsA m' /\ rw_cells psegsAUS m' RERRNO_A [C4 (if den then Z_to_bv 64 12 else errv)]
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.CompressClientShadowAU.keep m m'
      /\ stk psegsAUS m' lo (bv_unsigned sp)
      /\ stk_shz0 psegsAUS m' (bv_unsigned sp) ZC_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ zcXA dst dcap dlc slc a ->
            m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None))

      /\ zlength out <= dcap /\ Forall (fun b => 0 <= b < 256) out
      /\ rw_cells psegsAUS m' dst [CB (length out) (Stdio.to_bytes out); CB (Z.to_nat (dcap - zlength out)) junk']
      /\ rw_cells psegsAUS m' dlc [C8 (wz dlen')]
      /\ (slc <> 0 -> rw_cells psegsAUS m' slc [C8 (wz slen')])
      /\ -2^31 <= rcv < 2^31 /\ dlen' = zlength out /\ 0 <= slen' < 2^64.

  Definition zc_cbufsA (RNG : footprint) (m : mem) (LB : list ablk3) (FK : list ablock) (sp : word)
      (dst dlc src dlen : Z) (inb : list Z) (junk : list byte) : Prop :=
    bytes_at psegsAUS m src (Stdio.to_bytes inb) /\ Forall (fun b => 0 <= b < 256) inb /\ zlength inb < 2^31 /\ 0 < src
    /\ rw_cells psegsAUS m dst [CB (Z.to_nat dlen) junk] /\ 0 <= dlen < 2^31 /\ 0 < dst
    /\ rw_cells psegsAUS m dlc [C8 (wz dlen)] /\ dlc mod 8 = 0
    /\ zc_clientA LB FK (bv_unsigned sp) (src - 1) (zlength inb + 1)
    /\ zc_clientA LB FK (bv_unsigned sp) (dst - 1) (dlen + 1) /\ zc_clientA LB FK (bv_unsigned sp) dlc 8
    /\ (src + zlength inb <= dst - 1 \/ dst + dlen <= src - 1) /\ (dlc + 8 <= dst \/ dst + dlen <= dlc)
    /\ (dlc + 8 <= src \/ src + zlength inb <= dlc)
    /\ AddrAUS.img_hi <= src - 1 /\ AddrAUS.img_hi <= dst - 1 /\ AddrAUS.img_hi <= dlc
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
            FR (wz A_COMPRESS2) fc None m (seg_rom psegsAUS)).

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
            FR (wz A_COMPRESS) fc None m (seg_rom psegsAUS)).

End CompressClientStmtAU.
