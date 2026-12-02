(*                                AU SITE zalloc_siteA_r2 (        R3,    ,     ,    ,     ;            's word       ;
                                 reclaim; module D17b.DUAU.Tr2.Sites.zalloc_siteA_r2), the AU twin of                          
   11-15 source (the ASan+UBSan build, replay-free copy                                                        ):
   A_sitesAW.v l.102-120 (Lemma zalloc_siteA) with its Section hypotheses l.60-90 (MSETF, LR_FRAMEc, LR_ARENA, GS_ACI, ACI_DSLC,
   ACI_ERRNO, ACI_GOTSTD, ACI_STDC, ACI_AUXV, ACI_FILE, ACI_BUF) as premises in that order; its post A_sitesA.v l.154-198
   (zsite_commonA, zallocA_siteA_post) here, with A_sitesA.v l.78 zgrowA_c written out (set_arena c A (mv_live c + t)), no new
   constant for it. Carried to the r2 ASan+UBSan pin 82286177 over the AU kits in        D17b/DUAU/Tr2/Sp/A_minvA (MemInvAo, LBa,
   lib_arenaA, arena_blocks_ofA; e0b54725), Sp/A_zallocA (ZALLOC_STACK_A, A_DSL_ZALLOC, zgrantA, zpresA; 6638cfdc), Sp/RelroLawsA
   (got_std_lawA, stdc_lawA; published         ,          , not yet placed), and the AU vocabulary (ArmStmtA, ShadowA, StackA,
   ShadowWrA, RTlsA, StdioFilesA, D6A/CalleeF6a, D6A/ImplA, AsanW). Nothing stronger. Callers: AU_S02_R (dsl_begin's four calls,
   target_run+0x5b8 / +0x5cc / +0x5e0 / +0x5f4), the AU arms 8, 12, 18, 23, 27. Use: [Hypothesis zalloc_siteA_r2 :
   zalloc_siteA_r2_stmt RESV librep hp AI glob_shzA.] in a Section with Context {rc : runConstT}. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState DslPrimD VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA RtCellsA CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA StackA ShadowWrA RTlsA StdioFilesA ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_zallocA RelroLawsA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
Local Notation mem := (word -> option byte).
Local Notation psegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).

Module AS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.
Module DSt := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.
Module VC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.
Module VR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.
Module MA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.
Module MI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.
Module ZA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.

Section ZallocSiteA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

  (** what every outcome keeps (A_sitesA.v l.154) *)
  Definition zsite_commonA (F : AS.actxA) (s s' : MA.PStateA) (d : DS) (LA LBL : list ablk3) (sp : Z) (m m' : mem)
      (errv : word) : Prop :=
    Mem.mem_inv psegs m' /\ stk psegs m' (AS.ac_lo F) (AS.ac_sp F)
    /\ rw_cells psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A [C4 errv]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.rauxv_okA m' (AS.ac_ab F) /\ MA.psa_so s' = MA.psa_so s
    /\ VR.aef_cells psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m' d
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m' (MA.psa_so s')
    /\ Mem.bytes_at psegs m' (AS.ac_pay F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (DSt.d_prog d))
    /\ Mem.bytes_at psegs m' (AS.ac_cfg F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (DSt.d_cfg d))
    /\ AS.astdout_ptr_cells m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m' (AS.ac_sp F) AS.ARM_STACK_A
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m' (AS.ac_sp F) AS.ARM_STACK_A
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m' (AS.V_A F) AS.A_V_SIZE /\ glob_shzA m'
    /\ (forall A0 cs, rw_cells psegs m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2^47 -> rw_cells psegs m' A0 cs)
    /\ AS.presFA AI F (AS.winVA F) m m'
    /\ ZA.zpresA AI (MI.LBa F LA LBL) sp (AS.V_A F) m m'.

  (** the post (A_sitesA.v l.168); zgrowA_c c A t (l.78) is written out as set_arena c A (mv_live c + t) *)
  Definition zallocA_siteA_post (F : AS.actxA) (d : DS) (s : MA.PStateA) (c : VC.vmc) (LA LBL : list ablk3) (m : mem)
      (sp n : Z) (errv : word) (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word)
      (fc : bv 32) (x1 : word)
      : bool * DS -> MA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MState.MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR (MState.ret_pc x1) fc None m' (PropExec.seg_rom psegs)
      /\ zsite_commonA F s s' d LA LBL sp m m' errv
      /\ AS.vhull_okA RNG' m' (AS.V_A F)
      /\ match r with
         | (false, d') => d' = d /\ a0 = Z_to_bv 64 0 /\ VC.VAT psegs m' (AS.V_A F) c
                          /\ VR.arena_chain psegs m' (VC.mv_arena c) (DSt.d_arena d) LA /\ AS.scratch_okA m' d LA
                          /\ AHEAPa (AS.ac_L F) RNG' (MA.psa_m s') (MI.LBa F LA LBL) m' /\ librep m' d (AS.pws c) LA LBL
         | (true, d') => exists (p : aptrA) (A : Z),
             d' = ZA.zgrantA d p (16 + n) /\ a0 = Z_to_bv 64 (A + 16)
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A (16 + n) /\ DSt.d_live d + (16 + n) <= 4194304
             /\ VC.VAT psegs m' (AS.V_A F) (VC.set_arena c A (VC.mv_live c + (16 + n)))
             /\ VR.vm_rel hp (AS.ac_pay F) (AS.ac_cfg F) d' (VC.set_arena c A (VC.mv_live c + (16 + n))) /\ VR.vm_wf d'
             /\ VR.arena_chain psegs m' A (DSt.d_arena d') ((p, A, 16 + n) :: LA) /\ AS.scratch_okA m' d' ((p, A, 16 + n) :: LA)
             /\ AHEAPa (AS.ac_L F) RNG' (MA.psa_m s') (MI.LBa F ((p, A, 16 + n) :: LA) LBL) m'
             /\ librep m' d (AS.pws c) LA LBL
             /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' A (16 + n)
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (16 + n + 7))
         end.

  (** THE SITE (A_sitesAW.v l.102), its Section hypotheses l.60-90 as premises *)
  Definition zalloc_siteA_r2_stmt : Prop :=
    (* MSETF (l.73) *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF ->
    (* LR_FRAMEc (l.76) *)
    (forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (AS.in_ablk3 LBL a \/ AS.in_ablk3 (MI.lib_arenaA LA) a \/ (AS.A_DSLC_LO <= a < AS.A_DSLC_HI)
          \/ (exists a', (AS.in_ablk3 LBL a' \/ AS.in_ablk3 (MI.lib_arenaA LA) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      MI.arena_blocks_ofA d LA -> librep m' d ps LA LBL) ->
    (* LR_ARENA (l.82) *)
    (forall m d ps LA LBL b p A n, DSt.d_arena d = (p, n) :: DSt.d_arena b -> DSt.d_h d = DSt.d_h b -> DSt.d_t d = DSt.d_t b ->
      DSt.d_blocks d = DSt.d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL) ->
    (* GS_ACI (l.85) *)
    (forall m m', glob_shzA m ->
      (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
         m' (Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
         /\ (wview psegs m (Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None ->
             wview psegs m' (Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
      glob_shzA m') ->
    (* ACI_DSLC .. ACI_BUF (l.90-96) *)
    (exists iv, In iv CI /\ fst iv <= AS.A_DSLC_LO /\ AS.A_DSLC_HI <= snd iv) ->
    (exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A + 4 <= snd iv) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA ->
    (exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL + 8 <= snd iv) ->
    (exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv) ->
    (exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv) ->
    (* the lemma (l.102) *)
    forall F RNG (d : DS) s m c LA LBL errv (sp n : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AS.actx_siteA F -> AS.fpA F RNG ->
    MI.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (AS.ac_L F) RESV ->
    stk psegs m (AS.ac_lo F) sp -> AS.ac_lo F + ZA.ZALLOC_STACK_A <= sp ->
    sp <= AS.ac_sp F -> sp mod 16 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m sp ZA.ZALLOC_STACK_A ->
    0 <= n <= 65536 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (MA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz (Z.to_N n) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG'
         /\ zallocA_siteA_post F d s c LA LBL m sp n errv x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1 r s' RNG' ms')
      (MState.MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) x5 x6 x7 x8 x9
                      (Z_to_bv 64 (AS.V_A F)) (Z_to_bv 64 n) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 ZA.A_DSL_ZALLOC) fc None m (PropExec.seg_rom psegs)).
End ZallocSiteA.
