(*                      (                                 ;            's YES       ;         R3,    ,     ,    ,    ): AU SITE
   new_stream_siteA_r2, the AU twin of                             , for AU_A14 (and AU_A03, want_def / want_inf). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.new_stream_siteA_r2. STATEMENT ONLY; proof route = the AU ports of the
   11-15 kits Sp/A_newstreamSA + A_newstreamF (            hands them to               ).
   11-15 source (the ASan+UBSan build, replay-free copy                                                        ):
   A_newstreamSA.v l.133-148 (Lemma new_stream_siteA) with its Section hypotheses l.75-100 (zalloc_siteA's MSETF, LR_FRAMEc,
   LR_ARENA, GS_ACI, ACI_DSLC, ACI_ERRNO, ACI_GOTSTD, ACI_STDC, ACI_AUXV, ACI_FILE, ACI_BUF, then LR_FAR) as premises in that
   order, its post l.103-129 (newstreamA_siteA_post) and cells l.58-63 (ns_streamA) here. Carried to the r2 ASan+UBSan pin
   82286177 in the form of            's AU                          (placed in      ): its zsite_commonA is used, not copied;
   A_sitesA.zgrowA_c is written out (VC.set_arena c A (VC.mv_live c + (16 + 112))) as there; A_newstreamF.NEW_STREAM_STACK_A
   (= 16 + A_zallocA.ZALLOC_STACK_A) and A_NEW_STREAMF (= the function's entry) are written out (16 + ZA.ZALLOC_STACK_A,
   AddrAU.f_new_stream) so this site names no unported kit; the kit ports may take ns_streamA / newstreamA_siteA_post from here
   (     one copy). Nothing stronger.
   r2 AU code (symbol + offset; my au/dis/new_stream.dis): new_stream+0x0 add sp,sp,-16 (the 16 of NEW_STREAM_STACK_A, as 11-15);
   the shadow base from the .got (+0xc .. +0x14); dsl_zalloc(a0 = V, a1 = 112) at +0x1c (ra +0x20); NULL -> return 0; the
   UBSan alignment test of s and the ASan shadow tests of s+64 / s+72 / s+80 (slow paths past +0x9c); lbu fa_ready
   (AddrAU.d_fa_ready) at +0x44; zalloc / zfree := fa_ready ? the hook : 0 by neg / and; sd at s+64, s+72, sd zero at s+80.
   r2 AU callers: arm 14 at target_run+0x28f8 (ra +0x28fc; sp = ac_sp F, a0 = V), arm 3, want_def / want_inf in their frames.
   Use: [Hypothesis new_stream_siteA_r2 : new_stream_siteA_r2_stmt RESV librep hp AI glob_shzA.] in a Section with
   Context {rc : runConstT}. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require zalloc_siteA_r2.   (* zsite_commonA (           , placed) *)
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
Module ZS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zalloc_siteA_r2.

(** the fresh z_stream new_stream leaves at its block's payload (A_newstreamSA.v l.58: zero bytes, the two hooks, opaque 0,
    zero bytes), with the AU hook names *)
Definition ns_streamA : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64);
   C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fa_zalloc_hook);
   C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fa_zfree_hook);
   C8 (Z_to_bv 64 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].

Section NewStreamSiteA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

  (** the post (A_newstreamSA.v l.103): zalloc_siteA_r2's zallocA_siteA_post at n = 112, but for the payload's cells *)
  Definition newstreamA_siteA_post (F : AS.actxA) (d : DS) (s : MA.PStateA) (c : VC.vmc) (LA LBL : list ablk3) (m : mem)
      (sp : Z) (errv : word) (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word)
      (fc : bv 32) (x1 : word)
      : bool * DS -> MA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MState.MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR (MState.ret_pc x1) fc None m' (PropExec.seg_rom psegs)
      /\ ZS.zsite_commonA AI glob_shzA F s s' d LA LBL sp m m' errv
      /\ AS.vhull_okA RNG' m' (AS.V_A F)
      /\ match r with
         | (false, d') => d' = d /\ a0 = Z_to_bv 64 0 /\ VC.VAT psegs m' (AS.V_A F) c
                          /\ VR.arena_chain psegs m' (VC.mv_arena c) (DSt.d_arena d) LA /\ AS.scratch_okA m' d LA
                          /\ AHEAPa (AS.ac_L F) RNG' (MA.psa_m s') (MI.LBa F LA LBL) m' /\ librep m' d (AS.pws c) LA LBL
         | (true, d') => exists (p : aptrA) (A : Z),
             d' = ZA.zgrantA d p (16 + 112) /\ a0 = Z_to_bv 64 (A + 16)
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A (16 + 112) /\ DSt.d_live d + (16 + 112) <= 4194304
             /\ VC.VAT psegs m' (AS.V_A F) (VC.set_arena c A (VC.mv_live c + (16 + 112)))
             /\ VR.vm_rel hp (AS.ac_pay F) (AS.ac_cfg F) d' (VC.set_arena c A (VC.mv_live c + (16 + 112))) /\ VR.vm_wf d'
             /\ VR.arena_chain psegs m' A (DSt.d_arena d') ((p, A, 16 + 112) :: LA) /\ AS.scratch_okA m' d' ((p, A, 16 + 112) :: LA)
             /\ AHEAPa (AS.ac_L F) RNG' (MA.psa_m s') (MI.LBa F ((p, A, 16 + 112) :: LA) LBL) m'
             /\ librep m' d (AS.pws c) LA LBL
             /\ rw_cells psegs m' (A + 16) ns_streamA
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' A (16 + 112)
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (16 + 112 + 7))
         end.

  (** THE SITE (A_newstreamSA.v l.133), its Section hypotheses l.75-100 as premises *)
  Definition new_stream_siteA_r2_stmt : Prop :=
    (* MSETF (l.75) *)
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
    (* GS_ACI (l.84) *)
    (forall m m', glob_shzA m ->
      (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
         m' (Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
         /\ (wview psegs m (Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None ->
             wview psegs m' (Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
      glob_shzA m') ->
    (* ACI_DSLC .. ACI_BUF (l.89-95) *)
    (exists iv, In iv CI /\ fst iv <= AS.A_DSLC_LO /\ AS.A_DSLC_HI <= snd iv) ->
    (exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A + 4 <= snd iv) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA ->
    (exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL + 8 <= snd iv) ->
    (exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv) ->
    (exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv) ->
    (* LR_FAR (l.98): the hooks' arming byte is 1 under the library representation (LibRepA.lib_lawsA's ll_fa_readyA) *)
    (forall m d ps LA LBL, librep m d ps LA LBL ->
      rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready [C1 (Z_to_bv 8 1)]) ->
    (* the lemma (l.133): zalloc_siteA at new_stream's entry (a0 = V; a1 is not read), its stack being new_stream's
       (16 + ZALLOC_STACK_A: the 11-15 A_newstreamF.NEW_STREAM_STACK_A) *)
    forall F RNG (d : DS) s m c LA LBL errv (sp : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AS.actx_siteA F -> AS.fpA F RNG ->
    MI.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (AS.ac_L F) RESV ->
    stk psegs m (AS.ac_lo F) sp -> AS.ac_lo F + (16 + ZA.ZALLOC_STACK_A) <= sp ->
    sp <= AS.ac_sp F -> sp mod 16 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m sp (16 + ZA.ZALLOC_STACK_A) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (MA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz (Z.to_N 112) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG'
         /\ newstreamA_siteA_post F d s c LA LBL m sp errv x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1 r s' RNG' ms')
      (MState.MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) x5 x6 x7 x8 x9
                      (Z_to_bv 64 (AS.V_A F)) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_new_stream) fc None m (PropExec.seg_rom psegs)).
End NewStreamSiteA.
