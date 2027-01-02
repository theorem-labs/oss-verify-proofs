(*        (                ),            (G2, the ASan ORIGINAL image; arm 18 [inf_header], MINE). UNREAD. Nothing
   is called proved. DRAFT r2 = r1 a6632f29 + each continuation's granted case gains [n <> 0] (the tail asks it; a statement of MINE, made stronger). r1: (r0 f897f131 + buf18_yesA in place of three in-line replaces that could not infer dsl_zalloc's implicit parameters).
   Orig/DUA/Sp/A18_bfA.v: ARM 18's THREE BUFFERS AT       's PHASE INVARIANT (A8_axA.ax8A, sp = s1, the frame = the
   contract's 704 bytes): each is the model's `if n = 0 then ret false else dsl_zalloc n`:
   - [ebuf18A]: + 0x3f44 (A18_M1) -> + 0x55f8 (A18_M2): em = the first value % 257 ; em = 0 or over the live cap:
     no buffer (a4 = 0) ; else the frame's words 160 / 224 := t0 / a7 (the third value's bytes, parked over the
     calls), the grant (A18_zxA.zx18e_siteA), a4 = the buffer.
   - [nbuf18A]: A18_M2 -> + 0x56d4 (A18_M3): the frame's word 240 := a4 (the extra pointer) ; nm = the second
     value % 129 ; no buffer (a6 = 0), or the words 160 / 224 again, the grant (zx18n_siteA), a6 = the buffer.
   - [cbuf18A]: A18_M3 -> + 0x57a0 (A18_FILL): the frame's word 224 := a6 (the name pointer) ; cm = the third
     value % 129 ; no buffer (s4 = 0), or the grant (zx18c_siteA), s4 = the buffer.
   THE PATTERN:       's Orig/DUA/Sp/A8_b2A.ext8A (cited for ax8_zpreA, zalloc_refused8A, trrec8_keepA, aframe_fsv8):
   a frame store = the segment lemma + AFrameWA's frame lemma + A8_axA.ax8A_wrW ; a grant = A_zinlA's entry from the
   invariant, my site lemma,       's A_inlzaA.za_grant_close. Every continuation gets: the footprint step, the
   invariant, the frame's words it later reads, `nkeepA pre m m'` (the arm's blocks so far are kept), and the
   buffer: granted (the block the newest of the arm's, its payload zero) or not (the pointer 0).
   LOCAL (code-free, small): buf18_noA (the model when no buffer is granted), buf18_yesA (the model's test when one is asked for).
   WHAT CAME FROM "THE REFUSAL ENDED THE RUN": nothing here (the links' shadow checks are in A18_segA / A18_zxA).
   No watched word. *)
(*                     (row A_A18; r2 ASan pin         ): the e12 base (           relabel/e12 A18_bfA) moved onto
           's r2 walk Tr2/Sp/A18_segA (        ), r2 A18_zxA (        ) and          's r2 A8_b1A / A8_b2A. r2's arm
   parks FOUR words over each call (the frame's words 160 / 168 / 176 / 248 = a6 / t0 / a4 / a7 for the extra buffer),
   keeps em in a4 and the buffer pointer in s3, and reads &V.arena at the frame word 496; the op index sits in the scratch
   word 424, which the continuations keep (ax_424; 11-15: ax_496). [ebuf18A] first; nbuf18A / cbuf18A follow. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA ZtLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A8_tailA A8_axA ASegKitA ArmReadA AFrameWA ASpPres AFpZoneA A38_kitA A_zinlA A8_b1A A8_b2A A18_segA A18_zxA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inlrdV A_inlrdS A_inlrdA A_inlrdPA A_inlzaA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation fpk_refl := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_refl.
Local Notation fpk_of_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation im_mono := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
Local Notation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
Local Notation zgrantA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA.
Local Notation zinl_preA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA.
Local Notation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.
Local Notation MDZ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj).
Local Notation zeros n := [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].

Section Arm18BfA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.
  #[local] Abbreviation LR_ARENA := A8_tailA.lr_arena_full.
  #[local] Abbreviation AX8 := (A8_axA.ax8A LIB hp AI glob_shzA).
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.

  (** the model when no buffer is granted: the cap is 0, or the live cap refuses *)
  Lemma buf18_noA : forall (RNG : footprint) (n : N) (d : DS) (s : PStateA) {B} (k : bool -> MDZ B)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    (Z.of_N n = 0 \/ 4194304 < d_live d + (Z.of_N n + 16)) -> Z.of_N n <= 65536 -> 0 <= d_live d ->
    implMDA RNG (k false d) s Q ms ->
    implMDA RNG (bindD (if (n =? 0)%N then DslPrimD.ret false
                        else DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz n) k d) s Q ms.
  Proof.
    intros RNG n d s B k Q ms CASE NR L0 H.
    destruct (N.eqb_spec n 0) as [E0|EN0].
    - apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 : DS => (false, d0))); [intros st0; reflexivity| exact H].
    - destruct CASE as [Z0|CAPX]; [exfalso; lia|].
      apply A_hsiteA.implMDA_bindD_cps.
      replace n with (Z.to_N (Z.of_N n)) by apply N2Z.id.
      eapply (A8_b2A.zalloc_refused8A RESV); [lia| lia| exact L0|].
      exact H.
  Qed.

  (** the model's test when a buffer is asked for: the dsl_zalloc, its size as Z.to_N of a Z *)
  Lemma buf18_yesA : forall (n : N) (d : DS) {B} (k : bool -> MDZ B), Z.of_N n <> 0 ->
    bindD (if (n =? 0)%N then DslPrimD.ret false else DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz n) k d
    = bindD (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N (Z.of_N n))) k d.
  Proof.
    intros n d B k H. destruct (N.eqb_spec n 0) as [E|E]; [exfalso; lia|]. rewrite N2Z.id. reflexivity.
  Qed.
  (** THE EXTRA BUFFER (r2: em in a4; the four values the calls clobber parked in the frame's words 160 / 168 / 176 / 248
      = a6 / t0 / a4 / a7; the buffer pointer in s3) *)
  Lemma ebuf18A : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (pre : list ablk3) (errv : word) (em : N) (lo1 hi1 lo2 lo3 hi3 : Z)
      {B} (k : bool -> MDZ B)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (y1 s0 x6 x7 x10 x12 x14 x15 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c pre errv ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> cells_size fsv = 104%nat ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    0 <= K -> (4 <= length LA2)%nat -> 0 < zlength (d_prog d0) ->
    trrec_okA (ac_L F) m0 (ac_s1 F) (bv_unsigned s0) -> ac_sp F <= bv_unsigned s0 ->
    rw_cells psegs m0 (ac_s1 F + 600) fsv ->
    0 <= lo1 < 256 -> 0 <= hi1 < 256 -> Z.of_N em = (hi1 * 256 + lo1) mod 257 ->
    (forall (eok : bool) (ep : Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (m' : mem) (c' : vmc)
            (pre' : list ablk3) (X' : ascrA)
            (z1 z6 z7 z10 z11 z12 z13 z15 z18 z28 z29 z30 z31 : word),
       fpk (ac_L F) RNG RNG' ->
       AX8 F RNG' m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X' hv sn st h2 fsv) K d' s' m' c' pre' errv ->
       ax_424 X' = ax_424 X -> nkeepA pre m m' ->
       (if eok then exists (pe : aptrA) (Ae : Z), pre' = (pe, Ae, 16 + Z.of_N em) :: pre /\ ep = Ae + 16
                      /\ rw_cells psegs m' (Ae + 16) (zeros (Z.of_N em)) /\ em <> 0%N
        else pre' = pre /\ ep = 0) ->
       implMDA RNG' (k eok d') s' Q
         (MS (mkR z1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) (wz (hi3 * 256)) z6 z7 s0 (wz (ac_s1 F))
                  z10 z11 z12 z13 (wz (Z.of_N em)) z15 (wz lo2) (wz lo3) z18 (wz ep) x20 x21 (wz SHB) x23 x24 x25
                  (wz (V_A F)) x27 z28 z29 z30 z31)
             FR (wz A18_segA.A18_M2) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD (if (em =? 0)%N then DslPrimD.ret false
                        else DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz em) k d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) (wz (hi3 * 256)) x6 x7 s0 (wz (ac_s1 F))
               x10 (wz lo1) x12 (wz (hi1 * 256)) x14 x15 (wz lo2) (wz lo3) x18 x19 x20 x21 (wz SHB) x23 x24 x25
               (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A18_segA.A18_M1) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps T X hv sn st h2 fsv K d s m c pre errv em lo1 hi1 lo2 lo3 hi3 B k Q FR fc
           y1 s0 x6 x7 x10 x12 x14 x15 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31
           AX AOK ESP FP FSV RSV K0 L4 NP TR0 S0B FSV0 L1R H1R EEM KK.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    unfold ARM_STACK_A in S1R.   (* r2's layout38A states the frame's floor through ARM_STACK_A *)
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RVV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (S32 : 2 ^ 32 <= ac_s1 F) by (clear - S1R AL; lia).
    assert (S47 : ac_s1 F + 704 <= 2 ^ 47) by (clear - S1R; lia).
    assert (S0' : 0 <= ac_s1 F) by (clear - S1R; lia).
    assert (VFR : V_A F + VSIZE <= ac_s1 F \/ ac_s1 F + 704 <= V_A F) by (left; clear - VLO S1R; lia).
    pose proof FP as (_ & _ & FIMG & _).
    pose proof AX as (MO & FRM & _ & _ & PR0 & _ & _ & _ & _ & MF & _).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (AF : aframeA F T X hv sn st h2 fsv m) by exact FRM.
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d s m c _ LBL errv AOKs FP MO
                ltac:(rewrite (mfa_prog _ _ _ MF); exact NP))
      as (V & _ & MI & _ & _ & _ & RV & _ & FV & _ & _ & _ & _).
    assert (PRE0 : zinl_preA AI (ac_L F) RNG (ac_s1 F) (V_A F) 0 (ac_lo F) c d s (LBa F (pre ++ LA2) LBL) m)
      by (eapply A8_b2A.ax8_zpreA; [exact AX| exact AOK| exact ESP| exact FP| lia]).
    pose proof PRE0 as (_ & _ & _ & LIVE & LV & _).
    assert (EMR : 0 <= Z.of_N em < 257) by (rewrite EEM; apply Z.mod_pos_bound; lia).
    pose proof (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 20%nat ltac:(lia) AF) as C160.
    pose proof (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 21%nat ltac:(lia) AF) as C168.
    pose proof (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 22%nat ltac:(lia) AF) as C176.
    pose proof (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 31%nat ltac:(lia) AF) as C248.
    apply im_prefix.
    eapply (A18_segA.a18A_m1 FR fc (ac_s1 F) (V_A F) _ RNG m c lo1 hi1);
      [ exact L1R | exact H1R | clear - LV; lia | exact V | exact MI | exact RV | exact FV | exact FIMG | | ].
    - (* ---- no buffer: s3 = 0 ---- *)
      intros CASE q10 q11 q12 q18. rewrite <- EEM in CASE |- *.
      apply evt_done.
      apply buf18_noA;
        [ destruct CASE as [Z0|CX];
          [left; exact Z0| right; rewrite <- LIVE; unfold A18_segA.A18_LIVE in CX; clear - CX; lia]
        | clear - EMR; lia | rewrite <- LIVE; clear - LV; lia | ].
      eapply (KK false 0 d s RNG m c pre X);
        [ apply fpk_refl | exact AX | reflexivity | apply nkeep_reflA | split; reflexivity ].
    - (* ---- the frame's words 160 / 168 / 176 / 248, the grant ---- *)
      intros EN LE q10 q11 q12. rewrite <- EEM in EN, LE |- *.
      replace (Z.of_N em + 16) with (16 + Z.of_N em) by lia.
      eapply (A18_segA.a18A_epre FR fc (ac_s1 F) (V_A F) _ RNG m (wz (ax_160 X)) (wz (ax_168 X)) (wz (ax_176 X))
                (wz (ax_248 X)));
        [ exact C160 | exact C168 | exact C176 | exact C248 | exact MI | exact S0' | exact S47
        | apply RSo; lia | apply RSo; lia | apply RSo; lia | apply RSo; lia | ].
      intros m5 C160' C168' C176' C248' MI5 MU5 WM5.
      set (X5 := AFrameWA.ascr_set248 (AFrameWA.ascr_set176 (AFrameWA.ascr_set168 (AFrameWA.ascr_set160 X lo2) (hi3 * 256))
                   (Z.of_N em)) lo3).
      assert (AF5 : aframeA F T X5 hv sn st h2 fsv m5).
      { apply (AFrameWA.aframe_setsA F T X X5 hv sn st h2 fsv
                 [(ac_s1 F + 160, ac_s1 F + 184); (ac_s1 F + 248, ac_s1 F + 256)] m m5
                 [(20%nat, lo2); (21%nat, hi3 * 256); (22%nat, Z.of_N em); (31%nat, lo3)] FSV AF MU5 WM5).
        - cbn [map fst]. repeat (apply List.NoDup_cons; [cbn [In]; lia|]). apply List.NoDup_nil.
        - apply List.Forall_cons; [cbv beta; split; [cbn [fst]; lia| exact C160']|].
          apply List.Forall_cons; [cbv beta; split; [cbn [fst]; lia| exact C168']|].
          apply List.Forall_cons; [cbv beta; split; [cbn [fst]; lia| exact C176']|].
          apply List.Forall_cons; [cbv beta; split; [cbn [fst]; lia| exact C248']| apply List.Forall_nil].
        - intros i Hi NI. cbn [map fst In] in NI. cbn [disjoint_from]. repeat split; try exact I; lia.
        - cbn [disjoint_from]. repeat split; try exact I; lia.
        - reflexivity. }
      pose proof (A8_axA.ax8A_wrW LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                    F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ (aframe_cells (ac_fr F) T X5 hv sn st h2 fsv)
                    K d s m m5 c _ errv [(ac_s1 F + 160, ac_s1 F + 184); (ac_s1 F + 248, ac_s1 F + 256)] []
                    AX AOKs L4 MU5 WM5 MI5
                    ltac:(constructor; [left; cbn [fst snd]; clear - ESPn; lia
                                       | constructor; [left; cbn [fst snd]; clear - ESPn; lia| constructor]])
                    ltac:(intros iv [])
                    AF5 eq_refl) as AX5.
      assert (NK5 : nkeepA pre m m5).
      { eapply A8_axA.nkeep_rdA; [exact AOKs| exact HP| exact MU5| exact WM5|].
        repeat apply Forall_cons; try apply Forall_nil; right; cbn [fst snd]; clear - S1R; lia. }
      assert (PRE5 : zinl_preA AI (ac_L F) RNG (ac_s1 F) (V_A F) (Z.of_N em) (ac_lo F) c d s (LBa F (pre ++ LA2) LBL) m5)
        by (eapply A8_b2A.ax8_zpreA; [exact AX5| exact AOK| exact ESP| exact FP| clear - EMR; lia]).
      pose proof AX5 as (_ & _ & _ & _ & PR05 & _).
      destruct (A8_b2A.aframe_fsv8 F T X5 hv sn st h2 fsv m5 AF5) as (FSV5 & _).
      pose proof (AFrameWA.aframe_wordA F T X5 hv sn st h2 fsv m5 62%nat ltac:(lia) AF5) as C496e.
      pose proof (AFrameWA.aframe_wordA F T X5 hv sn st h2 fsv m5 20%nat ltac:(lia) AF5) as C160e.
      pose proof (AFrameWA.aframe_wordA F T X5 hv sn st h2 fsv m5 21%nat ltac:(lia) AF5) as C168e.
      pose proof (AFrameWA.aframe_wordA F T X5 hv sn st h2 fsv m5 22%nat ltac:(lia) AF5) as C176e.
      pose proof (AFrameWA.aframe_wordA F T X5 hv sn st h2 fsv m5 31%nat ltac:(lia) AF5) as C248e.
      assert (TR5 : trrec_okA (ac_L F) m5 (ac_s1 F) (bv_unsigned s0))
        by (eapply A8_b2A.trrec8_keepA;
            [exact AOK| exact ESP| exact FSV| clear - TOP47; lia| exact TR0| exact S0B| exact FSV0| exact FSV5| exact PR05]).
      apply evt_done.
      rewrite (buf18_yesA em d k EN).
      apply A_hsiteA.implMDA_bindD_cps.
      eapply im_mono.
      { eapply (A18_zxA.zx18e_siteA AI MSETF RESV (ac_L F) RNG (ac_s1 F) (V_A F) (ac_lo F) (Z.of_N em) c d s
                  (LBa F (pre ++ LA2) LBL) m5 FR fc (wz lo2) (wz (hi3 * 256)) (wz (Z.of_N em)) (wz lo3));
          [ exact PRE5 | exact S0' | exact S47 | clear - TOP ESPn; lia | exact VFR
          | unfold A18_segA.A18_LIVE in LE; clear - LE; lia
          | exact C496e | exact C160e | exact C168e | exact C176e | exact C248e | exact TR5
          | destruct (bv_unsigned s0 + 16 <? al_top (ac_L F));
            (apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]])
          | exact RSV ]. }
      cbv beta. intros [ok dz] sz RNGz msz PO.
      unfold A18_zxA.zx18e_postA in PO.
      destruct PO as (FPLEz & pe & Ae & m6 & raz & t1z & t2z & a0z & a1z & a2z & a3z & a5z & t3z & t4z & t5z & t6z
                      & EQ & RAW & ->).
      injection EQ as -> ->. cbn [fst snd].
      assert (FPKz : fpk (ac_L F) RNG RNGz) by (apply fpk_of_le; exact FPLEz).
      destruct (A_inlzaA.za_grant_close LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF ACI_DSLC
                  ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP ACI_BUFH ACI_RSEG
                  (winVA F) F RNG RNGz m0 d0 d2 LA2 LBL ps (ac_s1 F) (ac_s1 F) _ K d s sz m5 m6 c _ errv (Z.of_N em) pe Ae
                  (fun a H => H) AX5 AOKs K0 ltac:(clear - EMR; lia) ltac:(clear - S1R; lia) ltac:(lia) FPLEz RAW)
        as (AX6 & KS6 & ZB6 & BR6).
      eapply (KK true (Ae + 16) _ sz RNGz m6 _ ((pe, Ae, 16 + Z.of_N em) :: pre) X5);
        [ exact FPKz | exact AX6 | reflexivity
        | eapply nkeep_transA; [exact NK5| exact (proj1 KS6)]
        | exists pe, Ae; split; [reflexivity|]; split; [reflexivity|]; split; [exact ZB6| intros E0; apply EN; rewrite E0; reflexivity] ].
  Qed.

  (** THE NAME BUFFER (r2: a18A_m2 parks the extra pointer [ep] (s3) in the frame's word 176 on both paths and loads the
      % 129 multiplier into s6; the name buffer's parked words are 160 / 168 / 248 = nm / t0 / a7; s8 carries em over
      the calls, so the continuation's s8 is any word) *)
  Lemma nbuf18A : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (pre : list ablk3) (errv : word) (nm : N) (lo2 hi2 lo3 hi3 ep em : Z)
      {B} (k : bool -> MDZ B)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (y1 s0 x6 x7 x10 x11 x12 x13 x15 x18 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c pre errv ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> cells_size fsv = 104%nat ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    0 <= K -> (4 <= length LA2)%nat -> 0 < zlength (d_prog d0) ->
    trrec_okA (ac_L F) m0 (ac_s1 F) (bv_unsigned s0) -> ac_sp F <= bv_unsigned s0 ->
    rw_cells psegs m0 (ac_s1 F + 600) fsv ->
    0 <= lo2 < 256 -> 0 <= hi2 < 256 -> Z.of_N nm = (hi2 * 256 + lo2) mod 129 ->
    (forall (nok : bool) (np : Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (m' : mem) (c' : vmc)
            (pre' : list ablk3) (X' : ascrA)
            (z1 z6 z7 z10 z11 z12 z13 z18 z24 z28 z29 z30 z31 : word),
       fpk (ac_L F) RNG RNG' ->
       AX8 F RNG' m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X' hv sn st h2 fsv) K d' s' m' c' pre' errv ->
       ax_424 X' = ax_424 X -> ax_176 X' = ep -> nkeepA pre m m' ->
       (if nok then exists (pn : aptrA) (An : Z), pre' = (pn, An, 16 + Z.of_N nm) :: pre /\ np = An + 16
                      /\ rw_cells psegs m' (An + 16) (zeros (Z.of_N nm)) /\ nm <> 0%N
        else pre' = pre /\ np = 0) ->
       implMDA RNG' (k nok d') s' Q
         (MS (mkR z1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) (wz (hi3 * 256)) z6 z7 s0 (wz (ac_s1 F))
                  z10 z11 z12 z13 (wz em) (wz (Z.of_N nm)) (wz np) (wz lo3) z18 (wz ep) x20 x21
                  (wz A18_segA.A18_C129) x23 z24 x25 (wz (V_A F)) x27 z28 z29 z30 z31)
             FR (wz A18_segA.A18_M3) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD (if (nm =? 0)%N then DslPrimD.ret false
                        else DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz nm) k d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) (wz (hi3 * 256)) x6 x7 s0 (wz (ac_s1 F))
               x10 x11 x12 x13 (wz em) x15 (wz lo2) (wz lo3) x18 (wz ep) x20 x21 x22 x23 (wz (hi2 * 256)) x25
               (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A18_segA.A18_M2) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps T X hv sn st h2 fsv K d s m c pre errv nm lo2 hi2 lo3 hi3 ep em B k Q FR fc
           y1 s0 x6 x7 x10 x11 x12 x13 x15 x18 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31
           AX AOK ESP FP FSV RSV K0 L4 NP TR0 S0B FSV0 L2R H2R ENM KK.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    unfold ARM_STACK_A in S1R.
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RVV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (S32 : 2 ^ 32 <= ac_s1 F) by (clear - S1R AL; lia).
    assert (S47 : ac_s1 F + 704 <= 2 ^ 47) by (clear - S1R; lia).
    assert (S0' : 0 <= ac_s1 F) by (clear - S1R; lia).
    assert (VFR : V_A F + VSIZE <= ac_s1 F \/ ac_s1 F + 704 <= V_A F) by (left; clear - VLO S1R; lia).
    pose proof FP as (_ & _ & FIMG & _).
    pose proof AX as (MO & FRM & _ & _ & PR0 & _ & _ & _ & _ & MF & _).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (AF : aframeA F T X hv sn st h2 fsv m) by exact FRM.
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d s m c _ LBL errv AOKs FP MO
                ltac:(rewrite (mfa_prog _ _ _ MF); exact NP))
      as (V & _ & MI & _ & _ & _ & RV & _ & FV & _ & _ & _ & _).
    assert (PRE0 : zinl_preA AI (ac_L F) RNG (ac_s1 F) (V_A F) 0 (ac_lo F) c d s (LBa F (pre ++ LA2) LBL) m)
      by (eapply A8_b2A.ax8_zpreA; [exact AX| exact AOK| exact ESP| exact FP| lia]).
    pose proof PRE0 as (_ & _ & _ & LIVE & LV & _).
    assert (NMR : 0 <= Z.of_N nm < 129) by (rewrite ENM; apply Z.mod_pos_bound; lia).
    pose proof (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 22%nat ltac:(lia) AF) as C176.
    set (X5 := AFrameWA.ascr_set176 X ep).
    (* the frame's word 176 := the extra pointer, on both paths *)
    assert (STEP : forall m5 : mem, munch [(ac_s1 F + 176, ac_s1 F + 184)] m m5 -> wmono psegs m m5 ->
                   mem_inv psegs m5 -> rw_cells psegs m5 (ac_s1 F + 176) [C8 (wz ep)] ->
                   aframeA F T X5 hv sn st h2 fsv m5
                   /\ AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X5 hv sn st h2 fsv) K d s m5 c
                        pre errv
                   /\ nkeepA pre m m5).
    { intros m5 MU5 WM5 MI5 C176'.
      assert (AF5 : aframeA F T X5 hv sn st h2 fsv m5)
        by exact (AFrameWA.aframe_set176A F T X hv sn st h2 fsv m m5 ep AF MU5 WM5 C176').
      split; [exact AF5|]. split.
      - exact (A8_axA.ax8A_wrW LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ (aframe_cells (ac_fr F) T X5 hv sn st h2 fsv)
                 K d s m m5 c _ errv [(ac_s1 F + 176, ac_s1 F + 184)] [] AX AOKs L4 MU5 WM5 MI5
                 ltac:(constructor; [left; cbn [fst snd]; clear - ESPn; lia| constructor])
                 ltac:(intros iv [])
                 AF5 eq_refl).
      - eapply A8_axA.nkeep_rdA; [exact AOKs| exact HP| exact MU5| exact WM5|].
        repeat apply Forall_cons; try apply Forall_nil; right; cbn [fst snd]; clear - S1R; lia. }
    apply im_prefix.
    eapply (A18_segA.a18A_m2 FR fc (ac_s1 F) (V_A F) _ RNG m c lo2 hi2 (wz (ax_176 X)));
      [ exact L2R | exact H2R | clear - LV; lia | exact V | exact MI | exact RV | exact FV | exact FIMG | exact S32
      | exact S47 | exact VFR | exact C176 | apply RSo; lia | ].
    intros m5 C176' MI5 MU5 WM5.
    destruct (STEP m5 MU5 WM5 MI5 C176') as (AF5 & AX5 & NK5).
    split.
    - (* ---- no buffer: a6 = 0 ---- *)
      intros CASE q10 q11 q12 q18. rewrite <- ENM in CASE |- *.
      apply evt_done.
      apply buf18_noA;
        [ destruct CASE as [Z0|CX];
          [left; exact Z0| right; rewrite <- LIVE; unfold A18_segA.A18_LIVE in CX; clear - CX; lia]
        | clear - NMR; lia | rewrite <- LIVE; clear - LV; lia | ].
      eapply (KK false 0 d s RNG m5 c pre X5);
        [ apply fpk_refl | exact AX5 | reflexivity | reflexivity | exact NK5 | split; reflexivity ].
    - (* ---- the frame's words 160 / 168 / 248, the grant ---- *)
      intros EN LE q10 q11 q12. rewrite <- ENM in EN, LE |- *.
      replace (Z.of_N nm + 16) with (16 + Z.of_N nm) by lia.
      pose proof AX5 as (MO5 & _). pose proof MO5 as (_ & _ & _ & _ & _ & HP5 & _).
      pose proof (AFrameWA.aframe_wordA F T X5 hv sn st h2 fsv m5 20%nat ltac:(lia) AF5) as C160.
      pose proof (AFrameWA.aframe_wordA F T X5 hv sn st h2 fsv m5 21%nat ltac:(lia) AF5) as C168.
      pose proof (AFrameWA.aframe_wordA F T X5 hv sn st h2 fsv m5 31%nat ltac:(lia) AF5) as C248.
      eapply (A18_segA.a18A_npre FR fc (ac_s1 F) (V_A F) _ RNG m5 (wz (ax_160 X5)) (wz (ax_168 X5)) (wz (ax_248 X5)));
        [ exact C160 | exact C168 | exact C248 | exact MI5 | exact S0' | exact S47
        | apply RSo; lia | apply RSo; lia | apply RSo; lia | ].
      intros m6 C160' C168' C248' MI6 MU6 WM6.
      set (X6 := AFrameWA.ascr_set248 (AFrameWA.ascr_set168 (AFrameWA.ascr_set160 X5 (Z.of_N nm)) (hi3 * 256)) lo3).
      assert (AF6 : aframeA F T X6 hv sn st h2 fsv m6).
      { apply (AFrameWA.aframe_setsA F T X5 X6 hv sn st h2 fsv
                 [(ac_s1 F + 160, ac_s1 F + 176); (ac_s1 F + 248, ac_s1 F + 256)] m5 m6
                 [(20%nat, Z.of_N nm); (21%nat, hi3 * 256); (31%nat, lo3)] FSV AF5 MU6 WM6).
        - cbn [map fst]. repeat (apply List.NoDup_cons; [cbn [In]; lia|]). apply List.NoDup_nil.
        - apply List.Forall_cons; [cbv beta; split; [cbn [fst]; lia| exact C160']|].
          apply List.Forall_cons; [cbv beta; split; [cbn [fst]; lia| exact C168']|].
          apply List.Forall_cons; [cbv beta; split; [cbn [fst]; lia| exact C248']| apply List.Forall_nil].
        - intros i Hi NI. cbn [map fst In] in NI. cbn [disjoint_from]. repeat split; try exact I; lia.
        - cbn [disjoint_from]. repeat split; try exact I; lia.
        - reflexivity. }
      pose proof (A8_axA.ax8A_wrW LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                    F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ (aframe_cells (ac_fr F) T X6 hv sn st h2 fsv)
                    K d s m5 m6 c _ errv [(ac_s1 F + 160, ac_s1 F + 176); (ac_s1 F + 248, ac_s1 F + 256)] []
                    AX5 AOKs L4 MU6 WM6 MI6
                    ltac:(constructor; [left; cbn [fst snd]; clear - ESPn; lia
                                       | constructor; [left; cbn [fst snd]; clear - ESPn; lia| constructor]])
                    ltac:(intros iv [])
                    AF6 eq_refl) as AX6.
      assert (NK6 : nkeepA pre m5 m6).
      { eapply A8_axA.nkeep_rdA; [exact AOKs| exact HP5| exact MU6| exact WM6|].
        repeat apply Forall_cons; try apply Forall_nil; right; cbn [fst snd]; clear - S1R; lia. }
      assert (PRE6 : zinl_preA AI (ac_L F) RNG (ac_s1 F) (V_A F) (Z.of_N nm) (ac_lo F) c d s (LBa F (pre ++ LA2) LBL) m6)
        by (eapply A8_b2A.ax8_zpreA; [exact AX6| exact AOK| exact ESP| exact FP| clear - NMR; lia]).
      pose proof AX6 as (_ & _ & _ & _ & PR06 & _).
      destruct (A8_b2A.aframe_fsv8 F T X6 hv sn st h2 fsv m6 AF6) as (FSV6 & _).
      pose proof (AFrameWA.aframe_wordA F T X6 hv sn st h2 fsv m6 57%nat ltac:(lia) AF6) as C456e.
      pose proof (AFrameWA.aframe_wordA F T X6 hv sn st h2 fsv m6 62%nat ltac:(lia) AF6) as C496e.
      pose proof (AFrameWA.aframe_wordA F T X6 hv sn st h2 fsv m6 20%nat ltac:(lia) AF6) as C160e.
      pose proof (AFrameWA.aframe_wordA F T X6 hv sn st h2 fsv m6 21%nat ltac:(lia) AF6) as C168e.
      pose proof (AFrameWA.aframe_wordA F T X6 hv sn st h2 fsv m6 22%nat ltac:(lia) AF6) as C176e.
      pose proof (AFrameWA.aframe_wordA F T X6 hv sn st h2 fsv m6 31%nat ltac:(lia) AF6) as C248e.
      assert (TR6 : trrec_okA (ac_L F) m6 (ac_s1 F) (bv_unsigned s0))
        by (eapply A8_b2A.trrec8_keepA;
            [exact AOK| exact ESP| exact FSV| clear - TOP47; lia| exact TR0| exact S0B| exact FSV0| exact FSV6| exact PR06]).
      apply evt_done.
      rewrite (buf18_yesA nm d k EN).
      apply A_hsiteA.implMDA_bindD_cps.
      eapply im_mono.
      { eapply (A18_zxA.zx18n_siteA AI MSETF RESV (ac_L F) RNG (ac_s1 F) (V_A F) (ac_lo F) (Z.of_N nm) c d s
                  (LBa F (pre ++ LA2) LBL) m6 FR fc (wz (Z.of_N nm)) (wz (hi3 * 256)) (wz ep) (wz lo3));
          [ exact PRE6 | exact S0' | exact S47 | clear - TOP ESPn; lia | exact VFR
          | unfold A18_segA.A18_LIVE in LE; clear - LE; lia
          | exact C456e | exact C496e | exact C160e | exact C168e | exact C176e | exact C248e | exact TR6
          | destruct (bv_unsigned s0 + 16 <? al_top (ac_L F));
            (apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]])
          | exact RSV ]. }
      cbv beta. intros [ok dz] sz RNGz msz PO.
      unfold A18_zxA.zx18n_postA in PO.
      destruct PO as (FPLEz & pn & An & m7 & raz & t1z & t2z & a0z & a1z & a3z & t3z & t4z & t5z & t6z
                      & EQ & RAW & ->).
      injection EQ as -> ->. cbn [fst snd].
      assert (FPKz : fpk (ac_L F) RNG RNGz) by (apply fpk_of_le; exact FPLEz).
      destruct (A_inlzaA.za_grant_close LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF ACI_DSLC
                  ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP ACI_BUFH ACI_RSEG
                  (winVA F) F RNG RNGz m0 d0 d2 LA2 LBL ps (ac_s1 F) (ac_s1 F) _ K d s sz m6 m7 c _ errv (Z.of_N nm) pn An
                  (fun a H => H) AX6 AOKs K0 ltac:(clear - NMR; lia) ltac:(clear - S1R; lia) ltac:(lia) FPLEz RAW)
        as (AX7 & KS7 & ZB7 & BR7).
      eapply (KK true (An + 16) _ sz RNGz m7 _ ((pn, An, 16 + Z.of_N nm) :: pre) X6);
        [ exact FPKz | exact AX7 | reflexivity | reflexivity
        | eapply nkeep_transA; [exact NK5|]; eapply nkeep_transA; [exact NK6| exact (proj1 KS7)]
        | exists pn, An; split; [reflexivity|]; split; [reflexivity|]; split; [exact ZB7| intros E0; apply EN; rewrite E0; reflexivity] ].
  Qed.

  (** THE COMMENT BUFFER (r2: a18A_m3 parks the name pointer [np] (a6) in the frame's word 168 and the stream [sv] (s5) in
      the word 248 on both paths, puts cm in s8 and reloads the shadow base into s5; the comment buffer parks nm in the
      word 160 and keeps em in s6; [ep] = the extra pointer, in s3 and in the frame's word 176) *)
  Lemma cbuf18A : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (pre : list ablk3) (errv : word) (cm : N) (lo3 hi3 ep np em nm sv : Z)
      {B} (k : bool -> MDZ B)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (y1 s0 x6 x7 x10 x11 x12 x13 x18 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c pre errv ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> cells_size fsv = 104%nat ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    0 <= K -> (4 <= length LA2)%nat -> 0 < zlength (d_prog d0) ->
    trrec_okA (ac_L F) m0 (ac_s1 F) (bv_unsigned s0) -> ac_sp F <= bv_unsigned s0 ->
    rw_cells psegs m0 (ac_s1 F + 600) fsv ->
    0 <= lo3 < 256 -> 0 <= hi3 < 256 -> Z.of_N cm = (hi3 * 256 + lo3) mod 129 -> ax_176 X = ep ->
    (forall (cok : bool) (cp : Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (m' : mem) (c' : vmc)
            (pre' : list ablk3) (X' : ascrA)
            (z1 z5 z6 z7 z10 z11 z12 z13 z18 z22 z28 z29 z30 z31 : word),
       fpk (ac_L F) RNG RNG' ->
       AX8 F RNG' m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X' hv sn st h2 fsv) K d' s' m' c' pre' errv ->
       ax_424 X' = ax_424 X -> ax_176 X' = ep -> ax_168 X' = np -> ax_248 X' = sv -> nkeepA pre m m' ->
       (if cok then exists (pc : aptrA) (Ac : Z), pre' = (pc, Ac, 16 + Z.of_N cm) :: pre /\ cp = Ac + 16
                      /\ rw_cells psegs m' (Ac + 16) (zeros (Z.of_N cm)) /\ cm <> 0%N
        else pre' = pre /\ cp = 0) ->
       implMDA RNG' (k cok d') s' Q
         (MS (mkR z1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) z5 z6 z7 s0 (wz (ac_s1 F))
                  z10 z11 z12 z13 (wz em) (wz nm) (wz np) (wz cp) z18 (wz ep) x20 (wz SHB) z22 x23 (wz (Z.of_N cm)) x25
                  (wz (V_A F)) x27 z28 z29 z30 z31)
             FR (wz A18_segA.A18_FILL) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD (if (cm =? 0)%N then DslPrimD.ret false
                        else DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz cm) k d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) (wz (hi3 * 256)) x6 x7 s0 (wz (ac_s1 F))
               x10 x11 x12 x13 (wz em) (wz nm) (wz np) (wz lo3) x18 (wz ep) x20 (wz sv) (wz A18_segA.A18_C129) x23 x24
               x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A18_segA.A18_M3) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps T X hv sn st h2 fsv K d s m c pre errv cm lo3 hi3 ep np em nm sv B k Q FR fc
           y1 s0 x6 x7 x10 x11 x12 x13 x18 x20 x23 x24 x25 x27 x28 x29 x30 x31
           AX AOK ESP FP FSV RSV K0 L4 NP TR0 S0B FSV0 L3R H3R ECM E176 KK.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    unfold ARM_STACK_A in S1R.
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RVV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (S32 : 2 ^ 32 <= ac_s1 F) by (clear - S1R AL; lia).
    assert (S47 : ac_s1 F + 704 <= 2 ^ 47) by (clear - S1R; lia).
    assert (S0' : 0 <= ac_s1 F) by (clear - S1R; lia).
    assert (VFR : V_A F + VSIZE <= ac_s1 F \/ ac_s1 F + 704 <= V_A F) by (left; clear - VLO S1R; lia).
    pose proof AX as (MO & FRM & _ & _ & PR0 & _ & _ & _ & _ & MF & _).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (AF : aframeA F T X hv sn st h2 fsv m) by exact FRM.
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d s m c _ LBL errv AOKs FP MO
                ltac:(rewrite (mfa_prog _ _ _ MF); exact NP))
      as (V & _ & MI & _ & _ & _ & RV & _ & FV & _ & _ & _ & _).
    assert (PRE0 : zinl_preA AI (ac_L F) RNG (ac_s1 F) (V_A F) 0 (ac_lo F) c d s (LBa F (pre ++ LA2) LBL) m)
      by (eapply A8_b2A.ax8_zpreA; [exact AX| exact AOK| exact ESP| exact FP| lia]).
    pose proof PRE0 as (_ & _ & _ & LIVE & LV & _).
    assert (CMR : 0 <= Z.of_N cm < 129) by (rewrite ECM; apply Z.mod_pos_bound; lia).
    pose proof (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 21%nat ltac:(lia) AF) as C168.
    pose proof (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 31%nat ltac:(lia) AF) as C248.
    pose proof (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 57%nat ltac:(lia) AF) as C456.
    set (X5 := AFrameWA.ascr_set248 (AFrameWA.ascr_set168 X np) sv).
    (* the frame's words 168 := the name pointer, 248 := the stream, on both paths *)
    assert (STEP : forall m5 : mem, munch [(ac_s1 F + 168, ac_s1 F + 176); (ac_s1 F + 248, ac_s1 F + 256)] m m5 ->
                   wmono psegs m m5 -> mem_inv psegs m5 ->
                   rw_cells psegs m5 (ac_s1 F + 168) [C8 (wz np)] -> rw_cells psegs m5 (ac_s1 F + 248) [C8 (wz sv)] ->
                   aframeA F T X5 hv sn st h2 fsv m5
                   /\ AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X5 hv sn st h2 fsv) K d s m5 c
                        pre errv
                   /\ nkeepA pre m m5).
    { intros m5 MU5 WM5 MI5 C168' C248'.
      assert (AF5 : aframeA F T X5 hv sn st h2 fsv m5).
      { apply (AFrameWA.aframe_setsA F T X X5 hv sn st h2 fsv
                 [(ac_s1 F + 168, ac_s1 F + 176); (ac_s1 F + 248, ac_s1 F + 256)] m m5
                 [(21%nat, np); (31%nat, sv)] FSV AF MU5 WM5).
        - cbn [map fst]. repeat (apply List.NoDup_cons; [cbn [In]; lia|]). apply List.NoDup_nil.
        - apply List.Forall_cons; [cbv beta; split; [cbn [fst]; lia| exact C168']|].
          apply List.Forall_cons; [cbv beta; split; [cbn [fst]; lia| exact C248']| apply List.Forall_nil].
        - intros i Hi NI. cbn [map fst In] in NI. cbn [disjoint_from]. repeat split; try exact I; lia.
        - cbn [disjoint_from]. repeat split; try exact I; lia.
        - reflexivity. }
      split; [exact AF5|]. split.
      - exact (A8_axA.ax8A_wrW LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ (aframe_cells (ac_fr F) T X5 hv sn st h2 fsv)
                 K d s m m5 c _ errv [(ac_s1 F + 168, ac_s1 F + 176); (ac_s1 F + 248, ac_s1 F + 256)] [] AX AOKs L4 MU5 WM5 MI5
                 ltac:(constructor; [left; cbn [fst snd]; clear - ESPn; lia
                                    | constructor; [left; cbn [fst snd]; clear - ESPn; lia| constructor]])
                 ltac:(intros iv [])
                 AF5 eq_refl).
      - eapply A8_axA.nkeep_rdA; [exact AOKs| exact HP| exact MU5| exact WM5|].
        repeat apply Forall_cons; try apply Forall_nil; right; cbn [fst snd]; clear - S1R; lia. }
    apply im_prefix.
    eapply (A18_segA.a18A_m3 FR fc (ac_s1 F) (V_A F) _ RNG m c lo3 hi3 (wz (ax_168 X)) (wz (ax_248 X)));
      [ exact L3R | exact H3R | clear - LV; lia | exact V | exact MI | exact RV | exact FV | exact S32 | exact S47
      | exact VFR | exact C168 | exact C248 | exact C456 | apply RSo; lia | apply RSo; lia | apply RSo; lia | ].
    intros m5 C168' C248' MI5 MU5 WM5.
    destruct (STEP m5 MU5 WM5 MI5 C168' C248') as (AF5 & AX5 & NK5).
    split.
    - (* ---- no buffer: a7 = 0 ---- *)
      intros CASE q10 q11 q12 q18. rewrite <- ECM in CASE |- *.
      apply evt_done.
      apply buf18_noA;
        [ destruct CASE as [Z0|CX];
          [left; exact Z0| right; rewrite <- LIVE; unfold A18_segA.A18_LIVE in CX; clear - CX; lia]
        | clear - CMR; lia | rewrite <- LIVE; clear - LV; lia | ].
      eapply (KK false 0 d s RNG m5 c pre X5);
        [ apply fpk_refl | exact AX5 | reflexivity | exact E176 | reflexivity | reflexivity | exact NK5 | split; reflexivity ].
    - (* ---- the frame's word 160, the grant ---- *)
      intros EN LE q10 q11 q12. rewrite <- ECM in EN, LE |- *.
      replace (Z.of_N cm + 16) with (16 + Z.of_N cm) by lia.
      pose proof AX5 as (MO5 & _). pose proof MO5 as (_ & _ & _ & _ & _ & HP5 & _).
      pose proof (AFrameWA.aframe_wordA F T X5 hv sn st h2 fsv m5 20%nat ltac:(lia) AF5) as C160.
      eapply (A18_segA.a18A_cpre FR fc (ac_s1 F) (V_A F) _ RNG m5 (wz (ax_160 X5)));
        [ exact C160 | exact MI5 | exact S0' | exact S47 | apply RSo; lia | ].
      intros m6 C160' MI6 MU6 WM6.
      set (X6 := AFrameWA.ascr_set160 X5 nm).
      assert (AF6 : aframeA F T X6 hv sn st h2 fsv m6)
        by exact (AFrameWA.aframe_set160A F T X5 hv sn st h2 fsv m5 m6 nm AF5 MU6 WM6 C160').
      pose proof (A8_axA.ax8A_wrW LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                    F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ (aframe_cells (ac_fr F) T X6 hv sn st h2 fsv)
                    K d s m5 m6 c _ errv [(ac_s1 F + 160, ac_s1 F + 168)] [] AX5 AOKs L4 MU6 WM6 MI6
                    ltac:(constructor; [left; cbn [fst snd]; clear - ESPn; lia| constructor])
                    ltac:(intros iv [])
                    AF6 eq_refl) as AX6.
      assert (NK6 : nkeepA pre m5 m6).
      { eapply A8_axA.nkeep_rdA; [exact AOKs| exact HP5| exact MU6| exact WM6|].
        repeat apply Forall_cons; try apply Forall_nil; right; cbn [fst snd]; clear - S1R; lia. }
      assert (PRE6 : zinl_preA AI (ac_L F) RNG (ac_s1 F) (V_A F) (Z.of_N cm) (ac_lo F) c d s (LBa F (pre ++ LA2) LBL) m6)
        by (eapply A8_b2A.ax8_zpreA; [exact AX6| exact AOK| exact ESP| exact FP| clear - CMR; lia]).
      pose proof AX6 as (_ & _ & _ & _ & PR06 & _).
      destruct (A8_b2A.aframe_fsv8 F T X6 hv sn st h2 fsv m6 AF6) as (FSV6 & _).
      pose proof (AFrameWA.aframe_wordA F T X6 hv sn st h2 fsv m6 62%nat ltac:(lia) AF6) as C496e.
      pose proof (AFrameWA.aframe_wordA F T X6 hv sn st h2 fsv m6 20%nat ltac:(lia) AF6) as C160e.
      pose proof (AFrameWA.aframe_wordA F T X6 hv sn st h2 fsv m6 21%nat ltac:(lia) AF6) as C168e.
      assert (C176e : rw_cells psegs m6 (ac_s1 F + 176) [C8 (wz ep)])
        by (rewrite <- E176; exact (AFrameWA.aframe_wordA F T X6 hv sn st h2 fsv m6 22%nat ltac:(lia) AF6)).
      assert (TR6 : trrec_okA (ac_L F) m6 (ac_s1 F) (bv_unsigned s0))
        by (eapply A8_b2A.trrec8_keepA;
            [exact AOK| exact ESP| exact FSV| clear - TOP47; lia| exact TR0| exact S0B| exact FSV0| exact FSV6| exact PR06]).
      apply evt_done.
      rewrite (buf18_yesA cm d k EN).
      apply A_hsiteA.implMDA_bindD_cps.
      eapply im_mono.
      { eapply (A18_zxA.zx18c_siteA AI MSETF RESV (ac_L F) RNG (ac_s1 F) (V_A F) (ac_lo F) (Z.of_N cm) c d s
                  (LBa F (pre ++ LA2) LBL) m6 FR fc (wz nm) (wz np) (wz ep));
          [ exact PRE6 | exact S0' | exact S47 | clear - TOP ESPn; lia | exact VFR
          | unfold A18_segA.A18_LIVE in LE; clear - LE; lia
          | exact C496e | exact C160e | exact C168e | exact C176e | exact TR6
          | destruct (bv_unsigned s0 + 16 <? al_top (ac_L F));
            (apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]])
          | exact RSV ]. }
      cbv beta. intros [ok dz] sz RNGz msz PO.
      unfold A18_zxA.zx18c_postA in PO.
      destruct PO as (FPLEz & pc & Ac & m7 & raz & t0z & t1z & t2z & a0z & a1z & a2z & a3z & t3z & t4z & t5z & t6z
                      & EQ & RAW & ->).
      injection EQ as -> ->. cbn [fst snd].
      assert (FPKz : fpk (ac_L F) RNG RNGz) by (apply fpk_of_le; exact FPLEz).
      destruct (A_inlzaA.za_grant_close LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF ACI_DSLC
                  ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP ACI_BUFH ACI_RSEG
                  (winVA F) F RNG RNGz m0 d0 d2 LA2 LBL ps (ac_s1 F) (ac_s1 F) _ K d s sz m6 m7 c _ errv (Z.of_N cm) pc Ac
                  (fun a H => H) AX6 AOKs K0 ltac:(clear - CMR; lia) ltac:(clear - S1R; lia) ltac:(lia) FPLEz RAW)
        as (AX7 & KS7 & ZB7 & BR7).
      eapply (KK true (Ac + 16) _ sz RNGz m7 _ ((pc, Ac, 16 + Z.of_N cm) :: pre) X6);
        [ exact FPKz | exact AX7 | reflexivity | exact E176 | reflexivity | reflexivity
        | eapply nkeep_transA; [exact NK5|]; eapply nkeep_transA; [exact NK6| exact (proj1 KS7)]
        | exists pc, Ac; split; [reflexivity|]; split; [reflexivity|]; split; [exact ZB7| intros E0; apply EN; rewrite E0; reflexivity] ].
  Qed.
End Arm18BfA.
