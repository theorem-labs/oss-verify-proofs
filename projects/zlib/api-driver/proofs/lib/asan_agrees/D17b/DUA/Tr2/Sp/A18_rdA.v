(*        (                ),            (G2, the ASan ORIGINAL image; arm 18 [inf_header], MINE). UNREAD. Nothing
   is called proved. DRAFT r0.
   Orig/DUA/Sp/A18_rdA.v: ARM 18's THREE dsl_bounded OPERANDS (em = bounded 256, nm = bounded 128, cm = bounded 128),
   from the first inlined byte read target_run + 0x15bc (A18_segA.A18_R1, after the header node's grant) to the first
   value's reduction + 0x3f44 (A18_segA.A18_M1). THE MACHINE READS ALL SIX BYTES FIRST (the reductions % 257 / % 129
   come later, one before each buffer), and parks the op index (s5) in the frame's word 496 between the second and
   the third read (s5 then carries the second value's low byte).
   AT       's PHASE INVARIANT (A8_axA.ax8A) with sp = s1 and the frame = the contract's 704 bytes, as       's arm 8
   body (Orig/DUA/Sp/A8_b1A.flds8_t1A is the pattern, cited for its three code-free helpers):
   - the model: a dsl_bounded is ArmKitM1A.boundedDA, which is two u8DA steps by conversion ([bnd18_u8]) ;
   - an inlined byte read =       's segment lemma (A18_segA.a18A_r1 .. a18A_r6) +       's A_inlrdA.u8_close ;
   - the frame store = A18_segA.a18A_fw + AFrameWA.aframe_set496A + A8_axA.ax8A_wrW.
   The header node's 80 payload bytes ride through unchanged (any cells [cs]; A8_b1A.hc_keep8 / hc_munch8).
   THE REST OF THE ARM IS ONE CONTINUATION PREMISE: it gets the invariant at the new state, the six bytes, and the
   three operands as the model has them (Z.of_N em = (hi1 * 256 + lo1) mod 257, nm and cm mod 129).
   LOCAL (code-free, small): bnd18_u8, bnd18_val.
   WHAT CAME FROM "THE REFUSAL ENDED THE RUN": the slow paths of the six inlined reads (A18_segA's read tactics).
   Nothing else.
   No watched word. *)
(*                     (row A_A18; r2 ASan pin         ): the e12 base (           relabel/e12 A18_rdA) moved onto
           's r2 walk Tr2/Sp/A18_segA (        ), over          's r2 A8_b1A (        ; hdr8_factsA, hc_keep8 unchanged
   from e12). r2's arm parks the op index once, in the scratch word 424, before the stream test (A18_headA), so the
   six reads here run back to back: no frame store between the second and the third read (the 11-15 word-496 store,
   a18A_fw / aframe_set496A / ax8A_wrW, is gone) and the continuation keeps the frame X. r2's reads take the shadow
   base from s6 (no frame word 512). The states: at A18_R1 s6 = SHB, s10 = V; at A18_M1 a1 / a3 = the first value's
   low byte / high byte * 256, a6 / s8 = the second's, a7 / t0 = the third's (r2's a18A_r1 .. a18A_r6). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A8_tailA A8_axA ASegKitA ArmKitM1A ArmReadA AFrameWA ASpPres A38_kitA A8_b1A A18_segA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inlrdV A_inlrdS A_inlrdA A_inlrdPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
Local Notation rd_piecesA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdS.rd_piecesA.
Local Notation u8DA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteS.u8DA.
Local Notation MDZ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj).

(** the model's dsl_bounded (cap within the buffer bound) is two byte steps *)
Lemma bnd18_u8 : forall (cap : N) (d : DS), (cap <= 65536)%N ->
  ArmKitM1A.boundedDA cap d
  = ((Z.to_N (fst (u8DA d) + 256 * fst (u8DA (snd (u8DA d)))) mod (cap + 1))%N, snd (u8DA (snd (u8DA d)))).
Proof.
  intros cap d H. unfold ArmKitM1A.boundedDA, ArmKitM1A.u16DA.
  destruct (u8DA d) as [a d1]. cbv beta iota. cbn [fst snd].
  destruct (u8DA d1) as [b d2]. cbv beta iota zeta. cbn [fst snd].
  change (DslState.DSL_BUF_MAX DslZlib.Lz) with 65536%N.
  replace (65536 <? cap)%N with false by (symmetry; apply N.ltb_ge; exact H).
  reflexivity.
Qed.

(** the operand's value from its two bytes *)
Lemma bnd18_val : forall (x lo hi : Z) (cap : N), x = lo + 256 * hi -> 0 <= lo -> 0 <= hi ->
  Z.of_N (Z.to_N x mod (cap + 1))%N = (hi * 256 + lo) mod (Z.of_N cap + 1).
Proof.
  intros x lo hi cap -> L H. rewrite N2Z.inj_mod. rewrite Z2N.id by lia. rewrite N2Z.inj_add.
  change (Z.of_N 1) with 1. f_equal. lia.
Qed.

Section Arm18RdA.
  Context {rc : runConstT}.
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

  (** THE THREE OPERANDS: from the first inlined read (a0 = V's cursor, a2 = the program's end, s6 = the shadow
      base) to the first reduction. [cs]: the header node's payload cells, kept. The continuation's machine (r2):
      a1 / a3 = the first value's low byte / high byte * 256 ; a6 / s8 = the second's ; a7 / t0 = the third's ;
      the frame as it was *)
  Lemma rds18A : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (p : aptrA) (A : Z) (pre0 : list ablk3) (errv : word) (cs : list cell)
      {B} (k : N -> N -> N -> MDZ B)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c
      ((p, A, 96) :: pre0) errv ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> cells_size fsv = 104%nat ->
    0 <= K -> (4 <= length LA2)%nat -> 0 < zlength (d_prog d0) ->
    rw_cells psegs m (A + 16) cs -> Z.of_nat (cells_size cs) = 80 ->
    (forall (m' : mem) (c' : vmc) (d' : DS) (em nm cm : N) (lo1 hi1 lo2 hi2 lo3 hi3 : Z) (z10 z12 z14 z15 : word),
       AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
         (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d' s m' c' ((p, A, 96) :: pre0) errv ->
       rw_cells psegs m' (A + 16) cs ->
       0 <= lo1 < 256 -> 0 <= hi1 < 256 -> 0 <= lo2 < 256 -> 0 <= hi2 < 256 -> 0 <= lo3 < 256 -> 0 <= hi3 < 256 ->
       Z.of_N em = (hi1 * 256 + lo1) mod 257 -> Z.of_N nm = (hi2 * 256 + lo2) mod 129 ->
       Z.of_N cm = (hi3 * 256 + lo3) mod 129 ->
       implMDA RNG (k em nm cm d') s Q
         (MS (mkR y1 (wz (ac_s1 F)) x3 x4 (wz (hi3 * 256)) x6 x7 x8 (wz (ac_s1 F)) z10 (wz lo1) z12 (wz (hi1 * 256))
                  z14 z15 (wz lo2) (wz lo3) x18 x19 x20 x21 (wz SHB) x23 (wz (hi2 * 256)) x25 (wz (V_A F)) x27
                  x28 x29 x30 x31)
             FR (wz A18_segA.A18_M1) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD (DslPrimD.dsl_bounded DslZlib.Lz 256%N) (fun em =>
                   bindD (DslPrimD.dsl_bounded DslZlib.Lz 128%N) (fun nm =>
                   bindD (DslPrimD.dsl_bounded DslZlib.Lz 128%N) (fun cm => k em nm cm))) d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) (wz (mv_pc c)) x11 (wz (mv_frame_end c)) x13
               x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A18_segA.A18_R1) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps T X hv sn st h2 fsv K d s m c p A pre0 errv cs B k Q FR fc
           y1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31
           AX AOK ESP FP FSV K0 L4 NP HC SZC KK.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    unfold ARM_STACK_A in S1R.   (* r2's layout38A states the frame's floor through ARM_STACK_A *)
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (S32 : 2 ^ 32 <= ac_s1 F) by (clear - S1R AL; lia).
    assert (S47 : ac_s1 F + 704 <= 2 ^ 47) by (clear - S1R; lia).
    assert (VFR : V_A F + VSIZE <= ac_s1 F \/ ac_s1 F + 704 <= V_A F) by (left; clear - VLO S1R; lia).
    assert (INH : In (p, A, 96) ((p, A, 96) :: pre0)) by (left; reflexivity).
    assert (RP1 : rd_piecesA F [(V_A F + 16, V_A F + 24)])
      by (constructor; [left; cbn [fst snd]; lia| constructor]).
    destruct (A8_b1A.hdr8_factsA AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps _ _ K d s m c _ errv p A AX INH AOK ESP)
      as (AMR & PS1 & VP & SHV & HR & HRS).
    (* ==== the model: three dsl_bounded, each two byte steps ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_bounded DslZlib.Lz 256%N) (ArmKitM1A.boundedDA 256%N));
      [intros st0; apply ArmKitM1A.dsl_bounded_runA|].
    rewrite (bnd18_u8 256%N d ltac:(lia)). cbn [fst snd]. cbv beta.
    apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_bounded DslZlib.Lz 128%N) (ArmKitM1A.boundedDA 128%N));
      [intros st0; apply ArmKitM1A.dsl_bounded_runA|].
    rewrite (bnd18_u8 128%N _ ltac:(lia)). cbn [fst snd]. cbv beta.
    apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_bounded DslZlib.Lz 128%N) (ArmKitM1A.boundedDA 128%N));
      [intros st0; apply ArmKitM1A.dsl_bounded_runA|].
    rewrite (bnd18_u8 128%N _ ltac:(lia)). cbv beta.   (*     (        ): no `cbn [fst snd]` here: its cast cost 1.3 s at Qed *)
    (* ==== the machine ==== *)
    (* -- byte 1 (the first value's low byte, a1) -- *)
    pose proof AX as (MO0 & FRM0 & _ & _ & _ & _ & _ & _ & _ & MF0 & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d s m c _ LBL errv AOKs FP MO0
                ltac:(rewrite (mfa_prog _ _ _ MF0); exact NP))
      as (V0 & PB0 & MI0 & PRE0 & PL0 & SZP0 & RV0 & RPp0 & FV0 & FP0 & FPS0 & _ & _).
    apply im_prefix.
    eapply (A18_segA.a18A_r1 FR fc (ac_s1 F) (V_A F) _ RNG m c (to_bytes (d_prog d)));
      [ exact V0 | exact PB0 | exact MI0 | exact PRE0 | exact PL0 | exact SZP0 | exact RV0 | exact RPp0 | exact FV0
      | exact FP0 | exact FPS0 | exact S32 | exact S47 | exact VFR | ].
    intros m1 a10 a13 V1 PB1 MI1 SZP1 MU1 WM1.
    destruct (A_inlrdA.u8_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2 LA2 LBL
                ps (ac_s1 F) _ K d s m m1 c _ errv [(V_A F + 16, V_A F + 24)] (fun a H => H) AX AOKs K0 V1 MI1 MU1 WM1
                RP1) as (UB0 & AX1 & KS1).
    set (d1 := snd (u8DA d)) in *. set (c1 := set_pc c (u8_pc c)) in *.
    set (b0 := u8_val c (to_bytes (d_prog d))) in *.
    pose proof (A8_b1A.hc_keep8 pre0 p A m m1 cs (proj1 KS1) HC SZC) as HC1.
    (* -- byte 2 (its high byte * 256, a3) -- *)
    pose proof AX1 as (MO1 & FRM1 & _ & _ & _ & _ & _ & _ & _ & MF1 & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d1 s m1 c1 _ LBL errv AOKs FP MO1
                ltac:(rewrite (mfa_prog _ _ _ MF1); exact NP))
      as (V1' & PB1' & MI1' & PRE1 & PL1 & SZP1' & RV1 & RPp1 & FV1 & FP1 & FPS1 & _ & _).
    eapply (A18_segA.a18A_r2 FR fc (ac_s1 F) (V_A F) _ RNG m1 c1 (to_bytes (d_prog d1)));
      [ exact V1' | exact PB1' | exact MI1' | exact PRE1 | exact PL1 | exact SZP1' | exact RV1 | exact RPp1 | exact FV1
      | exact FP1 | exact FPS1 | exact S32 | exact S47 | exact VFR | ].
    intros m2 b10 b14 V2 PB2 MI2 SZP2 MU2 WM2.
    destruct (A_inlrdA.u8_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2 LA2 LBL
                ps (ac_s1 F) _ K d1 s m1 m2 c1 _ errv [(V_A F + 16, V_A F + 24)] (fun a H => H) AX1 AOKs K0 V2 MI2 MU2 WM2
                RP1) as (UB1 & AX2 & KS2).
    set (d2' := snd (u8DA d1)) in *. set (c2 := set_pc c1 (u8_pc c1)) in *.
    set (b1 := u8_val c1 (to_bytes (d_prog d1))) in *.
    pose proof (A8_b1A.hc_keep8 pre0 p A m1 m2 cs (proj1 KS2) HC1 SZC) as HC2.
    (* -- byte 3 (the second value's low byte, s5) -- *)
    pose proof AX2 as (MO3 & FRM3 & _ & _ & _ & _ & _ & _ & _ & MF3 & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d2' s m2 c2 _ LBL errv AOKs FP MO3
                ltac:(rewrite (mfa_prog _ _ _ MF3); exact NP))
      as (V3 & PB3 & MI3 & PRE3 & PL3 & SZP3 & RV3 & RPp3 & FV3 & FP3 & FPS3 & _ & _).
    eapply (A18_segA.a18A_r3 FR fc (ac_s1 F) (V_A F) _ RNG m2 c2 (to_bytes (d_prog d2')));
      [ exact V3 | exact PB3 | exact MI3 | exact PRE3 | exact PL3 | exact SZP3 | exact RV3 | exact RPp3 | exact FV3
      | exact FP3 | exact FPS3 | exact S32 | exact S47 | exact VFR | ].
    intros m3 c10 c14 c15 V3' PB3' MI3' SZP3' MU3 WM3.
    destruct (A_inlrdA.u8_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2 LA2 LBL
                ps (ac_s1 F) _ K d2' s m2 m3 c2 _ errv [(V_A F + 16, V_A F + 24)] (fun a H => H) AX2 AOKs K0 V3' MI3' MU3 WM3
                RP1) as (UB2 & AX3 & KS3).
    set (d3 := snd (u8DA d2')) in *. set (c3 := set_pc c2 (u8_pc c2)) in *.
    set (b2 := u8_val c2 (to_bytes (d_prog d2'))) in *.
    pose proof (A8_b1A.hc_keep8 pre0 p A m2 m3 cs (proj1 KS3) HC2 SZC) as HC3.
    (* -- byte 4 (its high byte * 256, s9) -- *)
    pose proof AX3 as (MO4 & FRM4 & _ & _ & _ & _ & _ & _ & _ & MF4 & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d3 s m3 c3 _ LBL errv AOKs FP MO4
                ltac:(rewrite (mfa_prog _ _ _ MF4); exact NP))
      as (V4 & PB4 & MI4 & PRE4 & PL4 & SZP4 & RV4 & RPp4 & FV4 & FP4 & FPS4 & _ & _).
    eapply (A18_segA.a18A_r4 FR fc (ac_s1 F) (V_A F) _ RNG m3 c3 (to_bytes (d_prog d3)));
      [ exact V4 | exact PB4 | exact MI4 | exact PRE4 | exact PL4 | exact SZP4 | exact RV4 | exact RPp4 | exact FV4
      | exact FP4 | exact FPS4 | exact S32 | exact S47 | exact VFR | ].
    intros m4 e10 e14 e15 V4' PB4' MI4' SZP4' MU4 WM4.
    destruct (A_inlrdA.u8_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2 LA2 LBL
                ps (ac_s1 F) _ K d3 s m3 m4 c3 _ errv [(V_A F + 16, V_A F + 24)] (fun a H => H) AX3 AOKs K0 V4' MI4' MU4 WM4
                RP1) as (UB3 & AX4 & KS4).
    set (d4 := snd (u8DA d3)) in *. set (c4 := set_pc c3 (u8_pc c3)) in *.
    set (b3 := u8_val c3 (to_bytes (d_prog d3))) in *.
    pose proof (A8_b1A.hc_keep8 pre0 p A m3 m4 cs (proj1 KS4) HC3 SZC) as HC4.
    (* -- byte 5 (the third value's low byte, a7) -- *)
    pose proof AX4 as (MO5 & FRM5 & _ & _ & _ & _ & _ & _ & _ & MF5 & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d4 s m4 c4 _ LBL errv AOKs FP MO5
                ltac:(rewrite (mfa_prog _ _ _ MF5); exact NP))
      as (V5 & PB5 & MI5 & PRE5 & PL5 & SZP5 & RV5 & RPp5 & FV5 & FP5 & FPS5 & _ & _).
    eapply (A18_segA.a18A_r5 FR fc (ac_s1 F) (V_A F) _ RNG m4 c4 (to_bytes (d_prog d4)));
      [ exact V5 | exact PB5 | exact MI5 | exact PRE5 | exact PL5 | exact SZP5 | exact RV5 | exact RPp5 | exact FV5
      | exact FP5 | exact FPS5 | exact S32 | exact S47 | exact VFR | ].
    intros m5 f10 f14 f15 V5' PB5' MI5' SZP5' MU5 WM5.
    destruct (A_inlrdA.u8_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2 LA2 LBL
                ps (ac_s1 F) _ K d4 s m4 m5 c4 _ errv [(V_A F + 16, V_A F + 24)] (fun a H => H) AX4 AOKs K0 V5' MI5' MU5 WM5
                RP1) as (UB4 & AX5 & KS5).
    set (d5 := snd (u8DA d4)) in *. set (c5 := set_pc c4 (u8_pc c4)) in *.
    set (b4 := u8_val c4 (to_bytes (d_prog d4))) in *.
    pose proof (A8_b1A.hc_keep8 pre0 p A m4 m5 cs (proj1 KS5) HC4 SZC) as HC5.
    (* -- byte 6 (its high byte * 256, t0) -- *)
    pose proof AX5 as (MO6 & FRM6 & _ & _ & _ & _ & _ & _ & _ & MF6 & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d5 s m5 c5 _ LBL errv AOKs FP MO6
                ltac:(rewrite (mfa_prog _ _ _ MF6); exact NP))
      as (V6 & PB6 & MI6 & PRE6 & PL6 & SZP6 & RV6 & RPp6 & FV6 & FP6 & FPS6 & _ & _).
    eapply (A18_segA.a18A_r6 FR fc (ac_s1 F) (V_A F) _ RNG m5 c5 (to_bytes (d_prog d5)));
      [ exact V6 | exact PB6 | exact MI6 | exact PRE6 | exact PL6 | exact SZP6 | exact RV6 | exact RPp6 | exact FV6
      | exact FP6 | exact FPS6 | exact S32 | exact S47 | exact VFR | ].
    intros m6 g10 g12 g14 V6' PB6' MI6' SZP6' MU6 WM6.
    destruct (A_inlrdA.u8_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2 LA2 LBL
                ps (ac_s1 F) _ K d5 s m5 m6 c5 _ errv [(V_A F + 16, V_A F + 24)] (fun a H => H) AX5 AOKs K0 V6' MI6' MU6 WM6
                RP1) as (UB5 & AX6 & KS6).
    set (d6 := snd (u8DA d5)) in *. set (c6 := set_pc c5 (u8_pc c5)) in *.
    set (b5 := u8_val c5 (to_bytes (d_prog d5))) in *.
    pose proof (A8_b1A.hc_keep8 pre0 p A m5 m6 cs (proj1 KS6) HC5 SZC) as HC6.
    (* ==== the six bytes, the three operands ==== *)
    assert (B0R : 0 <= b0 < 256) by exact (u8_val_range c (to_bytes (d_prog d))).
    assert (B1R : 0 <= b1 < 256) by exact (u8_val_range c1 (to_bytes (d_prog d1))).
    assert (B2R : 0 <= b2 < 256) by exact (u8_val_range c2 (to_bytes (d_prog d2'))).
    assert (B3R : 0 <= b3 < 256) by exact (u8_val_range c3 (to_bytes (d_prog d3))).
    assert (B4R : 0 <= b4 < 256) by exact (u8_val_range c4 (to_bytes (d_prog d4))).
    assert (B5R : 0 <= b5 < 256) by exact (u8_val_range c5 (to_bytes (d_prog d5))).
    apply evt_done.
    eapply (KK m6 c6 d6 _ _ _ b0 b1 b2 b3 b4 b5);
      [ exact AX6 | exact HC6 | exact B0R | exact B1R | exact B2R | exact B3R | exact B4R | exact B5R
      | apply (bnd18_val _ b0 b1 256%N); [rewrite UB0, UB1; reflexivity| clear - B0R; lia| clear - B1R; lia]
      | apply (bnd18_val _ b2 b3 128%N); [rewrite UB2, UB3; reflexivity| clear - B2R; lia| clear - B3R; lia]
      | apply (bnd18_val _ b4 b5 128%N); [rewrite UB4, UB5; reflexivity| clear - B4R; lia| clear - B5R; lia] ].
  Qed.
End Arm18RdA.
