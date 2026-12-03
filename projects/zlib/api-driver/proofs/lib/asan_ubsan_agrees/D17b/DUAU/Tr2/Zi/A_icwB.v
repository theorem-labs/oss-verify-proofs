(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET +      (         ,                              helper, item ICOPY;            row 29;           ):
                     (                  ): port_r4 +            , then retarget_r5 +            , one file per call:
   NO image literal (every address goes through AddrA names, which the port maps to AddrAU); no 6-8 digit decimal
   that is an image value (only 2^23 and listing line numbers in comments);                                       
   inflateCopy api-driver.asan-ubsan vs                EQUAL (338/338), so the 17b Both code offsets hold on AU.
   The data the walks read (the .got shadow-base cell, image bytes) come from the placed AU image facts (DAUImg,
   RtCellsA), so the AU build checks them; no image-data literal stands in the text.
   NO STATEMENT CHANGED. No      edit (every sentence under 2.0 s u). *)
(* over D17b/Both/DUA/Zi/A_icwB.v                                  (the mover's copy that stood in the cut tdc);       's edition s1-e2 = s1-e1                                  + this line only *)
(* DRAFT (              , by its copy of       's                    ): G3 of        gifts (                                      ), taker               
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* pc-inflate            (       's ICOPY, layer 1): A_icwA.copy_walkA_ok past the state zalloc's hook when it
   GRANTED the copy C = A + 32 and the source has NO window:
   - the model: A_icModelA.icopy_k_runA, nothing logged, no tick; Z_OK with the source's state on the new block;
   - the machine: A_icF.aicA_zaC (K0) to the first memcpy, then A_icTailB.aicA_tail (the three memcpy calls and the
     fix-ups) with no new window;
   - the post: A_copyCS.copy_postA at A_icwStmt.icopy_bytesA.
   ZLIB 1.4 EDITION (            ,           ): the machine is A_icwKitA.aicA_zamsA (aicA_zaC, the NEW
   __asan_memset(copy, 0, 7176) call, aicA_ms: K0) to the first memcpy, then the 1.4 A_icTailB.aicA_tail; the frame's
   slot holds dest from the prologue on (no store into it after the hook); the state's cells are the 1.4 is_cellsA
   (whave, b2'); the section's context is the 1.4 copy_walkA_ok's (whave, b2', WHE; s1j a4' a5' from aicA_enter).
   The section's variables are copy_walkA_ok's context at that point, as Show printed it, with the names of AddrA /
   ABase put back where it printed set-16 image literals (no image literal is left); the theorem takes all of them
   (Proof using All), so A_icwA passes its context in order.
   BOTH IMAGE (              , ed3, row G3-W1): the both aicA_enter keeps s1 = dest and gives (jk a4 a5) with the
   frame slot CB 8 jk (not dest); so the variable s1j is replaced by jk : list byte, FRM2 holds CB 8 jk in the slot,
   nowinA starts at the both register file (s1 = dest, s4 / s5 = pv + 64 / 72, s9 / s10 / s11 the shadow of
   pv + 72 / 64 / 80), and the aicA_zamsA call passes jk. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateApi2.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zi Require A_icModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icTailA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icTailB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icwKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2wKitA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.

Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.
(** close a cell goal with a fact at the same address, up to ring arithmetic *)
Local Ltac at_addr X := match type of X with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?a _ => match goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?g _ =>
                    replace g with a by ring; exact X end end.

(** a cell run off the frame slot [sp - 112, sp - 104) survives zaC's store there *)
Lemma slot_cellsA : forall (m m' : word -> option byte) sp X cs n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m X cs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 112, sp - 104)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) = n ->
  (X + n <= sp - 112 \/ sp - 104 <= X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' X cs.
Proof.
  intros m m' sp X cs n H MU WM N D. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
  cbn [disjoint_from fst snd]. rewrite N. split; [lia| exact I].
Qed.

(** ... and a zero shadow range *)
Lemma slot_shz0A : forall (m m' : word -> option byte) sp P len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 112, sp - 104)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 112 -> sp <= 2 ^ 47 ->
  0 <= P -> P mod 8 = 0 -> 0 < len -> P + len <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
Proof.
  intros m m' sp P len H MU H1 H2 H3 H4 H5 H6.
  eapply (shz0_munch_amemA _ m m'); [exact H| exact MU| | exact H3| exact H4| exact H5| exact H6].
  apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. unfold amem_rng. lia.
Qed.

(** BOTH IMAGE (ed3): what the both aicA_zamsA K0 / KW may have changed is __asan_memset's set (A_icwKitA.aic_mswA)
    and the frame slot [sp - 112, sp - 104) (the both aicA_ms stores into it): a cell run apart from both survives *)
Lemma msetB_cellsA : forall (m m' : word -> option byte) sp C X cs n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m X cs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwKitA.aic_mswA sp C ++ [(sp - 112, sp - 104)]) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) = n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng X n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 112 - 4096 -> sp <= 2 ^ 47 ->
  (X + n <= C \/ C + 7176 <= X) -> (X + n <= sp - 112 - 4096 \/ sp - 104 <= X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' X cs.
Proof.
  intros m m' sp C X cs n H MU WM N AM SL SH D1 D2.
  eapply rw_cells_transport; [exact H| exact MU| exact WM|].
  unfold A_icwKitA.aic_mswA. cbn [disjoint_from fst snd app]. rewrite N.
  split; [exact D1|]. split; [clear - D2; lia|]. split; [| split; [clear - D2; lia| exact I]].
  unfold amem_rng, HIGHMEM_LO, SHB in AM, SL. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8. change (2 ^ 47) with 140737488355328 in *. clear - AM SL SH. Z.div_mod_to_equations. lia.
Qed.

(** ... and the zero shadow of an 8-aligned range of application memory apart from memset's stack window *)
Lemma msetB_shz0A : forall (m m' : word -> option byte) sp C P len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwKitA.aic_mswA sp C ++ [(sp - 112, sp - 104)]) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng C 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 112 - 4096 ->
  sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  0 <= P -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P len ->
  (P + len <= sp - 112 - 4096 \/ sp - 112 <= P) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
Proof.
  intros m m' sp C P len H MU CM SL SH S16 P0 P8 L8 L0 PM D.
  eapply A_icTailA.shz0_munchI; [exact H| exact MU| exact P0| exact P8| exact L8| exact L0|].
  unfold A_icwKitA.aic_mswA. cbn [disjoint_from fst snd app].
  unfold amem_rng, HIGHMEM_LO, SHB in CM, PM, SL. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8. change (2 ^ 47) with 140737488355328 in *.
  clear - CM PM SL SH S16 P0 P8 L8 L0 D.
  repeat split; try exact I; Z.div_mod_to_equations; lia.
Qed.

(** a shadow byte of the stack window [lo, sp) is off the tail's store: the stack below sp, the window's shadow above,
    the copy's z_stream, the copy's state *)
Lemma tail_out_shA : forall lo sp pd A a,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + 8304 <= sp -> sp <= 2 ^ 47 -> sp mod 16 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pd 112 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng A 7208 -> sp - 8304 <= a < sp - 4208 \/ sp - 112 <= a < sp ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside [(sp - 112 - 4096, sp); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 112 - 4096), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 112 - 4096) + 512); (pd, pd + 112);
           (A + 32, A + 32 + 7176)] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a).
Proof.
  intros lo sp pd A a LO LS SH S16 PD AM R. unfold amem_rng, HIGHMEM_LO, SHB in *.
  cbn [outside fst snd]. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
  repeat split; try exact I; Z.div_mod_to_equations; lia.
Qed.

Section IcwB.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Variable L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Variable d : DS.
  Variable s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA.
  Variables LB LBL : list ablk3.
  Variable FK : list ablock.
  Variable HA : Z → option Z.
  Variable m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem.
  Variables ra gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word.
  Variable FR : bvmap 5 word.
  Variable fc : bv 32.
  Variables lo pv pd S W : Z.
  Variable z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm.
  Variable st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state.
  Variables z0 z1 pdj b1 b2 b2' b3 b4 b5 wb : list byte.
  Variables opq mode wbits whave lc dc nx : Z.
  Variable HP : AHEAPa L RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) m.
  Variable RV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV.
  Variable HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Variable LREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL.
  Variable AEF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d.
  Variable SCH : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d < 2 ^ 32.
  Variable AN0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d.
  Variable AN2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + 2 < 2 ^ 31.
  Variable CFG : Forall (λ b : Z, 0 <= b < 256) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d).
  Variable IDS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d).
  Variable MI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m.
  Variable RT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m.
  Variable spZ : Z.
  Variable ST : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo spZ.
  Variable LOA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo.
  Variable LOH : 17594333495296 <= lo.
  (* the budget is stated as ICOPY_STK_A (112 + AFREE_STACK); the proofs split its numeric copy, a let *)
  Variable LOS0 : lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.ICOPY_STK_A <= spZ.
  Let LOS : lo + (112 + 8192) <= spZ := LOS0.
  Variable SPT : spZ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L.
  Variable SP16 : spZ mod 16 = 0.
  Variable SZ00 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m spZ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.ICOPY_STK_A.
  Let SZ0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m spZ (112 + 8192) := SZ00.
  Variable RA2 : bv_unsigned ra mod 2 = 0.
  Variable FRM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc.
  Variable U2 : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_HOOK_MRA] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Variable U1 : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Variable UF : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.A_IC_RA_ZF] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Variable ZSC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.zs_cellsA z0 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZALLOC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZFREE opq z1).
  Variable PV0 : 0 < pv.
  Variable PV8 : pv mod 8 = 0.
  Variable SHZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112.
  Variable PVR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112.
  Variable PVI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pv.
  Variable PVS : pv + 112 <= lo ∨ spZ <= pv.
  Variable OPQ : 0 <= opq < 2 ^ 64.
  Variable bP : ablk3.
  Variable HbP : In bP LB.
  Variable PB1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bP <= pv.
  Variable PB2 : pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bP + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bP.
  Variable SSC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5).
  Variable SHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 7176.
  Variable pS : aptrA.
  Variables AS nS : Z.
  Variable HSB : In (pS, AS, nS) LBL.
  Variable ES : S = AS + 32.
  Variable ESZ : S + 7176 <= AS + nS.
  Variable MR : 16180 <= mode <= 16211.
  Variable LCR : 0 <= lc < 2 ^ 64.
  Variable DCR : 0 <= dc < 2 ^ 64.
  (* 17b, FORM A (      's edition s1-e1 of the moved text         ): copy_walkA's new premise, under `id` away from
     lia; handed to A_icTailB.aicA_tail_ok; nothing else differs *)
  Variable LDE : id (((S + 1384 <=? lc) && (lc <=? S + 7156)) = ((S + 1384 <=? dc) && (dc <=? S + 7156))).
  Variable NXR : S + 1384 <= nx <= S + 1384 + 5776.
  Variable WR : 0 <= W < 2 ^ 64.
  Variable WINF : W ≠ 0 → 0 <= wbits <= 23 ∧ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 ^ wbits)) wb] ∧ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W (2 ^ wbits) ∧ (W + 2 ^ wbits <= S ∨ S + 7176 <= W) ∧ 0 <= whave <= 2 ^ wbits ∧ ∃ (p : aptrA) (A n : Z), In (p, A, n) LBL ∧ W = A + 32 ∧ W + 2 ^ wbits <= A + n.
  Variable PDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pd [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 112 pdj].
  Variable PD8 : pd mod 8 = 0.
  Variable PD0 : 0 < pd.
  Variable SHD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pd 112.
  Variable PDR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pd 112.
  Variable PDI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pd.
  Variable PDS : pd + 112 <= lo ∨ spZ <= pd.
  Variable bD : ablk3.
  Variable HbD : In bD LB.
  Variable DB1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bD <= pd.
  Variable DB2 : pd + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bD + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bD.
  Variable PDV : pd + 112 <= pv ∨ pv + 112 <= pd.
  Variable FSTK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo).
  Variable FSTKS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo).
  Variable FIMG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
  Variable FIMGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
  Variable FPD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pd 112.
  Variable FPDS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pd) 14.
  Variable FPV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pv 112.
  Variable FPVS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pv) 14.
  Variable ISC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate.inflateStateCheck st = false.
  Variable WBE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits st = wbits.
  Variable WHE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave st = whave.
  Variable EW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk st = None.
  Variable WEQ : W = 0 ↔ @None OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.blk = None.
  Variable AL : 140735332483072 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP.
  Variable AH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= 140737479966720.
  Variable TOP47 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L <= 2 ^ 47.
  Variable NZP : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz pv 112) = 14.
  Variable NZD : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz pd 112) = 14.
  Variable A16S : AS mod 16 = 0.
  Variable ASHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m AS nS.
  Variable APS : bP.1.2 + bP.2 <= AS ∨ AS + nS <= bP.1.2.
  Variable ADS : bD.1.2 + bD.2 <= AS ∨ AS + nS <= bD.1.2.
  Variable GEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_geo spZ lo pv pd.
  Variable FP0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_fp RNG spZ pv pd.
  Variable BS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_blk RNG lo pv pd S.
  Variable m1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem.
  Variable jk : list byte.
  Variables a4' a5' : word.
  Variable MU1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(spZ - 112, spZ)] m m1.
  Variable WM1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m1.
  Variable MI1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1.
  Variable RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1.
  Variable ST1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 lo (spZ - 112).
  Variable b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.blk.
  Variable g : Z → Z.
  Variable d1 : DS.
  Variable st1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA.
  Variable RNG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Variable FPLE1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG1.
  Variables t0' t1' t2' a1' a2' a3'' a4'' a5'' a6'' a7'' t3' t4' t5' t6' : word.
  Variable m2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem.
  Variable p : aptrA.
  Variable ED1 : d1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d ([(b, (p, 32 + 1 * 7176))] ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.m32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + 1)).
  Variable EB : b = Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d).
  Variable A : Z.
  Variable HP2 : AHEAPa L RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st1) ([{| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_kind := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr := A; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size := 32 + 1 * 7176 |}] ++ map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) m2.
  Variable PSO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s.
  Variable AEF2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m2 d1.
  Variable MI2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2.
  Variable ST2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 lo (spZ - 112).
  Variable RT2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m2.
  Variable HPR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hpresA CI (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) (spZ - 112) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA m1 m2.
  Variable FRM2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (spZ - 112) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 jk; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s11; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s10; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s7; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s6; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s5; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s3; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 ra].
  Variable FP1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_fp RNG1 spZ pv pd.
  Variable USP : bv_unsigned (wz spZ) = spZ.
  Variable KEEP2 : ∀ a : Z, 0 <= a < 2 ^ 64 → OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) spZ a → ¬ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_copyCS.copyX pd a → m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) ∧ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) ≠ None → wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) ≠ None).
  Variable SZ020 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 spZ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.ICOPY_STK_A.
  Let SZ02 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 spZ (112 + 8192) := SZ020.
  Variable ZSC2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.zs_cellsA z0 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZALLOC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZFREE opq z1).
  Variable SSC2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5).
  Variable PDC2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 pd [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 112 pdj].
  Variable SHZ2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 pv 112.
  Variable SHS2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 S 7176.
  Variable SHD2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 pd 112.
  Variable HDR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (1 * 7176))].
  Variable body : list byte.
  Variable BODY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (A + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (7176%nat) body].
  Variable FRB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG1 A (32 + 1 * 7176).
  Variable FRBS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (32 + 1 * 7176 + 7)).
  Variable ABKC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A (A + (32 + 1 * 7176)).
  Variable A16C : A mod 16 = 0.
  Variable ASHC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m2 A (32 + 1 * 7176).
  Variable WINC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwKitA.blk_winA RNG1 m2 A (32 + 1 * 7176).
  Variable WINP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwKitA.blk_winA RNG1 m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bP) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bP).
  Variable WIND : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwKitA.blk_winA RNG1 m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bD) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bD).
  Variable WINS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwKitA.blk_winA RNG1 m2 AS nS.
  Variable NEWB : ∀ bb : ablock, In bb (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) → OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bb + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size bb <= A ∨ A + (32 + 1 * 7176) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bb.
  Variable APC : bP.1.2 + bP.2 <= A ∨ A + (32 + 1 * 7176) <= bP.1.2.
  Variable ADC : bD.1.2 + bD.2 <= A ∨ A + (32 + 1 * 7176) <= bD.1.2.
  Variable ASC : AS + nS <= A ∨ A + (32 + 1 * 7176) <= AS.
  Variable ABKC' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= A ∧ A + (32 + 1 * 7176) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS ∨ 17594333495296 <= A ∧ A + (32 + 1 * 7176) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP.
  Variable BC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_blk RNG1 lo pv pd (A + 32).
  Variable BS1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_blk RNG1 lo pv pd S.
  Variable SCX : S + 7176 <= A + 32 ∨ A + 32 + 7176 <= S.
  Variable SHC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (A + 32) 7176.
  Variable NEWX : ∀ a : Z, A <= a < A + (32 + 1 * 7176) →¬ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) spZ a.

  Theorem nowinA :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG1
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_fa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (fun hk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zhooks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zghost => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zi.A_icModelA.icopy_k st (Some (b, g)) hk) d1)
      st1
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_copyCS.copy_postA AI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.icopy_bytesA S W mode wbits whave lc dc nx opq z0 z1 b1 b2 b2' b3 b4 b5 wb)
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.inf_blksA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.icopy_keepA 2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.ICOPY_STK_A ra (wz spZ) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A)
         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pd z st m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.A_IC_RA_ZA) (wz (spZ - 112)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0' t1' t2' s0 (wz pd) (wz (A + 32))
               a1' a2' a3'' a4'' a5'' a6'' a7'' (wz S) (wz 7176) (wz (pv + 64)) (wz (pv + 72)) (wz (pv + 80)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               (wz pv) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) t3' t4' t5' t6')
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.A_IC_RA_ZA) fc None m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof using All.
    (* ABKC' as copy_walkA_ok has it (the section names ABase's bounds) *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABKC'.
    assert (W0 : W = 0) by (apply (proj2 WEQ); reflexivity).
    assert (AHI : AddrAU.img_hi <= A) by (clear - ABKC'; lia).
    assert (AAM : amem_rng A 7208) by (clear - ABKC' AH; unfold amem_rng, HIGHMEM_LO, SHB; lia).
    pose proof PDR as PDR'. unfold amem_rng, HIGHMEM_LO, SHB in PDR'.
    hide PVS. hide PDS. hide PDV. hide APS. hide ADS. hide APC. hide ADC. hide ASC. hide ABKC'. hide SCX. hide WINF.
    hide WEQ. hide PDR'.
    (* the model: no window, the copy is the source on the new block; nothing logged, no tick *)
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0
                    (fun hk : zhooks zghost => A_icModelA.icopy_k st (Some (b, g)) hk) d1 _ _ RNG1 st1 _ _
                    (A_icModelA.icopy_k_runA req_fa G0 st (Some (b, g)) _ _ _ []))).
    cbn [A_icModelA.ick_log A_icModelA.ick_res A_icModelA.ick_tick]. rewrite EW.
    cbn [zg_log zg_tick app rev].
    apply (implMDA_nolog_retA RESV). cbv beta iota.
    (* the cells zaC reads *)
    pose proof (proj1 (A_icTailA.zs_cellsA_split m2 pv _ _ _ _ _ _) ZSC2) as (_ & _ & ZS64).
    destruct (unglueA _ _ _ _ ZS64) as [Z64 Z72]. destruct (unglueA _ _ _ _ Z72) as [_ Z80].
    destruct (unglueA _ _ _ _ Z80) as [Z80' _]. clear ZS64 Z72 Z80.
    cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in Z80'.
    pose proof (proj1 (A_icTailA.is_cellsA_split m2 S _ _ _ _ _ _ _ _ _ _ _ _ _ _) SSC2) as (_ & _ & Q88 & _).
    pose proof BS1 as (S0P & S8 & SMR & _ & SLO & _).
    pose proof BC as (C0P & BC8 & CMR & _ & CLO & CPVX & CPDX & _).
    hide CPVX. hide CPDX.
    assert (SLH : HIGHMEM_LO <= spZ - 112 - 4096) by (clear - LOH LOS; unfold HIGHMEM_LO; lia).
    assert (SPH : spZ <= 2 ^ 47) by (clear - SPT TOP47; lia).
    (* __asan_memset's stack window below the frame: its shadow is zero; the copy passes its region check *)
    assert (SZ2' : stk_shz0 psegs m2 (spZ - 112) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK).
    { unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK. unfold stk_shz0 in SZ02.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (spZ - (112 + 8192))
                (112 + 8192)); [lia| lia| lia| lia| lia| exact SZ02]. }
    destruct (A_icwKitA.blk_win_asanA RNG1 m2 _ _ (A + 32) 7176 WINC ltac:(lia) ltac:(lia) ltac:(lia)) as [AWC2 SWC2].
    (* zlib 1.4: back from the hook, memset(copy, 0, 7176), the window test: at the first memcpy, the copy all zero *)
    eapply (A_icwKitA.aicA_zamsA RNG1 FR fc spZ lo pv pd S (A + 32) W wbits A_hookStmt.A_FA_ZALLOC opq _ m2 body jk
              ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
      [ exact GEO| exact FP1| exact BS1| exact BC| exact SCX| exact ST2| exact MI2| exact RT2| exact SZ2'
      | unfold A_icStmt.aicA_frame; exact FRM2| exact Z64| at_addr Z80'| exact SHZ2| exact Q88| exact SHS2
      | exact BODY| exact SHC| exact AWC2| exact SWC2| exact WR
      | unfold A_hookStmt.A_FA_ZALLOC; lia| unfold A_hookStmt.A_FA_ZALLOC; reflexivity| exact OPQ
      | intros X; exfalso; exact (X W0)| | intros X; exfalso; exact (X W0)].
    intros _ m3 t0x t1x t2x a3x a4x a5x a6x a7x t3x t4x t5x t6x MU3 WM3 MI3 RT3 ST3 SZ3 FRM3 BODY3.
    unfold A_icwKitA.aic_mswA in MU3. cbn [app] in MU3.
    (* the facts the tail reads, at m3 *)
    assert (ZSC3 : rw_cells psegs m3 pv (A_icwStmt.zs_cellsA z0 S A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq z1)).
    { eapply (msetB_cellsA m2 m3 spZ (A + 32) _ _ 112);
        [exact ZSC2| exact MU3| exact WM3| reflexivity| exact PVR| exact SLH| exact SPH| |].
      - unhide CPVX. exact CPVX.
      - clear - PVS LOS. unhide PVS. lia. }
    assert (PDC3 : rw_cells psegs m3 pd [CB 112 pdj]).
    { eapply (msetB_cellsA m2 m3 spZ (A + 32) _ _ 112);
        [exact PDC2| exact MU3| exact WM3| reflexivity| exact PDR| exact SLH| exact SPH| |].
      - unhide CPDX. exact CPDX.
      - clear - PDS LOS. unhide PDS. lia. }
    assert (SSC3 : rw_cells psegs m3 S (A_icwStmt.is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5)).
    { eapply (msetB_cellsA m2 m3 spZ (A + 32) _ _ 7176);
        [exact SSC2| exact MU3| exact WM3| reflexivity| exact SMR| exact SLH| exact SPH| |].
      - unhide SCX. exact SCX.
      - clear - SLO LOS. lia. }
    assert (SHZ3 : shz0 psegs m3 pv 112).
    { eapply (msetB_shz0A m2 m3 spZ (A + 32) pv 112 SHZ2 MU3 CMR SLH SPH SP16);
        [clear - PV0; lia| exact PV8| reflexivity| lia| exact PVR|].
      clear - PVS LOS. unhide PVS. lia. }
    assert (SHS3 : shz0 psegs m3 S 7176).
    { eapply (msetB_shz0A m2 m3 spZ (A + 32) S 7176 SHS2 MU3 CMR SLH SPH SP16);
        [clear - S0P; lia| exact S8| reflexivity| lia| exact SMR|].
      clear - SLO LOS. lia. }
    assert (SHD3 : shz0 psegs m3 pd 112).
    { eapply (msetB_shz0A m2 m3 spZ (A + 32) pd 112 SHD2 MU3 CMR SLH SPH SP16);
        [clear - PD0; lia| exact PD8| reflexivity| lia| exact PDR|].
      clear - PDS LOS. unhide PDS. lia. }
    assert (SHC3 : shz0 psegs m3 (A + 32) 7176).
    { eapply (msetB_shz0A m2 m3 spZ (A + 32) (A + 32) 7176 SHC MU3 CMR SLH SPH SP16);
        [clear - C0P; lia| exact BC8| reflexivity| lia| exact CMR|].
      clear - CLO LOS. lia. }
    destruct (A_icwKitA.blk_win_asanA RNG1 m3 _ _ pv 112 (A_icwKitA.blk_win_wmA _ _ _ _ _ WINP WM3) PB1 PB2
                ltac:(lia)) as [AWP SWP].
    destruct (A_icwKitA.blk_win_asanA RNG1 m3 _ _ pd 112 (A_icwKitA.blk_win_wmA _ _ _ _ _ WIND WM3) DB1 DB2
                ltac:(lia)) as [AWD SWD].
    destruct (A_icwKitA.blk_win_asanA RNG1 m3 _ _ S 7176 (A_icwKitA.blk_win_wmA _ _ _ _ _ WINS WM3)
                ltac:(clear - ES; lia) ltac:(clear - ES ESZ; lia) ltac:(lia)) as [AWS SWS].
    destruct (A_icwKitA.blk_win_asanA RNG1 m3 _ _ (A + 32) 7176 (A_icwKitA.blk_win_wmA _ _ _ _ _ WINC WM3)
                ltac:(lia) ltac:(lia) ltac:(lia)) as [AWC SWC].
    (* the three memcpy calls and the fix-ups; no new window *)
    eapply (A_icTailB.aicA_tail_ok RNG1 FR fc spZ lo pv pd S (A + 32) W 0 wbits whave _ m3 z0 z1 pdj b1 b2 b2' b3 b4 b5 wb
              (repeat (Z_to_bv 8 0) 7176%nat) wb A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq mode lc dc nx ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              gp (wz RATP_A));
      [ exact GEO| exact FP1| exact BS1| exact BC| exact SCX| exact ST3| exact MI3| exact RT3| exact SZ3| exact FRM3
      | exact ZSC3| exact SHZ3| exact AWP| exact SWP| exact PDC3| exact SHD3| exact AWD| exact SWD
      | exact SSC3| exact SHS3| exact AWS| exact SWS| exact BODY3| exact SHC3| exact AWC| exact SWC
      | exact LCR| exact DCR| exact LDE| exact NXR| exact WR| lia| split; intros _; [exact W0| reflexivity]
      | intros X; exfalso; exact (X W0)| intros X; exfalso; exact (X eq_refl)| ].
    (* ===== the post: Z_OK, the copy on its new block ===== *)
    intros m4 MU4 WM4 MI4 ST4 SZ4 PDC4 CSC4 _.
    change (0 + A_icTailB.wlenA 0 wbits) with 0 in MU4.
    apply (A_icwKitA.munch_last_emptyA
             [(spZ - 112 - 4096, spZ); (shadow_of (spZ - 112 - 4096), shadow_of (spZ - 112 - 4096) + 512); (pd, pd + 112);
              (A + 32, A + 32 + 7176)] 0) in MU4.
    (* the heap: the grant joins the caller's blocks; zaC and the tail wrote client ranges only *)
    assert (HP3 : AHEAPa L RNG1 (psa_m st1)
                    ([OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                     ++ map to_ablock (LB ++ LBL) ++ FK) m3).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 _ HP2 MU3 WM3 _).
      apply Forall_cons.
      { cbn [fst snd]. right; left.
        exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p)
                  A (32 + 1 * 7176)).
        split; [left; reflexivity| cbn; clear; lia]. }
      apply Forall_cons; [cbn [fst snd]; left; left; clear - LOA LOS SPH; lia|].
      (* the both aicA_ms: the frame slot [spZ - 112, spZ - 104), the last item *)
      apply Forall_cons; [| apply Forall_cons; [cbn [fst snd]; left; left; clear - LOA LOS SPH; lia| apply Forall_nil]].
      cbn [fst snd]. right; right; left.
      unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite !Z.shiftr_div_pow2 by lia. clear - LOA LOS SPH SP16. Z.div_mod_to_equations. lia. }
    assert (HP4 : AHEAPa L RNG1 (psa_m st1)
                    ([OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                     ++ map to_ablock (LB ++ LBL) ++ FK) m4).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m3 m4 _ HP3 MU4 WM4 _).
      apply Forall_cons; [cbn [fst snd]; left; left; clear - LOA LOS SPH; lia|].
      apply Forall_cons.
      { cbn [fst snd]. right; right; left.
        unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
        rewrite !Z.shiftr_div_pow2 by lia. clear - LOA LOS SPH SP16. Z.div_mod_to_equations. lia. }
      apply Forall_cons.
      { cbn [fst snd]. right; left. exists (to_ablock bD).
        split; [apply in_or_app; right; apply in_or_app; left; apply in_map; apply in_or_app; left; exact HbD|].
        cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        unfold ab3_addr, ab3_size in DB1, DB2. clear - DB1 DB2. lia. }
      apply Forall_cons; [| apply Forall_nil].
      cbn [fst snd]. right; left.
      exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p)
                A (32 + 1 * 7176)).
      split; [left; reflexivity| cbn; clear; lia]. }
    (* the stack's zero shadow: [sp - 4240, sp - 4208) and [sp - 112, sp) from m2, the window between from the tail *)
    assert (OUT4 : forall a, spZ - 8304 <= a < spZ - 4208 \/ spZ - 112 <= a < spZ ->
              m4 (Mem.wa (shadow_of a)) = m3 (Mem.wa (shadow_of a))).
    { intros a Ha. apply (munch_keepA _ _ _ _ MU4).
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. clear - Ha SPH LOH LOS. Z.div_mod_to_equations. lia.
      - unhide PDR'. eapply tail_out_shA; [exact LOH| | exact SPH| exact SP16| exact PDR| exact AAM| exact Ha].
        clear - LOS. lia. }
    assert (FIN : stk_shz0 psegs m4 spZ A_icwStmt.ICOPY_STK_A).
    { unfold stk_shz0, A_icwStmt.ICOPY_STK_A, A_hookStmt.HOOK_STACK_A,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.
      unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in SZ4. unfold stk_shz0 in SZ02.
      assert (X1 : shz0 psegs m4 (spZ - 8304) 4096).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz0_keepK;
          [lia| clear - SP16; Z.div_mod_to_equations; lia| lia| | intros a Ha; apply OUT4; lia].
        eapply (msetB_shz0A m2 m3 spZ (A + 32));
          [| exact MU3| exact CMR| exact SLH| exact SPH| exact SP16| lia| clear - SP16; Z.div_mod_to_equations; lia
           | reflexivity| lia| clear - LOH LOS SPH; unfold amem_rng, HIGHMEM_LO; lia| lia].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (spZ - (112 + 8192))
                  (112 + 8192)); [lia| lia| lia| lia| lia| exact SZ02]. }
      assert (X3 : shz0 psegs m4 (spZ - 112) 112).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz0_keepK;
          [lia| clear - SP16; Z.div_mod_to_equations; lia| lia| | intros a Ha; apply OUT4; lia].
        eapply (msetB_shz0A m2 m3 spZ (A + 32));
          [| exact MU3| exact CMR| exact SLH| exact SPH| exact SP16| lia| clear - SP16; Z.div_mod_to_equations; lia
           | reflexivity| lia| clear - LOH LOS SPH; unfold amem_rng, HIGHMEM_LO; lia| lia].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (spZ - (112 + 8192))
                  (112 + 8192)); [lia| lia| lia| lia| lia| exact SZ02]. }
      replace (spZ - (112 + 8192)) with (spZ - 8304) by lia.
      replace (112 + 8192) with ((4096 + 4096) + 112) by lia.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app;
        [lia| lia| lia| clear - SP16; Z.div_mod_to_equations; lia| clear - SP16; Z.div_mod_to_equations; lia| lia| |].
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app;
          [lia| lia| lia| clear - SP16; Z.div_mod_to_equations; lia| clear - SP16; Z.div_mod_to_equations; lia| lia
          | exact X1|].
        replace (spZ - 8304 + 4096) with (spZ - 112 - 4096) by lia. exact SZ4.
      - replace (spZ - 8304 + (4096 + 4096)) with (spZ - 112) by lia. exact X3. }
    unfold A_icStmt.aicA_ret. intros y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31.
    unfold A_copyCS.copy_postA. cbv beta iota zeta. rewrite USP.
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE1)|].
    do 14 eexists. exists FR, fc, m4, [(b, (p, 32 + 1 * 7176))], [(p, A, 32 + 1 * 7176)].
    split; [reflexivity|].
    split; [exact FRM0|].
    split; [rewrite ED1; reflexivity|].
    split; [rewrite ED1; cbn [d_alloc_n sd_alloc_n]; rewrite m32_smallA by lia; lia|].
    split.
    { intros b' Hb'. cbn [map fst In] in Hb'. destruct Hb' as [<-|[]]. rewrite EB, ED1. cbn [d_alloc_n sd_alloc_n].
      rewrite m32_smallA by lia. rewrite Z2N.id by lia. lia. }
    split; [cbn [map fst]; constructor; [intros []| constructor]|].
    split; [cbn; repeat split|].
    split.
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HP4).
      rewrite !map_app. cbn [map app]. rewrite <- !app_assoc. cbn [app]. apply Permutation_middle. }
    split; [exact PSO|].
    split.
    { eapply aef_cells_munchA; [eapply aef_cells_munchA; [exact AEF2| exact MU3| exact WM3|]| exact MU4| exact WM4|].
      - intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
        unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
        clear - HX LOA LOS AL AHI SP16. repeat split; try exact I; Z.div_mod_to_equations; lia.
      - intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
        unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
        clear - HX LOA LOS AL PDI AHI SP16. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    split; [exact MI4|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HP4 RT)|].
    split; [exact ST4|].
    split; [exact FIN|].
    split.
    { (* the caller's client addresses off the copy's z_stream: kept; the stack's shadow is zero at both ends *)
      intros a Ha HC NX. destruct (KEEP2 a Ha HC NX) as [E2 W2].
      split; [| intros X; apply WM4, WM3, W2, X].
      pose proof (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as SPL.
      assert (NA : ~ (A <= a < A + (32 + 1 * 7176))) by (intros R; exact (NEWX a R HC)).
      assert (NP : ~ (pd <= a < pd + 112)) by (intros X; apply NX; left; exact X).
      destruct (Z_le_gt_dec (shadow_of (spZ - 4240)) a) as [L1|L1];
        [destruct (Z_lt_ge_dec a (shadow_of (spZ - 112))) as [L2|L2]|].
      - unfold stk_shz0, A_icwStmt.ICOPY_STK_A, A_hookStmt.HOOK_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in FIN.
        unfold stk_shz0 in SZ0.
        assert (AI0 : AddrAU.img_hi <= a < 2^64)
          by (unfold shadow_of, SHB in L1; rewrite Z.shiftr_div_pow2 in L1 by lia; clear - L1 Ha LOH LOS; Z.div_mod_to_equations;
              lia).
        rewrite (shz0_byteA m4 _ _ a FIN), (shz0_byteA m _ _ a SZ0); [reflexivity| | exact AI0| | exact AI0];
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia;
          unfold shadow_of, SHB in L1, L2 |- *; rewrite !Z.shiftr_div_pow2 in L1, L2 |- * by lia;
          clear - L1 L2 SP16 LOH LOS; Z.div_mod_to_equations; lia.
      - unfold shadow_of, SHB in L1, L2. rewrite !Z.shiftr_div_pow2 in L1, L2 by lia.
        transitivity (m3 (Mem.wa a)).
        + apply (munch_keepA _ _ _ _ MU4 Ha). cbn [outside fst snd]. unfold shadow_of, SHB.
          rewrite !Z.shiftr_div_pow2 by lia. clear - SPL NA NP L1 L2 SP16 LOA LOS. repeat split; try exact I;
          Z.div_mod_to_equations; lia.
        + transitivity (m2 (Mem.wa a)); [| exact E2]. apply (munch_keepA _ _ _ _ MU3 Ha). cbn [outside fst snd].
          unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
          clear - SPL NA L1 L2 SP16 LOA LOS. repeat split; try exact I; Z.div_mod_to_equations; lia.
      - unfold shadow_of, SHB in L1. rewrite !Z.shiftr_div_pow2 in L1 by lia.
        transitivity (m3 (Mem.wa a)).
        + apply (munch_keepA _ _ _ _ MU4 Ha). cbn [outside fst snd]. unfold shadow_of, SHB.
          rewrite !Z.shiftr_div_pow2 by lia. clear - SPL NA NP L1 SP16 LOA LOS. repeat split; try exact I;
          Z.div_mod_to_equations; lia.
        + transitivity (m2 (Mem.wa a)); [| exact E2]. apply (munch_keepA _ _ _ _ MU3 Ha). cbn [outside fst snd].
          unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
          clear - SPL NA L1 SP16 LOA LOS. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    split; [cbv [Z_OK]; lia|].
    split; [reflexivity|].
    split.
    { cbn [map fst]. unfold LibRepA.inf_blksA. cbn [is_self_blk is_reqwrap is_reqbits is_window_blk iset_self_blk iset_reqwrap iset_reqbits]. rewrite EW.
      cbn [LibRepA.oblkA]. apply Permutation_refl. }
    split.
    { unfold A_icwStmt.icopy_bytesA. exists (p, A, 32 + 1 * 7176), (A + 32), 0.
      split; [cbn [is_self_blk is_reqwrap is_reqbits iset_self_blk iset_reqwrap iset_reqbits LibRepA.bmapA app]; rewrite N.eqb_refl; reflexivity|].
      split; [unfold ab3_addr, A_hookStmt.HOOK_HDR_A; reflexivity|].
      split; [unfold ab3_addr, ab3_size; cbn [fst snd]; clear; lia|].
      split; [pose proof BC as (_ & _ & _ & _ & _ & _ & BCD & _); exact BCD|].
      split; [cbn [is_window_blk iset_self_blk iset_reqwrap iset_reqbits]; rewrite EW; exact eq_refl|].
      split; [split; intros _; [exact W0| reflexivity]|].
      split; [exact CSC4|]. split; [exact PDC4|]. intros X; exfalso; exact (X eq_refl). }
    exists b, None. split; [split; intros _; [exact EW| reflexivity]|].
    left. split; [reflexivity|].
    unfold iset_window_blk, iset_self_blk. cbn. rewrite EW. reflexivity.
  Qed.
End IcwB.
(* the section's variables: generated by pc-inflate's                       from a Show of the context *)
