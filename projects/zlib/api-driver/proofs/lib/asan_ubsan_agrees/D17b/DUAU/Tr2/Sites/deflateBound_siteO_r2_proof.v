(*                      (                                      ;                    /        /       ): PROOF of
                                    (        , placed). Tree path                                                   
   Route:          's deflateTune_siteA_r2_proof (callpre5, here callpreB) and            's deflateGetDictionary_siteA_r2_proof
   (the close by A_minvA.minvc_close_armA over the call's warm writes), with the 11-15 call block of        
   D17b/DUA/Sp/A11_topCA.v (q11_c3A, l.723-769: DBOUND's premises: the trep and the header ids from librepAx / ztinv, the
   arena blocks' slices by A_ksiteA.blk_factsK, their place below the stack by blk_belowK). The call runs from sp = ac_sp F
   with the free stack [ac_lo F + 4096, ac_sp F) (warmA's stack band), so the only write is that band.
   Section hypotheses (                    the AU call laws, SREP_DA, LAWS, GS_FRAME / ACI_FILE / ACI_BUF verbatim; TREP_A
   is SREP_DA's twin for the header table, iff_refl at the instance):
   - BOUND : A_dbStmt.deflateBound_stmtA (the AU call law,             's ZCONTRACT4 item; no AU proof placed);
   - SREP_DA / TREP_A : the library's deflate streams / header table are ZdRepA's / ZtRepA's;
   - LAWS : lib_lawsA LIB hp; GS_FRAME, ACI_FILE, ACI_BUF : A_minvA's image hypotheses, verbatim.
   The theorem is at LibRepA.librepA srep_defA srep_infA trepA tfpA, hp / AI / glob_shzA free. Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmBandA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dbStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import deflateBound_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** a payload arena block is an arena block (         's pay_arena_InA5, verbatim) *)
Lemma pay_arena_InB : forall (b : ablk3) LA, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) -> In b LA.
Proof.
  intros b LA H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA in H.
  rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H.
Qed.

(**          's blk_ivlsA5, verbatim *)
Lemma blk_ivlsB : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk)) ->
  Forall P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA L ids).
Proof.
  intros L ids P. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA.
  induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [exact (H b blk (or_introl eq_refl) E)| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. exact (H b' blk' (or_intror Hb') E').
Qed.

Section DBoundSiteAProof.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable srep_defA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA).

  (** the call (the AU call law A_dbStmt.deflateBound_stmtA); the library's deflate streams and header table are ZdRepA's /
      ZtRepA's (iff_refl at the instance) *)
  Hypothesis BOUND : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dbStmt.deflateBound_stmtA.
  Hypothesis SREP_DA : forall m L HA pv z ds,
    srep_defA m L HA pv z ds <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m L HA pv z ds.
  Hypothesis TREP_A : forall m t LA HA, trepA m t LA HA <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA m t LA HA.
  (** the library's laws at librepA (minvc_close_armA's frame laws) *)
  Hypothesis LAWS : lib_lawsA LIB hp.
  (** A_minvA's image hypotheses, verbatim *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI
                                   /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI
                                  /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv.

  (** a whole library call on a K_DEF slot with its free stack [lo, sp) (         's callpre5, verbatim) *)
  Lemma callpreB : forall F RNG (d : DS) s m c LA LBL errv HA (slot : N) z ds hn pv lo sp STK (ra : word) (fc : bv 32),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepAx srep_defA srep_infA trepA tfpA m d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pws c) LA LBL HA ->
    (slot < 16)%N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty = {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := hn |} ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pws c) 0 = pv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F <= lo -> 16 <= STK -> lo + STK <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A + STK <= sp -> sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA pv z ds
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.zd_preA m lo (wz sp) ra fc STK
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.stk_apartA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ds lo (wz sp)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.zd_fpA RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ds (wz sp) STK
    /\ (exists bi, In bi (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) /\ pv = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bi + 16 /\ 16 + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bi).
  Proof.
    intros F RNG d s m c LA LBL errv HA slot z ds hn pv lo sp STK ra fc AOK FP MO LX SLT NTH PWS LO1 S16 LSP SPW SPS SP16 RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof LX as (_ & (_ & SLOTS) & _).
    assert (HI : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SLOTS (N.to_nat slot) HI) as SR. rewrite <- !nthN_nth, NTH, PWS in SR.
    unfold slot_repA in SR. cbn [h_kind h_p h_n kind_ofA] in SR. destruct SR as (_ & _ & ILA & SRD).
    pose proof ILA as (bi & Hbi & Epv & Hni).
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply pay_arena_InB; exact Hbi).
    pose proof (blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BR1 & BR2 & BR3).
    assert (BLB : forall b blk, In b (def_blksA ds) -> bmapA (d_blocks d) LBL b = Some blk ->
                  In blk (ac_lb F ++ LA ++ LBL)).
    { intros b blk Hb E. apply in_or_app; right; apply in_or_app; right.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E). }
    assert (SLC : forall b, In b (ac_lb F ++ LA ++ LBL) -> forall P n, ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b ->
                  0 < n ->
                  shz psegs m P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P n
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n).
    { intros [[pb Ab] kb] Hb P n X1 X2 X3. unfold ab3_addr, ab3_size in X1, X2. cbn [fst snd] in X1, X2.
      exact (A_ksiteA.blk_factsK AI _ _ _ _ m pb Ab kb P n HP (In_LBa_l _ _ _ _ Hb) X1 X2 X3). }
    split; [exact (proj1 (SREP_DA _ _ _ _ _ _) SRD)|].
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.zd_preA. rewrite unsigned_lit by lia.
      split; [exact MI|]. split; [exact RT|].
      split.
      { destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK0 ltac:(lia)) as [X _].
        exact (proj2 (stk_split psegs m (ac_lo F) lo sp X ltac:(lia))). }
      split; [lia|]. split; [lia|]. split; [unfold HIGHMEM_LO in *; lia|]. split; [lia|]. split; [exact SP16|].
      split; [| split; [exact RA| exact FC]].
      unfold stk_shz0 in *. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZS]. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.stk_apartA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.strm_ivlsA.
      rewrite unsigned_lit by lia. constructor.
      - cbn [fst snd]. right. unfold ab3_addr, ab3_size in *. lia.
      - apply blk_ivlsB. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X). lia. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.zd_fpA. rewrite unsigned_lit by lia.
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMG6A_RLO,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMG6A_RLEN; exact FIMG|].
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMGSH6A_RLO,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMGSH6A_RLEN; exact FIMGS|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
      split.
      - intros P n X1 X2 X3. apply (SLC bi HbiL P n); [unfold ab3_addr, ab3_size in *; lia| unfold ab3_addr, ab3_size in *; lia| exact X3].
      - intros b blk Hb E P n X1 X2 X3. apply (SLC blk (BLB b blk Hb E) P n X1 X2 X3). }
    exact ILA.
  Qed.

  (** the call writes only the warm stack band [ac_lo F + 4096, ac_sp F): every client address is kept (           's
      pres_dgdG, the five cases of aclientA, over that band alone) *)
  Lemma pres_stkB : forall L RNG st F LA LBL m m',
    AHEAPa L RNG st (LBa F LA LBL) m -> actx_siteA F ->
    munch [(ac_lo F + 4096, ac_sp F)] m m' -> wmono psegs m m' -> presFA AI F (fun _ => False) m m'.
  Proof.
    intros L RNG st F LA LBL m m' HP AOK MU WM a Ha HC.
    split; [| intros Y; apply WM; exact Y].
    apply MU. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    destruct (ArmBandA.frA_facts F AOK) as (cf & INF & FS & FB & F8).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FB.
    cbn [outside app]. unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NX)|[[(iv & Hiv & Hr) _]|(a' & Ha' & NX & ->)]]]].
    - (* the stack at/above sp *)
      refine (conj _ I); clear - H1 ALO ALS; lia.
    - (* a client block *)
      assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP HbA) as (_ & _ & D3).
      refine (conj _ I); clear - Hr D3 ALO; lia.
    - (* a caller's fake frame *)
      pose proof (FKA _ Hb) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
      refine (conj _ I); clear - Hr FK AL ALO; lia.
    - (* an image range the heap interface keeps *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI1.
      refine (conj _ I); clear - Hr HI1 AL ALO; lia.
    - (* the shadow of the stack at/above sp or of a caller's fake frame *)
      assert (A'0 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [H1|(b & Hb & Hr)]; [clear - H1 ALS ALO AL; lia|].
        pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
        clear - Hr FK AL AH. lia. }
      rewrite shadow_of_div. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
      assert (DV : 0 <= a' / 8 < 2 ^ 44) by (clear - A'0; Z.div_mod_to_equations; lia).
      unfold HIGHMEM_LO in *.
      refine (conj _ I); clear - DV ALO AL; lia.
  Qed.

  (** THE SITE: deflateBound from sp = ac_sp F, its free stack [ac_lo F + 4096, ac_sp F) *)
  Theorem deflateBound_siteO_r2_proof : deflateBound_siteO_r2_stmt LIB hp AI glob_shzA.
  Proof.
    intros F RNG d s m c slot z ds hnv slen
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MC SLT NTH NUL SLR SZ0 RA FC.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct LR as (HA & LX).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (pv := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0).
    (* ---- the slot's stream at m, and what the call asks of it (callpreB) ---- *)
    destruct (callpreB F RNG d s m c LA LBL errv HA slot z ds hnv pv (ac_lo F + 4096) (ac_sp F)
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dbStmt.BOUND_STACK_A x1 fc AOK FP MO LX SLT NTH eq_refl)
      as (SR & ZP & SA & ZF & _);
      [ lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dbStmt.BOUND_STACK_A; lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dbStmt.BOUND_STACK_A, ARM_STACK_A in *; lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dbStmt.BOUND_STACK_A, ARM_STACK_A in *; lia
      | lia | clear - A32; Z.div_mod_to_equations; lia | exact RA | exact FC | ].
    (* ---- the header table and the stream's header id (librepAx's trepA and ztinv's DEF_GZHEAD_NUL) ---- *)
    pose proof LX as (_ & (TR & _) & _ & _ & _ & _ & HL & _ & _ & ZTI & _).
    pose proof ZTI as (_ & _ & GZN & _).
    assert (IN : In (nth (N.to_nat slot) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d))
      by (apply nth_In; rewrite HL; lia).
    assert (EP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p
                   (nth (N.to_nat slot) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty)
                 = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds))
      by (rewrite <- nthN_nth, NTH; reflexivity).
    (* ==== deflateBound(s, slen) (BOUND) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
    { eapply (BOUND RNG (bmapA (d_blocks d) LBL) HA LA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) m FR fc)
        with (lo := ac_lo F + 4096) (pv := pv) (slen := slen) (z := z) (ds := ds).
      - exact SR.
      - exact (proj1 (TREP_A _ _ _ _) TR).
      - intros NZ. destruct (GZN _ _ _ IN EP) as [E0|(IH & N1 & N2)]; [contradiction| exact (conj IH (conj N1 N2))].
      - exact ZP.
      - exact SA.
      - exact ZF.
      - intros [[bp bA] bn] Hb.
        pose proof (In_LBa_l F LA LBL (bp, bA, bn) ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as INLA.
        unfold to_ablock in INLA. cbn [fst snd] in INLA |- *.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA. intros P0 n0 H1 H2 H3.
        eapply (A_ksiteA.blk_factsK AI _ _ _ _ m bp bA bn P0 n0 HP INLA); lia.
      - intros [[bp bA] bn] Hb. left.
        pose proof (A_ksiteA.blk_belowK AI F RNG m s LA LBL (bp, bA, bn) HP
                      ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as BB.
        unfold ab3_addr, ab3_size in BB. cbn [fst snd] in BB |- *. clear - BB ALO AL. lia.
      - exact SLR. }
    cbv beta.
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & BDR
                & MU & WM & MI' & RT' & ST' & SZ').
    assert (USP : bv_unsigned (wz (ac_sp F)) = ac_sp F)
      by (apply unsigned_lit; clear - ALS ALO AAB AB47 AL; unfold ARM_STACK_A in *; lia).
    rewrite USP in MU, ST', SZ'.
    (* ---- the arm's facts at m' (the only write: the warm stack band) ---- *)
    assert (STK' : stk psegs m' (ac_lo F) (ac_sp F)).
    { unfold ARM_STACK_A in ALS.
      destruct (stk_split psegs m (ac_lo F) (ac_lo F + 4096) (ac_sp F) STK0 ltac:(clear - ALS; lia)) as [SB _].
      apply (stk_merge psegs m' (ac_lo F) (ac_lo F + 4096) (ac_sp F)); [| exact ST' | clear - ALS; lia].
      eapply stk_transport_disjoint; [exact SB| exact MU| exact WM|]. cbn [disjoint_from].
      refine (conj _ I); clear; lia. }
    assert (SO' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
        cbn [disjoint_from]; refine (conj _ I); clear - ALO AL; lia. }
    assert (SZS' : stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. unfold ARM_STACK_A in *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz0_munch psegs _ m m'); [| | | | exact SZS| exact MU].
      - clear - ALS ALO AL; lia.
      - clear - AAB AB47; lia.
      - lia.
      - intros x Hx.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in Hx.
        cbn [outside]. refine (conj _ I); clear - Hx ALO AL; lia. }
    assert (V' : VAT psegs m' (V_A F) c).
    { destruct (ArmBandA.frA_facts F AOK) as (cf & INF & FS & FB & F8).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FB.
      unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      cbn [disjoint_from]. unfold V_A, A_V_OFF, VSIZE. refine (conj _ I); clear - FB FS ALO AL; lia. }
    assert (SCR' : scratch_okA m' d LA).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA _ m m' d d LA SCR eq_refl MU WM);
        try (cbn [disjoint_from]; refine (conj _ I); clear - ALO AL; lia).
      intros b Hb. cbn [disjoint_from].
      pose proof (A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP
                    ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as BB.
      refine (conj _ I); clear - BB ALO AL; lia. }
    (* ---- the relation at m' (minvc_close_armA over the warm stack band) ---- *)
    assert (MC' : MemInvAc LIB hp AI glob_shzA F RNG d s m' c).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.minvc_close_armA LIB hp AI glob_shzA
                (ll_frameA _ _ LAWS) (ll_vmA _ _ LAWS) GS_FRAME ACI_FILE ACI_BUF
                F RNG d d s s m m' _ [] c c LA LBL errv);
        [exact MO| exact AOK| exact MU| exact WM| | | exact MI'| exact STK'| exact SO'| reflexivity| exact SZS'
        | exact SCR'| exact V'| exact REL| exact WF| reflexivity ..].
      - apply warmA_cons_stk; [apply Z.le_refl| apply Z.le_refl| apply warmA_nil].
      - intros iv []. }
    (* ---- the post ---- *)
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact BDR|]. split; [exact MC'|].
    exact (pres_stkB _ _ _ F LA LBL m m' HP AOK MU WM).
  Qed.
End DBoundSiteAProof.
