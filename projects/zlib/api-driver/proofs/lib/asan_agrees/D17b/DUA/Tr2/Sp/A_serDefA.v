(*                        (                , for           ): D17b/DUA/Tr2/Sp/A_serDefA.v, r2 EDITION. ArmStmtA's
   ser_stmtA for K_DEF over the model (design (i),               SD := ser_stmtA LIB LibRepA.hpA AI glob_shzA K_DEF
   (ASpMach.ser_def_streamfA ZArmsModel.ZSD)), word for word. The frame: A_serWrapSwA.ser_wrapSwA (ed.5: both frames,
   ser_win free, K at any 12 bytes of L0's shadow). The body: A_serEntA.ser_dispA (kind 3) -> A_serKDefA.ser_kdheadA
   (KD_HEAD) -> A_serZsA.ser_zsA true (ZS_D) -> A_serKDefA.ser_kdtailA (KD_TAIL) -> the hand-back.
   Section hypotheses: A_serWrapA's r2 set without LR_FRAMEsw (at LIB it is A_serKeepI.LR_FRAMEsw_I, a lemma); SERWIN,
   11-15's law, replaces           's GS_SW (too weak: no asan_win) (                    , SI and SD); ERRMSGS
   (ErrMsgsA.errmsgs_lawA,                  ; the bytes by the image-only A_errmsgbA.errmsgb_A); ZP / ZB / ZG
   (A_serKDefA's three zlib contracts). 11-15's LR_DEF / LR_NOWIN13 / TAIL8 / DGD are gone: design (i) states SD over
   ZSD at LIB, and the window bound comes from the stream's RDI conjunct (ATopKitA.srep_defA_rdiA,
   ZdNoGuardU.rdi_win13_false).
   The proof is A_serInfA's (SI, line 68) with K_DEF's windows: the slot's stream rides LibRepA's frame law from the
   call's entry memory (block bytes by keepA, their shadow pinned by the heap, KD_HEAD's and ZS_D's writes missing
   them); the tables by ZtRepLawsA.trepA_fp; msg by ZdRepA.zmsg_defA (Z_NULL, or z_errmsg's entry: ERRMSGS +
   A_errmsgbA at p := ma mod 2^64); SI's generic helpers are A_serInfA's, imported (   ). The hand-back gives L0's
   shadow as any 12 bytes: bytes 0 .. 3 and 9 .. 11 kept, 4 / 6 / 8 KD_TAIL's, 5 / 7 still cells (c1_keepSD). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2 DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem SysStep MState ZBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA FrameOccA RtCellsA FrameA FrameOccAnyA Callee6a CalleeF6a CalleeI6a GlobRelroHeapA RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA ZRepA ZtRepA ZtRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdStmtA ZdStmt2A ZdStmt2GDA A_dbStmt ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdNoGuardU ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA ArmFrameA ShadowKitA EntryKitA A_serEntA A_serRelA A_serBytesA A_serU32A A_serZsA A_serKeepA A_serKeepI A_serWrapSwA A_serKDefA A19_topA LibRepA LibRepAP A_notemsgS A_strlenA ASpMach A_hputA A_sitesA A_ksiteA A_hclearA A_refileA ErrMsgsA A_errmsgbA ATopKitA A_serInfA A_msgbA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_irwStmt A_uwbodyF A_i2wKitA A_iinitF A_igdF A_isyncKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsModel ZSerPub.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** SD's local helpers (the generic ones are A_serInfA's, imported:    ) *)
(* ===================================================================== *)
(** KD_HEAD's and ZS_D's writes together (from the dispatch memory to KD_TAIL's) *)
Definition sd_hzW (L0 SPF S sp : Z) : list (Z * Z) :=
  [(L0 + 32, L0 + 68); (shadow_of L0 + 4, shadow_of L0 + 9); (SPF + 16, SPF + 32); (S, S + 20);
   (sp - 4144, sp); (shadow_of (sp - 4144), shadow_of (sp - 48)); (S, S + 20)].

Lemma sd_hzW_kd : forall L0 SPF S sp x, outside (sd_hzW L0 SPF S sp) x ->
  outside [(L0 + 32, L0 + 68); (shadow_of L0 + 4, shadow_of L0 + 9); (SPF + 16, SPF + 32); (S, S + 20)] x.
Proof. intros L0 SPF S sp x O. unfold sd_hzW in O. cbn [outside] in O |- *. tauto. Qed.

Lemma sd_hzW_zs : forall L0 SPF S sp x, outside (sd_hzW L0 SPF S sp) x ->
  outside [(sp - 4144, sp); (shadow_of (sp - 4144), shadow_of (sp - 48)); (S, S + 20)] x.
Proof. intros L0 SPF S sp x O. unfold sd_hzW in O. cbn [outside] in O |- *. tauto. Qed.

Lemma sd_hzW_munch : forall L0 SPF S sp (m2 m3 m4 : mem),
  munch [(L0 + 32, L0 + 68); (shadow_of L0 + 4, shadow_of L0 + 9); (SPF + 16, SPF + 32); (S, S + 20)] m2 m3 ->
  munch [(sp - 4144, sp); (shadow_of (sp - 4144), shadow_of (sp - 48)); (S, S + 20)] m3 m4 ->
  munch (sd_hzW L0 SPF S sp) m2 m4.
Proof.
  intros L0 SPF S sp m2 m3 m4 M3 M4. eapply munch_trans.
  - eapply munch_weaken; [| exact M3]. intros x O. exact (sd_hzW_kd L0 SPF S sp x O).
  - eapply munch_weaken; [| exact M4]. intros x O. exact (sd_hzW_zs L0 SPF S sp x O).
Qed.

(** KD_TAIL's writes (A_serKDefA.ser_kdtailA's munch) *)
Definition sd_ktW (L0 S sp lo : Z) : list (Z * Z) :=
  [(lo, sp); (S, S + 20); (L0 + 32, L0 + 68); (shadow_of L0 + 4, shadow_of L0 + 9);
   (AddrA.d_ser_win, AddrA.d_ser_win + 32768)].

(** a byte cell above the image stays a cell (some byte) across a writable-view growth *)
Lemma c1_keepSD : forall (m m' : mem) A b, rw_cells psegs m A [C1 b] -> wmono psegs m m' -> AddrA.img_hi <= A ->
  exists b', rw_cells psegs m' A [C1 b'].
Proof.
  intros m m' A b (_ & WR) WM HA.
  change (Z.of_nat (cells_size [C1 b])) with 1 in WR.
  pose proof (Frame.wr_at_transport psegs m m' A 1 WR WM) as (A0 & A1 & W).
  pose proof (W 0 ltac:(lia)) as W0. rewrite Z.add_0_r in W0.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.ref_wview_overlay in W0
    by (rewrite wa_unsigned by lia; lia).
  destruct (m' (wa A)) as [b'|] eqn:E; [| contradiction].
  exists b'. split.
  - split; [cbn; tauto|]. split; [lia|]. split; [cbn; lia|].
    intros i Hi. cbn in Hi. replace i with 0%nat by lia. cbn. rewrite Z.add_0_r. unfold mrd. rewrite E. reflexivity.
  - change (Z.of_nat (cells_size [C1 b'])) with 1. split; [lia|]. split; [lia|].
    intros i Hi. replace i with 0 by lia. rewrite Z.add_0_r.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.ref_wview_overlay by (rewrite wa_unsigned by lia; lia).
    rewrite E. discriminate.
Qed.

(** one byte cell in front of a cell list *)
Lemma c1_consSD : forall (m : mem) A b cs, rw_cells psegs m A [C1 b] -> rw_cells psegs m (A + 1) cs ->
  rw_cells psegs m A (C1 b :: cs).
Proof.
  intros m A b cs H1 H2. apply (proj2 (Stdio_pure.rw_cells_app psegs m A [C1 b] cs)). split; [exact H1|].
  change (Z.of_nat (cells_size [C1 b])) with 1. exact H2.
Qed.

(** the deflate stream's block intervals (ZdDeflRepA's, the same flat_map as A_irwStmt's) *)
Lemma blk_ivlsA_forallSD : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (ab3_addr blk, ab3_addr blk + ab3_size blk)) ->
  Forall P (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA L ids).
Proof. intros L ids P H. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A19_topA.blk_ivlsIA_forall19 L ids P H). Qed.

Section SerDefKitA.
  Context {rc : runConstT}.

  (** a library block's byte and its shadow byte lie outside sd_hzW *)
  Lemma blk_outSD : forall L0 SPF S sp A k a,
    ATOP + 4096 <= sp - 4144 -> sp <= SPF -> SPF + 256 <= S -> S + 20 <= 2^47 ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk A (A + k) -> A + k <= ATOP ->
    (A + k <= L0 \/ L0 + 128 <= A) -> A <= a < A + k ->
    outside (sd_hzW L0 SPF S sp) a /\ outside (sd_hzW L0 SPF S sp) (shadow_of a).
  Proof.
    intros L0 SPF S sp A k a H1 H2 H3 H4 HL HB HT HD Ha. pose proof (@ATOP_lo rc) as AL.
    unfold sd_hzW, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div. unfold SHB. cbn [outside].
    Z.div_mod_to_equations.
    split.
    - repeat split; try exact I; lia.
    - repeat split; try exact I; lia.
  Qed.

  (** an image byte, and the image's shadow, lie outside sd_hzW *)
  Lemma img_outSD : forall L0 SPF S sp a,
    ATOP + 4096 <= sp - 4144 -> sp <= SPF -> SPF + 256 <= S ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    0 <= a < AddrA.img_hi -> outside (sd_hzW L0 SPF S sp) a.
  Proof.
    intros L0 SPF S sp a H1 H2 H3 HL Ha. pose proof (@ATOP_lo rc) as AL.
    unfold sd_hzW, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div. unfold SHB. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  Lemma imgsh_outSD : forall L0 SPF S sp x,
    ATOP + 4096 <= sp - 4144 -> sp <= SPF -> SPF + 256 <= S ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    SHB <= x <= shadow_of AddrA.img_hi -> outside (sd_hzW L0 SPF S sp) x.
  Proof.
    intros L0 SPF S sp x H1 H2 H3 HL Hx. pose proof (@ATOP_lo rc) as AL.
    unfold sd_hzW, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** the stack below sp lies outside KD_HEAD's writes *)
  Lemma stk_out_kdSD : forall L0 SPF S sp lo x,
    ATOP + 4096 <= lo -> lo <= x < sp -> sp <= SPF -> SPF + 256 <= S -> (L0 = sp \/ L0 + 128 <= ATOP) -> sp <= 2^47 ->
    outside [(L0 + 32, L0 + 68); (shadow_of L0 + 4, shadow_of L0 + 9); (SPF + 16, SPF + 32); (S, S + 20)] x.
  Proof.
    intros L0 SPF S sp lo x H1 Hx H2 H3 HL H4. pose proof (@ATOP_lo rc) as AL.
    rewrite !shadow_of_div. unfold SHB. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** S's three shadow bytes lie outside KD_HEAD's writes, and outside sd_hzW *)
  Lemma ssh_out_kdSD : forall L0 SPF S sp x,
    ATOP + 4096 <= sp -> sp <= SPF -> SPF + 256 <= S -> S + 20 <= 2^47 -> (L0 = sp \/ L0 + 128 <= ATOP) ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    shadow_of S <= x < shadow_of S + 3 ->
    outside [(L0 + 32, L0 + 68); (shadow_of L0 + 4, shadow_of L0 + 9); (SPF + 16, SPF + 32); (S, S + 20)] x.
  Proof.
    intros L0 SPF S sp x H1 H2 H3 H4 HL HR Hx. pose proof (@ATOP_lo rc) as AL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  Lemma ssh_out_hzSD : forall L0 SPF S sp x,
    ATOP + 4096 <= sp - 4144 -> sp <= SPF -> SPF + 256 <= S -> S + 20 <= 2^47 -> (L0 = sp \/ L0 + 128 <= ATOP) ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    shadow_of S <= x < shadow_of S + 3 -> outside (sd_hzW L0 SPF S sp) x.
  Proof.
    intros L0 SPF S sp x H1 H2 H3 H4 HL HR Hx. pose proof (@ATOP_lo rc) as AL.
    unfold sd_hzW, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** the stack's shadow below sp lies outside KD_HEAD's writes *)
  Lemma stksh_out_kdSD : forall L0 SPF S sp lo x,
    ATOP + 4096 <= lo -> shadow_of lo <= x < shadow_of sp -> lo <= sp -> sp <= SPF -> SPF + 256 <= S -> S + 20 <= 2^47 ->
    (L0 = sp \/ L0 + 128 <= ATOP) ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    outside [(L0 + 32, L0 + 68); (shadow_of L0 + 4, shadow_of L0 + 9); (SPF + 16, SPF + 32); (S, S + 20)] x.
  Proof.
    intros L0 SPF S sp lo x H1 Hx H2 H3 H4 H5 HL HR. pose proof (@ATOP_lo rc) as AL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** the stack's shadow outside ZS_D's shadow window lies outside sd_hzW *)
  Lemma stksh_out_hzSD : forall L0 SPF S sp lo x,
    ATOP + 4096 <= lo -> lo <= sp - 4144 -> sp mod 16 = 0 -> sp <= SPF -> SPF + 256 <= S -> S + 20 <= 2^47 ->
    (L0 = sp \/ L0 + 128 <= ATOP) ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    (shadow_of lo <= x < shadow_of (sp - 4144) \/ shadow_of (sp - 48) <= x < shadow_of sp) ->
    outside (sd_hzW L0 SPF S sp) x.
  Proof.
    intros L0 SPF S sp lo x H1 H2 H16 H3 H4 H5 HL HR Hx. pose proof (@ATOP_lo rc) as AL.
    unfold sd_hzW, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** L0's three cells, their shadow window and the frame's two slots lie outside ZS_D's writes *)
  Lemma l0_out_zsSD : forall L0 SPF S sp x,
    ATOP + 4096 <= sp - 4144 -> sp <= SPF -> SPF + 256 <= S -> S + 20 <= 2^47 -> (L0 = sp \/ L0 + 128 <= ATOP) ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    (L0 + 32 <= x < L0 + 68 \/ shadow_of L0 + 4 <= x < shadow_of L0 + 9 \/ SPF + 16 <= x < SPF + 32) ->
    outside [(sp - 4144, sp); (shadow_of (sp - 4144), shadow_of (sp - 48)); (S, S + 20)] x.
  Proof.
    intros L0 SPF S sp x H1 H2 H3 H4 HL HR Hx. pose proof (@ATOP_lo rc) as AL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** L0's shadow bytes 0 .. 3 and 9 .. 11 lie outside every write of the body *)
  Lemma l0sh_out_allSD : forall L0 SPF S sp lo x,
    ATOP + 4096 <= lo -> lo <= sp - 4144 -> sp <= SPF -> SPF + 256 <= S -> S + 20 <= 2^47 ->
    (L0 = sp \/ L0 + 128 <= ATOP) ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    (shadow_of L0 <= x < shadow_of L0 + 4 \/ shadow_of L0 + 9 <= x < shadow_of L0 + 12) ->
    outside (sd_hzW L0 SPF S sp) x /\ outside (sd_ktW L0 S sp lo) x.
  Proof.
    intros L0 SPF S sp lo x H1 H2 H3 H4 H5 HL HR Hx. pose proof (@ATOP_lo rc) as AL.
    unfold sd_hzW, sd_ktW, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    split.
    - repeat split; try exact I; lia.
    - repeat split; try exact I; lia.
  Qed.

  (** the stack's shadow lies outside KD_TAIL's writes *)
  Lemma stksh_out_ktSD : forall L0 S sp lo x,
    ATOP + 4096 <= lo -> lo <= sp - 4144 -> sp + 256 <= S -> S + 20 <= 2^47 -> (L0 = sp \/ L0 + 128 <= ATOP) ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    shadow_of lo <= x < shadow_of sp -> outside (sd_ktW L0 S sp lo) x.
  Proof.
    intros L0 S sp lo x H1 H2 H3 H4 HL HR Hx. pose proof (@ATOP_lo rc) as AL.
    unfold sd_ktW, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** the body's hand-back window (A_serWrapSwA.ser_bodySwA's K) covers KD_HEAD's, ZS_D's and KD_TAIL's writes *)
  Lemma hz_sub_bodySD : forall L0 S sp lo s1,
    lo <= sp - 4144 -> 0 <= sp - 8192 ->
    sub_fp (sd_hzW L0 (s1 - 160) S sp)
      [(lo, sp); (shadow_of (sp - 8192), shadow_of sp); (S, S + 20); (s1 - 152, s1 - 112); (L0 + 24, L0 + 96);
       (shadow_of L0, shadow_of L0 + 12); (AddrA.d_ser_win, AddrA.d_ser_win + AddrA.dz_ser_win)].
  Proof.
    intros L0 S sp lo s1 H1 H2 x O. unfold sd_hzW. cbn [outside] in O |- *.
    destruct O as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _).
    assert (M1 : shadow_of (sp - 8192) <= shadow_of (sp - 4144))
      by (rewrite !shadow_of_div; apply Zplus_le_compat_r, Z.div_le_mono; lia).
    assert (M2 : shadow_of (sp - 48) <= shadow_of sp)
      by (rewrite !shadow_of_div; apply Zplus_le_compat_r, Z.div_le_mono; lia).
    repeat split; try exact I;
      [clear - O5; lia| clear - O6; lia| clear - O4; lia| clear - O3; lia| clear - O1 H1; lia| clear - O2 M1 M2; lia
      | clear - O3; lia].
  Qed.

  Lemma kt_sub_bodySD : forall L0 S sp lo s1,
    sub_fp (sd_ktW L0 S sp lo)
      [(lo, sp); (shadow_of (sp - 8192), shadow_of sp); (S, S + 20); (s1 - 152, s1 - 112); (L0 + 24, L0 + 96);
       (shadow_of L0, shadow_of L0 + 12); (AddrA.d_ser_win, AddrA.d_ser_win + AddrA.dz_ser_win)].
  Proof.
    intros L0 S sp lo s1 x O. unfold sd_ktW. cbn [outside] in O |- *.
    destruct O as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _).
    repeat split; try exact I; [clear - O1; lia| clear - O3; lia| clear - O5; lia| clear - O6; lia| clear - O7; lia].
  Qed.

  (** a slice of one of L0's cells (offset o, 4 bytes): inside L0's 128 bytes and their 16 shadow bytes *)
  Lemma l0_slice_rngSD : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) L0 o P n,
    L0 mod 32 = 0 -> 0 <= L0 -> o mod 16 = 0 -> 32 <= o <= 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG L0 128 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of L0) 16 ->
    L0 + o <= P -> P + n <= L0 + o + 4 -> 0 < n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG P n
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n.
  Proof.
    intros RNG L0 o P n L32 L0P O16 OR R1 R2 H1 H2 H3. split.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R1| lia| lia].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R2| |];
        rewrite ?shadow_of_div; unfold SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia.
  Qed.

  (** one of L0's 4-byte cells (offset o) as a slice: its shadow byte is 4 (KD_HEAD's), its 64-aligned window inside
      L0's 128 bytes, whose 16 shadow bytes are writable (ser_bodySwA ed.4's shw fact) *)
  Lemma l0_sliceSD : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (m m2 : mem) L0 o,
    L0 mod 32 = 0 -> 0 <= L0 -> o mod 16 = 0 -> 32 <= o <= 64 ->
    (L0 + 128 <= SHB \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG L0 128 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of L0) 16 ->
    rw_cells psegs m (shadow_of L0 + o / 8) [C1 (Z_to_bv 8 4)] -> shw psegs m2 L0 128 -> wmono psegs m2 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m (L0 + o) 4.
  Proof.
    intros RNG m m2 L0 o L32 L0P O16 OR AMR R1 R2 SB SW WM P k H1 H2 H3.
    destruct (l0_slice_rngSD RNG L0 o P k L32 L0P O16 OR R1 R2 H1 H2 H3) as (RR1 & RR2).
    split; [| split; [| split; [exact RR1| exact RR2]]].
    - exists 4. split.
      + right. split; [lia|]. clear - L32 O16 H1 H2 H3 L0P. Z.div_mod_to_equations. lia.
      + unfold u8ro, shz_bytes.
        assert (EN : nshz P k = 1%nat).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          replace ((P + k - 1) / 8 - P / 8 + 1) with 1; [reflexivity|].
          clear - L32 O16 H1 H2 H3 L0P. Z.div_mod_to_equations. lia. }
        rewrite EN. cbn [Nat.pred repeat app].
        assert (ES : shadow_of P = shadow_of L0 + o / 8)
          by (rewrite !shadow_of_div; clear - L32 O16 OR H1 H2 H3 L0P; Z.div_mod_to_equations; lia).
        rewrite ES. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at psegs m _ _ SB).
    - split; [unfold amem_rng; unfold SHB, HIGHMEM_LO in *; clear - AMR H1 H2 H3 OR L0P; lia|].
      split; [clear - H1 H2; lia|].
      exists (64 * ((L0 + o) / 64)), (64 * ((L0 + o) / 64) + 64).
      split; [clear; Z.div_mod_to_equations; lia|].
      split; [clear; Z.div_mod_to_equations; lia|].
      split; [clear - H1; Z.div_mod_to_equations; lia|].
      split; [clear - L32 O16 OR H2; Z.div_mod_to_equations; lia|].
      replace (64 * ((L0 + o) / 64) + 64 - 64 * ((L0 + o) / 64)) with 64 by lia.
      pose proof (ShadowKitA.shw_sub psegs m2 L0 128 (64 * ((L0 + o) / 64)) 64 ltac:(clear - L0P; lia)
                    ltac:(clear - L32 O16 OR L0P; Z.div_mod_to_equations; lia) ltac:(clear - L0P; lia)
                    ltac:(clear - L32 O16 OR; Z.div_mod_to_equations; lia)
                    ltac:(clear - AMR; unfold HIGHMEM_LO, SHB in AMR; lia) SW) as SW64.
      unfold ShadowWrA.shw in *. eapply Frame.wr_at_transport; [exact SW64| exact WM].
  Qed.
End SerDefKitA.

Section SerDefA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.librepA
                                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdRepA.srep_defA
                                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA
                                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtRepA.trepA
                                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtRepA.tfpA).
  (** A_serWrapSwA's laws, without LR_FRAMEsw (a lemma at LIB) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdout__buf + 0x428) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  Hypothesis HSM1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccAnyA.stack_malloc_any6a AHEAPa 1.
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI.
  (** ser_win's cells, shadow and window (11-15's SERWIN, re-pointed to AddrA.d_ser_win) *)
  Hypothesis SERWIN : forall m, glob_shzA m -> mem_inv psegs m ->
    (exists jw, rw_cells psegs m AddrA.d_ser_win [CB (Z.to_nat 40960) jw]) /\ shz psegs m AddrA.d_ser_win 32768
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m AddrA.d_ser_win 32768.
  (** deflate's z_errmsg texts: shadow and window (ErrMsgsA's law) *)
  Hypothesis ERRMSGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ErrMsgsA.errmsgs_lawA glob_shzA.
  (** the three zlib calls (A_serKDefA's) *)
  Hypothesis ZP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePending_stmtA.
  Hypothesis ZB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.deflateBound_stmtA.
  Hypothesis ZG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2GDA.deflateGetDictionary_stmtA2.

  Lemma ser_defA : ser_stmtA LIB OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.hpA AI glob_shzA DslZlib.K_DEF
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpMach.ser_def_streamfA
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsModel.ZSD).
  Proof.
    unfold ser_stmtA.
    intros F RNG d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 t3 t4 t5 t6 FR fc m AOK FP MO DI SC0 S1E SAB STP SZS SWS HI NTH SF -> -> -> RA -> -> -> -> FRM.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpMach.ser_def_streamfA in SF.
    destruct o as [bs|bs|z ds|z ist]; try discriminate SF. injection SF as <-.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKeepI.LR_FRAMEsw_I) as LR_FRAMEsw.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & _).
    pose proof FP as (RSTK & RSTKS & RIMG & RIMGS & RFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in LOS.
    pose proof S1E as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (SEQ : S_A F = ac_s1 F + 568) by (unfold S_A, A_S_OFF; reflexivity).
    assert (HIn : (N.to_nat i < 16)%nat) by lia.
    assert (INE : In (nthN i (d_h d) h_empty) (d_h d)).
    { pose proof DI as [DWF _ _ _ _ _]. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ DWF) as HL. lia. }
    assert (RN : 0 <= n < 2^64).
    { pose proof DI as [DWF _ _ _ _ _].
      pose proof (proj1 (Forall_forall _ _) (vw_h _ DWF) _ INE) as (_ & X). rewrite NTH in X. exact X. }
    set (pv := nthN i (pws c) 0) in *.
    set (cs := [C8 (wz (fnv64 (firstn (Z.to_nat 4194304) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsModel.ZSD (d_t d) n z ds))));
                C8 (wz (zlength (firstn (Z.to_nat 4194304) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsModel.ZSD (d_t d) n z ds))));
                C4 (wz (if zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsModel.ZSD (d_t d) n z ds) <=? 4194304 then 0 else 1))]).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_mono.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serWrapSwA.ser_wrapSwA with (cs := cs) (r := 0) (kind := 3);
        try eassumption.
      - lia.
      - reflexivity.
      - (* the body: the dispatch's kind-3 branch, KD_HEAD, ZS_D, KD_TAIL *)
        intros Q LA LBL errv m2 Fk L0 sp0 LB2 y1 y5 y6 y7 z12 z13 z14 z15 z16 y17 y28 y29 y30 y31 FRG
               MO' KEEP2 MUV FRM' HA2 MI2 SC2 SZS2 ST2 SZ2 GL SHP SWL K.
        pose proof MO' as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                           & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
        fold (LBa F LA LBL) in HP.
        (* ---- the frame (as SI): LB2 holds the call's heap list; sp0, L0 and its 128 bytes ---- *)
        assert (INB2 : forall b, In b (LBa F LA LBL) -> In b LB2)
          by (intros b Hb; destruct FRM' as [(_ & _ & _ & ->)|(_ & _ & _ & _ & -> & _)]; [exact Hb| right; exact Hb]).
        assert (INL : forall b, In b (ac_lb F ++ LA ++ LBL) -> In (to_ablock b) LB2)
          by (intros b Hb; apply INB2; apply In_LBa_l; exact Hb).
        assert (SP0 : (sp0 = ac_s1 F - 256 \/ sp0 = ac_s1 F - 160) /\ (L0 = sp0 \/ L0 + 128 <= ATOP)).
        { destruct FRM' as [(_ & EL & ES & _)|(_ & EL & ES & ABK & _ & _)].
          - split; [left; lia| left; lia].
          - split; [right; exact ES| right].
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in ABK.
            change (2 ^ (6 + 1)) with 128 in ABK. clear - ABK EL AL. lia. }
        (* KD_HEAD's placement line: the real stack with the frame above, or the class-1 fake frame *)
        assert (PLC : (ATOP + 4096 <= L0 /\ L0 + 96 <= ac_s1 F - 160)
                      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk L0
                           (L0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1)).
        { destruct FRM' as [(_ & EL & _ & _)|(_ & EL & _ & ABK & _ & _)].
          - left. subst L0. clear - ALO LOS ESPn. lia.
          - right. rewrite EL. exact ABK. }
        assert (L0R : L0 mod 32 = 0 /\ 0 < L0
                      /\ ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
                           /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
                          \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47))
                      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG L0 128
                      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of L0) 16).
        { destruct FRM' as [(_ & EL & ES & _)|(FK0 & EL & ES & ABK & ELB & F64)].
          - subst L0.
            split; [clear - A32 ESPn; Z.div_mod_to_equations; lia|].
            split; [clear - ALO LOS ESPn AL; lia|].
            split; [right; unfold HIGHMEM_LO; clear - ALO LOS ESPn AL SPAB AB47; lia|].
            split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - LOS ESPn; lia| clear - STOP ESPn; lia]|].
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTKS| |]; rewrite !shadow_of_div;
              clear - LOS ESPn STOP; Z.div_mod_to_equations; lia.
          - subst L0.
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HA2) as (_ & FZ).
            rewrite ELB in FZ.
            destruct (FZ 1 Fk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1) (or_introl eq_refl))
              as (FZ1 & FZ2 & _).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in FZ2, ABK.
            change (2 ^ (6 + 1)) with 128 in FZ2, ABK.
            pose proof RFK as (RF1 & RF2 & _).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in RF1, RF2.
            split; [clear - F64; Z.div_mod_to_equations; lia|].
            split; [exact FK0|].
            split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk in ABK; unfold HIGHMEM_LO;
                    clear - ABK AH; lia|].
            split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RF1| clear - FZ1; lia| clear - FZ2; lia]|].
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RF2.
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RF2| |]; rewrite shadow_of_div; unfold SHB;
              rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - FZ1 FZ2 F64; Z.div_mod_to_equations; lia. }
        assert (BAP : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
                        /\ ab3_addr b + ab3_size b <= ATOP /\ (ab3_addr b + ab3_size b <= L0 \/ L0 + 128 <= ab3_addr b)).
        { intros b Hb. pose proof (blkA_range AI _ _ _ F LA LBL m b HP Hb) as (BR1 & BR2 & BR3).
          split; [exact BR1|]. split; [exact BR3|].
          destruct FRM' as [(_ & EL & _ & _)|(_ & EL & _ & _ & ELB & _)].
          - left. rewrite EL. clear - BR3 ALO LOS ESPn. lia.
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _
                          (to_ablock b)
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 1) Fk
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1))
                          HA2 (INL b Hb) ltac:(rewrite ELB; left; reflexivity)
                          ltac:(destruct b as [[p A] k]; unfold to_ablock; discriminate)) as DJ.
            destruct b as [[p A] k]. unfold to_ablock, ab3_addr, ab3_size in *.
            cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in DJ |- *.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in DJ.
            change (2 ^ (6 + 1)) with 128 in DJ. rewrite EL. exact DJ. }
        destruct SP0 as (SPV & LSP). destruct L0R as (L32 & L0P & L0B & RL0 & RSL0).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
          as (_ & TOPA & TOP47 & _).
        set (SPF := ac_s1 F - 160) in *.
        assert (G1 : ATOP + 4096 <= sp0 - 4144) by (clear - SPV ALO LOS ESPn; lia).
        assert (G2 : sp0 <= S_A F) by (clear - SPV SEQ; lia).
        assert (G3 : S_A F + 20 <= 2^47) by (clear - SAB AB47; lia).
        assert (G5 : sp0 <= SPF) by (clear - SPV; unfold SPF; lia).
        assert (G6 : SPF + 256 <= S_A F) by (clear - SEQ; unfold SPF; lia).
        assert (G4 : sp0 + 256 <= S_A F) by (clear - SPV SEQ; lia).
        assert (SP16 : sp0 mod 16 = 0) by (clear - SPV A32 ESPn; Z.div_mod_to_equations; lia).
        assert (SP47 : sp0 <= 2^47) by (clear - SPV ESPn SPAB AB47; lia).
        (* ---- the library at any memory that agrees with the dispatch memory outside sd_hzW (SI's LRX) ---- *)
        assert (LRX : forall m', (forall a, 0 <= a < 2^64 -> outside (sd_hzW L0 SPF (S_A F) sp0) a ->
                                    m' (Mem.wa a) = m2 (Mem.wa a)) ->
                  LIB m' d (pws c) LA LBL).
        { intros m' OUT. apply (LR_FRAMEsw m m' d (pws c) LA LBL LR); [| eapply arena_chain_blocks_ofA; exact CH].
          intros a Ha HC.
          assert (E : m' (Mem.wa a) = m (Mem.wa a)).
          { destruct HC as [(b & Hb & Hr)|[(b & Hb & Hr)|[(Hd & _)|(a' & Ha' & ->)]]].
            - assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
              destruct (BAP b HbA) as (B1 & B2 & B3).
              rewrite OUT; [| exact Ha| exact (proj1 (blk_outSD L0 SPF (S_A F) sp0 (ab3_addr b) (ab3_size b) a G1 G5 G6 G3 L0B B1 B2 B3 Hr))].
              apply KEEP2; [exact Ha|]. right; right; left. exists b. split; [exact HbA| exact Hr].
            - assert (HbA : In b (ac_lb F ++ LA ++ LBL))
                by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hb).
              destruct (BAP b HbA) as (B1 & B2 & B3).
              rewrite OUT; [| exact Ha| exact (proj1 (blk_outSD L0 SPF (S_A F) sp0 (ab3_addr b) (ab3_size b) a G1 G5 G6 G3 L0B B1 B2 B3 Hr))].
              apply KEEP2; [exact Ha|]. right; right; left. exists b. split; [exact HbA| exact Hr].
            - unfold A_DSLC_LO, A_DSLC_HI in Hd.
              rewrite OUT; [| exact Ha| apply (img_outSD L0 SPF (S_A F) sp0 a G1 G5 G6 L0B); clear - Hd; lia].
              apply KEEP2; [exact Ha|]. left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI.
              clear - Hd. lia.
            - assert (HB : exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
              { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; (split; [| exact Hr]).
                - apply in_or_app; right; apply in_or_app; right; exact Hb.
                - apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hb. }
              destruct HB as (b & HbA & Hr). destruct (BAP b HbA) as (B1 & B2 & B3).
              rewrite OUT; [| exact Ha| exact (proj2 (blk_outSD L0 SPF (S_A F) sp0 (ab3_addr b) (ab3_size b) a' G1 G5 G6 G3 L0B B1 B2 B3 Hr))].
              destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
              pose proof (In_LBa_l F LA LBL (p, A, k) HbA) as IN. unfold to_ablock in IN. cbn [fst snd] in IN.
              destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a'
                          HP IN HA2 (INB2 _ IN) Hr) as [E2 _].
              exact E2. }
          split; [exact E| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serInfA.wview_eqSI; exact E]. }
        (* the slot's stream and the tables in a library representation, at one header map *)
        assert (SLOTX : forall m', LIB m' d (pws c) LA LBL -> exists HA',
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdRepA.srep_defA m'
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.bmapA (d_blocks d) LBL) HA' pv z ds
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtRepA.trepA m' (d_t d) LA HA').
        { intros m' (HA' & LX'). exists HA'. pose proof LX' as (_ & (TR' & SLOTS) & _).
          pose proof (SLOTS (N.to_nat i) HIn) as SR. rewrite <- !nthN_nth, NTH in SR.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.slot_repA in SR.
          cbn [h_kind h_p h_n OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.kind_ofA] in SR.
          destruct SR as (_ & _ & _ & SRD). split; [exact SRD| exact TR']. }
        (* the z_stream's block and the gz header line, at the call's entry *)
        pose proof LR as (HA0 & LX0).
        assert (BI : exists bi, In bi (ac_lb F ++ LA ++ LBL) /\ pv = ab3_addr bi + 16 /\ 16 + 112 <= ab3_size bi).
        { pose proof LX0 as (_ & (_ & SLOTS0) & _).
          pose proof (SLOTS0 (N.to_nat i) HIn) as SR0. rewrite <- !nthN_nth, NTH in SR0.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.slot_repA in SR0.
          cbn [h_kind h_p h_n OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.kind_ofA] in SR0.
          destruct SR0 as (_ & _ & (bi & Hbi & Epv & Hni) & _). exists bi.
          split; [apply in_or_app; right; apply in_or_app; left;
                  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileA.pay_arena_InA; exact Hbi|].
          split; [exact Epv| exact Hni]. }
        destruct BI as (bi & HbiL & Epv & Hni).
        destruct (BAP bi HbiL) as (BI1 & BI2 & BI3).
        assert (GZN : ds_gzhead ds <> 0 ->
                      In (ds_gzhead ds) (map fst (DslZlib.zt_heads (d_t d)))
                      /\ (forall l, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name
                                      (DslZlib.hd_lookup (DslZlib.zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l)
                      /\ (forall l, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment
                                      (DslZlib.hd_lookup (DslZlib.zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l)).
        { pose proof LX0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI0 & _).
          pose proof ZTI0 as (_ & _ & GZ & _).
          intros NZ. destruct (GZ _ z ds INE ltac:(rewrite NTH; reflexivity)) as [E|(INH & HN1 & HN2)];
            [contradiction| exact (conj INH (conj HN1 HN2))]. }
        (* the dispatch memory's runtime cells, strlen's slots and image shadow *)
        assert (RT2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m2)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ m _ _ _ _ m2 HP HA2 RT).
        assert (RRS2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeI6a.rt_real_slots m2)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobRelroHeapA.rtsl_heapA AI _ _ _ _ m2 HA2).
        assert (GSm2 : glob_shzA m2).
        { apply (GS_ACI m m2 GS). intros a Ha. pose proof Ha as (iv & IN & Hr).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HIm.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HIm.
          assert (SB : 0 <= shadow_of a < 2^64)
            by (rewrite shadow_of_div; unfold SHB; clear - Hr HIm HL; Z.div_mod_to_equations; lia).
          assert (E : m2 (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))).
          { apply KEEP2; [exact SB|]. right; right; right; right. exists a.
            split; [left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI; clear - Hr HIm HL; lia
                   | reflexivity]. }
          split; [exact E| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serInfA.wview_eqSI; exact E]. }
        (* S's shadow, S's cells, the three cells, their shadow bytes and the frame's two slots at the dispatch *)
        assert (SZQ : bytes_at psegs m2 (Z.shiftr (S_A F) 3 + SHB) (repeat (Z_to_bv 8 0) 3)).
        { unfold shz0, u8ro, shadow_of in SZS2.
          replace (nshz (S_A F) 20) with 3%nat in SZS2; [exact SZS2|].
          unfold nshz. replace (Z.shiftr (S_A F + 20 - 1) 3 - Z.shiftr (S_A F) 3 + 1) with 3; [reflexivity|].
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite SEQ. clear - A32 ESPn. Z.div_mod_to_equations. lia. }
        assert (SCE : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serU32A.scellsA m2 (S_A F) []).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serU32A.scellsA. rewrite firstn_nil.
          unfold S_cells0A in SC2. exact SC2. }
        destruct GL as (jg2 & jl & GG & GLc).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_iinitF.rw_cells_CB_sub m2 (L0 + 24) 72 jl 8 4
                      ltac:(clear - G1; lia) ltac:(clear - G1; lia) ltac:(clear - G1; lia) GLc) as FC32.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_iinitF.rw_cells_CB_sub m2 (L0 + 24) 72 jl 24 4
                      ltac:(clear - G1; lia) ltac:(clear - G1; lia) ltac:(clear - G1; lia) GLc) as FC48.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_iinitF.rw_cells_CB_sub m2 (L0 + 24) 72 jl 40 4
                      ltac:(clear - G1; lia) ltac:(clear - G1; lia) ltac:(clear - G1; lia) GLc) as FC64.
        replace (L0 + 24 + 8) with (L0 + 32) in FC32 by lia.
        replace (L0 + 24 + 24) with (L0 + 48) in FC48 by lia.
        replace (L0 + 24 + 40) with (L0 + 64) in FC64 by lia.
        change (Z.to_nat 4) with 4%nat in FC32, FC48, FC64.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wKitA.cb4_cellA in FC32, FC48, FC64.
        (* L0's shadow pattern, byte by byte from 4 *)
        pose proof SHP as SHP'. rewrite <- (firstn_skipn 4 A_serEntA.ser_shpatA) in SHP'.
        destruct (EntryKitA.rw_cells_app psegs m2 (shadow_of L0) _ _ SHP') as (SHa & SHb). clear SHP'.
        change (Z.of_nat (cells_size (firstn 4 A_serEntA.ser_shpatA))) with 4 in SHb.
        change (skipn 4 A_serEntA.ser_shpatA)
          with ([C1 (Z_to_bv 8 (-8))] ++ [C1 (Z_to_bv 8 (-14))] ++ [C1 (Z_to_bv 8 (-8))] ++ [C1 (Z_to_bv 8 (-14))]
                ++ [C1 (Z_to_bv 8 (-8))] ++ [C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-13))]) in SHb.
        destruct (EntryKitA.rw_cells_app psegs m2 _ _ _ SHb) as (SH4 & SHb5). clear SHb.
        destruct (EntryKitA.rw_cells_app psegs m2 _ _ _ SHb5) as (SH5 & SHb6). clear SHb5.
        destruct (EntryKitA.rw_cells_app psegs m2 _ _ _ SHb6) as (SH6 & SHb7). clear SHb6.
        destruct (EntryKitA.rw_cells_app psegs m2 _ _ _ SHb7) as (SH7 & SHb8). clear SHb7.
        destruct (EntryKitA.rw_cells_app psegs m2 _ _ _ SHb8) as (SH8 & SH9). clear SHb8.
        change (Z.of_nat (cells_size [C1 (Z_to_bv 8 (-8))])) with 1 in SH5, SH6, SH7, SH8, SH9.
        change (Z.of_nat (cells_size [C1 (Z_to_bv 8 (-14))])) with 1 in SH6, SH7, SH8, SH9.
        replace (shadow_of L0 + 4 + 1) with (shadow_of L0 + 5) in SH5, SH6, SH7, SH8, SH9 by lia.
        replace (shadow_of L0 + 5 + 1) with (shadow_of L0 + 6) in SH6, SH7, SH8, SH9 by lia.
        replace (shadow_of L0 + 6 + 1) with (shadow_of L0 + 7) in SH7, SH8, SH9 by lia.
        replace (shadow_of L0 + 7 + 1) with (shadow_of L0 + 8) in SH8, SH9 by lia.
        replace (shadow_of L0 + 8 + 1) with (shadow_of L0 + 9) in SH9 by lia.
        (* the frame's two slots [SPF + 16, SPF + 32) inside the gap (ac_s1 F - 152, + 40) *)
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_iinitF.rw_cells_CB_sub m2 (ac_s1 F - 152) 40 jg2 8 16
                      ltac:(clear - G1; lia) ltac:(clear - G1; lia) ltac:(clear - G1; lia) GG) as FS16.
        replace (ac_s1 F - 152 + 8) with (SPF + 16) in FS16 by (unfold SPF; lia).
        pose proof (rw_cells_split_CB psegs m2 (SPF + 16) [] (Z.to_nat 16)
                      (firstn (Z.to_nat 16) (skipn (Z.to_nat 8) jg2)) [] [8; 8]%nat FS16 eq_refl) as FS16b.
        cbn [app mk_CB_cells] in FS16b.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isyncKitA.cb8_c8_inI m2 (SPF + 16) [] _ _) in FS16b.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isyncKitA.cb8_c8_inI m2 (SPF + 16) [_] [] _) in FS16b.
        cbn [app] in FS16b.
        (* the dispatch *)
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serEntA.ser_dispA Q RNG 3);
          [lia| intros [E|E]; exfalso; lia| intros _| intros E; exfalso; lia| intros [E|E]; exfalso; lia].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKDefA.ser_kdheadA Q RNG (S_A F)
                  (Z.shiftr (S_A F) 3 + SHB) L0 SPF pv n []).
        + rewrite SEQ. clear - A32 ESPn. Z.div_mod_to_equations. lia.
        + unfold HIGHMEM_LO. clear - SEQ ALO LOS ESPn AL. lia.
        + exact G3.
        + reflexivity.
        + rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB. clear - SEQ ALO LOS ESPn AL.
          Z.div_mod_to_equations. lia.
        + exact L0P.
        + exact L32.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in L0B. clear - L0B. lia.
        + left. clear - LSP SPV SEQ AL ALO LOS ESPn. lia.
        + left. rewrite shadow_of_div, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - LSP SPV SEQ AL ALO LOS ESPn. Z.div_mod_to_equations. lia.
        + exact PLC.
        + clear - A32 ESPn. unfold SPF. Z.div_mod_to_equations. lia.
        + clear - G1 G5 AL. lia.
        + clear - G6 G3. lia.
        + left. clear - G6. lia.
        + right. destruct PLC as [(P1 & P2)|P3]; [clear - P2; unfold SPF in *; lia|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in P3.
          change (2 ^ (6 + 1)) with 128 in P3. clear - P3 G1 G5 AL. lia.
        + right. rewrite shadow_of_div. clear - G1 G5 SP47 L0B. unfold SHB, HIGHMEM_LO in *.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in L0B. pose proof (@ATOP_lo rc).
          Z.div_mod_to_equations. lia.
        + right. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
          clear - G1 G5 G3 SEQ AL. Z.div_mod_to_equations. lia.
        + exact MI2.
        + exact SZQ.
        + exact SCE.
        + exact FC32.
        + exact FC48.
        + exact FC64.
        + exact SH4.
        + exact SH6.
        + exact SH8.
        + exact FS16b.
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - SEQ LOS ESPn; lia| clear - SEQ STP; lia].
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTKS| |];
            unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
            clear - SEQ ALO LOS ESPn A32 AL AH SPAB AB47 STP TOPA TOP47; Z.div_mod_to_equations; lia.
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RL0| clear - G1; lia| clear - G1; lia].
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSL0| clear - G1; lia| clear - G1; lia].
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - G1 G5 LOS ESPn SPV; unfold SPF; lia
                                                                         | clear - STOP ESPn; unfold SPF; lia].
        + idtac.
        intros m3 y10' y11' y12' y13' MU3 WM3 MI3 SC3 LC32 LC48 LC64 SB4 SB6 SB8 FS3.
        (* ==== at ZS_D's entry: the library, the z_stream's fields, msg ==== *)
        assert (O3 : forall a, 0 <= a < 2^64 -> outside (sd_hzW L0 SPF (S_A F) sp0) a -> m3 (Mem.wa a) = m2 (Mem.wa a)).
        { intros a Ha O. apply MU3. rewrite Mem.wa_unsigned by exact Ha. exact (sd_hzW_kd _ _ _ _ _ O). }
        destruct (SLOTX m3 (LRX m3 O3)) as (HA3 & SRD3 & _).
        destruct SRD3 as (ds3 & _ & (S3 & p3 & gh3 & ZR3 & EP3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                     & _ & _ & _ & _ & DSK3) & _).
        destruct ZR3 as (_ & _ & _ & _ & ZTI & ZTO & ZDT & ZAD & (ma & MOK & ZMS) & _ & TI64 & TO64 & AD64 & DT32
                         & PV0 & PV8 & PVH).
        destruct DSK3 as (DSZ3 & _). rewrite EP3 in DSZ3.
        assert (EMA : Z_to_bv 64 ma = Z_to_bv 64 (ma mod 2^64))
          by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.ZBridge.Z_to_bv_eqm; rewrite Z.mod_mod by lia; reflexivity).
        rewrite EMA in ZMS.
        assert (KD : forall x, outside (sd_hzW L0 SPF (S_A F) sp0) x ->
                       outside [(L0 + 32, L0 + 68); (shadow_of L0 + 4, shadow_of L0 + 9); (SPF + 16, SPF + 32);
                                (S_A F, S_A F + 20)] x)
          by exact (sd_hzW_kd L0 SPF (S_A F) sp0).
        assert (RT3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m3).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdF.rt_cellsA_munch_img; [exact RT2| exact MU3| exact WM3|].
          intros x Hx. apply KD. apply (img_outSD L0 SPF (S_A F) sp0 x G1 G5 G6 L0B). clear - Hx. lia. }
        assert (RRS3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeI6a.rt_real_slots m3).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serInfA.rt_real_slots_munchSI;
            [exact RRS2| exact MU3| exact WM3|].
          intros x Hx. apply KD. apply (img_outSD L0 SPF (S_A F) sp0 x G1 G5 G6 L0B). clear - Hx. lia. }
        (* msg: Z_NULL, or z_errmsg's entry for an error code (ERRMSGS, A_errmsgbA.errmsgb_A at the dispatch, at
           p := ma mod 2^64; KD_HEAD's writes miss the image and its shadow) *)
        assert (MS3 : exists strb slk : list byte,
                  (if ma mod 2^64 =? 0 then None else Some (map bv_unsigned strb))
                  = (if zs_msg z =? MSG_NULL then None else Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg (zs_msg z)))
                  /\ 0 <= ma mod 2^64 < 2^64
                  /\ (ma mod 2^64 <> 0 ->
                       AddrA.img_lo <= ma mod 2^64
                       /\ ma mod 2^64 + Z.of_nat (length strb) + 1 + Z.of_nat (length slk) <= AddrA.img_hi
                       /\ bytes_at psegs m3 (ma mod 2^64) (strb ++ Z_to_bv 8 0 :: slk) /\ ~ In (Z_to_bv 8 0) strb
                       /\ (- (ma mod 2^64 + Z.of_nat (length strb) + 1)) mod 8 <= Z.of_nat (length slk)
                       /\ shz psegs m3 (ma mod 2^64) (Z.of_nat (length strb) + 1)
                       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m3 (ma mod 2^64)
                            (Z.of_nat (length strb) + 1))).
        { destruct MOK as [(EM & E0)|(err & EM & ER & CE)].
          - exists [], []. subst ma. rewrite EM. rewrite Z.mod_0_l by lia. rewrite !Z.eqb_refl.
            split; [reflexivity|]. split; [lia|]. intros NZ. exfalso. exact (NZ eq_refl).
          - set (p := ma mod 2^64) in *.
            assert (P64 : 0 <= p < 2^64) by (apply Z.mod_pos_bound; lia).
            assert (CE' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell
                            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs (fun _ => None)
                            (AddrA.d_z_errmsg + 8 * (2 - err)) 8 p).
            { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell in *. unfold p.
              rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.Z_to_le_bytes_mod 8 ma 64) by lia. exact CE. }
            destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_errmsgbA.errmsgb_A m2 err p MI2 ER CE' P64)
              as (MP0 & MSTR).
            destruct (ERRMSGS m2 MI2 GSm2 err p ER CE' P64) as (MSZ & MAW).
            destruct (MSTR MSZ MAW) as (slack & RD & NN & SL & BR & MLO & MHI & SZ & AW).
            set (str := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg (MSG_ERR err)) in *.
            exists (Stdio.to_bytes str), slack.
            assert (LS : Z.of_nat (length (Stdio.to_bytes str)) = zlength str)
              by (unfold Stdio.to_bytes, zlength; rewrite length_map; reflexivity).
            unfold zlength in MHI.
            split.
            { replace (p =? 0) with false by (symmetry; apply Z.eqb_neq; clear - MP0; lia).
              rewrite EM.
              replace (MSG_ERR err =? MSG_NULL) with false
                by (symmetry; apply Z.eqb_neq; unfold MSG_ERR, MSG_NULL; clear - ER;
                    destruct ((err <? -6) || (2 <? err)); lia).
              f_equal. unfold Stdio.to_bytes. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_msgbA.map_bv8A str BR). }
            split; [exact P64|].
            intros _. rewrite LS.
            split; [exact MLO|]. split; [unfold zlength; exact MHI|].
            split.
            { eapply ShadowKitA.bytes_at_munch; [| exact MU3|].
              - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.bytes_at_of_rdnK; [exact RD| clear - MP0; lia|].
                rewrite Nat2Z.inj_add, Nat2Z.inj_succ. clear - MHI. lia.
              - intros j Hj. apply KD. apply (img_outSD L0 SPF (S_A F) sp0 _ G1 G5 G6 L0B).
                rewrite length_app in Hj. cbn [length] in Hj. unfold Stdio.to_bytes in Hj. rewrite length_map in Hj.
                clear - Hj MHI MLO. lia. }
            split; [exact NN|]. split; [exact SL|].
            split.
            { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.shz_munch_out;
                [clear - MP0; lia| clear - MP0; unfold zlength; lia| exact SZ| exact MU3|].
              intros x Hx. apply KD. apply (imgsh_outSD L0 SPF (S_A F) sp0 x G1 G5 G6 L0B).
              rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serBytesA.nshz_valB p) in Hx
                by (clear - MP0; unfold zlength; lia).
              unfold zlength in Hx. rewrite !shadow_of_div in *. clear - Hx MHI MLO. Z.div_mod_to_equations. lia. }
            exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_uwbodyF.asan_win_wmono _ _ _ _ AW WM3). }
        destruct MS3 as (strb & slk & MEQ & MA64 & MSX).
        assert (PVB : 0 < pv /\ pv + 112 <= ATOP) by (clear - Epv Hni BI2 PV0; lia).
        assert (RPV : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG pv 104
                      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of pv) 13).
        { clear - INL HbiL HA2 Epv Hni. destruct bi as [[pb Ab] kb]. unfold ab3_addr, ab3_size in Epv, Hni.
          cbn [fst snd] in Epv, Hni.
          pose proof (INL _ HbiL) as INbi. unfold to_ablock in INbi. cbn [fst snd] in INbi.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab kb HA2 INbi)
            as (_ & _ & RA0 & RSH & _).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RSH.
          split.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA0| clear - Epv; lia| clear - Epv Hni; lia].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSH| |]; rewrite shadow_of_div; unfold SHB;
              rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - Epv Hni; Z.div_mod_to_equations; lia. }
        assert (SK2 : stk_shz0 psegs m2 (sp0 - 48) 4096).
        { unfold stk_shz0 in *. eapply (ShadowKitA.shz0_sub psegs m2 (sp0 - 8192) 8192); [| | | | | exact SZ2];
            clear - G1 AL SPV ESPn SPAB AB47; lia. }
        assert (SK3 : stk_shz0 psegs m3 (sp0 - 48) 4096).
        { unfold stk_shz0, shz0, u8ro in *. eapply ShadowKitA.bytes_at_munch; [exact SK2| exact MU3|].
          intros j Hj. rewrite repeat_length in Hj.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serBytesA.nshz_valB (sp0 - 48 - 4096) 4096
                        ltac:(clear - G1 AL; lia) ltac:(clear - G1; lia)) as NV.
          apply (stksh_out_kdSD L0 SPF (S_A F) sp0 (ac_lo F) _ ALO);
            [| clear - LOS SPV ESPn; lia| exact G5| exact G6| exact G3| exact LSP| exact L0B].
          rewrite !shadow_of_div. clear - Hj NV LOS SPV ESPn G1. Z.div_mod_to_equations. lia. }
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serZsA.ser_zsA true Q RNG (S_A F) pv sp0 (ac_lo F) n
                  (zs_total_in z) (zs_total_out z) (zs_adler z) (zs_data_type z) (ma mod 2^64) ([] ++ [68]) strb slk m3).
        * rewrite SEQ. clear - A32 ESPn. Z.div_mod_to_equations. lia.
        * unfold HIGHMEM_LO. clear - SEQ ALO LOS ESPn AL. lia.
        * exact G3.
        * exact SP16.
        * unfold HIGHMEM_LO. clear - ALO AL. lia.
        * clear - SPV LOS ESPn. lia.
        * exact SP47.
        * right. exact G2.
        * exact PV8.
        * exact PV0.
        * clear - PVB ALO. lia.
        * left. clear - PVB G1 G2. lia.
        * unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO, SHB in *.
          clear - Epv Hni BI1. lia.
        * exact RN.
        * exact TI64.
        * exact TO64.
        * exact AD64.
        * exact DT32.
        * exact MA64.
        * exact MI3.
        * eapply (stk_transport psegs _ m2 m3 (ac_lo F) sp0 ST2 MU3 WM3). intros x Hx. left.
          exact (stk_out_kdSD L0 SPF (S_A F) sp0 (ac_lo F) x ALO Hx G5 G6 LSP SP47).
        * exact (proj1 RT3).
        * eapply ShadowKitA.bytes_at_munch; [exact SZQ| exact MU3|]. intros j Hj. rewrite repeat_length in Hj.
          apply (ssh_out_kdSD L0 SPF (S_A F) sp0); [clear - G1; lia| exact G5| exact G6| exact G3| exact LSP| exact L0B|].
          clear - Hj. lia.
        * exact SC3.
        * exact ZTI.
        * exact ZTO.
        * exact ZMS.
        * exact ZDT.
        * exact ZAD.
        * apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serInfA.shz0_byteSI.
          eapply (ShadowKitA.shz0_sub psegs m3 pv 112); [| | | | | exact DSZ3]; clear - PVB AH; lia.
        * apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serInfA.shz0_byteSI.
          eapply (ShadowKitA.shz0_sub psegs m3 pv 112); [| | | | | exact DSZ3]; clear - PVB AH; lia.
        * apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serInfA.shz0_byteSI.
          eapply (ShadowKitA.shz0_sub psegs m3 pv 112); [| | | | | exact DSZ3]; clear - PVB AH; lia.
        * apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serInfA.shz0_byteSI.
          eapply (ShadowKitA.shz0_sub psegs m3 pv 112); [| | | | | exact DSZ3]; clear - PVB AH; lia.
        * apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serInfA.shz0_byteSI.
          eapply (ShadowKitA.shz0_sub psegs m3 pv 112); [| | | | | exact DSZ3]; clear - PVB AH; lia.
        * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - SEQ LOS ESPn; lia| clear - SEQ STP; lia].
        * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTKS| |];
            unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
            clear - SEQ ALO LOS ESPn A32 AL AH SPAB AB47 STP TOPA TOP47; Z.div_mod_to_equations; lia.
        * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - SPV LOS ESPn; lia| clear - SPV ESPn STOP; lia].
        * exact RIMG.
        * exact (proj1 RPV).
        * exact (proj2 RPV).
        * intros NZ. destruct (MSX NZ) as (M0 & M1 & BA3 & _).
          split; [clear - M1 ALO AL; lia|]. split; [left; clear - M1 ALO AL SEQ LOS ESPn; lia|].
          split; [left; unfold SHB; clear - M1; lia| exact BA3].
        * intros NZ m' MU' WM' MI' ST'. destruct (MSX NZ) as (M0 & M1 & BA3 & NN3 & SL3 & SZ3 & AW3).
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serInfA.strl_okSI;
            [exact MU'| exact WM'| exact MI'| exact ST'| exact RT3| exact RRS3| exact SK3| exact M0| exact M1
            | exact BA3| exact NN3| exact SL3| exact SZ3| exact AW3| | | | | | exact RIMG| exact RIMGS| ].
          -- unfold HIGHMEM_LO. clear - G1 AL. lia.
          -- exact SP47.
          -- unfold HIGHMEM_LO. clear - SEQ ALO LOS ESPn AL. lia.
          -- clear - ALO AL. lia.
          -- clear - SPV LOS ESPn. lia.
          -- eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - SPV LOS ESPn; lia| clear - SPV ESPn STOP; lia].
        * idtac.
        intros m4 w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w22 w28 w29 w30 w31 MU4 WM4 MI4 ST4 SZT4 SC4.
        (* ==== at KD_TAIL's entry ==== *)
        pose proof (sd_hzW_munch L0 SPF (S_A F) sp0 m2 m3 m4 MU3 MU4) as MU24.
        assert (WM24 : wmono psegs m2 m4) by (eapply Frame.wmono_trans; [exact WM3| exact WM4]).
        assert (O4 : forall a, 0 <= a < 2^64 -> outside (sd_hzW L0 SPF (S_A F) sp0) a -> m4 (Mem.wa a) = m2 (Mem.wa a)).
        { intros a Ha O. apply MU24. rewrite Mem.wa_unsigned by exact Ha. exact O. }
        destruct (SLOTX m4 (LRX m4 O4)) as (HA4 & SRD4 & TR4).
        assert (ZS : forall x, outside (sd_hzW L0 SPF (S_A F) sp0) x ->
                       outside [(sp0 - 4144, sp0); (shadow_of (sp0 - 4144), shadow_of (sp0 - 48)); (S_A F, S_A F + 20)] x)
          by exact (sd_hzW_zs L0 SPF (S_A F) sp0).
        assert (RT4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m4).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdF.rt_cellsA_munch_img; [exact RT3| exact MU4| exact WM4|].
          intros x Hx. apply ZS. apply (img_outSD L0 SPF (S_A F) sp0 x G1 G5 G6 L0B). clear - Hx. lia. }
        (* the stack's zero shadow, 8192 bytes below sp0: ZS_D's post over its window, the dispatch's elsewhere *)
        assert (SZ84 : stk_shz0 psegs m4 sp0 8192).
        { unfold stk_shz0 in *.
          assert (Za : shz0 psegs m4 (sp0 - 8192) 4048).
          { assert (Z2 : shz0 psegs m2 (sp0 - 8192) 4048)
              by (eapply (ShadowKitA.shz0_sub psegs m2 (sp0 - 8192) 8192); [| | | | | exact SZ2]; clear - G1 AL SP47; lia).
            unfold shz0, u8ro in *. eapply ShadowKitA.bytes_at_munch; [exact Z2| exact MU24|].
            intros j Hj. rewrite repeat_length in Hj.
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serBytesA.nshz_valB (sp0 - 8192) 4048
                          ltac:(clear - G1 AL; lia) ltac:(clear - G1; lia)) as NV.
            apply (stksh_out_hzSD L0 SPF (S_A F) sp0 (ac_lo F) _ ALO);
              [clear - LOS SPV ESPn; lia| exact SP16| exact G5| exact G6| exact G3| exact LSP| exact L0B|].
            left. rewrite !shadow_of_div. clear - Hj NV LOS SPV ESPn G1 SP16. Z.div_mod_to_equations. lia. }
          assert (Zb : shz0 psegs m4 (sp0 - 4144) 4096).
          { pose proof (SZT4 SK3) as X. unfold stk_shz0 in X. replace (sp0 - 4144) with (sp0 - 48 - 4096) by lia. exact X. }
          assert (Zc : shz0 psegs m4 (sp0 - 48) 48).
          { assert (Z2 : shz0 psegs m2 (sp0 - 48) 48)
              by (eapply (ShadowKitA.shz0_sub psegs m2 (sp0 - 8192) 8192); [| | | | | exact SZ2]; clear - G1 AL SP47; lia).
            unfold shz0, u8ro in *. eapply ShadowKitA.bytes_at_munch; [exact Z2| exact MU24|].
            intros j Hj. rewrite repeat_length in Hj.
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serBytesA.nshz_valB (sp0 - 48) 48
                          ltac:(clear - G1 AL; lia) ltac:(clear - G1; lia)) as NV.
            apply (stksh_out_hzSD L0 SPF (S_A F) sp0 (ac_lo F) _ ALO);
              [clear - LOS SPV ESPn; lia| exact SP16| exact G5| exact G6| exact G3| exact LSP| exact L0B|].
            right. rewrite !shadow_of_div. clear - Hj NV SP16 G1. Z.div_mod_to_equations. lia. }
          pose proof (ShadowKitA.shz0_app psegs m4 (sp0 - 8192) 4048 4096 ltac:(clear - G1 AL; lia) ltac:(clear - G1; lia)
                        ltac:(clear - G1; lia) ltac:(clear - SP16; Z.div_mod_to_equations; lia)
                        ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(clear - SP47; lia) Za
                        ltac:(replace (sp0 - 8192 + 4048) with (sp0 - 4144) by lia; exact Zb)) as Zab.
          pose proof (ShadowKitA.shz0_app psegs m4 (sp0 - 8192) (4048 + 4096) 48 ltac:(clear - G1 AL; lia) ltac:(clear - G1; lia)
                        ltac:(clear - G1; lia) ltac:(clear - SP16; Z.div_mod_to_equations; lia)
                        ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(clear - SP47; lia) Zab
                        ltac:(replace (sp0 - 8192 + (4048 + 4096)) with (sp0 - 48) by lia; exact Zc)) as Zabc.
          change (4048 + 4096 + 48) with 8192 in Zabc. exact Zabc. }
        (* ser_win at the dispatch memory (SERWIN; glob_shzA there by GS_ACI), then KD_HEAD's and ZS_D's writes miss it *)
        destruct (SERWIN m2 GSm2 MI2) as ((jw40 & CW2) & SWZ2 & SWA2).
        assert (SWS4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m4 AddrA.d_ser_win 32768).
        { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serInfA.slice_out_munchSI RNG m2 m4
                   (sd_hzW L0 SPF (S_A F) sp0) AddrA.d_ser_win 32768); [| exact MU24| exact WM24| clear - G1; lia|].
          - intros P k H1 H2 H3.
            destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serInfA.img_rngsSI RNG P k RIMG RIMGS
                        ltac:(clear - H1; lia) H3 ltac:(clear - H2; lia)) as (R1 & R2 & _).
            split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_uwbodyF.shz_sub;
                    [exact SWZ2| clear - G1; lia| exact H1| exact H3| exact H2]|].
            split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_uwbodyF.asan_win_sub;
                    [exact SWA2| exact H1| clear - H3; lia| exact H2]|].
            split; [exact R1| exact R2].
          - intros a' Ha'. apply (imgsh_outSD L0 SPF (S_A F) sp0 _ G1 G5 G6 L0B). rewrite !shadow_of_div. clear - Ha'.
            Z.div_mod_to_equations. lia. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_iinitF.rw_cells_CB_sub m2 AddrA.d_ser_win (Z.to_nat 40960)
                      jw40 0 32768 ltac:(clear - G1; lia) ltac:(clear - G1; lia) ltac:(rewrite Z2Nat.id by lia; lia) CW2) as CW2'.
        rewrite Z.add_0_r in CW2'.
        assert (CW4 : rw_cells psegs m4 AddrA.d_ser_win
                        [CB (Z.to_nat 32768) (firstn (Z.to_nat 32768) (skipn (Z.to_nat 0) jw40))]).
        { eapply ShadowKitA.rw_cells_munch; [exact CW2'| exact MU24|]. intros x Hx.
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serInfA.csz_CB_SI, Z2Nat.id in Hx by lia.
          apply (img_outSD L0 SPF (S_A F) sp0 x G1 G5 G6 L0B). clear - Hx. lia. }
        (* L0's three cells, their shadow bytes and the frame's slots (KD_HEAD's), and the cells' slices *)
        assert (LZS : forall x, (L0 + 32 <= x < L0 + 68 \/ shadow_of L0 + 4 <= x < shadow_of L0 + 9 \/ SPF + 16 <= x < SPF + 32) ->
                        outside [(sp0 - 4144, sp0); (shadow_of (sp0 - 4144), shadow_of (sp0 - 48)); (S_A F, S_A F + 20)] x)
          by exact (fun x Hx => l0_out_zsSD L0 SPF (S_A F) sp0 x G1 G5 G6 G3 LSP L0B Hx).
        assert (LC32b : rw_cells psegs m4 (L0 + 32) [C4 (wz 0)]).
        { eapply ShadowKitA.rw_cells_munch; [exact LC32| exact MU4|]. intros x Hx.
          change (Z.of_nat (cells_size [C4 (wz 0)])) with 4 in Hx. apply LZS. left. clear - Hx. lia. }
        assert (LC48b : rw_cells psegs m4 (L0 + 48) [C4 (wz 0)]).
        { eapply ShadowKitA.rw_cells_munch; [exact LC48| exact MU4|]. intros x Hx.
          change (Z.of_nat (cells_size [C4 (wz 0)])) with 4 in Hx. apply LZS. left. clear - Hx. lia. }
        assert (LC64b : rw_cells psegs m4 (L0 + 64) [C4 (wz 0)]).
        { eapply ShadowKitA.rw_cells_munch; [exact LC64| exact MU4|]. intros x Hx.
          change (Z.of_nat (cells_size [C4 (wz 0)])) with 4 in Hx. apply LZS. left. clear - Hx. lia. }
        assert (SB4b : rw_cells psegs m4 (shadow_of L0 + 4) [C1 (Z_to_bv 8 4)]).
        { eapply ShadowKitA.rw_cells_munch; [exact SB4| exact MU4|]. intros x Hx.
          change (Z.of_nat (cells_size [C1 (Z_to_bv 8 4)])) with 1 in Hx. apply LZS. right; left. clear - Hx. lia. }
        assert (SB6b : rw_cells psegs m4 (shadow_of L0 + 6) [C1 (Z_to_bv 8 4)]).
        { eapply ShadowKitA.rw_cells_munch; [exact SB6| exact MU4|]. intros x Hx.
          change (Z.of_nat (cells_size [C1 (Z_to_bv 8 4)])) with 1 in Hx. apply LZS. right; left. clear - Hx. lia. }
        assert (SB8b : rw_cells psegs m4 (shadow_of L0 + 8) [C1 (Z_to_bv 8 4)]).
        { eapply ShadowKitA.rw_cells_munch; [exact SB8| exact MU4|]. intros x Hx.
          change (Z.of_nat (cells_size [C1 (Z_to_bv 8 4)])) with 1 in Hx. apply LZS. right; left. clear - Hx. lia. }
        assert (FS4 : rw_cells psegs m4 (SPF + 16) [C8 (wz (Z.shiftr (S_A F) 3 + SHB + 1)); C8 (wz (L0 + 64))]).
        { eapply ShadowKitA.rw_cells_munch; [exact FS3| exact MU4|]. intros x Hx.
          change (Z.of_nat (cells_size [C8 (wz (Z.shiftr (S_A F) 3 + SHB + 1)); C8 (wz (L0 + 64))])) with 16 in Hx.
          apply LZS. right; right. clear - Hx. lia. }
        assert (AMR : L0 + 128 <= SHB \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)).
        { clear - L0B. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, SHB in *. lia. }
        assert (LSL32 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m4 (L0 + 32) 4)
          by exact (l0_sliceSD RNG m4 m2 L0 32 L32 ltac:(clear - L0P; lia) eq_refl ltac:(lia) AMR RL0 RSL0 SB4b SWL WM24).
        assert (LSL48 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m4 (L0 + 48) 4)
          by exact (l0_sliceSD RNG m4 m2 L0 48 L32 ltac:(clear - L0P; lia) eq_refl ltac:(lia) AMR RL0 RSL0 SB6b SWL WM24).
        assert (LSL64 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m4 (L0 + 64) 4)
          by exact (l0_sliceSD RNG m4 m2 L0 64 L32 ltac:(clear - L0P; lia) eq_refl ltac:(lia) AMR RL0 RSL0 SB8b SWL WM24).
        (* the library blocks' slices: the heap's at the dispatch (A_ksiteA.blk_factsK), then KD_HEAD's and ZS_D's writes *)
        assert (SLB : forall b A k, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A -> A + k <= ab3_addr b + ab3_size b ->
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m4 A k).
        { intros b A k Hb X1 X2. destruct (BAP b Hb) as (B1 & B2 & B3).
          apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serInfA.slice_out_munchSI RNG m2 m4
                   (sd_hzW L0 SPF (S_A F) sp0) A k); [| exact MU24| exact WM24| |].
          - intros P k' Y1 Y2 Y3. destruct b as [[p Ab] kb]. unfold ab3_addr, ab3_size in X1, X2. cbn [fst snd] in X1, X2.
            pose proof (INL _ Hb) as INb. unfold to_ablock in INb. cbn [fst snd] in INb.
            exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m2 p Ab kb P k' HA2 INb
                     ltac:(clear - X1 Y1; lia) ltac:(clear - X2 Y2; lia) Y3).
          - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B1. clear - B1 X1. lia.
          - intros a' Ha'.
            exact (proj2 (blk_outSD L0 SPF (S_A F) sp0 (ab3_addr b) (ab3_size b) a' G1 G5 G6 G3 L0B B1 B2 B3
                            ltac:(clear - X1 X2 Ha'; lia))). }
        (* the window bound: the stream's RDI conjunct *)
        assert (WIN : ds_strstart ds + ds_lookahead ds <= ds_high_water ds).
        { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdNoGuardU.rdi_win13_false ds z
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ATopKitA.srep_defA_rdiA _ _ _ _ _ _ SRD4)) as W13.
          unfold DslZlibD.dslp_win13 in W13. apply Z.ltb_ge in W13. exact W13. }
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKDefA.ser_kdtailA ZP ZB ZG Q RNG
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.bmapA (d_blocks d) LBL) HA4 LA (d_t d) z ds
                  (S_A F) (Z.shiftr (S_A F) 3 + SHB) L0 SPF pv sp0 (ac_lo F)).
        ++ rewrite SEQ. clear - A32 ESPn. Z.div_mod_to_equations. lia.
        ++ unfold HIGHMEM_LO. clear - SEQ ALO LOS ESPn AL. lia.
        ++ exact G3.
        ++ reflexivity.
        ++ rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB. clear - SEQ ALO LOS ESPn AL.
           Z.div_mod_to_equations. lia.
        ++ exact L0P.
        ++ exact L32.
        ++ unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in L0B. clear - L0B. lia.
        ++ left. clear - LSP SPV SEQ AL ALO LOS ESPn. lia.
        ++ exact PLC.
        ++ clear - A32 ESPn. unfold SPF. Z.div_mod_to_equations. lia.
        ++ clear - G1 G5 AL. lia.
        ++ clear - G6 G3. lia.
        ++ left. clear - G6. lia.
        ++ right. destruct PLC as [(P1 & P2)|P3]; [clear - P2; unfold SPF in *; lia|].
           unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in P3.
           change (2 ^ (6 + 1)) with 128 in P3. clear - P3 G1 G5 AL. lia.
        ++ exact SP16.
        ++ unfold HIGHMEM_LO. clear - ALO AL. lia.
        ++ clear - ALO AL. lia.
        ++ unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.GETDICT_STACK_A. clear - SPV LOS ESPn. lia.
        ++ clear - G5. lia.
        ++ right. exact G2.
        ++ clear - LSP ALO. lia.
        ++ exact MI4.
        ++ exact RT4.
        ++ exact ST4.
        ++ unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.GETDICT_STACK_A, stk_shz0 in *.
           eapply (ShadowKitA.shz0_sub psegs m4 (sp0 - 8192) 8192); [| | | | | exact SZ84]; clear - G1 AL SP47; lia.
        ++ exact FRM.
        ++ exact (proj1 RT4).
        ++ eapply ShadowKitA.bytes_at_munch; [exact SZQ| exact MU24|]. intros j Hj. rewrite repeat_length in Hj.
           apply (ssh_out_hzSD L0 SPF (S_A F) sp0 _ G1 G5 G6 G3 LSP L0B).
           change (Z.shiftr (S_A F) 3 + SHB) with (shadow_of (S_A F)). clear - Hj. lia.
        ++ exact SC4.
        ++ exact LC32b.
        ++ exact LC48b.
        ++ exact LC64b.
        ++ exact SB4b.
        ++ exact SB6b.
        ++ exact SB8b.
        ++ exact FS4.
        ++ exact CW4.
        ++ exact LSL32.
        ++ exact LSL48.
        ++ exact LSL64.
        ++ exact SWS4.
        ++ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - SEQ LOS ESPn; lia| clear - SEQ STP; lia].
        ++ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTKS| |];
             unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
             clear - SEQ ALO LOS ESPn A32 AL AH SPAB AB47 STP TOPA TOP47; Z.div_mod_to_equations; lia.
        ++ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSL0| clear - G1; lia| clear - G1; lia].
        ++ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - G1 G5 LOS ESPn SPV; unfold SPF; lia
                                                                          | clear - STOP ESPn; unfold SPF; lia].
        ++ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RIMGS| |]; rewrite !shadow_of_div;
             clear - G1; Z.div_mod_to_equations; lia.
        ++ exact RIMG.
        ++ exact SRD4.
        ++ unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.stk_apartA,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.strm_ivlsA.
           rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.unsigned_lit by (clear - SP47 G1 AL; lia). constructor.
           ** cbn [fst snd]. right. unfold ab3_addr, ab3_size in *. clear - Epv Hni BI2 ALO. lia.
           ** apply blk_ivlsA_forallSD. intros b blk Hb E. cbn [fst snd]. right.
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E) as INb.
              destruct (BAP blk ltac:(apply in_or_app; right; apply in_or_app; right; exact INb)) as (_ & X & _).
              clear - X ALO. lia.
        ++ unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.zd_fpA.
           rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.unsigned_lit by (clear - SP47 G1 AL; lia).
           split; [exact RIMG|]. split; [exact RIMGS|].
           split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.GETDICT_STACK_A;
                   eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - SPV LOS ESPn; lia
                                                                                | clear - SPV ESPn STOP; lia]|].
           split; [apply (SLB bi pv 112 HbiL); clear - Epv Hni; lia|].
           intros b blk Hb E.
           pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E) as INb.
           apply (SLB blk (snd (fst blk)) (snd blk)); [apply in_or_app; right; apply in_or_app; right; exact INb
                                                     | unfold ab3_addr; apply Z.le_refl| unfold ab3_addr, ab3_size; apply Z.le_refl].
        ++ intros a [Ha|(b & blk & Hb & E & Hr)].
           ** unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.fp_strmA in Ha.
              unfold ab3_addr, ab3_size in *.
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BI1.
              clear - Ha Epv Hni BI1 BI2 BI3 G1 G2 AL. repeat split; lia.
           ** pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E) as INb.
              destruct (BAP blk ltac:(apply in_or_app; right; apply in_or_app; right; exact INb)) as (X1 & X2 & X3).
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in X1.
              clear - Hr X1 X2 X3 G1 G2 AL. repeat split; lia.
        ++ exact WIN.
        ++ exact TR4.
        ++ exact GZN.
        ++ intros blk Hb. apply (SLB blk (snd (fst blk)) (snd blk));
             [apply in_or_app; right; apply in_or_app; left; exact Hb| unfold ab3_addr; apply Z.le_refl| unfold ab3_addr, ab3_size; apply Z.le_refl].
        ++ intros blk Hb. left.
           destruct (BAP blk ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (_ & X & _).
           unfold ab3_addr, ab3_size in X. clear - X ALO. lia.
        ++ intros a Ha.
           destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtRepLawsA.trepA_fp m4 (d_t d) LA HA4 a TR4 Ha)
             as [IR|(b & Hb & Hr)].
           ** unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.ihdr_rangeA in IR.
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in L0B.
              clear - IR L0B G1 G2 ALO AL. repeat split; lia.
           ** pose proof (In_lib_arenaA b LA Hb) as INb.
              destruct (BAP b ltac:(apply in_or_app; right; apply in_or_app; left; exact INb)) as (X1 & X2 & X3).
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in X1.
              clear - Hr X1 X2 X3 G1 G2 ALO AL. repeat split; lia.
        ++ idtac.
        intros m5 fc5 v1 v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v20 v22 v28 v29 v30 v31 MU5 WM5 FC5 MI5 ST5 SC5 E4 E6 E8 FS5.
        (* ==== the hand-back ==== *)
        assert (STREQ : (([] ++ [68]) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serZsA.zs_bytesA n (zs_total_in z)
                           (zs_total_out z) (zs_adler z) (zs_data_type z) (ma mod 2^64) strb)
                        ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZSerPub.ser_pending
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds)
                        ++ DslState.ser_u64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateApi2.deflateBound_gm
                                               (DslZlib.hd_lookup (DslZlib.zt_heads (d_t d)) (ds_gzhead ds)) ds 0)
                        ++ DslZlib.ser_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateApi2.deflateGetDictionary_m ds)
                        = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsModel.ZSD (d_t d) n z ds).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsModel.ZSD,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZSerPub.ser_def_pub,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZSerPub.ser_zhead,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serZsA.zs_bytesA, DslZlib.ser_msg.
          rewrite MEQ. change (DslState.ser_tag 68) with [68]. rewrite app_nil_l, <- !app_assoc. reflexivity. }
        (* L0's shadow at the end: bytes 0 .. 3 and 9 .. 11 kept, 4 / 6 / 8 KD_TAIL's, 5 / 7 still cells *)
        assert (WM25 : wmono psegs m2 m5) by (eapply Frame.wmono_trans; [exact WM24| exact WM5]).
        assert (SHa5 : rw_cells psegs m5 (shadow_of L0) (firstn 4 A_serEntA.ser_shpatA)).
        { eapply ShadowKitA.rw_cells_munch; [| exact MU5|].
          - eapply ShadowKitA.rw_cells_munch; [exact SHa| exact MU24|].
            intros x Hx. change (Z.of_nat (cells_size (firstn 4 A_serEntA.ser_shpatA))) with 4 in Hx.
            exact (proj1 (l0sh_out_allSD L0 SPF (S_A F) sp0 (ac_lo F) x ALO ltac:(clear - LOS SPV ESPn; lia) G5 G6 G3 LSP L0B
                            (or_introl Hx))).
          - intros x Hx. change (Z.of_nat (cells_size (firstn 4 A_serEntA.ser_shpatA))) with 4 in Hx.
            exact (proj2 (l0sh_out_allSD L0 SPF (S_A F) sp0 (ac_lo F) x ALO ltac:(clear - LOS SPV ESPn; lia) G5 G6 G3 LSP L0B
                            (or_introl Hx))). }
        assert (SH95 : rw_cells psegs m5 (shadow_of L0 + 9)
                         [C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-13))]).
        { eapply ShadowKitA.rw_cells_munch; [| exact MU5|].
          - eapply ShadowKitA.rw_cells_munch; [exact SH9| exact MU24|].
            intros x Hx. change (Z.of_nat (cells_size [C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-13))]))
                           with 3 in Hx.
            assert (Hx' : shadow_of L0 + 9 <= x < shadow_of L0 + 12) by (clear - Hx; lia).
            exact (proj1 (l0sh_out_allSD L0 SPF (S_A F) sp0 (ac_lo F) x ALO ltac:(clear - LOS SPV ESPn; lia) G5 G6 G3 LSP L0B
                            (or_intror Hx'))).
          - intros x Hx. change (Z.of_nat (cells_size [C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-13))]))
                           with 3 in Hx.
            assert (Hx' : shadow_of L0 + 9 <= x < shadow_of L0 + 12) by (clear - Hx; lia).
            exact (proj2 (l0sh_out_allSD L0 SPF (S_A F) sp0 (ac_lo F) x ALO ltac:(clear - LOS SPV ESPn; lia) G5 G6 G3 LSP L0B
                            (or_intror Hx'))). }
        assert (AIH : AddrA.img_hi <= shadow_of L0 + 5).
        { rewrite shadow_of_div. unfold SHB. clear - L0P. Z.div_mod_to_equations. lia. }
        destruct (c1_keepSD m2 m5 (shadow_of L0 + 5) _ SH5 WM25 AIH) as (b5 & B5).
        destruct (c1_keepSD m2 m5 (shadow_of L0 + 7) _ SH7 WM25 ltac:(clear - AIH; lia)) as (b7 & B7).
        assert (R8 : rw_cells psegs m5 (shadow_of L0 + 8)
                       [C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-13))]).
        { apply c1_consSD; [exact E8| replace (shadow_of L0 + 8 + 1) with (shadow_of L0 + 9) by ring; exact SH95]. }
        assert (R7 : rw_cells psegs m5 (shadow_of L0 + 7)
                       (C1 b7 :: [C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-13))])).
        { apply c1_consSD; [exact B7| replace (shadow_of L0 + 7 + 1) with (shadow_of L0 + 8) by ring; exact R8]. }
        assert (R6 : rw_cells psegs m5 (shadow_of L0 + 6) (C1 (Z_to_bv 8 (-8)) :: C1 b7 ::
                       [C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-13))])).
        { apply c1_consSD; [exact E6| replace (shadow_of L0 + 6 + 1) with (shadow_of L0 + 7) by ring; exact R7]. }
        assert (R5 : rw_cells psegs m5 (shadow_of L0 + 5) (C1 b5 :: C1 (Z_to_bv 8 (-8)) :: C1 b7 ::
                       [C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-13))])).
        { apply c1_consSD; [exact B5| replace (shadow_of L0 + 5 + 1) with (shadow_of L0 + 6) by ring; exact R6]. }
        assert (R4 : rw_cells psegs m5 (shadow_of L0 + 4) (C1 (Z_to_bv 8 (-8)) :: C1 b5 :: C1 (Z_to_bv 8 (-8)) :: C1 b7 ::
                       [C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-13))])).
        { apply c1_consSD; [exact E4| replace (shadow_of L0 + 4 + 1) with (shadow_of L0 + 5) by ring; exact R5]. }
        assert (R0 : rw_cells psegs m5 (shadow_of L0) (firstn 4 A_serEntA.ser_shpatA ++
                       (C1 (Z_to_bv 8 (-8)) :: C1 b5 :: C1 (Z_to_bv 8 (-8)) :: C1 b7 ::
                        [C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-13))]))).
        { apply (proj2 (Stdio_pure.rw_cells_app psegs m5 (shadow_of L0) _ _)). split; [exact SHa5|].
          change (Z.of_nat (cells_size (firstn 4 A_serEntA.ser_shpatA))) with 4. exact R4. }
        unfold A_serEntA.ser_shpatA in R0. cbn [map firstn app] in R0.
        eapply K.
        ** exact FC5.
        ** eapply munch_trans.
           +++ eapply munch_weaken; [| exact MU24].
               apply (hz_sub_bodySD L0 (S_A F) sp0 (ac_lo F) (ac_s1 F)); [clear - LOS SPV ESPn; lia| clear - G1 AL; lia].
           +++ eapply munch_weaken; [| exact MU5]. exact (kt_sub_bodySD L0 (S_A F) sp0 (ac_lo F) (ac_s1 F)).
        ** exact WM25.
        ** exact MI5.
        ** unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serU32A.scellsA in SC5. rewrite STREQ in SC5. exact SC5.
        ** exact ST5.
        ** intros _. unfold stk_shz0, shz0, u8ro in *. eapply ShadowKitA.bytes_at_munch; [exact SZ84| exact MU5|].
           intros j Hj. rewrite repeat_length in Hj.
           pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serBytesA.nshz_valB (sp0 - 8192) 8192
                         ltac:(clear - G1 AL; lia) ltac:(clear - G1; lia)) as NV.
           apply (stksh_out_ktSD L0 (S_A F) sp0 (ac_lo F) _ ALO);
             [clear - LOS SPV ESPn; lia| exact G4| exact G3| exact LSP| exact L0B|].
           rewrite !shadow_of_div. clear - Hj NV LOS SPV ESPn G1 SP16. Z.div_mod_to_equations. lia.
        ** do 12 eexists. exact R0. }
    intros ms' Hm. exact Hm.
  Qed.
End SerDefA.
