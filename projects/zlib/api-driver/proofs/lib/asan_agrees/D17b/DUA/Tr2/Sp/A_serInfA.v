(*                        (                , for           ): D17b/DUA/Tr2/Sp/A_serInfA.v, r2 EDITION. ArmStmtA's
   ser_stmtA for K_INF over the model (design (i),               SI := ser_stmtA LIB LibRepA.hpA AI glob_shzA K_INF
   (ASpMach.ser_inf_streamfA ZArmsModel.ZSI)), word for word. The frame: A_serWrapSwA.ser_wrapSwA (both frames, ser_win
   free). The body: A_serEntA.ser_dispA (kind 4) -> A_serKInfA.ser_kiheadA (KI_HEAD) -> A_serZsA.ser_zsA false (ZS_I) ->
   A_serKInfA.ser_kitailA (KI_TAIL) -> the hand-back.
   Section hypotheses (                     /       ): A_serWrapA's r2 set without LR_FRAMEsw (at LIB it is
   A_serKeepI.LR_FRAMEsw_I, a lemma); SERWIN, 11-15's law, replaces           's GS_SW (too weak: no asan_win); MSGS
   (MsgsTopA.msgs_lawA); IMARK / IGDW (A_serKInfA's).
   The slot's stream at KI_HEAD's and KI_TAIL's memories: LibRepA's frame law (A_serKeepI.LR_FRAMEsw_I) from the call's
   entry memory: the library blocks' bytes by the body's keepA premise, their shadow bytes pinned by the heap
   (A_sitesA.shadow_pin_hbA, the heap at the entry and at the dispatch), then KI_HEAD's and ZS_I's writes (si_hzW),
   which miss the blocks and their shadow (the blocks lie below ATOP and apart from the fake frame's block, whose
   start is 64-aligned: ser_bodySwA ed.4). The blocks' slice facts from the heap at the dispatch (A_ksiteA.blk_factsK),
   ser_win's from SERWIN there (glob_shzA by GS_ACI), the runtime cells by RtCellsHeapA.rt_cellsA_heap.
   ed.2 (                  (W),       ): over A_serWrapSwA ed.5, whose K takes any 12 bytes at L0's shadow; the
   hand-back gives A_serEntA.ser_shpatA's bytes as the witness. Nothing else changed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem SysStep MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA FrameOccA RtCellsA FrameA FrameOccAnyA Callee6a CalleeF6a CalleeI6a GlobRelroHeapA RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA ZRepA ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA ArmFrameA ShadowKitA EntryKitA A_serEntA A_serRelA A_serBytesA A_serU32A A_serZsA A_serKeepA A_serKeepI A_serWrapSwA A_serKInfA A19_topA LibRepA LibRepAP A_msgbA MsgsTopA A_notemsgS A_strlenA ASpMach A_hputA A_sitesA A_ksiteA A_hclearA A_refileA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_irwStmt ZiPureStmtA A_igdwStmtGD A_igdwStmt A_uwbodyF A_i2wKitA A_iinitF A_igdF.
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
(** ** SI's local helpers                                                 *)
(* ===================================================================== *)
(** KI_HEAD's and ZS_I's writes together (from the dispatch memory to KI_TAIL's) *)
Definition si_hzW (L0 S sp : Z) : list (Z * Z) :=
  [(L0 + 80, L0 + 84); (shadow_of L0 + 10, shadow_of L0 + 11); (S, S + 20);
   (sp - 4144, sp); (shadow_of (sp - 4144), shadow_of (sp - 48)); (S, S + 20)].

Lemma si_hzW_kh : forall L0 S sp x, outside (si_hzW L0 S sp) x ->
  outside [(L0 + 80, L0 + 84); (shadow_of L0 + 10, shadow_of L0 + 11); (S, S + 20)] x.
Proof. intros L0 S sp x O. unfold si_hzW in O. cbn [outside] in O |- *. tauto. Qed.

Lemma si_hzW_zs : forall L0 S sp x, outside (si_hzW L0 S sp) x ->
  outside [(sp - 4144, sp); (shadow_of (sp - 4144), shadow_of (sp - 48)); (S, S + 20)] x.
Proof. intros L0 S sp x O. unfold si_hzW in O. cbn [outside] in O |- *. tauto. Qed.

Lemma si_hzW_munch : forall L0 S sp (m2 m3 m4 : mem),
  munch [(L0 + 80, L0 + 84); (shadow_of L0 + 10, shadow_of L0 + 11); (S, S + 20)] m2 m3 ->
  munch [(sp - 4144, sp); (shadow_of (sp - 4144), shadow_of (sp - 48)); (S, S + 20)] m3 m4 ->
  munch (si_hzW L0 S sp) m2 m4.
Proof.
  intros L0 S sp m2 m3 m4 M3 M4. eapply munch_trans.
  - eapply munch_weaken; [| exact M3]. intros x O. exact (si_hzW_kh L0 S sp x O).
  - eapply munch_weaken; [| exact M4]. intros x O. exact (si_hzW_zs L0 S sp x O).
Qed.

(** a byte equal at two memories keeps its writable view *)
Lemma wview_eqSI : forall (m m' : mem) (x : word), m' x = m x ->
  wview psegs m x <> None -> wview psegs m' x <> None.
Proof. intros m m' x E W. unfold wview in *. rewrite E. exact W. Qed.

(** the size of one byte block *)
Lemma csz_CB_SI : forall n bs, cells_size [CB n bs] = n.
Proof. intros n bs. cbn. lia. Qed.

(** one zero shadow byte of a zero shadow *)
Lemma shz0_byteSI : forall (m : mem) P, shz0 psegs m P 1 -> bytes_at psegs m (shadow_of P) [Z_to_bv 8 0].
Proof.
  intros m P H. unfold shz0, u8ro in H.
  replace (nshz P 1) with 1%nat in H; [exact H|].
  unfold nshz. replace (P + 1 - 1) with P by lia. rewrite Z.sub_diag. reflexivity.
Qed.

(** a slice's facts over a munch that misses the slice's own shadow bytes (A_serWinA.slice_body_munchA with the band
    narrowed to the slice: A_hputA.shz_munch_out) *)
Lemma slice_out_munchSI : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (m m' : mem)
    (W : list (Z * Z)) (A k : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m A k -> munch W m m' -> wmono psegs m m' ->
  0 <= A -> (forall a', A <= a' < A + k -> outside W (shadow_of a')) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m' A k.
Proof.
  intros RNG m m' W A k H MU WM A0 O P n H1 H2 H3.
  destruct (H P n H1 H2 H3) as (SZ & (AR & NB & RLO & RHI & R1 & R2 & R3 & R4 & SW) & RR & WR).
  split.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.shz_munch_out; [lia| lia| exact SZ| exact MU|].
    intros x Hx. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serBytesA.nshz_valB P n) in Hx by lia.
    rewrite shadow_of_div in Hx.
    assert (EX : exists a', P <= a' < P + n /\ x = shadow_of a').
    { destruct (Z_le_gt_dec P (8 * (x - SHB))) as [LE|GT].
      - exists (8 * (x - SHB)). rewrite shadow_of_div. rewrite (Z.mul_comm 8), Z.div_mul by lia.
        split; [| lia]. clear - Hx LE. Z.div_mod_to_equations. lia.
      - exists P. rewrite shadow_of_div. split; [lia|]. clear - Hx GT. Z.div_mod_to_equations. lia. }
    destruct EX as (a' & Ha' & ->). apply O. lia.
  - split; [| split; [exact RR| exact WR]]. split; [exact AR|]. split; [exact NB|]. exists RLO, RHI.
    repeat (split; [assumption|]). unfold ShadowWrA.shw in *. eapply Frame.wr_at_transport; [exact SW| exact WM].
Qed.

(** strlen's runtime cells (CalleeI6a.rt_real_slots) across writes that avoid the image's runtime data (11-15's) *)
Lemma rt_real_slots_munchSI : forall W (m m' : mem),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeI6a.rt_real_slots m -> munch W m m' -> wmono psegs m m' ->
  (forall x, AddrA.d__ZN14__interception11real_strlenE <= x < (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x108) -> outside W x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeI6a.rt_real_slots m'.
Proof.
  intros W m m' RS MU WM OUT.
  assert (K : forall x, AddrA.d__ZN14__interception11real_strlenE <= x < (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x108) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x).
  { intros x Hx. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq.
    - apply MU. rewrite wa_unsigned by lia. apply OUT. exact Hx.
    - apply WM. }
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in RS |- *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeI6a.rt_real_slots in *.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in RS |- *.
  destruct RS as (C1 & C2 & C3). split; [| split].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.cell_keep; [exact C1| lia| cbn; lia|].
    intros x Hx. cbn in Hx. apply K. lia.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.cell_keep; [exact C2| lia| cbn; lia|].
    intros x Hx. cbn in Hx. apply K. lia.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact C3|].
    intros x Hx. cbn in Hx. apply K. lia.
Qed.

(** a range of the image's data: inside the footprint's image, its 64-aligned shadow window and its shadow (11-15's) *)
Lemma img_rngsSI : forall RNG P n,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
  AddrA.img_lo <= P -> 0 < n -> P + n <= AddrA.img_hi ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG P n
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (Z.shiftr P 3 + SHB) (Z.of_nat (nshz P n)).
Proof.
  intros RNG P n RI RS L0 N0 L1. split; [| split].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RI| lia| lia].
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RS| |];
      unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
  - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serBytesA.nshz_valB by lia.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RS| |];
      unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

Section SerInfKitA.
  Context {rc : runConstT}.

  (** a library block's byte and its shadow byte lie outside si_hzW: the block is in a client window below ATOP and
      apart from L0's 128 bytes, L0 is in LowMem below KLS or in HighMem, the stack is a page above ATOP *)
  Lemma blk_outSI : forall L0 S sp A k a,
    ATOP + 4096 <= sp - 4144 -> sp <= S -> S + 20 <= 2^47 ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk A (A + k) -> A + k <= ATOP ->
    (A + k <= L0 \/ L0 + 128 <= A) -> A <= a < A + k ->
    outside (si_hzW L0 S sp) a /\ outside (si_hzW L0 S sp) (shadow_of a).
  Proof.
    intros L0 S sp A k a H1 H2 H3 HL HB HT HD Ha. pose proof (@ATOP_lo rc) as AL.
    unfold si_hzW, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div. unfold SHB. cbn [outside].
    Z.div_mod_to_equations.
    split.
    - repeat split; try exact I; lia.
    - repeat split; try exact I; lia.
  Qed.

  (** an image byte lies outside si_hzW *)
  Lemma img_outSI : forall L0 S sp a,
    ATOP + 4096 <= sp - 4144 -> sp <= S ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    0 <= a < AddrA.img_hi -> outside (si_hzW L0 S sp) a.
  Proof.
    intros L0 S sp a H1 H2 HL Ha. pose proof (@ATOP_lo rc) as AL.
    unfold si_hzW, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div. unfold SHB. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** the image's shadow lies outside si_hzW *)
  Lemma imgsh_outSI : forall L0 S sp x,
    ATOP + 4096 <= sp - 4144 -> sp <= S ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    SHB <= x <= shadow_of AddrA.img_hi -> outside (si_hzW L0 S sp) x.
  Proof.
    intros L0 S sp x H1 H2 HL Hx. pose proof (@ATOP_lo rc) as AL.
    unfold si_hzW, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** the stack below sp lies outside KI_HEAD's writes (L0's cell: on the stack at sp or below ATOP) *)
  Lemma stk_out_khSI : forall L0 S sp lo x,
    ATOP + 4096 <= lo -> lo <= x < sp -> sp <= S -> (L0 = sp \/ L0 + 128 <= ATOP) -> sp <= 2^47 ->
    outside [(L0 + 80, L0 + 84); (shadow_of L0 + 10, shadow_of L0 + 11); (S, S + 20)] x.
  Proof.
    intros L0 S sp lo x H1 Hx H2 HL H3. pose proof (@ATOP_lo rc) as AL.
    rewrite !shadow_of_div. unfold SHB. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** S's three shadow bytes lie outside KI_HEAD's writes *)
  Lemma ssh_out_khSI : forall L0 S sp x,
    ATOP + 4096 <= sp -> sp + 256 <= S -> S + 20 <= 2^47 -> (L0 = sp \/ L0 + 128 <= ATOP) ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    shadow_of S <= x < shadow_of S + 3 ->
    outside [(L0 + 80, L0 + 84); (shadow_of L0 + 10, shadow_of L0 + 11); (S, S + 20)] x.
  Proof.
    intros L0 S sp x H1 H2 H3 HL HR Hx. pose proof (@ATOP_lo rc) as AL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** S's three shadow bytes lie outside si_hzW *)
  Lemma ssh_out_hzSI : forall L0 S sp x,
    ATOP + 4096 <= sp - 4144 -> sp + 256 <= S -> S + 20 <= 2^47 -> (L0 = sp \/ L0 + 128 <= ATOP) ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    shadow_of S <= x < shadow_of S + 3 -> outside (si_hzW L0 S sp) x.
  Proof.
    intros L0 S sp x H1 H2 H3 HL HR Hx. pose proof (@ATOP_lo rc) as AL.
    unfold si_hzW, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** the stack's shadow outside ZS_I's shadow window lies outside si_hzW *)
  Lemma stksh_out_hzSI : forall L0 S sp lo x,
    ATOP + 4096 <= lo -> lo <= sp - 4144 -> sp mod 16 = 0 -> sp + 256 <= S -> S + 20 <= 2^47 ->
    (L0 = sp \/ L0 + 128 <= ATOP) ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    (shadow_of lo <= x < shadow_of (sp - 4144) \/ shadow_of (sp - 48) <= x < shadow_of sp) ->
    outside (si_hzW L0 S sp) x.
  Proof.
    intros L0 S sp lo x H1 H2 H16 H3 H4 HL HR Hx. pose proof (@ATOP_lo rc) as AL.
    unfold si_hzW, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** L0's length cell and its shadow byte lie outside ZS_I's writes *)
  Lemma l0_out_zsSI : forall L0 S sp x,
    ATOP + 4096 <= sp - 4144 -> sp + 256 <= S -> S + 20 <= 2^47 -> (L0 = sp \/ L0 + 128 <= ATOP) ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    (L0 + 80 <= x < L0 + 84 \/ x = shadow_of L0 + 10) ->
    outside [(sp - 4144, sp); (shadow_of (sp - 4144), shadow_of (sp - 48)); (S, S + 20)] x.
  Proof.
    intros L0 S sp x H1 H2 H3 HL HR Hx. pose proof (@ATOP_lo rc) as AL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** KI_TAIL's writes (A_serKInfA.ser_kitailA's munch) *)
  Definition si_ktW (L0 S sp lo : Z) : list (Z * Z) :=
    [(lo, sp); (S, S + 20); (AddrA.d_ser_win, AddrA.d_ser_win + 32768); (L0 + 80, L0 + 84);
     (shadow_of L0 + 10, shadow_of L0 + 11)].

  (** L0's other shadow bytes lie outside every write of the body *)
  Lemma l0sh_out_allSI : forall L0 S sp lo x,
    ATOP + 4096 <= lo -> lo <= sp - 4144 -> sp + 256 <= S -> S + 20 <= 2^47 -> (L0 = sp \/ L0 + 128 <= ATOP) ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    (shadow_of L0 <= x < shadow_of L0 + 10 \/ x = shadow_of L0 + 11) ->
    outside (si_hzW L0 S sp) x /\ outside (si_ktW L0 S sp lo) x.
  Proof.
    intros L0 S sp lo x H1 H2 H3 H4 HL HR Hx. pose proof (@ATOP_lo rc) as AL.
    unfold si_hzW, si_ktW, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    split.
    - repeat split; try exact I; lia.
    - repeat split; try exact I; lia.
  Qed.

  (** the stack's shadow lies outside KI_TAIL's writes *)
  Lemma stksh_out_ktSI : forall L0 S sp lo x,
    ATOP + 4096 <= lo -> lo <= sp - 4144 -> sp + 256 <= S -> S + 20 <= 2^47 -> (L0 = sp \/ L0 + 128 <= ATOP) ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    shadow_of lo <= x < shadow_of sp -> outside (si_ktW L0 S sp lo) x.
  Proof.
    intros L0 S sp lo x H1 H2 H3 H4 HL HR Hx. pose proof (@ATOP_lo rc) as AL.
    unfold si_ktW, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** the body's hand-back window (A_serWrapSwA.ser_bodySwA's K) covers KI_HEAD's, ZS_I's and KI_TAIL's writes *)
  Lemma hz_sub_bodySI : forall L0 S sp lo s1,
    lo <= sp - 4144 -> 0 <= sp - 8192 ->
    sub_fp (si_hzW L0 S sp)
      [(lo, sp); (shadow_of (sp - 8192), shadow_of sp); (S, S + 20); (s1 - 152, s1 - 112); (L0 + 24, L0 + 96);
       (shadow_of L0, shadow_of L0 + 12); (AddrA.d_ser_win, AddrA.d_ser_win + AddrA.dz_ser_win)].
  Proof.
    intros L0 S sp lo s1 H1 H2 x O. unfold si_hzW. cbn [outside] in O |- *.
    destruct O as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _).
    assert (M1 : shadow_of (sp - 8192) <= shadow_of (sp - 4144))
      by (rewrite !shadow_of_div; apply Zplus_le_compat_r, Z.div_le_mono; lia).
    assert (M2 : shadow_of (sp - 48) <= shadow_of sp)
      by (rewrite !shadow_of_div; apply Zplus_le_compat_r, Z.div_le_mono; lia).
    repeat split; try exact I;
      [clear - O5; lia| clear - O6; lia| clear - O3; lia| clear - O1 H1; lia| clear - O2 M1 M2; lia| clear - O3; lia].
  Qed.

  Lemma kt_sub_bodySI : forall L0 S sp lo s1,
    sub_fp (si_ktW L0 S sp lo)
      [(lo, sp); (shadow_of (sp - 8192), shadow_of sp); (S, S + 20); (s1 - 152, s1 - 112); (L0 + 24, L0 + 96);
       (shadow_of L0, shadow_of L0 + 12); (AddrA.d_ser_win, AddrA.d_ser_win + AddrA.dz_ser_win)].
  Proof.
    intros L0 S sp lo s1 x O. unfold si_ktW. cbn [outside] in O |- *.
    destruct O as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _).
    repeat split; try exact I; [clear - O1; lia| clear - O3; lia| clear - O7; lia| clear - O5; lia| clear - O6; lia].
  Qed.

  (** a slice of L0's length cell: inside L0's 128 bytes and their 16 shadow bytes *)
  Lemma l0_slice_rngSI : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) L0 P n,
    L0 mod 32 = 0 -> 0 <= L0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG L0 128 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of L0) 16 ->
    L0 + 80 <= P -> P + n <= L0 + 84 -> 0 < n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG P n
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n.
  Proof.
    intros RNG L0 P n L32 L0P R1 R2 H1 H2 H3. split.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R1| lia| lia].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R2| |];
        rewrite ?shadow_of_div; unfold SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia.
  Qed.

  (** the stack's shadow below sp lies outside KI_HEAD's writes *)
  Lemma stksh_out_khSI : forall L0 S sp lo x,
    ATOP + 4096 <= lo -> shadow_of lo <= x < shadow_of sp -> lo <= sp -> sp <= S -> S + 20 <= 2^47 ->
    (L0 = sp \/ L0 + 128 <= ATOP) ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= L0
      /\ L0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= L0 /\ L0 + 128 <= 2^47)) ->
    outside [(L0 + 80, L0 + 84); (shadow_of L0 + 10, shadow_of L0 + 11); (S, S + 20)] x.
  Proof.
    intros L0 S sp lo x H1 Hx H2 H3 H4 HL HR. pose proof (@ATOP_lo rc) as AL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in *.
    rewrite !shadow_of_div in *. unfold SHB in *. cbn [outside].
    Z.div_mod_to_equations.
    repeat split; try exact I; lia.
  Qed.

  (** msg's strlen premises inside ZS_I (A_serZsA.ser_zsA's SOK), from msg's bytes, shadow and window and the runtime
      cells at ZS_I's entry (11-15's strl_okA over r2's window [(sp - 48, sp); (S, S + 20)]) *)
  Lemma strl_okSI : forall RNG (m m' : mem) SP lo SS mp (str slack : list byte),
    munch [(SP - 48, SP); (SS, SS + 20)] m m' ->
    wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (SP - 48) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeI6a.rt_real_slots m -> stk_shz0 psegs m (SP - 48) 4096 ->
    AddrA.img_lo <= mp -> mp + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= AddrA.img_hi ->
    bytes_at psegs m mp (str ++ Z_to_bv 8 0 :: slack) -> ~ In (Z_to_bv 8 0) str ->
    (- (mp + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack) ->
    shz psegs m mp (Z.of_nat (length str) + 1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m mp (Z.of_nat (length str) + 1) ->
    HIGHMEM_LO <= SP - 4144 -> SP <= 2^47 -> HIGHMEM_LO <= SS ->
    AddrA.img_hi <= lo -> lo <= SP - 4144 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (SP - 4144) 4096 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_strlenA.strlen_okA RNG m' (SP - 48) mp str slack.
  Proof.
    intros RNG m m' SP lo SS mp str slack MU WM MI ST RT RRS SK M0 M1 BA NN SL SZ AW SPL SPH SH LOI LOS RI RIS RSK.
    pose proof SPL as SPL'. unfold HIGHMEM_LO in SPL'. pose proof SH as SH'. unfold HIGHMEM_LO in SH'.
    assert (OUT : forall x, (0 <= x < AddrA.img_hi \/ SHB <= x < shadow_of AddrA.img_hi) ->
              outside [(SP - 48, SP); (SS, SS + 20)] x).
    { intros x Hx. cbn [outside]. rewrite shadow_of_div in Hx. unfold SHB in *.
      clear - Hx SPL' SH' SPH. Z.div_mod_to_equations. repeat split; try exact I; lia. }
    assert (BA' : bytes_at psegs m' mp (str ++ Z_to_bv 8 0 :: slack)).
    { eapply ShadowKitA.bytes_at_munch; [exact BA| exact MU|]. intros i Hi. apply OUT. left.
      rewrite length_app in Hi. cbn [length] in Hi. lia. }
    destruct (img_rngsSI RNG mp (Z.of_nat (length str) + 1) RI RIS M0 ltac:(lia) ltac:(lia)) as (_ & WSR & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_strlenA.strlen_okA.
    split.
    { assert (E : (length str + S (length slack))%nat = length (str ++ Z_to_bv 8 0 :: slack))
        by (rewrite length_app; reflexivity).
      rewrite E. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_rdn psegs m' mp _ 0 _ BA' (le_n _)) as R.
      cbn [skipn] in R. rewrite firstn_all, Z.add_0_r in R. exact R. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
    split; [exact NN|]. split; [exact SL|]. split; [lia|]. split; [lia|].
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.shz_munch_out; [lia| lia| exact SZ| exact MU|].
      intros x Hx. apply OUT. right.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serBytesA.nshz_valB mp) in Hx by lia.
      rewrite !shadow_of_div in *. clear - Hx M0 M1. Z.div_mod_to_equations. lia. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_uwbodyF.asan_win_wmono; [exact AW| exact WM]|].
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdF.rt_cellsA_munch_img; [exact RT| exact MU| exact WM|].
      intros x Hx. apply OUT. left. lia. }
    split; [eapply rt_real_slots_munchSI; [exact RRS| exact MU| exact WM|]; intros x Hx; apply OUT; left; lia|].
    split; [exact MI|]. split; [lia|]. split; [lia|].
    split.
    { unfold stk_shz0, shz0, u8ro in *. eapply ShadowKitA.bytes_at_munch; [exact SK| exact MU|].
      intros j Hj. rewrite repeat_length in Hj. cbn [outside].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serBytesA.nshz_valB (SP - 48 - 4096) 4096
                    ltac:(lia) ltac:(lia)) as NV.
      rewrite shadow_of_div. unfold SHB. clear - Hj NV SPL' SH' SPH. Z.div_mod_to_equations. repeat split; try exact I; lia. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.stk_mapped; [exact ST| exact LOI| lia| lia]|].
    split; [left; lia|].
    split; [exact RI|].
    split; [replace (SP - 48 - 4096) with (SP - 4144) by lia; exact RSK|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RI| lia| lia]|].
    exact WSR.
  Qed.
End SerInfKitA.

Section SerInfA.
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
  (** inflate's message texts: shadow and window (MsgsTopA's law) *)
  Hypothesis MSGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.MsgsTopA.msgs_lawA glob_shzA.
  (** the two zlib calls (A_serKInfA's) *)
  Hypothesis IMARK : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiPureStmtA.inflateMark_stmtA.
  Hypothesis IGDW : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmtGD.inflateGetDictionary_stmtA2.

  Lemma ser_infA : ser_stmtA LIB OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.hpA AI glob_shzA DslZlib.K_INF
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpMach.ser_inf_streamfA
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsModel.ZSI).
  Proof.
    unfold ser_stmtA.
    intros F RNG d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 t3 t4 t5 t6 FR fc m AOK FP MO DI SC0 S1E SAB STP SZS SWS HI NTH SF -> -> -> RA -> -> -> -> FRM.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpMach.ser_inf_streamfA in SF.
    destruct o as [bs|bs|z ds|z ist]; try discriminate SF. injection SF as <-.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKeepI.LR_FRAMEsw_I) as LR_FRAMEsw.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & _).
    pose proof FP as (RSTK & RSTKS & RIMG & RIMGS & RFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in LOS.
    pose proof S1E as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (SEQ : S_A F = ac_s1 F + 568) by (unfold S_A, A_S_OFF; reflexivity).
    assert (HIn : (N.to_nat i < 16)%nat) by lia.
    assert (RN : 0 <= n < 2^64).
    { pose proof DI as [DWF _ _ _ _ _].
      assert (INE : In (nthN i (d_h d) h_empty) (d_h d)).
      { rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ DWF) as HL. lia. }
      pose proof (proj1 (Forall_forall _ _) (vw_h _ DWF) _ INE) as (_ & X). rewrite NTH in X. exact X. }
    set (pv := nthN i (pws c) 0) in *.
    set (cs := [C8 (wz (fnv64 (firstn (Z.to_nat 4194304) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsModel.ZSI (d_t d) n z ist))));
                C8 (wz (zlength (firstn (Z.to_nat 4194304) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsModel.ZSI (d_t d) n z ist))));
                C4 (wz (if zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsModel.ZSI (d_t d) n z ist) <=? 4194304 then 0 else 1))]).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_mono.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serWrapSwA.ser_wrapSwA with (cs := cs) (r := 0) (kind := 4);
        try eassumption.
      - lia.
      - reflexivity.
      - (* the body: the dispatch's kind-4 branch, KI_HEAD, ZS_I, KI_TAIL *)
        intros Q LA LBL errv m2 Fk L0 sp0 LB2 y1 y5 y6 y7 z12 z13 z14 z15 z16 y17 y28 y29 y30 y31 FRG
               MO' KEEP2 MUV FRM' HA2 MI2 SC2 SZS2 ST2 SZ2 GL SHP SWL K.
        pose proof MO' as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                           & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
        fold (LBa F LA LBL) in HP.
        (* ---- the frame: LB2 holds the call's heap list; sp0, L0 and its 128 bytes ---- *)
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
        assert (G1 : ATOP + 4096 <= sp0 - 4144) by (clear - SPV ALO LOS ESPn; lia).
        assert (G2 : sp0 <= S_A F) by (clear - SPV SEQ; lia).
        assert (G3 : S_A F + 20 <= 2^47) by (clear - SAB AB47; lia).
        (* ---- the library at any memory that agrees with the dispatch memory outside si_hzW (LR_FRAMEsw from the
           call's entry: the blocks' bytes by keepA, their shadow pinned by the heap, the DSLC band by keepA) ---- *)
        assert (LRX : forall m', (forall a, 0 <= a < 2^64 -> outside (si_hzW L0 (S_A F) sp0) a ->
                                    m' (Mem.wa a) = m2 (Mem.wa a)) ->
                  LIB m' d (pws c) LA LBL).
        { intros m' OUT. apply (LR_FRAMEsw m m' d (pws c) LA LBL LR); [| eapply arena_chain_blocks_ofA; exact CH].
          intros a Ha HC.
          assert (E : m' (Mem.wa a) = m (Mem.wa a)).
          { destruct HC as [(b & Hb & Hr)|[(b & Hb & Hr)|[(Hd & _)|(a' & Ha' & ->)]]].
            - assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
              destruct (BAP b HbA) as (B1 & B2 & B3).
              rewrite OUT; [| exact Ha| exact (proj1 (blk_outSI L0 (S_A F) sp0 (ab3_addr b) (ab3_size b) a G1 G2 G3 L0B B1 B2 B3 Hr))].
              apply KEEP2; [exact Ha|]. right; right; left. exists b. split; [exact HbA| exact Hr].
            - assert (HbA : In b (ac_lb F ++ LA ++ LBL))
                by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hb).
              destruct (BAP b HbA) as (B1 & B2 & B3).
              rewrite OUT; [| exact Ha| exact (proj1 (blk_outSI L0 (S_A F) sp0 (ab3_addr b) (ab3_size b) a G1 G2 G3 L0B B1 B2 B3 Hr))].
              apply KEEP2; [exact Ha|]. right; right; left. exists b. split; [exact HbA| exact Hr].
            - unfold A_DSLC_LO, A_DSLC_HI in Hd.
              rewrite OUT; [| exact Ha| apply (img_outSI L0 (S_A F) sp0 a G1 G2 L0B); clear - Hd; lia].
              apply KEEP2; [exact Ha|]. left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI.
              clear - Hd. lia.
            - assert (HB : exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
              { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; (split; [| exact Hr]).
                - apply in_or_app; right; apply in_or_app; right; exact Hb.
                - apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hb. }
              destruct HB as (b & HbA & Hr). destruct (BAP b HbA) as (B1 & B2 & B3).
              rewrite OUT; [| exact Ha| exact (proj2 (blk_outSI L0 (S_A F) sp0 (ab3_addr b) (ab3_size b) a' G1 G2 G3 L0B B1 B2 B3 Hr))].
              destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
              pose proof (In_LBa_l F LA LBL (p, A, k) HbA) as IN. unfold to_ablock in IN. cbn [fst snd] in IN.
              destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a'
                          HP IN HA2 (INB2 _ IN) Hr) as [E2 _].
              exact E2. }
          split; [exact E| apply wview_eqSI; exact E]. }
        (* the slot's stream in a library representation *)
        assert (SLOTX : forall m', LIB m' d (pws c) LA LBL -> exists HA',
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA m'
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.bmapA (d_blocks d) LBL) HA' pv z ist).
        { intros m' (HA' & LX'). exists HA'. pose proof LX' as (_ & (_ & SLOTS) & _).
          pose proof (SLOTS (N.to_nat i) HIn) as SR. rewrite <- !nthN_nth, NTH in SR.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.slot_repA in SR.
          cbn [h_kind h_p h_n OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.kind_ofA] in SR.
          destruct SR as (_ & _ & _ & SRI). exact SRI. }
        (* the z_stream's block, the stream's CARS, at the call's entry *)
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
        assert (CARS0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.CARS ist).
        { pose proof LX0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI0 & _).
          pose proof ZTI0 as (_ & _ & _ & _ & _ & _ & _ & _ & ICAR & _).
          apply (ICAR {| h_kind := DslZlib.K_INF; h_p := Some (DslZlib.ZO_inf z ist); h_n := n |} z ist); [| reflexivity].
          rewrite <- NTH, nthN_nth. apply nth_In. rewrite (vw_h_len _ (di_wf _ DI)). exact HIn. }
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
          split; [exact E| apply wview_eqSI; exact E]. }
        (* S's shadow, S's cells, the length cell and its shadow byte at the dispatch *)
        assert (SZQ : bytes_at psegs m2 (Z.shiftr (S_A F) 3 + SHB) (repeat (Z_to_bv 8 0) 3)).
        { unfold shz0, u8ro, shadow_of in SZS2.
          replace (nshz (S_A F) 20) with 3%nat in SZS2; [exact SZS2|].
          unfold nshz. replace (Z.shiftr (S_A F + 20 - 1) 3 - Z.shiftr (S_A F) 3 + 1) with 3; [reflexivity|].
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite SEQ. clear - A32 ESPn. Z.div_mod_to_equations. lia. }
        assert (SCE : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serU32A.scellsA m2 (S_A F) []).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serU32A.scellsA. rewrite firstn_nil.
          unfold S_cells0A in SC2. exact SC2. }
        destruct GL as (jg2 & jl & GG & GLc).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_iinitF.rw_cells_CB_sub m2 (L0 + 24) 72 jl 56 4
                      ltac:(clear - G1; lia) ltac:(clear - G1; lia) ltac:(clear - G1; lia) GLc) as FDL.
        replace (L0 + 24 + 56) with (L0 + 80) in FDL by lia.
        change (Z.to_nat 4) with 4%nat in FDL.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wKitA.cb4_cellA in FDL.
        pose proof SHP as SHP'. rewrite <- (firstn_skipn 10 A_serEntA.ser_shpatA) in SHP'.
        destruct (EntryKitA.rw_cells_app psegs m2 (shadow_of L0) _ _ SHP') as (SHa & SHb). clear SHP'.
        change (Z.of_nat (cells_size (firstn 10 A_serEntA.ser_shpatA))) with 10 in SHb.
        change (skipn 10 A_serEntA.ser_shpatA) with ([C1 (Z_to_bv 8 (-8))] ++ [C1 (Z_to_bv 8 (-13))]) in SHb.
        destruct (EntryKitA.rw_cells_app psegs m2 (shadow_of L0 + 10) _ _ SHb) as (SH10 & SH11). clear SHb.
        change (Z.of_nat (cells_size [C1 (Z_to_bv 8 (-8))])) with 1 in SH11.
        (* the dispatch *)
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serEntA.ser_dispA Q RNG 4);
          [lia| intros [E|E]; exfalso; lia| intros E; exfalso; lia| intros _| intros [E|E]; exfalso; lia].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKInfA.ser_kiheadA Q RNG (S_A F)
                  (Z.shiftr (S_A F) 3 + SHB) L0 pv n []).
        + rewrite SEQ. clear - A32 ESPn. Z.div_mod_to_equations. lia.
        + unfold HIGHMEM_LO. clear - SEQ ALO LOS ESPn AL. lia.
        + clear - SAB AB47. lia.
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
        + rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO, SHB in *.
          clear - L0B SEQ SAB AB47 ALO LOS ESPn AL. Z.div_mod_to_equations. lia.
        + rewrite shadow_of_div.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO, SHB in *.
          clear - L0B. Z.div_mod_to_equations. lia.
        + exact MI2.
        + exact SZQ.
        + exact SCE.
        + exact FDL.
        + exact SH10.
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - SEQ LOS ESPn; lia| clear - SEQ STP; lia].
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTKS| |];
            unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
            clear - SEQ ALO LOS ESPn A32 AL AH SPAB AB47 STP TOPA TOP47; Z.div_mod_to_equations; lia.
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RL0| clear - G1; lia| clear - G1; lia].
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSL0| clear - G1; lia| clear - G1; lia].
        + idtac.
        intros m3 y10' y11' y12' MU3 WM3 MI3 SC3 LC3 SB3.
        (* ==== at ZS_I's entry: the library, the z_stream's fields, msg ==== *)
        assert (O3 : forall a, 0 <= a < 2^64 -> outside (si_hzW L0 (S_A F) sp0) a -> m3 (Mem.wa a) = m2 (Mem.wa a)).
        { intros a Ha O. apply MU3. rewrite Mem.wa_unsigned by exact Ha. exact (si_hzW_kh _ _ _ _ O). }
        destruct (SLOTX m3 (LRX m3 O3)) as (HA3 & SRI3).
        destruct SRI3 as (st3 & _ & S3 & W3 & h3 & ZR3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ISK3).
        destruct ZR3 as (_ & _ & _ & _ & ZTI & ZTO & ZDT & ZAD & (ma & MOK & ZMS) & _ & TI64 & TO64 & AD64 & DT32
                         & PV0 & PV8 & PVH).
        destruct ISK3 as (ISZ3 & _ & _).
        assert (KH : forall x, outside (si_hzW L0 (S_A F) sp0) x ->
                       outside [(L0 + 80, L0 + 84); (shadow_of L0 + 10, shadow_of L0 + 11); (S_A F, S_A F + 20)] x)
          by exact (si_hzW_kh L0 (S_A F) sp0).
        assert (RT3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m3).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdF.rt_cellsA_munch_img; [exact RT2| exact MU3| exact WM3|].
          intros x Hx. apply KH. apply (img_outSI L0 (S_A F) sp0 x G1 G2 L0B). clear - Hx. lia. }
        assert (RRS3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeI6a.rt_real_slots m3).
        { eapply rt_real_slots_munchSI; [exact RRS2| exact MU3| exact WM3|].
          intros x Hx. apply KH. apply (img_outSI L0 (S_A F) sp0 x G1 G2 L0B). clear - Hx. lia. }
        (* msg: Z_NULL, or one of inflate's texts in the image (MSGS, A_msgbA.msgb_A at the dispatch, then KI_HEAD's
           writes miss the image and its shadow) *)
        assert (MS3 : exists strb slk : list byte,
                  (if ma =? 0 then None else Some (map bv_unsigned strb))
                  = (if zs_msg z =? MSG_NULL then None else Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg (zs_msg z)))
                  /\ 0 <= ma < 2^64
                  /\ (ma <> 0 -> AddrA.img_lo <= ma /\ ma + Z.of_nat (length strb) + 1 + Z.of_nat (length slk) <= AddrA.img_hi
                       /\ bytes_at psegs m3 ma (strb ++ Z_to_bv 8 0 :: slk) /\ ~ In (Z_to_bv 8 0) strb
                       /\ (- (ma + Z.of_nat (length strb) + 1)) mod 8 <= Z.of_nat (length slk)
                       /\ shz psegs m3 ma (Z.of_nat (length strb) + 1)
                       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m3 ma (Z.of_nat (length strb) + 1))).
        { destruct MOK as [(EM & E0)|(MR & INP)].
          - exists [], []. subst ma. rewrite EM, !Z.eqb_refl.
            split; [reflexivity|]. split; [lia|]. intros NZ. exfalso. exact (NZ eq_refl).
          - destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_msgbA.msgb_A m2 (zs_msg z) ma MI2 MR INP)
              as (MP0 & MSTR).
            destruct (MSGS m2 MI2 GSm2 (zs_msg z) ma MR INP) as (MSZ & MAW).
            destruct (MSTR MSZ MAW) as (slack & RD & NN & SL & BR & MLO & MHI & SZ & AW).
            set (str := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg (zs_msg z)) in *.
            exists (Stdio.to_bytes str), slack.
            assert (LS : Z.of_nat (length (Stdio.to_bytes str)) = zlength str)
              by (unfold Stdio.to_bytes, zlength; rewrite length_map; reflexivity).
            unfold zlength in MHI.
            split.
            { replace (ma =? 0) with false by (symmetry; apply Z.eqb_neq; clear - MP0; lia).
              replace (zs_msg z =? MSG_NULL) with false by (symmetry; apply Z.eqb_neq; unfold MSG_NULL; clear - MR; lia).
              f_equal. unfold Stdio.to_bytes. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_msgbA.map_bv8A str BR). }
            split; [clear - MP0 MHI; lia|].
            intros _. rewrite LS.
            split; [exact MLO|]. split; [unfold zlength; exact MHI|].
            split.
            { eapply ShadowKitA.bytes_at_munch; [| exact MU3|].
              - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.bytes_at_of_rdnK; [exact RD| clear - MP0; lia|].
                rewrite Nat2Z.inj_add, Nat2Z.inj_succ. clear - MHI. lia.
              - intros j Hj. apply KH. apply (img_outSI L0 (S_A F) sp0 _ G1 G2 L0B).
                rewrite length_app in Hj. cbn [length] in Hj. unfold Stdio.to_bytes in Hj. rewrite length_map in Hj.
                clear - Hj MHI MLO. lia. }
            split; [exact NN|]. split; [exact SL|].
            split.
            { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.shz_munch_out;
                [clear - MP0; lia| clear - MP0; unfold zlength; lia| exact SZ| exact MU3|].
              intros x Hx. apply KH. apply (imgsh_outSI L0 (S_A F) sp0 x G1 G2 L0B).
              rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serBytesA.nshz_valB ma) in Hx
                by (unfold zlength; lia).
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
          apply (stksh_out_khSI L0 (S_A F) sp0 (ac_lo F) _ ALO); [| clear - LOS SPV ESPn; lia| exact G2| exact G3| exact LSP| exact L0B].
          rewrite !shadow_of_div. clear - Hj NV LOS SPV ESPn G1. Z.div_mod_to_equations. lia. }
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serZsA.ser_zsA false Q RNG (S_A F) pv sp0 (ac_lo F) n
                  (zs_total_in z) (zs_total_out z) (zs_adler z) (zs_data_type z) ma ([] ++ [73]) strb slk m3).
        * rewrite SEQ. clear - A32 ESPn. Z.div_mod_to_equations. lia.
        * unfold HIGHMEM_LO. clear - SEQ ALO LOS ESPn AL. lia.
        * exact G3.
        * clear - SPV A32 ESPn. Z.div_mod_to_equations. lia.
        * unfold HIGHMEM_LO. clear - ALO AL. lia.
        * clear - SPV LOS ESPn. lia.
        * clear - SPV ESPn SPAB AB47. lia.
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
          exact (stk_out_khSI L0 (S_A F) sp0 (ac_lo F) x ALO Hx G2 LSP ltac:(clear - G3 G2; lia)).
        * exact (proj1 RT3).
        * eapply ShadowKitA.bytes_at_munch; [exact SZQ| exact MU3|]. intros j Hj. rewrite repeat_length in Hj.
          apply (ssh_out_khSI L0 (S_A F) sp0); [clear - G1; lia| clear - SPV SEQ; lia| exact G3| exact LSP| exact L0B|].
          clear - Hj. lia.
        * exact SC3.
        * exact ZTI.
        * exact ZTO.
        * exact ZMS.
        * exact ZDT.
        * exact ZAD.
        * apply shz0_byteSI. eapply (ShadowKitA.shz0_sub psegs m3 pv 112); [| | | | | exact ISZ3]; clear - PVB AH; lia.
        * apply shz0_byteSI. eapply (ShadowKitA.shz0_sub psegs m3 pv 112); [| | | | | exact ISZ3]; clear - PVB AH; lia.
        * apply shz0_byteSI. eapply (ShadowKitA.shz0_sub psegs m3 pv 112); [| | | | | exact ISZ3]; clear - PVB AH; lia.
        * apply shz0_byteSI. eapply (ShadowKitA.shz0_sub psegs m3 pv 112); [| | | | | exact ISZ3]; clear - PVB AH; lia.
        * apply shz0_byteSI. eapply (ShadowKitA.shz0_sub psegs m3 pv 112); [| | | | | exact ISZ3]; clear - PVB AH; lia.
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
          eapply strl_okSI; [exact MU'| exact WM'| exact MI'| exact ST'| exact RT3| exact RRS3| exact SK3| exact M0| exact M1
                            | exact BA3| exact NN3| exact SL3| exact SZ3| exact AW3| | | | | | exact RIMG| exact RIMGS| ].
          -- unfold HIGHMEM_LO. clear - G1 AL. lia.
          -- clear - SPV ESPn SPAB AB47. lia.
          -- unfold HIGHMEM_LO. clear - SEQ ALO LOS ESPn AL. lia.
          -- clear - ALO AL. lia.
          -- clear - SPV LOS ESPn. lia.
          -- eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - SPV LOS ESPn; lia| clear - SPV ESPn STOP; lia].
        * idtac.
        intros m4 w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w22 w28 w29 w30 w31 MU4 WM4 MI4 ST4 SZT4 SC4.
        (* ==== at KI_TAIL's entry ==== *)
        pose proof (si_hzW_munch L0 (S_A F) sp0 m2 m3 m4 MU3 MU4) as MU24.
        assert (WM24 : wmono psegs m2 m4) by (eapply Frame.wmono_trans; [exact WM3| exact WM4]).
        assert (O4 : forall a, 0 <= a < 2^64 -> outside (si_hzW L0 (S_A F) sp0) a -> m4 (Mem.wa a) = m2 (Mem.wa a)).
        { intros a Ha O. apply MU24. rewrite Mem.wa_unsigned by exact Ha. exact O. }
        destruct (SLOTX m4 (LRX m4 O4)) as (HA4 & SRI4).
        assert (ZS : forall x, outside (si_hzW L0 (S_A F) sp0) x ->
                       outside [(sp0 - 4144, sp0); (shadow_of (sp0 - 4144), shadow_of (sp0 - 48)); (S_A F, S_A F + 20)] x)
          by exact (si_hzW_zs L0 (S_A F) sp0).
        assert (G4 : sp0 + 256 <= S_A F) by (clear - SPV SEQ; lia).
        assert (SP16 : sp0 mod 16 = 0) by (clear - SPV A32 ESPn; Z.div_mod_to_equations; lia).
        assert (SP47 : sp0 <= 2^47) by (clear - SPV ESPn SPAB AB47; lia).
        assert (RT4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m4).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdF.rt_cellsA_munch_img; [exact RT3| exact MU4| exact WM4|].
          intros x Hx. apply ZS. apply (img_outSI L0 (S_A F) sp0 x G1 G2 L0B). clear - Hx. lia. }
        (* the stack's zero shadow, 8192 bytes below sp0: ZS_I's post over its window, the dispatch's elsewhere *)
        assert (SZ84 : stk_shz0 psegs m4 sp0 8192).
        { unfold stk_shz0 in *.
          assert (Za : shz0 psegs m4 (sp0 - 8192) 4048).
          { assert (Z2 : shz0 psegs m2 (sp0 - 8192) 4048)
              by (eapply (ShadowKitA.shz0_sub psegs m2 (sp0 - 8192) 8192); [| | | | | exact SZ2]; clear - G1 AL SP47; lia).
            unfold shz0, u8ro in *. eapply ShadowKitA.bytes_at_munch; [exact Z2| exact MU24|].
            intros j Hj. rewrite repeat_length in Hj.
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serBytesA.nshz_valB (sp0 - 8192) 4048
                          ltac:(clear - G1 AL; lia) ltac:(clear - G1; lia)) as NV.
            apply (stksh_out_hzSI L0 (S_A F) sp0 (ac_lo F) _ ALO);
              [clear - LOS SPV ESPn; lia| exact SP16| exact G4| exact G3| exact LSP| exact L0B|].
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
            apply (stksh_out_hzSI L0 (S_A F) sp0 (ac_lo F) _ ALO);
              [clear - LOS SPV ESPn; lia| exact SP16| exact G4| exact G3| exact LSP| exact L0B|].
            right. rewrite !shadow_of_div. clear - Hj NV SP16 G1. Z.div_mod_to_equations. lia. }
          pose proof (ShadowKitA.shz0_app psegs m4 (sp0 - 8192) 4048 4096 ltac:(clear - G1 AL; lia) ltac:(clear - G1; lia) ltac:(clear - G1; lia)
                        ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(clear - SP16; Z.div_mod_to_equations; lia)
                        ltac:(clear - SP47; lia) Za ltac:(replace (sp0 - 8192 + 4048) with (sp0 - 4144) by lia; exact Zb))
            as Zab.
          pose proof (ShadowKitA.shz0_app psegs m4 (sp0 - 8192) (4048 + 4096) 48 ltac:(clear - G1 AL; lia) ltac:(clear - G1; lia)
                        ltac:(clear - G1; lia) ltac:(clear - SP16; Z.div_mod_to_equations; lia)
                        ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(clear - SP47; lia) Zab
                        ltac:(replace (sp0 - 8192 + (4048 + 4096)) with (sp0 - 48) by lia; exact Zc)) as Zabc.
          change (4048 + 4096 + 48) with 8192 in Zabc. exact Zabc. }
        (* ser_win at the dispatch memory (SERWIN; glob_shzA there by GS_ACI), then KI_HEAD's and ZS_I's writes miss it *)
        destruct (SERWIN m2 GSm2 MI2) as ((jw40 & CW2) & SWZ2 & SWA2).
        assert (SWS4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m4 AddrA.d_ser_win 32768).
        { apply (slice_out_munchSI RNG m2 m4 (si_hzW L0 (S_A F) sp0) AddrA.d_ser_win 32768); [| exact MU24| exact WM24| lia|].
          - intros P k H1 H2 H3.
            destruct (img_rngsSI RNG P k RIMG RIMGS ltac:(clear - H1; lia) H3 ltac:(clear - H2; lia)) as (R1 & R2 & _).
            split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_uwbodyF.shz_sub;
                    [exact SWZ2| lia| exact H1| exact H3| exact H2]|].
            split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_uwbodyF.asan_win_sub;
                    [exact SWA2| exact H1| lia| exact H2]|].
            split; [exact R1| exact R2].
          - intros a' Ha'. apply (imgsh_outSI L0 (S_A F) sp0 _ G1 G2 L0B). rewrite !shadow_of_div. clear - Ha'.
            Z.div_mod_to_equations. lia. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_iinitF.rw_cells_CB_sub m2 AddrA.d_ser_win (Z.to_nat 40960)
                      jw40 0 32768 ltac:(clear - G1; lia) ltac:(clear - G1; lia) ltac:(rewrite Z2Nat.id by lia; lia) CW2) as CW2'.
        rewrite Z.add_0_r in CW2'.
        assert (CW4 : rw_cells psegs m4 AddrA.d_ser_win
                        [CB (Z.to_nat 32768) (firstn (Z.to_nat 32768) (skipn (Z.to_nat 0) jw40))]).
        { eapply ShadowKitA.rw_cells_munch; [exact CW2'| exact MU24|]. intros x Hx.
          rewrite csz_CB_SI, Z2Nat.id in Hx by lia.
          apply (img_outSI L0 (S_A F) sp0 x G1 G2 L0B). clear - Hx. lia. }
        (* L0's length cell and its shadow byte (KI_HEAD's), and the cell's slice *)
        assert (LC4 : rw_cells psegs m4 (L0 + 80) [C4 (wz 0)]).
        { eapply ShadowKitA.rw_cells_munch; [exact LC3| exact MU4|]. intros x Hx.
          change (Z.of_nat (cells_size [C4 (wz 0)])) with 4 in Hx.
          apply (l0_out_zsSI L0 (S_A F) sp0 x G1 G4 G3 LSP L0B). left. clear - Hx. lia. }
        assert (SB4 : rw_cells psegs m4 (shadow_of L0 + 10) [C1 (Z_to_bv 8 4)]).
        { eapply ShadowKitA.rw_cells_munch; [exact SB3| exact MU4|]. intros x Hx.
          change (Z.of_nat (cells_size [C1 (Z_to_bv 8 4)])) with 1 in Hx.
          apply (l0_out_zsSI L0 (S_A F) sp0 x G1 G4 G3 LSP L0B). right. clear - Hx. lia. }
        assert (LSL4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m4 (L0 + 80) 4).
        { intros P k H1 H2 H3. replace (L0 + 80 + 4) with (L0 + 84) in H2 by lia.
          destruct (l0_slice_rngSI RNG L0 P k L32 ltac:(clear - L0P; lia) RL0 RSL0 H1 H2 H3) as (R1 & R2).
          split; [| split; [| split; [exact R1| exact R2]]].
          - exists 4. split.
            + right. split; [lia|]. clear - L32 H1 H2 H3. Z.div_mod_to_equations. lia.
            + unfold u8ro, shz_bytes.
              assert (EN : nshz P k = 1%nat).
              { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                replace ((P + k - 1) / 8 - P / 8 + 1) with 1; [reflexivity|].
                clear - L32 H1 H2 H3 L0P. Z.div_mod_to_equations. lia. }
              rewrite EN. cbn [Nat.pred repeat app].
              assert (ES : shadow_of P = shadow_of L0 + 10)
                by (rewrite !shadow_of_div; clear - L32 H1 H2 H3 L0P; Z.div_mod_to_equations; lia).
              rewrite ES. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at psegs m4 _ _ SB4).
          - split.
            { unfold amem_rng. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO, SHB in *.
              clear - L0B H1 H2 H3. lia. }
            split; [clear - H1 H2; lia|].
            exists (64 * ((L0 + 80) / 64)), (64 * ((L0 + 80) / 64) + 64).
            split; [clear; Z.div_mod_to_equations; lia|].
            split; [clear; Z.div_mod_to_equations; lia|].
            split; [clear - H1; Z.div_mod_to_equations; lia|].
            split; [clear - L32 H2; Z.div_mod_to_equations; lia|].
            replace (64 * ((L0 + 80) / 64) + 64 - 64 * ((L0 + 80) / 64)) with 64 by lia.
            pose proof (ShadowKitA.shw_sub psegs m2 L0 128 (64 * ((L0 + 80) / 64)) 64 ltac:(clear - L0P; lia)
                          ltac:(clear - L32; Z.div_mod_to_equations; lia) ltac:(clear - G1; lia)
                          ltac:(clear - L32; Z.div_mod_to_equations; lia) ltac:(clear - L0B; unfold HIGHMEM_LO,
                            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in L0B; lia) SWL) as SW64.
            unfold ShadowWrA.shw in *. eapply Frame.wr_at_transport; [exact SW64| exact WM24]. }
        (* the stream's slices: the heap's at the dispatch (A_ksiteA.blk_factsK), then KI_HEAD's and ZS_I's writes *)
        assert (SLB : forall b A k, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A -> A + k <= ab3_addr b + ab3_size b ->
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m4 A k).
        { intros b A k Hb X1 X2. destruct (BAP b Hb) as (B1 & B2 & B3).
          apply (slice_out_munchSI RNG m2 m4 (si_hzW L0 (S_A F) sp0) A k); [| exact MU24| exact WM24| |].
          - intros P k' Y1 Y2 Y3. destruct b as [[p Ab] kb]. unfold ab3_addr, ab3_size in X1, X2. cbn [fst snd] in X1, X2.
            pose proof (INL _ Hb) as INb. unfold to_ablock in INb. cbn [fst snd] in INb.
            exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m2 p Ab kb P k' HA2 INb
                     ltac:(clear - X1 Y1; lia) ltac:(clear - X2 Y2; lia) Y3).
          - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B1. clear - B1 X1. lia.
          - intros a' Ha'.
            exact (proj2 (blk_outSI L0 (S_A F) sp0 (ab3_addr b) (ab3_size b) a' G1 G2 G3 L0B B1 B2 B3
                            ltac:(clear - X1 X2 Ha'; lia))). }
        assert (KP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKInfA.kit_preA RNG (S_A F)
                       (Z.shiftr (S_A F) 3 + SHB) sp0 (ac_lo F) L0 pv
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.bmapA (d_blocks d) LBL) HA4 z ist
                       (firstn (Z.to_nat 32768) (skipn (Z.to_nat 0) jw40))
                       (([] ++ [73]) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serZsA.zs_bytesA n (zs_total_in z)
                          (zs_total_out z) (zs_adler z) (zs_data_type z) ma strb) m4).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKInfA.kit_preA.
          split; [rewrite SEQ; clear - A32 ESPn; Z.div_mod_to_equations; lia|].
          split; [unfold HIGHMEM_LO; clear - SEQ ALO LOS ESPn AL; lia|].
          split; [exact G3|].
          split; [reflexivity|].
          split; [rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB; clear - SEQ ALO LOS ESPn AL;
                  Z.div_mod_to_equations; lia|].
          split; [exact SP16|].
          split; [clear - ALO AL; lia|].
          split; [unfold HIGHMEM_LO; clear - ALO AL; lia|].
          split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.IGDW_STACK_A,
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; clear - SPV LOS ESPn; lia|].
          split; [exact SP47|].
          split; [right; exact G2|].
          split; [exact MI4|].
          split; [exact RT4|].
          split; [exact ST4|].
          split.
          { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.IGDW_STACK_A,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK, stk_shz0 in *.
            eapply (ShadowKitA.shz0_sub psegs m4 (sp0 - 8192) 8192); [| | | | | exact SZ84]; clear - G1 AL SP47; lia. }
          split.
          { eapply ShadowKitA.bytes_at_munch; [exact SZQ| exact MU24|]. intros j Hj. rewrite repeat_length in Hj.
            apply (ssh_out_hzSI L0 (S_A F) sp0 _ G1 G4 G3 LSP L0B).
            change (Z.shiftr (S_A F) 3 + SHB) with (shadow_of (S_A F)). clear - Hj. lia. }
          split; [exact SC4|].
          split; [exact SRI4|].
          split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.cars_car _ CARS0)|].
          split.
          { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_apartA,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA.
            rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.unsigned_lit by (clear - SP47 G1 AL; lia). constructor.
            - cbn [fst snd]. right. unfold ab3_addr, ab3_size in *. clear - Epv Hni BI2 ALO. lia.
            - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A19_topA.blk_ivlsIA_forall19.
              intros b blk Hb E. cbn [fst snd]. right.
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E) as INb.
              destruct (BAP blk ltac:(apply in_or_app; right; apply in_or_app; right; exact INb)) as (_ & X & _).
              clear - X ALO. lia. }
          split.
          { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_strm_fpA. split.
            - apply (SLB bi pv 112 HbiL); clear - Epv Hni; lia.
            - intros b blk Hb E.
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E) as INb.
              apply (SLB blk (ab3_addr blk) (ab3_size blk)); [apply in_or_app; right; apply in_or_app; right; exact INb| clear - G1; lia| clear - G1; lia]. }
          split.
          { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA. constructor.
            - cbn [fst snd]. unfold ab3_addr, ab3_size in *.
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BI1.
              clear - Epv Hni BI1 BI2 BI3 G1 G2 AL. lia.
            - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A19_topA.blk_ivlsIA_forall19.
              intros b blk Hb E. cbn [fst snd].
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E) as INb.
              destruct (BAP blk ltac:(apply in_or_app; right; apply in_or_app; right; exact INb)) as (X1 & X2 & X3).
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in X1.
              clear - X1 X2 X3 G1 G2 AL. lia. }
          split; [exact L32|].
          split; [clear - L0B; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, SHB in *; lia|].
          split; [clear - LSP ALO SPV; lia|].
          split; [left; clear - LSP SPV SEQ AL ALO LOS ESPn; lia|].
          split; [exact LC4|].
          split; [exact SB4|].
          split; [exact LSL4|].
          split; [exact CW4|].
          split; [exact SWS4|].
          split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - SEQ LOS ESPn; lia| clear - SEQ STP; lia]|].
          split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTKS| |];
                  unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                  clear - SEQ ALO LOS ESPn A32 AL AH SPAB AB47 STP TOPA TOP47; Z.div_mod_to_equations; lia|].
          split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.IGDW_STACK_A,
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK;
                  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - SPV LOS ESPn; lia| clear - SPV ESPn STOP; lia]|].
          split; [exact RIMG|].
          split; [exact RIMGS|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSL0| clear - L0P; lia| clear - L0P; lia]. }
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serKInfA.ser_kitailA IMARK IGDW Q RNG (S_A F)
                  (Z.shiftr (S_A F) 3 + SHB) sp0 (ac_lo F) L0 pv _ HA4 z ist _); [exact KP| exact FRM|].
        intros m5 fc5 v1 v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v20 v22 v28 v29 v30 v31 FC5 MU5 WM5 MI5 RT5 ST5 SZ5 SR5 SC5 SB5.
        (* ==== the hand-back ==== *)
        assert (STREQ : (([] ++ [73]) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serZsA.zs_bytesA n (zs_total_in z)
                           (zs_total_out z) (zs_adler z) (zs_data_type z) ma strb)
                        ++ DslState.ser_i64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateApi2.inflateMark_m ist)
                        ++ DslZlib.ser_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateApi2.inflateGetDictionary_m ist)
                        = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsModel.ZSI (d_t d) n z ist).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsModel.ZSI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZSerPub.ser_inf_pub,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZSerPub.ser_zhead,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serZsA.zs_bytesA, DslZlib.ser_msg.
          rewrite MEQ. change (DslState.ser_tag 73) with [73]. rewrite app_nil_l, <- !app_assoc. reflexivity. }
        assert (SHa5 : rw_cells psegs m5 (shadow_of L0) (firstn 10 A_serEntA.ser_shpatA)).
        { eapply ShadowKitA.rw_cells_munch; [| exact MU5|].
          - eapply ShadowKitA.rw_cells_munch; [exact SHa| exact MU24|].
            intros x Hx. change (Z.of_nat (cells_size (firstn 10 A_serEntA.ser_shpatA))) with 10 in Hx.
            exact (proj1 (l0sh_out_allSI L0 (S_A F) sp0 (ac_lo F) x ALO ltac:(clear - LOS SPV ESPn; lia) G4 G3 LSP L0B
                            (or_introl Hx))).
          - intros x Hx. change (Z.of_nat (cells_size (firstn 10 A_serEntA.ser_shpatA))) with 10 in Hx.
            exact (proj2 (l0sh_out_allSI L0 (S_A F) sp0 (ac_lo F) x ALO ltac:(clear - LOS SPV ESPn; lia) G4 G3 LSP L0B
                            (or_introl Hx))). }
        assert (SH115 : rw_cells psegs m5 (shadow_of L0 + 10 + 1) [C1 (Z_to_bv 8 (-13))]).
        { eapply ShadowKitA.rw_cells_munch; [| exact MU5|].
          - eapply ShadowKitA.rw_cells_munch; [exact SH11| exact MU24|].
            intros x Hx. change (Z.of_nat (cells_size [C1 (Z_to_bv 8 (-13))])) with 1 in Hx.
            assert (Ex : x = shadow_of L0 + 11) by (clear - Hx; lia).
            exact (proj1 (l0sh_out_allSI L0 (S_A F) sp0 (ac_lo F) x ALO ltac:(clear - LOS SPV ESPn; lia) G4 G3 LSP L0B
                            (or_intror Ex))).
          - intros x Hx. change (Z.of_nat (cells_size [C1 (Z_to_bv 8 (-13))])) with 1 in Hx.
            assert (Ex : x = shadow_of L0 + 11) by (clear - Hx; lia).
            exact (proj2 (l0sh_out_allSI L0 (S_A F) sp0 (ac_lo F) x ALO ltac:(clear - LOS SPV ESPn; lia) G4 G3 LSP L0B
                            (or_intror Ex))). }
        assert (SB5' : rw_cells psegs m5 (shadow_of L0 + 10) [C1 (Z_to_bv 8 (-8))]).
        { replace (Z_to_bv 8 (-8)) with (Z_to_bv 8 248) by (apply bv_eq; reflexivity). exact SB5. }
        eapply K.
        -- exact FC5.
        -- eapply munch_trans.
          ++ eapply munch_weaken; [| exact MU24].
            apply (hz_sub_bodySI L0 (S_A F) sp0 (ac_lo F) (ac_s1 F)); [clear - LOS SPV ESPn; lia| clear - G1 AL; lia].
          ++ eapply munch_weaken; [| exact MU5]. exact (kt_sub_bodySI L0 (S_A F) sp0 (ac_lo F) (ac_s1 F)).
        -- eapply Frame.wmono_trans; [exact WM24| exact WM5].
        -- exact MI5.
        -- unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serU32A.scellsA in SC5. rewrite STREQ in SC5. exact SC5.
        -- exact ST5.
        -- intros _. unfold stk_shz0 in *.
          assert (Z5a : shz0 psegs m5 (sp0 - 8192) 4032).
          { assert (Z4 : shz0 psegs m4 (sp0 - 8192) 4032)
              by (eapply (ShadowKitA.shz0_sub psegs m4 (sp0 - 8192) 8192); [| | | | | exact SZ84]; clear - G1 AL SP47; lia).
            unfold shz0, u8ro in *. eapply ShadowKitA.bytes_at_munch; [exact Z4| exact MU5|].
            intros j Hj. rewrite repeat_length in Hj.
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serBytesA.nshz_valB (sp0 - 8192) 4032
                          ltac:(clear - G1 AL; lia) ltac:(clear - G1; lia)) as NV.
            apply (stksh_out_ktSI L0 (S_A F) sp0 (ac_lo F) _ ALO);
              [clear - LOS SPV ESPn; lia| exact G4| exact G3| exact LSP| exact L0B|].
            rewrite !shadow_of_div. clear - Hj NV LOS SPV ESPn G1 SP16. Z.div_mod_to_equations. lia. }
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.IGDW_STACK_A,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in SZ5.
          change (64 + 4096) with 4160 in SZ5.
          pose proof (ShadowKitA.shz0_app psegs m5 (sp0 - 8192) 4032 4160 ltac:(clear - G1 AL; lia) ltac:(clear - G1; lia) ltac:(clear - G1; lia)
                        ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(clear - SP16; Z.div_mod_to_equations; lia)
                        ltac:(clear - SP47; lia) Z5a ltac:(replace (sp0 - 8192 + 4032) with (sp0 - 4160) by lia; exact SZ5))
            as Z5.
          change (4032 + 4160) with 8192 in Z5. exact Z5.
        -- (* ed.2: the wrapper's K (A_serWrapSwA ed.5) takes any 12 bytes; the witness is ser_shpatA's *)
          assert (SHP5 : rw_cells psegs m5 (shadow_of L0) A_serEntA.ser_shpatA).
          { rewrite <- (firstn_skipn 10 A_serEntA.ser_shpatA).
            change (skipn 10 A_serEntA.ser_shpatA) with ([C1 (Z_to_bv 8 (-8))] ++ [C1 (Z_to_bv 8 (-13))]).
            apply (proj2 (Stdio_pure.rw_cells_app psegs m5 _ _ _)). split; [exact SHa5|].
            change (Z.of_nat (cells_size (firstn 10 A_serEntA.ser_shpatA))) with 10.
            apply (proj2 (Stdio_pure.rw_cells_app psegs m5 _ _ _)). split; [exact SB5'|].
            change (Z.of_nat (cells_size [C1 (Z_to_bv 8 (-8))])) with 1. exact SH115. }
          unfold A_serEntA.ser_shpatA in SHP5. cbn [map] in SHP5. do 12 eexists. exact SHP5. }
    intros ms' Hm. exact Hm.
  Qed.
End SerInfA.
