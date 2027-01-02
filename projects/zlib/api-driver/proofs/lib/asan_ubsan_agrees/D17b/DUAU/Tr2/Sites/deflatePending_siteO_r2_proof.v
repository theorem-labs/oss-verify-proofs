(*                      (                                      ;                    /        /            /       ): PROOF of
   sites/au/deflatePending_siteO_r2.v STATEMENT EDITION 3 (        ). Tree path D17b/DUAU/Tr2/Sites/deflatePending_siteO_r2_proof.v.
   Route: my deflateBound_siteO_r2_proof (callpreB, here callpreP: the call from sp = ac_sp F with the free stack
   [ac_lo F + 4096, ac_sp F)) and            's deflateGetDictionary_siteA_r2_proof (its out-cell in the locals band: the
   slice by the band's writable shadow, the hybrid memory, minvc_close_armA at the hybrid over the warm stack band,
   ArmBandA.minvc_bandA across the cells, presFA over the five client cases), here for TWO out-cells pp / pb:
   - the slices (cell_sliceP): a 4-aligned 4-byte cell in [ac_fr F + 64, ac_fr F + 480) sits in one shadow granule (its shz
     byte from the premise) and its 64-aligned window lies in [ac_fr F + 32, vhullA_hi (V_A F)): ed.2's band premise gives
     the shadow writable up to V's hull start, MemInvAc's vhull_okA from there (ShadowKitA.shw_app);
   - apart from the stream and its blocks: the fake frame's disjointness from every heap block (AI_blocks_disjoint);
   - the hybrid memory m2 (hyb2P =            's hybG twice): m's bytes on both cells, m''s on the stack band.
   Section hypotheses: PEND : ZdStmt2A.deflatePending_stmtA (the AU call law, kept a hypothesis per            ;             's
   Zd/ZdPendingA2 proves it); SREP_DA (the library's deflate streams are ZdRepA's); LAWS : lib_lawsA LIB hp; GS_FRAME,
   ACI_FILE, ACI_BUF (A_minvA's image hypotheses, verbatim). The theorem is at LibRepA.librepA srep_defA srep_infA trepA tfpA,
   hp / AI / glob_shzA free. Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState FP SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmBandA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmt2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import deflatePending_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** a payload arena block is an arena block (         's pay_arena_InA5, verbatim) *)
Lemma pay_arena_InP : forall (b : ablk3) LA, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) -> In b LA.
Proof.
  intros b LA H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA in H.
  rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H.
Qed.

(**          's blk_ivlsA5, verbatim *)
Lemma blk_ivlsP : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk)) ->
  Forall P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA L ids).
Proof.
  intros L ids P. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA.
  induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [exact (H b blk (or_introl eq_refl) E)| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. exact (H b' blk' (or_intror Hb') E').
Qed.

(** a write split in two (           's hybG, verbatim): the memory m'' that has m's bytes on [l, h) and m''s elsewhere *)
Lemma hybP : forall (m m' : word -> option byte) (l h : Z) W,
  munch ((l, h) :: W) m m' -> wmono psegs m m' -> (forall x : word, l <= bv_unsigned x < h -> m x <> None) ->
  exists m'' : word -> option byte,
    munch W m m'' /\ wmono psegs m m'' /\ munch [(l, h)] m'' m' /\ wmono psegs m'' m'
    /\ munch [(l, h)] m' m'' /\ wmono psegs m' m'' /\ (forall x, m'' x = m x \/ m'' x = m' x).
Proof.
  intros m m' l h W MU WM MP.
  exists (fun x : word => if ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool then m x else m' x).
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - intros x Hx. cbv beta. destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool eqn:E; [reflexivity|].
    apply MU. cbn [outside]. split; [| exact Hx].
    apply Bool.andb_false_iff in E. destruct E as [E|E]; [apply Z.leb_gt in E| apply Z.ltb_ge in E]; lia.
  - intros x Hx. unfold wview in Hx |- *. cbv beta.
    destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool eqn:E; [exact Hx|].
    pose proof (WM x) as Y. unfold wview in Y. exact (Y Hx).
  - intros x Hx. cbn [outside] in Hx. destruct Hx as [Hx _]. cbv beta.
    destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool eqn:E; [| reflexivity].
    apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. exfalso. lia.
  - intros x Hx. unfold wview in Hx |- *. cbv beta in Hx.
    destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool eqn:E; [| exact Hx].
    pose proof (WM x) as Y. unfold wview in Y. exact (Y Hx).
  - intros x Hx. cbn [outside] in Hx. destruct Hx as [Hx _]. cbv beta.
    destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool eqn:E; [| reflexivity].
    apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. exfalso. lia.
  - intros x Hx. unfold wview. cbv beta.
    destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool eqn:E.
    + apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
      destruct (m x) eqn:Ex; [discriminate| exfalso; exact (MP x (conj E1 E2) Ex)].
    + exact Hx.
  - intros x. cbv beta. destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool; [left| right]; reflexivity.
Qed.

(** the same over two ranges (hybP twice): m's bytes on [l1, h1) and [l2, h2), m''s elsewhere *)
Lemma hyb2P : forall (m m' : word -> option byte) (l1 h1 l2 h2 : Z) W,
  munch ((l1, h1) :: (l2, h2) :: W) m m' -> wmono psegs m m' ->
  (forall x : word, l1 <= bv_unsigned x < h1 -> m x <> None) ->
  (forall x : word, l2 <= bv_unsigned x < h2 -> m x <> None) ->
  exists m'' : word -> option byte,
    munch W m m'' /\ wmono psegs m m'' /\ munch [(l1, h1); (l2, h2)] m'' m' /\ wmono psegs m'' m'
    /\ munch [(l1, h1); (l2, h2)] m' m'' /\ wmono psegs m' m'' /\ (forall x, m'' x = m x \/ m'' x = m' x).
Proof.
  intros m m' l1 h1 l2 h2 W MU WM MP1 MP2.
  destruct (hybP m m' l1 h1 ((l2, h2) :: W) MU WM MP1) as (m1 & MU01 & WM01 & MU1' & WM1' & MU'1 & WM'1 & PT1).
  destruct (hybP m m1 l2 h2 W MU01 WM01 MP2) as (m2 & MU02 & WM02 & MU21 & WM21 & MU12 & WM12 & PT2).
  exists m2. split; [exact MU02|]. split; [exact WM02|].
  split.
  { apply (munch_trans _ m2 m1 m').
    - eapply munch_weaken; [| exact MU21]. intros x Hx. cbn [outside] in Hx |- *. tauto.
    - eapply munch_weaken; [| exact MU1']. intros x Hx. cbn [outside] in Hx |- *. tauto. }
  split; [exact (wmono_trans _ _ _ _ WM21 WM1')|].
  split.
  { apply (munch_trans _ m' m1 m2).
    - eapply munch_weaken; [| exact MU'1]. intros x Hx. cbn [outside] in Hx |- *. tauto.
    - eapply munch_weaken; [| exact MU12]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
  split; [exact (wmono_trans _ _ _ _ WM'1 WM12)|].
  intros x. destruct (PT2 x) as [E|E]; [left; exact E|]. rewrite E. exact (PT1 x).
Qed.

Section DpdSiteAProof.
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

  (** the call (the AU call law ZdStmt2A.deflatePending_stmtA); the library's deflate streams are ZdRepA's *)
  Hypothesis PEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.deflatePending_stmtA.
  Hypothesis SREP_DA : forall m L HA pv z ds,
    srep_defA m L HA pv z ds <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m L HA pv z ds.
  (** the library's laws at librepA (minvc_close_armA's / minvc_bandA's frame laws) *)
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
  Lemma callpreP : forall F RNG (d : DS) s m c LA LBL errv HA (slot : N) z ds hn pv lo sp STK (ra : word) (fc : bv 32),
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
      by (apply in_or_app; right; apply in_or_app; left; apply pay_arena_InP; exact Hbi).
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
      - apply blk_ivlsP. intros b blk Hb E. cbn [fst snd]. right.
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

  (** a written range above the image holds bytes in [m] itself (           's rw_cells_someG, verbatim) *)
  Lemma rw_cells_someP : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) A cs, rw_cells psegs m A cs ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= A -> A + Z.of_nat (cells_size cs) <= 2 ^ 63 ->
    forall x : word, A <= bv_unsigned x < A + Z.of_nat (cells_size cs) -> m x <> None.
  Proof.
    intros m A cs [[Hwf (B0 & B1 & B)] _] HA HT x Hx.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length in B by exact Hwf.
    specialize (B (Z.to_nat (bv_unsigned x - A)) ltac:(lia)).
    rewrite Z2Nat.id in B by lia. replace (A + (bv_unsigned x - A)) with (bv_unsigned x) in B by lia.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.ref_mrd_overlay in B
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia; lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa in B. rewrite Z_to_bv_bv_unsigned in B. rewrite B.
    apply nth_error_Some. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length by exact Hwf. lia.
  Qed.

  (** a block of the heap list lies apart from target_run's fake frame (           's fk_apartG, verbatim) *)
  Lemma fk_apartP : forall L RNG st F LA LBL m cf b,
    AHEAPa L RNG st (LBa F LA LBL) m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf)
          (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (ac_fk F) ->
    In b (ac_lb F ++ LA ++ LBL) ->
    ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf <= ab3_addr b.
  Proof.
    intros L RNG st F LA LBL m cf b HP INF Hb.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                (In_LBa_l _ _ _ _ Hb) (In_LBa_fk F LA LBL _ INF) ltac:(unfold to_ablock; discriminate)) as [D|D];
      unfold to_ablock in D;
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D;
      unfold ab3_addr, ab3_size; lia.
  Qed.

  (** an out-cell as deflatePending's slice: a 4-aligned 4-byte word in F's locals band from ac_fr F + 64 (statement ed.3).
      It sits in one shadow granule, so any sub-slice has the cell's shadow byte (the premise's shz); its 64-aligned
      window lies in [ac_fr F + 32, vhullA_hi (V_A F)), whose shadow is writable: the band [ac_fr F + 32, ac_fr F + 480) by
      ed.2's premise, from vhullA_lo (V_A F) on by MemInvAc's vhull_okA (the two joined by ShadowKitA.shw_app); the frame's
      footprint by fpA *)
  Lemma cell_sliceP : forall RNG (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) F p,
    actx_siteA F -> fpA F RNG -> vhull_okA RNG m (V_A F) ->
    ac_fr F + 64 <= p -> p + 4 <= ac_fr F + 480 -> p mod 4 = 0 ->
    shz psegs m p 4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m
      (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m p 4.
  Proof.
    intros RNG m F p AOK FP VH L1 L2 P4 SZ SHW.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & _).
    pose proof FP as (_ & _ & _ & _ & _ & _ & _ & RFR & RFS).
    destruct (ArmBandA.frA_facts F AOK) as (cf & INF & FS & FB & F8).
    pose proof (ArmBandA.shbA_bounds F AOK) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FB.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N in SHW.
    destruct VH as [VW _].
    unfold vhullA_lo, vhullA_hi, V_A, A_V_OFF, VSIZE in VW.
    assert (HLb : ac_fr F + 448 <= 64 * ((ac_fr F + 480) / 64) <= ac_fr F + 480 /\ (64 * ((ac_fr F + 480) / 64)) mod 8 = 0)
      by (clear - FR32; Z.div_mod_to_equations; lia).
    assert (HHb : ac_fr F + 1128 <= 64 * ((ac_fr F + 480 + 648 + 63) / 64) <= ac_fr F + 1191)
      by (clear - FR32; Z.div_mod_to_equations; lia).
    set (HL := 64 * ((ac_fr F + 480) / 64)) in *.
    set (HH := 64 * ((ac_fr F + 480 + 648 + 63) / 64)) in *.
    clearbody HL HH.
    (* the shadow writable over [ac_fr F + 32, HH) *)
    assert (SHW2 : shw psegs m (ac_fr F + 32) (HH - (ac_fr F + 32))).
    { replace (HH - (ac_fr F + 32)) with ((HL - (ac_fr F + 32)) + (HH - HL)) by ring.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_app psegs m (ac_fr F + 32) (HL - (ac_fr F + 32)) (HH - HL)).
      - clear - FB. lia.
      - clear - HLb. lia.
      - clear - HLb HHb. lia.
      - clear - FR32. Z.div_mod_to_equations. lia.
      - replace (ac_fr F + 32 + (HL - (ac_fr F + 32))) with HL by ring. exact (proj2 HLb).
      - clear - HHb B4 B5 B6 B7 B8. lia.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub; [| | | | | exact SHW];
          clear - HLb FB B4 B5 B6 B7 B8; lia.
      - replace (ac_fr F + 32 + (HL - (ac_fr F + 32))) with HL by ring. exact VW. }
    (* the cell's granule *)
    destruct SZ as (r & RL & RB).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
    assert (SP : shadow_of P = shadow_of p)
      by (rewrite !shadow_of_div; clear - H1 H2 H3 P4; Z.div_mod_to_equations; lia).
    assert (N1 : nshz P n = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (E8 : (P + n - 1) / 8 = P / 8) by (clear - H1 H2 H3 P4; Z.div_mod_to_equations; lia).
      rewrite E8. replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
    assert (N2 : nshz p 4 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (E8 : (p + 4 - 1) / 8 = p / 8) by (clear - P4; Z.div_mod_to_equations; lia).
      rewrite E8. replace (p / 8 - p / 8 + 1) with 1 by lia. reflexivity. }
    split; [| split; [| split]].
    - exists r. split.
      + unfold shz_last_ok in RL |- *. destruct RL as [R0|(R1 & R2)]; [left; exact R0|].
        right. split; [exact R1|]. clear - H1 H2 H3 P4 R2. Z.div_mod_to_equations. lia.
      + unfold shz_bytes in RB |- *. rewrite N1, SP. rewrite N2 in RB. exact RB.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
      split; [unfold amem_rng, HIGHMEM_LO, SHB in *; clear - H1 H2 H3 FB FS L1 L2 B4 B5 B6 B7 B8; lia|]. split; [lia|].
      exists (64 * (P / 64)), (64 * (P / 64) + 64).
      split; [rewrite Z.mul_comm; apply Z_mod_mult|].
      split; [replace (64 * (P / 64) + 64) with ((P / 64 + 1) * 64) by ring; apply Z_mod_mult|].
      split; [clear - H1 H2 H3; Z.div_mod_to_equations; lia|].
      split; [clear - H1 H2 H3 P4; Z.div_mod_to_equations; lia|].
      replace (64 * (P / 64) + 64 - 64 * (P / 64)) with 64 by ring.
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub; [| | | | | exact SHW2];
        clear - H1 H2 H3 P4 FR32 L1 L2 HLb HHb FB B4 B5 B6 B7 B8; Z.div_mod_to_equations; lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RFR| |]; clear - H1 H2 H3 L1 L2; lia.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RFS| |];
        rewrite shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - H1 H2 H3 FR32 L1 L2; Z.div_mod_to_equations; lia.
  Qed.

  (** the call's writes (the two cells and the free stack [ac_lo F + 4096, ac_sp F)) keep every client address outside a
      window that holds the two cells: the five cases of aclientA (           's pres_dgdG over these writes) *)
  Lemma pres_dpdP : forall L RNG st F LA LBL m m' pp pb (X : Z -> Prop),
    AHEAPa L RNG st (LBa F LA LBL) m -> actx_siteA F ->
    ac_fr F + 64 <= pp -> pp + 4 <= ac_fr F + 480 -> ac_fr F + 64 <= pb -> pb + 4 <= ac_fr F + 480 ->
    (forall a, pp <= a < pp + 4 -> X a) -> (forall a, pb <= a < pb + 4 -> X a) ->
    munch ([(pp, pp + 4); (pb, pb + 4)] ++ [(ac_lo F + 4096, ac_sp F)]) m m' ->
    wmono psegs m m' -> presFA AI F X m m'.
  Proof.
    intros L RNG st F LA LBL m m' pp pb X HP AOK L1 L2 L3 L4 XD1 XD2 MU WM a Ha HC.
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
      refine (conj (fun D => H2 (XD1 a D)) (conj (fun D => H2 (XD2 a D)) (conj _ I))); clear - H1 ALO ALS; lia.
    - (* a client block *)
      assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (fk_apartP _ _ _ F LA LBL m cf b HP INF HbA) as D2.
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP HbA) as (_ & _ & D3).
      refine (conj _ (conj _ (conj _ I))); clear - Hr D2 D3 FS ALO L1 L2 L3 L4; lia.
    - (* a caller's fake frame, or target_run's own outside the two cells *)
      pose proof (FKA _ Hb) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
      refine (conj (fun D => NX (XD1 a D)) (conj (fun D => NX (XD2 a D)) (conj _ I))); clear - Hr FK AL ALO; lia.
    - (* an image range the heap interface keeps *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI1.
      refine (conj _ (conj _ (conj _ I))); clear - Hr HI1 FB AL ALO L1 L3; lia.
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
      refine (conj _ (conj _ (conj _ I))); clear - DV FB FS AL ALO L1 L2 L3 L4; lia.
  Qed.

  (** THE SITE: deflatePending(s, pp, pb) from sp = ac_sp F, its free stack [ac_lo F + 4096, ac_sp F) *)
  Theorem deflatePending_siteO_r2_proof : deflatePending_siteO_r2_stmt LIB hp AI glob_shzA.
  Proof.
    intros F RNG d s m c slot z ds hnv pp pb jp jb x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK FP MC SLT NTH L1 L2 L3 L4 P4 Q4 APT CP CB SZp SZb SHW SZP RA FC.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct LR as (HA & LX).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (ArmBandA.shbA_bounds F AOK) as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7 & SB8).
    destruct (ArmBandA.frA_facts F AOK) as (cf & INF & FS & FB & F8).
    set (pv := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0).
    (* ---- the slot's stream at m, and what the call asks of it (callpreP) ---- *)
    destruct (callpreP F RNG d s m c LA LBL errv HA slot z ds hnv pv (ac_lo F + 4096) (ac_sp F)
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.PENDING_STACK_A x1 fc AOK FP MO LX SLT NTH eq_refl)
      as (SR & ZP & SA & ZF & (bi & Hbi & Epv & Hni));
      [ lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.PENDING_STACK_A; lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.PENDING_STACK_A, ARM_STACK_A in *; lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.PENDING_STACK_A, ARM_STACK_A in *; lia
      | lia | clear - A32; Z.div_mod_to_equations; lia | exact RA | exact FC | ].
    assert (HbiA : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply pay_arena_InP; exact Hbi).
    assert (DFK : forall b, In b (ac_lb F ++ LA ++ LBL) ->
              ab3_addr b + ab3_size b <= ac_fr F
              \/ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf <= ab3_addr b)
      by (intros b Hb; exact (fk_apartP _ _ _ F LA LBL m cf b HP INF Hb)).
    (* ==== deflatePending(s, pp, pb) (PEND) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
    { eapply (PEND RNG (bmapA (d_blocks d) LBL) HA m FR fc) with (lo := ac_lo F + 4096) (pv := pv) (z := z) (ds := ds)
        (pendc := pp) (bitsc := pb) (jp := jp) (jb := jb).
      1: exact SR. 1: exact ZP. 1: exact SA. 1: exact ZF. 1: exact CP. 1: exact CB. 1: exact P4. 1: exact Q4.
      1: clear - SB3 L1; lia. 1: clear - SB3 L3; lia.
      1: left; clear - L2 SB4 SB5; lia. 1: left; clear - L4 SB4 SB5; lia.
      1: exact APT.
      (* the two cells apart from the z_stream (in the payload block bi) and from the stream's blocks (in LBL): the
         fake frame's disjointness *)
      1: { intros a Ha. split.
           - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_strmA. intros Pa.
             pose proof (DFK bi HbiA) as D2.
             clear - Pa Ha D2 Epv Hni FS L1 L2 L3 L4. lia.
           - intros (b & blk & Hb & E & Pa).
             pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E) as INL.
             assert (HbA2 : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact INL).
             pose proof (DFK blk HbA2) as D2.
             clear - Pa Ha D2 FS L1 L2 L3 L4. lia. }
      1: exact (cell_sliceP RNG m F pp AOK FP VH L1 L2 P4 SZp SHW).
      1: exact (cell_sliceP RNG m F pb AOK FP VH L3 L4 Q4 SZb SHW). }
    (* ==== the post: zd_retA's state; the relation closed at the hybrid memory m2 (the warm stack band), then carried
       across the two cells (locals-band writes, ArmBandA) ==== *)
    intros ms'. unfold dpd_postA_r2.
    destruct (DeflateApi2.deflatePending14_m ds) as [[rcv pending] bits] eqn:EPD.
    intros POST. cbv beta iota in POST |- *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.zd_retA in POST.
    destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc' & m' & EMS & FC' & RCV
                      & MU & WM & MI' & RT' & STK' & SZ' & SR' & PND & BTS & CP' & CB').
    assert (USP : bv_unsigned (wz (ac_sp F)) = ac_sp F)
      by (apply unsigned_lit; clear - ALS ALO AAB AB47 AL; unfold ARM_STACK_A in *; lia).
    rewrite USP in MU, STK', SZ'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FB.
    (* the hybrid memory: m's bytes on the two cells, m''s elsewhere (hyb2P) *)
    assert (MU0 : munch ((pp, pp + 4) :: (pb, pb + 4) :: [(ac_lo F + 4096, ac_sp F)]) m m') by exact MU.
    assert (MPp : forall x : word, pp <= bv_unsigned x < pp + 4 -> m x <> None).
    { intros x Hx. refine (rw_cells_someP m _ _ CP _ _ x _); cbn [cells_size csize Nat.add];
        clear - Hx SB3 L1 L2 SB4 SB5 SB6 SB7 SB8; lia. }
    assert (MPb : forall x : word, pb <= bv_unsigned x < pb + 4 -> m x <> None).
    { intros x Hx. refine (rw_cells_someP m _ _ CB _ _ x _); cbn [cells_size csize Nat.add];
        clear - Hx SB3 L3 L4 SB4 SB5 SB6 SB7 SB8; lia. }
    destruct (hyb2P m m' pp (pp + 4) pb (pb + 4) _ MU0 WM MPp MPb)
      as (m2 & MU02 & WM02 & MU2' & WM2' & MU'2 & WM'2 & PT).
    (* ---- the arm's facts at m2 (m with the call's stack band) ---- *)
    assert (MI2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m2).
    { intros x bt E. destruct (PT x) as [E'|E']; rewrite E' in E; [exact (MI x bt E)| exact (MI' x bt E)]. }
    assert (STK2 : stk psegs m2 (ac_lo F) (ac_sp F)).
    { unfold ARM_STACK_A in ALS.
      destruct (stk_split psegs m (ac_lo F) (ac_lo F + 4096) (ac_sp F) STK0 ltac:(clear - ALS; lia)) as [SB _].
      apply (stk_merge psegs m2 (ac_lo F) (ac_lo F + 4096) (ac_sp F)); [| | clear - ALS; lia].
      - eapply stk_transport_disjoint; [exact SB| exact MU02| exact WM02|]. cbn [disjoint_from].
        refine (conj _ I); clear; lia.
      - eapply stk_transport_disjoint; [exact STK'| exact MU'2| exact WM'2|]. cbn [disjoint_from].
        refine (conj _ (conj _ I)); clear - L2 L4 SB4 SB5; lia. }
    assert (SO2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m2 (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU02| exact WM02| |];
        cbn [disjoint_from]; refine (conj _ I); clear - ALO AL; lia. }
    assert (SZ2 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. unfold ARM_STACK_A in *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz0_munch psegs _ m m2); [| | | | exact SZS| exact MU02].
      - clear - ALS ALO AL; lia.
      - clear - AAB AB47; lia.
      - lia.
      - intros x Hx.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in Hx.
        cbn [outside]. refine (conj _ I); clear - Hx ALO AL; lia. }
    assert (V2 : VAT psegs m2 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU02| exact WM02|]. rewrite vcells_size.
      cbn [disjoint_from]. unfold V_A, A_V_OFF, VSIZE. refine (conj _ I); clear - FB FS ALO AL; lia. }
    assert (SCR2 : scratch_okA m2 d LA).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA _ m m2 d d LA SCR eq_refl MU02 WM02);
        try (cbn [disjoint_from]; refine (conj _ I); clear - ALO AL; lia).
      intros b Hb. cbn [disjoint_from].
      pose proof (A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP
                    ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as BB.
      refine (conj _ I); clear - BB ALO AL; lia. }
    (* ---- the relation at m2 (minvc_close_armA over the warm stack band), then at m' (minvc_bandA) ---- *)
    assert (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d s m2 c).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.minvc_close_armA LIB hp AI glob_shzA
                (ll_frameA _ _ LAWS) (ll_vmA _ _ LAWS) GS_FRAME ACI_FILE ACI_BUF
                F RNG d d s s m m2 _ [] c c LA LBL errv);
        [exact MO| exact AOK| exact MU02| exact WM02| | | exact MI2| exact STK2| exact SO2| reflexivity| exact SZ2
        | exact SCR2| exact V2| exact REL| exact WF| reflexivity ..].
      - apply warmA_cons_stk; [apply Z.le_refl| apply Z.le_refl| apply warmA_nil].
      - intros iv []. }
    assert (MC' : MemInvAc LIB hp AI glob_shzA F RNG d s m' c).
    { eapply (ArmBandA.minvc_bandA LIB hp AI glob_shzA (ll_frameA _ _ LAWS) GS_FRAME F RNG d s m2 m' c
                [(pp, pp + 4); (pb, pb + 4)]);
        [exact MC2| exact AOK| exact MU2'| exact WM2'| | exact MI'].
      unfold ArmBandA.bandA. constructor; [| constructor; [| constructor]];
        left; cbn [fst snd]; clear - L1 L2 L3 L4; lia. }
    (* ---- the post's clauses ---- *)
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, fc', m'.
    split; [exact EMS|]. split; [exact FC'|]. split; [exact RCV|]. split; [exact PND|]. split; [exact BTS|].
    split; [exact MC'|]. split; [exact CP'|]. split; [exact CB'|].
    split.
    { exact (pres_dpdP _ _ _ F LA LBL m m' pp pb (fun a => pp <= a < pp + 4 \/ pb <= a < pb + 4)
               HP AOK L1 L2 L3 L4 (fun a Ha => or_introl Ha) (fun a Ha => or_intror Ha) MU WM). }
    split; [| exact WM].
    eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside app] in Hx |- *.
    destruct Hx as (X1 & X2 & X3 & _). refine (conj X1 (conj X2 (conj _ I))). clear - X3. lia.
  Qed.
End DpdSiteAProof.
