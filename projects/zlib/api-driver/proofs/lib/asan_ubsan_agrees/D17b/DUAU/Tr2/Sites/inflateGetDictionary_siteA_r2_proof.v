(*                         (row AU_A17,                     ; sites/au/inflateGetDictionary_siteA_r2.TAKEN;                 OK
            ): PROOF of sites/au/inflateGetDictionary_siteA_r2.v (        ). Tree path D17b/DUAU/Tr2/Sites/
   inflateGetDictionary_siteA_r2_proof.v: the Section lemma inflateGetDictionary_siteA_r2_proof over the Section's hypotheses
   (IGD = Zi/A_igdwStmt.inflateGetDictionary_stmtA; SREP_IA; LAWS : lib_lawsA; A_minvA's GS_FRAME, ACI_FILE, ACI_BUF).
   Route:            's placed deflateGetDictionary_siteA_r2_proof.v (ed.2, 64d5ccab), line for line, with the DU twins'
   inflate-vs-deflate differences: the K_INF slot (srep_infA, LibRepA.inf_blksA), the AU inflate contract's PURE-call
   helpers A_irwStmt.zi_preA / zi_apartA / zi_fpA (its stream part zi_strm_fpA) / slice_okIA / zi_retA in place of
   ZdStmtA.zd_preA / stk_apartA / zd_fpA / slice_okA / zd_retA (same bodies), no patch-13x guard, and ONE new premise of
   the contract, the slot's carrier InflateCarDef.CAR ist: from the table invariant (LibRepA.librepAx's DU.ZtInvU.ztinv,
   its inflate conjunct, LibRepA.cars_car; ztinv_carA below, the ZO_inf half of DUA A_copyTA.ztinv_slotA,    ). Arm 17's
   dlen word: A_IGD_DLEN_OFF / A_IGD_DLEN_SHB (fake frame + 240, shadow byte + 30). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2 InflateCarDef.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmBandA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_igdStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_igdwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import inflateGetDictionary_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** a payload arena block is an arena block (           's pay_arena_InAG, restated) *)
Lemma pay_arena_InAI : forall (b : ablk3) LA, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) -> In b LA.
Proof.
  intros b LA H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA in H.
  rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H.
Qed.

(** the blocks' intervals (           's blk_ivlsAG, at the inflate contract's A_irwStmt.blk_ivlsIA) *)
Lemma blk_ivlsAI : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk)) ->
  Forall P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.blk_ivlsIA L ids).
Proof.
  intros L ids P. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.blk_ivlsIA.
  induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [exact (H b blk (or_introl eq_refl) E)| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. exact (H b' blk' (or_intror Hb') E').
Qed.

(** the inflate slots of a ztinv state carry their stream's carrier (the ZO_inf half of DUA A_copyTA.ztinv_slotA,     
    the table invariant's inflate conjunct, LibRepA.cars_car) *)
Lemma ztinv_carA : forall (d : DS) i z st, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.ztinv d ->
  (i < length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d))%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty)
    = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z st) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR st.
Proof.
  intros d i z st H Hi E. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & IC & _).
  pose proof (nth_In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty Hi) as IN.
  exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.cars_car _ (IC _ z st IN E)).
Qed.

(** a write split in two (11-15 A7_getdictA.v hyb7;            's hybG, verbatim) *)
Lemma hybI : forall (m m' : word -> option byte) (l h : Z) W,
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

Section IgdSiteAProof.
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

  (** the call (Zi/A_igdwStmt.inflateGetDictionary_stmtA, the AU library contract); the library's inflate streams are ZiRepA's *)
  Hypothesis IGD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_igdwStmt.inflateGetDictionary_stmtA.
  Hypothesis SREP_IA : forall m L HA pv z st,
    srep_infA m L HA pv z st <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA m L HA pv z st.
  (** the library's laws at librepA (want_inf_siteA_r2_proof's LAWS): minvc_close_armA's / minvc_bandA's frame laws *)
  Hypothesis LAWS : lib_lawsA LIB hp.
  (** A_minvA's image hypotheses, verbatim (the deflate site proof's) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI
                                   /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI
                                  /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv.

  (** a whole library call on a K_INF slot with its free stack [lo, sp) (callpreG at the inflate contract's helpers, plus
      the slot's carrier) *)
  Lemma callpreI : forall F RNG (d : DS) s m c LA LBL errv HA (slot : N) z ist hn pv lo sp STK (ra : word) (fc : bv 32),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepAx srep_defA srep_infA trepA tfpA m d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pws c) LA LBL HA ->
    (slot < 16)%N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty = {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z ist); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := hn |} ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pws c) 0 = pv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F <= lo -> 16 <= STK -> lo + STK <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A + STK <= sp -> sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA pv z ist
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_preA m lo (wz sp) ra fc STK
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_apartA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ist lo (wz sp)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_fpA RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ist (wz sp) STK
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR ist
    /\ (exists bi, In bi (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) /\ pv = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bi + 16 /\ 16 + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bi).
  Proof.
    intros F RNG d s m c LA LBL errv HA slot z ist hn pv lo sp STK ra fc AOK FP MO LX SLT NTH PWS LO1 S16 LSP SPW SPS SP16 RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof LX as (_ & (_ & SLOTS) & _ & _ & _ & _ & H16 & _ & _ & ZI & _).
    assert (HI : (N.to_nat slot < 16)%nat) by lia.
    (* the carrier, from the table invariant at the slot *)
    assert (CARi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR ist).
    { apply (ztinv_carA d (N.to_nat slot) z ist ZI ltac:(rewrite H16; exact HI)).
      rewrite <- nthN_nth, NTH. reflexivity. }
    pose proof (SLOTS (N.to_nat slot) HI) as SR. rewrite <- !nthN_nth, NTH, PWS in SR.
    unfold slot_repA in SR. cbn [h_kind h_p h_n kind_ofA] in SR. destruct SR as (_ & _ & ILA & SRI).
    pose proof ILA as (bi & Hbi & Epv & Hni).
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply pay_arena_InAI; exact Hbi).
    pose proof (blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BR1 & BR2 & BR3).
    assert (BLB : forall b blk, In b (inf_blksA ist) -> bmapA (d_blocks d) LBL b = Some blk ->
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
    split; [exact (proj1 (SREP_IA _ _ _ _ _ _) SRI)|].
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_preA. rewrite unsigned_lit by lia.
      split; [exact MI|]. split; [exact RT|].
      split.
      { destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK0 ltac:(lia)) as [X _].
        exact (proj2 (stk_split psegs m (ac_lo F) lo sp X ltac:(lia))). }
      split; [lia|]. split; [lia|]. split; [unfold HIGHMEM_LO in *; lia|]. split; [lia|]. split; [exact SP16|].
      split; [| split; [exact RA| exact FC]].
      unfold stk_shz0 in *. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - ARM_STACK_A) ARM_STACK_A);
        [unfold ARM_STACK_A; lia| unfold ARM_STACK_A; lia| unfold ARM_STACK_A; lia| unfold ARM_STACK_A; lia| unfold ARM_STACK_A; lia| exact SZS]. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_apartA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.strm_ivlsIA.
      rewrite unsigned_lit by lia. constructor.
      - cbn [fst snd]. right. unfold ab3_addr, ab3_size in *. lia.
      - apply blk_ivlsAI. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X). lia. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_fpA. rewrite unsigned_lit by lia.
      split; [exact FIMG|].
      split; [exact FIMGS|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_strm_fpA.
      split.
      - intros P n X1 X2 X3. apply (SLC bi HbiL P n); [unfold ab3_addr, ab3_size in *; lia| unfold ab3_addr, ab3_size in *; lia| exact X3].
      - intros b blk Hb E P n X1 X2 X3. apply (SLC blk (BLB b blk Hb E) P n X1 X2 X3). }
    split; [exact CARi|].
    exact ILA.
  Qed.
  (** one word read two ways (du's rw_cells_C8_eqO, AU image) *)
  Lemma rw_cells_C8_eqI : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
  Proof.
    intros m A x y R1 R2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
    cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
    assert (E : Mem.le8 x = Mem.le8 y).
    { apply List.nth_error_ext. intros i. pose proof (Mem.length_le8 x) as Lx. pose proof (Mem.length_le8 y) as Ly.
      destruct (Nat.lt_ge_cases i 8) as [LT|GE].
      - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
      - rewrite !(proj2 (nth_error_None _ _)) by lia. reflexivity. }
    rewrite <- (Mem.le_bytes_to_word_le8 x), <- (Mem.le_bytes_to_word_le8 y), E. reflexivity.
  Qed.

  (** the dlen word (ac_fr F + A_IGD_DLEN_OFF, 4 bytes) as inflateGetDictionary's length slice (dlen_sliceG at arm 17's
      word): its shadow byte 4 (the arm unpoisoned it), the 64-aligned window around it inside the locals band, whose
      shadow is writable (the statement's shw premise), the frame's footprint (fpA) *)
  Lemma dlen_sliceI : forall RNG (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) F,
    actx_siteA F -> fpA F RNG ->
    rw_cells psegs m (shadow_of (ac_fr F) + A_IGD_DLEN_SHB) [C1 (Z_to_bv 8 4)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m
      (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.slice_okIA RNG m (ac_fr F + A_IGD_DLEN_OFF) 4.
  Proof.
    intros RNG m F AOK FP SH4 SHW.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & _).
    pose proof FP as (_ & _ & _ & _ & _ & _ & _ & RFR & RFS).
    destruct (ArmBandA.frA_facts F AOK) as (cf & INF & FS & FB & F8).
    pose proof (ArmBandA.shbA_bounds F AOK) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FB.
    assert (U30 : u8ro psegs m (shadow_of (ac_fr F) + A_IGD_DLEN_SHB) [Z_to_bv 8 4]).
    { pose proof SH4 as [[_ B30] _]. cbn [cells_bytes cbytes] in B30. rewrite app_nil_r in B30. exact B30. }
    unfold A_IGD_DLEN_OFF, A_IGD_DLEN_SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.slice_okIA. intros P n H1 H2 H3.
    assert (SP : shadow_of P = shadow_of (ac_fr F) + 30)
      by (rewrite !shadow_of_div; clear - H1 H2 H3 FR32; Z.div_mod_to_equations; lia).
    split; [| split; [| split]].
    - exists 4. split.
      + unfold shz_last_ok. right. split; [lia|]. clear - H1 H2 H3 FR32. Z.div_mod_to_equations. lia.
      + unfold shz_bytes.
        assert (NS : nshz P n = 1%nat).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          assert (E8 : (P + n - 1) / 8 = P / 8) by (clear - H1 H2 H3 FR32; Z.div_mod_to_equations; lia).
          rewrite E8. replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
        rewrite NS. cbn [Nat.pred repeat app]. rewrite SP. exact U30.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
      split; [unfold amem_rng, HIGHMEM_LO, SHB in *; clear - H1 H2 H3 FB FS; lia|]. split; [lia|].
      exists (64 * (P / 64)), (64 * (P / 64) + 64).
      split; [rewrite Z.mul_comm; apply Z_mod_mult|].
      split; [replace (64 * (P / 64) + 64) with ((P / 64 + 1) * 64) by ring; apply Z_mod_mult|].
      split; [clear - H1 H2 H3; Z.div_mod_to_equations; lia|].
      split; [clear - H1 H2 H3 FR32; Z.div_mod_to_equations; lia|].
      replace (64 * (P / 64) + 64 - 64 * (P / 64)) with 64 by ring.
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub; [| | | | | exact SHW];
        clear - H1 H2 H3 FR32 B3 B4 B7 B8 AL AH FB FS; unfold HIGHMEM_LO in *; Z.div_mod_to_equations; lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RFR| lia| lia].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RFS| |];
        rewrite shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - H1 H2 H3 FR32; Z.div_mod_to_equations; lia.
  Qed.

  (** a written range above the image holds bytes in [m] itself (DUA's A_isyncExitA.rw_cells_someI, AU image) *)
  Lemma rw_cells_someI : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) A cs, rw_cells psegs m A cs ->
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

  (** two byte cells read as one *)
  Lemma rw_cells_CB2I : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) A a b (x y : list byte),
    rw_cells psegs m A [CB a x; CB b y] -> rw_cells psegs m A [CB (a + b) (x ++ y)].
  Proof.
    intros m A a b x y [[WF BA] WR].
    cbn [cells_wf cell_wf] in WF. destruct WF as (Lx & Ly & _).
    cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
    cbn [cells_size csize] in WR. rewrite Nat.add_0_r in WR.
    split; [split|].
    - cbn [cells_wf cell_wf]. split; [rewrite length_app; lia| exact I].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact BA.
    - cbn [cells_size csize]. rewrite Nat.add_0_r. exact WR.
  Qed.

  (** a block of the heap list lies apart from target_run's fake frame (AI_blocks_disjoint) *)
  Lemma fk_apartI : forall L RNG st F LA LBL m cf b,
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

  (** the call's writes (the dictionary slice in sc_dict's payload, the dlen word, the free stack [ac_lo F + 4096,
      ac_sp F)) keep every client address outside a window that holds the dlen word: the five cases of aclientA *)
  Lemma pres_igdI : forall L RNG st F LA LBL m m' p3 A3 (X : Z -> Prop),
    AHEAPa L RNG st (LBa F LA LBL) m -> actx_siteA F -> scr_ivsA LA [(A3 + 16, A3 + 16 + 32768)] ->
    In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL) ->
    (forall a, ac_fr F + A_IGD_DLEN_OFF <= a < ac_fr F + A_IGD_DLEN_OFF + 4 -> X a) ->
    munch ([(A3 + 16, A3 + 16 + 32768); (ac_fr F + A_IGD_DLEN_OFF, ac_fr F + A_IGD_DLEN_OFF + 4)]
           ++ [(ac_lo F + 4096, ac_sp F)]) m m' ->
    wmono psegs m m' -> presFA AI F X m m'.
  Proof.
    intros L RNG st F LA LBL m m' p3 A3 X HP AOK SIV IN3 XD MU WM a Ha HC.
    split; [| intros Y; apply WM; exact Y].
    apply MU. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia.
    pose proof (scr_factsA_of AI _ _ _ F LA LBL m _ HP SIV) as [_ SFB _ SFK].
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    destruct (ArmBandA.frA_facts F AOK) as (cf & INF & FS & FB & F8).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN3) as (B3a & _ & B3c).
    unfold ab3_addr, ab3_size in B3a, B3c. cbn [fst snd] in B3a, B3c.
    unfold ARM_STACK_A, A_IGD_DLEN_OFF in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in B3a, FB.
    cbn [outside app]. unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NX)|[[(iv & Hiv & Hr) _]|(a' & Ha' & NX & ->)]]]].
    - (* the stack at/above sp *)
      refine (conj _ (conj (fun D => H2 (XD a D)) (conj _ I))); clear - H1 ALO ALS B3c; lia.
    - (* a client block *)
      assert (HbL : In b (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (SFB _ b (or_introl eq_refl) HbL) as D1. cbn [fst snd] in D1.
      pose proof (fk_apartI _ _ _ F LA LBL m cf b HP INF HbA) as D2.
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP HbA) as (_ & _ & D3).
      refine (conj _ (conj _ (conj _ I))); clear - Hr D1 D2 D3 FS ALO; lia.
    - (* a caller's fake frame *)
      pose proof (SFK _ b (or_introl eq_refl) Hb) as D1. cbn [fst snd] in D1.
      pose proof (FKA _ Hb) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
      refine (conj _ (conj (fun D => NX (XD a D)) (conj _ I))); clear - Hr D1 FK AL ALO; lia.
    - (* an image range the heap interface keeps *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI1.
      refine (conj _ (conj _ (conj _ I))); clear - Hr HI1 B3a FB AL ALO; lia.
    - (* the shadow of the stack at/above sp or of a caller's fake frame *)
      assert (A'0 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [H1|(b & Hb & Hr)]; [clear - H1 ALS ALO AL; lia|].
        pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
        clear - Hr FK AL AH. lia. }
      rewrite shadow_of_div. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
      assert (DV : 0 <= a' / 8 < 2 ^ 44) by (clear - A'0; Z.div_mod_to_equations; lia).
      refine (conj _ (conj _ (conj _ I))); clear - DV B3a FB FS AL ALO; lia.
  Qed.

  Theorem inflateGetDictionary_siteA_r2_proof : inflateGetDictionary_siteA_r2_stmt LIB hp AI glob_shzA.
  Proof.
    intros F RNG d s m c slot z ist hnv sdict jl x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK FP MC SLT NTH SDC SDR JL SH4 SHW RA FC.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct LR as (HA & LX).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (ArmBandA.shbA_bounds F AOK) as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7 & SB8).
    destruct (ArmBandA.frA_facts F AOK) as (cf & INF & FS & FB & F8).
    set (pv := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0).
    destruct (callpreI F RNG d s m c LA LBL errv HA slot z ist hnv pv (ac_lo F + 4096) (ac_sp F)
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_igdwStmt.IGDW_STACK_A x1 fc AOK FP MO LX SLT NTH eq_refl)
      as (SR & ZP & SA & ZF & CARi & (bi & Hbi & Epv & Hni));
      [ lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_igdwStmt.IGDW_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *; lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_igdwStmt.IGDW_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, ARM_STACK_A in *; lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_igdwStmt.IGDW_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, ARM_STACK_A in *; lia
      | lia | clear - A32; Z.div_mod_to_equations; lia | exact RA | exact FC | ].
    (* ---- the scratch layer: sc_dict's payload, A3 + 16 (scratch_okA r7) ---- *)
    pose proof SCR as (ZI & ZO & ZD & ZW & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3
                       & ELA & SCI & SCO & SCD & SCW & SJ1 & SJ2 & SJ3).
    assert (IN3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; left; reflexivity).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN3) as (B3a & B3b & B3c).
    unfold ab3_addr, ab3_size in B3a, B3b, B3c. cbn [fst snd] in B3a, B3b, B3c.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in B3a, FB.
    assert (ESD : sdict = A3 + 16).
    { pose proof (rw_cells_C8_eqI _ _ _ _ SDC SCD) as E. apply (f_equal bv_unsigned) in E.
      rewrite (unsigned_lit sdict) in E by lia. rewrite (unsigned_lit (A3 + 16)) in E by lia. exact E. }
    subst sdict.
    assert (IN3T : In (p3, A3, 32784) (scr_tailA LA)).
    { unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
      rewrite skipn_app, (skipn_all2 LA0) by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia.
      cbn [app skipn]. left. reflexivity. }
    assert (SIV : scr_ivsA LA [(A3 + 16, A3 + 16 + 32768)]).
    { intros iv [<- | []]. exists (p3, A3, 32784). unfold ab3_addr, ab3_size. cbn [fst snd].
      split; [exact IN3T|]. lia. }
    pose proof (scr_factsA_of AI _ _ _ F LA LBL m _ HP SIV) as SF.
    (* ==== inflateGetDictionary(s, A3 + 16, &dlen) (IGD) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
    { eapply (IGD RNG m (bmapA (d_blocks d) LBL) HA FR fc) with (lo := ac_lo F + 4096) (pv := pv) (z := z) (ist := ist)
        (dp := A3 + 16) (lp := ac_fr F + A_IGD_DLEN_OFF) (dcap := 32768) (junk := j3) (jl := jl).
      1: exact SR. 1: exact ZP. 1: exact SA. 1: exact ZF. 1: exact CARi. 1: exact SJ3. 1: lia. 1: lia. 1: exact JL.
      1: unfold A_IGD_DLEN_OFF; clear - FR32; Z.div_mod_to_equations; lia.
      1: lia. 1: unfold A_IGD_DLEN_OFF; lia.
      1: left; unfold ARM_STACK_A in *; lia.
      1: left; unfold A_IGD_DLEN_OFF; lia.
      (* both slices apart from the z_stream (in the payload block bi) and from the stream's blocks (in LBL): the dict
         slice by the scratch facts (sfa_blk), the dlen word by the fake frame's disjointness *)
      1: { pose proof SF as [_ SFB _ _].
           assert (HbL : In bi (ac_lb F ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA ++ LBL))
             by (apply in_or_app; right; apply in_or_app; left;
                 exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub LA bi Hbi)).
           assert (HbA : In bi (ac_lb F ++ LA ++ LBL))
             by (apply in_or_app; right; apply in_or_app; left; apply pay_arena_InAI; exact Hbi).
           assert (DFK : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                     ab3_addr b + ab3_size b <= ac_fr F
                     \/ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf <= ab3_addr b).
           { intros b Hb.
             destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                         (In_LBa_l _ _ _ _ Hb) (In_LBa_fk F LA LBL _ INF) ltac:(unfold to_ablock; discriminate)) as [D|D];
               unfold to_ablock in D;
               cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D;
               unfold ab3_addr, ab3_size; clear - D; lia. }
           intros a Ha. unfold A_IGD_DLEN_OFF in Ha. split.
           - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_strmA. intros Pa.
             pose proof (SFB _ bi (or_introl eq_refl) HbL) as D1. pose proof (DFK bi HbA) as D2. cbn [fst snd] in D1.
             clear - Pa Ha D1 D2 Epv Hni FS. lia.
           - intros (b & blk & Hb & E & Pa).
             pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E) as INL.
             assert (HbL2 : In blk (ac_lb F ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA ++ LBL))
               by (apply in_or_app; right; apply in_or_app; right; exact INL).
             assert (HbA2 : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact INL).
             pose proof (SFB _ blk (or_introl eq_refl) HbL2) as D1. pose proof (DFK blk HbA2) as D2. cbn [fst snd] in D1.
             clear - Pa Ha D1 D2 FS. lia. }
      (* the dlen word apart from the dict slice (sfa_fk on the fake frame) *)
      1: { pose proof SF as [_ _ _ SFK]. pose proof (SFK _ _ (or_introl eq_refl) INF) as D.
           cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D.
           unfold A_IGD_DLEN_OFF. clear - D FS. lia. }
      (* the dict slice's shadow facts (the p3 block's, A_ksiteA.blk_factsK) *)
      1: { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.slice_okIA. intros P n X1 X2 X3.
           apply (A_ksiteA.blk_factsK AI _ _ _ _ m p3 A3 32784 P n HP (In_LBa_l _ _ _ _ IN3));
             [clear - X1; lia| clear - X2; lia| exact X3]. }
      1: exact (dlen_sliceI RNG m F AOK FP SH4 SHW).
    }
    (* ==== the post: zi_retA's state; the relation closed at the hybrid memory m2 (the warm writes: the dictionary
       slice and the free stack), then carried across the dlen word (a locals-band write, ArmBandA) ==== *)
    intros ms'. unfold igd_postA.
    destruct (InflateApi2.inflateGetDictionary_m ist) as [rcv dd] eqn:EGD.
    intros POST. cbv beta iota in POST |- *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_retA in POST.
    destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc' & m' & EMS & FC' & RCV
                      & MU & WM & MI' & RT' & STK' & SZ' & SR' & DL' & ZL & FB' & junk' & DJ').
    assert (USP : bv_unsigned (wz (ac_sp F)) = ac_sp F)
      by (apply unsigned_lit; clear - ALS ALO AAB AB47 AL; unfold ARM_STACK_A in *; lia).
    rewrite USP in MU, STK', SZ'.
    assert (A3LO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= A3)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; clear - B3a; lia).
    assert (FRT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= ac_fr F
                  /\ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf <= ATOP)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; clear - FB AL; lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in A3LO, FRT.
    pose proof SF as [_ _ _ SFK]. pose proof (SFK _ _ (or_introl eq_refl) INF) as DFR.
    cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DFR.
    (* the hybrid memory: m's bytes on the dlen word, m''s elsewhere (hybI) *)
    assert (MU0 : munch ((ac_fr F + A_IGD_DLEN_OFF, ac_fr F + A_IGD_DLEN_OFF + 4)
                         :: [(A3 + 16, A3 + 16 + 32768); (ac_lo F + 4096, ac_sp F)]) m m').
    { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside app] in Hx |- *.
      destruct Hx as (X1 & X2 & X3 & _). exact (conj X2 (conj X1 (conj X3 I))). }
    assert (MP : forall x : word, ac_fr F + A_IGD_DLEN_OFF <= bv_unsigned x < ac_fr F + A_IGD_DLEN_OFF + 4 -> m x <> None).
    { intros x Hx. refine (rw_cells_someI m _ _ JL _ _ x _); cbn [cells_size csize Nat.add];
        unfold A_IGD_DLEN_OFF in *; clear - Hx FRT FS AH; lia. }
    destruct (hybI m m' _ _ _ MU0 WM MP) as (m2 & MU02 & WM02 & MU2' & WM2' & MU'2 & WM'2 & PT).
    (* ---- the arm's facts at m2 ---- *)
    assert (MI2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m2).
    { intros x bt E. destruct (PT x) as [E'|E']; rewrite E' in E; [exact (MI x bt E)| exact (MI' x bt E)]. }
    assert (STK2 : stk psegs m2 (ac_lo F) (ac_sp F)).
    { unfold ARM_STACK_A in ALS.
      destruct (stk_split psegs m (ac_lo F) (ac_lo F + 4096) (ac_sp F) STK0 ltac:(clear - ALS; lia)) as [SB _].
      apply (stk_merge psegs m2 (ac_lo F) (ac_lo F + 4096) (ac_sp F)); [| | clear - ALS; lia].
      - eapply stk_transport_disjoint; [exact SB| exact MU02| exact WM02|]. cbn [disjoint_from].
        refine (conj _ (conj _ I)); clear - A3LO B3c ALO; lia.
      - eapply stk_transport_disjoint; [exact STK'| exact MU'2| exact WM'2|]. cbn [disjoint_from].
        refine (conj _ I). unfold A_IGD_DLEN_OFF. clear - FRT FS ALO ALS; lia. }
    assert (SO2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m2 (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU02| exact WM02| |];
        cbn [disjoint_from]; refine (conj _ (conj _ I)); clear - A3LO ALO AL; lia. }
    assert (SZ2 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. unfold ARM_STACK_A in *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz0_munch psegs _ m m2); [| | | | exact SZS| exact MU02].
      - clear - ALS ALO AL; lia.
      - clear - AAB AB47; lia.
      - lia.
      - intros x Hx.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in Hx.
        cbn [outside]. refine (conj _ (conj _ I)); clear - Hx B3a ALO AL; lia. }
    assert (V2 : VAT psegs m2 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU02| exact WM02|]. rewrite vcells_size.
      cbn [disjoint_from]. unfold V_A, A_V_OFF, VSIZE. refine (conj _ (conj _ I)); clear - DFR FRT FS ALO; lia. }
    assert (SCR2 : scratch_okA m2 d LA).
    { assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
      assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; left; reflexivity).
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN1) as (_ & _ & B1c).
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN2) as (_ & _ & B2c).
      unfold ab3_addr, ab3_size in B1c, B2c. cbn [fst snd] in B1c, B2c.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ IN1) (In_LBa_l _ _ _ _ IN3) ltac:(unfold to_ablock; discriminate)) as D13.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ IN2) (In_LBa_l _ _ _ _ IN3) ltac:(unfold to_ablock; discriminate)) as D23.
      unfold to_ablock in D13, D23.
      cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D13, D23.
      assert (E32 : (length dd + Z.to_nat (32768 - ZIface.zlength dd))%nat = 32768%nat).
      { apply Nat2Z.inj. rewrite Nat2Z.inj_add, Z2Nat.id by (clear - ZL; lia).
        unfold ZIface.zlength. change (Z.of_nat 32768) with 32768. ring. }
      pose proof (rw_cells_CB2I _ _ _ _ _ _ DJ') as DJ2. rewrite E32 in DJ2.
      split; [exact ZI|]. split; [exact ZO|]. split; [exact ZD|]. split; [exact ZW|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, (to_bytes dd ++ junk'). split; [exact ELA|].
      split; [eapply rw_cells_transport; [exact SCI| exact MU02| exact WM02|]; cbn [disjoint_from cells_size csize Nat.add];
              refine (conj _ (conj _ I)); clear - A3LO ALO AL; lia|].
      split; [eapply rw_cells_transport; [exact SCO| exact MU02| exact WM02|]; cbn [disjoint_from cells_size csize Nat.add];
              refine (conj _ (conj _ I)); clear - A3LO ALO AL; lia|].
      split; [eapply rw_cells_transport; [exact SCD| exact MU02| exact WM02|]; cbn [disjoint_from cells_size csize Nat.add];
              refine (conj _ (conj _ I)); clear - A3LO ALO AL; lia|].
      split; [eapply rw_cells_transport; [exact SCW| exact MU02| exact WM02|]; cbn [disjoint_from cells_size csize Nat.add];
              refine (conj _ (conj _ I)); clear - A3LO ALO AL; lia|].
      split; [eapply rw_cells_transport; [exact SJ1| exact MU02| exact WM02|]; rewrite ArmBandA.cb8192A; cbn [disjoint_from];
              refine (conj _ (conj _ I)); clear - D13 B1c ALO; lia|].
      split; [eapply rw_cells_transport; [exact SJ2| exact MU02| exact WM02|]; rewrite ArmBandA.cb16384A; cbn [disjoint_from];
              refine (conj _ (conj _ I)); clear - D23 B2c ALO; lia|].
      eapply rw_cells_transport; [exact DJ2| exact MU'2| exact WM'2|]. rewrite ArmBandA.cb32768A. cbn [disjoint_from].
      refine (conj _ I). unfold A_IGD_DLEN_OFF. clear - DFR FS; lia. }
    (* ---- the relation at m2 (minvc_close_armA over the warm writes), then at m' (minvc_bandA) ---- *)
    assert (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d s m2 c).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.minvc_close_armA LIB hp AI glob_shzA
                (ll_frameA _ _ LAWS) (ll_vmA _ _ LAWS) GS_FRAME ACI_FILE ACI_BUF
                F RNG d d s s m m2 _ [(A3 + 16, A3 + 16 + 32768)] c c LA LBL errv);
        [exact MO| exact AOK| exact MU02| exact WM02| | exact SIV| exact MI2| exact STK2| exact SO2| reflexivity| exact SZ2
        | exact SCR2| exact V2| exact REL| exact WF| reflexivity ..].
      apply warmA_cons_scr; [left; reflexivity|]. apply warmA_cons_stk; [apply Z.le_refl| apply Z.le_refl| apply warmA_nil]. }
    assert (MC' : MemInvAc LIB hp AI glob_shzA F RNG d s m' c).
    { eapply (ArmBandA.minvc_bandA LIB hp AI glob_shzA (ll_frameA _ _ LAWS) GS_FRAME F RNG d s m2 m' c
                [(ac_fr F + A_IGD_DLEN_OFF, ac_fr F + A_IGD_DLEN_OFF + 4)]);
        [exact MC2| exact AOK| exact MU2'| exact WM2'| | exact MI'].
      unfold ArmBandA.bandA. constructor; [| constructor]. left. cbn [fst snd]. unfold A_IGD_DLEN_OFF. clear - AOK; lia. }
    (* ---- the post's clauses ---- *)
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, fc', m'.
    split; [exact EMS|]. split; [exact FC'|]. split; [exact RCV|]. split; [exact MC'|]. split; [exact DL'|].
    split.
    { (* the dlen word's shadow byte: no write reaches the shadow *)
      eapply rw_cells_transport; [exact SH4| exact MU| exact WM|]. cbn [disjoint_from app cells_size csize Nat.add].
      rewrite shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, A_IGD_DLEN_SHB, A_IGD_DLEN_OFF.
      assert (DV : 0 <= ac_fr F / 8 < 2 ^ 44 - 2 ^ 20) by (clear - FRT FS AH; Z.div_mod_to_equations; lia).
      refine (conj _ (conj _ (conj _ I))); clear - DV B3a FB FS ALO AL; lia. }
    split; [exact ZL|]. split; [exact FB'|].
    split.
    { eapply rw_cells_transport; [exact SCD| exact MU| exact WM|]. cbn [disjoint_from app cells_size csize Nat.add].
      unfold A_IGD_DLEN_OFF. refine (conj _ (conj _ (conj _ I))); clear - A3LO FRT ALO AL; lia. }
    split.
    { destruct DJ' as [[_ (BA0 & BA1 & BA)] _]. cbn [cells_bytes cbytes] in BA1, BA.
      split; [exact BA0|]. split; [rewrite !length_app in BA1; clear - BA1; lia|].
      intros i Hi. rewrite (BA i ltac:(rewrite !length_app; clear - Hi; lia)). rewrite nth_error_app1 by exact Hi. reflexivity. }
    exact (pres_igdI _ _ _ F LA LBL m m' p3 A3 (fun a => ac_fr F + A_IGD_DLEN_OFF <= a < ac_fr F + A_IGD_DLEN_OFF + 4)
             HP AOK SIV IN3 (fun a Ha => Ha) MU WM).
  Qed.
End IgdSiteAProof.
