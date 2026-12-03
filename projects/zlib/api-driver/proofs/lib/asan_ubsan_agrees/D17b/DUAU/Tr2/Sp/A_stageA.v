(*                      (                                   ;                    / route          ): the AU edition of
   the 11-15 Both D17b/Both/DUA/Sp/A_stageA.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ). The route holds because the AU r2
   stage_bytes is EQUAL up to addresses to the 11-15 Both asan-ubsan build's (288 bytes, 72 instructions; its walked callees
   dsl_u8 / dsl_hget / dsl_fill / dsl_take differ only in auipc low halves that resolve to the same symbol + offset;
   __asan_memcpy is the runtime contract asan_memcpy_run6aF). The stale absolute addresses the 11-15 comments kept (an
   older listing) are written as symbol + offset (comments only).
   CHANGES: A_tr_IA.i1_vA -> A_stgHA.i1_vA (way (B)); the statement is the AU site file's: Require Import of
   D17b/DUAU/Tr2/Sites/stage_siteAo_r2 (         ,         ) for A_stageSo, and Theorem stage_siteAo states
   stage_siteAo_r2_stmt librep hp AI glob_shzA word for word (                  ). Retarget: the image top FIXED as
   AddrAU.img_hi.       the one 3.08 s u eapply of A_stgSA.dsl_stage_specA is split; its 17 lia side goals are closed
   in their own sentences (2: ...), closers unchanged. *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               6 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                   (md5         ): rule 2; joined Require statements at template l.32-33; split partly twinned statements (DUA: Both:DAImg StdioFilesA RTlsA | shared:ModelA | Both:ShadowA StackA ShadowWrA LayoutA); body whole paths to twinned texts given `Both.`: AsanW.ABase 33, AsanW.AMalloc_iface 4, D6A.CalleeF6a 1, DUA.Sp.A_hsiteS 1, DUA.Sp.ArmKit25A 2, DUA.Sp.ArmKitM1A 21, DUA.Sp.ArmReadA 1, DUA.Sp.ShadowKitA 1; `<11-15 image top>` -> `<11-15 image top + 0x1000>` at l.273, 295, 296, 317, 324, 325, 375. *)
(*         (ASan stage site, r0           ): the proof of A_stageSo.stage_siteAo_stmt (r3), the ASan twin of        's
   DU/Sp/A_stage.stage_siteA. The pieces:
   - the model: A_hsiteA.implMDA_run with ArmKitM1A.stageD_runA, then ArmKitM1A.stage_sim (stageDfA vs H_stage's
     stage_res) with its HIT premise from [stage_hitA] (U's A_lib.stage_hit over the ASan library laws);
   - the machine: A_stgSA.dsl_stage_specA (stage_bytes from its entry to its return), its slices from the heap blocks
     (A_ksiteA.blk_factsK) and the handle a scan hits ([stage_hitA]);
   - the close: the opened invariant at the stage's D-state and memory ([minvo_close_stA], A_csiteA.minvo_close_csA's
     text), the scratch buffers re-read from their writability ([rw_cells_CB_hiS]: the stage leaves only bytes_at of
     the staged prefix), presF_armA, the post. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_take. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_hget. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_stage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import stage_siteAo_r2.   (*            the AU site statement (         ), in place of A_stageSo *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM1A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_stgHA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_stgTA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_stgCA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_stgSA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation u8DA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA.
Local Notation wz z := (Z_to_bv 64 z).

(** the bytes the stage scan's hit points at (empty when it misses or the slot is empty): U's A_lib.hsrc_of over the
    ASan model functions *)
Definition hsrc_ofA (kind : Z) (d : DS) : list byte :=
  match fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA kind (snd (choiceDA 3 d))) with
  | Some (_, e) => match h_p e with Some o => to_bytes (zobj_bytes o) | None => [] end
  | None => []
  end.

(** a handle's address word is its triple's middle component (U's A_lib.pws_pword) *)
Lemma pws_pwordA : forall c slot, (N.to_nat slot < length (mv_h c))%nat ->
  nthN slot (pws c) 0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.pword slot (mv_h c).
Proof.
  intros c slot LT. unfold pws, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.pword. rewrite nthN_nth.
  rewrite <- (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)). cbn [fst snd]. reflexivity.
Qed.

(** stage_res keeps V's arena head (DU/Sp/A26_head.stage_same_arena, restated: no U-image file here) *)
Lemma stage_same_arenaS : forall v payload cap kind hsrc,
  mv_arena (snd (stage_res v payload cap kind hsrc)) = mv_arena v.
Proof.
  intros v payload cap kind hsrc. unfold stage_res, take_src, fill_src, take_vmc.
  destruct (u8_val v payload mod 3 =? 1); [cbn; reflexivity|].
  destruct (u8_val v payload mod 3 =? 2). { destruct (_ =? 0); cbn; reflexivity. }
  destruct (hget_res (set_pc v (u8_pc v)) payload kind) as [[[k p] n]|].
  - destruct (p =? 0); [destruct (_ =? 0); cbn; reflexivity| cbn; reflexivity].
  - destruct (_ =? 0); cbn; reflexivity.
Qed.

(** a cursor step is a 0-graded A_ksiteS frame (ArmKit25A.prstep_mf for mfA) *)
Lemma prstep_mfS : forall (d d' : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep d d' -> d_pc d <= d_fe d ->
  mfA 0 d d'.
Proof.
  intros d d' (pc & r & -> & B & R) LE. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia.
  all: exists []; reflexivity.
Qed.

Section StageA.
  Context {rc : runConstT}.

  (** a byte range above the image that was writable keeps an rw_cells reading across a writability-monotone step
      (no image segment backs it, so writable means present in the memory) *)
  Lemma rw_cells_CB_hiS : forall (m m' : mem) A n (junk : list byte), rw_cells psegs m A [CB n junk] ->
    wmono psegs m m' -> AddrAU.img_hi <= A -> exists junk', rw_cells psegs m' A [CB n junk'].
  Proof.
    intros m m' A n junk RC WM HI.
    pose proof (stk_of_rw_cells psegs m A _ RC) as ST. cbn [cells_size csize] in ST. rewrite Nat.add_0_r in ST.
    assert (ST' : stk psegs m' A (A + Z.of_nat n)).
    { destruct ST as (S0 & S1 & S). split; [exact S0|]. split; [exact S1|]. intros a Ha.
      destruct (S a Ha) as [Wa _]. pose proof (WM _ Wa) as Wa'. split; [exact Wa'|].
      unfold Mem.mrd. destruct (m' (Mem.wa a)) as [b|] eqn:E; [exists b; reflexivity|].
      exfalso. unfold wview in Wa'. rewrite E in Wa'.
      rewrite ref_find_segment_none in Wa' by (try rewrite Mem.wa_unsigned by lia; lia). apply Wa'. reflexivity. }
    destruct (stk_carve psegs m' A (A + Z.of_nat n) n ST' ltac:(lia)) as [_ (junk' & RC')].
    replace (A + Z.of_nat n - Z.of_nat n) with A in RC' by lia. exists junk'. exact RC'.
  Qed.

  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  (** the runtime contract: __asan_memcpy (the take and handle paths' copy) *)
  Hypothesis AMC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF.
  (** the library representation's laws (A_ksiteA's texts) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds))
    /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs))
    /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = DslZlib.ZO_raw bs \/ o = DslZlib.ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arenaA LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  (** the image globals' shadow, and the stdout FILE and its buffer as client image ranges (A_minvA's texts) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** the K_RAW / K_ZBUF handle a stage scan hits (U's A_lib.stage_hit over LR_BYTES / LR_KINDS) *)
  Lemma stage_hitA : forall m (d : DS) c LA LBL PAY CFG kind,
    (kind = K_RAW \/ kind = K_ZBUF) ->
    librep m d (pws c) LA LBL -> vm_rel hp PAY CFG d c -> vm_wf d ->
    forall slot e o, fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA kind (snd (choiceDA 3 d))) = Some (slot, e) ->
      h_p e = Some o ->
      exists bs p A t, (o = ZO_raw bs \/ o = ZO_zbuf bs) /\ zobj_bytes o = bs /\ h_n e = zlength bs
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.pword slot (mv_h c) = A + 16 /\ In (p, A, t) (lib_arenaA LA)
        /\ 16 + zlength bs <= t /\ bytes_at psegs m (A + 16) (to_bytes bs) /\ hsrc_ofA kind d = to_bytes bs.
  Proof.
    intros m d c LA LBL PAY CFG kind HK LR REL WF slot e o HG EO.
    pose proof (u8_simA hp PAY CFG d c REL WF) as (_ & R1 & W1 & K1). unfold choiceDA in HG |- *.
    destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd] in *.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hget_sim hp PAY CFG kind d1 _ R1 W1) as HS.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA kind d1) as [g d2] eqn:EG. cbn [fst snd] in HG.
    subst g.
    destruct HS as (_ & _ & _ & Ee & SLT & HKe & p & _ & _ & _ & PW). vmcbn_in PW.
    assert (EH : d_h d1 = d_h d) by (destruct K1 as (_ & _ & _ & ? & _); assumption).
    rewrite EH in Ee.
    assert (INe : In e (d_h d)). { rewrite Ee, nthN_nth. apply nth_In. rewrite (vw_h_len _ WF). lia. }
    pose proof (LR_KINDS m d (pws c) LA LBL e LR INe) as (_ & _ & _ & _ & KR & KZ).
    assert (OB : exists bs, o = ZO_raw bs \/ o = ZO_zbuf bs).
    { destruct HK as [-> | ->].
      - destruct (proj1 KR HKe) as [bs Hbs]. exists bs. left. congruence.
      - destruct (proj1 KZ HKe) as [bs Hbs]. exists bs. right. congruence. }
    destruct OB as [bs Ho].
    pose proof (LR_BYTES m d (pws c) LA LBL slot o bs LR SLT ltac:(rewrite <- Ee; exact EO) Ho)
      as (EN & BA & pA & A & t & INA & EA & SZ).
    assert (PWE : nthN slot (pws c) 0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.pword slot (mv_h c)).
    { apply pws_pwordA.
      pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                         & HSR & _).
      rewrite <- (hs_rel_length hp _ _ HSR), (vw_h_len _ WF). lia. }
    rewrite PWE in BA, EA.
    exists bs, pA, A, t. split; [exact Ho|]. split; [destruct Ho as [-> | ->]; reflexivity|]. split; [rewrite Ee; exact EN|].
    split; [exact EA|]. split; [exact INA|]. split; [exact SZ|]. split; [rewrite <- EA; exact BA|].
    unfold hsrc_ofA, choiceDA. rewrite EU. cbn [fst snd]. rewrite EG. cbn [fst]. rewrite EO.
    destruct Ho as [-> | ->]; reflexivity.
  Qed.

  (** A_csiteA.minvo_close_csA (A_minvA.minvc_close_armA's proof with the witnesses kept), restated: the opened
      invariant across an arm window that moves the D-state's cursor and rng *)
  Lemma minvo_close_stA : forall F RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W S -> scr_ivsA LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAo librep hp AI glob_shzA F RNG d' s' m' c' LA LBL errv.
  Proof.
    intros F RNG d d' s s' m m' W S c c' LA LBL errv MO AOK MU WM WA SI MI' ST' SO' HEQ SZ' SCR' V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB).
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply arena_chain_frame_armA; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { rewrite HEQ. fold (LBa F LA LBL). eapply AHEAP_frame_armA; eassumption. }
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply librep_frame_armA; try eassumption. eapply arena_chain_blocks_ofA. exact CH. }
    split. { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d) by (eapply aef_cells_frame_armA; eassumption).
             unfold aef_cells in *. rewrite EC, ES, EN. exact AEF'. }
    split; [exact SO'|].
    split. { rewrite EP. eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { rewrite EC. eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply errno_frame_armA; eassumption|].
    split; [eapply astdout_ptr_cells_frame_armA; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply rauxv_ok_frame_armA; eassumption|].
    split; [eapply rt_cells_frame_armA; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply shz0_V_frame_armA; eassumption|].
    split; [eapply glob_shz_frame_armA; eassumption|].
    split; [eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [eapply penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  (*            the AU site statement stage_siteAo_r2_stmt (                                  , the 11-15 stage_siteAo_stmt
     renamed;                     stated word for word); the theorem keeps its 11-15 name (   ) *)
  Theorem stage_siteAo : stage_siteAo_r2_stmt librep hp AI glob_shzA.
  Proof.
    unfold stage_siteAo_r2_stmt.
    intros F RNG d s m c LA LBL errv i D kind sp
           x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DI PLP HI SCD DR HK SPLO SPHI SP16 RA2 FRM0.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A, STAGE_STACK_A in *.
    (* V lies in target_run's fake frame, below ATOP *)
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    (* the heap blocks of the list are apart from V *)
    assert (VBLK : forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
    { intros b Hb. destruct VFK as (cf & INF & VSZ).
      destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DJ.
      unfold ab3_addr, ab3_size. cbn in DJ |- *. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    (* the stack below the call, and its footprint *)
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL STH].
    assert (FSTKk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    (* the VM-read premises (ArmReadA) *)
    assert (MC0 : MemInvAc librep hp AI glob_shzA F RNG d s m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)); exists LA, LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c AOK MC0 PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RV0 & RP0 & VIM0 & PL0).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (vw_cur _ WF) as (CU1 & CU2 & CU3).
    (* the program: in the input buffer, a heap block below ATOP *)
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    (* keep the context free of disjunctions: each one doubles every later lia's case split *)
    assert (BK0 : AddrAU.img_hi <= Ab) by (clear - BK; lia). clear BK.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                     (LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL) as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
    (* ---- the scratch blocks ---- *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & C1 & C2 & C3 & C4
                       & J1 & J2 & J3).
    assert (TLE : scr_tailA LA = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]).
    { unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity. }
    assert (INL : forall b, In b (scr_tailA LA) -> In b (ac_lb F ++ LA ++ LBL)).
    { intros b Hb. apply in_or_app. right. apply in_or_app. left. apply In_scr_tailA. exact Hb. }
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP (INL (p1, A1, 8208) ltac:(rewrite TLE; cbn; tauto))) as (B11 & _ & B13).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP (INL (p2, A2, 16400) ltac:(rewrite TLE; cbn; tauto))) as (B21 & _ & B23).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP (INL (p3, A3, 32784) ltac:(rewrite TLE; cbn; tauto))) as (B31 & _ & B33).
    unfold ab3_addr, ab3_size in B11, B13, B21, B23, B31, B33. cbn [fst snd] in B11, B13, B21, B23, B31, B33.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B11, B21, B31.
    assert (B10 : AddrAU.img_hi <= A1) by (clear - B11; lia). assert (B20 : AddrAU.img_hi <= A2) by (clear - B21; lia).
    assert (B30 : AddrAU.img_hi <= A3) by (clear - B31; lia). clear B11 B21 B31.
    (* ---- which buffer ---- *)
    remember (Z.of_N (scr_capA i)) as cap eqn:ECAP0.
    assert (SEL : exists (pk : aptrA) (Ak : Z) (jk : list byte) (capk : Z),
        capk = cap /\ D = Ak + 16 /\ In (pk, Ak, 16 + capk) (scr_tailA LA) /\ rw_cells psegs m D [CB (Z.to_nat capk) jk]
        /\ 8192 <= capk <= 32768).
    { assert (WZE : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 -> wz x = wz y -> x = y).
      { intros x y Hx Hy E. apply (f_equal bv_unsigned) in E.
        rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit in E by lia. exact E. }
      subst cap. destruct i as [|[|[|i']]]; [| | | clear - HI; lia]; cbn [scr_cellA] in SCD.
      - assert (ED : D = A1 + 16) by (apply WZE; [exact DR| lia| exact (rw_cells_C8_eqHA _ _ _ _ SCD C1)]).
        exists p1, A1, j1, 8192. split; [reflexivity|]. split; [exact ED|].
        split; [rewrite TLE; cbn; tauto|]. split; [rewrite ED; exact J1| lia].
      - assert (ED : D = A2 + 16) by (apply WZE; [exact DR| lia| exact (rw_cells_C8_eqHA _ _ _ _ SCD C2)]).
        exists p2, A2, j2, 16384. split; [reflexivity|]. split; [exact ED|].
        split; [rewrite TLE; cbn; tauto|]. split; [rewrite ED; exact J2| lia].
      - assert (ED : D = A3 + 16) by (apply WZE; [exact DR| lia| exact (rw_cells_C8_eqHA _ _ _ _ SCD C3)]).
        exists p3, A3, j3, 32768. split; [reflexivity|]. split; [exact ED|].
        split; [rewrite TLE; cbn; tauto|]. split; [rewrite ED; exact J3| lia]. }
    destruct SEL as (pk & Ak & jk & capk & ECAP & ED & TLk & DCk & CAPR). subst capk.
    (* the buffer's block: low or high application memory (KD, used where the shadow layout matters), and its bounds *)
    assert (KD : (AddrAU.img_hi <= Ak /\ Ak + (16 + cap) <= 0x7fff7000) \/ (0x10007fff8000 <= Ak /\ Ak + (16 + cap) <= ATOP)).
    { pose proof (blkA_range AI _ _ _ F LA LBL m _ HP (INL _ TLk)) as (K1 & _ & _).
      unfold ab3_addr, ab3_size in K1. cbn [fst snd] in K1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in K1. exact K1. }
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP (INL _ TLk)) as (_ & _ & K3).
    unfold ab3_addr, ab3_size in K3. cbn [fst snd] in K3.
    assert (K10 : AddrAU.img_hi <= Ak) by (clear - KD; lia).
    pose proof KD as KDh. change (id ((AddrAU.img_hi <= Ak /\ Ak + (16 + cap) <= 0x7fff7000)
                                      \/ (0x10007fff8000 <= Ak /\ Ak + (16 + cap) <= ATOP))) in KDh. clear KD.
    assert (INLk : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pk) Ak (16 + cap)) (LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pk) Ak (16 + cap))
        with (to_ablock (pk, Ak, 16 + cap)). apply In_LBa_l. apply INL. exact TLk. }
    set (S := [(D, D + cap)]).
    assert (SI : scr_ivsA LA S).
    { intros iv [<-|[]]. exists (pk, Ak, 16 + cap). split; [exact TLk|]. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    pose proof (scr_factsA_of AI _ _ _ F LA LBL m S HP SI) as SF.
    (* the slices: the program, the buffer *)
    assert (SLP : A_stgTA.sliceS RNG m (mv_prog c) (mv_prog_len c)).
    { intros P' n' H1 H2 H3. rewrite E1 in H1, H2. rewrite E2 in H2.
      apply (A_ksiteA.blk_factsK AI _ _ _ _ _ pb Ab nb P' n' HP INBL); lia. }
    assert (SLD : A_stgTA.sliceS RNG m D cap).
    { intros P' n' H1 H2 H3. apply (A_ksiteA.blk_factsK AI _ _ _ _ _ pk Ak (16 + cap) P' n' HP INLk); lia. }
    pose proof (A_hsiteA.blk_rng_subA AI _ _ _ _ _ pk Ak (16 + cap) D cap HP INLk ltac:(lia) ltac:(lia) ltac:(lia))
      as (RD & RDS).
    set (P := to_bytes (d_prog d)) in *.
    (* ---- the handle a hit stages from ---- *)
    assert (HS : forall k p n, hget_res (A_stgHA.i1_vA c) P kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegs m p (hsrc_ofA kind d) /\ Z.of_nat (length (hsrc_ofA kind d)) = n /\ 0 <= p /\ p + n <= ac_lo F
       /\ (D + cap <= p \/ p + n <= D) /\ (p + n <= V_A F \/ V_A F + VSIZE <= p) /\ A_stgTA.sliceS RNG m p n).
    { intros k p n HG PNZ.
      pose proof (u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (_ & R1 & W1 & KK1).
      remember (snd (u8DA d)) as du eqn:Edu.
      assert (EPGu : d_prog du = d_prog d) by (destruct KK1 as [X _]; exact X).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hget_sim hp (ac_pay F) (ac_cfg F) kind du
                    (set_pc c (u8_pc c)) R1 W1) as HGS.
      rewrite EPGu in HGS. fold P in HGS.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA kind du) as [g du2] eqn:EG.
      assert (HGeq : fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA kind (snd (choiceDA 3 d))) = g).
      { unfold choiceDA. rewrite (surjective_pairing (u8DA d)). cbn [snd]. rewrite <- Edu, EG. reflexivity. }
      unfold A_stgHA.i1_vA in HG.
      destruct g as [[slot e]|].
      2:{ destruct HGS as (_ & _ & _ & HN). rewrite HN in HG. discriminate HG. }
      destruct HGS as (_ & _ & _ & Ee & SLT & HKe & pw & HRES & Hp & Pr & PW). vmcbn_in PW.
      rewrite HRES in HG. injection HG as <- <- <-.
      destruct (h_p e) as [o|] eqn:EO.
      2:{ exfalso. apply PNZ. apply (proj1 (LR_HP_NONE pw)). exact Hp. }
      destruct (stage_hitA m d c LA LBL (ac_pay F) (ac_cfg F) kind HK LR REL WF slot e o HGeq EO)
        as (bs & pA & A & t & Ho & Eb & EN & EA & INA & SZ & BA & HSRC).
      clear Ho HK.
      rewrite HSRC, PW, EA, EN.
      assert (INAL : In (pA, A, t) (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.In_lib_arenaA; exact INA).
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP INAL) as (G1 & _ & G3).
      unfold ab3_addr, ab3_size in G1, G3. cbn [fst snd] in G1, G3.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in G1.
      assert (G10 : AddrAU.img_hi <= A) by (clear - G1; lia). clear G1.
      assert (INAB : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pA) A t) (LBa F LA LBL)).
      { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pA) A t)
          with (to_ablock (pA, A, t)). apply In_LBa_l. exact INAL. }
      unfold zlength in *.
      split; [exact BA|].
      split; [unfold to_bytes; rewrite length_map; reflexivity|].
      split; [lia|]. split; [lia|].
      split. { destruct (sfa_blk _ _ _ _ SF (D, D + cap) (pA, A, t) (or_introl eq_refl)
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact INA)) as [X|X];
               unfold ab3_addr, ab3_size in X; cbn [fst snd] in X; lia. }
      split. { destruct (VBLK _ INAL) as [X|X]; unfold ab3_addr, ab3_size in X; cbn [fst snd] in X;
               unfold A_V_SIZE, VSIZE in *; lia. }
      intros P' n' H1 H2 H3. apply (A_ksiteA.blk_factsK AI _ _ _ _ _ pA A t P' n' HP INAB); lia. }
    (* ---- the HIT premise of stage_sim ---- *)
    assert (HITS : forall slot e o,
        fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA kind (snd (choiceDA 3 d))) = Some (slot, e) ->
        h_p e = Some o ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.pword slot (mv_h c) <> 0
        /\ h_n e = zlength (zobj_bytes o) /\ hsrc_ofA kind d = to_bytes (zobj_bytes o)).
    { intros slot e o HG EO.
      destruct (stage_hitA m d c LA LBL (ac_pay F) (ac_cfg F) kind HK LR REL WF slot e o HG EO)
        as (bs & pA & A & t & Ho & Eb & EN & EA & INA & SZ & BA & HSRC).
      rewrite Eb, EA. split; [| split; [exact EN| exact HSRC]].
      assert (INAL : In (pA, A, t) (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.In_lib_arenaA; exact INA).
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP INAL) as (G1 & _ & _).
      unfold ab3_addr, ab3_size in G1. cbn [fst snd] in G1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in G1. lia. }
    (* ==== the model: stageD as one state function ==== *)
    eapply (A_hsiteA.implMDA_run RNG (stageD (St:=PStateA) (ptr:=aptrA) (scr_capA i) kind)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.stageDfA (scr_capA i) kind));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.stageD_runA|].
    cbv beta.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.stage_sim hp (ac_pay F) (ac_cfg F) (scr_capA i) kind d c
                  (hsrc_ofA kind d) REL WF ltac:(rewrite <- ECAP0; lia)
                  ltac:(destruct HK as [E|E]; rewrite E; cbv; discriminate)
                  (fun pv H => proj1 (LR_HP_NONE pv) H) HITS) as (SB & SR & SW' & SK).
    rewrite <- ECAP0 in SB, SR. fold P in SB, SR.
    assert (KR : 0 <= kind < 2^31) by (destruct HK as [E|E]; rewrite E; unfold K_RAW, K_ZBUF; lia). clear HK.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.stageDf_prstep (scr_capA i) kind d) as PS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.stageDf_bytes (scr_capA i) kind d DI) as FBI.
    rewrite (surjective_pairing (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.stageDfA (scr_capA i) kind d)).
    set (inb := fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.stageDfA (scr_capA i) kind d)) in *.
    set (d' := snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.stageDfA (scr_capA i) kind d)) in *.
    set (staged := fst (stage_res c P cap kind (hsrc_ofA kind d))) in *.
    set (vf := snd (stage_res c P cap kind (hsrc_ofA kind d))) in *.
    assert (MF : mfA 0 d d') by (apply prstep_mfS; [exact PS| lia]).
    assert (DI' : dinv d') by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_dinv; [exact PS| lia| exact DI]).
    pose proof (stage_len c P cap kind (hsrc_ofA kind d) ltac:(lia) ltac:(rewrite E3, E5; lia)) as SL. fold staged in SL.
    assert (LENn : Z.of_nat (length staged) = zlength inb)
      by (rewrite <- SB; unfold to_bytes, zlength; rewrite length_map; reflexivity).
    pose proof SK as (KP & KC & KF & KH & KT & KA & KB & KS & KN & _).
    (* ==== the machine: stage_bytes (A_stgSA.dsl_stage_specA) ==== *)
    change (wz A_STAGE) with (wz A_stgHA.A_STG).
    eapply (A_stgSA.dsl_stage_specA _ RNG sp (ac_lo F) (V_A F) D cap kind c P m FR fc (hsrc_ofA kind d) jk);
      [ exact AMC
      |
      | exact V | exact PB | exact MI | exact PRE | exact STL | exact DCk | exact SHB0 | exact SZV0 | exact SZP0
      | idtac
      | exact RTC
      | exact KR
      | exact HS
      | idtac | exact SP16 | idtac | idtac | idtac | idtac
      | idtac | exact RV0 | exact VIM0 | idtac | exact RP0 | exact PL0
      | idtac | idtac | idtac | idtac
      | idtac
      | idtac
      | exact SLP | exact SLD | exact RDS | exact FIMG | exact FSTKk
      | idtac
      | exact FV | exact FVS
      | idtac | idtac ].
    (*           (    , AU round stg2: the eapply above was ONE 3.08 s u sentence): its 17 side goals that need lia are
       closed here, each in its own sentence, with the 11-15 closers unchanged and in their order (goal 1 stays the
       continuation, the stage's post) *)
    2: (unfold stk_shz0 in SZ0 |- *; unfold A_stgCA.STG_STACK;
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZ0]).
    2: lia.
    2: (unfold A_stgCA.STG_STACK; lia).
    2: lia.
    2: (unfold A_stgCA.STG_STACK, HIGHMEM_LO; lia).
    2: lia.
    2: (right; lia).
    2: (rewrite E1, E2; lia).
    2: lia.
    2: lia.
    2: (unfold id in KDh; unfold amem_rng, SHB, HIGHMEM_LO; lia).
    2: lia.
    2: (destruct (VBLK _ (INL _ TLk)) as [X|X]; unfold ab3_addr, ab3_size in X; cbn [fst snd] in X;
        unfold A_V_SIZE, VSIZE in *; lia).
    2: ((* the program's slice and the buffer are apart *)
        destruct (sfa_blk _ _ _ _ SF (D, D + cap) (pb, Ab, nb) (or_introl eq_refl) ltac:(apply in_or_app; left; exact INB))
          as [X|X]; unfold ab3_addr, ab3_size in X; cbn [fst snd] in X; rewrite E1, E2; lia).
    2: (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub;
          [exact FSTKS| lia
          | rewrite !shadow_of_div; unfold SHB; clear - TOP SPHI; Z.div_mod_to_equations; lia]).
    2: (rewrite E1, E2; apply RPG; lia).
    2: (rewrite E1, E2; apply RPG; lia).
    (* ==== back from stage_bytes, at m' ==== *)
    unfold A_stgCA.stgK. intros m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 V' PB' MI' ST' BD' MU WM SHB' SZV' SZP' SZS'.
    fold staged vf in V', BD'.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    unfold A_stgCA.stgW, A_stgCA.STG_STACK in MU.
    set (W := [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (D, D + cap); (sp - (48 + 4096), sp)]) in *.
    assert (WA : warmA F W S).
    { subst W S. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_cons_scr; [left; reflexivity|]. apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    assert (STH' : stk psegs m' sp (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STH| exact MU| exact WM|]. subst W. cbn [disjoint_from].
      unfold VSIZE in VT. repeat split; lia. }
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact ST'| exact STH'| lia]).
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |]; subst W; cbn [disjoint_from];
        repeat split; lia. }
    assert (SZS2 : stk_shz0 psegs m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in SZ0 |- *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. subst W. cbn [disjoint_from].
      unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in *.
      unfold id in KDh.
      clear - RV0 KDh ED CAPR ALO ALS AL AH AB47 AAB SPLO SPHI VIM0. Z.div_mod_to_equations. repeat split; lia. }
    assert (SCR' : scratch_okA m' d' LA).
    { unfold scratch_okA. rewrite KT. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      destruct (rw_cells_CB_hiS m m' (A1 + 16) 8192 j1 J1 WM ltac:(lia)) as (j1' & J1').
      destruct (rw_cells_CB_hiS m m' (A2 + 16) 16384 j2 J2 WM ltac:(lia)) as (j2' & J2').
      destruct (rw_cells_CB_hiS m m' (A3 + 16) 32768 j3 J3 WM ltac:(lia)) as (j3' & J3').
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1', j2', j3'.
      split; [exact ELA|].
      split; [eapply rw_cells_transport; [exact C1| exact MU| exact WM|];
              subst W; cbn [disjoint_from cells_size csize Nat.add]; repeat split; lia|].
      split; [eapply rw_cells_transport; [exact C2| exact MU| exact WM|];
              subst W; cbn [disjoint_from cells_size csize Nat.add]; repeat split; lia|].
      split; [eapply rw_cells_transport; [exact C3| exact MU| exact WM|];
              subst W; cbn [disjoint_from cells_size csize Nat.add]; repeat split; lia|].
      split; [eapply rw_cells_transport; [exact C4| exact MU| exact WM|];
              subst W; cbn [disjoint_from cells_size csize Nat.add]; repeat split; lia|].
      split; [exact J1'|]. split; [exact J2'| exact J3']. }
    assert (EAR : mv_arena vf = mv_arena c) by (subst vf; apply stage_same_arenaS).
    assert (EHV : mv_h vf = mv_h c) by (subst vf; apply (proj2 (proj2 (proj2 (stage_same_prog _ _ _ _ _))))).
    assert (MC' : MemInvAo librep hp AI glob_shzA F RNG d' s m' vf LA LBL errv).
    { eapply (minvo_close_stA F RNG d d' s s m m' W S c vf LA LBL errv MO0 AOK MU WM WA SI MI' STF' SO' eq_refl SZS2 SCR'
                V' SR SW' EAR EHV); assumption. }
    assert (PRA : presFA AI F (winVA F) m m') by (eapply presF_armA; eassumption).
    (* ---- the post ---- *)
    unfold stage_postAo. cbv beta iota.
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl|]. split; [reflexivity|].
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m', vf.
    split; [rewrite LENn; reflexivity|].
    split; [exact FRM0|]. split; [exact MC'|]. split; [exact EHV|]. split; [exact EAR|].
    split; [exact SK|]. split; [exact MF|]. split; [exact DI'|].
    split; [rewrite <- LENn; lia|]. split; [exact FBI|].
    split; [rewrite SB; exact BD'|].
    split; [exact PRA|]. split; [exact MU| exact WM].
  Qed.
End StageA.
