(*                         (claim               ; RULING     names kept): r2 port of the 11-15 D17b/DUA/Sp/ASpKitTD.v to
   D17b/DUA/Tr2/Sp/ASpKitTD.v =           's relabel e4 base (        text relabelled by symbol + offset and repathed; byte-equal
   to          's kitsA copy), with no further edit: it type-checks over the r2 ASan vocabulary as it stands (MemInvAc keeps the 26
   conjuncts its destructs name, ArmStmtA.v). Imports: Tr2/Sp ASpPres, A_minvA, ASpKit, A_hclearA (     ) and A_tr_closeA (           
   e1 2714dd72). The 11-15 header follows. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 over the mover's
   twin. WHAT DIFFERS: TWO NAMES ONLY. The twin takes the monad lemma [implMDA_bindDA] from A_fr_FL, the patched
   library-frame fragment, which has no counterpart text in the original yet (and whose port will not be imported
   by a kit); the same lemma stands in my Orig/DUA/Sp/A_tr_closeA (its MKit section), so the Require line names
   A_tr_closeA and the one use reads [A_tr_closeA.implMDA_bindDA]. Everything else is the twin's, byte for byte:
   the kit's two closes speak of MemInvA's clauses at ac_sp F, which way (A) keeps. *)
(*            ((e) the ASan spine, r0 DRAFT,           , over ArmStmtA r9 / A_minvA r4): the teardown bodies' kit, the
   ASan twin of              's helpers: the handle lists in the two vocabularies, a slot's facts from lr_kindsA, the
   D-invariant across a slot clear, and the two closes after dsl_hclear's slot stores (A_minvA's transports over a
   [warmA] window): MemInvAc at hclr i d when the slot held no library payload, and MemInvKcA (the destructor's pre). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA A_tr_closeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts DslMonad VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

(** ** Lists *)
Lemma Forall_set_nthA {A} (P : A -> Prop) : forall (l : list A) i v, Forall P l -> P v -> Forall P (set_nth i l v).
Proof. induction l as [|x l IH]; intros [|i] v Hl Hv; cbn; [constructor| constructor| |]; inversion Hl; subst; constructor; auto. Qed.
Lemma hclear_list_set_nthA : forall (hs : list (Z * Z * Z)) i, (i < length hs)%nat ->
  A_hclearA.hclear_list hs i = set_nth i hs hzero.
Proof.
  induction hs as [|e hs IH]; intros [|i] Hi; cbn in Hi |- *; try lia; unfold A_hclearA.hclear_list; cbn; [reflexivity|].
  f_equal. rewrite <- (IH i) by lia. unfold A_hclearA.hclear_list. reflexivity.
Qed.
Lemma map_set_nthA : forall {A B} (f : A -> B) (l : list A) i v, map f (set_nth i l v) = set_nth i (map f l) (f v).
Proof. induction l as [|x l IH]; intros [|i] v; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
Lemma set_nth_set_nthA : forall {A} (l : list A) i a b, set_nth i (set_nth i l a) b = set_nth i l b.
Proof. induction l as [|x l IH]; intros [|i] a b; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
Lemma set_nth_nth_errorA : forall {A} (l : list A) i a, nth_error l i = Some a -> set_nth i l a = l.
Proof.
  induction l as [|x l IH]; intros [|i] a H; cbn in H |- *; try discriminate;
    [inversion H; reflexivity| rewrite (IH i a H); reflexivity].
Qed.
Lemma Z_nat_NA : forall i, 0 <= i -> N.to_nat (Z.to_N i) = Z.to_nat i.
Proof. intros i Hi. apply Nat2Z.inj. rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia. reflexivity. Qed.

(** the handle ADDRESS words of V ([pws]) across the slot-i clear *)
Lemma pws_hclearA : forall c i, (i < length (mv_h c))%nat ->
  pws (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h c (A_hclearA.hclear_list (mv_h c) i)) = set_nth i (pws c) 0.
Proof. intros c i Hi. unfold pws. cbn [mv_h OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h]. rewrite hclear_list_set_nthA by exact Hi. rewrite map_set_nthA. reflexivity. Qed.
Lemma pws_hclear_restoreA : forall c i kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> 0 <= i ->
  set_nthN (Z.to_N i) (pws (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h c (A_hclearA.hclear_list (mv_h c) (Z.to_nat i)))) p = pws c.
Proof.
  intros c i kd p n E Hi. assert (L : (Z.to_nat i < length (mv_h c))%nat) by (apply nth_error_Some; congruence).
  rewrite pws_hclearA by exact L. rewrite set_nthN_set_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
  rewrite set_nth_set_nthA. apply set_nth_nth_errorA. unfold pws. rewrite nth_error_map, E. reflexivity.
Qed.

(** ** The D-state across a slot clear *)
Lemma vm_wf_set_hA : forall (d : DS) hs, vm_wf d -> length hs = 16%nat ->
  Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> vm_wf (sd_h d hs).
Proof. intros d hs W L F. destruct W; constructor; cbn; auto. Qed.
Lemma vm_wf_hclrA : forall (d : DS) i, vm_wf d -> vm_wf (hclr i d).
Proof.
  intros d i W. unfold hclr. apply vm_wf_set_hA; [exact W| |].
  - rewrite length_set_nthN. exact (vw_h_len _ W).
  - rewrite set_nthN_set_nth. apply Forall_set_nthA; [exact (vw_h _ W)| cbn; lia].
Qed.
Lemma dinv_clear_slotA : forall (d : DS) slot, dinv d -> dinv (hclr slot d).
Proof.
  intros d slot [W L A H00 HBY HID]. constructor; cbn; auto.
  - apply vm_wf_hclrA. exact W.
  - unfold hclr. cbn. rewrite set_nthN_set_nth. apply Forall_set_nthA; [exact H00| reflexivity].
  - unfold hclr. cbn. rewrite set_nthN_set_nth. apply Forall_set_nthA; [exact HBY| apply hbytes_ok_empty].
Qed.

(** ** The monad: a pure head *)
Section MKitP.
  Context {rc : runConstT}.
  Lemma implMDA_pure_bindA : forall {A B} RNG (f : DS -> A * DS) (k : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj B) (d : DS) s Q ms,
    ImplA.implMDA RNG (k (fst (f d)) (snd (f d))) s Q ms -> ImplA.implMDA RNG (bindD (pureD f) k d) s Q ms.
  Proof.
    intros A B RNG f k d s Q ms H.
    eapply (A_tr_closeA.implMDA_bindDA RNG (pureD f) k d s (fun p s' RNG' ms' => p = f d /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - unfold pureD. apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto.
    - intros a d' s' RNG' ms' (E & -> & -> & ->). rewrite <- E in H. exact H.
  Qed.
End MKitP.

Section KitTD.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** arm_machA's lr_clearA / lr_kindsA / lr_hp_noneA *)
  Hypothesis LR_CLEAR : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
    librep m (hclr i d) (set_nthN i ps 0) LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = DslZlib.K_DEF <-> exists z ds, h_p e = Some (DslZlib.ZO_def z ds))
    /\ (h_kind e = DslZlib.K_INF <-> exists z st, h_p e = Some (DslZlib.ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = DslZlib.K_RAW <-> exists bs, h_p e = Some (DslZlib.ZO_raw bs))
    /\ (h_kind e = DslZlib.K_ZBUF <-> exists bs, h_p e = Some (DslZlib.ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.

  (** ** handle lists in the two vocabularies *)
  Lemma hs_rel_nth_errorA : forall hs cs i kd p n,
    hs_rel hp hs cs -> nth_error cs i = Some (kd, p, n) -> h_rel hp (nth i hs h_empty) (kd, p, n).
  Proof.
    intros hs cs i kd p n R E. pose proof (hs_rel_length _ _ _ R) as L.
    assert (Hi : (i < length cs)%nat) by (apply nth_error_Some; congruence).
    rewrite <- (nth_error_nth _ _ hzero E). apply hs_rel_nth; [exact R| lia].
  Qed.

  Lemma hs_rel_clearA : forall hs cs i, hs_rel hp hs cs -> (i < length cs)%nat ->
    hs_rel hp (set_nth i hs h_empty) (A_hclearA.hclear_list cs i).
  Proof.
    pose proof (proj2 (LR_HP_NONE 0) eq_refl) as H0.
    induction hs as [|e hs IH]; intros [|c cs] [|i] R Hi; cbn in R, Hi |- *; try contradiction; try lia.
    - destruct R as [_ R']. unfold A_hclearA.hclear_list. cbn. split; [| exact R']. unfold h_rel, hzero. cbn.
      repeat split; try lia. exact H0.
    - destruct R as [R1 R']. unfold A_hclearA.hclear_list in *. cbn. split; [exact R1|]. apply (IH cs i R'). lia.
  Qed.

  (** what slot i of V holds, and what the library representation says about it *)
  Lemma slot_factsA : forall F (d : DS) c m ps LA LBL i,
    vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> librep m d ps LA LBL -> 0 <= i < 16 ->
    exists kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n)
      /\ kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ hp (h_p (nthN (Z.to_N i) (d_h d) h_empty)) p /\ 0 <= p < 2^64
      /\ n = h_n (nthN (Z.to_N i) (d_h d) h_empty)
      /\ (kd = DslZlib.K_DEF <-> exists z ds, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (DslZlib.ZO_def z ds))
      /\ (kd = DslZlib.K_INF <-> exists z st, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (DslZlib.ZO_inf z st))
      /\ (kd = 0 -> h_p (nthN (Z.to_N i) (d_h d) h_empty) = None)
      /\ 0 <= kd <= 64.
  Proof.
    intros F d c m ps LA LBL i REL WF LR IR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
    destruct (nth_error (mv_h c) (Z.to_nat i)) as [[[kd p] n]|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    exists kd, p, n. split; [reflexivity|].
    pose proof (hs_rel_nth_errorA _ _ _ _ _ _ HS E) as HR. rewrite nthN_nth, Z_nat_NA by lia.
    destruct HR as (E1 & E2 & E3 & E4).
    assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
    pose proof (LR_KINDS m d _ _ LBL _ LR IN) as (KD & KI & K0 & _).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
    subst kd n. repeat (split; [first [assumption| reflexivity]|]). exact KR.
  Qed.

  (** V's record after the slot stores relates to hclr i d *)
  Lemma vm_rel_hclrA : forall F (d : DS) c i, vm_rel hp (ac_pay F) (ac_cfg F) d c -> 0 <= i -> (Z.to_nat i < length (mv_h c))%nat ->
    vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N i) d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h c (A_hclearA.hclear_list (mv_h c) (Z.to_nat i))).
  Proof.
    intros F d c i REL I0 IL. unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbnA_in RR. dvcbnA.
    repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
    repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
    rewrite set_nthN_set_nth, Z_nat_NA by lia. apply hs_rel_clearA; assumption.
  Qed.

  (** ** The two closes after dsl_hclear's slot stores (a [warmA] window: the slot in V, the frame and memset's window
      below sp, that window's shadow) *)
  Lemma minv_clear_closeA : forall F RNG (d : DS) s m m' W (c c' : vmc) LA LBL errv i,
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_okA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W [] ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) (hclr i d) c' ->
    mv_arena c' = mv_arena c -> pws c' = set_nthN i (pws c) 0 ->
    lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
    MemInvAc librep hp AI glob_shzA F RNG (hclr i d) s m' c'.
  Proof.
    intros F RNG d s m m' W c c' LA LBL errv i MO AOK MU WM WA MI' ST' SO' SZ' SCR' V' REL' EAR PWS NLP.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & SMF3 & UZ2 & UZ1 & RV & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (actx_okA_site F AOK) as AOKs.
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    apply MemInvAc_iff. exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [apply vm_wf_hclrA; exact WF|].
    split. { change (d_arena (hclr i d)) with (d_arena d). rewrite EAR. eapply arena_chain_frame_armA; try eassumption.
             intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply AHEAP_frame_armA; eassumption. }
    split. { rewrite PWS. apply LR_CLEAR; [| exact NLP].
             eapply librep_frame_armA; try eassumption. eapply arena_chain_blocks_ofA. exact CH. }
    split. { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d) by (eapply aef_cells_frame_armA; eassumption). exact AEF'. }
    split; [exact SO'|].
    split. { change (d_prog (hclr i d)) with (d_prog d).
             eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { change (d_cfg (hclr i d)) with (d_cfg d).
             eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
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
    split; [eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    destruct PENA as (PENm & PENr). split; [eapply penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  Lemma minvK_closeA : forall F RNG (d : DS) s m m' W (c c' : vmc) LA LBL errv i pv,
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_okA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W [] ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) (hclr i d) c' ->
    mv_arena c' = mv_arena c -> set_nthN i (pws c') pv = pws c ->
    MemInvKcA librep hp AI glob_shzA F RNG i pv d s m' c' LA LBL.
  Proof.
    intros F RNG d s m m' W c c' LA LBL errv i pv MO AOK MU WM WA MI' ST' SO' SZ' SCR' V' REL' EAR PWS.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & SMF3 & UZ2 & UZ1 & RV & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (actx_okA_site F AOK) as AOKs.
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    exists errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF|].
    split. { rewrite EAR. eapply arena_chain_frame_armA; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply AHEAP_frame_armA; eassumption. }
    split. { rewrite PWS. eapply librep_frame_armA; try eassumption. eapply arena_chain_blocks_ofA. exact CH. }
    split; [eapply aef_cells_frame_armA; eassumption|].
    split; [exact SO'|].
    split; [eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia|].
    split; [eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia|].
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
    split; [eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    destruct PENA as (PENm & PENr). split; [eapply penvA_m_frame_armA; eassumption| exact PENr].
  Qed.
End KitTD.
