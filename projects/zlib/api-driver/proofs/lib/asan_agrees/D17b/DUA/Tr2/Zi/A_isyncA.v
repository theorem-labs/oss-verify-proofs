(*            (shared C5               , rules               ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                      (                      ;                ): r2 ASan edition. RETARGET (retarget_r5,          ,
   ASan AddrA pair; decscan), proof only: (1) the image span pair in the copy of the premise RIMG is
   `AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)` (          's approved span form,       ); (2) the return address of
   the inflateReset call, an 11-15 decimal, is (addr! (AddrA.f_inflateSync + 0x4f8)) (inflateSync: same size on both
   pins, RELOC-UB), with the AddrEval import added. Statements unchanged. *)
(*                        (                           ; the     's order        via           ,          's          ):
   SPEED EDITION (   ), PROOF ONLY, SUPERSEDES          's          (447 s u, sentences up to 129 s u, Qed 5.6 s u).
   Statements unchanged (skeleton diff against b3f4e753, comments and proof bodies removed: no item changed or removed;
   ADDED only the Section lemmas isync_postA / isync_retA / isync_nfoundA and the Local Ltacs fupdW_goF, dq_liaI, dq_liaF).
   (1) fupdW_goF =      's A_isyncKitA.fupdW_goA with each unchanged field's disjointness lia over the state base alone
   (the kit's lias zified the whole walk context: 129 / 50 / 50 s); (2) clear-lists for the slow lias and tauto asserts;
   the entry refine's four inline side lias asserted first, each over its own facts; (3) the     cells by name in place of
   eassumption; the multi-goal closers one sentence per goal; (4) dq_liaI =          's A_isyncCloseA (46bf05c1) dq_lia
   over its exported divb_isyncI / mod0_isyncI (linear facts in place of Z.div_mod_to_equations; the old closer as the
   fallback); (5) isync_okA's Qed (4.7 s u after (1)-(4)) cut at three bullet scopes into Section lemmas: the Z_DATA_ERROR
   branch (isync_nfoundA), the reset's return (isync_retA) and its post (isync_postA). Each statement is the proof state
   at the cut as a       build printed it (tools of                       ,          ,           ), with the image
   numerals written back as AddrA names / (addr! (AddrA.<sym> + off)) and the ATOP bounds re-derived inside; the cut lines
   became `exact (<lemma> <names>)`. *)
(* A_isyncA: THE PROOF of A_isyncStmt.inflateSync_stmtA at zlib 1.4 (the HOOKED row InflateSync.V14.inflateSync_m),
   composed from the walked blocks: entry (A_isyncEntA, + 0x0 .. + 0x1f0, or Z_BUF_ERROR) -> drain (A_isyncDrainA,
   .. + 0x37c) -> search (A_isyncSearchA, .. + 0x49c, or Z_DATA_ERROR) -> found: FoundPre (A_isyncFoundA, .. + 0x4f4),
   the CALL of inflateReset (its strong contract A_irwStmt.inflateReset_stmtA_cur, a Section hypothesis, under
   ZcLiftA.zliftD_seqA), FoundTail (A_isyncFoundA, + 0x4f8 .. + 0x61c) -> exit (A_isyncExitA, the frame released, ret).
   The model cut is DP/Zi/ZiSync14P's and ZiSyncFinP's (      ); the memory side A_isyncKitA and A_isyncCloseA.
   pc-inflate's 1.3.1 text (          ), ported to 1.4 by        and mmap-port (          ).
   Section hypotheses: FrameOccA's class-0 stack_malloc (HSM0), the frame release (FREL), the flag law (FFA),
   __asan_memset (MSETF) and the reset's strong contract (IR). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateSync InflateIeq InflateInvW
  InflateCarDef InflateCarReq InflateCarrier.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Stdio.   (* to_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require EntryKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncEntA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncDrainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncSearchA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncFoundA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncExitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncCloseA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require ZiSyncLemP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zi Require ZiReset2Rep ZiResetU.   (* ir2p, conj_map2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_irStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcLiftA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ZLiftSplitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require ZiSync14P ZiSyncFinP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
Local Notation FKB0 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 0) F
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 0)).
Local Notation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
Local Notation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.
Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.

(**             speed edition (   ):          's dq_lia (A_isyncCloseA          l.89, a Local Ltac there), over that
    text's exported divb_isyncI / mod0_isyncI: each quotient by a positive numeral named once with its two bounds and each
    [v mod m = 0] turned into [v = m * q], so lia (and the kernel's check of its certificate) sees linear facts only;
    dq_liaF falls back to the old closer where that is not enough *)
Local Ltac dq_liaI :=
  repeat match goal with H : ?v mod ?m = 0 |- _ => apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isyncCloseA.mod0_isyncI v m eq_refl) in H end;
  repeat match goal with
         | H : context [?v / ?m] |- _ =>
             let q := fresh "q" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isyncCloseA.divb_isyncI v m eq_refl); set (q := v / m) in *; clearbody q
         | |- context [?v / ?m] =>
             let q := fresh "q" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isyncCloseA.divb_isyncI v m eq_refl); set (q := v / m) in *; clearbody q
         end;
  lia.
Local Ltac dq_liaF := first [dq_liaI| Z.div_mod_to_equations; lia].

(**             speed edition (   ):      's A_isyncKitA.fupdW_goA with each unchanged field's disjointness lia run over
    the state's base address B alone (every written cell is at a fixed offset of B, so the facts of the walk context are
    not needed; the kit's lias zify that whole context, about 2 s a field) *)
Local Ltac fupdW_goF B Cs :=
  repeat match goal with
  | |- True => exact I
  | |- _ /\ _ => split
  | |- _ \/ _ =>
      first [left; split; [reflexivity| cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]; clear - B;
                            repeat match goal with |- _ /\ _ => split | |- True => exact I end; lia]
            | right; Cs]
  end.

(** the z_stream's cells under agreement on its 112 bytes (A_ighA.zsrepA_keepI's) *)
Ltac rwkI AZ := eapply ZiRepLawsA.rw_cells_keepK; [eassumption|]; eapply ZiRepLawsA.agree_on_sub; [exact AZ| |];
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
Lemma zsrepA_keepI : forall mok za zf (m m' : mem) pv S z, ZRepA.zsrepA mok za zf m pv S z ->
  ZiRepLawsA.agree_on m m' pv (pv + 112) -> ZRepA.zsrepA mok za zf m' pv S z.
Proof.
  intros mok za zf m m' pv S z ZS AZ.
  destruct ZS as (Zst & Zza & Zzf & Zop & Zti & Zto & Zdt & Zad & (ma & MOK & Zmsg)
                  & (ni & ai & no & ao & rs & C1 & C2 & C3 & C4 & C5) & R1 & R2 & R3 & R4 & P0 & P8 & P256).
  split; [rwkI AZ|]. split; [rwkI AZ|]. split; [rwkI AZ|]. split; [rwkI AZ|]. split; [rwkI AZ|].
  split; [rwkI AZ|]. split; [rwkI AZ|]. split; [rwkI AZ|].
  split; [exists ma; split; [exact MOK| rwkI AZ]|].
  split; [exists ni, ai, no, ao, rs; split; [rwkI AZ| split; [rwkI AZ| split; [rwkI AZ| split; [rwkI AZ| rwkI AZ]]]]|].
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj P0 (conj P8 P256)))))).
Qed.

(** the twin's core scalars the call reads are the model's *)
Lemma seq_coreI : forall s s', InflateIeq.SEQ s s' ->
  is_mode s' = is_mode s /\ is_bits s' = is_bits s /\ is_hold s' = is_hold s /\ is_flags s' = is_flags s
  /\ is_wrap s' = is_wrap s /\ is_wbits s' = is_wbits s /\ is_window_blk s' = is_window_blk s.
Proof. intros s s' (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; congruence. Qed.

(** the drain's four cells as one update of the twin: pre_sync, in either mode (SYNC: the same values) *)
Lemma drain_twinI : forall s md hd bt hv, ZiRepA.isk_rangesA s -> is_bits s < 40 ->
  A_isyncDrainA.drain_postA (is_mode s) (is_bits s) (is_hold s) (is_have s) = (md, hd, bt, hv) ->
  ZiSyncLemP.pre_sync s = iset_have (iset_bits (iset_hold (iset_mode s md) hd) bt) hv
  /\ ZiRepA.isk_rangesA (iset_have (iset_bits (iset_hold (iset_mode s md) hd) bt) hv) /\ md = SYNC.
Proof.
  intros s md hd bt hv RG B40 E. unfold A_isyncDrainA.drain_postA in E.
  pose proof RG as RG0. unfold ZiRepA.isk_rangesA in RG0.
  assert (HB : 0 <= is_hold s /\ 0 <= is_bits s) by tauto. clear RG0.
  revert E. destruct (Z.eqb_spec (is_mode s) InflateState.SYNC) as [MS|MS]; intros E; cbv beta iota in E;
    injection E as <- <- <- <-.
  - assert (ES : iset_have (iset_bits (iset_hold (iset_mode s (is_mode s)) (is_hold s)) (is_bits s)) (is_have s) = s)
      by (destruct s; reflexivity).
    rewrite ES. split; [| split; [exact RG| exact MS]].
    unfold ZiSyncLemP.pre_sync. rewrite (proj2 (Z.eqb_eq _ _) MS). reflexivity.
  - rewrite ZiSyncLemP.pre_sync_drain by lia. split; [reflexivity|]. split; [| reflexivity].
    apply A_isyncKitA.isk_rangesA_drainI; [exact RG|].
    destruct (InflateSync.syncsearch 0 _) as [g n] eqn:Eg. cbn [fst].
    unfold InflateSync.syncsearch in Eg. pose proof (ZiSyncLemP.ss_loop_range _ _ _ _ _ Eg ltac:(lia)) as GR. lia.
Qed.

(** ISLayout has no read lemma for dmax (+28), the scalar list's seventh field (ZiResetU.is6_dmax's) *)
Lemma isl_dmaxI : forall (m : mem) S p s,
  ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S p s ->
  MemRel.cell Segs6a.s6a_segs m (S + 32) 4 (is_dmax s).
Proof.
  intros m S p s H. unfold ISLayout.isl_scalars, ISLayout.isl_layout, ISLayout.isl_vals in H.
  cbn [MemRel.fields] in H. destruct H as (_ & _ & _ & _ & _ & _ & C & _). exact C.
Qed.

(** a cell list from its head cell and its tail *)
Lemma rw_cells_consI : forall (m : mem) A A' c cs, rw_cells psegs m A [c] -> rw_cells psegs m A' cs ->
  A' = A + Z.of_nat (csize c) -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A A' c cs H1 H2 E. change (c :: cs) with ([c] ++ cs). apply Startup_kit.rw_cells_app. split; [exact H1|].
  cbn [cells_size Nat.add]. rewrite Nat.add_0_r. rewrite <- E. exact H2.
Qed.

Lemma rw_cells_headI : forall (m : mem) A c cs, rw_cells psegs m A (c :: cs) -> rw_cells psegs m A [c].
Proof. intros m A c cs H. change (c :: cs) with ([c] ++ cs) in H. apply Startup_kit.rw_cells_app in H. exact (proj1 H). Qed.
Lemma rw_cells_tailI : forall (m : mem) A c cs, rw_cells psegs m A (c :: cs) ->
  rw_cells psegs m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. change (c :: cs) with ([c] ++ cs) in H. apply Startup_kit.rw_cells_app in H.
  destruct H as [_ H]. cbn [cells_size Nat.add] in H. rewrite Nat.add_0_r in H. exact H.
Qed.
(** H : cells at A from c :: cs  ~>  H1 : the cell c at A, H : cs at A' (A' checked by ring) *)
Ltac peelI H H1 A' :=
  let T := fresh "T" in
  pose proof (rw_cells_tailI _ _ _ _ H) as T; apply rw_cells_headI in H; rename H into H1; rename T into H;
  lazymatch type of H with rw_cells _ _ ?a _ =>
    replace a with A' in H by (cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; ring) end.

(** the search's count stays a 32-bit count from any start (at 4 or more it returns at once) *)
Lemma ss_loop_rangeI : forall l g j G N, InflateSync.syncsearch_loop l g j = (G, N) -> 0 <= g < 2 ^ 32 -> 0 <= G < 2 ^ 32.
Proof.
  induction l as [|b l IH]; intros g j G N E Hg; cbn [InflateSync.syncsearch_loop] in E.
  - injection E as <- _. exact Hg.
  - revert E. destruct (Z.ltb_spec g 4) as [Lt|Ge]; intros E.
    + eapply IH; [exact E|]. destruct (b =? (if g <? 2 then 0 else 255)); [lia|]. destruct (negb (b =? 0)); lia.
    + injection E as <- _. exact Hg.
Qed.

(** a zero shadow across stores that miss it *)
Lemma shz0_carryI : forall (mE mX : mem) Wall P len, shz0 psegs mE P len -> munch Wall mE mX ->
  0 <= P -> P mod 8 = 0 -> 0 < len -> P + len <= 2 ^ 64 ->
  (forall a, P <= a < P + len -> outside Wall (shadow_of a)) -> shz0 psegs mX P len.
Proof.
  intros mE mX Wall P len H MU P0 P8 L0 PH OUT.
  apply (ZiRepLawsA.shz0_keepK mE mX P len P0 P8 L0 H). intros a Ha. apply MU.
  rewrite Mem.wa_unsigned by (apply ZiRepLawsA.shadow_of_range; lia). exact (OUT a Ha).
Qed.

Lemma evtF_flatI : forall RNG (Q : machine_state -> Prop) ms,
  evtF psegs RNG (evtF psegs RNG Q) ms -> evtF psegs RNG Q ms.
Proof. intros RNG Q ms H. eapply evtF_cut; [exact H| intros ms' HP; exact HP]. Qed.

(** a block's byte across the entry (fk_keep) and the later blocks (a munch it is outside of) *)
Lemma keep2I : forall LB0 (m mE mX : mem) Wall b x, FrameA.fk_keep LB0 m mE -> munch Wall mE mX ->
  In b LB0 -> ABase.ab_addr b <= x < ABase.ab_addr b + ABase.ab_size b -> 0 <= x < 2 ^ 64 -> outside Wall x ->
  mX (Mem.wa x) = m (Mem.wa x).
Proof.
  intros LB0 m mE mX Wall b x FK MU Hb Hx X0 HO. rewrite (MU (Mem.wa x)) by (rewrite Mem.wa_unsigned by lia; exact HO).
  apply (FK x X0). left. exists b. split; [exact Hb| exact Hx].
Qed.

(** the found exit's state (                   moved here from A_isyncKitA, unchanged: the kit no longer waits behind
    DP/Zi/ZiSyncLemP): its ranges, and the reset's placement facts (the window kept, wsize / whave / wnext cleared,
    wbits 0 only without a window) *)
Lemma isk_rangesA_syncI : forall s, ZiRepA.isk_rangesA s -> ZiRepA.isk_rangesA (ZiSyncLemP.sync_ok_st s).
Proof.
  intros s RG. pose proof RG as RG0. unfold ZiRepA.isk_rangesA in RG0.
  destruct RG0 as (_ & _ & RW & _ & _ & _ & _ & _ & RB & _).
  pose proof (ZiSyncLemP.wr_sync_range s RW) as WRR.
  assert (W15 : 0 <= ZiSyncLemP.w15 (is_wbits s) < 2^32) by (unfold ZiSyncLemP.w15; destruct (is_wbits s =? 0); lia).
  unfold ZiRepA.isk_rangesA in *. unfold ZiSyncLemP.sync_ok_st, ZiReset2Rep.ir2_post. ZiReset2Rep.ir2p.
  unfold HEAD, SYNC, TYPE. ZiResetU.conj_map2 RG.
Qed.

(** the frame's shadow as the entry stores it (negative byte literals), as the drain reads it (moved here from
    A_isyncKitA with the two lemmas around it, unchanged) *)
Lemma frame_shA_eqI : A_isyncDrainA.frame_shA
  = [Z_to_bv 8 (-15); Z_to_bv 8 (-15); Z_to_bv 8 (-15); Z_to_bv 8 (-15); Z_to_bv 8 4; Z_to_bv 8 (-13);
     Z_to_bv 8 (-13); Z_to_bv 8 (-13)].
Proof.
  unfold A_isyncDrainA.frame_shA. repeat (apply (f_equal2 (@cons _)); [apply bv_eq; reflexivity|]). reflexivity.
Qed.

Lemma frame_shA_ofI : forall (m : mem) A,
  rw_cells psegs m A [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
                      C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))] ->
  u8ro psegs m A A_isyncDrainA.frame_shA.
Proof.
  intros m A H. rewrite frame_shA_eqI. unfold u8ro. apply A_isyncDrainA.rw_cells_bytesI in H. exact H.
Qed.

Lemma isk_invA_syncI : forall s S W pv, ZiRepA.isk_invA s S W pv -> (W <> 0 -> is_wbits s <> 0) ->
  ZiRepA.isk_invA (ZiSyncLemP.sync_ok_st s) S W pv.
Proof.
  intros s S W pv (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & _) KW. unfold ZiRepA.isk_invA.
  unfold ZiSyncLemP.sync_ok_st, ZiReset2Rep.ir2_post. ZiReset2Rep.ir2p.
  split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|]. split; [exact I6|].
  split; [exact I7|].
  split; [intros WNZ; unfold ZiSyncLemP.w15; rewrite (proj2 (Z.eqb_neq _ _) (KW WNZ)); exact (I8 WNZ)|].
  split; [left; reflexivity|]. split; intros H; exfalso; apply H; reflexivity.
Qed.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section IsyncA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI.
  (** zlib 1.4: the found path CALLS inflateReset; its STRONG contract (      's A_irwStmt.inflateReset_stmtA_cur,
                                         ) is taken here *)
  Hypothesis IR : A_irwStmt.inflateReset_stmtA_cur AI RESV.

  (** an addressable range inside a heap block, from the heap at that memory (AI_block's shadow) *)
  Lemma shz_heapI : forall L RNG st LB0 (Mh : mem) p A n P len, AHEAPa L RNG st LB0 Mh ->
    In (ABase.mkABlock (ABase.ABHeap p) A n) LB0 -> A <= P -> P + len <= A + n -> 0 < len -> shz psegs Mh P len.
  Proof.
    intros L RNG st LB0 Mh p A n P len HM Hb B1 B2 Hl.
    pose proof (AMalloc_iface.AI_block AI L RNG st _ Mh p A n HM Hb) as (_ & (AB1 & AB2 & AB3 & AB4) & _ & _ & SB & _).
    pose proof (@ATOP_hi rc) as AHi.
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in AB1.
    apply (ShzHeapA.shz_of_ablock_any psegs Mh A n P len SB); [lia | lia | dq_liaF | lia | lia | lia].
  Qed.

  (** an addressable range inside a live block across the entry: a heap block's from the heap at Mh, a fake frame's
      shadow kept (fk_keep) *)
  Lemma shz_blkI : forall L RNG st (LBk : list ablock) (m Mh : mem) F P len b,
    AHEAPa L RNG st (FKB0 F :: LBk) Mh -> FrameA.fk_keep LBk m Mh -> In b LBk ->
    ABase.ab_addr b <= P -> P + len <= ABase.ab_addr b + ABase.ab_size b -> 0 < len -> 0 <= P -> P + len <= 2 ^ 47 ->
    shz psegs m P len -> shz psegs Mh P len.
  Proof.
    intros L RNG st LBk m Mh F P len [[p | c] A n] HM FK Hb B1 B2 Hl HP HPl H; cbn in B1, B2.
    - exact (shz_heapI L RNG st _ Mh p A n P len HM (or_intror Hb) B1 B2 Hl).
    - destruct H as (r & Hr & HB). exists r. split; [exact Hr|]. unfold u8ro in *.
      eapply (A_isyncEntA.bytes_keep_shE LBk m Mh P len); [exact HB| | exact HP| exact Hl| exact HPl| | exact FK].
      + unfold shz_bytes. rewrite length_app, repeat_length. cbn [length]. pose proof (nshz_pos P len HP Hl). lia.
      + intros x Hx. exists c, A, n. split; [exact Hb| lia].
  Qed.

  Lemma shz0_heapI : forall L RNG st LB0 (Mh : mem) p A n P len, AHEAPa L RNG st LB0 Mh ->
    In (ABase.mkABlock (ABase.ABHeap p) A n) LB0 -> A <= P -> P + len <= A + n -> 0 < len -> P mod 8 = 0 ->
    len mod 8 = 0 -> shz0 psegs Mh P len.
  Proof.
    intros L RNG st LB0 Mh p A n P len HM Hb B1 B2 Hl P8 L8.
    pose proof (AMalloc_iface.AI_block_bounds AI L RNG st _ Mh _ HM Hb) as (Bb1 & _ & _).
    cbn [ABase.ab_addr] in Bb1. unfold ABase.AIMG_HI in Bb1.
    apply (GlobShzA.shz0_of_shz8A Mh P len ltac:(lia) P8 L8 Hl). exact (shz_heapI L RNG st LB0 Mh p A n P len HM Hb B1 B2 Hl).
  Qed.


  (** a block the library map names lies in the library list *)
  Lemma bmapA_inI : forall bl (LBL : list ablk3) b blk, LibRepA.bmapA bl LBL b = Some blk -> In blk LBL.
  Proof.
    induction bl as [|[b' x] bl IH]; intros LBL b blk H; [destruct LBL; discriminate H|].
    destruct LBL as [|blk' LBL']; [discriminate H|]. cbn in H.
    destruct (b' =? b)%N; [injection H as <-; left; reflexivity| right; exact (IH _ _ _ H)].
  Qed.

  (** walk the machine first: an implMDA goal as an evtF goal whose continuation is that implMDA *)
  Local Ltac to_evtF :=
    match goal with |- implMDA ?RN ?c ?st ?Q ?ms0 =>
      apply (ZcLiftA.implMDA_evtF RN c st Q (fun ms' => implMDA RN c st Q ms') ms0); [| intros ms' Hms'; exact Hms'] end.

  (** a row's zliftD whose run calls no hook (an empty log, the tick unchanged): its answer at the D-state as it was *)
  Lemma zliftD_noHookA : forall {A} RNG (mm : zhooks zghost -> SM zghost A) (d : DS) a s Q ms,
    mm (hooksD req_fa G0) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) =
      Prog.MRet (a, mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ->
    evtF psegs RNG (Q (a, d) s RNG) ms ->
    implMDA RNG (zliftD (amallocD RESV) afreeD req_fa G0 mm d) s Q ms.
  Proof.
    intros A RNG mm d a s Q ms E H.
    apply (proj2 (ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0 mm d a _ RNG s Q ms E)).
    change (implMDA RNG (retD a (sd_alloc_n d (d_alloc_n d))) s Q ms).
    replace (sd_alloc_n d (d_alloc_n d)) with d by (destruct d; reflexivity).
    exact (ImplAKit.implMDA_ret RNG (a, d) s Q ms H).
  Qed.

  (** A_isyncStmt.inflateSync_stmtA AI RESV with the ISYNC-TIE premise (                   , option 1: it lands in
      A_isyncStmt as one set with s4's line, after s1's carrier package) *)

  (**                 (speed edition): a Qed cut of isync_okA; the statement is the proof state there (printed by
      a       build), its proof the original tactics *)
  Lemma isync_postA :
    forall (L : alayout),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (LB LBL : list ablk3),
    forall (FK : list ablock),
    forall (HA : Z -> option Z),
    forall (m : mem),
    forall (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo pv inp no ao : Z),
    forall (inb : list Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    let LB0 : list ablock := map to_ablock (LB ++ LBL) ++ FK in
    forall (HP : AHEAPa L RNG (psa_m s) LB0 m),
    forall (RSVOK : AMalloc_iface.aresv_ok L RESV),
    forall (HKCI : A_hookStmt.hook_ciA CI),
    forall (LBR : LibRepA.lbl_relA (d_blocks d) LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (MI : mem_inv psegs m),
    forall (RT : RtCellsA.rt_cellsA m),
    forall (SP : Z),
    forall (ST : stk psegs m lo SP),
    forall (LOA : ATOP + 4096 <= lo),
    forall (LOH : HIGHMEM_LO <= lo),
    forall (LOS : lo + (224 + 32 + (144 + 8192)) <= SP),
    forall (SPT : SP <= ABase.al_top L),
    forall (SP16 : SP mod 16 = 0),
    forall (SZ0 : stk_shz0 psegs m SP (224 + 32 + (144 + 8192))),
    forall (RA2 : bv_unsigned ra mod 2 = 0),
    forall (FRM0 : frm0 fc),
    forall (RSTK : rng RNG lo (ABase.al_top L - lo)),
    forall (RSTKS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo)),
    forall (RIMG : rng RNG AddrA.seg0_lo (AddrA.seg3_hi - AddrA.seg0_lo)),
    forall (RIMGS : rng RNG (shadow_of AddrA.seg0_lo) (shadow_of AddrA.seg3_hi - shadow_of AddrA.seg0_lo)),
    forall (UAR : uar_on psegs m),
    forall (SMF : FrameOccA.sm_free L LB0 0),
    forall (RFK : AFake_iface.afake_rng L RNG),
    forall (FKB : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
    forall (TRR : In [ABase.AFREE_PC; A_irStmt.A_IR_RA_ZF] (ABase.al_U L)),
    forall (RAF : bv_unsigned ra <> ABase.AFREE_PC),
    forall (RA4 : 4096 <= bv_unsigned ra),
    forall (SPT16 : SP + 16 < ABase.al_top L),
    forall (S0SP : SP < bv_unsigned s0 -> SP + 16 <= bv_unsigned s0),
    forall (UCH : exists CT : list Z, ABase.uchain m (ABase.al_top L) ABase.AFREE_PC SP (bv_unsigned s0) (ABase.UDEPTH - 1) CT /\ In ([ABase.AFREE_PC; A_isyncStmt.A_ISYNC_RA_ZF; bv_unsigned ra] ++ CT) (ABase.al_U L)),
    let Lm : BinNums.N -> option ablk3 := LibRepA.bmapA (d_blocks d) LBL in
    forall (SR : ZiRepA.srep_infA m Lm HA pv z ist),
    forall (CQ : InflateCarReq.CARq ist),
    forall (CW : InflateCarReq.CARw ist),
    forall (CKTIE : is_wrap ist = 0 -> is_flags ist = -1),
    forall (pq : aptrA),
    forall (aq nq : Z),
    forall (BQI : In (pq, aq, nq) LB),
    forall (BQ1 : aq <= pv),
    forall (BQ2 : pv + 112 <= aq + nq),
    forall (ZAP : forall x : Z * Z, In x (A_irwStmt.strm_ivlsIA Lm pv ist) -> x.1 >= bv_unsigned (wz SP) \/ x.2 <= lo),
    forall (ZFPV : A_irwStmt.slice_okIA RNG m pv 112),
    forall (ZFPB : forall (b : BinNums.N) (blk : ablk3), In b (LibRepA.inf_blksA ist) -> Lm b = Some blk -> A_irwStmt.slice_okIA RNG m (ab3_addr blk) (ab3_size blk)),
    forall (WC : InflateInvW.WCL ist),
    forall (BITS : is_bits ist < 40),
    forall (CUR : A_isyncStmt.zi_cursorsA m pv inp (zlength inb) no ao),
    forall (INB : bytes_at psegs m inp (to_bytes inb)),
    forall (INR : Forall (fun b : Z => 0 <= b < 256) inb),
    forall (INL : zlength inb < 2 ^ 32),
    forall (INAM : amem_rng inp (zlength inb)),
    forall (INS : inp + zlength inb <= lo \/ SP <= inp),
    forall (INSHZ : 0 < zlength inb -> shz psegs m inp (zlength inb) /\ A_isyncStmt.in_heap_listIA LB0 inp (zlength inb)),
    forall (INX : forall a : Z, inp <= a < inp + zlength inb -> ~ A_isyncStmt.isyncX Lm pv ist a),
    forall (RIN : 0 < zlength inb -> rng RNG inp (zlength inb) /\ rng RNG (shadow_of inp) (Z.of_nat (nshz inp (zlength inb)))),
    forall (TOP47 : ABase.al_top L <= 2 ^ 47),
    forall (AF1 : ABase.AIMG_HI <= ABase.al_fake L),
    forall (AF2 : ABase.al_fake L + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) <= ATOP),
    forall (s' : inflate_state),
    forall (SQR : ZiSeqR.SEQr ist s'),
    forall (S W h0 : Z),
    forall (SAt : ZiRepA.srep_infA_at_hz ZA0 ZF0 (ZRepA.hka_hdr ZRepA.HKA_FA) m Lm HA pv z s' S W h0),
    forall (SQ : InflateIeq.SEQ ist s'),
    forall (ZSR : ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m pv S z),
    forall (GZ : ZRepA.gzh_addrA HA (is_head s') h0),
    forall (SC : ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head s' h0)),
    forall (LN : MemRel.cells Segs6a.s6a_segs m (S + 168) 2 2 320 (arr_get (is_lens s'))),
    forall (WK : MemRel.cells Segs6a.s6a_segs m (S + 808) 2 2 288 (arr_get (is_work s'))),
    forall (CD : MemRel.cells Segs6a.s6a_segs m (S + 1384) 4 4 1444 (arr_get (is_codes s'))),
    forall (WN : W <> 0 -> MemRel.cells Segs6a.s6a_segs m W 1 1 (arr_len (is_window s')) (arr_get (is_window s'))),
    forall (RG : ZiRepA.isk_rangesA s'),
    forall (BL : ZiRepA.isk_blocksA (ZRepA.hka_hdr ZRepA.HKA_FA) Lm s' S W),
    forall (WRb : ZiRepA.isk_wrA m s' S W pv),
    forall (APt : ZiRepA.isk_apartA pv S W s'),
    forall (IV : ZiRepA.isk_invA s' S W pv),
    forall (SH : ZiRepA.isk_shA m s' S W pv),
    forall (S16 : S mod 16 = 0),
    forall (SI : AddrA.seg3_hi <= S),
    forall (SH47 : S + 7176 <= 2 ^ 47),
    forall (SM : amem_rng S 7176),
    forall (PVI : AddrA.seg3_hi <= pv),
    forall (PVM : amem_rng pv 112),
    forall (WEQ : W = 0 <-> is_window_blk s' = None),
    forall (WIV : W <> 0 -> 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ W mod 16 = 0 /\ AddrA.seg3_hi <= W /\ W + arr_len (is_window s') <= 2 ^ 47 /\ amem_rng W (arr_len (is_window s'))),
    forall (ZS56 : rw_cells psegs m (pv + 56) [C8 (wz S)]),
    forall (ZS64 : rw_cells psegs m (pv + 64) [C8 (wz ZA0)]),
    forall (ZS72 : rw_cells psegs m (pv + 72) [C8 (wz ZF0)]),
    forall (ZS16 : rw_cells psegs m (pv + 16) [C8 (wz (zs_total_in z))]),
    forall (ZS40 : rw_cells psegs m (pv + 40) [C8 (wz (zs_total_out z))]),
    forall (ZS96 : rw_cells psegs m (pv + 96) [C8 (wz (zs_adler z))]),
    forall (ZSMSG : exists ma : Z, ZiRepA.zmsg_infA (zs_msg z) ma /\ rw_cells psegs m (pv + 48) [C8 (wz ma)]),
    forall (ZR1 : 0 <= zs_total_in z < 2 ^ 64),
    forall (ZR2 : 0 <= zs_total_out z < 2 ^ 64),
    forall (ZR3 : 0 <= zs_adler z < 2 ^ 64),
    forall (ZR4 : - 2 ^ 31 <= zs_data_type z < 2 ^ 31),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
    forall (SZP : shz0 psegs m pv 112),
    forall (SZS : shz0 psegs m S 7176),
    forall (SZW : W <> 0 -> shz psegs m W (arr_len (is_window s'))),
    forall (WS : wr_at psegs m S 7176),
    forall (WW : W <> 0 -> wr_at psegs m W (arr_len (is_window s'))),
    forall (WZ : wr_at psegs m pv 112),
    forall (APS : pv + 112 <= S \/ S + 7176 <= pv),
    forall (APW : W <> 0 -> (pv + 112 <= W \/ W + arr_len (is_window s') <= pv) /\ (S + 7176 <= W \/ W + arr_len (is_window s') <= S)),
    forall (ESB : is_self_blk s' = is_self_blk ist),
    forall (EWB : is_window_blk s' = is_window_blk ist),
    forall (EHD : is_head s' = is_head ist),
    forall (FPS : forall a : Z, S <= a < S + 7176 -> LibRepA.fp_blksA Lm (LibRepA.inf_blksA ist) a),
    forall (FPW : W <> 0 -> forall a : Z, W <= a < W + arr_len (is_window s') -> LibRepA.fp_blksA Lm (LibRepA.inf_blksA ist) a),
    forall (pS : aptrA),
    forall (AS nS : Z),
    forall (LS : Lm (is_self_blk s') = Some (pS, AS, nS)),
    forall (ES : S = AS + 32),
    forall (ESZ : S + 7176 <= AS + nS),
    forall (GW : ZRepA.ogrant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) Lm (is_window_blk s') W (arr_len (is_window s'))),
    forall (HSB : In (pS, AS, nS) LBL),
    forall (BSI : In (to_ablock (pS, AS, nS)) LB0),
    forall (NBS : 1 <= nS <= ABase.AREQMAX),
    forall (ABKS : ABase.ablk AS (AS + nS)),
    forall (N0S : 0 <= nS),
    forall (ATPS : AS + nS <= ATOP),
    forall (A16S : AS mod 16 = 0),
    forall (R1S : rng RNG AS nS),
    forall (R2S : rng RNG (AsanEmbed.shad AS) (AsanEmbed.shlen (nS + 7))),
    forall (bp : ablock),
    forall (BPI : In bp LB0),
    forall (BP1 : ABase.ab_addr bp <= pv),
    forall (BP2 : pv + 112 <= ABase.ab_addr bp + ABase.ab_size bp),
    forall (PV47 : pv + 112 <= 2 ^ 47),
    forall (APV : pv >= SP \/ pv + 112 <= lo),
    forall (PVS : pv + 112 <= lo \/ SP <= pv),
    forall (PSHZ : shz psegs m pv 112),
    forall (AWIN : Callee6a.asan_win m pv 112),
    forall (RPV : rng RNG pv 112),
    forall (RPVW : CalleeF6a.win_shad_rng RNG pv 112),
    forall (RPV14 : rng RNG (shadow_of pv) 14),
    forall (WBLK : W <> 0 -> exists (pW : aptrA) (AW nW : Z), In {| ABase.ab_kind := ABase.ABHeap pW; ABase.ab_addr := AW; ABase.ab_size := nW |} LB0 /\ AW <= W /\ W + arr_len (is_window s') <= AW + nW),
    forall (RMD : 16180 <= is_mode s' <= 16211),
    forall (RBT : 0 <= is_bits s' < 2 ^ 32 /\ is_bits s' < 64),
    forall (RBH : 0 <= is_hold s' < 2 ^ is_bits s'),
    forall (RHV : 0 <= is_have s' < 2 ^ 32),
    forall (RWRF : - 2 ^ 31 <= is_wrap s' < 2 ^ 31 /\ - 2 ^ 31 <= is_flags s' < 2 ^ 31 /\ 0 <= is_wbits s' < 2 ^ 32),
    forall (ZSH : rw_cells psegs m (pv + 56) [C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)]),
    forall (C0 : MemRel.cell Segs6a.s6a_segs m S 8 pv),
    forall (C8m : MemRel.cell Segs6a.s6a_segs m (S + 8) 4 (is_mode s')),
    forall (C88 : MemRel.cell Segs6a.s6a_segs m (S + 104) 4 (is_bits s')),
    forall (SMD : rw_cells psegs m S [C8 (wz pv); C4 (wz (is_mode s'))]),
    forall (SBT : rw_cells psegs m (S + 104) [C4 (wz (is_bits s'))]),
    forall (CNI : rw_cells psegs m pv [C8 (wz inp)]),
    forall (CAI : rw_cells psegs m (pv + 8) [C4 (wz (zlength inb))]),
    forall (CNO : rw_cells psegs m (pv + 24) [C8 (wz no)]),
    forall (CAO : rw_cells psegs m (pv + 32) [C4 (wz ao)]),
    forall (NLT : 0 <= zlength inb),
    forall (BS1 : ABase.ab_addr (to_ablock (pS, AS, nS)) <= S),
    forall (BS2 : S + 7176 <= ABase.ab_addr (to_ablock (pS, AS, nS)) + ABase.ab_size (to_ablock (pS, AS, nS))),
    forall (EMD : is_mode s' = is_mode ist),
    forall (EBT : is_bits s' = is_bits ist),
    forall (EHL : is_hold s' = is_hold ist),
    forall (EFL : is_flags s' = is_flags ist),
    forall (EWR : is_wrap s' = is_wrap ist),
    forall (EWB' : is_wbits s' = is_wbits ist),
    forall (EWBK : is_window_blk s' = is_window_blk ist),
    forall (SPH : SP <= 2 ^ 47),
    forall (CKF : Inflate.inflateStateCheck ist = false),
    forall (PPV : forall x : Z, pv <= x < pv + 112 -> A_isyncStmt.isyncX Lm pv ist x),
    forall (PS : forall x : Z, S <= x < S + 7176 -> A_isyncStmt.isyncX Lm pv ist x),
    forall (RZA : 0 < ZA0 < 2 ^ 64),
    forall (RZF : 0 < ZF0 < 2 ^ 64),
    forall (RS7 : rng RNG S 7176),
    forall (RSS : rng RNG (shadow_of S) 897),
    forall (INSb : forall x : Z, S <= x < S + 7176 -> ABase.in_block LB0 x),
    forall (INPb : forall x : Z, pv <= x < pv + 112 -> ABase.in_block LB0 x),
    forall (LOS4 : lo + 4352 <= SP),
    forall (SZ04 : stk_shz0 psegs m SP 4352),
    forall (RIMG4 : rng RNG AddrA.seg0_lo (AddrA.seg3_hi - AddrA.seg0_lo)),
    forall (RS0 : 0 < S),
    forall (RSL : S + 7176 <= lo \/ SP <= S),
    forall (RLN : 0 <= zlength inb < 2 ^ 32),
    forall (RB64 : 0 <= is_bits s' < 64),
    forall (mE : mem),
    forall (SB F : Z),
    forall (J jk : list byte),
    forall (y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 : word),
    forall (POST : A_isyncEntA.isync_ent_postA AI L RNG (psa_m s) LB0 m mE SP lo SB F J jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11),
    forall (KC : zlength inb <> 0 \/ 8 <= is_bits s'),
    forall (SBc : SB = SP - 224 \/ SB = SP - 240),
    forall (SB32 : SB mod 32 = 0),
    forall (FP : 0 < F),
    forall (F64 : F mod 64 = 0),
    forall (ABK : AddrA.seg3_hi <= F /\ F + 64 <= (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KLOW - 4096)) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= F /\ F + 64 <= ATOP),
    forall (FIN1 : ABase.al_fake L <= F),
    forall (FIN2 : F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ),
    forall (HAE : AHEAPa L RNG (psa_m s) (FKB0 F :: LB0) mE),
    forall (MIE : mem_inv psegs mE),
    forall (RTE : RtCellsA.rt_cellsA mE),
    forall (STE : stk psegs mE lo (SP - 256)),
    forall (SZE : stk_shz0 psegs mE SB 4096),
    forall (GRE : forall x : word, m x <> None -> mE x <> None),
    forall (FKE : FrameA.fk_keep LB0 m mE),
    forall (AGE : MemRel.agree_out (FrameA.fake_out L ++ stk_out SB 4096 ++ [(SP - 256, 256)]) m mE),
    forall (FRC : rw_cells psegs mE F [C8 (wz 1102416563); C8 (wz AddrA.a_inflateSync_3); C8 (wz AddrA.f_inflateSync); CB 32 jk; C8 (wz (AFake_iface.fflag L 0 F))]),
    forall (SHC : rw_cells psegs mE ((Z.shiftr F 3) + 2147450880) [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]),
    forall (FRS : rw_cells psegs mE SB [CB 112 J; C8 (wz F)]),
    forall (CSV : rw_cells psegs mE (SP - 104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (PLC : A_isyncCloseA.placeA AI L LB0 F (AFake_iface.fflag L 0 F)),
    forall (BB : forall b : ablock, In b LB0 -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b) /\ 0 <= ABase.ab_size b /\ (ABase.ab_addr b + ABase.ab_size b <= F \/ F + 64 <= ABase.ab_addr b) /\ (AFake_iface.fflag L 0 F + 1 <= ABase.ab_addr b \/ ABase.ab_addr b + ABase.ab_size b <= AFake_iface.fflag L 0 F)),
    forall (FLB : AddrA.seg3_hi <= AFake_iface.fflag L 0 F /\ AFake_iface.fflag L 0 F + 1 <= (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KLOW - 4096)) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= AFake_iface.fflag L 0 F /\ AFake_iface.fflag L 0 F + 1 <= ATOP),
    forall (CF0 : rw_cells psegs mE F [C8 (wz 1102416563)]),
    forall (CF56 : rw_cells psegs mE (F + 56) [C8 (wz (AFake_iface.fflag L 0 F))]),
    forall (c0 c1 c2 c3 : byte),
    forall (CBUF : rw_cells psegs mE (F + 32) [C1 c0; C1 c1; C1 c2; C1 c3]),
    forall (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 : word),
    forall (SPL : rw_cells psegs mE SB [C8 j0; C8 j1; C8 j2; C8 j3; C8 j4; C8 j5; C8 j6; C8 j7; C8 j8; C8 j9; C8 j10; C8 j11; C8 j12; C8 j13; C8 (wz F)]),
    forall (SPR : rw_cells psegs mE (SB + 24) [C8 j3; C8 j4; C8 j5; C8 j6; C8 j7; C8 j8; C8 j9; C8 j10; C8 j11; C8 j12; C8 j13; C8 (wz F)]),
    forall (SP24 : rw_cells psegs mE (SB + 24) [C8 j3; C8 j4; C8 j5; C8 j6; C8 j7; C8 j8; C8 j9; C8 j10]),
    forall (SPR2 : rw_cells psegs mE (SB + 88) [C8 j11; C8 j12; C8 j13; C8 (wz F)]),
    forall (SP88 : rw_cells psegs mE (SB + 88) [C8 j11]),
    forall (C80 : MemRel.cell Segs6a.s6a_segs m (S + 96) 8 (is_hold s')),
    forall (C140 : MemRel.cell Segs6a.s6a_segs m (S + 156) 4 (is_have s')),
    forall (SHD : rw_cells psegs m (S + 96) [C8 (wz (is_hold s')); C4 (wz (is_bits s'))]),
    forall (SHV : rw_cells psegs m (S + 156) [C4 (wz (is_have s'))]),
    forall (SMD8 : rw_cells psegs m (S + 8) [C4 (wz (is_mode s'))]),
    forall (KE : forall (A : Z) (cs : list cell), rw_cells psegs m A cs -> (forall i : nat, (i < cells_size cs)%nat -> ABase.in_block LB0 (A + Z.of_nat i)) -> rw_cells psegs mE A cs),
    forall (CMD : rw_cells psegs mE (S + 8) [C4 (wz (is_mode s'))]),
    forall (CHB : rw_cells psegs mE (S + 96) [C8 (wz (is_hold s')); C4 (wz (is_bits s'))]),
    forall (CHV : rw_cells psegs mE (S + 156) [C4 (wz (is_have s'))]),
    forall (SZSE : shz0 psegs mE S 7176),
    forall (FSH : u8ro psegs mE (shadow_of F) A_isyncDrainA.frame_shA),
    forall (BkS : AddrA.seg3_hi <= AS /\ AS + nS <= (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KLOW - 4096)) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= AS /\ AS + nS <= ATOP),
    forall (BsS : 0 <= nS),
    forall (BFS : AS + nS <= F \/ F + 64 <= AS),
    forall (BflS : AFake_iface.fflag L 0 F + 1 <= AS \/ AS + nS <= AFake_iface.fflag L 0 F),
    forall (AMF : amem_rng F 64),
    forall (AMSB : amem_rng SB 120),
    forall (DSF : S + 7176 <= F \/ F + 64 <= S),
    forall (DSB : S + 7176 <= SB \/ SB + 120 <= S),
    forall (DPB : pv + 112 <= SB \/ SB + 120 <= pv),
    forall (RF64 : rng RNG F 64),
    forall (RFS : rng RNG ((Z.shiftr F 3) + 2147450880) 8),
    forall (RSB : rng RNG SB 120),
    forall (mD : mem),
    forall (y5' y6' y7' y13' y14' y15' y17' y20' y28' y29' y30' y31' : word),
    forall (MUD : munch [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] mE mD),
    forall (WMD : wmono psegs mE mD),
    forall (MID : mem_inv psegs mD),
    forall (md hd bt hv : Z),
    forall (EDP : A_isyncDrainA.drain_postA (is_mode s') (is_bits s') (is_hold s') (is_have s') = (md, hd, bt, hv)),
    forall (CMDd : rw_cells psegs mD (S + 8) [C4 (wz md)]),
    forall (CHBd : rw_cells psegs mD (S + 96) [C8 (wz hd); C4 (wz bt)]),
    forall (CHVd : rw_cells psegs mD (S + 156) [C4 (wz hv)]),
    forall (RHVd : 0 <= hv < 2 ^ 32),
    forall (KSD : forall a : Z, 0 <= a < 2 ^ 47 -> mD (wa (shadow_of a)) = mE (wa (shadow_of a))),
    forall (BkP : AddrA.seg3_hi <= ABase.ab_addr bp /\ ABase.ab_addr bp + ABase.ab_size bp <= (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KLOW - 4096)) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= ABase.ab_addr bp /\ ABase.ab_addr bp + ABase.ab_size bp <= ATOP),
    forall (BsP : 0 <= ABase.ab_size bp),
    forall (BFP : ABase.ab_addr bp + ABase.ab_size bp <= F \/ F + 64 <= ABase.ab_addr bp),
    forall (BflP : AFake_iface.fflag L 0 F + 1 <= ABase.ab_addr bp \/ ABase.ab_addr bp + ABase.ab_size bp <= AFake_iface.fflag L 0 F),
    forall (KDP : ZiRepLawsA.agree_on m mD pv (pv + 112)),
    forall (CNID : rw_cells psegs mD pv [C8 (wz inp)]),
    forall (CAID : rw_cells psegs mD (pv + 8) [C4 (wz (zlength inb))]),
    forall (CTID : rw_cells psegs mD (pv + 16) [C8 (wz (zs_total_in z))]),
    forall (SZSD : shz0 psegs mD S 7176),
    forall (SZPE : shz0 psegs mE pv 112),
    forall (SZPD : shz0 psegs mD pv 112),
    forall (LEN : Z.of_nat (length (to_bytes inb)) = zlength inb),
    forall (INAM' : 0 <= inp /\ inp + zlength inb <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= inp /\ inp + zlength inb <= 2 ^ 47),
    forall (INBD : bytes_at psegs mD inp (to_bytes inb)),
    forall (INSD : 0 < zlength inb -> shz psegs mD inp (zlength inb)),
    forall (RPV24 : rng RNG pv 24),
    forall (RPVS3 : rng RNG (shadow_of pv) 3),
    forall (SP88D : rw_cells psegs mD (SB + 88) [C8 j11]),
    forall (mS : mem),
    forall (N : Z),
    forall (y5'' y6'' y7'' y12'' y13'' y14'' y15'' y16'' y17'' y28'' y29'' y30'' y31'' : word),
    forall (MUS : munch [(S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96)] mD mS),
    forall (WMS : wmono psegs mD mS),
    forall (MIS : mem_inv psegs mS),
    forall (ESS : InflateSync.syncsearch_loop inb hv 0 = (4, N)),
    forall (RNN : 0 <= N <= zlength inb),
    forall (CHVs : rw_cells psegs mS (S + 156) [C4 (wz 4)]),
    forall (CNIs : rw_cells psegs mS pv [C8 (wz (inp + N))]),
    forall (CAIs : rw_cells psegs mS (pv + 8) [C4 (wz (zlength inb - N))]),
    forall (CTIs : rw_cells psegs mS (pv + 16) [C8 (wz (zs_total_in z + N))]),
    forall (CSBs : rw_cells psegs mS (SB + 88) [C8 (wz S)]),
    forall (EPS : ZiSyncLemP.pre_sync s' = iset_have (iset_bits (iset_hold (iset_mode s' md) hd) bt) hv),
    forall (RG1 : ZiRepA.isk_rangesA (iset_have (iset_bits (iset_hold (iset_mode s' md) hd) bt) hv)),
    forall (EMDd : md = SYNC),
    forall (MUDS : munch [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160); (S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96)] mE mS),
    forall (WMDS : wmono psegs mE mS),
    forall (NR32 : 0 <= N < 2 ^ 32),
    forall (HAS : AHEAPa L RNG (psa_m s) (FKB0 F :: LB0) mS),
    forall (TRS : forall (A : Z) (cs : list cell), rw_cells psegs mE A cs -> disjoint_from [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160); (S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96)] A (Z.of_nat (cells_size cs)) -> rw_cells psegs mS A cs),
    forall (SP24s : rw_cells psegs mS (SB + 24) [C8 j3; C8 j4; C8 j5; C8 j6; C8 j7; C8 j8; C8 j9; C8 j10]),
    forall (Cfl : MemRel.cell Segs6a.s6a_segs m (S + 28) 4 (is_flags s')),
    forall (CFLm : rw_cells psegs m (S + 28) [C4 (wz (is_flags s'))]),
    forall (KPF : forall a b : Z, pv + 24 <= a -> b <= pv + 112 -> ZiRepLawsA.agree_on m mS a b),
    forall (KSF : forall a b : Z, S + 12 <= a -> b <= S + 96 -> ZiRepLawsA.agree_on m mS a b),
    forall (CFLs : rw_cells psegs mS (S + 28) [C4 (wz (is_flags s'))]),
    forall (CTOs : rw_cells psegs mS (pv + 40) [C8 (wz (zs_total_out z))]),
    forall (KSS0 : forall a : Z, 0 <= a < 2 ^ 47 -> mS (wa (shadow_of a)) = mD (wa (shadow_of a))),
    forall (SZSs : shz0 psegs mS S 7176),
    forall (SZPs : shz0 psegs mS pv 112),
    forall (RFL : - 2 ^ 31 <= is_flags s' < 2 ^ 31),
    forall (mF : mem),
    forall (y11F y13F : word),
    forall (MUF : munch [(SB + 24, SB + 88)] mS mF),
    forall (WMF : wmono psegs mS mF),
    forall (MIF : mem_inv psegs mF),
    forall (CSPF : rw_cells psegs mF (SB + 24) (A_isyncFoundA.found_spillsA S pv F (is_flags s') (zs_total_out z))),
    forall (CS88F : rw_cells psegs mF (SB + 88) [C8 (wz S)]),
    forall (NBUF : (zlength inb =? 0) && (is_bits ist <? 8) = false),
    forall (ESS4 : InflateSync.syncsearch_loop inb (is_have (ZiSyncLemP.pre_sync s')) 0 = (4, N)),
    forall (ESm : InflateSync.syncsearch (is_have (ZiSyncLemP.pre_sync ist)) inb = (4, N)),
    forall (EFk : is_flags (ZiSyncLemP.pre_sync ist) = is_flags ist),
    forall (EWRk : is_wrap (ZiSyncLemP.pre_sync ist) = is_wrap ist),
    forall (ECk : is_check (ZiSyncLemP.pre_sync ist) = is_check ist),
    forall (EWbk : is_wbits (ZiSyncLemP.pre_sync ist) = is_wbits ist),
    forall (ESk : is_self_blk (ZiSyncLemP.pre_sync ist) = is_self_blk ist),
    forall (EWk : is_window_blk (ZiSyncLemP.pre_sync ist) = is_window_blk ist),
    forall (CK2 : Inflate.inflateStateCheck (ZiSyncFinP.sync14_s ist 4) = false),
    forall (WN2 : is_wbits (ZiSyncFinP.sync14_s ist 4) = 0 -> is_window_blk (ZiSyncFinP.sync14_s ist 4) = None),
    forall (s3m : inflate_state),
    forall (z3 : zstrm),
    forall (g3 : zghost),
    forall (ER : InflateSync.inflateResetH_m (hooksD req_fa G0) (ZiSyncFinP.sync14_s ist 4) (ZiSyncFinP.sync14_z z N) {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (s3m, z3, Z_OK, g3)),
    forall (EGS : zg_sched32 g3 = zg_sched32 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}),
    forall (EGC : zg_cfg g3 = zg_cfg {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}),
    forall (WN3 : is_wbits s3m = 0 -> is_window_blk s3m = None),
    forall (EG3 : g3 = {| zg_tick := zg_tick g3; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := zg_log g3 |}),
    forall (EH : InflateSync.V14.inflateSync_m ivar_16 (hooksD req_fa G0) ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |} {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (ZiSyncFinP.sync14_fin (is_flags (ZiSyncLemP.pre_sync ist)) s3m, {| zr_consumed := N; zr_output := []; zr_strm := ZiSyncFinP.sync14_zfin (ZiSyncFinP.sync14_z z N) z3; zr_rc := Z_OK |}, g3)),
    forall (d1 : DS),
    forall (ps1 : PStateA),
    forall (RNG1 : footprint),
    forall (FPK1 : AFpZone.fpk L RNG RNG1),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    forall (FR1 : bvmap 5 word),
    forall (fc1 : bv 32),
    forall (m1 : mem),
    forall (FRM1 : frm0 fc1),
    forall (ED1 : d1 = sd_blocks d (LibRepA.bremsA (A_irwStmt.ir2_frA (ZiSyncFinP.sync14_s ist 4) s3m) (d_blocks d))),
    let LBh1 : list ablock := map to_ablock (LB ++ LibRepA.lremsA (A_irwStmt.ir2_frA (ZiSyncFinP.sync14_s ist 4) s3m) (d_blocks d) LBL) ++ FK ++ [FKB0 F] in
    forall (HA1 : AHEAPa L RNG1 (psa_m ps1) LBh1 m1),
    forall (PSO1 : psa_so ps1 = psa_so s),
    forall (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d1),
    forall (MI1 : mem_inv psegs m1),
    forall (RT1 : RtCellsA.rt_cellsA m1),
    forall (ST1 : stk psegs m1 lo (bv_unsigned (wz SB))),
    forall (SZ1 : stk_shz0 psegs m1 (bv_unsigned (wz SB)) A_irwStmt.IR_STACK_A),
    forall (FRK1 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LibRepA.lremsA (A_irwStmt.ir2_frA (ZiSyncFinP.sync14_s ist 4) s3m) (d_blocks d) LBL) ++ FK ++ [FKB0 F]) (bv_unsigned (wz SB)) a -> ~ (LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA (ZiSyncFinP.sync14_s ist 4)) a) -> m1 (wa a) = mF (wa a) /\ (wview psegs mF (wa a) <> None -> wview psegs m1 (wa a) <> None)),
    forall (RC1 : - 2 ^ 31 <= Z_OK < 2 ^ 31),
    forall (PRM1 : Permutation (LibRepA.inf_blksA (ZiSyncFinP.sync14_s ist 4)) (A_irwStmt.ir2_frA (ZiSyncFinP.sync14_s ist 4) s3m ++ LibRepA.inf_blksA s3m)),
    forall (st3 : inflate_state),
    forall (W3 h3 : Z),
    forall (SQ3 : ZiSeqR.SEQr s3m st3),
    forall (SAt3 : ZiRepA.srep_infA_at_hz ZA0 ZF0 (ZRepA.hka_hdr ZRepA.HKA_FA) m1 (LibRepA.bmapA (d_blocks d1) (LibRepA.lremsA (A_irwStmt.ir2_frA (ZiSyncFinP.sync14_s ist 4) s3m) (d_blocks d) LBL)) HA pv z3 st3 S W3 h3),
    forall (ECH3 : is_check st3 = is_check (iset_have (ZiSyncLemP.pre_sync s') 4)),
    forall (CAR1 : InflateCarDef.CAR (ZiSyncFinP.sync14_s ist 4) -> InflateCarDef.CAR s3m),
    forall (CQ1 : InflateCarReq.CARq s3m),
    forall (CUK1 : forall x : Z, pv <= x < pv + 16 \/ pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 64 -> m1 (wa x) = mF (wa x)),
    forall (MUEF : munch [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160); (S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96); (SB + 24, SB + 88)] mE mF),
    forall (WMEF : wmono psegs mE mF),
    forall (WMTF : wmono psegs m mF),
    forall (SM' : 0 <= S /\ S + 7176 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= S /\ S + 7176 <= 2 ^ 47),
    forall (PVM' : 0 <= pv /\ pv + 112 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= pv /\ pv + 112 <= 2 ^ 47),
    forall (AF2' : ABase.al_fake L + AFake_iface.FAKESZ <= ATOP),
    forall (ZSRr : ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m1 pv S z3),
    forall (GZr : ZRepA.gzh_addrA HA (is_head st3) h3),
    forall (SCr : ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m1 S {| ISLayout.q_strm := pv; ISLayout.q_window := W3 |} (iset_head st3 h3)),
    forall (LNr : MemRel.cells Segs6a.s6a_segs m1 (S + 168) 2 2 320 (arr_get (is_lens st3))),
    forall (WKr : MemRel.cells Segs6a.s6a_segs m1 (S + 808) 2 2 288 (arr_get (is_work st3))),
    forall (CDr : MemRel.cells Segs6a.s6a_segs m1 (S + 1384) 4 4 1444 (arr_get (is_codes st3))),
    forall (WNr : W3 <> 0 -> MemRel.cells Segs6a.s6a_segs m1 W3 1 1 (arr_len (is_window st3)) (arr_get (is_window st3))),
    forall (RGr : ZiRepA.isk_rangesA st3),
    forall (BLr : ZiRepA.isk_blocksA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (d_blocks d1) (LibRepA.lremsA (A_irwStmt.ir2_frA (ZiSyncFinP.sync14_s ist 4) s3m) (d_blocks d) LBL)) st3 S W3),
    forall (WRr : ZiRepA.isk_wrA m1 st3 S W3 pv),
    forall (APr : ZiRepA.isk_apartA pv S W3 st3),
    forall (IVr : ZiRepA.isk_invA st3 S W3 pv),
    forall (SHr : ZiRepA.isk_shA m1 st3 S W3 pv),
    forall (S16r : S mod 16 = 0),
    forall (SIr : AddrA.seg3_hi <= S),
    forall (SH47r : S + ZiRepA.IS_SIZE_A <= 2 ^ 47),
    forall (SMr : amem_rng S ZiRepA.IS_SIZE_A),
    forall (PVIr : AddrA.seg3_hi <= pv),
    forall (PVMr : amem_rng pv 112),
    forall (WEQr : W3 = 0 <-> is_window_blk st3 = None),
    forall (WIVr : W3 <> 0 -> 0 <= is_wbits st3 <= 23 /\ arr_len (is_window st3) = 2 ^ is_wbits st3 /\ W3 mod 16 = 0 /\ AddrA.seg3_hi <= W3 /\ W3 + arr_len (is_window st3) <= 2 ^ 47 /\ amem_rng W3 (arr_len (is_window st3))),
    forall (ZS56r : rw_cells psegs m1 (pv + 56) [C8 (wz S)]),
    forall (ZS64r : rw_cells psegs m1 (pv + 64) [C8 (wz ZA0)]),
    forall (ZS72r : rw_cells psegs m1 (pv + 72) [C8 (wz ZF0)]),
    forall (ZS16r : rw_cells psegs m1 (pv + 16) [C8 (wz (zs_total_in z3))]),
    forall (ZS40r : rw_cells psegs m1 (pv + 40) [C8 (wz (zs_total_out z3))]),
    forall (ZS96r : rw_cells psegs m1 (pv + 96) [C8 (wz (zs_adler z3))]),
    forall (ZSMSGr : exists ma : Z, ZiRepA.zmsg_infA (zs_msg z3) ma /\ rw_cells psegs m1 (pv + 48) [C8 (wz ma)]),
    forall (ZR1r : 0 <= zs_total_in z3 < 2 ^ 64),
    forall (ZR2r : 0 <= zs_total_out z3 < 2 ^ 64),
    forall (ZR3r : 0 <= zs_adler z3 < 2 ^ 64),
    forall (ZR4r : - 2 ^ 31 <= zs_data_type z3 < 2 ^ 31),
    forall (PV0r : 0 < pv),
    forall (PV8r : pv mod 8 = 0),
    forall (PVHr : pv + 2 ^ 8 <= 2 ^ 64),
    forall (SZPr : shz0 psegs m1 pv 112),
    forall (SZSr : shz0 psegs m1 S 7176),
    forall (SZWr : W3 <> 0 -> shz psegs m1 W3 (arr_len (is_window st3))),
    forall (WSr : wr_at psegs m1 S 7176),
    forall (WWr : W3 <> 0 -> wr_at psegs m1 W3 (arr_len (is_window st3))),
    forall (WZr : wr_at psegs m1 pv 112),
    forall (SQ3s : InflateIeq.SEQ s3m st3),
    forall (EMDr : is_mode st3 = is_mode s3m),
    forall (EBTr : is_bits st3 = is_bits s3m),
    forall (EHDr : is_hold st3 = is_hold s3m),
    forall (EFLr : is_flags st3 = is_flags s3m),
    forall (EWRr : is_wrap st3 = is_wrap s3m),
    forall (EWBr : is_wbits st3 = is_wbits s3m),
    forall (EWKr : is_window_blk st3 = is_window_blk s3m),
    forall (RWr0 : - 2 ^ 31 <= is_wrap st3 < 2 ^ 31),
    forall (RWB0 : 0 <= is_wbits st3 < 2 ^ 32),
    forall (RWRr : - 2 ^ 31 <= is_wrap st3 < 2 ^ 31 /\ 0 <= is_wbits st3 < 2 ^ 32),
    forall (pS3 : aptrA),
    forall (AS3 nS3 : Z),
    forall (LSr : LibRepA.bmapA (d_blocks d1) (LibRepA.lremsA (A_irwStmt.ir2_frA (ZiSyncFinP.sync14_s ist 4) s3m) (d_blocks d) LBL) (is_self_blk st3) = Some (pS3, AS3, nS3)),
    forall (ESr : S = AS3 + 32),
    forall (ESZr : S + 7176 <= AS3 + nS3),
    forall (GWr : ZRepA.ogrant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (d_blocks d1) (LibRepA.lremsA (A_irwStmt.ir2_frA (ZiSyncFinP.sync14_s ist 4) s3m) (d_blocks d) LBL)) (is_window_blk st3) W3 (arr_len (is_window st3))),
    forall (BSIr : In (to_ablock (pS3, AS3, nS3)) LBh1),
    forall (ABKSr : ABase.ablk AS3 (AS3 + nS3)),
    forall (N0Sr : 0 <= nS3),
    forall (ATPSr : AS3 + nS3 <= ATOP),
    forall (A16Sr : AS3 mod 16 = 0),
    forall (R1Sr : rng RNG1 AS3 nS3),
    forall (R2Sr : rng RNG1 (AsanEmbed.shad AS3) (AsanEmbed.shlen (nS3 + 7))),
    forall (RS7r : rng RNG1 S 7176),
    forall (RSSr : rng RNG1 (shadow_of S) 897),
    forall (BPIr : In (to_ablock (pq, aq, nq)) LBh1),
    forall (ABKPr : ABase.ablk aq (aq + nq)),
    forall (N0Pr : 0 <= nq),
    forall (ATPPr : aq + nq <= ATOP),
    forall (A16Pr : aq mod 16 = 0),
    forall (R1Pr : rng RNG1 aq nq),
    forall (R2Pr : rng RNG1 (AsanEmbed.shad aq) (AsanEmbed.shlen (nq + 7))),
    forall (RPVr : rng RNG1 pv 112),
    forall (RPV14r : rng RNG1 (shadow_of pv) 14),
    forall (RSBr : rng RNG1 SB 120),
    forall (NXS : forall a : Z, lo <= a < SP -> ~ A_isyncStmt.isyncX Lm pv ist a),
    forall (EIB : LibRepA.inf_blksA (ZiSyncFinP.sync14_s ist 4) = LibRepA.inf_blksA ist),
    forall (KST : forall a : Z, SB <= a < SP -> m1 (wa a) = mF (wa a)),
    forall (CSP1 : rw_cells psegs m1 (SB + 24) (A_isyncFoundA.found_spillsA S pv F (is_flags s') (zs_total_out z))),
    forall (CS881 : rw_cells psegs m1 (SB + 88) [C8 (wz S)]),
    forall (CMDr : MemRel.cell Segs6a.s6a_segs m1 (S + 8) 4 (is_mode st3)),
    forall (CWRr : MemRel.cell Segs6a.s6a_segs m1 (S + 16) 4 (is_wrap st3)),
    forall (CFLr : MemRel.cell Segs6a.s6a_segs m1 (S + 28) 4 (is_flags st3)),
    forall (CWBr : MemRel.cell Segs6a.s6a_segs m1 (S + 68) 4 (is_wbits st3)),
    forall (CWNr : MemRel.cell Segs6a.s6a_segs m1 (S + 88) 8 W3),
    forall (W3R : 0 <= W3 < 2 ^ 64),
    forall (WZ3 : is_wbits st3 = 0 -> W3 = 0),
    forall (mT : mem),
    forall (u1 u5 u6 u7 u12 u13 u14 u15 u16 u17 u20 u21 u22 u23 u28 u29 u30 u31 : word),
    forall (MUTt : munch [(pv + 16, pv + 24); (pv + 40, pv + 48); (S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32); (S + 68, S + 72)] m1 mT),
    forall (WMTt : wmono psegs m1 mT),
    forall (MITt : mem_inv psegs mT),
    forall (CTIT : rw_cells psegs mT (pv + 16) [C8 (wz ((zs_total_in z + N) mod 2 ^ 64))]),
    forall (CTOT : rw_cells psegs mT (pv + 40) [C8 (wz (zs_total_out z))]),
    forall (CMDT : rw_cells psegs mT (S + 8) [C4 (wz 16191)]),
    forall (CWRT : rw_cells psegs mT (S + 16) [C4 (wz (A_isyncFoundA.wr_syncA (is_flags s') (is_wrap st3)))]),
    forall (CFLT : rw_cells psegs mT (S + 28) [C4 (wz (is_flags s'))]),
    forall (CWBT : rw_cells psegs mT (S + 68) [C4 (wz (if is_wbits st3 =? 0 then 15 else is_wbits st3))]),
    forall (KF1 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI LBh1 SB a -> ~ A_isyncStmt.isyncX Lm pv ist a -> m1 (wa a) = mF (wa a)),
    forall (NXF : forall a : Z, F <= a < F + 64 \/ SHB <= a < HIGHMEM_LO -> ~ A_isyncStmt.isyncX Lm pv ist a),
    forall (KFF : forall x : Z, F <= x < F + 64 -> m1 (wa x) = mF (wa x)),
    forall (KFS : forall x : Z, (Z.shiftr F 3) + 2147450880 <= x < (Z.shiftr F 3) + 2147450880 + 8 -> m1 (wa x) = mF (wa x)),
    forall (WMEF' : wmono psegs mE mF),
    forall (TRF : forall (A : Z) (cs : list cell), rw_cells psegs mE A cs -> disjoint_from [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160); (S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96); (SB + 24, SB + 88)] A (Z.of_nat (cells_size cs)) -> (forall x : Z, A <= x < A + Z.of_nat (cells_size cs) -> m1 (wa x) = mF (wa x)) -> disjoint_from [(pv + 16, pv + 24); (pv + 40, pv + 48); (S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32); (S + 68, S + 72)] A (Z.of_nat (cells_size cs)) -> rw_cells psegs mT A cs),
    forall (BFS' : AS + nS <= F \/ F + 64 <= AS),
    forall (BFP' : ABase.ab_addr bp + ABase.ab_size bp <= F \/ F + 64 <= ABase.ab_addr bp),
    forall (CF0t : rw_cells psegs mT F [C8 (wz 1102416563)]),
    forall (CF56t : rw_cells psegs mT (F + 56) [C8 (wz (AFake_iface.fflag L 0 F))]),
    forall (SHCt : rw_cells psegs mT ((Z.shiftr F 3) + 2147450880) [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]),
    forall (CSVt : rw_cells psegs mT (SP - 104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (RF64r : rng RNG1 F 64),
    forall (RFSr : rng RNG1 ((Z.shiftr F 3) + 2147450880) 8),
    forall (RSAr : rng RNG1 (SP - 224) 224),
    let LB1 : list ablock := map to_ablock (LB ++ LibRepA.lremsA (A_irwStmt.ir2_frA (ZiSyncFinP.sync14_s ist 4) s3m) (d_blocks d) LBL) ++ FK in
    forall (HA1' : AHEAPa L RNG1 (psa_m ps1) (FKB0 F :: LB1) m1),
    forall (HAT : AHEAPa L RNG1 (psa_m ps1) (FKB0 F :: LB1) mT),
    forall (mX : mem),
    forall (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    forall (HAX : AHEAPa L RNG1 (psa_m ps1) LB1 mX),
    forall (MIX : mem_inv psegs mX),
    forall (WMX : wmono psegs mT mX),
    forall (MUX : munch [(F, F + 8); ((Z.shiftr F 3) + 2147450880, (Z.shiftr F 3) + 2147450880 + 8); (AFake_iface.fflag L 0 F, AFake_iface.fflag L 0 F + 1)] mT mX),
    A_isyncStmt.isync_postA AI ra (wz SP) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp no ao inb z ist m (ZiSyncFinP.sync14_fin (is_flags (ZiSyncLemP.pre_sync ist)) s3m, {| zr_consumed := N; zr_output := []; zr_strm := ZiSyncFinP.sync14_zfin (ZiSyncFinP.sync14_z z N) z3; zr_rc := Z_OK |}, d1) ps1 RNG1 (MS (mkR ra (wz SP) gp (wz RATP_A) x5 x6 x7 s0 s1 (wz 0) x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31) FR1 (ret_pc ra) fc1 None mX (seg_rom psegs)).
  Proof.
    intros L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv inp no ao inb z ist LB0 HP RSVOK HKCI LBR AEF SCH AN0 AN1 CFG IDS MI RT SP ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 RSTK RSTKS RIMG RIMGS UAR SMF RFK FKB TRR RAF RA4 SPT16 S0SP UCH Lm SR CQ CW CKTIE pq aq nq BQI BQ1 BQ2 ZAP ZFPV ZFPB WC BITS CUR INB INR INL INAM INS INSHZ INX RIN TOP47 AF1 AF2 s' SQR S W h0 SAt SQ ZSR GZ SC LN WK CD WN RG BL WRb APt IV SH S16 SI SH47 SM PVI PVM WEQ WIV ZS56 ZS64 ZS72 ZS16 ZS40 ZS96 ZSMSG ZR1 ZR2 ZR3 ZR4 PV0 PV8 PVH SZP SZS SZW WS WW WZ APS APW ESB EWB EHD FPS FPW pS AS nS LS ES ESZ GW HSB BSI NBS ABKS N0S ATPS A16S R1S R2S bp BPI BP1 BP2 PV47 APV PVS PSHZ AWIN RPV RPVW RPV14 WBLK RMD RBT RBH RHV RWRF ZSH C0 C8m C88 SMD SBT CNI CAI CNO CAO NLT BS1 BS2 EMD EBT EHL EFL EWR EWB' EWBK SPH CKF PPV PS RZA RZF RS7 RSS INSb INPb LOS4 SZ04 RIMG4 RS0 RSL RLN RB64 mE SB F J jk y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 POST KC SBc SB32 FP F64 ABK FIN1 FIN2 HAE MIE RTE STE SZE GRE FKE AGE FRC SHC FRS CSV PLC BB FLB CF0 CF56 c0 c1 c2 c3 CBUF j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 SPL SPR SP24 SPR2 SP88 C80 C140 SHD SHV SMD8 KE CMD CHB CHV SZSE FSH BkS BsS BFS BflS AMF AMSB DSF DSB DPB RF64 RFS RSB mD y5' y6' y7' y13' y14' y15' y17' y20' y28' y29' y30' y31' MUD WMD MID md hd bt hv EDP CMDd CHBd CHVd RHVd KSD BkP BsP BFP BflP KDP CNID CAID CTID SZSD SZPE SZPD LEN INAM' INBD INSD RPV24 RPVS3 SP88D mS N y5'' y6'' y7'' y12'' y13'' y14'' y15'' y16'' y17'' y28'' y29'' y30'' y31'' MUS WMS MIS ESS RNN CHVs CNIs CAIs CTIs CSBs EPS RG1 EMDd MUDS WMDS NR32 HAS TRS SP24s Cfl CFLm KPF KSF CFLs CTOs KSS0 SZSs SZPs RFL mF y11F y13F MUF WMF MIF CSPF CS88F NBUF ESS4 ESm EFk EWRk ECk EWbk ESk EWk CK2 WN2 s3m z3 g3 ER EGS EGC WN3 EG3 EH d1 ps1 RNG1 FPK1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR1 fc1 m1 FRM1 ED1 LBh1 HA1 PSO1 AEF1 MI1 RT1 ST1 SZ1 FRK1 RC1 PRM1 st3 W3 h3 SQ3 SAt3 ECH3 CAR1 CQ1 CUK1 MUEF WMEF WMTF SM' PVM' AF2' ZSRr GZr SCr LNr WKr CDr WNr RGr BLr WRr APr IVr SHr S16r SIr SH47r SMr PVIr PVMr WEQr WIVr ZS56r ZS64r ZS72r ZS16r ZS40r ZS96r ZSMSGr ZR1r ZR2r ZR3r ZR4r PV0r PV8r PVHr SZPr SZSr SZWr WSr WWr WZr SQ3s EMDr EBTr EHDr EFLr EWRr EWBr EWKr RWr0 RWB0 RWRr pS3 AS3 nS3 LSr ESr ESZr GWr BSIr ABKSr N0Sr ATPSr A16Sr R1Sr R2Sr RS7r RSSr BPIr ABKPr N0Pr ATPPr A16Pr R1Pr R2Pr RPVr RPV14r RSBr NXS EIB KST CSP1 CS881 CMDr CWRr CFLr CWBr CWNr W3R WZ3 mT u1 u5 u6 u7 u12 u13 u14 u15 u16 u17 u20 u21 u22 u23 u28 u29 u30 u31 MUTt WMTt MITt CTIT CTOT CMDT CWRT CFLT CWBT KF1 NXF KFF KFS WMEF' TRF BFS' BFP' CF0t CF56t SHCt CSVt RF64r RFSr RSAr LB1 HA1' HAT mX x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 HAX MIX WMX MUX.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
          assert (EFR : A_irwStmt.ir2_frA ist (ZiSyncFinP.sync14_fin (is_flags (ZiSyncLemP.pre_sync ist)) s3m)
                        = A_irwStmt.ir2_frA (ZiSyncFinP.sync14_s ist 4) s3m).
          { unfold A_irwStmt.ir2_frA, ZiSyncFinP.sync14_s, ZiSyncFinP.sync14_fin.
            cbn [is_window_blk iset_have iset_mode iset_wbits iset_wrap iset_flags]. rewrite EWk. reflexivity. }
          (* the image: neither the tail nor the epilogue writes it *)
          assert (IMK1 : forall x : word, AddrA.img_lo <= bv_unsigned x < AddrA.img_hi -> mX x = m1 x).
          { intros x Hx. rewrite (MUX x), (MUTt x); [reflexivity| |].
            all: cbn [outside]; rewrite ?Z.shiftr_div_pow2 by (clear - FP; lia); try change (2 ^ 3) with 8;
              clear - Hx PVI SI FP FIN1 AF1 FLB; unfold ABase.AIMG_HI in AF1; Z.div_mod_to_equations;
              repeat split; try exact I; lia. }
          (* ---- the post's memory facts ---- *)
          pose proof (A_isyncKitA.munch_appI _ _ m1 mT mX MUTt MUX) as MU1X. cbn [app] in MU1X.
          pose proof (wmono_trans psegs m1 mT mX WMTt WMX) as WM1X.
          pose proof (BB bp BPI) as (_ & _ & BFP2 & BFLP2).
          pose proof (BB _ BSI) as (_ & _ & BFS2 & BFLS2). cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd] in BFS2, BFLS2.
          (* the entry's writes to the call, as the call bullet had them *)
          assert (SAFEF : Forall (A_isyncCloseA.safeA pv S SP SB F (AFake_iface.fflag L 0 F))
                            [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160);
                             (S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96); (SB + 24, SB + 88)]).
          { apply Forall_forall. intros [l h] Hiv. unfold A_isyncCloseA.safeA. cbn [fst snd]. unfold shadow_of, SHB.
            cbn [In] in Hiv. clear - Hiv FP SBc LOS.
            repeat (destruct Hiv as [Hiv|Hiv]; [injection Hiv as <- <-; lia|]). destruct Hiv. }
          assert (SZF4 : stk_shz0 psegs mF SB 4096).
          { unfold stk_shz0, shz0, u8ro in SZE |- *. eapply ShadowKitA.bytes_at_munch; [exact SZE| exact MUEF|].
            intros i Hi. rewrite repeat_length in Hi. cbn [outside].
            clear - Hi SBc LOS LOA AL AH ABK FLB FP F64 SPH SM' PVM' ES ESZ.
            unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
            repeat split; try exact I; dq_liaF. }
          pose proof (A_isyncCloseA.szX_close14A AI L _ m mE mF SP lo SB F pv S _ PLC LOA LOH
                        LOS SPH SP16 SBc FP ABK AF1 AF2' FKB PVM SM AGE MUEF SAFEF SZ0 SZF4) as SZP8.
          (* the stack's shadow across the call: shadows of client addresses above ATOP *)
          assert (KSHs : forall a, ATOP <= a < 2 ^ 47 -> m1 (Mem.wa (shadow_of a)) = mF (Mem.wa (shadow_of a))).
          { intros a Ha. apply KF1.
            - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by (clear - Ha AL; lia). clear - Ha AL AH.
              dq_liaF.
            - right; right; right. exists a. split; [left; exact Ha|].
              unfold AsanEmbed.shad, AsanEmbed.ASHOFF, shadow_of, SHB. clear; lia.
            - apply NXF. right. unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by (clear - Ha AL; lia).
              clear - Ha AL AH. dq_liaF. }
          assert (SZm1 : shz0 psegs m1 (SP - 8592) 8592).
          { unfold stk_shz0 in SZP8.
            apply (ZiRepLawsA.shz0_keepK mF m1 (SP - 8592) 8592 ltac:(clear - LOS LOA AL; lia)
                     ltac:(clear - SP16; dq_liaF) ltac:(clear; lia) SZP8).
            intros a Ha. apply KSHs. clear - Ha LOS LOA SPH. lia. }
          assert (SAFE1X : Forall (A_isyncCloseA.safeA pv S SP SB F (AFake_iface.fflag L 0 F))
                             [(pv + 16, pv + 24); (pv + 40, pv + 48); (S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32);
                              (S + 68, S + 72); (F, F + 8); (Z.shiftr F 3 + 2147450880, Z.shiftr F 3 + 2147450880 + 8);
                              (AFake_iface.fflag L 0 F, AFake_iface.fflag L 0 F + 1)]).
          { apply Forall_forall. intros [l h] Hiv. unfold A_isyncCloseA.safeA. cbn [fst snd]. unfold shadow_of, SHB.
            cbn [In] in Hiv. clear - Hiv FP SBc LOS.
            repeat (destruct Hiv as [Hiv|Hiv]; [injection Hiv as <- <-; lia|]). destruct Hiv. }
          assert (SZmX : shz0 psegs mX (SP - 8592) 8592).
          { apply (shz0_carryI m1 mX _ (SP - 8592) 8592 SZm1 MU1X ltac:(clear - LOS LOA AL; lia)
                     ltac:(clear - SP16; dq_liaF) ltac:(clear; lia) ltac:(clear - SPH; lia)).
            intros a Ha. cbn [outside]. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by (clear - Ha LOS LOA AL FP; lia).
            change (2 ^ 3) with 8. clear - Ha PVM' SM' ABK FLB FP LOS LOA AL AH SPH AF2' FIN1.
            unfold AFake_iface.FAKESZ in *. repeat split; try exact I; dq_liaF. }
          assert (SZ04m1 : stk_shz0 psegs m1 SP 4352).
          { unfold stk_shz0. apply (ShadowKitA.shz0_sub psegs m1 (SP - 8592) 8592 (SP - 4352) 4352);
              [clear - LOH LOS; unfold HIGHMEM_LO in LOH; lia| clear; lia| clear; lia| clear; lia| clear - SPH; lia| exact SZm1]. }
          assert (SZXm : stk_shz0 psegs mX SB 4096).
          { unfold stk_shz0. apply (ShadowKitA.shz0_sub psegs mX (SP - 8592) 8592 (SB - 4096) 4096);
              [clear - LOH LOS; unfold HIGHMEM_LO in LOH; lia| clear - SBc; lia| clear; lia| clear - SBc SP16; dq_liaF
              | clear - SPH; lia| exact SZmX]. }
          (* the library list after the frees is a sublist of the entry's *)
          assert (LRI : forall F0 bl0 LBL0 x, In x (LibRepA.lremsA F0 bl0 LBL0) -> In x LBL0).
          { intros F0. induction F0 as [|b0 F0 IH]; intros bl0 LBL0 x H; [exact H|].
            cbn [LibRepA.lremsA] in H. apply IH in H. clear IH. revert LBL0 H.
            induction bl0 as [|[b' y] bl0 IHb]; intros LBL0 H; [exact H|].
            destruct LBL0 as [|blk LBL0]; [exact H|]. cbn [LibRepA.lremA] in H.
            destruct (b' =? b0)%N; [right; exact H|]. destruct H as [H|H]; [left; exact H| right; exact (IHb _ H)]. }
          assert (INC : forall b, In b LB1 -> In b LB0).
          { intros b Hb. unfold LB1 in Hb. unfold LB0. apply in_app_or in Hb as [Hb|Hb]; [| apply in_or_app; right; exact Hb].
            apply in_or_app; left. apply in_map_iff in Hb as (x & <- & Hx). apply in_map.
            apply in_app_or in Hx as [Hx|Hx]; apply in_or_app; [left; exact Hx| right; exact (LRI _ _ _ _ Hx)]. }
          assert (CAM : forall a, AMalloc_iface.aclient_addr CI LB1 SP a -> AMalloc_iface.aclient_addr CI LB0 SP a).
          { intros a [CA|[CA|[(b & Hb & CA)|(a' & [CA|[CA|(c & A & n & Hb & CA)]] & E)]]].
            - left; exact CA.
            - right; left; exact CA.
            - right; right; left; exists b; split; [exact (INC b Hb)| exact CA].
            - right; right; right; exists a'; split; [left; exact CA| exact E].
            - right; right; right; exists a'; split; [right; left; exact CA| exact E].
            - right; right; right; exists a'; split; [right; right; exists c, A, n; split; [exact (INC _ Hb)| exact CA]| exact E]. }
          (* the cursors at mX *)
          assert (TRC : forall A cs, rw_cells psegs mF A cs ->
                          (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 16
                           \/ pv + 24 <= A /\ A + Z.of_nat (cells_size cs) <= pv + 40) -> rw_cells psegs mX A cs).
          { intros A cs H B.
            assert (H1 : rw_cells psegs m1 A cs)
              by (eapply ZiRepLawsA.rw_cells_keepK; [exact H| intros x Hx; apply CUK1; clear - Hx B; lia]).
            eapply rw_cells_transport; [exact H1| exact MU1X| exact WM1X|]. cbn [disjoint_from].
            rewrite Z.shiftr_div_pow2 by (clear - FP; lia). change (2 ^ 3) with 8.
            clear - B APS BFP2 BFLP2 BP1 BP2 PVM' FP F64 AF1 AF2' FIN1 FIN2 ABK AL AH. unfold AFake_iface.FAKESZ in *.
            repeat split; try exact I; dq_liaF. }
          assert (TRS1 : forall A cs, rw_cells psegs mS A cs -> pv <= A -> A + Z.of_nat (cells_size cs) <= pv + 112 ->
                           rw_cells psegs mF A cs).
          { intros A cs H B1 B2. eapply rw_cells_transport; [exact H| exact MUF| exact WMF|]. cbn [disjoint_from].
            clear - B1 B2 DPB. repeat split; try exact I; lia. }
          assert (CNIX : rw_cells psegs mX pv [C8 (wz (inp + N))])
            by (apply TRC; [apply TRS1; [exact CNIs| clear; lia| cbn; clear; lia]| cbn; clear; lia]).
          assert (CAIX : rw_cells psegs mX (pv + 8) [C4 (wz (ZIface.zlength inb - N))])
            by (apply TRC; [apply TRS1; [exact CAIs| clear; lia| cbn; clear; lia]| cbn; clear; lia]).
          assert (CNOX : rw_cells psegs mX (pv + AddrA.o_z_stream__next_out) [C8 (wz no)]).
          { apply TRC; [| cbn; clear; lia]. apply TRS1; [| clear; lia| cbn; clear; lia].
            eapply ZiRepLawsA.rw_cells_keepK; [exact CNO| apply KPF; cbn; clear; lia]. }
          assert (CAOX : rw_cells psegs mX (pv + AddrA.o_z_stream__avail_out) [C4 (wz ao)]).
          { apply TRC; [| cbn; clear; lia]. apply TRS1; [| clear; lia| cbn; clear; lia].
            eapply ZiRepLawsA.rw_cells_keepK; [exact CAO| apply KPF; cbn; clear; lia]. }
          (* the struct's four new scalars at mX *)
          assert (EFLp : is_flags s' = is_flags (ZiSyncLemP.pre_sync ist)) by (rewrite EFk; exact EFL).
          rewrite EFLp in CWRT, CFLT.
          assert (TTX : forall A cs, rw_cells psegs mT A cs -> S <= A -> A + Z.of_nat (cells_size cs) <= S + 7176 ->
                          rw_cells psegs mX A cs).
          { intros A cs H B1 B2. eapply rw_cells_transport; [exact H| exact MUX| exact WMX|]. cbn [disjoint_from].
            rewrite Z.shiftr_div_pow2 by (clear - FP; lia). change (2 ^ 3) with 8.
            clear - B1 B2 BFS2 BFLS2 ES ESZ SM' FP F64 AF1 AF2' FIN1 FIN2 ABK AL AH. unfold AFake_iface.FAKESZ in *.
            repeat split; try exact I; dq_liaF. }
          assert (K8f : MemRel.cell psegs mX (S + 8) 4 16191)
            by (apply A_isyncKitA.c4_cellA; [apply TTX; [exact CMDT| clear; lia| cbn; clear - S16; lia]| clear; lia]).
          assert (K16f : MemRel.cell psegs mX (S + 16) 4
                           (A_isyncFoundA.wr_syncA (is_flags (ZiSyncLemP.pre_sync ist)) (is_wrap st3))).
          { pose proof (A_isyncFoundA.wr_syncA_range (is_flags (ZiSyncLemP.pre_sync ist)) _ (proj1 RWRr)) as WRR.
            apply A_isyncKitA.c4_cellA; [apply TTX; [exact CWRT| clear; lia| cbn; clear - S16; lia]| clear - WRR; lia]. }
          assert (K28f : MemRel.cell psegs mX (S + 28) 4 (is_flags (ZiSyncLemP.pre_sync ist))).
          { apply A_isyncKitA.c4_cellA; [apply TTX; [exact CFLT| clear; lia| cbn; clear - S16; lia]|].
            rewrite <- EFLp. clear - RFL. lia. }
          assert (K68f : MemRel.cell psegs mX (S + 68) 4 (if is_wbits st3 =? 0 then 15 else is_wbits st3)).
          { apply A_isyncKitA.c4_cellA; [apply TTX; [exact CWBT| clear; lia| cbn; clear - S16; lia]|].
            clear - RWRr. destruct (is_wbits st3 =? 0); lia. }
          (* the reset's result: its next, its check *)
          destruct (ZiSync14P.sync14_reset_facts (ZiSyncFinP.sync14_s ist 4) (ZiSyncFinP.sync14_z z N) _ s3m z3 Z_OK g3 CK2 ER)
            as (NX3 & ECK3s).
          assert (ECK3 : is_check s3m = is_check ist)
            by (rewrite ECK3s; unfold ZiSyncFinP.sync14_s; cbn [is_check iset_have]; exact ECk).
          (* the new twin's ranges and placement *)
          assert (RGf : ZiRepA.isk_rangesA (ZiSyncFinP.sync14_fin (is_flags (ZiSyncLemP.pre_sync ist)) st3)).
          { pose proof RGr as RG0. unfold ZiRepA.isk_rangesA in RG0.
            destruct RG0 as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                             & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26).
            pose proof (A_isyncFoundA.wr_syncA_range (is_flags (ZiSyncLemP.pre_sync ist)) _ (proj1 RWRr)) as WRR.
            assert (W15R : 0 <= ZiSyncLemP.w15 (is_wbits st3) < 2^32)
              by (unfold ZiSyncLemP.w15; destruct (is_wbits st3 =? 0); clear - RWRr; lia).
            pose proof RFL as RFL'. rewrite EFLp in RFL'.
            unfold ZiRepA.isk_rangesA.
            refine (conj _ (conj R2 (conj _ (conj R4 (conj _ (conj R6 (conj R7 (conj R8 (conj _ (conj R10 (conj R11 (conj R12
                     (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj R19 (conj R20 (conj R21 (conj R22 (conj R23
                     (conj R24 (conj R25 R26))))))))))))))))))))))))).
            - unfold ZiSyncFinP.sync14_fin. cbn [is_mode iset_mode]. unfold HEAD, SYNC, TYPE. clear; lia.
            - exact WRR.
            - exact RFL'.
            - exact W15R. }
          assert (IVf : ZiRepA.isk_invA (ZiSyncFinP.sync14_fin (is_flags (ZiSyncLemP.pre_sync ist)) st3) S W3 pv).
          { destruct IVr as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11).
            unfold ZiRepA.isk_invA, ZiSyncFinP.sync14_fin.
            cbn [is_window_blk is_wbits is_window is_wsize is_wnext is_whave iset_mode iset_wbits iset_wrap iset_flags].
            refine (conj I1 (conj I2 (conj I3 (conj I4 (conj I5 (conj I6 (conj I7 (conj _ (conj I9 (conj I10 I11)))))))))).
            intros WNZ. unfold ZiSyncLemP.w15. rewrite (proj2 (Z.eqb_neq _ _) (fun E => WNZ (WZ3 E))). exact (I8 WNZ). }
          unfold A_isyncStmt.isync_postA. cbv beta iota zeta. rewrite EFR.
          split; [exact FPK1|].
          exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR1, fc1, mX.
          split; [reflexivity|]. split; [exact FRM1|]. split; [exact ED1|]. split; [exact HAX|]. split; [exact PSO1|].
          split.
          { (* the     cells: in the image's data, untouched *)
            destruct AEF1 as (AE0 & AE4 & AE16 & (rest & RL & AEX)). unfold PAEF_BLOCK, PAEF_EXT in *.
            refine (conj _ (conj _ (conj _ (ex_intro _ rest (conj RL _))))).
            (*                  one sentence per cell, each cell by name (eassumption scanned the walk context) *)
            - eapply (ZiRepLawsA.rw_cells_keepK psegs m1 mX); [first [exact AE0| exact AE4| exact AE16| exact AEX]|].
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; rewrite ?length_app, ?length_map in Hx; apply IMK1;
              rewrite Mem.wa_unsigned by (clear - Hx RL; lia); clear - Hx RL; lia.
            - eapply (ZiRepLawsA.rw_cells_keepK psegs m1 mX); [first [exact AE4| exact AE0| exact AE16| exact AEX]|].
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; rewrite ?length_app, ?length_map in Hx; apply IMK1;
              rewrite Mem.wa_unsigned by (clear - Hx RL; lia); clear - Hx RL; lia.
            - eapply (ZiRepLawsA.rw_cells_keepK psegs m1 mX); [first [exact AE16| exact AE0| exact AE4| exact AEX]|].
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; rewrite ?length_app, ?length_map in Hx; apply IMK1;
              rewrite Mem.wa_unsigned by (clear - Hx RL; lia); clear - Hx RL; lia.
            - eapply (ZiRepLawsA.rw_cells_keepK psegs m1 mX); [first [exact AEX| exact AE0| exact AE4| exact AE16]|].
              (* the extension's list: three sentences (one took 2.3 s) *)
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; rewrite ?length_app, ?length_map in Hx.
              apply IMK1.
              rewrite Mem.wa_unsigned by (clear - Hx RL; lia). clear - Hx RL. lia. }
          split; [exact MIX|].
          split.
          { (* rt_cells *) exact (A_updwinF.rt_cellsA_eq_on m1 mX RT1 IMK1). }
          split.
          { (* stk at the return: below SB the reset's, [SB, SP) kept across the call, all kept to the end *)
            rewrite unsigned_lit by (clear - LOS LOA AL SPH; lia).
            assert (STF0 : stk psegs mF lo SP)
              by exact (A_isyncKitA.stk_wmonoI m mF lo SP ST WMTF ltac:(clear - LOH; unfold HIGHMEM_LO in LOH; lia)).
            rewrite unsigned_lit in ST1 by (clear - SBc LOS LOA AL SPH; lia).
            assert (ST1' : stk psegs m1 lo SP).
            { destruct ST1 as (S0' & S1' & S2'). split; [exact S0'|]. split; [clear - SPH; lia|].
              intros a Ha. destruct (Z_lt_le_dec a SB) as [Hl|Hl]; [exact (S2' a (conj (proj1 Ha) Hl))|].
              destruct STF0 as (_ & _ & S3). destruct (S3 a Ha) as (Hw & b & Hb).
              destruct (FRK1 a ltac:(clear - Ha LOS LOA AL SPH; lia)
                          ltac:(left; rewrite unsigned_lit by (clear - SBc LOS LOA AL SPH; lia); clear - Ha Hl SPH; lia)
                          ltac:(rewrite EIB; exact (NXS a ltac:(clear - Ha Hl; lia)))) as (E & W').
              split; [exact (W' Hw)|]. exists b.
              rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.DAImg.ref_mrd_overlay
                by (rewrite Mem.wa_unsigned by (clear - Ha LOS LOA AL SPH; lia); clear - Ha LOH; unfold HIGHMEM_LO in LOH; lia).
              rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.DAImg.ref_mrd_overlay in Hb
                by (rewrite Mem.wa_unsigned by (clear - Ha LOS LOA AL SPH; lia); clear - Ha LOH; unfold HIGHMEM_LO in LOH; lia).
              rewrite E. exact Hb. }
            exact (A_isyncKitA.stk_wmonoI m1 mX lo SP ST1' WM1X ltac:(clear - LOH; unfold HIGHMEM_LO in LOH; lia)). }
          split.
          { (* the stack's shadow under SP *)
            rewrite unsigned_lit by (clear - LOS LOA AL SPH; lia).
            exact SZmX. }
          split.
          { (* the frame rule: the entry's to the call, the reset's, the tail's and the epilogue's *)
            rewrite unsigned_lit by (clear - LOS LOA AL SPH; lia).
            intros a Ha CA NX.
            pose proof (CAM a CA) as CA0.
            (* the reset's frame is over ITS post list (the frees dropped, the fake frame still at the end) *)
            assert (CA1 : AMalloc_iface.aclient_addr CI LBh1 SB a).
            { destruct CA as [CA2|[CA2|[(b & Hb & CA2)|(a' & [CA2|[CA2|(c & A & n & Hb & CA2)]] & E)]]].
              - left. clear - CA2 SBc. lia.
              - right; left; exact CA2.
              - right; right; left. exists b. split; [| exact CA2]. try unfold LB1 in Hb. unfold LBh1. rewrite app_assoc.
                apply in_or_app; left; exact Hb.
              - right; right; right. exists a'. split; [left; exact CA2| exact E].
              - right; right; right. exists a'. split; [right; left; exact CA2| exact E].
              - right; right; right. exists a'. split; [| exact E]. right; right. exists c, A, n. split; [| exact CA2].
                try unfold LB1 in Hb. unfold LBh1. rewrite app_assoc. apply in_or_app; left; exact Hb. }
            pose proof (A_isyncCloseA.client_keepA AI L LB0 m mE mF SP lo SB F pv S (A_isyncStmt.isyncX Lm pv ist) _
                          PLC LOA LOH ltac:(clear - LOS; lia) SPH SP16 SBc FP F64 ABK FIN1 AF1 AF2' FKB FKE AGE MUEF SAFEF
                          SZ04 SZF4 PPV PS a Ha CA0 NX) as EF.
            pose proof (A_isyncCloseA.client_keepA AI L LB0 m1 m1 mX SP lo SB F pv S (A_isyncStmt.isyncX Lm pv ist) _
                          PLC LOA LOH ltac:(clear - LOS; lia) SPH SP16 SBc FP F64 ABK FIN1 AF1 AF2' FKB (fun _ _ _ => eq_refl)
                          (MemRel.agree_out_refl _ _) MU1X SAFE1X SZ04m1 SZXm PPV PS a Ha CA0 NX) as EX.
            destruct (FRK1 a Ha ltac:(rewrite unsigned_lit by (clear - SBc LOS LOA AL SPH; lia); exact CA1)
                        ltac:(rewrite EIB; exact NX)) as (E1 & W1).
            split; [rewrite EX, E1; exact EF|].
            intros Wm. apply WM1X. apply W1. apply WMTF. exact Wm. }
          split; [cbn [zr_rc]; try unfold Z_OK; clear; lia|]. split; [cbn [zr_consumed]; exact RNN|].
          split.
          { (* the blocks: the reset's frees; the tail keeps the blocks *)
            assert (EIF : LibRepA.inf_blksA (ZiSyncFinP.sync14_fin (is_flags (ZiSyncLemP.pre_sync ist)) s3m)
                          = LibRepA.inf_blksA s3m)
              by (unfold LibRepA.inf_blksA, ZiSyncFinP.sync14_fin;
                  cbn [is_self_blk is_window_blk iset_mode iset_wbits iset_wrap iset_flags]; reflexivity).
            rewrite EIF, <- EIB. exact PRM1. }
          split.
          { (* the representation: the reset's twin with the tail's four stores, the searched totals put back *)
            assert (CKT : ZiSyncFinP.sync14_w (is_flags (ZiSyncLemP.pre_sync ist)) s3m <> 0 -> is_check st3 = is_check s3m).
            { intros WNZ. rewrite ECK3.
              assert (FLN : is_flags ist <> -1).
              { intros E. apply WNZ. unfold ZiSyncFinP.sync14_w. rewrite EFk, E. reflexivity. }
              assert (WRN : is_wrap ist <> 0) by (intros E; exact (FLN (CKTIE E))).
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZSeqSync.live_check_wrap_flags ist FLN WRN) as LCi.
              pose proof SQ as (_ & CKi & _). specialize (CKi LCi).
              rewrite ECH3. cbn [is_check iset_have]. destruct (ZiSyncLemP.pre_sync_keep s') as (_ & _ & _ & ECs & _).
              rewrite ECs. exact CKi. }
            unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
            exists (ZiSyncFinP.sync14_fin (is_flags (ZiSyncLemP.pre_sync ist)) st3). split.
            { split; [apply ZiSyncFinP.sync14_fin_seq; [exact SQ3s| exact WN3| exact NX3| exact CKT]|].
              rewrite !ZiSyncFinP.sync14_fin_rq. exact (proj2 SQ3). }
            exists S, W3, h3.
            apply (A_isyncKitA.srep_infA_at_updA m1 mX _ HA pv z3 _ st3 _ S W3 h3 h3 SAt3).
            - intros x Hx. rewrite (MUX (Mem.wa x)), (MUTt (Mem.wa x)); [reflexivity| |].
              all: rewrite Mem.wa_unsigned by (clear - Hx SI SH47; lia); cbn [outside];
                rewrite ?Z.shiftr_div_pow2 by (clear - FP; lia); try change (2 ^ 3) with 8;
                clear - Hx APS BFS2 BFLS2 ES ESZ SM' FP F64 AF1 AF2' FIN1 FIN2 ABK AL AH; unfold AFake_iface.FAKESZ in *;
                repeat split; try exact I; dq_liaF.
            - intros WNZ x Hx.
              pose proof GWr as GW'. unfold ZRepA.ogrant_atA in GW'. destruct (is_window_blk st3) as [bw|];
                [| exfalso; exact (WNZ GW')].
              destruct GW' as ([[pW AW] nW] & LW & EW & EWZ). cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA] in EW, EWZ.
              unfold A_hookStmt.HOOK_HDR_A in EW, EWZ.
              assert (HWI : In (to_ablock (pW, AW, nW)) LB0)
                by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact (LRI _ _ _ _ (bmapA_inI _ _ _ _ LW))).
              pose proof (BB _ HWI) as (BKW & _ & BFW & BFLW). cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd] in BKW, BFW, BFLW.
              destruct (proj2 APr WNZ) as (APW1 & APW2). unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in APW2.
              unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in BKW.
              rewrite (MUX (Mem.wa x)), (MUTt (Mem.wa x)); [reflexivity| |].
              all: rewrite Mem.wa_unsigned by (clear - Hx EW EWZ BKW AH; lia); cbn [outside];
                rewrite ?Z.shiftr_div_pow2 by (clear - FP; lia); try change (2 ^ 3) with 8;
                clear - Hx EW EWZ BKW BFW BFLW APW1 APW2 FP F64 ABK FIN1 FIN2 AF1 AF2' AL AH; repeat split; try exact I; dq_liaF.
            - exact WM1X.
            -
              eapply (A_isyncKitA.zsrepA_updA _ _ _ m1 mX pv S z3 _ (wz (inp + N)) (wz (ZIface.zlength inb - N)) ZSRr).
              + intros x Hx. rewrite (MUX (Mem.wa x)), (MUTt (Mem.wa x)); [reflexivity| |].
                all: rewrite Mem.wa_unsigned by (clear - Hx PV0 PV47; lia); cbn [outside];
                  rewrite ?Z.shiftr_div_pow2 by (clear - FP; lia); try change (2 ^ 3) with 8;
                  clear - Hx APS BFP2 BFLP2 BP1 BP2 PVM' FP F64 AF1 AF2' FIN1 FIN2 ABK AL AH; unfold AFake_iface.FAKESZ in *;
                  repeat split; try exact I; dq_liaF.
              + exact CNIX.
              + exact CAIX.
              + replace (zs_total_in (ZiSyncFinP.sync14_zfin (ZiSyncFinP.sync14_z z N) z3)) with ((zs_total_in z + N) mod 2 ^ 64)
                  by (unfold ZiSyncFinP.sync14_zfin, ZiSyncFinP.sync14_z; cbn [zs_total_in ZIface.zs_set_total_in ZIface.zs_set_total_out];
                      unfold ZIface.wrap64; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by (clear; lia);
                      reflexivity).
                eapply rw_cells_transport; [exact CTIT| exact MUX| exact WMX|]. cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
                rewrite Z.shiftr_div_pow2 by (clear - FP; lia). change (2 ^ 3) with 8.
                clear - BFP2 BFLP2 BP1 BP2 PVM' FP F64 AF1 AF2' FIN1 FIN2 ABK AL AH. unfold AFake_iface.FAKESZ in *.
                repeat split; try exact I; dq_liaF.
              + eapply rw_cells_transport; [exact CTOT| exact MUX| exact WMX|]. cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
                rewrite Z.shiftr_div_pow2 by (clear - FP; lia). change (2 ^ 3) with 8.
                clear - BFP2 BFLP2 BP1 BP2 PVM' FP F64 AF1 AF2' FIN1 FIN2 ABK AL AH. unfold AFake_iface.FAKESZ in *.
                repeat split; try exact I; dq_liaF.
              + destruct ZSMSGr as (ma & MOK & CMA). exists ma. split; [exact MOK|].
                eapply rw_cells_transport; [exact CMA| exact MU1X| exact WM1X|]. cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
                rewrite Z.shiftr_div_pow2 by (clear - FP; lia). change (2 ^ 3) with 8.
                clear - APS BFP2 BFLP2 BP1 BP2 PVM' FP F64 AF1 AF2' FIN1 FIN2 ABK AL AH. unfold AFake_iface.FAKESZ in *.
                repeat split; try exact I; dq_liaF.
              + eapply rw_cells_transport; [exact ZS96r| exact MU1X| exact WM1X|]. cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
                rewrite Z.shiftr_div_pow2 by (clear - FP; lia). change (2 ^ 3) with 8.
                clear - APS BFP2 BFLP2 BP1 BP2 PVM' FP F64 AF1 AF2' FIN1 FIN2 ABK AL AH. unfold AFake_iface.FAKESZ in *.
                repeat split; try exact I; dq_liaF.
              + reflexivity.
              + unfold ZiSyncFinP.sync14_zfin, ZiSyncFinP.sync14_z. cbn [zs_total_in ZIface.zs_set_total_in ZIface.zs_set_total_out].
                unfold ZIface.wrap64. change 18446744073709551615 with (Z.ones 64).
                rewrite Z.land_ones by (clear; lia). apply Z.mod_pos_bound. clear; lia.
              + exact ZR2.
              + exact ZR3r.
            - exact GZr.
            -
              eapply (A_isyncKitA.isl_fupdWA m1 mX [(S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32); (S + 68, S + 72)] S _
                        (iset_head st3 h3) _ SCr); [clear - SI; lia| clear - SH47; lia| |].
              + intros x Hx Ho. rewrite (MUX (Mem.wa x)), (MUTt (Mem.wa x)); [reflexivity| |].
                (*                  the two side goals one sentence each (one `all:` sentence took 3.7 s) *)
                * rewrite Mem.wa_unsigned by (clear - Hx SI SH47; lia); cbn [outside] in Ho |- *;
                  rewrite ?Z.shiftr_div_pow2 by (clear - FP; lia); try change (2 ^ 3) with 8;
                  clear - Hx Ho APS BFS2 BFLS2 ES ESZ SM' FP F64 AF1 AF2' FIN1 FIN2 ABK AL AH; unfold AFake_iface.FAKESZ in *.
                  repeat split; try exact I; try (repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
                  all: first [clear Ho; dq_liaF| dq_liaF].
                * rewrite Mem.wa_unsigned by (clear - Hx SI SH47; lia); cbn [outside] in Ho |- *;
                  rewrite ?Z.shiftr_div_pow2 by (clear - FP; lia); try change (2 ^ 3) with 8;
                  clear - Hx Ho APS BFS2 BFLS2 ES ESZ SM' FP F64 AF1 AF2' FIN1 FIN2 ABK AL AH; unfold AFake_iface.FAKESZ in *.
                  repeat split; try exact I; try (repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
                  all: first [clear Ho; dq_liaF| dq_liaF].
              + unfold ISLayout.isl_layout, ISLayout.isl_vals. cbn [A_isyncKitA.fupdWA].
                fupdW_goF S ltac:(first [exact K8f| exact K16f| exact K28f| exact K68f]).
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - exact RGf.
            - exact IVf.
            -
              unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. split; [|split].
              + exact (shz0_heapI L RNG1 (psa_m ps1) LB1 mX pq aq nq pv 112 HAX
                         (in_or_app _ _ _ (or_introl (in_map to_ablock _ (pq, aq, nq) (in_or_app _ _ _ (or_introl BQI))))) BQ1 BQ2 ltac:(clear; lia)
                         PV8 eq_refl).
              + exact (shz0_heapI L RNG1 (psa_m ps1) LB1 mX pS3 AS3 nS3 S 7176 HAX
                         (in_or_app _ _ _ (or_introl (in_map to_ablock _ (pS3, AS3, nS3) (in_or_app _ _ _ (or_intror (bmapA_inI _ _ _ _ LSr))))))
                         ltac:(clear - ESr; lia) ltac:(clear - ESZr; lia) ltac:(clear; lia)
                         ltac:(clear - S16; dq_liaF) eq_refl).
              + intros WNZ.
                (* the window's block after the reset (case_eq: no hypothesis is abstracted) *)
                assert (WBX : exists pW AW nW, In (to_ablock (pW, AW, nW)) LB1 /\ AW <= W3
                                /\ W3 + arr_len (is_window st3) <= AW + nW).
                { pose proof GWr as GW'. unfold ZRepA.ogrant_atA in GW'. revert GW'.
                  case_eq (is_window_blk st3); [intros bw EB GW'| intros EB GW'; exfalso; exact (WNZ GW')].
                  destruct GW' as ([[pW AW] nW] & LW & EW & EWZ). cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA] in EW, EWZ.
                  unfold A_hookStmt.HOOK_HDR_A in EW, EWZ.
                  exists pW, AW, nW. split.
                  - unfold LB1. apply in_or_app; left. apply in_map. apply in_or_app; right. exact (bmapA_inI _ _ _ _ LW).
                  - split; clear - EW EWZ; lia. }
                destruct WBX as (pW & AW & nW & HWI1 & W1 & W2).
                destruct (WIVr WNZ) as (WB3 & WL3 & _).
                assert (WLP : 0 < arr_len (is_window st3)) by (rewrite WL3; apply Z.pow_pos_nonneg; clear - WB3; lia).
                exact (shz_heapI L RNG1 (psa_m ps1) LB1 mX pW AW nW W3 (arr_len (is_window st3)) HAX HWI1 W1 W2 WLP). }
          split.
          { (* the cursors: the search's next_in / avail_in, the entry's next_out / avail_out; the reset keeps them *)
            unfold A_isyncStmt.zi_cursorsA. change (pv + 0x0) with (pv + 0). rewrite Z.add_0_r.
            exact (conj CNIX (conj CAIX (conj CNOX CAOX))). }
          split.
          { (* CAR *) intros CARi. exact (InflateCarrier14.car_sync14 _ _ _ _ _ _ _ _ EH CARi CQ CW). }
          exact (ZiSyncFinP.sync14_fin_carq _ _ CQ1).
  Qed.

  (**                 (speed edition): a Qed cut of isync_okA; the statement is the proof state there (printed by
      a       build), its proof the original tactics *)
  Lemma isync_retA :
    forall (L : alayout),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (LB LBL : list ablk3),
    forall (FK : list ablock),
    forall (HA : Z -> option Z),
    forall (m : mem),
    forall (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo pv inp no ao : Z),
    forall (inb : list Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    let LB0 : list ablock := map to_ablock (LB ++ LBL) ++ FK in
    forall (HP : AHEAPa L RNG (psa_m s) LB0 m),
    forall (RSVOK : AMalloc_iface.aresv_ok L RESV),
    forall (HKCI : A_hookStmt.hook_ciA CI),
    forall (LBR : LibRepA.lbl_relA (d_blocks d) LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (MI : mem_inv psegs m),
    forall (RT : RtCellsA.rt_cellsA m),
    forall (SP : Z),
    forall (ST : stk psegs m lo SP),
    forall (LOA : ATOP + 4096 <= lo),
    forall (LOH : HIGHMEM_LO <= lo),
    forall (LOS : lo + (224 + 32 + (144 + 8192)) <= SP),
    forall (SPT : SP <= ABase.al_top L),
    forall (SP16 : SP mod 16 = 0),
    forall (SZ0 : stk_shz0 psegs m SP (224 + 32 + (144 + 8192))),
    forall (RA2 : bv_unsigned ra mod 2 = 0),
    forall (FRM0 : frm0 fc),
    forall (RSTK : rng RNG lo (ABase.al_top L - lo)),
    forall (RSTKS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo)),
    forall (RIMG : rng RNG AddrA.seg0_lo (AddrA.seg3_hi - AddrA.seg0_lo)),
    forall (RIMGS : rng RNG (shadow_of AddrA.seg0_lo) (shadow_of AddrA.seg3_hi - shadow_of AddrA.seg0_lo)),
    forall (UAR : uar_on psegs m),
    forall (SMF : FrameOccA.sm_free L LB0 0),
    forall (RFK : AFake_iface.afake_rng L RNG),
    forall (FKB : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
    forall (TRR : In [ABase.AFREE_PC; A_irStmt.A_IR_RA_ZF] (ABase.al_U L)),
    forall (RAF : bv_unsigned ra <> ABase.AFREE_PC),
    forall (RA4 : 4096 <= bv_unsigned ra),
    forall (SPT16 : SP + 16 < ABase.al_top L),
    forall (S0SP : SP < bv_unsigned s0 -> SP + 16 <= bv_unsigned s0),
    forall (UCH : exists CT : list Z, ABase.uchain m (ABase.al_top L) ABase.AFREE_PC SP (bv_unsigned s0) (ABase.UDEPTH - 1) CT /\ In ([ABase.AFREE_PC; A_isyncStmt.A_ISYNC_RA_ZF; bv_unsigned ra] ++ CT) (ABase.al_U L)),
    let Lm : BinNums.N -> option ablk3 := LibRepA.bmapA (d_blocks d) LBL in
    forall (SR : ZiRepA.srep_infA m Lm HA pv z ist),
    forall (CQ : InflateCarReq.CARq ist),
    forall (CW : InflateCarReq.CARw ist),
    forall (CKTIE : is_wrap ist = 0 -> is_flags ist = -1),
    forall (bq : ablk3),
    forall (BQI : In bq LB),
    forall (BQ1 : ab3_addr bq <= pv),
    forall (BQ2 : pv + 112 <= ab3_addr bq + ab3_size bq),
    forall (ZAP : forall x : Z * Z, In x (A_irwStmt.strm_ivlsIA Lm pv ist) -> x.1 >= bv_unsigned (wz SP) \/ x.2 <= lo),
    forall (ZFPV : A_irwStmt.slice_okIA RNG m pv 112),
    forall (ZFPB : forall (b : BinNums.N) (blk : ablk3), In b (LibRepA.inf_blksA ist) -> Lm b = Some blk -> A_irwStmt.slice_okIA RNG m (ab3_addr blk) (ab3_size blk)),
    forall (WC : InflateInvW.WCL ist),
    forall (BITS : is_bits ist < 40),
    forall (CUR : A_isyncStmt.zi_cursorsA m pv inp (zlength inb) no ao),
    forall (INB : bytes_at psegs m inp (to_bytes inb)),
    forall (INR : Forall (fun b : Z => 0 <= b < 256) inb),
    forall (INL : zlength inb < 2 ^ 32),
    forall (INAM : amem_rng inp (zlength inb)),
    forall (INS : inp + zlength inb <= lo \/ SP <= inp),
    forall (INSHZ : 0 < zlength inb -> shz psegs m inp (zlength inb) /\ A_isyncStmt.in_heap_listIA LB0 inp (zlength inb)),
    forall (INX : forall a : Z, inp <= a < inp + zlength inb -> ~ A_isyncStmt.isyncX Lm pv ist a),
    forall (RIN : 0 < zlength inb -> rng RNG inp (zlength inb) /\ rng RNG (shadow_of inp) (Z.of_nat (nshz inp (zlength inb)))),
    forall (TOP47 : ABase.al_top L <= 2 ^ 47),
    forall (AF1 : ABase.AIMG_HI <= ABase.al_fake L),
    forall (AF2 : ABase.al_fake L + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) <= ATOP),
    forall (s' : inflate_state),
    forall (SQR : ZiSeqR.SEQr ist s'),
    forall (S W h0 : Z),
    forall (SAt : ZiRepA.srep_infA_at_hz ZA0 ZF0 (ZRepA.hka_hdr ZRepA.HKA_FA) m Lm HA pv z s' S W h0),
    forall (SQ : InflateIeq.SEQ ist s'),
    forall (ZSR : ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m pv S z),
    forall (GZ : ZRepA.gzh_addrA HA (is_head s') h0),
    forall (SC : ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head s' h0)),
    forall (LN : MemRel.cells Segs6a.s6a_segs m (S + 168) 2 2 320 (arr_get (is_lens s'))),
    forall (WK : MemRel.cells Segs6a.s6a_segs m (S + 808) 2 2 288 (arr_get (is_work s'))),
    forall (CD : MemRel.cells Segs6a.s6a_segs m (S + 1384) 4 4 1444 (arr_get (is_codes s'))),
    forall (WN : W <> 0 -> MemRel.cells Segs6a.s6a_segs m W 1 1 (arr_len (is_window s')) (arr_get (is_window s'))),
    forall (RG : ZiRepA.isk_rangesA s'),
    forall (BL : ZiRepA.isk_blocksA (ZRepA.hka_hdr ZRepA.HKA_FA) Lm s' S W),
    forall (WRb : ZiRepA.isk_wrA m s' S W pv),
    forall (APt : ZiRepA.isk_apartA pv S W s'),
    forall (IV : ZiRepA.isk_invA s' S W pv),
    forall (SH : ZiRepA.isk_shA m s' S W pv),
    forall (S16 : S mod 16 = 0),
    forall (SI : AddrA.seg3_hi <= S),
    forall (SH47 : S + 7176 <= 2 ^ 47),
    forall (SM : amem_rng S 7176),
    forall (PVI : AddrA.seg3_hi <= pv),
    forall (PVM : amem_rng pv 112),
    forall (WEQ : W = 0 <-> is_window_blk s' = None),
    forall (WIV : W <> 0 -> 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ W mod 16 = 0 /\ AddrA.seg3_hi <= W /\ W + arr_len (is_window s') <= 2 ^ 47 /\ amem_rng W (arr_len (is_window s'))),
    forall (ZS56 : rw_cells psegs m (pv + 56) [C8 (wz S)]),
    forall (ZS64 : rw_cells psegs m (pv + 64) [C8 (wz ZA0)]),
    forall (ZS72 : rw_cells psegs m (pv + 72) [C8 (wz ZF0)]),
    forall (ZS16 : rw_cells psegs m (pv + 16) [C8 (wz (zs_total_in z))]),
    forall (ZS40 : rw_cells psegs m (pv + 40) [C8 (wz (zs_total_out z))]),
    forall (ZS96 : rw_cells psegs m (pv + 96) [C8 (wz (zs_adler z))]),
    forall (ZSMSG : exists ma : Z, ZiRepA.zmsg_infA (zs_msg z) ma /\ rw_cells psegs m (pv + 48) [C8 (wz ma)]),
    forall (ZR1 : 0 <= zs_total_in z < 2 ^ 64),
    forall (ZR2 : 0 <= zs_total_out z < 2 ^ 64),
    forall (ZR3 : 0 <= zs_adler z < 2 ^ 64),
    forall (ZR4 : - 2 ^ 31 <= zs_data_type z < 2 ^ 31),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
    forall (SZP : shz0 psegs m pv 112),
    forall (SZS : shz0 psegs m S 7176),
    forall (SZW : W <> 0 -> shz psegs m W (arr_len (is_window s'))),
    forall (WS : wr_at psegs m S 7176),
    forall (WW : W <> 0 -> wr_at psegs m W (arr_len (is_window s'))),
    forall (WZ : wr_at psegs m pv 112),
    forall (APS : pv + 112 <= S \/ S + 7176 <= pv),
    forall (APW : W <> 0 -> (pv + 112 <= W \/ W + arr_len (is_window s') <= pv) /\ (S + 7176 <= W \/ W + arr_len (is_window s') <= S)),
    forall (ESB : is_self_blk s' = is_self_blk ist),
    forall (EWB : is_window_blk s' = is_window_blk ist),
    forall (EHD : is_head s' = is_head ist),
    forall (FPS : forall a : Z, S <= a < S + 7176 -> LibRepA.fp_blksA Lm (LibRepA.inf_blksA ist) a),
    forall (FPW : W <> 0 -> forall a : Z, W <= a < W + arr_len (is_window s') -> LibRepA.fp_blksA Lm (LibRepA.inf_blksA ist) a),
    forall (pS : aptrA),
    forall (AS nS : Z),
    forall (LS : Lm (is_self_blk s') = Some (pS, AS, nS)),
    forall (ES : S = AS + 32),
    forall (ESZ : S + 7176 <= AS + nS),
    forall (GW : ZRepA.ogrant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) Lm (is_window_blk s') W (arr_len (is_window s'))),
    forall (HSB : In (pS, AS, nS) LBL),
    forall (BSI : In (to_ablock (pS, AS, nS)) LB0),
    forall (NBS : 1 <= nS <= ABase.AREQMAX),
    forall (ABKS : ABase.ablk AS (AS + nS)),
    forall (N0S : 0 <= nS),
    forall (ATPS : AS + nS <= ATOP),
    forall (A16S : AS mod 16 = 0),
    forall (R1S : rng RNG AS nS),
    forall (R2S : rng RNG (AsanEmbed.shad AS) (AsanEmbed.shlen (nS + 7))),
    forall (bp : ablock),
    forall (BPI : In bp LB0),
    forall (BP1 : ABase.ab_addr bp <= pv),
    forall (BP2 : pv + 112 <= ABase.ab_addr bp + ABase.ab_size bp),
    forall (PV47 : pv + 112 <= 2 ^ 47),
    forall (APV : pv >= SP \/ pv + 112 <= lo),
    forall (PVS : pv + 112 <= lo \/ SP <= pv),
    forall (PSHZ : shz psegs m pv 112),
    forall (AWIN : Callee6a.asan_win m pv 112),
    forall (RPV : rng RNG pv 112),
    forall (RPVW : CalleeF6a.win_shad_rng RNG pv 112),
    forall (RPV14 : rng RNG (shadow_of pv) 14),
    forall (WBLK : W <> 0 -> exists (pW : aptrA) (AW nW : Z), In {| ABase.ab_kind := ABase.ABHeap pW; ABase.ab_addr := AW; ABase.ab_size := nW |} LB0 /\ AW <= W /\ W + arr_len (is_window s') <= AW + nW),
    forall (RMD : 16180 <= is_mode s' <= 16211),
    forall (RBT : 0 <= is_bits s' < 2 ^ 32 /\ is_bits s' < 64),
    forall (RBH : 0 <= is_hold s' < 2 ^ is_bits s'),
    forall (RHV : 0 <= is_have s' < 2 ^ 32),
    forall (RWRF : - 2 ^ 31 <= is_wrap s' < 2 ^ 31 /\ - 2 ^ 31 <= is_flags s' < 2 ^ 31 /\ 0 <= is_wbits s' < 2 ^ 32),
    forall (ZSH : rw_cells psegs m (pv + 56) [C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)]),
    forall (C0 : MemRel.cell Segs6a.s6a_segs m S 8 pv),
    forall (C8m : MemRel.cell Segs6a.s6a_segs m (S + 8) 4 (is_mode s')),
    forall (C88 : MemRel.cell Segs6a.s6a_segs m (S + 104) 4 (is_bits s')),
    forall (SMD : rw_cells psegs m S [C8 (wz pv); C4 (wz (is_mode s'))]),
    forall (SBT : rw_cells psegs m (S + 104) [C4 (wz (is_bits s'))]),
    forall (CNI : rw_cells psegs m pv [C8 (wz inp)]),
    forall (CAI : rw_cells psegs m (pv + 8) [C4 (wz (zlength inb))]),
    forall (CNO : rw_cells psegs m (pv + 24) [C8 (wz no)]),
    forall (CAO : rw_cells psegs m (pv + 32) [C4 (wz ao)]),
    forall (NLT : 0 <= zlength inb),
    forall (BS1 : ABase.ab_addr (to_ablock (pS, AS, nS)) <= S),
    forall (BS2 : S + 7176 <= ABase.ab_addr (to_ablock (pS, AS, nS)) + ABase.ab_size (to_ablock (pS, AS, nS))),
    forall (EMD : is_mode s' = is_mode ist),
    forall (EBT : is_bits s' = is_bits ist),
    forall (EHL : is_hold s' = is_hold ist),
    forall (EFL : is_flags s' = is_flags ist),
    forall (EWR : is_wrap s' = is_wrap ist),
    forall (EWB' : is_wbits s' = is_wbits ist),
    forall (EWBK : is_window_blk s' = is_window_blk ist),
    forall (SPH : SP <= 2 ^ 47),
    forall (CKF : Inflate.inflateStateCheck ist = false),
    forall (PPV : forall x : Z, pv <= x < pv + 112 -> A_isyncStmt.isyncX Lm pv ist x),
    forall (PS : forall x : Z, S <= x < S + 7176 -> A_isyncStmt.isyncX Lm pv ist x),
    forall (RZA : 0 < ZA0 < 2 ^ 64),
    forall (RZF : 0 < ZF0 < 2 ^ 64),
    forall (RS7 : rng RNG S 7176),
    forall (RSS : rng RNG (shadow_of S) 897),
    forall (INSb : forall x : Z, S <= x < S + 7176 -> ABase.in_block LB0 x),
    forall (INPb : forall x : Z, pv <= x < pv + 112 -> ABase.in_block LB0 x),
    forall (LOS4 : lo + 4352 <= SP),
    forall (SZ04 : stk_shz0 psegs m SP 4352),
    forall (RIMG4 : rng RNG AddrA.seg0_lo (AddrA.seg3_hi - AddrA.seg0_lo)),
    forall (RS0 : 0 < S),
    forall (RSL : S + 7176 <= lo \/ SP <= S),
    forall (RLN : 0 <= zlength inb < 2 ^ 32),
    forall (RB64 : 0 <= is_bits s' < 64),
    forall (mE : mem),
    forall (SB F : Z),
    forall (J jk : list byte),
    forall (y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 : word),
    forall (POST : A_isyncEntA.isync_ent_postA AI L RNG (psa_m s) LB0 m mE SP lo SB F J jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11),
    forall (KC : zlength inb <> 0 \/ 8 <= is_bits s'),
    forall (SBc : SB = SP - 224 \/ SB = SP - 240),
    forall (SB32 : SB mod 32 = 0),
    forall (FP : 0 < F),
    forall (F64 : F mod 64 = 0),
    forall (ABK : AddrA.seg3_hi <= F /\ F + 64 <= (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KLOW - 4096)) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= F /\ F + 64 <= ATOP),
    forall (FIN1 : ABase.al_fake L <= F),
    forall (FIN2 : F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ),
    forall (HAE : AHEAPa L RNG (psa_m s) (FKB0 F :: LB0) mE),
    forall (MIE : mem_inv psegs mE),
    forall (RTE : RtCellsA.rt_cellsA mE),
    forall (STE : stk psegs mE lo (SP - 256)),
    forall (SZE : stk_shz0 psegs mE SB 4096),
    forall (GRE : forall x : word, m x <> None -> mE x <> None),
    forall (FKE : FrameA.fk_keep LB0 m mE),
    forall (AGE : MemRel.agree_out (FrameA.fake_out L ++ stk_out SB 4096 ++ [(SP - 256, 256)]) m mE),
    forall (FRC : rw_cells psegs mE F [C8 (wz 1102416563); C8 (wz AddrA.a_inflateSync_3); C8 (wz AddrA.f_inflateSync); CB 32 jk; C8 (wz (AFake_iface.fflag L 0 F))]),
    forall (SHC : rw_cells psegs mE ((Z.shiftr F 3) + 2147450880) [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]),
    forall (FRS : rw_cells psegs mE SB [CB 112 J; C8 (wz F)]),
    forall (CSV : rw_cells psegs mE (SP - 104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (PLC : A_isyncCloseA.placeA AI L LB0 F (AFake_iface.fflag L 0 F)),
    forall (BB : forall b : ablock, In b LB0 -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b) /\ 0 <= ABase.ab_size b /\ (ABase.ab_addr b + ABase.ab_size b <= F \/ F + 64 <= ABase.ab_addr b) /\ (AFake_iface.fflag L 0 F + 1 <= ABase.ab_addr b \/ ABase.ab_addr b + ABase.ab_size b <= AFake_iface.fflag L 0 F)),
    forall (FLB : AddrA.seg3_hi <= AFake_iface.fflag L 0 F /\ AFake_iface.fflag L 0 F + 1 <= (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KLOW - 4096)) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= AFake_iface.fflag L 0 F /\ AFake_iface.fflag L 0 F + 1 <= ATOP),
    forall (CF0 : rw_cells psegs mE F [C8 (wz 1102416563)]),
    forall (CF56 : rw_cells psegs mE (F + 56) [C8 (wz (AFake_iface.fflag L 0 F))]),
    forall (c0 c1 c2 c3 : byte),
    forall (CBUF : rw_cells psegs mE (F + 32) [C1 c0; C1 c1; C1 c2; C1 c3]),
    forall (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 : word),
    forall (SPL : rw_cells psegs mE SB [C8 j0; C8 j1; C8 j2; C8 j3; C8 j4; C8 j5; C8 j6; C8 j7; C8 j8; C8 j9; C8 j10; C8 j11; C8 j12; C8 j13; C8 (wz F)]),
    forall (SPR : rw_cells psegs mE (SB + 24) [C8 j3; C8 j4; C8 j5; C8 j6; C8 j7; C8 j8; C8 j9; C8 j10; C8 j11; C8 j12; C8 j13; C8 (wz F)]),
    forall (SP24 : rw_cells psegs mE (SB + 24) [C8 j3; C8 j4; C8 j5; C8 j6; C8 j7; C8 j8; C8 j9; C8 j10]),
    forall (SPR2 : rw_cells psegs mE (SB + 88) [C8 j11; C8 j12; C8 j13; C8 (wz F)]),
    forall (SP88 : rw_cells psegs mE (SB + 88) [C8 j11]),
    forall (C80 : MemRel.cell Segs6a.s6a_segs m (S + 96) 8 (is_hold s')),
    forall (C140 : MemRel.cell Segs6a.s6a_segs m (S + 156) 4 (is_have s')),
    forall (SHD : rw_cells psegs m (S + 96) [C8 (wz (is_hold s')); C4 (wz (is_bits s'))]),
    forall (SHV : rw_cells psegs m (S + 156) [C4 (wz (is_have s'))]),
    forall (SMD8 : rw_cells psegs m (S + 8) [C4 (wz (is_mode s'))]),
    forall (KE : forall (A : Z) (cs : list cell), rw_cells psegs m A cs -> (forall i : nat, (i < cells_size cs)%nat -> ABase.in_block LB0 (A + Z.of_nat i)) -> rw_cells psegs mE A cs),
    forall (CMD : rw_cells psegs mE (S + 8) [C4 (wz (is_mode s'))]),
    forall (CHB : rw_cells psegs mE (S + 96) [C8 (wz (is_hold s')); C4 (wz (is_bits s'))]),
    forall (CHV : rw_cells psegs mE (S + 156) [C4 (wz (is_have s'))]),
    forall (SZSE : shz0 psegs mE S 7176),
    forall (FSH : u8ro psegs mE (shadow_of F) A_isyncDrainA.frame_shA),
    forall (BkS : AddrA.seg3_hi <= AS /\ AS + nS <= (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KLOW - 4096)) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= AS /\ AS + nS <= ATOP),
    forall (BsS : 0 <= nS),
    forall (BFS : AS + nS <= F \/ F + 64 <= AS),
    forall (BflS : AFake_iface.fflag L 0 F + 1 <= AS \/ AS + nS <= AFake_iface.fflag L 0 F),
    forall (AMF : amem_rng F 64),
    forall (AMSB : amem_rng SB 120),
    forall (DSF : S + 7176 <= F \/ F + 64 <= S),
    forall (DSB : S + 7176 <= SB \/ SB + 120 <= S),
    forall (DPB : pv + 112 <= SB \/ SB + 120 <= pv),
    forall (RF64 : rng RNG F 64),
    forall (RFS : rng RNG ((Z.shiftr F 3) + 2147450880) 8),
    forall (RSB : rng RNG SB 120),
    forall (mD : mem),
    forall (y5' y6' y7' y13' y14' y15' y17' y20' y28' y29' y30' y31' : word),
    forall (MUD : munch [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] mE mD),
    forall (WMD : wmono psegs mE mD),
    forall (MID : mem_inv psegs mD),
    forall (md hd bt hv : Z),
    forall (EDP : A_isyncDrainA.drain_postA (is_mode s') (is_bits s') (is_hold s') (is_have s') = (md, hd, bt, hv)),
    forall (CMDd : rw_cells psegs mD (S + 8) [C4 (wz md)]),
    forall (CHBd : rw_cells psegs mD (S + 96) [C8 (wz hd); C4 (wz bt)]),
    forall (CHVd : rw_cells psegs mD (S + 156) [C4 (wz hv)]),
    forall (RHVd : 0 <= hv < 2 ^ 32),
    forall (KSD : forall a : Z, 0 <= a < 2 ^ 47 -> mD (wa (shadow_of a)) = mE (wa (shadow_of a))),
    forall (BkP : AddrA.seg3_hi <= ABase.ab_addr bp /\ ABase.ab_addr bp + ABase.ab_size bp <= (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KLOW - 4096)) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= ABase.ab_addr bp /\ ABase.ab_addr bp + ABase.ab_size bp <= ATOP),
    forall (BsP : 0 <= ABase.ab_size bp),
    forall (BFP : ABase.ab_addr bp + ABase.ab_size bp <= F \/ F + 64 <= ABase.ab_addr bp),
    forall (BflP : AFake_iface.fflag L 0 F + 1 <= ABase.ab_addr bp \/ ABase.ab_addr bp + ABase.ab_size bp <= AFake_iface.fflag L 0 F),
    forall (KDP : ZiRepLawsA.agree_on m mD pv (pv + 112)),
    forall (CNID : rw_cells psegs mD pv [C8 (wz inp)]),
    forall (CAID : rw_cells psegs mD (pv + 8) [C4 (wz (zlength inb))]),
    forall (CTID : rw_cells psegs mD (pv + 16) [C8 (wz (zs_total_in z))]),
    forall (SZSD : shz0 psegs mD S 7176),
    forall (SZPE : shz0 psegs mE pv 112),
    forall (SZPD : shz0 psegs mD pv 112),
    forall (LEN : Z.of_nat (length (to_bytes inb)) = zlength inb),
    forall (INAM' : 0 <= inp /\ inp + zlength inb <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= inp /\ inp + zlength inb <= 2 ^ 47),
    forall (INBD : bytes_at psegs mD inp (to_bytes inb)),
    forall (INSD : 0 < zlength inb -> shz psegs mD inp (zlength inb)),
    forall (RPV24 : rng RNG pv 24),
    forall (RPVS3 : rng RNG (shadow_of pv) 3),
    forall (SP88D : rw_cells psegs mD (SB + 88) [C8 j11]),
    forall (mS : mem),
    forall (N : Z),
    forall (y5'' y6'' y7'' y12'' y13'' y14'' y15'' y16'' y17'' y28'' y29'' y30'' y31'' : word),
    forall (MUS : munch [(S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96)] mD mS),
    forall (WMS : wmono psegs mD mS),
    forall (MIS : mem_inv psegs mS),
    forall (ESS : InflateSync.syncsearch_loop inb hv 0 = (4, N)),
    forall (RNN : 0 <= N <= zlength inb),
    forall (CHVs : rw_cells psegs mS (S + 156) [C4 (wz 4)]),
    forall (CNIs : rw_cells psegs mS pv [C8 (wz (inp + N))]),
    forall (CAIs : rw_cells psegs mS (pv + 8) [C4 (wz (zlength inb - N))]),
    forall (CTIs : rw_cells psegs mS (pv + 16) [C8 (wz (zs_total_in z + N))]),
    forall (CSBs : rw_cells psegs mS (SB + 88) [C8 (wz S)]),
    forall (EPS : ZiSyncLemP.pre_sync s' = iset_have (iset_bits (iset_hold (iset_mode s' md) hd) bt) hv),
    forall (RG1 : ZiRepA.isk_rangesA (iset_have (iset_bits (iset_hold (iset_mode s' md) hd) bt) hv)),
    forall (EMDd : md = SYNC),
    forall (MUDS : munch [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160); (S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96)] mE mS),
    forall (WMDS : wmono psegs mE mS),
    forall (NR32 : 0 <= N < 2 ^ 32),
    forall (HAS : AHEAPa L RNG (psa_m s) (FKB0 F :: LB0) mS),
    forall (TRS : forall (A : Z) (cs : list cell), rw_cells psegs mE A cs -> disjoint_from [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160); (S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96)] A (Z.of_nat (cells_size cs)) -> rw_cells psegs mS A cs),
    forall (SP24s : rw_cells psegs mS (SB + 24) [C8 j3; C8 j4; C8 j5; C8 j6; C8 j7; C8 j8; C8 j9; C8 j10]),
    forall (Cfl : MemRel.cell Segs6a.s6a_segs m (S + 28) 4 (is_flags s')),
    forall (CFLm : rw_cells psegs m (S + 28) [C4 (wz (is_flags s'))]),
    forall (KPF : forall a b : Z, pv + 24 <= a -> b <= pv + 112 -> ZiRepLawsA.agree_on m mS a b),
    forall (KSF : forall a b : Z, S + 12 <= a -> b <= S + 96 -> ZiRepLawsA.agree_on m mS a b),
    forall (CFLs : rw_cells psegs mS (S + 28) [C4 (wz (is_flags s'))]),
    forall (CTOs : rw_cells psegs mS (pv + 40) [C8 (wz (zs_total_out z))]),
    forall (KSS0 : forall a : Z, 0 <= a < 2 ^ 47 -> mS (wa (shadow_of a)) = mD (wa (shadow_of a))),
    forall (SZSs : shz0 psegs mS S 7176),
    forall (SZPs : shz0 psegs mS pv 112),
    forall (RFL : - 2 ^ 31 <= is_flags s' < 2 ^ 31),
    forall (mF : mem),
    forall (y11F y13F : word),
    forall (MUF : munch [(SB + 24, SB + 88)] mS mF),
    forall (WMF : wmono psegs mS mF),
    forall (MIF : mem_inv psegs mF),
    forall (CSPF : rw_cells psegs mF (SB + 24) (A_isyncFoundA.found_spillsA S pv F (is_flags s') (zs_total_out z))),
    forall (CS88F : rw_cells psegs mF (SB + 88) [C8 (wz S)]),
    forall (NBUF : (zlength inb =? 0) && (is_bits ist <? 8) = false),
    forall (ESS4 : InflateSync.syncsearch_loop inb (is_have (ZiSyncLemP.pre_sync s')) 0 = (4, N)),
    forall (ESm : InflateSync.syncsearch (is_have (ZiSyncLemP.pre_sync ist)) inb = (4, N)),
    forall (EFk : is_flags (ZiSyncLemP.pre_sync ist) = is_flags ist),
    forall (EWRk : is_wrap (ZiSyncLemP.pre_sync ist) = is_wrap ist),
    forall (ECk : is_check (ZiSyncLemP.pre_sync ist) = is_check ist),
    forall (EWbk : is_wbits (ZiSyncLemP.pre_sync ist) = is_wbits ist),
    forall (ESk : is_self_blk (ZiSyncLemP.pre_sync ist) = is_self_blk ist),
    forall (EWk : is_window_blk (ZiSyncLemP.pre_sync ist) = is_window_blk ist),
    forall (CK2 : Inflate.inflateStateCheck (ZiSyncFinP.sync14_s ist 4) = false),
    forall (WN2 : is_wbits (ZiSyncFinP.sync14_s ist 4) = 0 -> is_window_blk (ZiSyncFinP.sync14_s ist 4) = None),
    forall (s3m : inflate_state),
    forall (z3 : zstrm),
    forall (g3 : zghost),
    forall (ER : InflateSync.inflateResetH_m (hooksD req_fa G0) (ZiSyncFinP.sync14_s ist 4) (ZiSyncFinP.sync14_z z N) {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (s3m, z3, Z_OK, g3)),
    forall (EGS : zg_sched32 g3 = zg_sched32 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}),
    forall (EGC : zg_cfg g3 = zg_cfg {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}),
    forall (WN3 : is_wbits s3m = 0 -> is_window_blk s3m = None),
    forall (EG3 : g3 = {| zg_tick := zg_tick g3; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := zg_log g3 |}),
    forall (EH : InflateSync.V14.inflateSync_m ivar_16 (hooksD req_fa G0) ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |} {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (ZiSyncFinP.sync14_fin (is_flags (ZiSyncLemP.pre_sync ist)) s3m, {| zr_consumed := N; zr_output := []; zr_strm := ZiSyncFinP.sync14_zfin (ZiSyncFinP.sync14_z z N) z3; zr_rc := Z_OK |}, g3)),
    forall (d1 : DS) (s12 : PStateA) (RNG1 : footprint) (ms1 : machine_state), A_irwStmt.irw_post_curA AI (wz (addr! (AddrA.f_inflateSync + 0x4f8))) (wz SB) gp (wz RATP_A) (wz SP) (wz SB) (wz pv) (wz (pv + 72)) (wz ((Z.shiftr (pv + 16) 3) + 2147450880)) (wz (pv + 16)) (wz (zs_total_in z + N)) (wz ((Z.shiftr (pv + 40) 3) + 2147450880)) (wz F) (wz ((Z.shiftr F 3) + 2147450880)) (wz 2147450880) (wz ((Z.shiftr (pv + 72) 3) + 2147450880)) L RNG d s LB LBL (FK ++ [FKB0 F]) HA lo pv (ZiSyncFinP.sync14_s ist 4) (ZiSyncFinP.sync14_z z N) mF (iset_have (ZiSyncLemP.pre_sync s') 4) S (s3m, z3, Z_OK, d1) s12 RNG1 ms1 -> implMDA RNG1 (zliftD (amallocD RESV) afreeD req_fa G0 (fun _ : zhooks zghost => sret (ZiSyncFinP.sync14_fin (is_flags (ZiSyncLemP.pre_sync ist)) s3m, {| zr_consumed := N; zr_output := []; zr_strm := ZiSyncFinP.sync14_zfin (ZiSyncFinP.sync14_z z N) z3; zr_rc := Z_OK |})) d1) s12 (A_isyncStmt.isync_postA AI ra (wz SP) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp no ao inb z ist m) ms1.
  Proof.
    intros L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv inp no ao inb z ist LB0 HP RSVOK HKCI LBR AEF SCH AN0 AN1 CFG IDS MI RT SP ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 RSTK RSTKS RIMG RIMGS UAR SMF RFK FKB TRR RAF RA4 SPT16 S0SP UCH Lm SR CQ CW CKTIE bq BQI BQ1 BQ2 ZAP ZFPV ZFPB WC BITS CUR INB INR INL INAM INS INSHZ INX RIN TOP47 AF1 AF2 s' SQR S W h0 SAt SQ ZSR GZ SC LN WK CD WN RG BL WRb APt IV SH S16 SI SH47 SM PVI PVM WEQ WIV ZS56 ZS64 ZS72 ZS16 ZS40 ZS96 ZSMSG ZR1 ZR2 ZR3 ZR4 PV0 PV8 PVH SZP SZS SZW WS WW WZ APS APW ESB EWB EHD FPS FPW pS AS nS LS ES ESZ GW HSB BSI NBS ABKS N0S ATPS A16S R1S R2S bp BPI BP1 BP2 PV47 APV PVS PSHZ AWIN RPV RPVW RPV14 WBLK RMD RBT RBH RHV RWRF ZSH C0 C8m C88 SMD SBT CNI CAI CNO CAO NLT BS1 BS2 EMD EBT EHL EFL EWR EWB' EWBK SPH CKF PPV PS RZA RZF RS7 RSS INSb INPb LOS4 SZ04 RIMG4 RS0 RSL RLN RB64 mE SB F J jk y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 POST KC SBc SB32 FP F64 ABK FIN1 FIN2 HAE MIE RTE STE SZE GRE FKE AGE FRC SHC FRS CSV PLC BB FLB CF0 CF56 c0 c1 c2 c3 CBUF j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 SPL SPR SP24 SPR2 SP88 C80 C140 SHD SHV SMD8 KE CMD CHB CHV SZSE FSH BkS BsS BFS BflS AMF AMSB DSF DSB DPB RF64 RFS RSB mD y5' y6' y7' y13' y14' y15' y17' y20' y28' y29' y30' y31' MUD WMD MID md hd bt hv EDP CMDd CHBd CHVd RHVd KSD BkP BsP BFP BflP KDP CNID CAID CTID SZSD SZPE SZPD LEN INAM' INBD INSD RPV24 RPVS3 SP88D mS N y5'' y6'' y7'' y12'' y13'' y14'' y15'' y16'' y17'' y28'' y29'' y30'' y31'' MUS WMS MIS ESS RNN CHVs CNIs CAIs CTIs CSBs EPS RG1 EMDd MUDS WMDS NR32 HAS TRS SP24s Cfl CFLm KPF KSF CFLs CTOs KSS0 SZSs SZPs RFL mF y11F y13F MUF WMF MIF CSPF CS88F NBUF ESS4 ESm EFk EWRk ECk EWbk ESk EWk CK2 WN2 s3m z3 g3 ER EGS EGC WN3 EG3 EH.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
          intros d1 ps1 RNG1 ms1 POST1.
          unfold A_irwStmt.irw_post_curA in POST1. cbv beta iota zeta in POST1.
          destruct POST1 as (FPK1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                             & FR1 & fc1 & m1 & EMS1 & FRM1 & ED1 & HA1 & PSO1 & AEF1 & MI1 & RT1 & ST1 & SZ1 & FRK1
                             & RC1 & PRM1 & (st3 & W3 & h3 & SQ3 & SAt3 & ECH3) & CAR1 & _ & _ & CQ1 & CUK1).
          subst ms1.
          cbv beta.
          rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.ret_pc_even (addr! (AddrA.f_inflateSync + 0x4f8)) ltac:(clear; lia) eq_refl).
          rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.ZBridge.Z_to_bv_mod64 (zs_total_in z + N)).
          (* the facts of the call bullet this bullet needs again (that bullet's are local to it) *)
          pose proof (A_isyncKitA.munch_appI _ _ mE mS mF MUDS MUF) as MUEF. cbn [app] in MUEF.
          pose proof (wmono_trans psegs mE mS mF WMDS WMF) as WMEF.
          assert (WMTF : wmono psegs m mF)
            by (eapply wmono_trans; [exact (ShadowKitA.wmono_grow psegs m mE GRE)| exact WMEF]).
          pose proof SM as SM'. unfold amem_rng, SHB, HIGHMEM_LO in SM'.
          pose proof PVM as PVM'. unfold amem_rng, SHB, HIGHMEM_LO in PVM'.
          assert (AF2' : ABase.al_fake L + AFake_iface.FAKESZ <= ATOP) by (clear - AF2; unfold AFake_iface.FAKESZ in *; lia).
          (* ---- the reset's result, opened at S ---- *)
          pose proof SAt3 as (ZSRr & GZr & SCr & LNr & WKr & CDr & WNr & RGr & BLr & WRr & APr & IVr & SHr).
          pose proof IVr as (S16r & SIr & SH47r & SMr & PVIr & PVMr & WEQr & WIVr & _).
          pose proof ZSRr as (ZS56r & ZS64r & ZS72r & _ & ZS16r & ZS40r & _ & ZS96r & ZSMSGr & _ & ZR1r & ZR2r & ZR3r
                              & ZR4r & PV0r & PV8r & PVHr).
          pose proof SHr as (SZPr & SZSr & SZWr).
          pose proof WRr as (WSr & WWr & WZr).
          unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SZSr, WSr.
          pose proof (ZiSeqR.seqr_seq _ _ SQ3) as SQ3s.
          pose proof (seq_coreI _ _ SQ3s) as (EMDr & EBTr & EHDr & EFLr & EWRr & EWBr & EWKr).
          pose proof RGr as RGr0. unfold ZiRepA.isk_rangesA in RGr0.
          destruct RGr0 as (_ & _ & RWr0 & _ & _ & _ & _ & _ & RWB0 & _). pose proof (conj RWr0 RWB0) as RWRr.
          set (LBh1 := map to_ablock (LB ++ LibRepA.lremsA (A_irwStmt.ir2_frA (ZiSyncFinP.sync14_s ist 4) s3m) (d_blocks d) LBL)
                         ++ (FK ++ [FKB0 F])) in HA1.
          (* the struct's block after the reset: still a block of the list, so its footprint *)
          pose proof BLr as (GSr & GWr).
          destruct GSr as ([[pS3 AS3] nS3] & LSr & ESr & ESZr). cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA] in ESr, ESZr.
          unfold A_hookStmt.HOOK_HDR_A, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ESr, ESZr.
          assert (BSIr : In (to_ablock (pS3, AS3, nS3)) LBh1)
            by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact (bmapA_inI _ _ _ _ LSr)).
          pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ pS3 AS3 nS3 HA1 BSIr) as (_ & (ABKSr & N0Sr & ATPSr & A16Sr) & R1Sr & R2Sr & _).
          assert (RS7r : rng RNG1 S 7176) by (eapply rng_sub; [exact R1Sr| clear - ESr; lia| clear - ESZr; lia]).
          assert (RSSr : rng RNG1 (shadow_of S) 897).
          { eapply rng_sub; [exact R2Sr| |]; unfold shadow_of, SHB, AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF;
              clear - ESr ESZr A16Sr N0Sr ABKSr; unfold ABase.ablk, ABase.AIMG_HI in ABKSr; rewrite !Z.shiftr_div_pow2 by lia;
              dq_liaF. }
          (* the z_stream's block: in LB, kept *)
          destruct bq as [[pq aq] nq]. cbn [ab3_addr ab3_size fst snd] in BQ1, BQ2.
          assert (BPIr : In (to_ablock (pq, aq, nq)) LBh1)
            by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact BQI).
          pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ pq aq nq HA1 BPIr) as (_ & (ABKPr & N0Pr & ATPPr & A16Pr) & R1Pr & R2Pr & _).
          assert (RPVr : rng RNG1 pv 112) by (eapply rng_sub; [exact R1Pr| clear - BQ1; lia| clear - BQ2; lia]).
          assert (RPV14r : rng RNG1 (shadow_of pv) 14).
          { eapply rng_sub; [exact R2Pr| |]; unfold shadow_of, SHB, AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF;
              clear - BQ1 BQ2 A16Pr N0Pr ABKPr PV0 PV8; unfold ABase.ablk, ABase.AIMG_HI in ABKPr; rewrite !Z.shiftr_div_pow2 by lia;
              dq_liaF. }
          assert (RSBr : rng RNG1 SB 120).
          { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk L RNG RNG1 SB 120 FPK1 RSB).
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_atop. clear - SBc LOS LOA. lia. }
          (* the stack above SB across the call: client memory, outside the stream *)
          assert (NXS : forall a, lo <= a < SP -> ~ A_isyncStmt.isyncX Lm pv ist a).
          { intros a Ha [X|(b & blk & Hb & Lb & X)].
            - unfold LibRepA.fp_strmA in X. clear - X Ha PVS. lia.
            - pose proof (bmapA_inI _ _ _ _ Lb) as HB. destruct blk as [[pb ab] nb].
              assert (HBI : In (to_ablock (pb, ab, nb)) LB0)
                by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact HB).
              pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ pb ab nb HP HBI) as (_ & (_ & _ & ATb & _) & _).
              cbn [ab3_addr ab3_size fst snd] in X. clear - X Ha ATb LOA. lia. }
          assert (EIB : LibRepA.inf_blksA (ZiSyncFinP.sync14_s ist 4) = LibRepA.inf_blksA ist).
          { unfold LibRepA.inf_blksA, ZiSyncFinP.sync14_s. cbn [is_self_blk is_window_blk iset_have]. rewrite ESk, EWk.
            reflexivity. }
          assert (KST : forall a, SB <= a < SP -> m1 (Mem.wa a) = mF (Mem.wa a)).
          { intros a Ha. refine (proj1 (FRK1 a ltac:(clear - Ha SBc LOS LOA AL SPH; lia) _ _)).
            - left. rewrite unsigned_lit by (clear - SBc LOS LOA AL SPH; lia). clear - Ha SPH. lia.
            - rewrite EIB. exact (NXS a ltac:(clear - Ha SBc LOS; lia)). }
          assert (CSP1 : rw_cells psegs m1 (SB + 24) (A_isyncFoundA.found_spillsA S pv F (is_flags s') (zs_total_out z))).
          { eapply ZiRepLawsA.rw_cells_keepK; [exact CSPF|]. intros x Hx. apply KST.
            unfold A_isyncFoundA.found_spillsA in Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
            clear - Hx SBc LOS. lia. }
          assert (CS881 : rw_cells psegs m1 (SB + 88) [C8 (wz S)]).
          { eapply ZiRepLawsA.rw_cells_keepK; [exact CS88F|]. intros x Hx. apply KST.
            cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. clear - Hx SBc LOS. lia. }
          (* the struct's cells the tail reads, as the reset left them *)
          pose proof (ISLayout.isl_mode _ _ _ _ _ _ _ SCr) as CMDr. pose proof (ISLayout.isl_wrap _ _ _ _ _ _ _ SCr) as CWRr.
          pose proof (ISLayout.isl_flags _ _ _ _ _ _ _ SCr) as CFLr. pose proof (ISLayout.isl_wbits _ _ _ _ _ _ _ SCr) as CWBr.
          pose proof (ISLayout.isl_window _ _ _ _ _ _ _ SCr) as CWNr.
          cbn [is_mode is_wrap is_flags is_wbits iset_head ISLayout.q_window] in CMDr, CWRr, CFLr, CWBr, CWNr.
          assert (W3R : 0 <= W3 < 2 ^ 64).
          { destruct (Z.eq_dec W3 0) as [W0|WNZ]; [rewrite W0; clear; lia|].
            destruct (WIVr WNZ) as (WB3 & WL3 & _ & WH3 & WT3 & _).
            assert (LP3 : 0 < arr_len (is_window st3)) by (rewrite WL3; apply Z.pow_pos_nonneg; clear - WB3; lia). clear - WH3 WT3 LP3; lia. }
          assert (WZ3 : is_wbits st3 = 0 -> W3 = 0).
          { intros W0. apply (proj2 WEQr). rewrite EWKr. apply WN3. rewrite <- EWBr. exact W0. }
          to_evtF.
          (* FoundTail: + 0x4f8 .. + 0x61c *)
          eapply (A_isyncFoundA.isync_found_tailA_ok RNG1 FR1 fc1 _ m1 SB pv S F (is_flags s') (zs_total_out z));
            [ exact MI1 | exact S16 | exact SM | clear - SI; lia | exact PVM | exact PV0 | exact PV8 | exact APS | exact SB32
            | exact AMSB | clear - SBc LOS LOA AL; lia | exact DSB | exact DPB
            | exact CSP1 | exact CS881 | exact ZS16r | exact ZS40r
            | eapply A_isyncKitA.cell_rw_C4I; [exact CMDr| exact WSr| clear - S16; lia| clear - S16; lia]
            | eapply A_isyncKitA.cell_rw_C4I; [exact CWRr| exact WSr| clear - S16; lia| clear - S16; lia]
            | eapply A_isyncKitA.cell_rw_C4I; [exact CFLr| exact WSr| clear - S16; lia| clear - S16; lia]
            | eapply A_isyncKitA.cell_rw_C4I; [exact CWBr| exact WSr| clear - S16; lia| clear - S16; lia]
            | eapply A_isyncKitA.cell_rw_C8I; [exact CWNr| exact WSr| clear - S16; lia| clear - S16; lia]
            | exact RFL | exact ZR2 | apply Z.mod_pos_bound; clear; lia | exact (proj1 RWRr) | exact (proj2 RWRr) | exact W3R
            | exact WZ3
            | exact SZSr | exact SZPr | exact RS7r | exact RSSr | exact RPVr | exact RPV14r | exact RSBr | ].
          intros mT u1 u5 u6 u7 u12 u13 u14 u15 u16 u17 u20 u21 u22 u23 u28 u29 u30 u31 MUTt WMTt MITt CTIT CTOT CMDT CWRT CFLT CWBT.
          cbv beta.
          (* ---- the epilogue (A_isyncExitA, + 0x61c to the return, r = Z_OK) ---- *)
          assert (KF1 : forall a, 0 <= a < 2 ^ 64 ->
                    AMalloc_iface.aclient_addr CI LBh1 SB a ->
                    ~ A_isyncStmt.isyncX Lm pv ist a -> m1 (Mem.wa a) = mF (Mem.wa a)).
          { intros a Ha CA NX. refine (proj1 (FRK1 a Ha _ _)).
            - rewrite unsigned_lit by (clear - SBc LOS LOA AL SPH; lia). exact CA.
            - rewrite EIB. exact NX. }
          (* the stream (the z_stream, its blocks) apart from the fake frame and from the shadow region *)
          assert (NXF : forall a, (F <= a < F + 64 \/ (SHB <= a < HIGHMEM_LO)) -> ~ A_isyncStmt.isyncX Lm pv ist a).
          { intros a Ha [X|(b & blk & Hb & Lb & X)].
            - unfold LibRepA.fp_strmA in X. pose proof (BB bp BPI) as (_ & _ & BFp & _).
              unfold SHB, HIGHMEM_LO in Ha. clear - X Ha BFp BP1 BP2 PVM'. lia.
            - pose proof (bmapA_inI _ _ _ _ Lb) as HB. destruct blk as [[pb ab] nb].
              assert (HBI : In (to_ablock (pb, ab, nb)) LB0)
                by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact HB).
              pose proof (BB _ HBI) as (BKb & _ & BFb & _).
              cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd] in BKb, BFb. cbn [ab3_addr ab3_size fst snd] in X.
              unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in BKb. unfold SHB, HIGHMEM_LO in Ha.
              pose proof (@ATOP_hi rc) as AHx. clear - X Ha BKb BFb AHx. lia. }
          assert (KFF : forall x, F <= x < F + 64 -> m1 (Mem.wa x) = mF (Mem.wa x)).
          { intros x Hx. apply KF1; [clear - Hx FP ABK AF1 AF2' AL AH; unfold AFake_iface.FAKESZ in *; lia| |].
            - right; right; left. exists (FKB0 F). split; [apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
              cbn [ABase.ab_addr ABase.ab_size]. unfold AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. exact Hx.
            - apply NXF. left. exact Hx. }
          assert (KFS : forall x, Z.shiftr F 3 + 2147450880 <= x < Z.shiftr F 3 + 2147450880 + 8 ->
                          m1 (Mem.wa x) = mF (Mem.wa x)).
          { intros x Hx. rewrite Z.shiftr_div_pow2 in Hx by (clear - FP; lia). change (2 ^ 3) with 8 in Hx.
            apply KF1; [clear - Hx FP ABK AF1 AF2' AL AH; unfold AFake_iface.FAKESZ in *; dq_liaF| |].
            - right; right; right. exists (8 * (x - 2147450880)). split.
              + right; right. exists 0, F, (AFake_iface.fk_fsize 0). split; [apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
                unfold AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. clear - Hx FP F64. dq_liaF.
              + unfold AsanEmbed.shad, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by (clear - Hx FP; dq_liaF).
                change (2 ^ 3) with 8. rewrite Z.mul_comm, Z.div_mul by (clear; lia). clear; lia.
            - apply NXF. right. unfold SHB, HIGHMEM_LO. clear - Hx FP ABK AF1 AF2' AL AH. unfold AFake_iface.FAKESZ in *.
              dq_liaF. }
          pose proof (wmono_trans psegs mE mS mF WMDS WMF) as WMEF'.
          assert (TRF : forall A cs, rw_cells psegs mE A cs ->
                          disjoint_from [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160);
                                         (S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96); (SB + 24, SB + 88)]
                            A (Z.of_nat (cells_size cs)) ->
                          (forall x, A <= x < A + Z.of_nat (cells_size cs) -> m1 (Mem.wa x) = mF (Mem.wa x)) ->
                          disjoint_from [(pv + 16, pv + 24); (pv + 40, pv + 48); (S + 8, S + 12); (S + 16, S + 20);
                                         (S + 28, S + 32); (S + 68, S + 72)] A (Z.of_nat (cells_size cs)) ->
                          rw_cells psegs mT A cs).
          { intros A cs H D1 K D2. eapply rw_cells_transport; [| exact MUTt| exact WMTt| exact D2].
            eapply ZiRepLawsA.rw_cells_keepK; [exact (rw_cells_transport psegs _ mE mF A cs H MUEF WMEF' D1)|].
            intros x Hx. exact (K x Hx). }
          pose proof (BB _ BSI) as (_ & _ & BFS' & _). cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd] in BFS'.
          pose proof (BB bp BPI) as (_ & _ & BFP' & _).
          assert (CF0t : rw_cells psegs mT F [C8 (wz 1102416563)]).
          { apply TRF; [exact CF0| | |].
            - cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
              clear - ABK AL LOA SBc LOS BFS' ES ESZ BFP' BP1 BP2. repeat split; try exact I; lia.
            - intros x Hx. apply KFF. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. clear - Hx. lia.
            - cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
              clear - BFS' ES ESZ BFP' BP1 BP2. repeat split; try exact I; lia. }
          assert (CF56t : rw_cells psegs mT (F + 56) [C8 (wz (AFake_iface.fflag L 0 F))]).
          { apply TRF; [exact CF56| | |].
            - cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
              clear - ABK AL LOA SBc LOS BFS' ES ESZ BFP' BP1 BP2. repeat split; try exact I; lia.
            - intros x Hx. apply KFF. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. clear - Hx. lia.
            - cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
              clear - BFS' ES ESZ BFP' BP1 BP2. repeat split; try exact I; lia. }
          assert (SHCt : rw_cells psegs mT (Z.shiftr F 3 + 2147450880)
                           [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
                            C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]).
          { apply TRF; [exact SHC| | |].
            - cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
              pose proof SM as SM''. unfold amem_rng, SHB, HIGHMEM_LO in SM''. unfold HIGHMEM_LO in LOH.
              clear - ABK AL AH LOA LOH SBc LOS SM'' PVM' FP SPH. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
              repeat split; try exact I; dq_liaF.
            - intros x Hx. apply KFS. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. clear - Hx. lia.
            - cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
              pose proof SM as SM''. unfold amem_rng, SHB, HIGHMEM_LO in SM''.
              clear - ABK AL AH LOA SM'' PVM' FP SPH. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
              repeat split; try exact I; dq_liaF. }
          assert (CSVt : rw_cells psegs mT (SP - 104)
                           [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
          { apply TRF; [exact CSV| | |].
            - cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
              clear - ABK AL LOA SBc LOS ES ESZ ATPS PVS. repeat split; try exact I; lia.
            - intros x Hx. apply KST. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
              clear - Hx SBc. lia.
            - cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
              clear - ABK AL LOA SBc LOS ES ESZ ATPS PVS. repeat split; try exact I; lia. }
          (* the footprint after the reset: the frame, its shadow and the stack are apart from the free's zone *)
          assert (RF64r : rng RNG1 F 64).
          { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk L RNG RNG1 F 64 FPK1 RF64).
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_ablk. exact ABK. }
          assert (RFSr : rng RNG1 (Z.shiftr F 3 + 2147450880) 8).
          { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk L RNG RNG1 _ 8 FPK1 RFS).
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_fake; unfold AsanEmbed.shad, AsanEmbed.ASHOFF;
              rewrite !Z.shiftr_div_pow2 by (clear - FP AF1 AF2' AL; unfold AFake_iface.FAKESZ in *; lia); change (2 ^ 3) with 8;
              clear - FP F64 FIN1 FIN2 AF1 AF2' AL; unfold AFake_iface.FAKESZ in *; dq_liaF. }
          assert (RSAr : rng RNG1 (SP - 224) 224).
          { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk L RNG RNG1 _ 224 FPK1);
              [eapply rng_sub; [exact RSTK| clear - LOS; lia| clear - LOS SPT; lia]|].
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_atop. clear - LOS LOA. lia. }
          (* the heap at mT: the frame moved back to the front, the tail's stores are client memory *)
          set (LB1 := map to_ablock (LB ++ LibRepA.lremsA (A_irwStmt.ir2_frA (ZiSyncFinP.sync14_s ist 4) s3m) (d_blocks d) LBL)
                        ++ FK) in *.
          assert (HA1' : AHEAPa L RNG1 (psa_m ps1) (FKB0 F :: LB1) m1).
          { apply (AMalloc_iface.AI_perm AI L RNG1 (psa_m ps1) LBh1); [| exact HA1].
            unfold LBh1, LB1. rewrite app_assoc. symmetry. apply Permutation_cons_append. }
          assert (HAT : AHEAPa L RNG1 (psa_m ps1) (FKB0 F :: LB1) mT).
          { refine (AMalloc_iface.AI_frame AI L RNG1 (psa_m ps1) _ m1 mT _ HA1' MUTt WMTt _).
            constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]]];
              cbn [fst snd]; unfold AMalloc_iface.aclient_range, AMalloc_iface.aclient_app_range.
            1-2: right; left; exists (to_ablock (pq, aq, nq)); split;
                   [right; apply in_or_app; left; apply in_map; apply in_or_app; left; exact BQI|];
                 cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]; clear - BQ1 BQ2; lia.
            all: right; left; exists (to_ablock (pS3, AS3, nS3)); split;
                   [right; apply in_or_app; left; apply in_map; apply in_or_app; right; exact (bmapA_inI _ _ _ _ LSr)|];
                 cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]; clear - ESr ESZr; lia. }
          to_evtF.
          refine (A_isyncExitA.isync_exitA_ok AI FREL FFA L RNG1 (psa_m ps1) LB1 mT FR1 fc1 _ SP F 0 (wz 1102416563)
                    (Z_to_bv 8 (-15)) (Z_to_bv 8 (-15)) (Z_to_bv 8 (-15)) (Z_to_bv 8 (-15)) (Z_to_bv 8 4)
                    (Z_to_bv 8 (-13)) (Z_to_bv 8 (-13)) (Z_to_bv 8 (-13))
                    ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    HAT MITt FP F64 ABK ltac:(clear - LOA LOS; lia) SPH SP16 ltac:(clear; lia) CF0t CF56t SHCt CSVt
                    RF64r RFSr RSAr _).
          intros mX x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 HAX MIX WMX MUX.
          cbv beta.
          apply (zliftD_noHookA RNG1 _ d1 (ZiSyncFinP.sync14_fin (is_flags (ZiSyncLemP.pre_sync ist)) s3m,
                    ZIface.mkZRet N [] (ZiSyncFinP.sync14_zfin (ZiSyncFinP.sync14_z z N) z3) Z_OK) ps1 _ _); [reflexivity|].
          apply evtF_done.
          (* ---- the post ---- *)
          exact (isync_postA L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv inp no ao inb z ist HP RSVOK HKCI LBR AEF SCH AN0 AN1 CFG IDS MI RT SP ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 RSTK RSTKS RIMG RIMGS UAR SMF RFK FKB TRR RAF RA4 SPT16 S0SP UCH SR CQ CW CKTIE pq aq nq BQI BQ1 BQ2 ZAP ZFPV ZFPB WC BITS CUR INB INR INL INAM INS INSHZ INX RIN TOP47 AF1 AF2 s' SQR S W h0 SAt SQ ZSR GZ SC LN WK CD WN RG BL WRb APt IV SH S16 SI SH47 SM PVI PVM WEQ WIV ZS56 ZS64 ZS72 ZS16 ZS40 ZS96 ZSMSG ZR1 ZR2 ZR3 ZR4 PV0 PV8 PVH SZP SZS SZW WS WW WZ APS APW ESB EWB EHD FPS FPW pS AS nS LS ES ESZ GW HSB BSI NBS ABKS N0S ATPS A16S R1S R2S bp BPI BP1 BP2 PV47 APV PVS PSHZ AWIN RPV RPVW RPV14 WBLK RMD RBT RBH RHV RWRF ZSH C0 C8m C88 SMD SBT CNI CAI CNO CAO NLT BS1 BS2 EMD EBT EHL EFL EWR EWB' EWBK SPH CKF PPV PS RZA RZF RS7 RSS INSb INPb LOS4 SZ04 RIMG4 RS0 RSL RLN RB64 mE SB F J jk y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 POST KC SBc SB32 FP F64 ABK FIN1 FIN2 HAE MIE RTE STE SZE GRE FKE AGE FRC SHC FRS CSV PLC BB FLB CF0 CF56 c0 c1 c2 c3 CBUF j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 SPL SPR SP24 SPR2 SP88 C80 C140 SHD SHV SMD8 KE CMD CHB CHV SZSE FSH BkS BsS BFS BflS AMF AMSB DSF DSB DPB RF64 RFS RSB mD y5' y6' y7' y13' y14' y15' y17' y20' y28' y29' y30' y31' MUD WMD MID md hd bt hv EDP CMDd CHBd CHVd RHVd KSD BkP BsP BFP BflP KDP CNID CAID CTID SZSD SZPE SZPD LEN INAM' INBD INSD RPV24 RPVS3 SP88D mS N y5'' y6'' y7'' y12'' y13'' y14'' y15'' y16'' y17'' y28'' y29'' y30'' y31'' MUS WMS MIS ESS RNN CHVs CNIs CAIs CTIs CSBs EPS RG1 EMDd MUDS WMDS NR32 HAS TRS SP24s Cfl CFLm KPF KSF CFLs CTOs KSS0 SZSs SZPs RFL mF y11F y13F MUF WMF MIF CSPF CS88F NBUF ESS4 ESm EFk EWRk ECk EWbk ESk EWk CK2 WN2 s3m z3 g3 ER EGS EGC WN3 EG3 EH d1 ps1 RNG1 FPK1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR1 fc1 m1 FRM1 ED1 HA1 PSO1 AEF1 MI1 RT1 ST1 SZ1 FRK1 RC1 PRM1 st3 W3 h3 SQ3 SAt3 ECH3 CAR1 CQ1 CUK1 MUEF WMEF WMTF SM' PVM' AF2' ZSRr GZr SCr LNr WKr CDr WNr RGr BLr WRr APr IVr SHr S16r SIr SH47r SMr PVIr PVMr WEQr WIVr ZS56r ZS64r ZS72r ZS16r ZS40r ZS96r ZSMSGr ZR1r ZR2r ZR3r ZR4r PV0r PV8r PVHr SZPr SZSr SZWr WSr WWr WZr SQ3s EMDr EBTr EHDr EFLr EWRr EWBr EWKr RWr0 RWB0 RWRr pS3 AS3 nS3 LSr ESr ESZr GWr BSIr ABKSr N0Sr ATPSr A16Sr R1Sr R2Sr RS7r RSSr BPIr ABKPr N0Pr ATPPr A16Pr R1Pr R2Pr RPVr RPV14r RSBr NXS EIB KST CSP1 CS881 CMDr CWRr CFLr CWBr CWNr W3R WZ3 mT u1 u5 u6 u7 u12 u13 u14 u15 u16 u17 u20 u21 u22 u23 u28 u29 u30 u31 MUTt WMTt MITt CTIT CTOT CMDT CWRT CFLT CWBT KF1 NXF KFF KFS WMEF' TRF BFS' BFP' CF0t CF56t SHCt CSVt RF64r RFSr RSAr HA1' HAT mX x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 HAX MIX WMX MUX).
  Qed.

  (**                 (speed edition): a Qed cut of isync_okA; the statement is the proof state there (printed by
      a       build), its proof the original tactics *)
  Lemma isync_nfoundA :
    forall (L : alayout),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (LB LBL : list ablk3),
    forall (FK : list ablock),
    forall (HA : Z -> option Z),
    forall (m : mem),
    forall (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo pv inp no ao : Z),
    forall (inb : list Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    let LB0 : list ablock := map to_ablock (LB ++ LBL) ++ FK in
    forall (HP : AHEAPa L RNG (psa_m s) LB0 m),
    forall (RSVOK : AMalloc_iface.aresv_ok L RESV),
    forall (HKCI : A_hookStmt.hook_ciA CI),
    forall (LBR : LibRepA.lbl_relA (d_blocks d) LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (MI : mem_inv psegs m),
    forall (RT : RtCellsA.rt_cellsA m),
    forall (SP : Z),
    forall (ST : stk psegs m lo SP),
    forall (LOA : ATOP + 4096 <= lo),
    forall (LOH : HIGHMEM_LO <= lo),
    forall (LOS : lo + (224 + 32 + (144 + 8192)) <= SP),
    forall (SPT : SP <= ABase.al_top L),
    forall (SP16 : SP mod 16 = 0),
    forall (SZ0 : stk_shz0 psegs m SP (224 + 32 + (144 + 8192))),
    forall (RA2 : bv_unsigned ra mod 2 = 0),
    forall (FRM0 : frm0 fc),
    forall (RSTK : rng RNG lo (ABase.al_top L - lo)),
    forall (RSTKS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo)),
    forall (RIMG : rng RNG AddrA.seg0_lo (AddrA.seg3_hi - AddrA.seg0_lo)),
    forall (RIMGS : rng RNG (shadow_of AddrA.seg0_lo) (shadow_of AddrA.seg3_hi - shadow_of AddrA.seg0_lo)),
    forall (UAR : uar_on psegs m),
    forall (SMF : FrameOccA.sm_free L LB0 0),
    forall (RFK : AFake_iface.afake_rng L RNG),
    forall (FKB : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
    forall (TRR : In [ABase.AFREE_PC; A_irStmt.A_IR_RA_ZF] (ABase.al_U L)),
    forall (RAF : bv_unsigned ra <> ABase.AFREE_PC),
    forall (RA4 : 4096 <= bv_unsigned ra),
    forall (SPT16 : SP + 16 < ABase.al_top L),
    forall (S0SP : SP < bv_unsigned s0 -> SP + 16 <= bv_unsigned s0),
    forall (UCH : exists CT : list Z, ABase.uchain m (ABase.al_top L) ABase.AFREE_PC SP (bv_unsigned s0) (ABase.UDEPTH - 1) CT /\ In ([ABase.AFREE_PC; A_isyncStmt.A_ISYNC_RA_ZF; bv_unsigned ra] ++ CT) (ABase.al_U L)),
    let Lm : N -> option ablk3 := LibRepA.bmapA (d_blocks d) LBL in
    forall (SR : ZiRepA.srep_infA m Lm HA pv z ist),
    forall (CQ : InflateCarReq.CARq ist),
    forall (CW : InflateCarReq.CARw ist),
    forall (CKTIE : is_wrap ist = 0 -> is_flags ist = -1),
    forall (bq : ablk3),
    forall (BQI : In bq LB),
    forall (BQ1 : ab3_addr bq <= pv),
    forall (BQ2 : pv + 112 <= ab3_addr bq + ab3_size bq),
    forall (ZAP : forall x : Z * Z, In x (A_irwStmt.strm_ivlsIA Lm pv ist) -> x.1 >= bv_unsigned (wz SP) \/ x.2 <= lo),
    forall (ZFPV : A_irwStmt.slice_okIA RNG m pv 112),
    forall (ZFPB : forall (b : N) (blk : ablk3), In b (LibRepA.inf_blksA ist) -> Lm b = Some blk -> A_irwStmt.slice_okIA RNG m (ab3_addr blk) (ab3_size blk)),
    forall (WC : InflateInvW.WCL ist),
    forall (BITS : is_bits ist < 40),
    forall (CUR : A_isyncStmt.zi_cursorsA m pv inp (zlength inb) no ao),
    forall (INB : bytes_at psegs m inp (to_bytes inb)),
    forall (INR : Forall (fun b : Z => 0 <= b < 256) inb),
    forall (INL : zlength inb < 2 ^ 32),
    forall (INAM : amem_rng inp (zlength inb)),
    forall (INS : inp + zlength inb <= lo \/ SP <= inp),
    forall (INSHZ : 0 < zlength inb -> shz psegs m inp (zlength inb) /\ A_isyncStmt.in_heap_listIA LB0 inp (zlength inb)),
    forall (INX : forall a : Z, inp <= a < inp + zlength inb -> ~ A_isyncStmt.isyncX Lm pv ist a),
    forall (RIN : 0 < zlength inb -> rng RNG inp (zlength inb) /\ rng RNG (shadow_of inp) (Z.of_nat (nshz inp (zlength inb)))),
    forall (TOP47 : ABase.al_top L <= 2 ^ 47),
    forall (AF1 : ABase.AIMG_HI <= ABase.al_fake L),
    forall (AF2 : ABase.al_fake L + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) <= ATOP),
    forall (s' : inflate_state),
    forall (SQR : ZiSeqR.SEQr ist s'),
    forall (S W h0 : Z),
    forall (SAt : ZiRepA.srep_infA_at_hz ZA0 ZF0 (ZRepA.hka_hdr ZRepA.HKA_FA) m Lm HA pv z s' S W h0),
    forall (SQ : InflateIeq.SEQ ist s'),
    forall (ZSR : ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m pv S z),
    forall (GZ : ZRepA.gzh_addrA HA (is_head s') h0),
    forall (SC : ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head s' h0)),
    forall (LN : MemRel.cells Segs6a.s6a_segs m (S + 168) 2 2 320 (arr_get (is_lens s'))),
    forall (WK : MemRel.cells Segs6a.s6a_segs m (S + 808) 2 2 288 (arr_get (is_work s'))),
    forall (CD : MemRel.cells Segs6a.s6a_segs m (S + 1384) 4 4 1444 (arr_get (is_codes s'))),
    forall (WN : W <> 0 -> MemRel.cells Segs6a.s6a_segs m W 1 1 (arr_len (is_window s')) (arr_get (is_window s'))),
    forall (RG : ZiRepA.isk_rangesA s'),
    forall (BL : ZiRepA.isk_blocksA (ZRepA.hka_hdr ZRepA.HKA_FA) Lm s' S W),
    forall (WRb : ZiRepA.isk_wrA m s' S W pv),
    forall (APt : ZiRepA.isk_apartA pv S W s'),
    forall (IV : ZiRepA.isk_invA s' S W pv),
    forall (SH : ZiRepA.isk_shA m s' S W pv),
    forall (S16 : S mod 16 = 0),
    forall (SI : AddrA.seg3_hi <= S),
    forall (SH47 : S + 7176 <= 2 ^ 47),
    forall (SM : amem_rng S 7176),
    forall (PVI : AddrA.seg3_hi <= pv),
    forall (PVM : amem_rng pv 112),
    forall (WEQ : W = 0 <-> is_window_blk s' = None),
    forall (WIV : W <> 0 -> 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ W mod 16 = 0 /\ AddrA.seg3_hi <= W /\ W + arr_len (is_window s') <= 2 ^ 47 /\ amem_rng W (arr_len (is_window s'))),
    forall (ZS56 : rw_cells psegs m (pv + 56) [C8 (wz S)]),
    forall (ZS64 : rw_cells psegs m (pv + 64) [C8 (wz ZA0)]),
    forall (ZS72 : rw_cells psegs m (pv + 72) [C8 (wz ZF0)]),
    forall (ZS16 : rw_cells psegs m (pv + 16) [C8 (wz (zs_total_in z))]),
    forall (ZS40 : rw_cells psegs m (pv + 40) [C8 (wz (zs_total_out z))]),
    forall (ZS96 : rw_cells psegs m (pv + 96) [C8 (wz (zs_adler z))]),
    forall (ZSMSG : exists ma : Z, ZiRepA.zmsg_infA (zs_msg z) ma /\ rw_cells psegs m (pv + 48) [C8 (wz ma)]),
    forall (ZR1 : 0 <= zs_total_in z < 2 ^ 64),
    forall (ZR2 : 0 <= zs_total_out z < 2 ^ 64),
    forall (ZR3 : 0 <= zs_adler z < 2 ^ 64),
    forall (ZR4 : - 2 ^ 31 <= zs_data_type z < 2 ^ 31),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
    forall (SZP : shz0 psegs m pv 112),
    forall (SZS : shz0 psegs m S 7176),
    forall (SZW : W <> 0 -> shz psegs m W (arr_len (is_window s'))),
    forall (WS : wr_at psegs m S 7176),
    forall (WW : W <> 0 -> wr_at psegs m W (arr_len (is_window s'))),
    forall (WZ : wr_at psegs m pv 112),
    forall (APS : pv + 112 <= S \/ S + 7176 <= pv),
    forall (APW : W <> 0 -> (pv + 112 <= W \/ W + arr_len (is_window s') <= pv) /\ (S + 7176 <= W \/ W + arr_len (is_window s') <= S)),
    forall (ESB : is_self_blk s' = is_self_blk ist),
    forall (EWB : is_window_blk s' = is_window_blk ist),
    forall (EHD : is_head s' = is_head ist),
    forall (FPS : forall a : Z, S <= a < S + 7176 -> LibRepA.fp_blksA Lm (LibRepA.inf_blksA ist) a),
    forall (FPW : W <> 0 -> forall a : Z, W <= a < W + arr_len (is_window s') -> LibRepA.fp_blksA Lm (LibRepA.inf_blksA ist) a),
    forall (pS : aptrA),
    forall (AS nS : Z),
    forall (LS : Lm (is_self_blk s') = Some (pS, AS, nS)),
    forall (ES : S = AS + 32),
    forall (ESZ : S + 7176 <= AS + nS),
    forall (GW : ZRepA.ogrant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) Lm (is_window_blk s') W (arr_len (is_window s'))),
    forall (HSB : In (pS, AS, nS) LBL),
    forall (BSI : In (to_ablock (pS, AS, nS)) LB0),
    forall (NBS : 1 <= nS <= ABase.AREQMAX),
    forall (ABKS : ABase.ablk AS (AS + nS)),
    forall (N0S : 0 <= nS),
    forall (ATPS : AS + nS <= ATOP),
    forall (A16S : AS mod 16 = 0),
    forall (R1S : rng RNG AS nS),
    forall (R2S : rng RNG (AsanEmbed.shad AS) (AsanEmbed.shlen (nS + 7))),
    forall (bp : ablock),
    forall (BPI : In bp LB0),
    forall (BP1 : ABase.ab_addr bp <= pv),
    forall (BP2 : pv + 112 <= ABase.ab_addr bp + ABase.ab_size bp),
    forall (PV47 : pv + 112 <= 2 ^ 47),
    forall (APV : pv >= SP \/ pv + 112 <= lo),
    forall (PVS : pv + 112 <= lo \/ SP <= pv),
    forall (PSHZ : shz psegs m pv 112),
    forall (AWIN : Callee6a.asan_win m pv 112),
    forall (RPV : rng RNG pv 112),
    forall (RPVW : CalleeF6a.win_shad_rng RNG pv 112),
    forall (RPV14 : rng RNG (shadow_of pv) 14),
    forall (WBLK : W <> 0 -> exists (pW : aptrA) (AW nW : Z), In {| ABase.ab_kind := ABase.ABHeap pW; ABase.ab_addr := AW; ABase.ab_size := nW |} LB0 /\ AW <= W /\ W + arr_len (is_window s') <= AW + nW),
    forall (RMD : 16180 <= is_mode s' <= 16211),
    forall (RBT : 0 <= is_bits s' < 2 ^ 32 /\ is_bits s' < 64),
    forall (RBH : 0 <= is_hold s' < 2 ^ is_bits s'),
    forall (RHV : 0 <= is_have s' < 2 ^ 32),
    forall (RWRF : - 2 ^ 31 <= is_wrap s' < 2 ^ 31 /\ - 2 ^ 31 <= is_flags s' < 2 ^ 31 /\ 0 <= is_wbits s' < 2 ^ 32),
    forall (ZSH : rw_cells psegs m (pv + 56) [C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)]),
    forall (C0 : MemRel.cell Segs6a.s6a_segs m S 8 pv),
    forall (C8m : MemRel.cell Segs6a.s6a_segs m (S + 8) 4 (is_mode s')),
    forall (C88 : MemRel.cell Segs6a.s6a_segs m (S + 104) 4 (is_bits s')),
    forall (SMD : rw_cells psegs m S [C8 (wz pv); C4 (wz (is_mode s'))]),
    forall (SBT : rw_cells psegs m (S + 104) [C4 (wz (is_bits s'))]),
    forall (CNI : rw_cells psegs m pv [C8 (wz inp)]),
    forall (CAI : rw_cells psegs m (pv + 8) [C4 (wz (zlength inb))]),
    forall (CNO : rw_cells psegs m (pv + 24) [C8 (wz no)]),
    forall (CAO : rw_cells psegs m (pv + 32) [C4 (wz ao)]),
    forall (NLT : 0 <= zlength inb),
    forall (BS1 : ABase.ab_addr (to_ablock (pS, AS, nS)) <= S),
    forall (BS2 : S + 7176 <= ABase.ab_addr (to_ablock (pS, AS, nS)) + ABase.ab_size (to_ablock (pS, AS, nS))),
    forall (EMD : is_mode s' = is_mode ist),
    forall (EBT : is_bits s' = is_bits ist),
    forall (EHL : is_hold s' = is_hold ist),
    forall (EFL : is_flags s' = is_flags ist),
    forall (EWR : is_wrap s' = is_wrap ist),
    forall (EWB' : is_wbits s' = is_wbits ist),
    forall (EWBK : is_window_blk s' = is_window_blk ist),
    forall (SPH : SP <= 2 ^ 47),
    forall (CKF : Inflate.inflateStateCheck ist = false),
    forall (PPV : forall x : Z, pv <= x < pv + 112 -> A_isyncStmt.isyncX Lm pv ist x),
    forall (PS : forall x : Z, S <= x < S + 7176 -> A_isyncStmt.isyncX Lm pv ist x),
    forall (RZA : 0 < ZA0 < 2 ^ 64),
    forall (RZF : 0 < ZF0 < 2 ^ 64),
    forall (RS7 : rng RNG S 7176),
    forall (RSS : rng RNG (shadow_of S) 897),
    forall (INSb : forall x : Z, S <= x < S + 7176 -> ABase.in_block LB0 x),
    forall (INPb : forall x : Z, pv <= x < pv + 112 -> ABase.in_block LB0 x),
    forall (LOS4 : lo + 4352 <= SP),
    forall (SZ04 : stk_shz0 psegs m SP 4352),
    forall (RIMG4 : rng RNG AddrA.seg0_lo (AddrA.seg3_hi - AddrA.seg0_lo)),
    forall (RS0 : 0 < S),
    forall (RSL : S + 7176 <= lo \/ SP <= S),
    forall (RLN : 0 <= zlength inb < 2 ^ 32),
    forall (RB64 : 0 <= is_bits s' < 64),
    forall (mE : mem),
    forall (SB F : Z),
    forall (J jk : list byte),
    forall (y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 : word),
    forall (POST : A_isyncEntA.isync_ent_postA AI L RNG (psa_m s) LB0 m mE SP lo SB F J jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11),
    forall (KC : zlength inb <> 0 \/ 8 <= is_bits s'),
    forall (SBc : SB = SP - 224 \/ SB = SP - 240),
    forall (SB32 : SB mod 32 = 0),
    forall (FP : 0 < F),
    forall (F64 : F mod 64 = 0),
    forall (ABK : AddrA.seg3_hi <= F /\ F + 64 <= (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KLOW - 4096)) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= F /\ F + 64 <= ATOP),
    forall (FIN1 : ABase.al_fake L <= F),
    forall (FIN2 : F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ),
    forall (HAE : AHEAPa L RNG (psa_m s) (FKB0 F :: LB0) mE),
    forall (MIE : mem_inv psegs mE),
    forall (RTE : RtCellsA.rt_cellsA mE),
    forall (STE : stk psegs mE lo (SP - 256)),
    forall (SZE : stk_shz0 psegs mE SB 4096),
    forall (GRE : forall x : word, m x <> None -> mE x <> None),
    forall (FKE : FrameA.fk_keep LB0 m mE),
    forall (AGE : MemRel.agree_out (FrameA.fake_out L ++ stk_out SB 4096 ++ [(SP - 256, 256)]) m mE),
    forall (FRC : rw_cells psegs mE F [C8 (wz 1102416563); C8 (wz AddrA.a_inflateSync_3); C8 (wz AddrA.f_inflateSync); CB 32 jk; C8 (wz (AFake_iface.fflag L 0 F))]),
    forall (SHC : rw_cells psegs mE ((Z.shiftr F 3) + 2147450880) [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]),
    forall (FRS : rw_cells psegs mE SB [CB 112 J; C8 (wz F)]),
    forall (CSV : rw_cells psegs mE (SP - 104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (PLC : A_isyncCloseA.placeA AI L LB0 F (AFake_iface.fflag L 0 F)),
    forall (BB : forall b : ablock, In b LB0 -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b) /\ 0 <= ABase.ab_size b /\ (ABase.ab_addr b + ABase.ab_size b <= F \/ F + 64 <= ABase.ab_addr b) /\ (AFake_iface.fflag L 0 F + 1 <= ABase.ab_addr b \/ ABase.ab_addr b + ABase.ab_size b <= AFake_iface.fflag L 0 F)),
    forall (FLB : AddrA.seg3_hi <= AFake_iface.fflag L 0 F /\ AFake_iface.fflag L 0 F + 1 <= (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KLOW - 4096)) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= AFake_iface.fflag L 0 F /\ AFake_iface.fflag L 0 F + 1 <= ATOP),
    forall (CF0 : rw_cells psegs mE F [C8 (wz 1102416563)]),
    forall (CF56 : rw_cells psegs mE (F + 56) [C8 (wz (AFake_iface.fflag L 0 F))]),
    forall (c0 c1 c2 c3 : byte),
    forall (CBUF : rw_cells psegs mE (F + 32) [C1 c0; C1 c1; C1 c2; C1 c3]),
    forall (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 : word),
    forall (SPL : rw_cells psegs mE SB [C8 j0; C8 j1; C8 j2; C8 j3; C8 j4; C8 j5; C8 j6; C8 j7; C8 j8; C8 j9; C8 j10; C8 j11; C8 j12; C8 j13; C8 (wz F)]),
    forall (SPR : rw_cells psegs mE (SB + 24) [C8 j3; C8 j4; C8 j5; C8 j6; C8 j7; C8 j8; C8 j9; C8 j10; C8 j11; C8 j12; C8 j13; C8 (wz F)]),
    forall (SP24 : rw_cells psegs mE (SB + 24) [C8 j3; C8 j4; C8 j5; C8 j6; C8 j7; C8 j8; C8 j9; C8 j10]),
    forall (SPR2 : rw_cells psegs mE (SB + 88) [C8 j11; C8 j12; C8 j13; C8 (wz F)]),
    forall (SP88 : rw_cells psegs mE (SB + 88) [C8 j11]),
    forall (C80 : MemRel.cell Segs6a.s6a_segs m (S + 96) 8 (is_hold s')),
    forall (C140 : MemRel.cell Segs6a.s6a_segs m (S + 156) 4 (is_have s')),
    forall (SHD : rw_cells psegs m (S + 96) [C8 (wz (is_hold s')); C4 (wz (is_bits s'))]),
    forall (SHV : rw_cells psegs m (S + 156) [C4 (wz (is_have s'))]),
    forall (SMD8 : rw_cells psegs m (S + 8) [C4 (wz (is_mode s'))]),
    forall (KE : forall (A : Z) (cs : list cell), rw_cells psegs m A cs -> (forall i : nat, (i < cells_size cs)%nat -> ABase.in_block LB0 (A + Z.of_nat i)) -> rw_cells psegs mE A cs),
    forall (CMD : rw_cells psegs mE (S + 8) [C4 (wz (is_mode s'))]),
    forall (CHB : rw_cells psegs mE (S + 96) [C8 (wz (is_hold s')); C4 (wz (is_bits s'))]),
    forall (CHV : rw_cells psegs mE (S + 156) [C4 (wz (is_have s'))]),
    forall (SZSE : shz0 psegs mE S 7176),
    forall (FSH : u8ro psegs mE (shadow_of F) A_isyncDrainA.frame_shA),
    forall (BkS : AddrA.seg3_hi <= AS /\ AS + nS <= (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KLOW - 4096)) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= AS /\ AS + nS <= ATOP),
    forall (BsS : 0 <= nS),
    forall (BFS : AS + nS <= F \/ F + 64 <= AS),
    forall (BflS : AFake_iface.fflag L 0 F + 1 <= AS \/ AS + nS <= AFake_iface.fflag L 0 F),
    forall (AMF : amem_rng F 64),
    forall (AMSB : amem_rng SB 120),
    forall (DSF : S + 7176 <= F \/ F + 64 <= S),
    forall (DSB : S + 7176 <= SB \/ SB + 120 <= S),
    forall (DPB : pv + 112 <= SB \/ SB + 120 <= pv),
    forall (RF64 : rng RNG F 64),
    forall (RFS : rng RNG ((Z.shiftr F 3) + 2147450880) 8),
    forall (RSB : rng RNG SB 120),
    forall (mD : mem),
    forall (y5' y6' y7' y13' y14' y15' y17' y20' y28' y29' y30' y31' : word),
    forall (MUD : munch [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] mE mD),
    forall (WMD : wmono psegs mE mD),
    forall (MID : mem_inv psegs mD),
    forall (md hd bt hv : Z),
    forall (EDP : A_isyncDrainA.drain_postA (is_mode s') (is_bits s') (is_hold s') (is_have s') = (md, hd, bt, hv)),
    forall (CMDd : rw_cells psegs mD (S + 8) [C4 (wz md)]),
    forall (CHBd : rw_cells psegs mD (S + 96) [C8 (wz hd); C4 (wz bt)]),
    forall (CHVd : rw_cells psegs mD (S + 156) [C4 (wz hv)]),
    forall (RHVd : 0 <= hv < 2 ^ 32),
    forall (KSD : forall a : Z, 0 <= a < 2 ^ 47 -> mD (wa (shadow_of a)) = mE (wa (shadow_of a))),
    forall (BkP : AddrA.seg3_hi <= ABase.ab_addr bp /\ ABase.ab_addr bp + ABase.ab_size bp <= (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KLOW - 4096)) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= ABase.ab_addr bp /\ ABase.ab_addr bp + ABase.ab_size bp <= ATOP),
    forall (BsP : 0 <= ABase.ab_size bp),
    forall (BFP : ABase.ab_addr bp + ABase.ab_size bp <= F \/ F + 64 <= ABase.ab_addr bp),
    forall (BflP : AFake_iface.fflag L 0 F + 1 <= ABase.ab_addr bp \/ ABase.ab_addr bp + ABase.ab_size bp <= AFake_iface.fflag L 0 F),
    forall (KDP : ZiRepLawsA.agree_on m mD pv (pv + 112)),
    forall (CNID : rw_cells psegs mD pv [C8 (wz inp)]),
    forall (CAID : rw_cells psegs mD (pv + 8) [C4 (wz (zlength inb))]),
    forall (CTID : rw_cells psegs mD (pv + 16) [C8 (wz (zs_total_in z))]),
    forall (SZSD : shz0 psegs mD S 7176),
    forall (SZPE : shz0 psegs mE pv 112),
    forall (SZPD : shz0 psegs mD pv 112),
    forall (LEN : Z.of_nat (length (to_bytes inb)) = zlength inb),
    forall (INAM' : 0 <= inp /\ inp + zlength inb <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= inp /\ inp + zlength inb <= 2 ^ 47),
    forall (INBD : bytes_at psegs mD inp (to_bytes inb)),
    forall (INSD : 0 < zlength inb -> shz psegs mD inp (zlength inb)),
    forall (RPV24 : rng RNG pv 24),
    forall (RPVS3 : rng RNG (shadow_of pv) 3),
    forall (SP88D : rw_cells psegs mD (SB + 88) [C8 j11]),
    forall (mX : mem) (G N : Z) (y0 y2 y3 y4 y8 y9 y10 y16 y11 y18 y21 y19 y24 y25 y26 y27 : word), munch [(S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96)] mD mX -> wmono psegs mD mX -> mem_inv psegs mX -> InflateSync.syncsearch_loop inb hv 0 = (G, N) -> 0 <= N <= zlength inb -> G <> 4 -> rw_cells psegs mX (S + 156) [C4 (wz G)] -> rw_cells psegs mX pv [C8 (wz (inp + N))] -> rw_cells psegs mX (pv + 8) [C4 (wz (zlength inb - N))] -> rw_cells psegs mX (pv + 16) [C8 (wz (zs_total_in z + N))] -> rw_cells psegs mX (SB + 88) [C8 (wz S)] -> implMDA RNG (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk : zhooks zghost => InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) s (A_isyncStmt.isync_postA AI ra (wz SP) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp no ao inb z ist m) (MS (mkR (wz ((Z.shiftr (S + 8) 3) + 2147450880)) (wz SB) gp (wz RATP_A) y0 y2 y3 (wz SP) (wz SB) (wz F) (wz (-3)) y4 y8 y9 y10 y16 y11 (wz pv) (wz (pv + 72)) y18 y21 y19 (wz (S + 8)) (wz F) (wz ((Z.shiftr F 3) + 2147450880)) (wz 2147450880) (wz ((Z.shiftr (pv + 72) 3) + 2147450880)) y24 y25 y26 y27) FR (wz (addr! (AddrA.f_inflateSync + 0x61c))) fc None mX (seg_rom psegs)).
  Proof.
    intros L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv inp no ao inb z ist LB0 HP RSVOK HKCI LBR AEF SCH AN0 AN1 CFG IDS MI RT SP ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 RSTK RSTKS RIMG RIMGS UAR SMF RFK FKB TRR RAF RA4 SPT16 S0SP UCH Lm SR CQ CW CKTIE bq BQI BQ1 BQ2 ZAP ZFPV ZFPB WC BITS CUR INB INR INL INAM INS INSHZ INX RIN TOP47 AF1 AF2 s' SQR S W h0 SAt SQ ZSR GZ SC LN WK CD WN RG BL WRb APt IV SH S16 SI SH47 SM PVI PVM WEQ WIV ZS56 ZS64 ZS72 ZS16 ZS40 ZS96 ZSMSG ZR1 ZR2 ZR3 ZR4 PV0 PV8 PVH SZP SZS SZW WS WW WZ APS APW ESB EWB EHD FPS FPW pS AS nS LS ES ESZ GW HSB BSI NBS ABKS N0S ATPS A16S R1S R2S bp BPI BP1 BP2 PV47 APV PVS PSHZ AWIN RPV RPVW RPV14 WBLK RMD RBT RBH RHV RWRF ZSH C0 C8m C88 SMD SBT CNI CAI CNO CAO NLT BS1 BS2 EMD EBT EHL EFL EWR EWB' EWBK SPH CKF PPV PS RZA RZF RS7 RSS INSb INPb LOS4 SZ04 RIMG4 RS0 RSL RLN RB64 mE SB F J jk y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 POST KC SBc SB32 FP F64 ABK FIN1 FIN2 HAE MIE RTE STE SZE GRE FKE AGE FRC SHC FRS CSV PLC BB FLB CF0 CF56 c0 c1 c2 c3 CBUF j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 SPL SPR SP24 SPR2 SP88 C80 C140 SHD SHV SMD8 KE CMD CHB CHV SZSE FSH BkS BsS BFS BflS AMF AMSB DSF DSB DPB RF64 RFS RSB mD y5' y6' y7' y13' y14' y15' y17' y20' y28' y29' y30' y31' MUD WMD MID md hd bt hv EDP CMDd CHBd CHVd RHVd KSD BkP BsP BFP BflP KDP CNID CAID CTID SZSD SZPE SZPD LEN INAM' INBD INSD RPV24 RPVS3 SP88D.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
        intros mS G N y5'' y6'' y7'' y12'' y13'' y14'' y15'' y16'' y17'' y20'' y21'' y22'' y28'' y29'' y30'' y31''
          MUS WMS MIS ESS RNN G4 CHVs CNIs CAIs CTIs CSBs.
        destruct (drain_twinI s' md hd bt hv RG ltac:(clear - BITS EBT; lia) EDP) as (EPS & RG1 & EMDd).
        pose proof (A_isyncKitA.munch_appI _ _ mE mD mS MUD MUS) as MUDS. cbn [app] in MUDS.
        pose proof (wmono_trans psegs mE mD mS WMD WMS) as WMDS.
        (* the heap at mS: the drain's and the search's ranges are client memory *)
        assert (HAS : AHEAPa L RNG (psa_m s) (FKB0 F :: LB0) mS).
        { refine (AMalloc_iface.AI_frame AI L RNG (psa_m s) _ mE mS _ HAE MUDS WMDS _).
          constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor;
            [|constructor]]]]]]]; cbn [fst snd]; unfold AMalloc_iface.aclient_range, AMalloc_iface.aclient_app_range.
          - left; right; right. exists 0, F, (AFake_iface.fk_fsize 0). split; [left; reflexivity|].
            unfold AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. clear - FP. lia.
          - right; left. exists (to_ablock (pS, AS, nS)). split; [right; exact BSI|].
            cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]. clear - ES ESZ. lia.
          - right; left. exists (to_ablock (pS, AS, nS)). split; [right; exact BSI|].
            cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]. clear - ES ESZ. lia.
          - right; left. exists (to_ablock (pS, AS, nS)). split; [right; exact BSI|].
            cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]. clear - ES ESZ. lia.
          - right; left. exists (to_ablock (pS, AS, nS)). split; [right; exact BSI|].
            cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]. clear - ES ESZ. lia.
          - right; left. exists bp. split; [right; exact BPI|]. clear - BP1 BP2. lia.
          - left; left. clear - SBc LOS LOA SPH. lia. }
        (* the epilogue's cells at mS: the frame's ends and shadow, the save area *)
        assert (TRS : forall A cs, rw_cells psegs mE A cs ->
                        disjoint_from [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160);
                                       (S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96)] A (Z.of_nat (cells_size cs)) ->
                        rw_cells psegs mS A cs)
          by (intros A cs H D; exact (rw_cells_transport psegs _ mE mS A cs H MUDS WMDS D)).
        assert (CF0s : rw_cells psegs mS F [C8 (wz 1102416563)]).
        { apply TRS; [exact CF0|]. cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
          clear - ABK AL LOA SBc LOS BFS ES ESZ BFP BP1 BP2. repeat split; try exact I; lia. }
        assert (CF56s : rw_cells psegs mS (F + 56) [C8 (wz (AFake_iface.fflag L 0 F))]).
        { apply TRS; [exact CF56|]. cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
          clear - ABK AL LOA SBc LOS BFS ES ESZ BFP BP1 BP2. repeat split; try exact I; lia. }
        assert (SHCs : rw_cells psegs mS (Z.shiftr F 3 + 2147450880)
                         [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
                          C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]).
        { apply TRS; [exact SHC|]. cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
          pose proof SM as SM'. unfold amem_rng, SHB, HIGHMEM_LO in SM'. unfold HIGHMEM_LO in LOH.
          clear - ABK AL AH LOA LOH SBc LOS SM' PVM FP SPH. unfold amem_rng, SHB, HIGHMEM_LO in PVM.
          rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. repeat split; try exact I; dq_liaF. }
        assert (CSVs : rw_cells psegs mS (SP - 104)
                         [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { apply TRS; [exact CSV|]. cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
          clear - ABK AL LOA SBc LOS ES ESZ ATPS PVS. repeat split; try exact I; lia. }
        assert (RSA : rng RNG (SP - 224) 224) by (eapply rng_sub; [exact RSTK| clear - LOS; lia| clear - LOS SPT; lia]).
        to_evtF.
        refine (A_isyncExitA.isync_exitA_ok AI FREL FFA L RNG (psa_m s) LB0 mS FR fc _ SP F (-3) (wz 1102416563)
                  (Z_to_bv 8 (-15)) (Z_to_bv 8 (-15)) (Z_to_bv 8 (-15)) (Z_to_bv 8 (-15)) (Z_to_bv 8 4)
                  (Z_to_bv 8 (-13)) (Z_to_bv 8 (-13)) (Z_to_bv 8 (-13))
                  ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  HAS MIS FP F64 ABK ltac:(clear - LOA LOS; lia) SPH SP16 ltac:(clear - FP; lia) CF0s CF56s SHCs CSVs
                  RF64 RFS RSA _).
        intros mX x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 HAX MIX WMX MUX.
        (* the model: the search from the drained count, then Z_DATA_ERROR; the twins stay SEQ *)
        assert (NBUF : (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false).
        { apply andb_false_iff. destruct KC as [KC|KC];
            [left; apply Z.eqb_neq; exact KC| right; apply Z.ltb_ge; rewrite <- EBT; exact KC]. }
        assert (ESS' : InflateSync.syncsearch_loop inb (is_have (ZiSyncLemP.pre_sync s')) 0 = (G, N))
          by (rewrite EPS; cbn [is_have iset_have]; exact ESS).
        (* zlib 1.4: the hooked row's miss (ZiSync14P.sync14_miss), no hook called; the twins stay SEQr *)
        assert (ESm : InflateSync.syncsearch (is_have (ZiSyncLemP.pre_sync ist)) inb = (G, N)).
        { unfold InflateSync.syncsearch. rewrite <- (ZiSyncLemP.pre_sync_have ist s' SQ). exact ESS'. }
        apply (zliftD_noHookA RNG _ d (ZiSyncFinP.sync14_s ist G,
                                       ZIface.mkZRet N [] (ZiSyncFinP.sync14_z z N) Z_DATA_ERROR) s _ _).
        { exact (ZiSync14P.sync14_miss _ (hooksD req_fa G0) ist inb z _ G N CKF NBUF ESm G4). }
        apply evtF_done.
        assert (SQ2 : ZiSeqR.SEQr (ZiSyncFinP.sync14_s ist G) (iset_have (ZiSyncLemP.pre_sync s') G)).
        { split; [exact (ZiSyncFinP.pre_sync_seq ist s' G SQ)|].
          unfold ZiSyncFinP.sync14_s. rewrite !ZiSyncFinP.pre_sync_rq. exact (proj2 SQR). }
        assert (RGG : 0 <= G < 2 ^ 32) by exact (ss_loop_rangeI _ _ _ _ _ ESS RHVd).
        assert (NR32 : 0 <= N < 2 ^ 32) by (clear - RNN INL; lia).
        (* every write between the entry and the return *)
        pose proof (A_isyncKitA.munch_appI _ _ mE mS mX MUDS MUX) as MUA. cbn [app] in MUA.
        pose proof (wmono_trans psegs mE mS mX WMDS WMX) as WMA.
        assert (WMT : wmono psegs m mX) by (eapply wmono_trans; [exact (ShadowKitA.wmono_grow psegs m mE GRE)| exact WMA]).
        assert (SAFE : Forall (A_isyncCloseA.safeA pv S SP SB F (AFake_iface.fflag L 0 F))
                         [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160);
                          (S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96); (F, F + 8);
                          (Z.shiftr F 3 + 2147450880, Z.shiftr F 3 + 2147450880 + 8);
                          (AFake_iface.fflag L 0 F, AFake_iface.fflag L 0 F + 1)]).
        { apply Forall_forall. intros [l h] Hiv. unfold A_isyncCloseA.safeA. cbn [fst snd]. unfold shadow_of, SHB.
          cbn [In] in Hiv. clear - Hiv FP SBc LOS.
          repeat (destruct Hiv as [Hiv|Hiv]; [injection Hiv as <- <-; lia|]). destruct Hiv. }
        (* the stream's bytes from m: in their blocks, off every range but their own *)
        assert (KS : forall x, S <= x < S + 7176 ->
                       outside [(S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] x -> mX (Mem.wa x) = m (Mem.wa x)).
        { intros x Hx Ho. apply (keep2I LB0 m mE mX _ _ x FKE MUA BSI);
            [cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]; clear - Hx ES ESZ; lia| clear - Hx SI SH47; lia|].
          pose proof SM as SM'. unfold amem_rng, SHB, HIGHMEM_LO in SM'.
          cbn [outside] in Ho |- *. rewrite Z.shiftr_div_pow2 by (clear - FP; lia). change (2 ^ 3) with 8.
          clear - Hx Ho SM' ES ESZ ATPS LOA SBc LOS BFS BflS APS ABK FP F64 AH.
          repeat split; try exact I; dq_liaF. }
        assert (KP : forall x, pv <= x < pv + 112 -> ~ (pv <= x < pv + 24) -> mX (Mem.wa x) = m (Mem.wa x)).
        { intros x Hx Ho. apply (keep2I LB0 m mE mX _ bp x FKE MUA BPI); [clear - Hx BP1 BP2; lia| clear - Hx PV0 PV47; lia|].
          pose proof PVM as PVM'. unfold amem_rng, SHB, HIGHMEM_LO in PVM'.
          cbn [outside]. rewrite Z.shiftr_div_pow2 by (clear - FP; lia). change (2 ^ 3) with 8.
          clear - Hx Ho PVM' BP1 BP2 BFP BflP APS PVS SBc LOS ABK FP F64 AH.
          repeat split; try exact I; dq_liaF. }
        assert (KW : W <> 0 -> ZiRepLawsA.agree_on m mX W (W + arr_len (is_window s'))).
        { intros NW x Hx. destruct (WBLK NW) as (pW & AW & nW & HW & W1 & W2).
          destruct (BB _ HW) as (BkW & BsW & BFW & BflW). cbn [ABase.ab_addr ABase.ab_size] in BkW, BsW, BFW, BflW.
          unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in BkW.
          destruct (APW NW) as (APW1 & APW2).
          apply (keep2I LB0 m mE mX _ _ x FKE MUA HW); [cbn; clear - Hx W1 W2; lia| clear - Hx W1 W2 BkW AH; lia|].
          cbn [outside]. rewrite Z.shiftr_div_pow2 by (clear - FP; lia). change (2 ^ 3) with 8.
          clear - Hx W1 W2 BkW BFW BflW APW1 APW2 SBc LOS LOA AL ABK FP F64 AH.
          repeat split; try exact I; dq_liaF. }
        (* the cells the closing reads at mX *)
        pose proof (A_isyncKitA.munch_appI _ _ mD mS mX MUS MUX) as MUSX. cbn [app] in MUSX.
        pose proof (wmono_trans psegs mD mS mX WMS WMX) as WMSX.
        pose proof SM as SM'. unfold amem_rng, SHB, HIGHMEM_LO in SM'.
        pose proof PVM as PVM'. unfold amem_rng, SHB, HIGHMEM_LO in PVM'.
        assert (TRX : forall A cs, rw_cells psegs mD A cs -> (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 156) ->
                        rw_cells psegs mX A cs).
        { intros A cs H B. apply (rw_cells_transport psegs _ mD mX A cs H MUSX WMSX).
          cbn [disjoint_from]. rewrite Z.shiftr_div_pow2 by (clear - FP; lia). change (2 ^ 3) with 8.
          clear - B SM' ES ESZ APS DSB BFS BflS ABK FP F64 AH. repeat split; try exact I; dq_liaF. }
        apply (proj1 (Startup_kit.rw_cells_app psegs mD (S + 96) [C8 (wz hd)] [C4 (wz bt)])) in CHBd.
        destruct CHBd as (CH80 & CH88). cbn [cells_size csize Nat.add] in CH88. change (S + 96 + Z.of_nat 8) with (S + 96 + 8) in CH88.
        replace (S + 96 + 8) with (S + 104) in CH88 by (clear - S16; lia).
        pose proof RG1 as RG1'. unfold ZiRepA.isk_rangesA in RG1'.
        destruct RG1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RHD & RBT2 & _).
        cbn [is_hold is_bits iset_have iset_bits iset_hold iset_mode] in RHD, RBT2.
        assert (K8 : MemRel.cell psegs mX (S + 8) 4 md).
        { apply A_isyncKitA.c4_cellA; [apply TRX; [exact CMDd| cbn; clear - S16; lia]|]. rewrite EMDd. unfold SYNC. lia. }
        assert (K80 : MemRel.cell psegs mX (S + 96) 8 hd)
          by (apply A_isyncKitA.c8_cellA; [apply TRX; [exact CH80| cbn; clear - S16; lia]| exact RHD]).
        assert (K88 : MemRel.cell psegs mX (S + 104) 4 bt)
          by (apply A_isyncKitA.c4_cellA; [apply TRX; [exact CH88| cbn; clear - S16; lia]| clear - RBT2; lia]).
        assert (K140 : MemRel.cell psegs mX (S + 156) 4 G).
        { apply A_isyncKitA.c4_cellA; [| clear - RGG; lia].
          apply (rw_cells_transport psegs _ mS mX _ _ CHVs MUX WMX). cbn [disjoint_from cells_size csize Nat.add Z.of_nat
            Pos.of_succ_nat Pos.succ]. rewrite Z.shiftr_div_pow2 by (clear - FP; lia). change (2 ^ 3) with 8.
          clear - SM' ES ESZ BFS BflS ABK FP F64 AH. repeat split; try exact I; dq_liaF. }
        assert (TRP : forall A cs, rw_cells psegs mS A cs -> (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
                        rw_cells psegs mX A cs).
        { intros A cs H B. apply (rw_cells_transport psegs _ mS mX A cs H MUX WMX).
          cbn [disjoint_from]. rewrite Z.shiftr_div_pow2 by (clear - FP; lia). change (2 ^ 3) with 8.
          clear - B PVM' BP1 BP2 BFP BflP ABK FP F64 AH. repeat split; try exact I; dq_liaF. }
        assert (KPA : forall a b, pv + 24 <= a -> b <= pv + 112 -> ZiRepLawsA.agree_on m mX a b)
          by (intros a b A1 A2 x Hx; apply KP; clear - Hx A1 A2 PV0; lia).
        refine (A_isyncCloseA.post_none14A AI FFA L RNG d s LB LBL FK HA m mE mX ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                  s11 FR fc SP lo pv inp no ao S SB F J jk inb z ist (ZiSyncFinP.sync14_s ist G)
                  (ZIface.mkZRet N [] (ZiSyncFinP.sync14_z z N) Z_DATA_ERROR)
                  x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 _ _ _ HP ST LOA LOH LOS SPH SP16
                  SZ0 FRM0 AEF FKB PVM SM PVI SI POST MUA WMA SAFE HAX MIX _ PPV PS _ _ _ _ _
                  (ZiSyncFinP.pre_sync_carq ist G CQ)).
        * (* the window kept *)
          unfold ZiSyncFinP.sync14_s. cbn [is_window_blk iset_have].
          destruct (ZiSyncLemP.pre_sync_keep ist) as (_ & _ & _ & _ & _ & _ & _ & E2). exact E2.
        * (* the blocks *)
          unfold LibRepA.inf_blksA, ZiSyncFinP.sync14_s. cbn [is_self_blk is_reqwrap is_reqbits is_window_blk iset_have].
          destruct (ZiSyncLemP.pre_sync_keep ist) as (_ & _ & _ & _ & _ & _ & E1 & E2). rewrite E1, E2. reflexivity.
        * (* __asan_memset's window's shadow, as the entry left it *)
          unfold stk_shz0, shz0, u8ro in SZE |- *. eapply ShadowKitA.bytes_at_munch; [exact SZE| exact MUA|].
          intros i Hi. rewrite repeat_length in Hi. cbn [outside].
          clear - Hi SBc LOS LOA AL AH ABK FLB FP F64 SPH SM' PVM' ES ESZ.
          unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
          repeat split; try exact I; dq_liaF.
        * cbn [zr_rc]. unfold Z_DATA_ERROR. lia.
        * cbn [zr_consumed]. exact RNN.
        * (* the representation at the -3 state *)
          cbn [zr_strm]. unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
          exists (iset_have (ZiSyncLemP.pre_sync s') G). split; [exact SQ2|]. exists S, W, h0. rewrite EPS.
          apply (A_isyncKitA.srep_infA_at_updA m mX Lm HA pv z _ s' _ S W h0 h0 SAt).
          -- intros x Hx. apply KS; [clear - Hx; lia| cbn [outside]; clear - Hx; repeat split; try exact I; lia].
          -- exact KW.
          -- exact WMT.
          -- eapply (A_isyncKitA.zsrepA_updA _ _ _ m mX pv S z _ (wz (inp + N)) (wz (ZIface.zlength inb - N)) ZSR).
             ++ intros x Hx. apply KP; clear - Hx; lia.
             ++ apply TRP; [exact CNIs| cbn; clear - PV0; lia].
             ++ apply TRP; [exact CAIs| cbn; clear - PV0; lia].
             ++ cbn [zs_total_in ZIface.zs_set_total_in]. rewrite <- (ZiSyncLemP.tin_bv _ N NR32), (ZiSyncLemP.land32_small N NR32).
                apply TRP; [exact CTIs| cbn; clear - PV0; lia].
             ++ cbn [zs_total_out ZIface.zs_set_total_in].
                eapply ZiRepLawsA.rw_cells_keepK; [exact ZS40| apply KPA; cbn; clear - PV0; lia].
             ++ cbn [zs_msg ZIface.zs_set_total_in]. destruct ZSMSG as (ma & MOK & CMA). exists ma. split; [exact MOK|].
                eapply ZiRepLawsA.rw_cells_keepK; [exact CMA| apply KPA; cbn; clear - PV0; lia].
             ++ cbn [zs_adler ZIface.zs_set_total_in].
                eapply ZiRepLawsA.rw_cells_keepK; [exact ZS96| apply KPA; cbn; clear - PV0; lia].
             ++ reflexivity.
             ++ unfold ZiSyncFinP.sync14_z. cbn [zs_total_in ZIface.zs_set_total_in]. unfold ZIface.wrap64.
                change 18446744073709551615 with (Z.ones 64).
                rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
             ++ exact ZR2.
             ++ exact ZR3.
          -- cbn [is_head iset_have iset_bits iset_hold iset_mode]. exact GZ.
          -- eapply (A_isyncKitA.isl_fupdWA m mX [(S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] S _
                       (iset_head s' h0) _ SC); [clear - SI; lia| clear - SH47; lia| exact KS|].
             unfold ISLayout.isl_layout, ISLayout.isl_vals. cbn [A_isyncKitA.fupdWA].
             fupdW_goF S ltac:(first [exact K8| exact K80| exact K88| exact K140]).
          -- reflexivity.
          -- reflexivity.
          -- reflexivity.
          -- reflexivity.
          -- reflexivity.
          -- reflexivity.
          -- exact (A_isyncKitA.isk_rangesA_haveI _ G RG1 RGG).
          -- exact IV.
          -- unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. cbn [is_window iset_have iset_bits iset_hold iset_mode].
             split; [|split].
             ++ apply (shz0_carryI mE mX _ pv 112 SZPE MUA ltac:(clear - PV0; lia) PV8 ltac:(lia) ltac:(clear - PV47; lia)).
                intros a Ha. cbn [outside]. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by (clear - Ha PV0 FP; lia).
                change (2 ^ 3) with 8. clear - Ha PVM' BP1 BP2 BFP SM' ES ESZ SBc LOS LOA AL ABK FLB FP F64 AH PV47.
                repeat split; try exact I; dq_liaF.
             ++ refine (shz0_heapI L RNG (psa_m s) LB0 mX pS AS nS S 7176 HAX BSI ltac:(clear - ES; lia)
                          ltac:(clear - ESZ; lia) ltac:(lia) ltac:(clear - S16; dq_liaF) eq_refl).
             ++ intros NW. destruct (WBLK NW) as (pW & AW & nW & HW & W1 & W2). destruct (WIV NW) as (WB & WL & _).
                apply (shz_heapI L RNG (psa_m s) LB0 mX pW AW nW W _ HAX HW W1 W2). rewrite WL.
                apply Z.pow_pos_nonneg; clear - WB; lia.
        * (* the cursors *)
          cbn [zr_consumed]. unfold A_isyncStmt.zi_cursorsA. refine (conj _ (conj _ (conj _ _))).
          -- change (pv + 0x0) with (pv + 0). rewrite Z.add_0_r. apply TRP; [exact CNIs| cbn; clear - PV0; lia].
          -- apply TRP; [exact CAIs| cbn; clear - PV0; lia].
          -- eapply ZiRepLawsA.rw_cells_keepK; [exact CNO| apply KPA; cbn; clear - PV0; lia].
          -- eapply ZiRepLawsA.rw_cells_keepK; [exact CAO| apply KPA; cbn; clear - PV0; lia].
        * (* the carrier: the drain and the search keep CAR *)
          intros HC. unfold ZiSyncFinP.sync14_s.
          destruct (InflateCarrier.car_sync_pre ist HC) as (HC1 & HM1).
          change (InflateCarDef.CAR (iset_have (InflateCarrier.sync_pre ist) G)).
          apply InflateCarrier.car_have_sync; [exact HC1| exact HM1| exact RGG].
  Qed.

  Theorem isync_okA : A_isyncStmt.inflateSync_stmtA AI RESV.
  Proof.
    unfold A_isyncStmt.inflateSync_stmtA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv inp no ao inb z ist
      PRE UAR SMF RFK FKB TRR RAF RA4 SPT16 S0SP UCH SR CQ CW CKTIE PVB ZAP ZFP WC BITS CUR INB INR INL INAM INS INSHZ INX RIN.
    (* the hooked PRE, opened *)
    destruct PRE as (HP & RSVOK & HKCI & LBR & AEF & SCH & AN0 & AN1 & CFG & IDS & MI & RT & ST & LOA & LOH & LOS & SPT
                     & SP16 & SZ0 & TP & RA2 & FRM0 & RSTK & RSTKS & RIMG & RIMGS).
    set (Lm := LibRepA.bmapA (d_blocks d) LBL) in *.
    (* sp as a number; tp *)
    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (SP := bv_unsigned sp) in *. clearbody SP. subst sp. subst tp.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _ & _ & _ & AF1 & AF2).
    unfold A_isyncStmt.ISYNC_STACK_A, A_irwStmt.IR_STACK_A, ABase.AFREE_STACK in LOS, SZ0.
    set (LB0 := map to_ablock (LB ++ LBL) ++ FK) in *.
    (* the twin and its witnesses (zlib 1.4: the twin's relation is SEQr) *)
    pose proof SR as (s' & SQR & S & W & h0 & SAt).
    pose proof (ZiSeqR.seqr_seq _ _ SQR) as SQ.
    pose proof SAt as (ZSR & GZ & SC & LN & WK & CD & WN & RG & BL & WRb & APt & IV & SH).
    pose proof IV as (S16 & SI & SH47 & SM & PVI & PVM & WEQ & WIV & _).
    pose proof ZSR as (ZS56 & ZS64 & ZS72 & _ & ZS16 & ZS40 & _ & ZS96 & ZSMSG & _ & ZR1 & ZR2 & ZR3 & ZR4 & PV0 & PV8 & PVH).
    pose proof SH as (SZP & SZS & SZW).
    pose proof WRb as (WS & WW & WZ).
    pose proof APt as (APS & APW).
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SH47, SM, APS, APW, SZS, WS.
    pose proof (ZiRepLawsA.SEQ_ids ist s' SQ) as (ESB & EWB & EHD).
    destruct (ZiRepLawsA.isk_blocksA_fp Lm s' ist S W BL ESB EWB) as (FPS & FPW).
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in FPS.
    (* the state's block: a library block (Lm maps into LBL), so above the image and below ATOP *)
    pose proof BL as (GS & GW).
    destruct GS as ([[pS AS] nS] & LS & ES & ESZ). cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA] in ES, ESZ.
    unfold A_hookStmt.HOOK_HDR_A, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ES, ESZ.
    pose proof (bmapA_inI _ _ _ _ LS) as HSB.
    assert (BSI : In (to_ablock (pS, AS, nS)) LB0)
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact HSB).
    pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ pS AS nS HP BSI) as (NBS & (ABKS & N0S & ATPS & A16S) & R1S & R2S & _).
    (* the z_stream's block *)
    destruct PVB as (bq & BQI & BQ1 & BQ2).
    set (bp := to_ablock bq).
    assert (BPI : In bp LB0) by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact BQI).
    assert (BP1 : ABase.ab_addr bp <= pv) by (unfold bp; destruct bq as [[pq aq] nq]; cbn in BQ1 |- *; exact BQ1).
    assert (BP2 : pv + 112 <= ABase.ab_addr bp + ABase.ab_size bp)
      by (unfold bp; destruct bq as [[pq aq] nq]; cbn in BQ2 |- *; exact BQ2).
    clearbody bp.
    assert (PV47 : pv + 112 <= 2 ^ 47) by (clear - PVM; unfold amem_rng, HIGHMEM_LO, SHB in PVM; lia).
    (* the stream's apartness from the stack: the z_stream's interval *)
    unfold A_irwStmt.zi_apartA in ZAP. rewrite Forall_forall in ZAP.
    pose proof (ZAP (pv, pv + 112) ltac:(left; reflexivity)) as APV. cbn [fst snd] in APV.
    rewrite unsigned_lit in APV by (clear - LOA LOH LOS SPT TOP47 AL; unfold HIGHMEM_LO in LOH; lia).
    assert (PVS : pv + 112 <= lo \/ SP <= pv) by (clear - APV; lia).
    (* the z_stream's footprint: its slice *)
    destruct ZFP as (ZFPV & ZFPB).
    destruct (ZFPV pv 112 ltac:(lia) ltac:(lia) ltac:(lia)) as (PSHZ & AWIN & RPV & RPVW).
    assert (RPV14 : rng RNG (shadow_of pv) 14).
    { unfold CalleeF6a.win_shad_rng in RPVW. eapply rng_sub; [exact RPVW| |];
        unfold shadow_of, SHB, AsanEmbed.shad, AsanEmbed.ASHOFF; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - PV0 PV8; dq_liaF. }
    assert (WBLK : W <> 0 -> exists pW AW nW, In (ABase.mkABlock (ABase.ABHeap pW) AW nW) LB0 /\ AW <= W
                              /\ W + arr_len (is_window s') <= AW + nW).
    { intros NW. pose proof GW as GW'. unfold ZRepA.ogrant_atA in GW'. destruct (is_window_blk s') as [bw|];
        [| exfalso; exact (NW GW')].
      destruct GW' as ([[pW AW] nW] & LW & EW & EWZ). cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA] in EW, EWZ.
      unfold A_hookStmt.HOOK_HDR_A in EW, EWZ.
      exists pW, AW, nW. split; [| clear - EW EWZ; lia].
      apply in_or_app; left. apply (in_map to_ablock (LB ++ LBL) (pW, AW, nW)). apply in_or_app; right.
      exact (bmapA_inI _ _ _ _ LW). }
    (* the model's scalars on the twin *)
    pose proof RG as RG0. unfold ZiRepA.isk_rangesA in RG0.
    assert (RMD : HEAD <= is_mode s' <= SYNC) by (clear - RG0; tauto).
    assert (RBT : 0 <= is_bits s' < 2^32 /\ is_bits s' < 64) by (clear - RG0; tauto).
    assert (RBH : 0 <= is_hold s' < 2 ^ is_bits s') by (clear - RG0; tauto).
    assert (RHV : 0 <= is_have s' < 2 ^ 32) by (clear - RG0; tauto).
    assert (RWRF : -2^31 <= is_wrap s' < 2^31 /\ -2^31 <= is_flags s' < 2^31 /\ 0 <= is_wbits s' < 2^32) by (clear - RG0; tauto).
    clear RG0. unfold HEAD, SYNC in RMD.
    (* the entry's cells *)
    assert (ZSH : rw_cells psegs m (pv + 56) [C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)]).
    { change [C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)] with ([C8 (wz S)] ++ [C8 (wz ZA0); C8 (wz ZF0)]).
      apply Startup_kit.rw_cells_app. split; [exact ZS56|]. cbn [cells_size csize Nat.add].
      change [C8 (wz ZA0); C8 (wz ZF0)] with ([C8 (wz ZA0)] ++ [C8 (wz ZF0)]).
      apply Startup_kit.rw_cells_app. split.
      - replace (pv + 56 + Z.of_nat 8) with (pv + 64) by lia. exact ZS64.
      - cbn [cells_size csize Nat.add]. replace (pv + 56 + Z.of_nat 8 + Z.of_nat 8) with (pv + 72) by lia. exact ZS72. }
    pose proof (ISLayout.isl_strm _ _ _ _ _ _ _ SC) as C0. pose proof (ISLayout.isl_mode _ _ _ _ _ _ _ SC) as C8m.
    pose proof (ISLayout.isl_bits _ _ _ _ _ _ _ SC) as C88.
    cbn [ISLayout.q_strm is_mode is_bits iset_head] in C0, C8m, C88. rewrite Z.add_0_r in C0.
    assert (SMD : rw_cells psegs m S [C8 (wz pv); C4 (wz (is_mode s'))]).
    { change [C8 (wz pv); C4 (wz (is_mode s'))] with ([C8 (wz pv)] ++ [C4 (wz (is_mode s'))]).
      apply Startup_kit.rw_cells_app. split.
      - eapply A_isyncKitA.cell_rw_C8I; [exact C0| exact WS| lia| lia].
      - cbn [cells_size csize Nat.add]. replace (S + Z.of_nat 8) with (S + 8) by lia.
        eapply A_isyncKitA.cell_rw_C4I; [exact C8m| exact WS| lia| lia]. }
    assert (SBT : rw_cells psegs m (S + 104) [C4 (wz (is_bits s'))])
      by (eapply A_isyncKitA.cell_rw_C4I; [exact C88| exact WS| lia| lia]).
    pose proof CUR as (CNI & CAI & CNO & CAO).
    assert (NLT : 0 <= ZIface.zlength inb) by (unfold ZIface.zlength; lia).
    assert (BS1 : ABase.ab_addr (to_ablock (pS, AS, nS)) <= S) by (cbn [to_ablock ABase.ab_addr fst snd]; clear - ES; lia).
    assert (BS2 : S + 7176 <= ABase.ab_addr (to_ablock (pS, AS, nS)) + ABase.ab_size (to_ablock (pS, AS, nS)))
      by (cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]; clear - ES ESZ; lia).
    pose proof (seq_coreI ist s' SQ) as (EMD & EBT & EHL & EFL & EWR & EWB' & EWBK).
    assert (SPH : SP <= 2 ^ 47) by (clear - SPT TOP47; lia).
    assert (CKF : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. rewrite <- EMD. unfold HEAD, SYNC.
      apply orb_false_iff. split; apply Z.ltb_ge; lia. }
    assert (PPV : forall x, pv <= x < pv + 112 -> A_isyncStmt.isyncX Lm pv ist x) by (intros x Hx; left; exact Hx).
    assert (PS : forall x, S <= x < S + 7176 -> A_isyncStmt.isyncX Lm pv ist x) by (intros x Hx; right; exact (FPS x Hx)).
    assert (RZA : 0 < ZA0 < 2 ^ 64) by (cbn [ZRepA.hka_za ZRepA.HKA_FA]; unfold A_hookStmt.A_FA_ZALLOC; lia).
    assert (RZF : 0 < ZF0 < 2 ^ 64) by (cbn [ZRepA.hka_zf ZRepA.HKA_FA]; unfold A_hookStmt.A_FA_ZFREE; lia).
    assert (RS7 : rng RNG S 7176) by (eapply rng_sub; [exact R1S| clear - ES; lia| clear - ESZ; lia]).
    assert (RSS : rng RNG (shadow_of S) 897).
    { eapply rng_sub; [exact R2S| |]; unfold shadow_of, SHB, AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF;
        rewrite !Z.shiftr_div_pow2 by lia; clear - ES ESZ A16S N0S ABKS; unfold ABase.ablk, ABase.AIMG_HI in ABKS;
        dq_liaF. }
    assert (INSb : forall x, S <= x < S + 7176 -> ABase.in_block LB0 x).
    { intros x Hx. exists (to_ablock (pS, AS, nS)). split; [exact BSI|].
      cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]. clear - Hx ES ESZ. lia. }
    assert (INPb : forall x, pv <= x < pv + 112 -> ABase.in_block LB0 x)
      by (intros x Hx; exists bp; split; [exact BPI| clear - Hx BP1 BP2; lia]).
    (* the entry's stack facts at the 1.3.1 window it was walked with (ISYNC_STACK_A is larger at 1.4) *)
    assert (LOS4 : lo + 4352 <= SP) by (clear - LOS; lia).
    assert (SZ04 : stk_shz0 psegs m SP 4352).
    { unfold stk_shz0 in SZ0 |- *.
      apply (ShadowKitA.shz0_sub psegs m (SP - (224 + 32 + (144 + 8192))) (224 + 32 + (144 + 8192)) (SP - 4352) 4352);
        [clear - LOS LOA AL; lia| lia| lia| lia| clear - SPH; lia| exact SZ0]. }
    assert (RIMG4 : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)) by exact RIMG.
    (*                  the entry's four arithmetic side facts, each over its own facts (the refine's inline lias zified
       the whole walk context); a clear-list that misses falls back to the full lia *)
    assert (RS0 : 0 < S) by (first [clear - ES ABKS; unfold ABase.ablk, ABase.AIMG_HI in ABKS; lia| lia]).
    assert (RSL : S + 7176 <= lo \/ SP <= S) by (first [left; clear - ESZ ATPS LOA AL; lia| lia]).
    assert (RLN : 0 <= ZIface.zlength inb < 2 ^ 32) by (first [clear - NLT INL; lia| lia]).
    assert (RB64 : 0 <= is_bits s' < 64) by (first [clear - RBT; lia| lia]).
    (* walk the machine first, then the row's zliftD at the state it reaches *)
    match goal with |- implMDA ?RN ?c ?st ?Q ?ms0 =>
      apply (ZcLiftA.implMDA_evtF RN c st Q (fun ms' => implMDA RN c st Q ms') ms0); [| intros ms' Hms'; exact Hms'] end.
    refine (A_isyncEntA.isync_entryA_ok AI HSM0 L RNG (psa_m s) LB0 m FR fc _
              ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SP lo pv
              S (ZIface.zlength inb) (is_bits s') ZA0 ZF0 (is_mode s') bp (to_ablock (pS, AS, nS))
              HP (A_isyncCloseA.lb_ablkI AI FFA L RNG _ LB0 m HP FKB) SMF MI RT ST LOA LOH LOS4 SPT SPH SP16 SZ04
              RSTK RIMG4 RFK PV0 PV8 PVM PVS RS0 S16 SM RSL APS
              BPI BP1 BP2 BSI BS1 BS2
              CAI ZSH SMD SBT RZA RZF RMD RLN RB64 SZP SZS RPV RPV14 RS7 RSS _ _).
    - (* + 0x1f0: the drain, the search, then Z_DATA_ERROR or the found path *)
      intros mE SB F J jk y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 POST KC.
      pose proof POST as (SBc & SB32 & FP & F64 & ABK & FIN1 & FIN2 & HAE & MIE & RTE & STE & SZE & GRE & FKE & AGE
                          & FRC & SHC & FRS & CSV).
      pose proof (A_isyncCloseA.placeAI AI FFA L RNG (psa_m s) LB0 mE F HAE FKB) as PLC.
      pose proof PLC as (BB & _ & FLB & _).
      pose proof (A_isyncKitA.frame_endsI mE F _ _ _ _ jk FRC) as (CF0 & CF56).
      destruct (A_isyncKitA.frame_bufI mE F _ _ _ _ jk FRC) as (c0 & c1 & c2 & c3 & CBUF).
      destruct (A_isyncKitA.spillI mE SB J (wz F) FRS)
        as (j0 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & j8 & j9 & j10 & j11 & j12 & j13 & SPL).
      (* zlib 1.4: the spill slots the search and the found path write: SB + 24 .. SB + 88 (eight) and SB + 88 *)
      pose proof (proj1 (Startup_kit.rw_cells_app psegs mE SB [C8 j0; C8 j1; C8 j2]
                           [C8 j3; C8 j4; C8 j5; C8 j6; C8 j7; C8 j8; C8 j9; C8 j10; C8 j11; C8 j12; C8 j13; C8 (wz F)])
                    SPL) as (_ & SPR).
      cbn [cells_size csize Nat.add] in SPR. replace (SB + Z.of_nat 24) with (SB + 24) in SPR by lia.
      pose proof (proj1 (Startup_kit.rw_cells_app psegs mE (SB + 24)
                           [C8 j3; C8 j4; C8 j5; C8 j6; C8 j7; C8 j8; C8 j9; C8 j10]
                           [C8 j11; C8 j12; C8 j13; C8 (wz F)]) SPR) as (SP24 & SPR2).
      cbn [cells_size csize Nat.add] in SPR2. replace (SB + 24 + Z.of_nat 64) with (SB + 88) in SPR2 by lia.
      pose proof (proj1 (Startup_kit.rw_cells_app psegs mE (SB + 88) [C8 j11] [C8 j12; C8 j13; C8 (wz F)]) SPR2)
        as (SP88 & _).
      (* the state's cells the drain reads, at m then at mE (fk_keep: they lie in the state's block) *)
      pose proof (ISLayout.isl_hold _ _ _ _ _ _ _ SC) as C80. pose proof (ISLayout.isl_have _ _ _ _ _ _ _ SC) as C140.
      cbn [is_hold is_have iset_head] in C80, C140.
      assert (SHD : rw_cells psegs m (S + 96) [C8 (wz (is_hold s')); C4 (wz (is_bits s'))]).
      { change [C8 (wz (is_hold s')); C4 (wz (is_bits s'))] with ([C8 (wz (is_hold s'))] ++ [C4 (wz (is_bits s'))]).
        apply Startup_kit.rw_cells_app.
        split; [eapply A_isyncKitA.cell_rw_C8I; [exact C80| exact WS| clear - S16; lia| clear - S16; lia]|].
        cbn [cells_size csize Nat.add]. change (S + 96 + Z.of_nat 8) with (S + 96 + 8).
        replace (S + 96 + 8) with (S + 104) by (clear - S16; lia). exact SBT. }
      assert (SHV : rw_cells psegs m (S + 156) [C4 (wz (is_have s'))])
        by (eapply A_isyncKitA.cell_rw_C4I; [exact C140| exact WS| clear - S16; lia| clear - S16; lia]).
      assert (SMD8 : rw_cells psegs m (S + 8) [C4 (wz (is_mode s'))])
        by (eapply A_isyncKitA.cell_rw_C4I; [exact C8m| exact WS| clear - S16; lia| clear - S16; lia]).
      assert (KE : forall A cs, rw_cells psegs m A cs ->
                     (forall i, (i < cells_size cs)%nat -> ABase.in_block LB0 (A + Z.of_nat i)) -> rw_cells psegs mE A cs)
        by (intros A cs H IN; exact (A_isyncEntA.rw_cells_keepE LB0 m mE A cs H FKE GRE IN)).
      assert (CMD : rw_cells psegs mE (S + 8) [C4 (wz (is_mode s'))])
        by (apply (KE _ _ SMD8); intros i Hi; apply INSb; cbn [cells_size csize Nat.add] in Hi; clear - Hi; lia).
      assert (CHB : rw_cells psegs mE (S + 96) [C8 (wz (is_hold s')); C4 (wz (is_bits s'))])
        by (apply (KE _ _ SHD); intros i Hi; apply INSb; cbn [cells_size csize Nat.add] in Hi; clear - Hi; lia).
      assert (CHV : rw_cells psegs mE (S + 156) [C4 (wz (is_have s'))])
        by (apply (KE _ _ SHV); intros i Hi; apply INSb; cbn [cells_size csize Nat.add] in Hi; clear - Hi; lia).
      assert (SZSE : shz0 psegs mE S 7176)
        by (exact (A_isyncEntA.shz0_blkE AI L RNG (psa_m s) LB0 m mE F S 7176 _ HAE FKE BSI BS1 BS2 ltac:(lia)
                     ltac:(clear - SI; lia) ltac:(clear - SH47; lia) ltac:(clear - S16; dq_liaF)
                     eq_refl SZS)).
      assert (FSH : u8ro psegs mE (shadow_of F) A_isyncDrainA.frame_shA) by exact (frame_shA_ofI mE _ SHC).
      (* placement *)
      destruct (BB _ BSI) as (BkS & BsS & BFS & BflS). cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd] in BkS, BsS, BFS, BflS.
      unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in ABK, FLB, BkS.
      assert (AMF : amem_rng F 64) by (unfold amem_rng, SHB, HIGHMEM_LO; clear - ABK AH; lia).
      assert (AMSB : amem_rng SB 120) by (unfold amem_rng, SHB, HIGHMEM_LO; unfold HIGHMEM_LO in LOH; clear - SBc LOS LOH SPH; lia).
      assert (DSF : S + 7176 <= F \/ F + 64 <= S) by (clear - BFS ES ESZ; lia).
      assert (DSB : S + 7176 <= SB \/ SB + 120 <= S) by (left; clear - ESZ ATPS LOA SBc LOS; lia).
      assert (DPB : pv + 112 <= SB \/ SB + 120 <= pv) by (destruct PVS as [PVS|PVS]; [left| right]; clear - PVS SBc LOS; lia).
      (* the footprint *)
      assert (RF64 : rng RNG F 64)
        by (destruct RFK as (RF1 & _ & _); eapply rng_sub; [exact RF1| clear - FIN1; lia| clear - FIN2; lia]).
      assert (RFS : rng RNG (Z.shiftr F 3 + 2147450880) 8).
      { destruct RFK as (_ & RF2 & _). unfold AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF in RF2.
        clear - RF2 FIN1 FIN2 FP F64 AF1.
        eapply rng_sub; [exact RF2| |]; unfold AFake_iface.FAKESZ, ABase.AIMG_HI in *; rewrite !Z.shiftr_div_pow2 by lia;
          change (2 ^ 3) with 8; dq_liaF. }
      assert (RSB : rng RNG SB 120) by (eapply rng_sub; [exact RSTK| clear - SBc LOS; lia| clear - SBc LOS SPT; lia]).
      to_evtF.
      refine (A_isyncDrainA.isync_drainA_ok RNG FR fc _ mE S F (is_mode s') (is_bits s') (is_hold s') (is_have s')
                c0 c1 c2 c3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                MIE S16 SM ltac:(clear - SI; lia) F64 AMF FP DSF
                CMD CHB CHV CBUF SZSE FSH RMD ltac:(clear - BITS EBT RBT; lia) RBH RHV RS7 RSS RF64 RFS _).
      intros mD y5' y6' y7' y13' y14' y15' y17' y20' y28' y29' y30' y31' MUD WMD MID DPOST.
      revert DPOST. destruct (A_isyncDrainA.drain_postA (is_mode s') (is_bits s') (is_hold s') (is_have s'))
        as [[[md hd] bt] hv] eqn:EDP.
      intros (CMDd & CHBd & CHVd & RHVd).
      (* the drain writes app memory only: every shadow byte below 2^47 kept *)
      assert (KSD : forall a, 0 <= a < 2 ^ 47 -> mD (Mem.wa (shadow_of a)) = mE (Mem.wa (shadow_of a))).
      { intros a Ha. apply MUD. clear - Ha ABK SM BkS SBc LOS LOA LOH AL SPH ES ESZ.
        unfold amem_rng, SHB, HIGHMEM_LO in SM, LOH. unfold shadow_of, SHB.
        rewrite Mem.wa_unsigned by (rewrite Z.shiftr_div_pow2 by lia; dq_liaF).
        cbn [outside]. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        repeat split; try exact I; dq_liaF. }
      (* the z_stream's bytes kept from m: inside its block, off the drain's ranges *)
      destruct (BB bp BPI) as (BkP & BsP & BFP & BflP). unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in BkP.
      assert (KDP : ZiRepLawsA.agree_on m mD pv (pv + 112)).
      { intros x Hx. apply (keep2I LB0 m mE mD _ bp x FKE MUD BPI); [clear - Hx BP1 BP2; lia| clear - Hx PV0 PV47; lia|].
        cbn [outside]. clear - Hx BP1 BP2 BFP APS PVS SBc LOS. repeat split; try exact I; lia. }
      rewrite Z.add_0_r in CNI.
      assert (CNID : rw_cells psegs mD pv [C8 (wz inp)])
        by (eapply ZiRepLawsA.rw_cells_keepK; [exact CNI| eapply ZiRepLawsA.agree_on_sub; [exact KDP| |]; cbn; lia]).
      assert (CAID : rw_cells psegs mD (pv + 8) [C4 (wz (ZIface.zlength inb))])
        by (eapply ZiRepLawsA.rw_cells_keepK; [exact CAI| eapply ZiRepLawsA.agree_on_sub; [exact KDP| |]; cbn; lia]).
      assert (CTID : rw_cells psegs mD (pv + 16) [C8 (wz (zs_total_in z))])
        by (eapply ZiRepLawsA.rw_cells_keepK; [exact ZS16| eapply ZiRepLawsA.agree_on_sub; [exact KDP| |]; cbn; lia]).
      (* the shadows of the stream at mD *)
      assert (SZSD : shz0 psegs mD S 7176).
      { apply (ZiRepLawsA.shz0_keepK mE mD S 7176 ltac:(clear - SI; lia) ltac:(clear - S16; dq_liaF)
                 ltac:(lia) SZSE). intros a Ha. apply KSD. clear - Ha SI SH47. lia. }
      assert (SZPE : shz0 psegs mE pv 112)
        by (exact (A_isyncEntA.shz0_blkE AI L RNG (psa_m s) LB0 m mE F pv 112 bp HAE FKE BPI BP1 BP2 ltac:(lia)
                     ltac:(clear - PV0; lia) PV47 PV8 eq_refl SZP)).
      assert (SZPD : shz0 psegs mD pv 112).
      { apply (ZiRepLawsA.shz0_keepK mE mD pv 112 ltac:(clear - PV0; lia) PV8 ltac:(lia) SZPE). intros a Ha. apply KSD.
        clear - Ha PV0 PV47. lia. }
      (* the input at mD: in a live block (none when empty), off the drain's ranges and off the state *)
      assert (LEN : Z.of_nat (length (to_bytes inb)) = ZIface.zlength inb)
        by (unfold to_bytes, ZIface.zlength; rewrite length_map; reflexivity).
      pose proof INAM as INAM'. unfold amem_rng, SHB, HIGHMEM_LO in INAM'.
      assert (INBD : bytes_at psegs mD inp (to_bytes inb)).
      { destruct (Z_lt_le_dec 0 (ZIface.zlength inb)) as [LP|LZ].
        - destruct (INSHZ LP) as (_ & (bi & BII & BI1 & BI2)).
          destruct (BB bi BII) as (BkI & BsI & BFI & BflI).
          eapply ShadowKitA.bytes_at_munch; [| exact MUD|].
          + apply (A_isyncEntA.bytes_keepE LB0 m mE inp _ INB FKE). intros i Hi. exists bi.
            split; [exact BII| clear - Hi LEN BI1 BI2; lia].
          + intros i Hi.
            assert (NXi : ~ (S <= inp + Z.of_nat i < S + 7176))
              by (intros Hs; exact (INX (inp + Z.of_nat i) ltac:(clear - Hi LEN; lia) (PS _ Hs))).
            cbn [outside]. clear - Hi LEN INS SBc LOS BI1 BI2 BFI NXi. repeat split; try exact I; lia.
        - assert (EL : to_bytes inb = [])
            by (clear - LZ; destruct inb; [reflexivity| unfold ZIface.zlength in LZ; cbn [length] in LZ; lia]).
          rewrite EL in INB |- *. destruct INB as (I0 & I1 & _).
          split; [exact I0| split; [exact I1| intros i Hi; exfalso; cbn in Hi; clear - Hi; lia]]. }
      assert (INSD : 0 < ZIface.zlength inb -> shz psegs mD inp (ZIface.zlength inb)).
      { intros LP. destruct (INSHZ LP) as (SHZI & (bi & BII & BI1 & BI2)).
        pose proof (shz_blkI L RNG (psa_m s) LB0 m mE F inp _ bi HAE FKE BII BI1 BI2 LP ltac:(clear - INAM'; lia)
                      ltac:(clear - INAM'; lia) SHZI) as SHE.
        destruct SHE as (r & Hr & HB). exists r. split; [exact Hr|]. unfold u8ro in *.
        assert (LSB : length (shz_bytes inp (ZIface.zlength inb) r) = nshz inp (ZIface.zlength inb))
          by (unfold shz_bytes; rewrite length_app, repeat_length; cbn [length];
              pose proof (nshz_pos inp _ ltac:(clear - INAM'; lia) LP) as NP; clear - NP; lia).
        eapply ShadowKitA.bytes_at_munch; [exact HB| exact MUD|]. intros i Hi. rewrite LSB in Hi.
        pose proof SM as SM'. unfold amem_rng, SHB, HIGHMEM_LO in SM'.
        clear - Hi INAM' ABK SM' SBc LOS LOA AL LOH LP.
        unfold HIGHMEM_LO in LOH. unfold nshz in Hi. cbn [outside]. unfold shadow_of, SHB.
        rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
        repeat split; try exact I; dq_liaF. }
      assert (RPV24 : rng RNG pv 24) by (eapply rng_sub; [exact RPV| clear - PV0; lia| clear - PV0; lia]).
      assert (RPVS3 : rng RNG (shadow_of pv) 3) by (eapply rng_sub; [exact RPV14| clear - PV0; lia| clear - PV0; lia]).
      (* the spill slot SB + 88 at mD: the 1.4 drain writes no stack *)
      assert (SP88D : rw_cells psegs mD (SB + 88) [C8 j11]).
      { apply (rw_cells_transport psegs _ mE mD _ _ SP88 MUD WMD).
        cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
        clear - ABK AL LOA SBc LOS BFS ES ESZ ATPS. repeat split; try exact I; lia. }
      to_evtF.
      refine (A_isyncSearchA.isync_searchA_ok RNG FR fc _ mD S pv inp (zs_total_in z) hv SB inb j11
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                MID S16 SM ltac:(clear - SI; lia) PVM PV0 APS SB32 AMSB ltac:(clear - SBc LOS LOA AL; lia) DSB DPB
                CNID CAID CTID CHVd SP88D RHVd ZR1 SZSD SZPD INBD INR INL
                ltac:(clear - INAM'; lia) INSD RS7 RSS RPV24 RPVS3 RSB (fun LP => proj1 (RIN LP)) (fun LP => proj2 (RIN LP))
                _ _).
      + (* got <> 4: Z_DATA_ERROR to the epilogue *)
        exact (isync_nfoundA L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv inp no ao inb z ist HP RSVOK HKCI LBR AEF SCH AN0 AN1 CFG IDS MI RT SP ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 RSTK RSTKS RIMG RIMGS UAR SMF RFK FKB TRR RAF RA4 SPT16 S0SP UCH SR CQ CW CKTIE bq BQI BQ1 BQ2 ZAP ZFPV ZFPB WC BITS CUR INB INR INL INAM INS INSHZ INX RIN TOP47 AF1 AF2 s' SQR S W h0 SAt SQ ZSR GZ SC LN WK CD WN RG BL WRb APt IV SH S16 SI SH47 SM PVI PVM WEQ WIV ZS56 ZS64 ZS72 ZS16 ZS40 ZS96 ZSMSG ZR1 ZR2 ZR3 ZR4 PV0 PV8 PVH SZP SZS SZW WS WW WZ APS APW ESB EWB EHD FPS FPW pS AS nS LS ES ESZ GW HSB BSI NBS ABKS N0S ATPS A16S R1S R2S bp BPI BP1 BP2 PV47 APV PVS PSHZ AWIN RPV RPVW RPV14 WBLK RMD RBT RBH RHV RWRF ZSH C0 C8m C88 SMD SBT CNI CAI CNO CAO NLT BS1 BS2 EMD EBT EHL EFL EWR EWB' EWBK SPH CKF PPV PS RZA RZF RS7 RSS INSb INPb LOS4 SZ04 RIMG4 RS0 RSL RLN RB64 mE SB F J jk y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 POST KC SBc SB32 FP F64 ABK FIN1 FIN2 HAE MIE RTE STE SZE GRE FKE AGE FRC SHC FRS CSV PLC BB FLB CF0 CF56 c0 c1 c2 c3 CBUF j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 SPL SPR SP24 SPR2 SP88 C80 C140 SHD SHV SMD8 KE CMD CHB CHV SZSE FSH BkS BsS BFS BflS AMF AMSB DSF DSB DPB RF64 RFS RSB mD y5' y6' y7' y13' y14' y15' y17' y20' y28' y29' y30' y31' MUD WMD MID md hd bt hv EDP CMDd CHBd CHVd RHVd KSD BkP BsP BFP BflP KDP CNID CAID CTID SZSD SZPE SZPD LEN INAM' INBD INSD RPV24 RPVS3 SP88D).
      + (* got = 4: the found path (zlib 1.4: FoundPre, the call of inflateReset, FoundTail, the epilogue) *)
        intros mS N y5'' y6'' y7'' y12'' y13'' y14'' y15'' y16'' y17'' y28'' y29'' y30'' y31''
          MUS WMS MIS ESS RNN CHVs CNIs CAIs CTIs CSBs.
        destruct (drain_twinI s' md hd bt hv RG ltac:(clear - BITS EBT; lia) EDP) as (EPS & RG1 & EMDd).
        pose proof (A_isyncKitA.munch_appI _ _ mE mD mS MUD MUS) as MUDS. cbn [app] in MUDS.
        pose proof (wmono_trans psegs mE mD mS WMD WMS) as WMDS.
        assert (NR32 : 0 <= N < 2 ^ 32) by (clear - RNN INL; lia).
        (* the heap at mS: the drain's and the search's ranges are client memory *)
        assert (HAS : AHEAPa L RNG (psa_m s) (FKB0 F :: LB0) mS).
        { refine (AMalloc_iface.AI_frame AI L RNG (psa_m s) _ mE mS _ HAE MUDS WMDS _).
          constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor;
            [|constructor]]]]]]]; cbn [fst snd]; unfold AMalloc_iface.aclient_range, AMalloc_iface.aclient_app_range.
          - left; right; right. exists 0, F, (AFake_iface.fk_fsize 0). split; [left; reflexivity|].
            unfold AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. clear - FP. lia.
          - right; left. exists (to_ablock (pS, AS, nS)). split; [right; exact BSI|].
            cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]. clear - ES ESZ. lia.
          - right; left. exists (to_ablock (pS, AS, nS)). split; [right; exact BSI|].
            cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]. clear - ES ESZ. lia.
          - right; left. exists (to_ablock (pS, AS, nS)). split; [right; exact BSI|].
            cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]. clear - ES ESZ. lia.
          - right; left. exists (to_ablock (pS, AS, nS)). split; [right; exact BSI|].
            cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]. clear - ES ESZ. lia.
          - right; left. exists bp. split; [right; exact BPI|]. clear - BP1 BP2. lia.
          - left; left. clear - SBc LOS LOA SPH. lia. }
        (* the cells FoundPre reads at mS *)
        assert (TRS : forall A cs, rw_cells psegs mE A cs ->
                        disjoint_from [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160);
                                       (S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96)] A (Z.of_nat (cells_size cs)) ->
                        rw_cells psegs mS A cs)
          by (intros A cs H D; exact (rw_cells_transport psegs _ mE mS A cs H MUDS WMDS D)).
        assert (SP24s : rw_cells psegs mS (SB + 24) [C8 j3; C8 j4; C8 j5; C8 j6; C8 j7; C8 j8; C8 j9; C8 j10]).
        { apply TRS; [exact SP24|]. cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
          clear - ABK AL LOA SBc LOS BFS ES ESZ ATPS PVS. repeat split; try exact I; lia. }
        pose proof (ISLayout.isl_flags _ _ _ _ _ _ _ SC) as Cfl. cbn [is_flags iset_head] in Cfl.
        assert (CFLm : rw_cells psegs m (S + 28) [C4 (wz (is_flags s'))])
          by (eapply A_isyncKitA.cell_rw_C4I; [exact Cfl| exact WS| clear - S16; lia| clear - S16; lia]).
        assert (KPF : forall a b, pv + 24 <= a -> b <= pv + 112 -> ZiRepLawsA.agree_on m mS a b).
        { intros a b A1 A2 x Hx. apply (keep2I LB0 m mE mS _ bp x FKE MUDS BPI);
            [clear - Hx A1 A2 BP1 BP2; lia| clear - Hx A1 A2 PV0 PV47; lia|].
          cbn [outside]. clear - Hx A1 A2 BP1 BP2 BFP APS PVS SBc LOS DPB. repeat split; try exact I; lia. }
        assert (KSF : forall a b, S + 12 <= a -> b <= S + 96 -> ZiRepLawsA.agree_on m mS a b).
        { intros a b A1 A2 x Hx. apply (keep2I LB0 m mE mS _ _ x FKE MUDS BSI);
            [cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]; clear - Hx A1 A2 ES ESZ; lia
            | clear - Hx A1 A2 SI SH47; lia|].
          cbn [outside]. clear - Hx A1 A2 SBc LOS ES ESZ ATPS LOA BFS APS DSB. repeat split; try exact I; lia. }
        assert (CFLs : rw_cells psegs mS (S + 28) [C4 (wz (is_flags s'))])
          by (eapply ZiRepLawsA.rw_cells_keepK; [exact CFLm| apply KSF; cbn; clear - S16; lia]).
        assert (CTOs : rw_cells psegs mS (pv + 40) [C8 (wz (zs_total_out z))])
          by (eapply ZiRepLawsA.rw_cells_keepK; [exact ZS40| apply KPF; cbn; clear - PV0; lia]).
        (* the stream's shadows at mS: the search writes no shadow *)
        assert (KSS0 : forall a, 0 <= a < 2 ^ 47 -> mS (Mem.wa (shadow_of a)) = mD (Mem.wa (shadow_of a))).
        { intros a Ha. apply MUS. clear - Ha ABK SM PVM BkS SBc LOS LOA LOH AL SPH ES ESZ.
          unfold amem_rng, SHB, HIGHMEM_LO in SM, PVM, LOH. unfold shadow_of, SHB.
          rewrite Mem.wa_unsigned by (rewrite Z.shiftr_div_pow2 by lia; dq_liaF).
          cbn [outside]. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          repeat split; try exact I; dq_liaF. }
        assert (SZSs : shz0 psegs mS S 7176).
        { apply (ZiRepLawsA.shz0_keepK mD mS S 7176 ltac:(clear - SI; lia) ltac:(clear - S16; dq_liaF)
                   ltac:(lia) SZSD). intros a Ha. apply KSS0. clear - Ha SI SH47. lia. }
        assert (SZPs : shz0 psegs mS pv 112).
        { apply (ZiRepLawsA.shz0_keepK mD mS pv 112 ltac:(clear - PV0; lia) PV8 ltac:(lia) SZPD). intros a Ha. apply KSS0.
          clear - Ha PV0 PV47. lia. }
        assert (RFL : -2 ^ 31 <= is_flags s' < 2 ^ 31) by (clear - RWRF; lia).
        to_evtF.
        refine (A_isyncFoundA.isync_found_preA_ok RNG FR fc _ mS SB pv S F (is_flags s') (zs_total_out z)
                  j3 j4 j5 j6 j7 j8 j9 j10
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  MIS S16 SM ltac:(clear - SI; lia) PVM PV0 PV8 APS SB32 AMSB ltac:(clear - SBc LOS LOA AL; lia) DSB DPB
                  SP24s CSBs CFLs CTOs RFL ZR2 SZSs SZPs RS7 RSS RPV RPV14 RSB _).
        intros mF y11F y13F MUF WMF MIF CSPF CS88F.
        (* inflateReset's entry: the call under the row's zliftD (ZcLiftA.zliftD_seqA, as s1's DP/Zi/ZiSyncP) *)
        assert (NBUF : (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false).
        { apply andb_false_iff. destruct KC as [KC|KC];
            [left; apply Z.eqb_neq; exact KC| right; apply Z.ltb_ge; rewrite <- EBT; exact KC]. }
        assert (ESS4 : InflateSync.syncsearch_loop inb (is_have (ZiSyncLemP.pre_sync s')) 0 = (4, N))
          by (rewrite EPS; cbn [is_have iset_have]; exact ESS).
        assert (ESm : InflateSync.syncsearch (is_have (ZiSyncLemP.pre_sync ist)) inb = (4, N)).
        { unfold InflateSync.syncsearch. rewrite <- (ZiSyncLemP.pre_sync_have ist s' SQ). exact ESS4. }
        destruct (ZiSyncLemP.pre_sync_keep ist) as (_ & EFk & EWRk & ECk & _ & EWbk & ESk & EWk).
        assert (CK2 : Inflate.inflateStateCheck (ZiSyncFinP.sync14_s ist 4) = false) by exact (ZiSyncLemP.pre_sync_ck ist).
        assert (WN2 : is_wbits (ZiSyncFinP.sync14_s ist 4) = 0 -> is_window_blk (ZiSyncFinP.sync14_s ist 4) = None).
        { unfold ZiSyncFinP.sync14_s. cbn [is_wbits is_window_blk iset_have]. rewrite EWbk, EWk.
          intros W0. exact (proj2 (proj2 (WC W0))). }
        destruct (ZiSync14P.sync14_reset_run (ZiSyncFinP.sync14_s ist 4) (ZiSyncFinP.sync14_z z N)
                    (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) CK2 WN2) as (s3m & z3 & g3 & ER & EGS & EGC & WN3).
        assert (EG3 : g3 = mkG (zg_tick g3) (d_sched32 d) (d_cfg d) (zg_log g3)).
        { revert EGS EGC. destruct g3 as [tk sc cf lg]. cbn. intros EGS EGC. rewrite EGS, EGC. reflexivity. }
        pose proof (ZiSync14P.sync14_hit ist inb z N _ s3m z3 Z_OK g3 CKF NBUF ESm ER WN3) as EH.
        eapply (ZcLiftA.zliftD_seqA (amallocD RESV) afreeD req_fa G0
                  (fun hk => InflateSync.inflateResetH_m hk (ZiSyncFinP.sync14_s ist 4) (ZiSyncFinP.sync14_z z N))
                  (fun _ _ => ZIface.sret (ZiSyncFinP.sync14_fin (is_flags (ZiSyncLemP.pre_sync ist)) s3m,
                                           ZIface.mkZRet N [] (ZiSyncFinP.sync14_zfin (ZiSyncFinP.sync14_z z N) z3) Z_OK))
                  (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d
                  (s3m, z3, Z_OK) g3 _ (zg_tick g3) []).
        * exact ER.
        * cbn [app]. rewrite <- EG3. exact EH.
        * reflexivity.
        * (* the call: the hooked reset's contract at the searched representation, sp = SB *)
          pose proof (A_isyncKitA.munch_appI _ _ mE mS mF MUDS MUF) as MUEF. cbn [app] in MUEF.
          pose proof (wmono_trans psegs mE mS mF WMDS WMF) as WMEF.
          assert (WMTF : wmono psegs m mF)
            by (eapply wmono_trans; [exact (ShadowKitA.wmono_grow psegs m mE GRE)| exact WMEF]).
          assert (SAFEF : Forall (A_isyncCloseA.safeA pv S SP SB F (AFake_iface.fflag L 0 F))
                            [(F + 32, F + 36); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160);
                             (S + 156, S + 160); (pv, pv + 24); (SB + 88, SB + 96); (SB + 24, SB + 88)]).
          { apply Forall_forall. intros [l h] Hiv. unfold A_isyncCloseA.safeA. cbn [fst snd]. unfold shadow_of, SHB.
            cbn [In] in Hiv. clear - Hiv FP SBc LOS.
            repeat (destruct Hiv as [Hiv|Hiv]; [injection Hiv as <- <-; lia|]). destruct Hiv. }
          (* the heap at mF, the fake frame moved to the end of the list (the reset's FK) *)
          assert (HAF : AHEAPa L RNG (psa_m s) (FKB0 F :: LB0) mF).
          { refine (AMalloc_iface.AI_frame AI L RNG (psa_m s) _ mS mF _ HAS MUF WMF _).
            constructor; [|constructor]; cbn [fst snd]; unfold AMalloc_iface.aclient_range, AMalloc_iface.aclient_app_range.
            left; left. clear - SBc LOS LOA SPH. lia. }
          assert (HAF' : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ (FK ++ [FKB0 F])) mF).
          { apply (AMalloc_iface.AI_perm AI L RNG (psa_m s) (FKB0 F :: LB0)); [| exact HAF].
            unfold LB0. rewrite app_assoc. apply Permutation_cons_append. }
          (* the image's data, the     cells there *)
          assert (FLH : ABase.AIMG_HI <= AFake_iface.fflag L 0 F)
            by (clear - FLB AF1; unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in *; lia).
          assert (IMKF : forall x, AddrA.img_lo <= x < AddrA.img_hi -> mF (wa x) = m (wa x))
            by exact (A_isyncCloseA.img_keepA L m mE mF SP SB F pv S _ SBc ltac:(clear - LOS LOH; unfold HIGHMEM_LO in *; lia)
                        SPH FP ABK AF1 FLH PVM SM PVI SI AGE MUEF SAFEF).
          assert (AEFF : aef_cells psegs PAEF_BLOCK PAEF_EXT mF d).
          { pose proof AEF as (AE0 & AE4 & AE16 & (rest & RL & AEX)). unfold PAEF_BLOCK, PAEF_EXT in *.
            refine (conj _ (conj _ (conj _ (ex_intro _ rest (conj RL _))))).
            (*                  one sentence per cell, each cell by name (eassumption scanned the walk context) *)
            - eapply ZiRepLawsA.rw_cells_keepK; [first [exact AE0| exact AE4| exact AE16| exact AEX]|].
              intros x Hx; apply IMKF; cbn [cells_size csize Nat.add] in Hx; rewrite ?length_app, ?length_map in Hx;
              clear - Hx; lia.
            - eapply ZiRepLawsA.rw_cells_keepK; [first [exact AE4| exact AE0| exact AE16| exact AEX]|].
              intros x Hx; apply IMKF; cbn [cells_size csize Nat.add] in Hx; rewrite ?length_app, ?length_map in Hx;
              clear - Hx; lia.
            - eapply ZiRepLawsA.rw_cells_keepK; [first [exact AE16| exact AE0| exact AE4| exact AEX]|].
              intros x Hx; apply IMKF; cbn [cells_size csize Nat.add] in Hx; rewrite ?length_app, ?length_map in Hx;
              clear - Hx; lia.
            - eapply ZiRepLawsA.rw_cells_keepK; [first [exact AEX| exact AE0| exact AE4| exact AE16]|].
              intros x Hx; apply IMKF; cbn [cells_size csize Nat.add] in Hx; rewrite ?length_app, ?length_map in Hx;
              clear - Hx; lia. }
          assert (RTF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA mF).
          { apply (A_updwinF.rt_cellsA_eq_on mE mF RTE). intros x Hx. apply MUEF. apply (A_isyncCloseA.outside_safeA _ _ _ SAFEF).
            intros [l h] SF Hin. cbn [fst snd] in Hin. unfold A_isyncCloseA.safeA in SF. cbn [fst snd] in SF.
            rewrite !A_isyncCloseA.shadow_divI in SF by (clear - FP PV0 SI SBc LOS LOA AL; lia).
            try unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in AF1.
            clear - SF Hin Hx PVI SI SBc LOS LOA AL FLB ABK AF1 FIN1 FP. dq_liaF. }
          (* the stack below SB *)
          assert (STF : stk psegs mF lo SB).
          { pose proof (A_isyncKitA.stk_wmonoI m mF lo SP ST WMTF ltac:(clear - LOH; unfold HIGHMEM_LO in LOH; lia)) as STF0.
            exact (proj1 (stk_split psegs mF lo SB SP STF0 ltac:(clear - SBc LOS LOA AL; lia))). }
          assert (SZF4 : stk_shz0 psegs mF SB 4096).
          { unfold stk_shz0, shz0, u8ro in SZE |- *. eapply ShadowKitA.bytes_at_munch; [exact SZE| exact MUEF|].
            intros i Hi. rewrite repeat_length in Hi. cbn [outside].
            pose proof SM as SM'. pose proof PVM as PVM'. unfold amem_rng, SHB, HIGHMEM_LO in SM', PVM'.
            clear - Hi SBc LOS LOA AL AH ABK FLB FP F64 SPH SM' PVM' ES ESZ.
            unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
            repeat split; try exact I; dq_liaF. }
          assert (AF2' : ABase.al_fake L + AFake_iface.FAKESZ <= ATOP) by (clear - AF2; unfold AFake_iface.FAKESZ in *; lia).
          assert (SZF : stk_shz0 psegs mF SB (144 + 8192)).
          { pose proof (A_isyncCloseA.szX_close14A AI L _ m mE mF SP lo SB F pv S _ PLC LOA LOH
                          LOS SPH SP16 SBc FP ABK AF1 AF2' FKB PVM SM AGE MUEF SAFEF SZ0 SZF4) as SZP8.
            unfold stk_shz0 in SZP8 |- *.
            apply (ShadowKitA.shz0_sub psegs mF (SP - 8592) 8592 (SB - (144 + 8192)) (144 + 8192));
              [clear - LOS LOA AL; lia| clear - SBc; lia| clear; lia| clear - SBc; lia| clear - SPH; lia| exact SZP8]. }
          assert (KS : forall x, S <= x < S + 7176 ->
                         outside [(S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] x -> mF (Mem.wa x) = m (Mem.wa x)).
          { intros x Hx Ho. apply (keep2I LB0 m mE mF _ _ x FKE MUEF BSI);
              [cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]; clear - Hx ES ESZ; lia| clear - Hx SI SH47; lia|].
            pose proof SM as SM'. unfold amem_rng, SHB, HIGHMEM_LO in SM'.
            cbn [outside] in Ho |- *.
            clear - Hx Ho SM' ES ESZ ATPS LOA SBc LOS BFS BflS APS ABK FP F64 AH.
            repeat split; try exact I; dq_liaF. }
          assert (KP : forall x, pv <= x < pv + 112 -> ~ (pv <= x < pv + 24) -> mF (Mem.wa x) = m (Mem.wa x)).
          { intros x Hx Ho. apply (keep2I LB0 m mE mF _ bp x FKE MUEF BPI); [clear - Hx BP1 BP2; lia| clear - Hx PV0 PV47; lia|].
            pose proof PVM as PVM'. unfold amem_rng, SHB, HIGHMEM_LO in PVM'.
            cbn [outside].
            clear - Hx Ho PVM' BP1 BP2 BFP BflP APS PVS SBc LOS ABK FP F64 AH.
            repeat split; try exact I; dq_liaF. }
          assert (KW : W <> 0 -> ZiRepLawsA.agree_on m mF W (W + arr_len (is_window s'))).
          { intros NW x Hx. destruct (WBLK NW) as (pW & AW & nW & HW & W1 & W2).
            destruct (BB _ HW) as (BkW & BsW & BFW & BflW). cbn [ABase.ab_addr ABase.ab_size] in BkW, BsW, BFW, BflW.
            unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in BkW.
            destruct (APW NW) as (APW1 & APW2).
            apply (keep2I LB0 m mE mF _ _ x FKE MUEF HW); [cbn; clear - Hx W1 W2; lia| clear - Hx W1 W2 BkW AH; lia|].
            cbn [outside].
            clear - Hx W1 W2 BkW BFW BflW APW1 APW2 SBc LOS LOA AL ABK FP F64 AH.
            repeat split; try exact I; dq_liaF. }
          (* the cells the closing reads at mF *)
          pose proof (A_isyncKitA.munch_appI _ _ mD mS mF MUS MUF) as MUSF. cbn [app] in MUSF.
          pose proof (wmono_trans psegs mD mS mF WMS WMF) as WMSF.
          pose proof SM as SM'. unfold amem_rng, SHB, HIGHMEM_LO in SM'.
          pose proof PVM as PVM'. unfold amem_rng, SHB, HIGHMEM_LO in PVM'.
          assert (TRX : forall A cs, rw_cells psegs mD A cs -> (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 156) ->
                          rw_cells psegs mF A cs).
          { intros A cs H B. apply (rw_cells_transport psegs _ mD mF A cs H MUSF WMSF).
            cbn [disjoint_from].
            clear - B SM' ES ESZ APS DSB BFS BflS ABK FP F64 AH. repeat split; try exact I; dq_liaF. }
          apply (proj1 (Startup_kit.rw_cells_app psegs mD (S + 96) [C8 (wz hd)] [C4 (wz bt)])) in CHBd.
          destruct CHBd as (CH80 & CH88). cbn [cells_size csize Nat.add] in CH88. change (S + 96 + Z.of_nat 8) with (S + 96 + 8) in CH88.
          replace (S + 96 + 8) with (S + 104) in CH88 by (clear - S16; lia).
          pose proof RG1 as RG1'. unfold ZiRepA.isk_rangesA in RG1'.
          destruct RG1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RHD & RBT2 & _).
          cbn [is_hold is_bits iset_have iset_bits iset_hold iset_mode] in RHD, RBT2.
          assert (K8 : MemRel.cell psegs mF (S + 8) 4 md).
          { apply A_isyncKitA.c4_cellA; [apply TRX; [exact CMDd| cbn; clear - S16; lia]|]. rewrite EMDd. unfold SYNC. lia. }
          assert (K80 : MemRel.cell psegs mF (S + 96) 8 hd)
            by (apply A_isyncKitA.c8_cellA; [apply TRX; [exact CH80| cbn; clear - S16; lia]| exact RHD]).
          assert (K88 : MemRel.cell psegs mF (S + 104) 4 bt)
            by (apply A_isyncKitA.c4_cellA; [apply TRX; [exact CH88| cbn; clear - S16; lia]| clear - RBT2; lia]).
          assert (K140 : MemRel.cell psegs mF (S + 156) 4 4).
          { apply A_isyncKitA.c4_cellA; [| clear; lia].
            apply (rw_cells_transport psegs _ mS mF _ _ CHVs MUF WMF). cbn [disjoint_from cells_size csize Nat.add Z.of_nat
              Pos.of_succ_nat Pos.succ].
            clear - SM' ES ESZ BFS BflS DSB ABK FP F64 AH. repeat split; try exact I; dq_liaF. }
          assert (TRP : forall A cs, rw_cells psegs mS A cs -> (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
                          rw_cells psegs mF A cs).
          { intros A cs H B. apply (rw_cells_transport psegs _ mS mF A cs H MUF WMF).
            cbn [disjoint_from].
            clear - B PVM' BP1 BP2 BFP BflP DPB ABK FP F64 AH. repeat split; try exact I; dq_liaF. }
          assert (KPA : forall a b, pv + 24 <= a -> b <= pv + 112 -> ZiRepLawsA.agree_on m mF a b)
            by (intros a b A1 A2 x Hx; apply KP; clear - Hx A1 A2 PV0; lia).
          assert (SQ4 : ZiSeqR.SEQr (ZiSyncFinP.sync14_s ist 4) (iset_have (ZiSyncLemP.pre_sync s') 4)).
          { split; [exact (ZiSyncFinP.pre_sync_seq ist s' 4 SQ)|].
            unfold ZiSyncFinP.sync14_s. rewrite !ZiSyncFinP.pre_sync_rq. exact (proj2 SQR). }
          assert (EIV4 : A_irwStmt.strm_ivlsIA Lm pv (ZiSyncFinP.sync14_s ist 4) = A_irwStmt.strm_ivlsIA Lm pv ist).
          { unfold A_irwStmt.strm_ivlsIA, LibRepA.inf_blksA, ZiSyncFinP.sync14_s.
            cbn [is_self_blk is_window_blk iset_have]. rewrite ESk, EWk. reflexivity. }
          eapply (IR L RNG d s LB LBL (FK ++ [FKB0 F]) HA mF) with (s' := iset_have (ZiSyncLemP.pre_sync s') 4)
            (S := S) (W := W) (h := h0).
          { (* the hooked PRE at the call: sp = SB, ra = + 0x4f8 *)
            unfold A_irwStmt.zi_hook_preA. rewrite !unsigned_lit by (clear - SBc LOS LOA AL SPH; lia).
            split; [exact HAF'|]. split; [exact RSVOK|]. split; [exact HKCI|]. split; [exact LBR|]. split; [exact AEFF|].
            split; [exact SCH|]. split; [exact AN0|]. split; [exact AN1|]. split; [exact CFG|]. split; [exact IDS|].
            split; [exact MIF|]. split; [exact RTF|]. split; [exact STF|].
            split; [exact LOA|]. split; [exact LOH|].
            split; [unfold A_irwStmt.IR_STACK_A, ABase.AFREE_STACK; clear - SBc LOS; lia|].
            split; [clear - SBc LOS SPT; lia|]. split; [clear - SBc SB32; dq_liaF|].
            split; [exact SZF|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact FRM0|].
            split; [exact RSTK|]. split; [exact RSTKS|]. split; [exact RIMG| exact RIMGS]. }
          { exact TRR. }
          { exact SQ4. }
          { (* the representation at the searched state, at mF: the search's twin, have = 4 (the miss path's block at mF) *)
            rewrite EPS.
            apply (A_isyncKitA.srep_infA_at_updA m mF Lm HA pv z _ s' _ S W h0 h0 SAt).
            - intros x Hx. apply KS; [clear - Hx; lia| cbn [outside]; clear - Hx; repeat split; try exact I; lia].
            - exact KW.
            - exact WMTF.
            - eapply (A_isyncKitA.zsrepA_updA _ _ _ m mF pv S z _ (wz (inp + N)) (wz (ZIface.zlength inb - N)) ZSR).
              + intros x Hx. apply KP; clear - Hx; lia.
              + apply TRP; [exact CNIs| cbn; clear - PV0; lia].
              + apply TRP; [exact CAIs| cbn; clear - PV0; lia].
              + cbn [zs_total_in ZIface.zs_set_total_in]. rewrite <- (ZiSyncLemP.tin_bv _ N NR32), (ZiSyncLemP.land32_small N NR32).
                apply TRP; [exact CTIs| cbn; clear - PV0; lia].
              + cbn [zs_total_out ZIface.zs_set_total_in].
                eapply ZiRepLawsA.rw_cells_keepK; [exact ZS40| apply KPA; cbn; clear - PV0; lia].
              + cbn [zs_msg ZIface.zs_set_total_in]. destruct ZSMSG as (ma & MOK & CMA). exists ma. split; [exact MOK|].
                eapply ZiRepLawsA.rw_cells_keepK; [exact CMA| apply KPA; cbn; clear - PV0; lia].
              + cbn [zs_adler ZIface.zs_set_total_in].
                eapply ZiRepLawsA.rw_cells_keepK; [exact ZS96| apply KPA; cbn; clear - PV0; lia].
              + reflexivity.
              + unfold ZiSyncFinP.sync14_z. cbn [zs_total_in ZIface.zs_set_total_in]. unfold ZIface.wrap64.
                change 18446744073709551615 with (Z.ones 64).
                rewrite Z.land_ones by (clear; lia). apply Z.mod_pos_bound. clear; lia.
              + exact ZR2.
              + exact ZR3.
            - cbn [is_head iset_have iset_bits iset_hold iset_mode]. exact GZ.
            - eapply (A_isyncKitA.isl_fupdWA m mF [(S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] S _
                        (iset_head s' h0) _ SC); [clear - SI; lia| clear - SH47; lia| exact KS|].
              unfold ISLayout.isl_layout, ISLayout.isl_vals. cbn [A_isyncKitA.fupdWA].
              fupdW_goF S ltac:(first [exact K8| exact K80| exact K88| exact K140]).
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - exact (A_isyncKitA.isk_rangesA_haveI _ 4 RG1 ltac:(clear; lia)).
            - exact IV.
            - unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. cbn [is_window iset_have iset_bits iset_hold iset_mode].
              split; [|split].
              + apply (shz0_carryI mE mF _ pv 112 SZPE MUEF ltac:(clear - PV0; lia) PV8 ltac:(clear; lia)
                         ltac:(clear - PV47; lia)).
                intros a Ha. cbn [outside]. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by (clear - Ha PV0 FP; lia).
                change (2 ^ 3) with 8. clear - Ha PVM' BP1 BP2 BFP SM' ES ESZ SBc LOS LOA AL ABK FLB FP F64 AH PV47 SPH.
                repeat split; try exact I; dq_liaF.
              + refine (shz0_heapI L RNG (psa_m s) (FKB0 F :: LB0) mF pS AS nS S 7176 HAF (in_cons _ _ _ BSI)
                          ltac:(clear - ES; lia) ltac:(clear - ESZ; lia) ltac:(clear; lia)
                          ltac:(clear - S16; dq_liaF) eq_refl).
              + intros NW. destruct (WBLK NW) as (pW & AW & nW & HW & W1 & W2). destruct (WIV NW) as (WB & WL & _).
                apply (shz_heapI L RNG (psa_m s) (FKB0 F :: LB0) mF pW AW nW W _ HAF (in_cons _ _ _ HW) W1 W2).
                rewrite WL. apply Z.pow_pos_nonneg; clear - WB; lia. }
          { exact (ZiSyncFinP.pre_sync_carq ist 4 CQ). }
          { exact (ZiSyncFinP.pre_sync_carw ist 4 CW). }   (* the IRW set's premise (p47) *)
          { exists bq. exact (conj BQI (conj BQ1 BQ2)). }
          { (* the stream apart from the reset's stack: its intervals are the entry's *)
            unfold A_irwStmt.zi_apartA. rewrite EIV4, Forall_forall. intros iv Hiv.
            rewrite unsigned_lit by (clear - SBc LOS LOA AL SPH; lia).
            destruct (ZAP iv Hiv) as [Z1|Z2]; [left; rewrite unsigned_lit in Z1 by (clear - LOA LOS AL SPH; lia); clear - Z1 SBc; lia| right; exact Z2]. }
          { (* the stream's footprint at mF: each slice's shadow from the heap at mF, its asan windows by writability,
               its footprint facts as at entry; the stream's blocks are the entry's *)
            assert (SLK : forall blk A k, In (to_ablock blk) LB0 -> ab3_addr blk <= A -> A + k <= ab3_addr blk + ab3_size blk ->
                            A_irwStmt.slice_okIA RNG m A k -> A_irwStmt.slice_okIA RNG mF A k).
            { intros [[p0 A0] n0] A k HB B1 B2 SOK P n P1 P2 P3. unfold ab3_addr, ab3_size in B1, B2. cbn [fst snd] in B1, B2.
              destruct (SOK P n P1 P2 P3) as (_ & AW & RR & WR). refine (conj _ (conj _ (conj RR WR))).
              - exact (shz_heapI L RNG (psa_m s) (FKB0 F :: LB0) mF p0 A0 n0 P n HAF (in_cons _ _ _ HB)
                         ltac:(clear - B1 P1; lia) ltac:(clear - B2 P2; lia) P3).
              - exact (A_uwbodyF.asan_win_wmono m mF P n AW WMTF). }
            assert (EIB : LibRepA.inf_blksA (ZiSyncFinP.sync14_s ist 4) = LibRepA.inf_blksA ist).
            { unfold LibRepA.inf_blksA, ZiSyncFinP.sync14_s. cbn [is_self_blk is_window_blk iset_have]. rewrite ESk, EWk.
              reflexivity. }
            unfold A_irwStmt.zi_strm_fpA. rewrite EIB. split.
            - exact (SLK bq pv 112 ltac:(apply in_or_app; left; apply in_map; apply in_or_app; left; exact BQI)
                       BQ1 BQ2 ZFPV).
            - intros b blk Hb Lb. pose proof (bmapA_inI _ _ _ _ Lb) as HBL.
              apply (SLK blk (ab3_addr blk) (ab3_size blk)); [| clear; lia| clear; lia| exact (ZFPB b blk Hb Lb)].
              apply in_or_app; left; apply in_map; apply in_or_app; right; exact HBL. }
        * (* the reset returned (the strong contract A_irwStmt.irw_post_curA): its post, then FoundTail, the epilogue and
             the post *)
          exact (isync_retA L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv inp no ao inb z ist HP RSVOK HKCI LBR AEF SCH AN0 AN1 CFG IDS MI RT SP ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 RSTK RSTKS RIMG RIMGS UAR SMF RFK FKB TRR RAF RA4 SPT16 S0SP UCH SR CQ CW CKTIE bq BQI BQ1 BQ2 ZAP ZFPV ZFPB WC BITS CUR INB INR INL INAM INS INSHZ INX RIN TOP47 AF1 AF2 s' SQR S W h0 SAt SQ ZSR GZ SC LN WK CD WN RG BL WRb APt IV SH S16 SI SH47 SM PVI PVM WEQ WIV ZS56 ZS64 ZS72 ZS16 ZS40 ZS96 ZSMSG ZR1 ZR2 ZR3 ZR4 PV0 PV8 PVH SZP SZS SZW WS WW WZ APS APW ESB EWB EHD FPS FPW pS AS nS LS ES ESZ GW HSB BSI NBS ABKS N0S ATPS A16S R1S R2S bp BPI BP1 BP2 PV47 APV PVS PSHZ AWIN RPV RPVW RPV14 WBLK RMD RBT RBH RHV RWRF ZSH C0 C8m C88 SMD SBT CNI CAI CNO CAO NLT BS1 BS2 EMD EBT EHL EFL EWR EWB' EWBK SPH CKF PPV PS RZA RZF RS7 RSS INSb INPb LOS4 SZ04 RIMG4 RS0 RSL RLN RB64 mE SB F J jk y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 POST KC SBc SB32 FP F64 ABK FIN1 FIN2 HAE MIE RTE STE SZE GRE FKE AGE FRC SHC FRS CSV PLC BB FLB CF0 CF56 c0 c1 c2 c3 CBUF j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 SPL SPR SP24 SPR2 SP88 C80 C140 SHD SHV SMD8 KE CMD CHB CHV SZSE FSH BkS BsS BFS BflS AMF AMSB DSF DSB DPB RF64 RFS RSB mD y5' y6' y7' y13' y14' y15' y17' y20' y28' y29' y30' y31' MUD WMD MID md hd bt hv EDP CMDd CHBd CHVd RHVd KSD BkP BsP BFP BflP KDP CNID CAID CTID SZSD SZPE SZPD LEN INAM' INBD INSD RPV24 RPVS3 SP88D mS N y5'' y6'' y7'' y12'' y13'' y14'' y15'' y16'' y17'' y28'' y29'' y30'' y31'' MUS WMS MIS ESS RNN CHVs CNIs CAIs CTIs CSBs EPS RG1 EMDd MUDS WMDS NR32 HAS TRS SP24s Cfl CFLm KPF KSF CFLs CTOs KSS0 SZSs SZPs RFL mF y11F y13F MUF WMF MIF CSPF CS88F NBUF ESS4 ESm EFk EWRk ECk EWbk ESk EWk CK2 WN2 s3m z3 g3 ER EGS EGC WN3 EG3 EH).
    - (* Z_BUF_ERROR: no input and less than a byte, straight to the epilogue *)
      intros mE SB F J jk y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 POST L0 B8.
      pose proof POST as (SBc & SB32 & FP & F64 & ABK & FIN1 & FIN2 & HAE & MIE & RTE & STE & SZE & GRE & FKE & AGE
                          & FRC & SHC & FRS & CSV).
      pose proof (A_isyncCloseA.placeAI AI FFA L RNG (psa_m s) LB0 mE F HAE FKB) as PLC.
      pose proof (proj1 (Startup_kit.rw_cells_app psegs mE F [C8 (wz 1102416563)]
                   [C8 (wz AddrA.a_inflateSync_3); C8 (wz AddrA.f_inflateSync); CB 32 jk; C8 (wz (AFake_iface.fflag L 0 F))])
                   FRC) as (CF0 & CF8).
      pose proof (proj1 (Startup_kit.rw_cells_app psegs mE _ [C8 (wz AddrA.a_inflateSync_3); C8 (wz AddrA.f_inflateSync); CB 32 jk]
                   [C8 (wz (AFake_iface.fflag L 0 F))]) CF8) as (_ & CF56).
      cbn [cells_size csize Nat.add] in CF56. replace (F + Z.of_nat 8 + Z.of_nat 48) with (F + 56) in CF56 by lia.
      assert (RFR : rng RNG F 64)
        by (destruct RFK as (RF1 & _ & _); eapply rng_sub; [exact RF1| clear - FIN1; lia| clear - FIN2; lia]).
      assert (RFS : rng RNG (Z.shiftr F 3 + 2147450880) 8).
      { destruct RFK as (_ & RF2 & _). unfold AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF in RF2.
        clear - RF2 FIN1 FIN2 FP F64 AF1.
        eapply rng_sub; [exact RF2| |]; unfold AFake_iface.FAKESZ, ABase.AIMG_HI in *; rewrite !Z.shiftr_div_pow2 by lia;
          change (2 ^ 3) with 8; dq_liaF. }
      assert (RSA : rng RNG (SP - 224) 224)
        by (eapply rng_sub; [exact RSTK| clear - LOS; lia| clear - LOS SPT; lia]).
      to_evtF.
      refine (A_isyncExitA.isync_exitA_ok AI FREL FFA L RNG (psa_m s) LB0 mE FR fc _ SP F (-5) (wz 1102416563)
                (Z_to_bv 8 (-15)) (Z_to_bv 8 (-15)) (Z_to_bv 8 (-15)) (Z_to_bv 8 (-15)) (Z_to_bv 8 4)
                (Z_to_bv 8 (-13)) (Z_to_bv 8 (-13)) (Z_to_bv 8 (-13))
                ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                HAE MIE FP F64 ABK ltac:(clear - LOA LOS; lia) SPH SP16 ltac:(clear - FP; lia) CF0 CF56 SHC CSV RFR RFS RSA _).
      intros mX y5' y6' y7' y11 y12' y13' y14' y15' y16' y17' y28' y29' y30' y31' HAX MIX WMX MUX.
      (* the model: Z_BUF_ERROR with no hook called (ZiSync14P.sync14_buf), the D-state as it was *)
      apply (zliftD_noHookA RNG _ d (ist, ZIface.mkZRet 0 [] z Z_BUF_ERROR) s _ _).
      { apply ZiSync14P.sync14_buf; [exact CKF|]. rewrite L0, Z.eqb_refl. cbn [andb]. apply Z.ltb_lt.
        rewrite <- EBT. exact B8. }
      apply evtF_done.
      assert (WMT : wmono psegs m mX) by (eapply wmono_trans; [exact (ShadowKitA.wmono_grow psegs m mE GRE)| exact WMX]).
      pose proof PLC as (BB & _ & FLB & _).
      (* the stream's bytes and their shadow, kept from m (fk_keep, then off the epilogue's three ranges) *)
      assert (KB : forall b x, In b LB0 -> ABase.ab_addr b <= x < ABase.ab_addr b + ABase.ab_size b ->
                     mX (Mem.wa x) = m (Mem.wa x)).
      { intros b x Hb Hx. destruct (BB b Hb) as (Bk & Bs & BF & Bfl).
        unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in Bk, ABK, FLB.
        eapply (keep2I LB0 m mE mX _ b x FKE MUX Hb Hx); [clear - Hx Bk AH; lia|].
        cbn [outside]. rewrite Z.shiftr_div_pow2 by (clear - FP; lia). change (2 ^ 3) with 8.
        clear - Hx Bk Bs BF Bfl ABK FLB FP F64 AH.
        repeat split; try exact I; dq_liaF. }
      assert (KSH : forall P len b, In b LB0 -> ABase.ab_addr b <= P -> P + len <= ABase.ab_addr b + ABase.ab_size b ->
                      shz0 psegs m P len -> 0 < len -> 0 <= P -> P + len <= 2 ^ 47 -> P mod 8 = 0 -> len mod 8 = 0 ->
                      shz0 psegs mX P len).
      { intros P len b Hb B1 B2 H Hl P0 PH P8 L8.
        pose proof (A_isyncEntA.shz0_blkE AI L RNG (psa_m s) LB0 m mE F P len b HAE FKE Hb B1 B2 Hl P0 PH P8 L8 H) as HE.
        destruct (BB b Hb) as (Bk & Bs & BF & Bfl).
        apply (ZiRepLawsA.shz0_keepK mE mX P len P0 P8 Hl HE). intros a Ha.
        apply MUX. clear - Ha B1 B2 Bk Bs BF Bfl ABK FLB FP F64 AH P0 PH.
        unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in Bk, ABK, FLB.
        rewrite Mem.wa_unsigned by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; dq_liaF).
        cbn [outside]. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        repeat split; try exact I; dq_liaF. }
      refine (A_isyncCloseA.post_none14A AI FFA L RNG d s LB LBL FK HA m mE mX ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                FR fc SP lo pv inp no ao S SB F J jk inb z ist ist (ZIface.mkZRet 0 [] z Z_BUF_ERROR)
                y5' y6' y7' y11 y12' y13' y14' y15' y16' y17' y28' y29' y30' y31' _ eq_refl eq_refl HP ST LOA LOH LOS SPH
                SP16 SZ0 FRM0 AEF FKB PVM SM PVI SI POST MUX WMX _ HAX MIX _ PPV PS _ _ _ _ (fun H => H) CQ).
      + repeat constructor; unfold A_isyncCloseA.safeA; cbn [fst snd]; unfold shadow_of, SHB; clear - FP; lia.
      + unfold stk_shz0, shz0, u8ro in SZE |- *. eapply ShadowKitA.bytes_at_munch; [exact SZE| exact MUX|].
        intros i Hi. rewrite repeat_length in Hi. cbn [outside].
        clear - Hi SBc LOS LOA AL AH ABK FLB FP F64 SPH.
        unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in ABK, FLB. unfold shadow_of, SHB, nshz in *.
        rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
        repeat split; try exact I; dq_liaF.
      + cbn [zr_rc]. unfold Z_BUF_ERROR. lia.
      + cbn [zr_consumed]. lia.
      + cbn [zr_strm]. unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
        exists s'. split; [exact SQR|]. exists S, W, h0.
        assert (BSI' : In (ABase.mkABlock (ABase.ABHeap pS) AS nS) LB0) by exact BSI.
        apply (A_isyncKitA.srep_infA_at_updA m mX Lm HA pv z z s' s' S W h0 h0 SAt).
        * intros x Hx. apply (KB _ x BSI). cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]. clear - Hx ES ESZ. lia.
        * intros NW x Hx. destruct (WBLK NW) as (pW & AW & nW & HW & W1 & W2). apply (KB _ x HW). cbn.
          clear - Hx W1 W2. lia.
        * exact WMT.
        * apply (zsrepA_keepI _ _ _ m mX pv S z ZSR). intros x Hx. apply (KB _ x BPI). clear - Hx BP1 BP2. lia.
        * exact GZ.
        * unfold ISLayout.isl_scalars in SC |- *. eapply ZiRepLawsA.fields_keepK;
            [exact SC| exact ISLayout.isl_layout_within| clear - SI; lia| unfold ISLayout.isl_SIZE; clear - SH47; lia|].
          intros x Hx. unfold ISLayout.isl_SIZE in Hx. apply (KB _ x BSI). cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd].
          clear - Hx ES ESZ. lia.
        * reflexivity.
        * reflexivity.
        * reflexivity.
        * reflexivity.
        * reflexivity.
        * reflexivity.
        * exact RG.
        * exact IV.
        * unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. split; [|split].
          -- refine (KSH pv 112 bp BPI BP1 BP2 SZP ltac:(lia) ltac:(clear - PV0; lia) PV47 PV8 eq_refl).
          -- refine (shz0_heapI L RNG (psa_m s) LB0 mX pS AS nS S 7176 HAX BSI' ltac:(clear - ES; lia)
                       ltac:(clear - ESZ; lia) ltac:(lia) ltac:(clear - S16; dq_liaF) eq_refl).
          -- intros NW. destruct (WBLK NW) as (pW & AW & nW & HW & W1 & W2). destruct (WIV NW) as (WB & WL & _).
             apply (shz_heapI L RNG (psa_m s) LB0 mX pW AW nW W _ HAX HW W1 W2). rewrite WL.
             apply Z.pow_pos_nonneg; clear - WB; lia.
      + cbn [zr_consumed]. rewrite Z.add_0_r, Z.sub_0_r.
        assert (KP : ZiRepLawsA.agree_on m mX pv (pv + 112))
          by (intros x Hx; apply (KB _ x BPI); clear - Hx BP1 BP2; lia).
        unfold A_isyncStmt.zi_cursorsA. clear - KP CNI CAI CNO CAO.
        refine (conj _ (conj _ (conj _ _))).
        * eapply ZiRepLawsA.rw_cells_keepK; [exact CNI| eapply ZiRepLawsA.agree_on_sub; [exact KP| |]; cbn; lia].
        * eapply ZiRepLawsA.rw_cells_keepK; [exact CAI| eapply ZiRepLawsA.agree_on_sub; [exact KP| |]; cbn; lia].
        * eapply ZiRepLawsA.rw_cells_keepK; [exact CNO| eapply ZiRepLawsA.agree_on_sub; [exact KP| |]; cbn; lia].
        * eapply ZiRepLawsA.rw_cells_keepK; [exact CAO| eapply ZiRepLawsA.agree_on_sub; [exact KP| |]; cbn; lia].
  Qed.
End IsyncA.
