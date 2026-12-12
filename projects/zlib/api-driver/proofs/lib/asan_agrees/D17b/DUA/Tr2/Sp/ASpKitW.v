(*                        (claim              ,                 ;           's split): THE r2 ASan
   D17b/DUA/Tr2/Sp/ASpKitW.v, from           's relabel/e7 base of the 11-15 D17b/DUA/Sp/ASpKitW.v (0 replay lines).
   11-15 names kept. ONE STATEMENT RESTATED FOR r2: [slots_scA] gives the r2 frame's four scratch-base words, 448
   (sc_win's base p_target_run__52c), 464 and 472 (sc_dict's __524, sc_out's __51c), 488 (sc_in's __514) (r2
   ArmStmtA.aflo_cells; ASpFrame.A_SC*_BASE); 11-15: 432 .. 448 and 464. Its users: A_fr_E0a. Proof fix: presFA_s's
   assert over ABase.ablk's two ranges by name (AddrA.img_hi, ABase.KLS, HIGHMEM_LO; 11-15 literals). The statics run
   [d_fa_ready, d_sc_win + 32) still covers sc_in, sc_out, sc_dict, sc_win on r2. The 11-15 headers follow. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 over the mover's
   twin           WHAT DIFFERS, three places, nothing else:
   - the Require line takes ASpKitS too (the private cells' lemma for the original's frame, sprivA_eqonA);
   - [slots_scA]: the twin read the four scratch-base SLOTS of the patched frame (s1 + 280 .. 304). In the original
     the frame holds the four `auipc` bases through which the statics are reached (the contract's words 432, 440,
     448: p_target_run__520 / __518 / __510, and 464: __508); the lemma gives those four words;
   - [sprivA_munchG]: stated for ASpInv r1's sprivA and for a window BELOW THE FRAME BASE: the new [win_g1] is
     [win_g] with the callee's stack pieces bounded by ac_s1 F (under way (A) ac_sp F is the frame's top, so a
     [win_g] window could reach into the frame); [win_g1_g] gives the twin's [win_g] back for the lemmas that take it.
   Seeded from the round o3 twin         ; the run of record's twin          (round o6) differs from it in ONE line
   (the image range at `disjoint_outside W [a1115] ([a1115] - [a1115])`), which is taken here. *)
(* reloc14 1d3eaeec0559766409805cdcedae8038 *)
(*            ((e) the ASan spine, r0 DRAFT,           ): transports across the general spine window, as the
   callee-calling fragments write it (dsl_end, the arena release, dsl_begin, the prologue): pieces of dsl.c's statics
   run [d_fa_ready, d_sc_win + 32), of V, of a callee's stack window below sp (from LOW) and of that window's shadow.
   The stack's zero shadow is not transported (a callee rewrites its window's shadow): the caller supplies it. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitB ASpKitS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ASpKitW () := KReplay.lz_vm "##6hI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr28ArmStmtA5atrsA!swpscrA00C9!swT3Lib4Step8rw_cellsC:!td]5DAImg5psegsC!uTk:aflo!tj%K!x115Logic3and01C56Stdlib6ZArith6BinInt1Z3add!yy>Z!yTI1K!yT;4list02I!wBY5Cells4cell00K!sje1C!}#@7Z_to_bv!uDB1I!w/<0C<!xFa2Sp7ASpKitB>!z2'_takeB!x1<6of_natC!v=_:!t7%sizeC!uS+5Lists7ListDef6firstn!v:<3nat!yD/!sE71!t';5skipn!v[xskipB".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

(** dsl.c's statics run, a callee's stack window from LOW, its shadow, V *)
Definition win_g (F : actxA) (LOW : Z) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (AddrA.d_fa_ready <= fst iv /\ snd iv <= AddrA.d_sc_win + 32)
                            \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)
                            \/ (LOW <= fst iv /\ snd iv <= ac_sp F)
                            \/ (shadow_of LOW <= fst iv /\ snd iv <= shadow_of (ac_sp F))) W.

Lemma disjoint_from_g : forall F LOW W A k, win_g F LOW W ->
  (A + k <= AddrA.d_fa_ready \/ AddrA.d_sc_win + 32 <= A) ->
  (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> (A + k <= LOW \/ ac_sp F <= A) ->
  (A + k <= shadow_of LOW \/ shadow_of (ac_sp F) <= A) -> disjoint_from W A k.
Proof.
  intros F LOW W A k HW H0 H1 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Section KitW.
  Context {rc : runConstT}.

  (** a stack fact above the image survives anything that keeps every mapping *)
  Lemma stk_wmono_hi : forall m m' lo hi, stk psegs m lo hi -> wmono psegs m m' -> AddrA.img_hi <= lo -> stk psegs m' lo hi.
  Proof.
    intros m m' lo hi (S0 & S1 & S2) WM HI. split; [exact S0|]. split; [exact S1|].
    intros a Ha. destruct (S2 a Ha) as (WV & b & Hb). pose proof (WM _ WV) as WV'.
    split; [exact WV'|].
    rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia).
    rewrite ref_wview_overlay in WV' by (rewrite Mem.wa_unsigned by lia; lia).
    destruct (m' (Mem.wa a)) as [b'|]; [eexists; reflexivity| contradiction].
  Qed.

  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.

  #[local] Ltac djg HW := eapply disjoint_from_g; [exact HW| | | |]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
    unfold V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO, amem_rng in *; rewrite ?shadow_of_div; unfold SHB in *; lia.

  Lemma BaseA_munch_g : forall F d st m m' W LOW,
    BaseA glob_shzA F d st m -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' -> win_g F LOW W ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A ->
    ac_lo F <= LOW -> LOW <= ac_sp F -> ac_sp F <= ac_ab F -> ac_ab F <= 2^47 -> ATOP <= ac_lo F ->
    V_A F + A_V_SIZE <= ac_lo F -> AddrA.img_hi <= V_A F -> amem_rng (V_A F) A_V_SIZE ->
    ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr (ac_buf F) /\ ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= ab3_addr (ac_buf F) /\ ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP)) ->
    (ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr (ac_buf F)) ->
    BaseA glob_shzA F d st m'.
  Proof.
    intros F d st m m' W LOW (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                              & GLOBS & SHWI & PENV) MU WM MI' HW SZ' L1 L2 L3 L4 L5 L6 L7 RV B1 B2 B3 B4.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (div8_bounds LOW). pose proof (div8_bounds (ac_sp F)).
    exists errv.
    split.
    { destruct AEF as (A1 & A2 & A3 & (rest & LR & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [eapply rw_cells_munchD; [exact A1| exact MU| djg HW]|].
      split; [eapply rw_cells_munchD; [exact A2| exact MU| djg HW]|].
      split; [eapply rw_cells_munchD; [exact A3| exact MU| djg HW]|].
      (*      speed (           ): the extension is CB 4096; its size by change, not djg's cbn (10.8 s u) *)
      exists rest. split; [exact LR| eapply rw_cells_munchD; [exact A4| exact MU| change (Z.of_nat (cells_size _)) with 4096; djg HW]]. }
    split; [eapply stdout_file_munchA; [exact SO| exact MU| djg HW| djg HW]|].
    split; [eapply bytes_at_munchD; [exact PAY| exact MU|]; unfold to_bytes, Prelim.zlength in *; rewrite length_map; djg HW|].
    split; [eapply bytes_at_munchD; [exact CFG| exact MU|]; unfold to_bytes, Prelim.zlength in *; rewrite length_map; djg HW|].
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [unfold RERRNO_A in *; eapply rw_cells_munchD; [exact ERR| exact MU| djg HW]|].
    split; [destruct SPC as [U1 U2]; unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *;
            split; eapply rw_cells_munchD; [exact U1| exact MU| djg HW| exact U2| exact MU| djg HW]|].
    split; [exact MI'|].
    split; [eapply stk_wmono_hi; [exact STK| exact WM| lia]|].
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & BA1 & BA2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. eapply rw_cells_munchD; [exact C1| exact MU| djg HW].
      - eapply bytes_at_munchD; [exact BA1| exact MU| djg HW].
      - eapply bytes_at_munchD; [exact BA2| exact MU| djg HW].
      - repeat (split; [assumption|]). exact XS. }
    split.
    { (* r2 (           ): r2 A_hclearA.A_rt_pages is six runtime ranges by symbol (11-15: one literal range); each
         address lies below dsl.c's statics run, so it misses the window byte by byte *)
      eapply A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WM|]. intros x Hx.
      unfold A_hclearA.A_rt_pages in Hx.
      eapply (disjoint_outside W x 1); [djg HW| lia]. }
    split; [exact SZ'|].
    split; [unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]|].
    split.
    { eapply GS_FRAME; [exact GLOB|]. intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI1.
      split; [| intros X; apply WM; exact X].
      pose proof (div8_bounds a). apply MU.
      rewrite Mem.wa_unsigned by (rewrite shadow_of_div; unfold SHB; lia).
      eapply (disjoint_outside W (shadow_of a) 1); [eapply disjoint_from_g; [exact HW| | | |]| lia];
        rewrite ?shadow_of_div; unfold V_A, A_V_OFF, A_V_SIZE, amem_rng, HIGHMEM_LO, SHB in *;
        [lia| lia| lia| lia]. }
    split.
    { unfold glob_shzS in *.
      (* each is the shadow window of an image global, which the window's pieces miss *)
      assert (DS : forall P len, 0 <= P -> 0 < len -> P + len <= AddrA.img_hi ->
                     disjoint_from W (shadow_of P) (Z.of_nat (nshz P len))).
      { intros P len P0 L0 PL. rewrite nshz_val by lia. pose proof (div8_bounds P). pose proof (div8_bounds (P + len - 1)).
        eapply disjoint_from_g; [exact HW| | | |]; rewrite ?shadow_of_div; unfold V_A, A_V_OFF, A_V_SIZE, amem_rng, HIGHMEM_LO, SHB in *;
          [lia| lia| lia| lia]. }
      assert (SZT : forall P len, shz0 psegs m P len -> 0 <= P -> 0 < len -> P + len <= AddrA.img_hi -> shz0 psegs m' P len)
        by (intros P len HZ P0 L0 PL; eapply shz0_munchA; [exact HZ| exact MU| apply DS; lia]).
      assert (SZU : forall P len, shz psegs m P len -> 0 <= P -> 0 < len -> P + len <= AddrA.img_hi -> shz psegs m' P len).
      { intros P len (r & LAST & U) P0 L0 PL. exists r. split; [exact LAST|]. unfold u8ro in *.
        eapply bytes_at_munchD; [exact U| exact MU|]. unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
        pose proof (nshz_pos P len P0 L0). replace (Z.of_nat (Nat.pred (nshz P len) + 1)) with (Z.of_nat (nshz P len)) by lia.
        apply DS; lia. }
      unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX, RERRNO_A, A_STDOUT_CONST in *.
      repeat match goal with H : _ /\ _ |- _ => destruct H end.
      repeat (lazymatch goal with |- _ /\ _ => split end).
      all: first [ eapply SZU; [eassumption| lia| lia| lia] | eapply SZT; [eassumption| lia| lia| lia] ]. }
    split; [unfold shw in *; eapply wr_at_transport; [exact SHWI| exact WM]|].
    (* V against the image's shadow: amem_rng's two ranges, with their bounds unfolded before djg's unfold *)
    assert (VLS : V_A F + A_V_SIZE <= SHB \/ HIGHMEM_LO <= V_A F) by (unfold amem_rng in RV; lia).
    (* r2: ASpKitB's penvA_m_munchA states its windows by symbol (got_ssp, shad ..): closed terms, computed to numerals
       before djg *)
    eapply penvA_m_munchA; [exact PENV| exact MU| exact WM| | | | | |];
      [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe; repeat split| ..];
      lazymatch goal with |- disjoint_from _ ?A ?k =>
        (* k first: k contains A (shad X - shad A), and changing A first would leave shad X inside k *)
        let a := eval vm_compute in A in let b := eval vm_compute in k in change k with b; change A with a end;
      djg HW.
  Qed.
End KitW.

(** ** dsl_end's window: pieces of dsl.c's statics run, of a callee's stack window from LOW and of its shadow (no V) *)
Definition win_s (F : actxA) (LOW : Z) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (AddrA.d_fa_ready <= fst iv /\ snd iv <= AddrA.d_sc_win + 32)
                            \/ (LOW <= fst iv /\ snd iv <= ac_sp F)
                            \/ (shadow_of LOW <= fst iv /\ snd iv <= shadow_of (ac_sp F))) W.

Lemma win_s_g : forall F LOW W, win_s F LOW W -> win_g F LOW W.
Proof.
  intros F LOW W HW. eapply Forall_impl; [| exact HW].
  intros [l h] [X|[X|X]]; [left| right; right; left| right; right; right]; exact X.
Qed.

Lemma disjoint_from_s : forall F LOW W A k, win_s F LOW W ->
  (A + k <= AddrA.d_fa_ready \/ AddrA.d_sc_win + 32 <= A) -> (A + k <= LOW \/ ac_sp F <= A) ->
  (A + k <= shadow_of LOW \/ shadow_of (ac_sp F) <= A) -> disjoint_from W A k.
Proof.
  intros F LOW W A k HW H0 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Section BlkS.
Context {rc : runConstT}.
(** a heap or fake block (ABase.ablk, below ATOP) misses such a window *)
Lemma blk_disjoint_s : forall F LOW W A n, win_s F LOW W ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk A (A + n) -> A + n <= ATOP -> ATOP + 4096 <= LOW -> ac_sp F <= 2^47 ->
  0 <= n -> disjoint_from W A n.
Proof.
  intros F LOW W A n HW HB HT HL HS N0. pose proof (div8_bounds LOW). pose proof (div8_bounds (ac_sp F)).
  pose proof (@ATOP_lo _) as AL. pose proof (@ATOP_hi _) as AH.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HB.
  eapply disjoint_from_s; [exact HW| | |]; rewrite ?shadow_of_div; unfold SHB in *; lia.
Qed.
End BlkS.

(** the arena chain's cells lie in its blocks *)
Lemma arena_chain_munchA : forall W m m' head ar LA,
  arena_chain psegs m head ar LA -> munch W m m' -> wmono psegs m m' ->
  (forall b, In b LA -> disjoint_from W (ab3_addr b) (ab3_size b)) -> arena_chain psegs m' head ar LA.
Proof.
  intros W m m' head ar LA CH MU WM DB. revert head LA CH DB.
  induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH DB; cbn in CH |- *; try exact CH.
  destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
  exists next. split.
  - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
    pose proof (DB _ (or_introl eq_refl)) as D. unfold ab3_addr, ab3_size in D. cbn [fst snd] in D.
    eapply disjoint_from_sub; [exact D| lia| lia].
  - apply IH; [exact CH'|]. intros b0 Hb0. apply DB. right. exact Hb0.
Qed.

(** the stack's zero shadow below sp over ARM_STACK_A, after a callee rewrote the shadow of its top [k] bytes *)
Lemma stk_shz0_join : forall W m m' SP k,
  0 < k < ARM_STACK_A -> k mod 8 = 0 -> SP mod 8 = 0 -> ARM_STACK_A <= SP -> SP <= 2^47 ->
  stk_shz0 psegs m SP ARM_STACK_A -> munch W m m' ->
  disjoint_from W (shadow_of (SP - ARM_STACK_A)) (Z.of_nat (nshz (SP - ARM_STACK_A) (ARM_STACK_A - k))) ->
  stk_shz0 psegs m' SP k -> stk_shz0 psegs m' SP ARM_STACK_A.
Proof.
  intros W m m' SP k K0 K8 S8 SA S47 Z0 MU DJ Z1. unfold stk_shz0 in *.
  assert (E : shz0 psegs m' (SP - ARM_STACK_A) ((ARM_STACK_A - k) + k)).
  { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app;
      [lia| lia| lia| unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia
                     | unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia| lia| |].
    - eapply shz0_munchA; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact Z0]| exact MU| exact DJ];
        lia.
    - replace (SP - ARM_STACK_A + (ARM_STACK_A - k)) with (SP - k) by lia. exact Z1. }
  replace ((ARM_STACK_A - k) + k) with ARM_STACK_A in E by lia. exact E.
Qed.

(** cells of the right total size are one byte block *)
Lemma rw_cells_as_CB : forall m A cs n, rw_cells psegs m A cs -> cells_size cs = n -> rw_cells psegs m A [CB n (cells_bytes cs)].
Proof.
  intros m A cs n H E. pose proof H as ((WF & _) & _).
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.rw_cells_recast; [exact H| | |].
  - cbn [cells_wf cell_wf]. split; [rewrite (cells_bytes_length cs WF); exact E| exact I].
  - cbn [cells_bytes cbytes]. apply app_nil_r.
  - cbn [cells_size csize]. lia.
Qed.

(** the four scratch-base words of the frame. r2 (           ; r2 ArmStmtA.aflo_cells words 56, 58, 59, 61 and
    ASpFrame.A_SCW/SCD/SCO/SCI_BASE): 448 = sc_win's base, 464 = sc_dict's, 472 = sc_out's, 488 = sc_in's (456 is SHB,
    480 the repeat counter). 11-15: 432, 440, 448 (sc_win, sc_dict, sc_out) and 464 (sc_in). Users: A_fr_E0a *)
(** Orig/ r0: the original reaches the four statics through `auipc` bases kept in the frame (ASpFrame.sc_bases says
    where each static lies from its base); the twin read four slots of the patched frame *)
Lemma slots_scA : forall m A FB T X, rw_cells psegs m A (aflo_cells FB T X) ->
  rw_cells psegs m (A + 448) [C8 (Z_to_bv 64 AddrA.p_target_run__52c)]
  /\ rw_cells psegs m (A + 464) [C8 (Z_to_bv 64 AddrA.p_target_run__524); C8 (Z_to_bv 64 AddrA.p_target_run__51c)]
  /\ rw_cells psegs m (A + 488) [C8 (Z_to_bv 64 AddrA.p_target_run__514)].
Proof.
  ltac2:(KReplay.run1z (kr_t_ASpKitW ()) [] "##8Xp%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/%O1S15O1g002;Q10Q11Q!sA'pB1000g002]S16Q16g003;g004Lg005]S17g006bS18f4f3g007jS19f2f1f0O3O4g009>S1:Q17Q18f5g009YS1;f4g00:6S1<Q!tu7:TS1=Q1=Q!t{%S1>O1S1?!t~'!s$$2g00;9S1@g00;YS1Ag00<]S1Bg00=aS1CQ15Q!t-,=!s+'=!s51!sA;2!s_-3!tG0!s$6S1DO1S1E!s<02!vr$>GS1FQ1AO1!v-&>g!v''Q1;f4Q!uy3=Q!u_3Q1@Q1AQ1BQ!uK6!t|%EO1S1G!tK1!s]@2Q!sU5!tu+3O4S1H!tu>!vG+>!tx0!tzF!s`%D!s]3!tM04S1I!xM$?BS1J!tO&g00@\S1Kg00A<S1Lg00BDS1MQ!xg$BcS1NQ!s%~!s%lg00CBS1OO!yM$P!v#2!s$~O1S1QQ19f3f2f1O3S1RO!{?%2S1Sg00CaS1T!x'$QQ1RO3S1U!u%$O!{-$D?S1Vf5f4Q1RQ1Qf0O5O5!y9,SQ!wQ$!sW'Q1UO3O4f0i202H1pB2120Q1:Q1HQ1IQ!xD+Q1KQ1L!sb-NQ1Q!tz%WQ!to/XQ!tj&!s=%S1YQ1PQ!t`-W!t`3X!s|'PQ1Y!t[%!tU'!tL?NQ1W!vM'Z!tQ0[!tQ'!s=%S1\!ud,!tV,Z!tV3[!v83\!t[/O4O4i211HpB0121i221X!s1$2i231T!s1$3i242FB!s2$4i251A!s1$5i261m!s1$6o").
Qed.

(** Orig/ r0: a [win_g] window below target_run's frame base: the callee's stack pieces end at ac_s1 F *)
Definition win_g1 (F : actxA) (LOW : Z) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (AddrA.d_fa_ready <= fst iv /\ snd iv <= AddrA.d_sc_win + 32)
                            \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)
                            \/ (LOW <= fst iv /\ snd iv <= ac_s1 F)
                            \/ (shadow_of LOW <= fst iv /\ snd iv <= shadow_of (ac_s1 F))) W.

Lemma win_g1_g : forall F LOW W, win_g1 F LOW W -> 0 <= ac_s1 F -> ac_s1 F <= ac_sp F -> win_g F LOW W.
Proof.
  intros F LOW W HW S0 SS. eapply Forall_impl; [| exact HW].
  pose proof (div8_bounds (ac_s1 F)). pose proof (div8_bounds (ac_sp F)).
  intros [l h] [X|[X|[X|X]]]; cbn [fst snd] in *; [left; exact X| right; left; exact X| right; right; left; lia|].
  right. right. right. rewrite !shadow_of_div in *. lia.
Qed.

Lemma outside_g1 : forall F LOW W x, win_g1 F LOW W ->
  ~ (AddrA.d_fa_ready <= x < AddrA.d_sc_win + 32) ->
  ~ (V_A F <= x < V_A F + A_V_SIZE) -> ~ (LOW <= x < ac_s1 F) -> ~ (shadow_of LOW <= x < shadow_of (ac_s1 F)) ->
  outside W x.
Proof.
  intros F LOW W x HW H0 H1 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

(** the spine-private cells across a [win_g1] window (ASpKitS.sprivA_munchVSS with the statics run) *)
(** Orig/ r0: over ASpInv r1's sprivA, through ASpKitS.sprivA_eqonA *)
Lemma sprivA_munchG : forall F SPE T X hv sn st h2 sv m m' W LOW,
  sprivA F SPE T X hv sn st h2 sv m -> munch W m m' -> wmono psegs m m' -> win_g1 F LOW W ->
  amem_rng (ac_fr F) 2048 -> HIGHMEM_LO <= LOW -> AddrA.img_hi <= ac_fr F ->
  ac_fr F + 2048 <= LOW -> LOW <= ac_s1 F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> ac_sp F <= SPE ->
  SPE <= 2^47 -> sprivA F SPE T X hv sn st h2 sv m'.
Proof.
  intros F SPE T X hv sn st h2 sv m m' W LOW SP MU WM HW RF HL HI F1 LS ESP LE S47.
  pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. unfold amem_rng in RF.
  eapply sprivA_eqonA; [exact SP| exact ESP| exact LE| | | |].
  - intros a Ha. apply (eqon_munchA W); [exact MU| exact WM| lia|].
    eapply outside_g1; [exact HW| | | |]; unfold V_A, A_V_OFF, A_V_SIZE; rewrite ?shadow_of_div;
      unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia.
  - intros a Ha. apply (eqon_munchA W); [exact MU| exact WM| lia|].
    eapply outside_g1; [exact HW| | | |]; unfold V_A, A_V_OFF, A_V_SIZE; rewrite ?shadow_of_div;
      unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia.
  - intros a Ha. rewrite shadow_of_div in Ha.
    apply (eqon_munchA W); [exact MU| exact WM| unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia|].
    eapply outside_g1; [exact HW| | | |]; unfold V_A, A_V_OFF, A_V_SIZE; rewrite ?shadow_of_div;
      unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia.
  - intros a Ha. unfold nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
    rewrite shadow_of_div in Ha.
    apply (eqon_munchA W); [exact MU| exact WM| unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia|].
    eapply outside_g1; [exact HW| | | |]; unfold V_A, A_V_OFF, A_V_SIZE; rewrite ?shadow_of_div;
      unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia.
Qed.

Section KitS.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.

  (** the heap across such a window: the statics run is a client image range of the heap interface *)
  Lemma AHEAP_frame_s : forall F LOW W L RNG st LB m m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m -> munch W m m' -> wmono psegs m m' ->
    win_s F LOW W ->
    (exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                /\ fst iv <= AddrA.d_fa_ready /\ AddrA.d_sc_win + 32 <= snd iv) ->
    ATOP + 4096 <= LOW -> LOW <= ac_sp F -> ac_sp F <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m'.
  Proof.
    intros F LOW W L RNG st LB m m' HP MU WM HW ACI L1 L2 L3.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
    eapply Forall_impl; [| exact HW]. intros [l h] X. cbn in X |- *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
    destruct X as [X|[X|X]].
    - left. right. left. destruct ACI as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
    - left. left. lia.
    - right. right. left. rewrite !shadow_of_div in X. pose proof (div8_bounds LOW). pose proof (div8_bounds (ac_sp F)).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF. unfold SHB in X. lia.
  Qed.

  (** what such a window keeps (presFA over winFA): it misses every client address of the caller *)
  Lemma presFA_s : forall F SPE m m' W LOW RNG st LB,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st (map to_ablock LB ++ ac_fk F) m ->
    incl (ac_lb F) LB ->
    munch W m m' -> wmono psegs m m' -> win_s F LOW W -> ATOP + 4096 <= LOW -> LOW <= ac_sp F -> ac_sp F <= 2^47 ->
    (forall b, In b (ac_fk F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b)) ->
    presFA AI F (winFA F SPE) m m'.
  Proof.
    intros F SPE m m' W LOW RNG st LB HP INC MU WM HW L1 L2 L3 FKA a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite Mem.wa_unsigned by lia.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (div8_bounds LOW). pose proof (div8_bounds (ac_sp F)).
    assert (OUT : (a + 1 <= AddrA.d_fa_ready \/ AddrA.d_sc_win + 32 <= a) -> (a + 1 <= LOW \/ ac_sp F <= a) ->
                  (a + 1 <= shadow_of LOW \/ shadow_of (ac_sp F) <= a) -> outside W a).
    { intros O1 O2 O3. eapply (disjoint_outside W a 1); [eapply disjoint_from_s; eassumption| lia]. }
    unfold aclientA, winFA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - apply OUT; rewrite ?shadow_of_div; unfold SHB in *; lia.
    - destruct b as [[p A] n]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n)
                      (map to_ablock LB ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity| apply INC; exact Hb]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN) as (_ & ABR & _).
      destruct ABR as (ABK & _ & ATP & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK.
      apply OUT; rewrite ?shadow_of_div; unfold SHB in *; lia.
    - pose proof (FKA _ Hb) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      apply OUT; rewrite ?shadow_of_div; unfold SHB in *; lia.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI1. unfold alib_w, A_DSLC_LO, A_DSLC_HI in NA.
      apply OUT; rewrite ?shadow_of_div; unfold SHB in *; lia.
    - (* r2 (           ): ABase.ablk's two ranges by name (11-15: the 11-15 image top, KLS and HighMem's start as
         literals) *)
      assert (A' : (ac_sp F <= a' < 2^47)
                   \/ (AddrA.img_hi <= a' /\ a' + 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
                   \/ (HIGHMEM_LO <= a' /\ a' < ATOP)).
      { destruct Ha' as [X|(b & Hb & Hr)]; [left; exact X|]. pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO. right. lia. }
      pose proof (div8_bounds a').
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in A'.
      apply OUT; rewrite ?shadow_of_div; unfold SHB in *; lia.
  Qed.
End KitS.
