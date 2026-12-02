(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*                        (            , for            ; api r2         , ASAN+UBSAN pin                     ,
   lps         ):                           ,                 11-15 ASan+UBSan text                            (            unreplayed edition,
   md5                                 ) by                   k1 (=                          e1 + the            kit path rule): module paths
   only. Image values and forced changes: see the RETARGET notes below this header. *)
(* RETARGET r1 (                   ..       ;            's rules of       , event         ; its YES        /       ), by meaning, not by the tool's
   next-symbol match (                              was run for the candidates only):
   - KitS proof, the fake-frame / client range assert:          (the 11-15 image top = 11-15 ABase.AIMG_HI) ->
     AddrAU.img_hi (AU ABase.AIMG_HI := AddrAU.img_hi). 0x7fff7000 (= AU ABase.KLS, the end of LowMem below the low
     shadow) and 0x10007fff8000 (the start of HighMem, as AU ABase.ablk writes it, 17594333495296): ASan layout
     constants, not program addresses. They keep their form, with                 rows (    ).
   - DROPPED (                  , option (a)): Lemma slots_scA (11-15's single slot block; AU: four runs, the scratch
     bases in run4). Only user A_fr_RE: AU_S10_SRE's holder states the AU form. (ASpKitB drops set_flagsA, slots_reA,
     slots_set_flagsA for the same reason.)
   - STATEMENT, sprivA_munchG (            APPROVED       ): the real-frame band ac_sp F + 480 <= SPE <= ac_sp F + 512 ->
     ac_sp F + ASpFrame.A_TR_REAL <= SPE <= ac_sp F + A_TR_REAL + 32; proof over the AU sprivA / r4 pscratchA (as ASpKit).
   - the penvA_m_munchA call unfolds F_syscalls.got_ssp / ssp_guard before djg (they are Definitions now).
   - the rt-cells span (           's A_hclearA r2,         ,                   ): [AddrAU.seg2_lo, AddrAU.d__ZN6__asan11kHighMemEndE + 24),
     the span of every cell rt_cellsA reads (the win_g windows write dsl.c's statics run, above it).
   - (earlier) the rt-cells span         ..         at the rt_cellsA_munch call (the 11-15 A_hclearA premise) ->
     AddrAU.seg2_lo .. AddrAU.seg3_hi, the premise of the AU A_hclearA.rt_cellsA_munch (           ,         ). *)
(*                             (      ): over                                                              2 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                  (md5         ): rule 2; split partly twinned statements (DUA: Both:DAImg StdioFilesA RTlsA | shared:ModelA | Both:ShadowA StackA ShadowWrA LayoutA; DslSpec: shared:VmCells VmRepA | Both:SpineStmtA); body whole paths to twinned texts given `Both.`: AsanW.ABase 26, AsanW.AMalloc_iface 14, AsanW.Stdio_kit 1, DUA.Sp.ShadowKitA 2; `       ` -> `       ` at l.120; `       ` -> `       ` at l.120; `        ` -> `        ` at l.354; `(A + 280)` -> `(A + 248)` at l.241, 246; `rw_cells_skipB _ _ _ 34 H` -> `rw_cells_skipB _ _ _ 30 H` at l.244; `(A + 8 + 272)` -> `(A + 8 + 240)` at l.246; `(280 .. 304: sc_win` -> `(248 .. 272: sc_win` at l.239. *)
(* reloc14 1d3eaeec0559766409805cdcedae8038 *)
(*            ((e) the ASan spine, r0 DRAFT,           ): transports across the general spine window, as the
   callee-calling fragments write it (dsl_end, the arena release, dsl_begin, the prologue): pieces of dsl.c's statics
   run [d_fa_ready, d_sc_win + 32), of V, of a callee's stack window below sp (from LOW) and of that window's shadow.
   The stack's zero shadow is not transported (a callee rewrites its window's shadow): the caller supplies it. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKitB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

(** dsl.c's statics run, a callee's stack window from LOW, its shadow, V *)
Definition win_g (F : actxA) (LOW : Z) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (AddrAU.d_fa_ready <= fst iv /\ snd iv <= AddrAU.d_sc_win + 32)
                            \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)
                            \/ (LOW <= fst iv /\ snd iv <= ac_sp F)
                            \/ (shadow_of LOW <= fst iv /\ snd iv <= shadow_of (ac_sp F))) W.

Lemma disjoint_from_g : forall F LOW W A k, win_g F LOW W ->
  (A + k <= AddrAU.d_fa_ready \/ AddrAU.d_sc_win + 32 <= A) ->
  (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> (A + k <= LOW \/ ac_sp F <= A) ->
  (A + k <= shadow_of LOW \/ shadow_of (ac_sp F) <= A) -> disjoint_from W A k.
Proof.
  intros F LOW W A k HW H0 H1 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Section KitW.
  Context {rc : runConstT}.

  (** a stack fact above the image survives anything that keeps every mapping *)
  Lemma stk_wmono_hi : forall m m' lo hi, stk psegs m lo hi -> wmono psegs m m' -> AddrAU.img_hi <= lo -> stk psegs m' lo hi.
  Proof.
    intros m m' lo hi (S0 & S1 & S2) WM HI. split; [exact S0|]. split; [exact S1|].
    intros a Ha. destruct (S2 a Ha) as (WV & b & Hb). pose proof (WM _ WV) as WV'.
    split; [exact WV'|].
    rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia).
    rewrite ref_wview_overlay in WV' by (rewrite Mem.wa_unsigned by lia; lia).
    destruct (m' (Mem.wa a)) as [b'|]; [eexists; reflexivity| contradiction].
  Qed.

  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.

  #[local] Ltac djg HW := eapply disjoint_from_g; [exact HW| | | |]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
    unfold V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, HIGHMEM_LO, amem_rng in *; rewrite ?shadow_of_div; unfold SHB in *; lia.

  Lemma BaseA_munch_g : forall F d st m m' W LOW,
    BaseA glob_shzA F d st m -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' -> win_g F LOW W ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A ->
    ac_lo F <= LOW -> LOW <= ac_sp F -> ac_sp F <= ac_ab F -> ac_ab F <= 2^47 -> ATOP <= ac_lo F ->
    V_A F + A_V_SIZE <= ac_lo F -> AddrAU.img_hi <= V_A F -> amem_rng (V_A F) A_V_SIZE ->
    ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr (ac_buf F) /\ ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS)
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
      exists rest. split; [exact LR|].
      (*      the extension is one CB 4096 cell; state its size before djg's cbn (the unary nat is slow, as in ASpKitB) *)
      eapply rw_cells_munchD; [exact A4| exact MU|].
      change (Z.of_nat (cells_size [CB 4096 _])) with 4096. djg HW. }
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
    { destruct AUX as (av & auvs & aur & rnd & C1 & BA1 & BA2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auvs, aur, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. eapply rw_cells_munchD; [exact C1| exact MU| djg HW].
      - eapply bytes_at_munchD; [exact BA1| exact MU| djg HW].
      - eapply bytes_at_munchD; [exact BA2| exact MU| djg HW].
      - repeat (split; [assumption|]). exact XS. }
    split.
    { eapply A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WM|]. intros x Hx.
      eapply (disjoint_outside W AddrAU.seg2_lo (AddrAU.d__ZN6__asan11kHighMemEndE + 24 - AddrAU.seg2_lo)); [djg HW| lia]. }
    split; [exact SZ'|].
    split; [unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]|].
    split.
    { eapply GS_FRAME; [exact GLOB|]. intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI1.
      split; [| intros X; apply WM; exact X].
      pose proof (div8_bounds a). apply MU.
      rewrite Mem.wa_unsigned by (rewrite shadow_of_div; unfold SHB; lia).
      eapply (disjoint_outside W (shadow_of a) 1); [eapply disjoint_from_g; [exact HW| | | |]| lia];
        rewrite ?shadow_of_div; unfold V_A, A_V_OFF, A_V_SIZE, amem_rng, HIGHMEM_LO, SHB in *;
        [lia| lia| lia| lia]. }
    split.
    { unfold glob_shzS in *.
      (* each is the shadow window of an image global, which the window's pieces miss *)
      assert (DS : forall P len, 0 <= P -> 0 < len -> P + len <= AddrAU.img_hi ->
                     disjoint_from W (shadow_of P) (Z.of_nat (nshz P len))).
      { intros P len P0 L0 PL. rewrite nshz_val by lia. pose proof (div8_bounds P). pose proof (div8_bounds (P + len - 1)).
        eapply disjoint_from_g; [exact HW| | | |]; rewrite ?shadow_of_div; unfold V_A, A_V_OFF, A_V_SIZE, amem_rng, HIGHMEM_LO, SHB in *;
          [lia| lia| lia| lia]. }
      assert (SZT : forall P len, shz0 psegs m P len -> 0 <= P -> 0 < len -> P + len <= AddrAU.img_hi -> shz0 psegs m' P len)
        by (intros P len HZ P0 L0 PL; eapply shz0_munchA; [exact HZ| exact MU| apply DS; lia]).
      assert (SZU : forall P len, shz psegs m P len -> 0 <= P -> 0 < len -> P + len <= AddrAU.img_hi -> shz psegs m' P len).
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
    eapply penvA_m_munchA; [exact PENV| exact MU| exact WM| | | | | |];
      [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashsafe; repeat split| ..];
      try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard; djg HW.
  Qed.
End KitW.

(** ** dsl_end's window: pieces of dsl.c's statics run, of a callee's stack window from LOW and of its shadow (no V) *)
Definition win_s (F : actxA) (LOW : Z) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (AddrAU.d_fa_ready <= fst iv /\ snd iv <= AddrAU.d_sc_win + 32)
                            \/ (LOW <= fst iv /\ snd iv <= ac_sp F)
                            \/ (shadow_of LOW <= fst iv /\ snd iv <= shadow_of (ac_sp F))) W.

Lemma win_s_g : forall F LOW W, win_s F LOW W -> win_g F LOW W.
Proof.
  intros F LOW W HW. eapply Forall_impl; [| exact HW].
  intros [l h] [X|[X|X]]; [left| right; right; left| right; right; right]; exact X.
Qed.

Lemma disjoint_from_s : forall F LOW W A k, win_s F LOW W ->
  (A + k <= AddrAU.d_fa_ready \/ AddrAU.d_sc_win + 32 <= A) -> (A + k <= LOW \/ ac_sp F <= A) ->
  (A + k <= shadow_of LOW \/ shadow_of (ac_sp F) <= A) -> disjoint_from W A k.
Proof.
  intros F LOW W A k HW H0 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Section BlkS.
Context {rc : runConstT}.
(** a heap or fake block (ABase.ablk, below ATOP) misses such a window *)
Lemma blk_disjoint_s : forall F LOW W A n, win_s F LOW W ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A (A + n) -> A + n <= ATOP -> ATOP + 4096 <= LOW -> ac_sp F <= 2^47 ->
  0 <= n -> disjoint_from W A n.
Proof.
  intros F LOW W A n HW HB HT HL HS N0. pose proof (div8_bounds LOW). pose proof (div8_bounds (ac_sp F)).
  pose proof (@ATOP_lo _) as AL. pose proof (@ATOP_hi _) as AH.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HB.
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
  { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app;
      [lia| lia| lia| unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia
                     | unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia| lia| |].
    - eapply shz0_munchA; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact Z0]| exact MU| exact DJ];
        lia.
    - replace (SP - ARM_STACK_A + (ARM_STACK_A - k)) with (SP - k) by lia. exact Z1. }
  replace ((ARM_STACK_A - k) + k) with ARM_STACK_A in E by lia. exact E.
Qed.

(** cells of the right total size are one byte block *)
Lemma rw_cells_as_CB : forall m A cs n, rw_cells psegs m A cs -> cells_size cs = n -> rw_cells psegs m A [CB n (cells_bytes cs)].
Proof.
  intros m A cs n H E. pose proof H as ((WF & _) & _).
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_recast; [exact H| | |].
  - cbn [cells_wf cell_wf]. split; [rewrite (cells_bytes_length cs WF); exact E| exact I].
  - cbn [cells_bytes cbytes]. apply app_nil_r.
  - cbn [cells_size csize]. lia.
Qed.

(* DROPPED from the AU kit (           's decision       , option (a)): the 11-15 Lemma slots_scA (the four scratch-base
   slots read out of 11-15's single slot block slotsA_cells). AU has four slot runs (ASpFrame.slotsA_run1 .. 4; the
   scratch-static bases ta_scw / ta_scd / ta_sco / ta_sci sit in run4); its only 11-15 user is A_fr_RE (row AU_S10_SRE),
   whose holder states the AU form inside the row. See also ASpKitB's note (set_flagsA, slots_reA, slots_set_flagsA). *)

(* AU RE-DESIGN (ASpInv r1 / ArmStmtA r4): the slot runs and the locals band's shadow replace the 11-15 slotsA_cells *)
#[local] Ltac csz := cbn [cells_size csize sv_cells saves_cells wcells slotsA_run1 slotsA_run2 slotsA_run3 slotsA_run4
                          fkband_cells fkband_sh concat fkhdr_cells map repeat app Nat.add Z.of_nat
                          Pos.of_succ_nat Pos.succ].
#[local] Ltac shsub Z SW :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 _ _ _ _ =>
      lazymatch type of Z with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 _ _ ?P ?L =>
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub _ _ P L); [lia| lia| lia| lia| lia| exact Z] end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw _ _ _ _ =>
      lazymatch type of SW with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw _ _ ?P ?L =>
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub _ _ P L); [lia| lia| lia| lia| lia| exact SW] end
  end.
#[local] Ltac shsub8 Z SW :=
  split; [shsub Z SW|]; split; [shsub Z SW|]; split; [shsub Z SW|]; split; [shsub Z SW|];
  split; [shsub Z SW|]; split; [shsub Z SW|]; split; [shsub Z SW| shsub Z SW].
#[local] Ltac djg2 HW := eapply disjoint_from_g; [exact HW| | | |]; unfold V_A, A_V_OFF, A_V_SIZE; csz;
  rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO in *; lia.

(** the spine-private cells across a [win_g] window (sprivA_munchVSS with the statics run) *)
Lemma sprivA_munchG : forall F SPE s sv m m' W LOW,
  sprivA F SPE s sv m -> munch W m m' -> wmono psegs m m' -> win_g F LOW W ->
  amem_rng (V_A F) A_V_SIZE -> amem_rng (ac_fr F) 2048 -> HIGHMEM_LO <= LOW -> AddrAU.img_hi <= ac_fr F ->
  ac_fr F + 2048 <= LOW -> LOW <= ac_sp F -> ac_s1 F = ac_sp F ->
  ac_sp F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_REAL <= SPE <= ac_sp F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_REAL + 32 ->   (* AU RE-DESIGN: the AU real frame (640; tr_s1_cases: SPE - 640 or SPE - 656); 11-15 (both): 480 .. 512 *)
  TR_STACK_A <= SPE ->
  SPE <= 2^47 -> sprivA F SPE s sv m'.
Proof.
  (* AU RE-DESIGN (ASpInv r1 sprivA, ArmStmtA r4 pscratchA), as ASpKit.sprivA_munchVSS *)
  intros F SPE s sv m m' W LOW ((T1 & T2 & T3 & T4) & (j1 & P2) & P3 & ((k1 & Q1) & (k2 & Q2) & (k3 & Q3) & (k4 & Q4) & (k5 & Q5) & Q6 & _ & _ & _ & _ & _ & _ & _ & _)
    & P5 & FK & Z1 & Z2 & SW) MU WM HW RV RF HL HI F1 LS S1 SP1 SP2 SP3.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_REAL in SP1.
  pose proof RF as RF'. unfold amem_rng in RF'.
  destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j3 & K4) & K5 & K6 & K7).
  pose proof (shadow_band (ac_fr F) ltac:(lia)) as (B1 & B2). rewrite shadow_of_div in B1, B2.
  pose proof (div8_bounds (ac_fr F)). pose proof (div8_bounds LOW). pose proof (div8_bounds (ac_sp F)).
  unfold sprivA, fkprivA, slots_cellsA, pscratchA.
  unfold A_TR_LINE, A_TR_SLOT_FR2, A_TR_SAVES, A_TR_REAL, TR_STACK_A, A_TR_FRAME, ARM_STACK_A, A_SLOT_RUN1, A_SLOT_RUN2, A_SLOT_RUN3,
    A_SLOT_RUN4, A_SCR1, A_SCR2, A_SCR3, A_SCR4, A_TR_LOCALS in *.
  pose proof (nshz_val (ac_sp F) (SPE - ac_sp F) ltac:(lia) ltac:(lia)) as NV.
  pose proof (div8_bounds (ac_sp F + (SPE - ac_sp F) - 1)).
  assert (Z1' : shz0 psegs m' (ac_sp F) (SPE - ac_sp F)).
  { eapply shz0_munchA; [exact Z1| exact MU|]. rewrite NV.
    eapply disjoint_from_g; [exact HW| | | |]; rewrite ?shadow_of_div; unfold V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO in *;
      lia. }
  assert (SW' : shw psegs m' (ac_sp F) (SPE - ac_sp F)) by (unfold shw in *; eapply wr_at_transport; [exact SW| exact WM]).
  split.
  { split; [eapply rw_cells_munchD; [exact T1| exact MU| djg2 HW]|].
    split; [eapply rw_cells_munchD; [exact T2| exact MU| djg2 HW]|].
    split; [eapply rw_cells_munchD; [exact T3| exact MU| djg2 HW]| eapply rw_cells_munchD; [exact T4| exact MU| djg2 HW]]. }
  split; [exists j1; eapply rw_cells_munchD; [exact P2| exact MU| djg2 HW]|].
  split; [eapply rw_cells_munchD; [exact P3| exact MU| djg2 HW]|].
  split.
  { split; [exists k1; eapply rw_cells_munchD; [exact Q1| exact MU| djg2 HW]|].
    split; [exists k2; eapply rw_cells_munchD; [exact Q2| exact MU| djg2 HW]|].
    split; [exists k3; eapply rw_cells_munchD; [exact Q3| exact MU| djg2 HW]|].
    split; [exists k4; eapply rw_cells_munchD; [exact Q4| exact MU| djg2 HW]|].
    split; [exists k5; eapply rw_cells_munchD; [exact Q5| exact MU| djg2 HW]|].
    split; [eapply rw_cells_munchD; [exact Q6| exact MU|];
            eapply disjoint_from_g; [exact HW| | | |]; rewrite ?shadow_of_div; csz;
            unfold V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO in *; lia|].
    shsub8 Z1' SW'. }
  split; [eapply rw_cells_munchD; [exact P5| exact MU| djg2 HW]|].
  split.
  { split; [eapply rw_cells_munchD; [exact K1| exact MU| djg2 HW]|].
    split; [exists j2; eapply rw_cells_munchD; [exact K2| exact MU| djg2 HW]|].
    split; [exists ln; eapply rw_cells_munchD; [exact K3| exact MU| djg2 HW]|].
    split; [exists j3; eapply rw_cells_munchD; [exact K4| exact MU| djg2 HW]|].
    split; [eapply rw_cells_munchD; [exact K5| exact MU| djg2 HW]|].
    split; [eapply rw_cells_munchD; [exact K6| exact MU|]| eapply rw_cells_munchD; [exact K7| exact MU|]];
      (eapply disjoint_from_g; [exact HW| | | |]); rewrite ?shadow_of_div; csz;
      unfold V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO in *; lia. }
  split; [exact Z1'|].
  split; [eapply stk_munchA; [exact Z2| exact MU| exact WM| djg2 HW]|].
  exact SW'.
Qed.

Section KitS.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  (** the heap across such a window: the statics run is a client image range of the heap interface *)
  Lemma AHEAP_frame_s : forall F LOW W L RNG st LB m m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m -> munch W m m' -> wmono psegs m m' ->
    win_s F LOW W ->
    (exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                /\ fst iv <= AddrAU.d_fa_ready /\ AddrAU.d_sc_win + 32 <= snd iv) ->
    ATOP + 4096 <= LOW -> LOW <= ac_sp F -> ac_sp F <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m'.
  Proof.
    intros F LOW W L RNG st LB m m' HP MU WM HW ACI L1 L2 L3.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
    eapply Forall_impl; [| exact HW]. intros [l h] X. cbn in X |- *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
    destruct X as [X|[X|X]].
    - left. right. left. destruct ACI as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
    - left. left. lia.
    - right. right. left. rewrite !shadow_of_div in X. pose proof (div8_bounds LOW). pose proof (div8_bounds (ac_sp F)).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. unfold SHB in X. lia.
  Qed.

  (** what such a window keeps (presFA over winFA): it misses every client address of the caller *)
  Lemma presFA_s : forall F SPE m m' W LOW RNG st LB,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st (map to_ablock LB ++ ac_fk F) m ->
    incl (ac_lb F) LB ->
    munch W m m' -> wmono psegs m m' -> win_s F LOW W -> ATOP + 4096 <= LOW -> LOW <= ac_sp F -> ac_sp F <= 2^47 ->
    (forall b, In b (ac_fk F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b)) ->
    presFA AI F (winFA F SPE) m m'.
  Proof.
    intros F SPE m m' W LOW RNG st LB HP INC MU WM HW L1 L2 L3 FKA a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite Mem.wa_unsigned by lia.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (div8_bounds LOW). pose proof (div8_bounds (ac_sp F)).
    assert (OUT : (a + 1 <= AddrAU.d_fa_ready \/ AddrAU.d_sc_win + 32 <= a) -> (a + 1 <= LOW \/ ac_sp F <= a) ->
                  (a + 1 <= shadow_of LOW \/ shadow_of (ac_sp F) <= a) -> outside W a).
    { intros O1 O2 O3. eapply (disjoint_outside W a 1); [eapply disjoint_from_s; eassumption| lia]. }
    unfold aclientA, winFA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - apply OUT; rewrite ?shadow_of_div; unfold SHB in *; lia.
    - destruct b as [[p A] n]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n)
                      (map to_ablock LB ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity| apply INC; exact Hb]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN) as (_ & ABR & _).
      destruct ABR as (ABK & _ & ATP & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
      apply OUT; rewrite ?shadow_of_div; unfold SHB in *; lia.
    - pose proof (FKA _ Hb) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      apply OUT; rewrite ?shadow_of_div; unfold SHB in *; lia.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI1. unfold alib_w, A_DSLC_LO, A_DSLC_HI in NA.
      apply OUT; rewrite ?shadow_of_div; unfold SHB in *; lia.
    - assert (A' : (ac_sp F <= a' < 2^47) \/ (AddrAU.img_hi <= a' /\ a' + 1 <= 0x7fff7000) \/ (0x10007fff8000 <= a' /\ a' < ATOP)).
      { destruct Ha' as [X|(b & Hb & Hr)]; [left; exact X|]. pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK. right. lia. }
      pose proof (div8_bounds a').
      apply OUT; rewrite ?shadow_of_div; unfold SHB in *; lia.
  Qed.
End KitS.
