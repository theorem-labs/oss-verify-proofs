(*                        (claim              , re-taken by      from                     ;           's split): THE r2
   ASan D17b/DUA/Tr2/Sp/ASpKitB.v, from              's draft =         D17b/DUA/Sp/ASpKitB.v through           's
   relabel + repath (0 replay lines). 11-15 names kept. TWO STATEMENT GROUPS RESTATED FOR r2, everything else as 11-15:
   (1) penvA_m_munchA: its five windows were 11-15 numerals; r2 states them by symbol, one per conjunct of r2
       PenvA.penvA_m (F_syscalls.got_ssp; Stdio_kit.RBstdout's shadow window; [img_lo, _start) and its shadow, the
       bound r2 PenvA.astr_memA puts on every spine string);
   (2) set_flagsA / slots_reA / slots_set_flagsA: r2's frame has ONE flag word (any_failed at s1 + 256; no status
       word), the repeat counter at s1 + 480 (r2 ArmStmtA.aflo_cells): set_flagsA T af, slots at 256 / 368 / 480,
       the flag store's window [s1 + 256, s1 + 264). Their one user is A_fr_RE. The 11-15 headers follow. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 over the mover's
   twin           WHAT DIFFERS: ONLY THE LAST PART, the frame's flag words. The twin's [set_flagsA], [slots_reA] and
   [slots_set_flagsA] speak of the PATCHED frame's slot record (trslotsA: the flags at s1 + 104 / + 112, rep_last at
   + 224, rep at + 320), which the original's frame does not have. Here they are stated over the contract's frame
   words (ArmStmtA.aflo_cells with the spine's words [T : atrsA]): the two flag words are at s1 + 248 (any_failed)
   and s1 + 256 (status), the repeat counter at s1 + 456, config[0] & 3 at s1 + 368. Everything above that part is
   the twin's, byte for byte. Seeded from the round o3 twin         ; the run of record's twin          (round o6)
   differs from it in ONE line (the image range at `DB [a1115] ([a1115] - [a1115])`), which is taken here.
   r1 (          ): ONE LEMMA ADDED, [BaseA_munch_rfI] (BaseA across a window INSIDE the real frame: the repeat
   end's flag stores; see its comment). Nothing of r0 76d94c89 is changed. *)
(* reloc14 57e4d06b4c334708ddc23150717227cb *)
(*            ((e) the ASan spine, r0 DRAFT,           ): transports of the cut-point invariants' pieces (ASpInv's
   BaseA and statics0A) across a write window that lies in target_run's real frame [ac_sp, SPE) (the slots, the saves,
   S): every piece is image, heap, stack below ac_sp, the auxv above SPE, or shadow, so the window misses it. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require F_syscalls Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

#[local] Ltac rwi MU DB H := eapply rw_cells_munchD; [exact H| exact MU| apply DB; cbn; lia].

(** ** PenvA's memory facts across a window that misses their cells (      's A_s0kit.penvA_m_munch).
    r2 (           , from              's mapping by meaning): the 11-15 statement had its five windows as 11-15
    numerals; r2 states them by symbol, one per conjunct of r2 PenvA.penvA_m: the stack protector's .got slot
    (F_syscalls.got_ssp) and guard; stdout's shadow window (Stdio_kit.RBstdout: shad of its r_rlo .. r_rhi); the
    read-only part [img_lo, _start) that holds every spine string (r2 PenvA.astr_memA: a + len + 8 <= _start), and
    its shadow. *)
Section PenvKitA.
  Context {rc : runConstT}.
  Local Notation shad := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad.

  Lemma disjoint_from_subA : forall W A k A' k', disjoint_from W A k -> A <= A' -> A' + k' <= A + k -> disjoint_from W A' k'.
  Proof.
    induction W as [|[l h] W IH]; cbn [disjoint_from]; intros A k A' k' H H1 H2; [exact I|].
    destruct H as [H3 H4]. split; [lia| exact (IH A k A' k' H4 H1 H2)].
  Qed.

  Lemma penvA_m_munchA : forall W (m m' : mem), OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m -> munch W m m' ->
    wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe W ->
    disjoint_from W OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp 8 ->
    disjoint_from W AddrA.d___stack_chk_guard 8 ->
    disjoint_from W (shad AddrA.d_ofl_lock) (shad (addr! (AddrA.d_stdout__buf + 0x428)) - shad AddrA.d_ofl_lock) ->
    disjoint_from W AddrA.img_lo (AddrA.f__start - AddrA.img_lo) ->
    disjoint_from W (shad AddrA.img_lo) (shad AddrA.f__start - shad AddrA.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m'.
  Proof.
    intros W m m' (ASH & (cn & SSP) & RCL & STRS) MU WM D1 D2 D3 D4 D5 D6.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM| exact D1]|].
    split.
    { exists cn. destruct SSP as [G1 G2].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard in *.
      split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add]; assumption. }
    split.
    { destruct RCL as [SH LT]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout in *.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_lo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_hi
           OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi] in *.
      split; [| exact LT].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
      exact D4. }
    eapply Forall_impl; [| exact STRS]. intros [a s] (B & FA & A0 & AH & U & (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW)).
    cbn [fst snd] in *. unfold zlength in AH.
    split.
    { eapply bytes_at_transport; [exact B| exact MU|]. eapply disjoint_from_subA; [exact D5| lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.F_fmt_fp_lib.zb. rewrite length_app, length_map. cbn [length]. lia. }
    split; [exact FA|]. split; [exact A0|]. split; [unfold zlength; exact AH|].
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
      eapply disjoint_from_subA; [exact D6| |];
        rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.shad_div;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, zlength in *; Z.div_mod_to_equations; lia. }
    split; [exact AMR|]. split; [exact NSZ|]. exists RLO, RHI. repeat (split; [assumption|]).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *. unfold shw in *.
    eapply wr_at_transport; [exact SW| exact WM].
  Qed.

  (** PenvA's footprint facts lie in fpA's image-shadow range (      's A_s0kit.penvA_rng_of_fpA) *)
  Lemma penvA_rng_of_fpA : forall F RNG, fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_rng RNG.
  Proof.
    intros F RNG (_ & _ & _ & FP4 & _). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_rng. split.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.rrng, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FP4| |]; vm_compute; congruence.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.A_SPINE_STRS. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      all: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng;
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FP4| |]; vm_compute; congruence.
  Qed.
End PenvKitA.

Section KitB.
  Context {rc : runConstT}.

  (** a zero-or-partial shadow window survives a window of ASan memory ranges *)
  Lemma shz_munch_band : forall W m m' P len, shz psegs m P len -> munch W m m' -> win_amem W ->
    0 <= P -> 0 < len -> P + len <= 2^47 -> shz psegs m' P len.
  Proof.
    intros W m m' P len (r & LAST & U) MU HW P0 L0 PH. exists r. split; [exact LAST|].
    unfold u8ro in *. eapply bytes_at_munchD; [exact U| exact MU|].
    unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
    pose proof (nshz_pos P len P0 L0) as NP.
    replace (Z.of_nat (Nat.pred (nshz P len) + 1)) with (Z.of_nat (nshz P len)) by lia.
    pose proof (div8_bounds P). pose proof (div8_bounds (P + len - 1)).
    apply disjoint_from_band; [exact HW| |]; rewrite ?nshz_val, ?shadow_of_div by lia; unfold SHB, HIGHMEM_LO; lia.
  Qed.

  (** a window in the real frame (above the stack floor and the image, below the auxv) *)
  Definition win_rf (lo hi : Z) (W : list (Z * Z)) : Prop := win_in lo hi W.

  Lemma win_rf_amem : forall lo hi W, win_rf lo hi W -> HIGHMEM_LO <= lo -> hi <= 2^47 -> win_amem W.
  Proof. intros lo hi W HW H1 H2. eapply Forall_impl; [| exact HW]. intros [l h] X. cbn in *. unfold amem_rng. lia. Qed.

  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.

  Lemma BaseA_munch_rf : forall F d st m m' W lo hi,
    BaseA glob_shzA F d st m -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' -> win_rf lo hi W ->
    ac_sp F <= lo -> lo <= hi -> hi <= ac_ab F -> ac_ab F <= 2^47 -> ATOP <= ac_lo F -> ac_lo F <= ac_sp F ->
    ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP ->
    0 <= ab3_addr (ac_buf F) ->
    BaseA glob_shzA F d st m'.
  Proof.
    intros F d st m m' W lo hi (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                                  & GLOBS & SHWI & PENV) MU WM MI' HW L1 L12 L2 L3 L4 L5 B1 B2 B3.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (win_rf_amem _ _ _ HW ltac:(unfold HIGHMEM_LO; lia) ltac:(lia)) as HA.
    (* below lo (image, heap, the stack below ac_sp) and from hi on (the auxv) the window writes nothing *)
    assert (DB : forall A k, A + k <= lo -> disjoint_from W A k) by (intros A k H; eapply disjoint_from_in; [exact HW| lia]).
    assert (DA : forall A k, hi <= A -> disjoint_from W A k) by (intros A k H; eapply disjoint_from_in; [exact HW| lia]).
    exists errv.
    split.
    { destruct AEF as (A1 & A2 & A3 & (rest & LR & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [rwi MU DB A1|]. split; [rwi MU DB A2|]. split; [rwi MU DB A3|]. exists rest. split; [exact LR|].
      (*      speed (           ): the extension is CB 4096; no cbn over it (3.0 s u), its size by change *)
      eapply rw_cells_munchD; [exact A4| exact MU| apply DB; change (Z.of_nat (cells_size _)) with 4096; lia]. }
    split; [eapply stdout_file_munchA; [exact SO| exact MU| apply DB; lia| apply DB; lia]|].
    split; [eapply bytes_at_munchD; [exact PAY| exact MU| apply DB; unfold to_bytes, Prelim.zlength in *; rewrite length_map; lia]|].
    split; [eapply bytes_at_munchD; [exact CFG| exact MU| apply DB; unfold to_bytes, Prelim.zlength in *; rewrite length_map; lia]|].
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [unfold RERRNO_A in *; rwi MU DB ERR|].
    split; [destruct SPC as [U1 U2]; unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *; split; [rwi MU DB U1| rwi MU DB U2]|].
    split; [exact MI'|].
    split; [eapply stk_munchA; [exact STK| exact MU| exact WM| apply DB; lia]|].
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & BA1 & BA2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. rwi MU DB C1.
      - eapply bytes_at_munchD; [exact BA1| exact MU| apply DA; lia].
      - eapply bytes_at_munchD; [exact BA2| exact MU| apply DA; lia].
      - repeat (split; [assumption|]). exact XS. }
    split.
    { (* r2 (           ): r2 A_hclearA.A_rt_pages is six image ranges by symbol (11-15: one literal range); all lie
         in the image [img_lo, img_hi), below lo *)
      eapply A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WM|]. intros x Hx.
      unfold A_hclearA.A_rt_pages in Hx.
      eapply disjoint_outside; [apply (DB AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)); lia| lia]. }
    split.
    { unfold stk_shz0 in *. eapply shz0_munch_band; [exact SZ0| exact MU| exact HA| | |]; unfold ARM_STACK_A in *; lia. }
    split; [unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]|].
    split.
    { eapply GS_FRAME; [exact GLOB|]. intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI1.
      split; [| intros X; apply WM; exact X].
      pose proof (div8_bounds a). apply MU.
      rewrite Mem.wa_unsigned by (rewrite shadow_of_div; unfold SHB; lia).
      eapply (disjoint_outside W (shadow_of a) 1); [| lia].
      apply disjoint_from_band; [exact HA| |]; rewrite shadow_of_div; unfold SHB, HIGHMEM_LO; lia. }
    split.
    { unfold glob_shzS in *. clear - GLOBS MU HA.
      unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX, RERRNO_A, A_STDOUT_CONST in *.
      repeat match goal with H : _ /\ _ |- _ => destruct H end.
      repeat (lazymatch goal with |- _ /\ _ => split end);
        first [ eapply shz_munch_band; [eassumption| exact MU| exact HA| lia| lia| lia]
              | eapply shz0_munch_band; [eassumption| exact MU| exact HA| lia| lia| lia] ]. }
    split; [unfold shw in *; eapply wr_at_transport; [exact SHWI| exact WM]|].
    (* r2: the windows are closed terms by symbol (got_ssp, shad ..); computed to numerals before lia *)
    eapply penvA_m_munchA; [exact PENV| exact MU| exact WM| | | | | |];
      [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe; repeat split| ..]; apply DB;
      lazymatch goal with |- ?e <= _ => let v := eval vm_compute in e in change e with v end; lia.
  Qed.

  (** Orig/ r1 (          ), NEW beside the twin's lemma: BaseA across a window INSIDE target_run's real frame.
      Under way (A) the real frame [ac_s1 F, ac_sp F) is part of BaseA's stack clause (stk up to ac_sp F), so the
      twin's premise [ac_sp F <= lo] cannot hold for the repeat end's stores to the flag words (s1 + 248 / + 256).
      This form asks [ac_lo F <= lo] and takes the stack at the new memory from the caller (who has the stored
      cells); every other clause is the twin's proof, line for line *)
  Lemma BaseA_munch_rfI : forall F d st m m' W lo hi,
    BaseA glob_shzA F d st m -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' -> win_rf lo hi W ->
    ac_lo F <= lo -> lo <= hi -> hi <= ac_ab F -> ac_ab F <= 2^47 -> ATOP <= ac_lo F -> ac_lo F <= ac_sp F ->
    ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP ->
    0 <= ab3_addr (ac_buf F) ->
    ac_sp F <= 2^47 -> stk psegs m' (ac_lo F) (ac_sp F) ->
    BaseA glob_shzA F d st m'.
  Proof.
    intros F d st m m' W lo hi (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                                  & GLOBS & SHWI & PENV) MU WM MI' HW L1 L12 L2 L3 L4 L5 B1 B2 B3 S47 ST'.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (win_rf_amem _ _ _ HW ltac:(unfold HIGHMEM_LO; lia) ltac:(lia)) as HA.
    (* below lo (image, heap) and from hi on (the auxv) the window writes nothing *)
    assert (DB : forall A k, A + k <= lo -> disjoint_from W A k) by (intros A k H; eapply disjoint_from_in; [exact HW| lia]).
    assert (DA : forall A k, hi <= A -> disjoint_from W A k) by (intros A k H; eapply disjoint_from_in; [exact HW| lia]).
    exists errv.
    split.
    { destruct AEF as (A1 & A2 & A3 & (rest & LR & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [rwi MU DB A1|]. split; [rwi MU DB A2|]. split; [rwi MU DB A3|]. exists rest. split; [exact LR|].
      (*      speed (           ): the extension is CB 4096; no cbn over it (3.0 s u), its size by change *)
      eapply rw_cells_munchD; [exact A4| exact MU| apply DB; change (Z.of_nat (cells_size _)) with 4096; lia]. }
    split; [eapply stdout_file_munchA; [exact SO| exact MU| apply DB; lia| apply DB; lia]|].
    split; [eapply bytes_at_munchD; [exact PAY| exact MU| apply DB; unfold to_bytes, Prelim.zlength in *; rewrite length_map; lia]|].
    split; [eapply bytes_at_munchD; [exact CFG| exact MU| apply DB; unfold to_bytes, Prelim.zlength in *; rewrite length_map; lia]|].
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [unfold RERRNO_A in *; rwi MU DB ERR|].
    split; [destruct SPC as [U1 U2]; unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *; split; [rwi MU DB U1| rwi MU DB U2]|].
    split; [exact MI'|].
    split; [exact ST'|].
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & BA1 & BA2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. rwi MU DB C1.
      - eapply bytes_at_munchD; [exact BA1| exact MU| apply DA; lia].
      - eapply bytes_at_munchD; [exact BA2| exact MU| apply DA; lia].
      - repeat (split; [assumption|]). exact XS. }
    split.
    { (* r2: A_rt_pages's six image ranges, as in BaseA_munch_rf *)
      eapply A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WM|]. intros x Hx.
      unfold A_hclearA.A_rt_pages in Hx.
      eapply disjoint_outside; [apply (DB AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)); lia| lia]. }
    split.
    { unfold stk_shz0 in *. eapply shz0_munch_band; [exact SZ0| exact MU| exact HA| | |]; unfold ARM_STACK_A in *; lia. }
    split; [unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]|].
    split.
    { eapply GS_FRAME; [exact GLOB|]. intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI1.
      split; [| intros X; apply WM; exact X].
      pose proof (div8_bounds a). apply MU.
      rewrite Mem.wa_unsigned by (rewrite shadow_of_div; unfold SHB; lia).
      eapply (disjoint_outside W (shadow_of a) 1); [| lia].
      apply disjoint_from_band; [exact HA| |]; rewrite shadow_of_div; unfold SHB, HIGHMEM_LO; lia. }
    split.
    { unfold glob_shzS in *. clear - GLOBS MU HA.
      unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX, RERRNO_A, A_STDOUT_CONST in *.
      repeat match goal with H : _ /\ _ |- _ => destruct H end.
      repeat (lazymatch goal with |- _ /\ _ => split end);
        first [ eapply shz_munch_band; [eassumption| exact MU| exact HA| lia| lia| lia]
              | eapply shz0_munch_band; [eassumption| exact MU| exact HA| lia| lia| lia] ]. }
    split; [unfold shw in *; eapply wr_at_transport; [exact SHWI| exact WM]|].
    (* r2: the windows are closed terms by symbol (got_ssp, shad ..); computed to numerals before lia *)
    eapply penvA_m_munchA; [exact PENV| exact MU| exact WM| | | | | |];
      [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe; repeat split| ..]; apply DB;
      lazymatch goal with |- ?e <= _ => let v := eval vm_compute in e in change e with v end; lia.
  Qed.

  (** dsl.c's statics (image globals) across a real-frame window *)
  Lemma statics0A_munch_rf : forall m m' W lo hi, statics0A m -> munch W m m' -> win_rf lo hi W -> AddrA.img_hi <= lo ->
    statics0A m'.
  Proof.
    intros m m' W lo hi ((armed & AR & A1) & A2 & A3 & A4 & A5 & A6 & A7) MU HW HL.
    assert (DB : forall A k, A + k <= lo -> disjoint_from W A k) by (intros A k H; eapply disjoint_from_in; [exact HW| lia]).
    split; [exists armed; split; [exact AR| rwi MU DB A1]|].
    split; [rwi MU DB A2|]. split; [eapply rw_cells_munchD; [exact A3| exact MU| apply DB; cbn; lia]|].
    split; [rwi MU DB A4|]. split; [rwi MU DB A5|]. split; [rwi MU DB A6| rwi MU DB A7].
  Qed.

  (** what a window in target_run's frames keeps (presFA over winFA): everything the caller can see *)
  Lemma presFA_rf : forall F SPE m m' W lo hi RNG st LB,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st (map to_ablock LB ++ ac_fk F) m ->
    incl (ac_lb F) LB ->
    munch W m m' -> wmono psegs m m' -> win_rf lo hi W -> ac_s1 F <= lo -> hi <= SPE -> HIGHMEM_LO <= ac_s1 F -> ATOP <= ac_s1 F ->
    ac_s1 F <= ac_sp F ->   (* Orig/ r0: the real frame starts at s1 (winFA), below ac_sp F under way (A): the four
                               bounds are on ac_s1 F (the twin: on ac_sp F, which was s1), and this one is new, LAST *)
    (forall b, In b (ac_fk F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b)) ->
    presFA AI F (winFA F SPE) m m'.
  Proof.
    intros F SPE m m' W lo hi RNG st LB HP INC MU WM HW L1 L2 HS HT S1S FKA a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite Mem.wa_unsigned by lia.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (OUT : a < lo \/ hi <= a -> outside W a).
    { intros H. eapply (disjoint_outside W a 1); [eapply disjoint_from_in; [exact HW| lia]| lia]. }
    apply OUT. unfold aclientA, winFA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - lia.
    - assert (INB : In (to_ablock b) (map to_ablock LB ++ ac_fk F)) by (apply in_or_app; left; apply in_map; apply INC; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INB) as (_ & _ & BB).
      destruct b as [[p A] n]. cbn in BB. unfold ab3_addr, ab3_size in Hr. cbn in Hr. lia.
    - pose proof (FKA _ Hb) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in FK. lia.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI1. lia.
    - left. assert (a' < 2^47).
      { destruct Ha' as [X|(b & Hb & Hr)]; [lia|].
        pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in FK. lia. }
      assert (0 <= a').
      { destruct Ha' as [X|(b & Hb & Hr)]; [lia|].
        pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK. lia. }
      pose proof (shadow_band a' ltac:(lia)) as (_ & SB). unfold HIGHMEM_LO in *. lia.
  Qed.
End KitB.

(** ** The spine's frame words with the flag replaced *)
(** r2 (           ): r2 has ONE flag word, any_failed at 256, and no status word (r2 ArmStmtA.atrsA: at_f248 is gone,
    `sd a0,256(s1)` in RE at target_run+0x62f8), so the 11-15 [set_flagsA T af st] (248 and 256) becomes
    [set_flagsA T af] (256). Its one user is A_fr_RE. *)
Definition set_flagsA (T : atrsA) (af : Z) : atrsA :=
  ATRSA (at_j0 T) (at_j8 T) (at_j16 T) af (at_repeats T) (at_step_max T) (at_terse T) (at_cfg T) (at_cfg_len T) (at_pay T)
        (at_pay_len T) (at_seed T) (at_c03 T) (at_rep T) (at_j544 T) (at_j552 T).

Section Slots.
  Context {rc : runConstT}.
  Lemma rw_cells_skipB : forall m A cs k, rw_cells psegs m A cs -> rw_cells psegs m (A + Z.of_nat (cells_size (firstn k cs))) (skipn k cs).
  Proof. intros m A cs k H. rewrite <- (firstn_skipn k cs) in H. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in H. exact (proj2 H). Qed.
  Lemma rw_cells_takeB : forall m A cs k, rw_cells psegs m A cs -> rw_cells psegs m A (firstn k cs).
  Proof. intros m A cs k H. rewrite <- (firstn_skipn k cs) in H. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in H. exact (proj1 H). Qed.

  #[local] Ltac slcbn H := unfold aflo_cells in H;
    cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.

  (** the frame words the repeat end reads. r2 (           ; r2 ArmStmtA.aflo_cells words 32, 46, 60): the flag
      any_failed (256), config[0] & 3 (368), the repeat counter (480). 11-15: the flags 248 / 256, 368, 456 *)
  Lemma slots_reA : forall m A FB T X, rw_cells psegs m A (aflo_cells FB T X) ->
    rw_cells psegs m (A + 256) [C8 (Z_to_bv 64 (at_f256 T))]
    /\ rw_cells psegs m (A + 368) [C8 (Z_to_bv 64 (at_c03 T))] /\ rw_cells psegs m (A + 480) [C8 (Z_to_bv 64 (at_rep T))].
  Proof.
    intros m A FB T X H. split; [| split].
    - pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 32 H)) as H1. slcbn H1. exact H1.
    - pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 46 H)) as H1. slcbn H1. exact H1.
    - pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 60 H)) as H1. slcbn H1. exact H1.
  Qed.

  (** the frame words after the flag's store (r2: the one word 256) *)
  Lemma slots_set_flagsA : forall m m' A FB T X af W,
    rw_cells psegs m A (aflo_cells FB T X) -> munch W m m' -> win_in (A + 256) (A + 264) W ->
    rw_cells psegs m' (A + 256) [C8 (Z_to_bv 64 af)] ->
    rw_cells psegs m' A (aflo_cells FB (set_flagsA T af) X).
  Proof.
    intros m m' A FB T X af W H MU HW HN.
    pose proof (rw_cells_takeB _ _ _ 32 H) as HPRE. pose proof (rw_cells_skipB _ _ _ 33 H) as HPOST.
    slcbn HPRE. slcbn HPOST.
    assert (P1 : rw_cells psegs m' A (firstn 32 (aflo_cells FB T X))).
    { unfold aflo_cells. cbn [firstn map]. eapply rw_cells_munchD; [exact HPRE| exact MU|].
      eapply disjoint_from_in; [exact HW|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
    assert (P2 : rw_cells psegs m' (A + 264) (skipn 33 (aflo_cells FB T X))).
    { unfold aflo_cells. cbn [skipn map]. eapply rw_cells_munchD; [exact HPOST| exact MU|].
      eapply disjoint_from_in; [exact HW|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
    change (aflo_cells FB (set_flagsA T af) X) with
      (firstn 32 (aflo_cells FB T X) ++ [C8 (Z_to_bv 64 af)] ++ skipn 33 (aflo_cells FB T X)).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app. split; [exact P1|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app.
    unfold aflo_cells. cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
    split; [exact HN|]. replace (A + 256 + 8) with (A + 264) by lia.
    unfold aflo_cells in P2. cbn [skipn map] in P2. exact P2.
  Qed.
End Slots.
