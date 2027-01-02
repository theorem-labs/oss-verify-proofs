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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ASpKitB () := KReplay.lz_vm "##f\I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr28ArmStmtA5atrsA!swpscrA00C9!swT3Lib4Step8rw_cellsC:!td]5DAImg5psegsC!uTk:aflo!tj%K!x115Logic3and01C56Stdlib6ZArith6BinInt1Z3add!yy>Z!yT/!y/24list02I!vuY5Cells4cell00K!sje1C!|Z@7Z_to_bv!w>l7at_f256!v=B1I!w[<0!}NG1!u#l6at_c03!svprepC=!sva2Sp7ASpKitB5Slots>!|y'_takeB!zx<6of_natC!yQ_:!t7%sizeC!wS+5Lists7ListDef6firstn!xU<3nat!|3>!sE$1!t';5skipn!va~skipBI!zaA!#5oZ5Frame3ivl!sg`5munchC<!uzd6!uz%6win_in!swf7ASpPres?!vm+!ty$DC!#;1m_j0!suq8!~?pj16!svc7ShadowA9s!s-$_of!tpnx_112!svq20!svr8!svq36!svq44!svq5!wVr6!wVr6!wVr7!wVm7A_V_OFF!top248!#6[l@disjoint_from_inI4!#=5%9micromega:ZM!s1';!#=J$!tA$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula06!sh6=Ring!t]+7!sQ'0C!su;5eKind!#;x<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr03!sIE2!sIE1!tbD3Op203K!v=A1!v|<8B!uJ&C!yM@CZ!sT$Checker_sound!#LK72eq!#H03!t\-bool!#H5-!sF8!#Hp82eq!y<8!tt-=!tt0C!z}<4fin!#Mz@!tQ:or00!#F};2l!#F1;3map!#OW<sub!#3fk:!#Iz$eat!#R/l;at_step_max!s{l8at_terse!#ATocfg!vipcfg_len!trppay!trppay!trp7at_seed!#;:o42!#@cc!#F5&3SHB!#[;U6Common3Dsl8DslBytes9fnv_prime!swobasis!wUpj5!#DBm!sw%52I4ELinuxProcessSemantics?!s<2<MemImageType7Segment00C!#Sg;app!#Q6U!vm&;Startup_kit<!#OM'app!#;PH1C!#7_66eq_ind".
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
    ltac2:(KReplay.run1z (kr_t_ASpKitB ()) [] "##5~p%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1S16O1g002;Q10Q11Q!sD'pB1000g002]S17Q17g003;g004Lg005]S18g006bS19f4f3g007jS1:f2f1f0O3O4g009>S1;Q18Q19f5g009YS1<f4g00:6S1=!to'5!t@%O2g00:TS1>g00;4S1?g00<8S1@g00=<S1AQ16g00=bf2O1O2!u-$?3S1BQ1?O1!tB&?S!t?'Q1<f4Q!t5,!v%&?nS1CQ!s%&2Q!v5'!s$02Q1>Q1?Q1@Q!tD'@S!tD'Q!t?-S1D!t=?!s%$!t;+!t8JAc!t89E!v?$C3S1F!t<&g00DSS1Gg00E3S1Hg00F;S1IQ!vY$FZS1JQ!s%~Jg00G9S1K!uN6!s$PS1LQ1:f3f2f1O3S1MO!vI%2S1Ng00GXS1O!vC$LQ1MO3S1P!tN$K!xp$H6S1Qf5f4Q1MQ1Lf0O5O5!w[,NQ!v-$!sW'Q1PO3O4f0i202H1pB2120Q1;Q1DQ1EQ!vy+Q1GQ1H!sb-!s%JL!u^ARQ!uS/SQ!uN&!s=%S1T!tu,!uI,R!uI3S!uI3T!uI%!uC'!u:cR!u:AU!u:0V!u:'!s=%S1W!u:7U!u:3V!u:3W!u:/O4O4i211HpB0121i221X!s1$2i231T!s1$3i242FB!s2$4i251A!s1$5i261m!s1$6o").
Qed.

  (** the frame words after the flag's store (r2: the one word 256) *)
  Lemma slots_set_flagsA : forall m m' A FB T X af W,
    rw_cells psegs m A (aflo_cells FB T X) -> munch W m m' -> win_in (A + 256) (A + 264) W ->
    rw_cells psegs m' (A + 256) [C8 (Z_to_bv 64 af)] ->
    rw_cells psegs m' A (aflo_cells FB (set_flagsA T af) X).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ASpKitB ()) [] "#$c6p%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;Q10Q11Q15O1O1O1pB1!t4$:Q1:g002]S1;Q1;g003;g004L!s3%IVS1<g00J6!sm$5]S1=g006bS1>f7f5g007jS1?f4f3f2O3O4g00K7f1f8f7O3g00L:g009YS1@f7g00:6S1A!u:'!to$BO1S1CO1S1DO2Q1@f7Q!sH,2g00?nS1EQ16!u_%F!u6%S1GO2f2O3Q1=Q1>f9Q1@f8Q1DO2g00:TS1Hg00;4S1Ig00<8S1Jg00=<S1KQ19f4O2!uG$?3S1LQ1IO1!u2&C3f;f9Q1?f8f7f6O3S1Mg00FZS1NQ!s%~Ng00G9!uR%!s$,S1O!s93!s$CS1Pf3O5!v5&;f9g00F;S1QQ1IQ1PQ1M!u`&H6f<f:Q1?f9!ws%S1R!tY$PO1S1Sf4!sk+<Q1@f:g00DSS1Tg00E3S1UQ!sy&SQ1RO!zD$!wA$GXS1V!s?/4g00MKS1Wf6f=f<f;Q1H!sF$JQ!wR$g00NfS1Xf9O1O2O1!sE5P5S1Y!sE=QDS1Z!sE:!u0$!yf/!s%-EQ!|D%[!vU%\!s,%]!ve'^O2S1_!szIE!s%$!s2+!}J&`O1S1aO1S1b!wf/cO2S1d!t#9g00RTS1ef:O1!t1-E!s%'!t$&fO1S1g!s2%hO1S1iO2S1j!sz6f:O2O1S1k!s>'k!v@H!u#0lO2S1m!v$Ia!sY%nO1S1oO1S1pO2S1q!sc=DO2S1r!x%OfO!{U0sO2S1t!sgLEQ1`!sg1uO2S1v!sg@8O1S1wO2S1x!zB9SfS1yf8!za;U6S1z!sE=VFS1{!sE=WVS1|!sE=XfS1}!sE=Z6S1~!sE=[FS20!sE=\VS21!sE=]fS22!sE:!z~7!wM/!s//E!s/-n!we/O1S23!s71!s?,4!w{9!#4]&_6S25O2S26Q!xS$27!y<Co!s~%8O2S29!sS@7O1S2:O2S2;!z9Fh!u$'<O2S2=!sX@]O1S2>O2S2?!sN@BO1S2@O2S2A!tPF2!w,1!#3N$2B!vn1CO2S2D!xX9`GS2E!xX,!#;{'!s$`S2Ff1f4g00aWS2Gf6Q1@f;!~s%2H!s3&GO2S2If;Q1TQ1UQ2F!t{%Jf3Q1;Q1Lg00c2S2KO1Q1<Q2KO1g00c^Q1;f1O2S2Lg00d<S2MQ1;!sB$dZS2Ng00e>S2O!s;'eiS2Pg00fHS2QQ2Qg00fhS2Rg00gHS2SQ!sQ&Q2PQ!sG$Q!sB%lS2T!#Ab$hWS2U!s1%i:!ti$3O2S2Vg00i]S2W!s9$DO2O3S2Xg00j@S2YQ2XO4g00jgS2ZO7Q!t79Q!t2$Q!t,$Q2VQ!ss&G!ss%[Q2YQ2VO4Q2ZO7O7g00kG!sm,RO2S2\g00kif0f2g00l[g00m5S2]g00mUS2^O2g00n5S2_Q!s;$nOf0f2O2Q2^O3dg00o!#DL%oZf1O3O4S2`i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!st$108S2ag010RS2bQ1@f0!xj&cQ2cO2Q!s;+!xr$df0O2O2pB1123f0f<O1i247__arith!t4$4Q2a!s\&;Q2JO2Q2H!sn%2If;O2O2eO7O8!#@g&f;!#@T&Pg010nS2e!vw$I!s+$!{c&!tD$1i251z!u2$5S2f!|-$;Q!#@D$!s3'Y!s3/Z!s3/_!s/'d!s/'j!s/%f:!s-1Q1m!s/'q!s/'r!s/'t!s/'v!s/'x!s/'yf8!t<,z!s3/{!s3/|!s3/}!s3/~!s3-!#8^$!s3'1!s3/2!s3/4!s/'7!s/'9!s/';!s/'=!s/'?!s/'A!s/'D!s/'E!s{,g00=bS2g!v[,g011JS2h!#CK9!s%~!s%^CO1S2iO1S2jO!#:Z9k!s?9!s$eS2l!vJ$E!tg7E!s%C!#E'$2mO1S2nO1S2o!t>B2S2p!y['@Q26!tJ$6O1S2qO2!x1,gS2r!{x-2hQ!tu6!tiA2Q2n!t[B!t]$s!t2[2Q!udG!}<+!#<J32i!sR/S2u!uu+3;S2v!{:04PS2w!s805bS2x!s8072S2y!s808FS2z!s809VS2{!s80:jS2|!s8/0@SS2}!#4=-!#L}:!u?+!#>]%~!ux5S30!x\+!#Lt8E!#Vb%S3!s]02!x|'!#?{6C!t113!t1<!t4/[O1S34!tm35!t6>!}D1S36!uA?\!sP/7!{2-<;S38!#6:-!vm5E!s+-!s/%F!tv1!t&/!#63'!{zV!zt%m!t';!s$-2S3:!u#4!#HK3!xa%S3;O1S3<!sg/S3=!ux+=KS3>!ss7!sm$3<O1S3?!sa/@!tH9!sK1A!zo+AcS3B!zo8!ul-3;!tm/O1S3C!x=+Q26Q2C!xx,!y^6!z\1D!sR+!wL/!#7K%2S3E!zP?2Q!#Go13F!yE->WS3G!s4+?hS3H!s4+A9S3I!}t0BJS3J!s8,f:Q1LQ1;!#H9d!s$r4O3O4e!#A~5Q1?f:f9f8!sM%S3KeQ3KQ1Wf7f>f=Q1@f<!#CV$3L!uZ$!#Kz,2pO2O1S3M!s?3!#O:$;Q25O2S3NQ2qO2S3O!#Lf62rf:!#QE82s!t+%P!s?4t!s?%Q!s?4u!s?%R!s?4v!t3<w!s@<x!s@<y!s@<z!s@<{!s@<|!s@<}!s@;30!u_%S!w?5f;Q32O2S3T!s_83!s_%U!s_9!wu$V!s_86!s_%W!s_97O2S3X!s_88f!#`y939!sy%Y!s?4!#^B$3Z!s?4=!s?%[!s?4>!s?%\!s?4@!s?%]!s?4A!s?%^!s?4B!w;<C!sY%_!uy5Q3NQ2CO2S3`!s`7!vB%DO2S3a!t$8E!t$%b!s_9FO2S3c!s_8G!s_%d!s?4H!s?%e!s?4I!uU<J!s@:f!#Y$%!#VA&S3f!#3uC!s$LS3gf1f5Q2Gf7!#3r%!vF$hQ3LQ3L!#VB%3!#Fe$3if4Q1;Q1LQ!#V=-Q2LQ!#V+%Q2N!#T>8!#TUE[!#TU&!#9o1!#@A,S3jO2O3Q!#U^%Q!#UYE!#UC$[!#UC'Q2\Q2`!#T2$!#S~$!#Su$!#Sm'!#Rp'Q2dQ3jO2!#Sa'2dQ2d!#SX/=O1!#SM1!vU$iO2Q3h!s[%!ve$!#SO2=!vy$!#le&!#SK'!#S--:!xv&;Q1Y!s3/Z!s3/@f;Q1^!#=N-;Q1c!s6-Q1ef;O1Q1i!s;'!#mf%!s-+!s[&l!sk2p!#=w+H!s?0s!sO2u!s62w!s6,!#HZ,Q1!#HU,Q1!#HP,Q1!#HK,Q1!#HF/~!s3-20!s3/1!s3/2!s3/!#Sk&!~s%!tm328!s62:!s62<!s62>!s62@!s62!#Ak+2E!tU/g!wm-!#OW'3O!s8'r!sE/!#N?'!#MA&!#Lx&!#;~%!s3'w!s3/x!s3/y!s3/z!s3/{!s3/|!s3/}!s3-!#Kk'3T!s/'!#Jr&3V!s/'!#It&3X!s/'8!uh-!#He'!#G]'!#G#&Q!#Fz'!#FV'!#F:&!#8<%!s3'!#Eg&3`!s/'a!s/'!#E#&3c!s/'!#DR%Q!#DM&!#6Y%!s3'J!s3,f;!#DC~!#DCj!~r11?f;f:f9!sN%S3keQ3kQ1<g01C[S3lO1Q1!#dc$<Q1IO1!s-'g00?SS3mQ1=!$#J$g01DZS3nQ1If1f0O3O4Q!sE%5!$#k%4!s3&Q1@f3!#8?$f2!#I?$f1O4O2S3o!$%5$Q!s~-f1!s_%4f3Q1@f2!s_&!#7O$2f0O4O2!t4+Q!tN%2!#d:$!$&&%3pQ3oQ1=f6!tL$!sI%!$%L%!sI%g01E7!t='f0O5f0n20010!s#$12!s-%0i263cs!#7h$6i273cs!#dd$7i281A!s1$8i291m!s1$9i2:4segs!s4$:S3qQ1<Q!vq=Q3ppB1126!s+$7!s+$8!s+$9!s+$:S3rf0Q1>f?f>!#IN/=f<f;O3S3sO3S3t!uY%!zR$!#yO$!#=h&!xe,3sO3O3S3ug009>S3v!y3&?f>Q3t!w8$!s5$Q1@f>!#=3&t!w:%Q3uO4f2Q3qQ!t_'@Q1@f?!sN&!th/>f=f<O3S3w!$#q&S3xQ3f!tX-wO3S3yQ!tQ+!sr-N!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%BS!#VY-!s$~!s$~!s$~!s$~!s$l2S3zQ3f!#5D'@Q1@Q3zQ1TQ1OO1!#BP%IQ!#XF:>!#XF%{!#XF%|!#N,62rf=!#N,/!#X6'!#W~'!#Wn7=!#V&9w!s@<x!s@<y!s@<z!s@<{!s@<|!s@<}!ua3!#W^6>!#W^%}!sO/U!sO9!v}$~!sO/W!sO97O2S40!#RM78f<!tc1!#W-&!#Vv'!#Vf'!#VV'!#VF'!#V67!u[2!#U~7{!#U~$4!vG8!u&%DO2S42!sp/b!sO9FO2S43!sO/!#U^&!#UN7!wd:3J!s@:f>!s;%!$+ih!s$04f6Q1!#Tv@!#S[@g01FJ!#Tg&X!#Tg,5O1S44O2O3!#TM'!#SvC_!s+$dQ1@Q2cQ!sd%!#Si'@!#Si+!sN$!#?k$GO2!~K&?Q1DO2!s\&g01G1!sL&@!sL&;!#3L%Bf0!wd'!#3>9@!#3>$45Q2qO2!|X8rf?!#3;V?!#3;;!s@;x!s@<y!s@<z!s@<{!s@<|!s@<}!ua3!#3;6@Q32!vI0!#387@Q35!sL1W!sL97!w=938f>!#32q?!#32D45Q2C!t_9!t|%DO!#3+C@Q3F!sL1!#3%??!#3%;!s@9f@!s;%!#3%v!$12$f3!|'+!|v+f0O6i2;2H!~/%;!#P`&!#K8<!#]x7=!uE&;Q1Y!s3/Z!s3/@f>!#]x1>!#]x4>O!#]x/>!s-1!s[&l!sk2p!s62D!s62s!s62u!s62!#^#/<!u$,z!s3/{!s3/|!s3/}!s3/~!s3-20!s3/1!s3/2!s3/!#^#-{!tm4!#^#0>!#^#1>!#^#1>!#^#1>!#^#1>!#^#1!tU-g!wt-!#^#+|!s8'r!sE/!#^#?!sN-w!s3/x!s3/y!s3/z!s3/{!s3/|!s3/}!s3-!#^#+}!s/'!#^#'~!s/'!#^#&4!sS+8!uh-!#^#[!tT-!#^#&4!s8'4!v{'!#^#'4!tf+!#^#6!sr-J!s3,f>!#^#~!#^#^S46!#Vg'47!#IS347!#Wr&fO1O1S4!z|$!#W1&!sb$4O2e!#3m-3x!#JA4xQ!s_$3y!sT$O6!#4M&!s0'i2<2P2!s2$<i2=2P!#?A$=i2>5HPOST!s5$>i2?4HPRE!s4$?i2@2HNpB012@i2A2HW!s2$Ai2B2MU!s2$Bi2C1H!s1$Ci2D1!sH%Di2E2af!s2$Ei2F1X!s1$Fi2G1T!s1$Gi2H2FB!s2$H!#]=&I2m'!s2$I!#]D$o").
Qed.
End Slots.
