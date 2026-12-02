(*           (             )             WHOLE RETARGET to the r2 ASan pin (api r2         , ASan         , lps
           ) of         D17b/DUA/Sp/A_s0win.v from           's one-off e12x base (md5                                  
   relabel_a1 + repath_a1; the 11-15 image top -> AddrA.img_hi), names kept (   (c)). Hand rows: ASpFrags -> Tr2/Seg/
   A_SegBase (the ruled hand point; sprivXA_open / _close come from ASpKitF); l.353's ASan low-memory end -> ABase.KLS and
   the high-memory start -> HIGHMEM_LO (    named form), with those names unfolded where lia meets them. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION over the round's twin
   (kept beside it as A_s0win.v.source), for the ORIGINAL's summary. What differs from the twin:
   - the callees' stack (memset, snprintf with its five stack words, fwrite) lies BELOW target_run's frame base:
     win_S0's stack piece is [ac_lo F, ac_s1 F) and its shadow up to shadow_of (ac_s1 F);
   - the line buffer is the fake frame's [1264, 1504) (twin: [816, 1056)) and its shadow bytes [158, 188) (twin:
     [102, 132));
   - lay_S0 has ONE more fact, last: ac_sp F = ac_s1 F + 704 (way (A): the frame's top);
   - the private cells are ASpFrags' fragment predicate: [sprivXA_munch_S0] (twin: sprivA_munch_S0 over the
     patched cells) supplies the line and the shadow tail (ASpFrame.fksh_tl_cells at + 141) anew, and carries the
     contract's frame, the bytes above it and the arms' locals by ASpKitS / ASpKitG's eqon lemmas.
   The twin's header follows. *)
(*        (the ASan spine's second seat, S0): transports across the summary's window. S0 writes V.arena / V.live, the
   stack below sp and its shadow (memset, snprintf, fwrite), target_run's line buffer and its shadow (inside the fake
   frame, outside V), and stdout's FILE and buffer (fwrite). win_S0 names those seven kinds of piece; the lemmas
   carry BaseA (stdout's FILE supplied anew), rt_cellsA, sprivA (the line and its shadow supplied anew), the heap and
   presFA across any munch inside it. ASpKitW (          ) is the pattern, extended by the frame and stdout pieces. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitB ASpKitS ASpKitW ASpKitG.
(*            the ruled hand point (               ): ASpFrags -> Tr2/Seg/A_SegBase (sprivXA; its open / close lemmas
   are in ASpKitF); no frag_*_stmtA name is used here, so the A_S10_SRE fragment statement file is not needed *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
(*           SPEED:      step 3 in the TEXT-LOCAL form (    ): LiaFastL (ed.3, placed l0bj) is Required, never LiaFast;
   as45: 86.0 -> 30.5 s u, the six Section lemmas' closed types SAME (                 ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

(** V, the stack below the frame base s1 from ac_lo and its shadow, the line buffer [1264, 1504) of the fake frame
    and its shadow bytes [158, 188) of the frame, stdout's FILE, stdout's buffer *)
Definition win_S0 (F : actxA) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z =>
            (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)
            \/ (ac_lo F <= fst iv /\ snd iv <= ac_s1 F)
            \/ (shadow_of (ac_lo F) <= fst iv /\ snd iv <= shadow_of (ac_s1 F))
            \/ (ac_fr F + 1264 <= fst iv /\ snd iv <= ac_fr F + 1504)
            \/ (shadow_of (ac_fr F) + 158 <= fst iv /\ snd iv <= shadow_of (ac_fr F) + 188)
            \/ (RSTDOUT <= fst iv /\ snd iv <= RSTDOUT + 232)
            \/ (RSTDOUT_BUF <= fst iv /\ snd iv <= RSTDOUT_BUF + 1024)) W.

Lemma disjoint_from_S0 : forall F W A k, win_S0 F W ->
  (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> (A + k <= ac_lo F \/ ac_s1 F <= A) ->
  (A + k <= shadow_of (ac_lo F) \/ shadow_of (ac_s1 F) <= A) -> (A + k <= ac_fr F + 1264 \/ ac_fr F + 1504 <= A) ->
  (A + k <= shadow_of (ac_fr F) + 158 \/ shadow_of (ac_fr F) + 188 <= A) ->
  (A + k <= RSTDOUT \/ RSTDOUT + 232 <= A) -> (A + k <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) -> disjoint_from W A k.
Proof.
  intros F W A k HW H1 H2 H3 H4 H5 H6 H7. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

(** the stack's zero shadow below sp over ARM_STACK_A, after a callee rewrote the shadow of its top [k] bytes
    (          's ASpKitW.stk_shz0_join) *)
Lemma stk_shz0_joinS : forall W m m' SP k,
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

Section KitS0.
  Context {rc : runConstT}.
  Local Notation mem := (word -> option byte).

  (** a stack fact above the image survives anything that keeps every mapping (          's ASpKitW.stk_wmono_hi) *)
  Lemma stk_wmono_hiS : forall (m m' : mem) lo hi, stk psegs m lo hi -> wmono psegs m m' -> AddrA.img_hi <= lo ->
    stk psegs m' lo hi.
  Proof.
    intros m m' lo hi (S0 & S1 & S2) WM HI. split; [exact S0|]. split; [exact S1|].
    intros a Ha. destruct (S2 a Ha) as (WV & b & Hb). pose proof (WM _ WV) as WV'.
    split; [exact WV'|].
    rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia).
    rewrite ref_wview_overlay in WV' by (rewrite Mem.wa_unsigned by lia; lia).
    destruct (m' (Mem.wa a)) as [b'|]; [eexists; reflexivity| contradiction].
  Qed.

  (** the layout facts every transport below uses, bundled *)
  Definition lay_S0 (F : actxA) : Prop :=
    ac_fr F mod 32 = 0 /\ AddrA.img_hi <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ ATOP + 4096 <= ac_lo F
    /\ ac_lo F + ARM_STACK_A <= ac_sp F /\ ac_sp F <= ac_ab F /\ ac_ab F <= 2^47 /\ ac_sp F mod 32 = 0
    /\ ((0 <= ac_fr F /\ ac_fr F + 2048 <= SHB) \/ (HIGHMEM_LO <= ac_fr F /\ ac_fr F + 2048 <= 2^47))
    /\ ac_sp F = ac_s1 F + 704.   (* Orig/: way (A): target_run's real frame is [ac_s1 F, ac_sp F) *)

  #[local] Ltac layS L F := pose proof L as (LF32 & LF0 & LFL & LAL & LLS & LSA & LA47 & LS32 & LFA & LESP);
    pose proof (@ATOP_lo rc); pose proof (@ATOP_hi rc);
    pose proof (div8_bounds (ac_fr F)); pose proof (div8_bounds (ac_lo F)); pose proof (div8_bounds (ac_sp F));
    pose proof (div8_bounds (ac_s1 F));
    unfold ARM_STACK_A in LLS.
  #[local] Ltac djS HW := eapply disjoint_from_S0; [exact HW| | | | | | |];
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ length];
    unfold V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO, amem_rng in *;
    rewrite ?shadow_of_div in *; unfold SHB in *; lia.

  (** the runtime cells (rt_cellsA): image cells clear of stdout's FILE and buffer *)
  Lemma rt_cellsA_S0 : forall F W m m', OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m -> munch W m m' ->
    wmono psegs m m' -> win_S0 F W -> lay_S0 F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m'.
  Proof.
    intros F W m m' RT MU WM HW L. layS L F.
    revert RT. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_asan_mem,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.A_UARGOT,
      shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR.
    intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2).
    #[local] Ltac rwS H HW MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| djS HW].
    #[local] Ltac clS H HW MU := eapply cell_munchA; [exact MU| djS HW| lia| cbn; lia| exact H].
    split; [split; [rwS S1 HW MU WM| rwS S2 HW MU WM]|]. split; [rwS U1 HW MU WM|]. split; [rwS U2 HW MU WM|].
    split; [split; [clS M1 HW MU| split; [clS M2 HW MU| split; [clS M3 HW MU| clS M4 HW MU]]]|].
    split; [rwS L1 HW MU WM| rwS L2 HW MU WM].
  Qed.

  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.

  (** BaseA across the window, stdout's FILE (written by fwrite) supplied at m' *)
  Lemma BaseA_munch_S0 : forall F d st st' m m' W,
    BaseA glob_shzA F d st m -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' -> win_S0 F W -> lay_S0 F ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> stdout_file m' (psa_so st') ->
    ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr (ac_buf F) /\ ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= ab3_addr (ac_buf F) /\ ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP)) ->
    (ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ac_fr F \/ ac_fr F + 2048 <= ab3_addr (ac_buf F)) ->
    BaseA glob_shzA F d st' m'.
  Proof.
    intros F d st st' m m' W (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                              & GLOBS & SHWI & PENV) MU WM MI' HW L SZ' SO' B1 B2 B3 B4.
    layS L F.
    exists errv.
    split.
    { destruct AEF as (A1 & A2 & A3 & (rest & LR & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [eapply rw_cells_munchD; [exact A1| exact MU| djS HW]|].
      split; [eapply rw_cells_munchD; [exact A2| exact MU| djS HW]|].
      split; [eapply rw_cells_munchD; [exact A3| exact MU| djS HW]|].
      exists rest. split; [exact LR|].
      (*           SPEED: the 4096-byte cell's size by vm_compute before djS (djS's cbn over the unary nat 4096 cost
         13.7 s u in one sentence) *)
      eapply rw_cells_munchD; [exact A4| exact MU|].
      match goal with |- context [Z.of_nat (cells_size ?cs)] =>
        replace (Z.of_nat (cells_size cs)) with 4096 by (vm_compute; reflexivity) end.
      djS HW. }
    split; [exact SO'|].
    split; [eapply bytes_at_munchD; [exact PAY| exact MU|]; unfold to_bytes, Prelim.zlength in *; rewrite length_map; djS HW|].
    split; [eapply bytes_at_munchD; [exact CFG| exact MU|]; unfold to_bytes, Prelim.zlength in *; rewrite length_map; djS HW|].
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [unfold RERRNO_A in *; eapply rw_cells_munchD; [exact ERR| exact MU| djS HW]|].
    split; [destruct SPC as [U1 U2]; unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *;
            split; eapply rw_cells_munchD; [exact U1| exact MU| djS HW| exact U2| exact MU| djS HW]|].
    split; [exact MI'|].
    split; [eapply stk_wmono_hiS; [exact STK| exact WM| lia]|].
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & BA1 & BA2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. eapply rw_cells_munchD; [exact C1| exact MU| djS HW].
      - eapply bytes_at_munchD; [exact BA1| exact MU| djS HW].
      - eapply bytes_at_munchD; [exact BA2| exact MU| djS HW].
      - repeat (split; [assumption|]). exact XS. }
    split; [eapply rt_cellsA_S0; eassumption|].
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
      eapply (disjoint_outside W (shadow_of a) 1); [djS HW| lia]. }
    split.
    { unfold glob_shzS in *.
      assert (DS : forall P len, 0 <= P -> 0 < len -> P + len <= AddrA.img_hi ->
                     disjoint_from W (shadow_of P) (Z.of_nat (nshz P len))).
      { intros P len P0 L0 PL. rewrite nshz_val by lia. pose proof (div8_bounds P). pose proof (div8_bounds (P + len - 1)).
        djS HW. }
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
    (*           r2: ASpKitB's penvA_m_munchA states its windows by symbol (got_ssp, shad ..): closed terms, computed to
       numerals before djS, as r2's ASpKitW does (k first: k contains A) *)
    eapply ASpKitB.penvA_m_munchA; [exact PENV| exact MU| exact WM| | | | | |];
      [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe; repeat split| ..];
      lazymatch goal with |- disjoint_from _ ?A ?k =>
        let a := eval vm_compute in A in let b := eval vm_compute in k in change k with b; change A with a end;
      djS HW.
  Qed.

  #[local] Ltac cszS_in H := cbn [cells_size csize fkhdr_cells fksh_hd_cells fksh_tl_cells fksh_hd_bytes fksh_tl_bytes
                                  map repeat app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.

  (** Orig/: the fragment predicate (ASpFrags.sprivXA: the contract's frame, the rest, the arms' locals) across the
      window, the line buffer and the fake frame's shadow tail [141, 196) supplied at m'. The bytes above the frame
      are none or 16, so their three clauses go by the eqon lemmas (no positive length is asked) *)
  Lemma sprivXA_munch_S0 : forall F SPE T sv m m' W,
    sprivXA F SPE T sv m -> munch W m m' -> wmono psegs m m' -> win_S0 F W -> lay_S0 F ->
    ac_sp F <= SPE -> SPE <= 2^47 ->
    (exists line, rw_cells psegs m' (ac_fr F + A_TR_LINE) [CB 240 line]) ->
    rw_cells psegs m' (shadow_of (ac_fr F) + A_FKSH_TL) fksh_tl_cells ->
    sprivXA F SPE T sv m'.
  Proof.
    intros F SPE T sv m m' W SPR MU WM HW L SP1 SP3 LN K8'.
    layS L F.
    destruct (sprivXA_open _ _ _ _ _ SPR) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & FSZ & AF0 & SR0 & AK0).
    (* a byte the window misses is kept, with its writability *)
    assert (EQ : forall a, 0 <= a < 2^64 -> disjoint_from W a 1 -> eqon m m' a).
    { intros a Ha DJ. apply (eqon_munchA W m m' a MU WM Ha). eapply (disjoint_outside W a 1); [exact DJ| lia]. }
    assert (KR : forall a, ac_sp F <= a < SPE -> eqon m m' a).
    { intros a Ha. apply EQ; [lia| djS HW]. }
    assert (KZ : forall a, shadow_of (ac_sp F) <= a < shadow_of (ac_sp F) + Z.of_nat (nshz (ac_sp F) (SPE - ac_sp F)) ->
                           eqon m m' a).
    { intros a Ha. unfold nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
      pose proof (div8_bounds (ac_sp F + (SPE - ac_sp F) - 1)).
      apply EQ; [rewrite shadow_of_div in Ha; unfold SHB in *; Z.div_mod_to_equations; lia|].
      eapply disjoint_from_S0; [exact HW| | | | | | |];
        unfold V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO, amem_rng in *;
        rewrite ?shadow_of_div in *; unfold SHB in *; Z.div_mod_to_equations; lia. }
    destruct SR0 as ((top & pad & TS & EQT & TP) & FK & Z1 & ST & SW).
    destruct FK as (K1 & (j2 & K2) & (j3 & K3) & (ln & K4) & (j5 & K5) & K6 & K7 & K8).
    unfold A_TR_LINE, A_FKSH_TL in *.
    eapply (sprivXA_close F SPE T X0 hv0 sn0 sw0 h20 fsv0 sv m' FSZ).
    - (* the contract's frame [s1, s1 + 704): above the callees' stack piece *)
      eapply aframeA_eqonA; [exact FSZ| exact AF0|]. intros a Ha. apply EQ; [lia| djS HW].
    - unfold sprestA, fkprivA. unfold A_TR_LINE, A_FKSH_TL.
      split.
      { exists top, pad. split; [exact TS|]. split; [exact EQT|].
        eapply rw_cells_eqon; [exact TP|]. intros a Ha. rewrite TS in Ha. apply KR. lia. }
      split.
      { split; [eapply rw_cells_eqon; [exact K1|]; intros a Ha; cszS_in Ha; apply EQ; [lia| djS HW]|].
        split; [exists j2; eapply rw_cells_eqon; [exact K2|]; intros a Ha; cszS_in Ha; apply EQ; [lia| djS HW]|].
        split; [exists j3; eapply rw_cells_eqon; [exact K3|]; intros a Ha; cszS_in Ha; apply EQ; [lia| djS HW]|].
        split; [exact LN|].
        split; [exists j5; eapply rw_cells_eqon; [exact K5|]; intros a Ha; cszS_in Ha; apply EQ; [lia| djS HW]|].
        split; [eapply rw_cells_eqon; [exact K6|]; intros a Ha; cszS_in Ha; apply EQ; [lia| djS HW]|].
        split; [eapply rw_cells_eqon; [exact K7|]; intros a Ha; cszS_in Ha;
                apply EQ; [rewrite shadow_of_div in Ha; unfold SHB in *; lia| djS HW]
              | exact K8']. }
      split; [eapply shz0_eqon; [exact Z1| exact KZ]|].
      split; [eapply stk_eqon; [exact ST| exact KR]|].
      eapply shw_eqon; [exact SW| exact KZ].
    - (* the arms' locals [fr + 32, fr + 480) and their shadow [4, 60): below V and the line *)
      eapply afkA_eqonA; [exact AK0|]. intros a [Ha|Ha];
        (apply EQ; [rewrite ?shadow_of_div in Ha; unfold SHB in *; lia| djS HW]).
  Qed.

  Local Notation FK5 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC) (ac_fr F)
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)).

  (** the heap across the window: V and the line lie in target_run's fake block, stdout's FILE and buffer in client
      image ranges *)
  Lemma AHEAP_frame_S0 : forall F L RNG st m m' W,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st (map to_ablock (ac_lb F) ++ ac_fk F) m ->
    munch W m m' -> wmono psegs m m' -> win_S0 F W -> lay_S0 F -> In (FK5 F) (ac_fk F) ->
    (exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv) ->
    (exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st (map to_ablock (ac_lb F) ++ ac_fk F) m'.
  Proof.
    intros F L RNG st m m' W HP MU WM HW LY FK ACF ACB. layS LY F.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FK.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
    eapply Forall_impl; [| exact HW]. intros [l h] X. cbn in X |- *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
    assert (INF : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC) (ac_fr F) 2048)
                     (map to_ablock (ac_lb F) ++ ac_fk F)) by (apply in_or_app; right; exact FK).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
    destruct X as [X|[X|[X|[X|[X|[X|X]]]]]].
    - left. right. right. exists A_TR_FKC, (ac_fr F), 2048. split; [exact INF|]. unfold V_A, A_V_OFF, A_V_SIZE in X. lia.
    - left. left. lia.
    - right. right. left. rewrite !shadow_of_div in X. unfold SHB in X. lia.
    - left. right. right. exists A_TR_FKC, (ac_fr F), 2048. split; [exact INF| lia].
    - right. right. right. right. exists A_TR_FKC, (ac_fr F), 2048. split; [exact INF|].
      rewrite !shadow_of_div in X. unfold SHB in X. Z.div_mod_to_equations. lia.
    - left. right. left. destruct ACF as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
    - left. right. left. destruct ACB as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
  Qed.

  (** what the window keeps (presFA over winFA): it misses every client address of the caller *)
  Lemma presFA_S0 : forall F SPE m m' W RNG st,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st (map to_ablock (ac_lb F) ++ ac_fk F) m ->
    munch W m m' -> wmono psegs m m' -> win_S0 F W -> lay_S0 F -> In (FK5 F) (ac_fk F) ->
    (forall b, In b (ac_fk F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b)) ->
    presFA AI F (winFA F SPE) m m'.
  Proof.
    intros F SPE m m' W RNG st HP MU WM HW LY FK FKA a Ha HC. split; [| intros X; apply WM; exact X].
    layS LY F.
    apply MU. rewrite Mem.wa_unsigned by lia.
    assert (OUT : (a + 1 <= V_A F \/ V_A F + A_V_SIZE <= a) -> (a + 1 <= ac_lo F \/ ac_s1 F <= a) ->
                  (a + 1 <= shadow_of (ac_lo F) \/ shadow_of (ac_s1 F) <= a) -> (a + 1 <= ac_fr F + 1264 \/ ac_fr F + 1504 <= a) ->
                  (a + 1 <= shadow_of (ac_fr F) + 158 \/ shadow_of (ac_fr F) + 188 <= a) ->
                  (a + 1 <= RSTDOUT \/ RSTDOUT + 232 <= a) -> (a + 1 <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= a) -> outside W a).
    { intros O1 O2 O3 O4 O5 O6 O7. eapply (disjoint_outside W a 1); [eapply disjoint_from_S0; eassumption| lia]. }
    unfold aclientA, winFA in HC.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in HC, FK.
    unfold V_A, A_V_OFF, A_V_SIZE in OUT.
    destruct HC as [[HC1 HC2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - apply OUT; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO in *; lia.
    - destruct b as [[p A] n]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n)
                      (map to_ablock (ac_lb F) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity| exact Hb]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN) as (_ & ABR & _).
      destruct ABR as (ABK & _ & ATP & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN
                    (in_or_app _ _ _ (or_intror FK)) ltac:(discriminate)) as DJ.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in DJ.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in DJ.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK.
      apply OUT; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO in *; lia.
    - pose proof (FKA _ Hb) as FKb.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKb.
      apply OUT; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO in *; lia.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI1. unfold alib_w, A_DSLC_LO, A_DSLC_HI in NA.
      apply OUT; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO in *; lia.
    - (*           r2: the ASan low-memory end (ABase.KLS) and HIGHMEM_LO by name (    form; ablk's two windows) *)
      assert (A' : (ac_sp F <= a' < 2^47) \/ ((AddrA.img_hi <= a' /\ a' + 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS) \/ (HIGHMEM_LO <= a' /\ a' < ATOP))).
      { destruct Ha' as [X|(b & Hb & Hr)]; [left; exact X|]. pose proof (FKA _ Hb) as FKb.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, HIGHMEM_LO in FKb |- *. right. lia. }
      pose proof (div8_bounds a'). pose proof (div8_bounds ATOP).
      apply OUT; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in *; try lia.
  Qed.
End KitS0.
