(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*           (             )             WHOLE RETARGET to the r2 ASan pin (api r2         , ASan         , lps
           ) of         D17b/DUA/Sp/A_s0win.v from           's one-off e12x base (md5                                  
   relabel_a1 + repath_a1; the 11-15 image top -> AddrAU.img_hi), names kept (   (c)). Hand rows: ASpFrags -> Tr2/Seg/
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitB ASpKitW.
(* RETARGET (              , AU way B): the ASan text's ASpKitS / ASpKitG / ASpKitF and Seg/A_SegBase (way A's sprivXA and
   its eqon lemmas) have no AU twin and are not Required; the AU sprivA is ASpInv's (sprivA_munch_S0 below) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
(*           SPEED:      step 3 in the TEXT-LOCAL form (    ): LiaFastL (ed.3, placed l0bj) is Required, never LiaFast;
   as45: 86.0 -> 30.5 s u, the six Section lemmas' closed types SAME (                 ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

(** V, the stack below the frame base s1 from ac_lo and its shadow, the line buffer [1264, 1504) of the fake frame
    and its shadow bytes [158, 188) of the frame, stdout's FILE, stdout's buffer *)
Definition win_S0 (F : actxA) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z =>
            (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)
            \/ (ac_lo F <= fst iv /\ snd iv <= ac_sp F)
            \/ (shadow_of (ac_lo F) <= fst iv /\ snd iv <= shadow_of (ac_sp F))   (* RETARGET (AU way B): the callees' stack
                                                                                  piece [ac_lo F, ac_sp F) (ASan: up to ac_s1 F) *)
            \/ (ac_fr F + 1264 <= fst iv /\ snd iv <= ac_fr F + 1504)
            \/ (shadow_of (ac_fr F) + 158 <= fst iv /\ snd iv <= shadow_of (ac_fr F) + 188)
            \/ (RSTDOUT <= fst iv /\ snd iv <= RSTDOUT + 232)
            \/ (RSTDOUT_BUF <= fst iv /\ snd iv <= RSTDOUT_BUF + 1024)) W.

Lemma disjoint_from_S0 : forall F W A k, win_S0 F W ->
  (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> (A + k <= ac_lo F \/ ac_sp F <= A) ->
  (A + k <= shadow_of (ac_lo F) \/ shadow_of (ac_sp F) <= A) -> (A + k <= ac_fr F + 1264 \/ ac_fr F + 1504 <= A) ->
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
  { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app;
      [lia| lia| lia| unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia
                     | unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia| lia| |].
    - eapply shz0_munchA; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact Z0]| exact MU| exact DJ];
        lia.
    - replace (SP - ARM_STACK_A + (ARM_STACK_A - k)) with (SP - k) by lia. exact Z1. }
  replace ((ARM_STACK_A - k) + k) with ARM_STACK_A in E by lia. exact E.
Qed.

Section KitS0.
  Context {rc : runConstT}.
  Local Notation mem := (word -> option byte).

  (** a stack fact above the image survives anything that keeps every mapping (          's ASpKitW.stk_wmono_hi) *)
  Lemma stk_wmono_hiS : forall (m m' : mem) lo hi, stk psegs m lo hi -> wmono psegs m m' -> AddrAU.img_hi <= lo ->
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
    ac_fr F mod 32 = 0 /\ AddrAU.img_hi <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ ATOP + 4096 <= ac_lo F
    /\ ac_lo F + ARM_STACK_A <= ac_sp F /\ ac_sp F <= ac_ab F /\ ac_ab F <= 2^47 /\ ac_sp F mod 32 = 0
    /\ ((0 <= ac_fr F /\ ac_fr F + 2048 <= SHB) \/ (HIGHMEM_LO <= ac_fr F /\ ac_fr F + 2048 <= 2^47))
    /\ ac_s1 F = ac_sp F.   (* RETARGET (              , AU way B;                   ): the AU real frame is [ac_sp F, SPE)
                               and s1 = sp (ASpFrags.spctx_okA's third fact); the ASan text (way A) had ac_sp F = ac_s1 F + 704 *)

  #[local] Ltac layS L F := pose proof L as (LF32 & LF0 & LFL & LAL & LLS & LSA & LA47 & LS32 & LFA & LESP);
    pose proof (@ATOP_lo rc); pose proof (@ATOP_hi rc);
    pose proof (div8_bounds (ac_fr F)); pose proof (div8_bounds (ac_lo F)); pose proof (div8_bounds (ac_sp F));
    pose proof (div8_bounds (ac_s1 F));
    unfold ARM_STACK_A in LLS.
  #[local] Ltac djS HW := eapply disjoint_from_S0; [exact HW| | | | | | |];
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ length];
    unfold V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, HIGHMEM_LO, amem_rng in *;
    rewrite ?shadow_of_div in *; unfold SHB in *; lia.

  (** the runtime cells (rt_cellsA): image cells clear of stdout's FILE and buffer *)
  Lemma rt_cellsA_S0 : forall F W m m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> munch W m m' ->
    wmono psegs m m' -> win_S0 F W -> lay_S0 F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'.
  Proof.
    intros F W m m' RT MU WM HW L. layS L F.
    revert RT. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_asan_mem,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT,
      shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR.
    intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2).
    #[local] Ltac rwS H HW MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| djS HW].
    #[local] Ltac clS H HW MU := eapply cell_munchA; [exact MU| djS HW| lia| cbn; lia| exact H].
    split; [split; [rwS S1 HW MU WM| rwS S2 HW MU WM]|]. split; [rwS U1 HW MU WM|]. split; [rwS U2 HW MU WM|].
    split; [split; [clS M1 HW MU| split; [clS M2 HW MU| split; [clS M3 HW MU| clS M4 HW MU]]]|].
    split; [rwS L1 HW MU WM| rwS L2 HW MU WM].
  Qed.

  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.

  (** BaseA across the window, stdout's FILE (written by fwrite) supplied at m' *)
  Lemma BaseA_munch_S0 : forall F d st st' m m' W,
    BaseA glob_shzA F d st m -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' -> win_S0 F W -> lay_S0 F ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> stdout_file m' (psa_so st') ->
    ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP ->
    ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr (ac_buf F) /\ ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS)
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
    { destruct AUX as (av & auvs & aur & rnd & C1 & BA1 & BA2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auvs, aur, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. eapply rw_cells_munchD; [exact C1| exact MU| djS HW].
      - eapply bytes_at_munchD; [exact BA1| exact MU| djS HW].
      - eapply bytes_at_munchD; [exact BA2| exact MU| djS HW].
      - repeat (split; [assumption|]). exact XS. }
    split; [eapply rt_cellsA_S0; eassumption|].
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
      eapply (disjoint_outside W (shadow_of a) 1); [djS HW| lia]. }
    split.
    { unfold glob_shzS in *.
      assert (DS : forall P len, 0 <= P -> 0 < len -> P + len <= AddrAU.img_hi ->
                     disjoint_from W (shadow_of P) (Z.of_nat (nshz P len))).
      { intros P len P0 L0 PL. rewrite nshz_val by lia. pose proof (div8_bounds P). pose proof (div8_bounds (P + len - 1)).
        djS HW. }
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
    (*           r2: ASpKitB's penvA_m_munchA states its windows by symbol (got_ssp, shad ..): closed terms, computed to
       numerals before djS, as r2's ASpKitW does (k first: k contains A) *)
    eapply ASpKitB.penvA_m_munchA; [exact PENV| exact MU| exact WM| | | | | |];
      [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashsafe; repeat split| ..];
      lazymatch goal with |- disjoint_from _ ?A ?k =>
        let a := eval vm_compute in A in let b := eval vm_compute in k in change k with b; change A with a end;
      djS HW.
  Qed.

  (* RETARGET (              , AU way B;                   ): the ASan text's sprivXA_munch_S0 (ASpFrags' way-A fragment
     predicate sprivXA, its open / close lemmas in ASpKitF and the eqon lemmas of ASpKitS / ASpKitG, none of which has an AU
     twin) is RESTATED as sprivA_munch_S0 over the AU ASpInv.sprivA (the four slot runs, the 16 bytes at s1 + 480, F's
     second copy at s1 + 496, pscratchA, the saves, fkprivA, the real frame [ac_sp F, SPE) with its zero writable shadow).
     Every piece outside S0's window is carried by munch (disjoint_from_S0); the line and its shadow run (f2 x17, f8 x30,
     f3 x8 at shadow_of F + 141, ASpInv.fkprivA's last conjunct) are supplied anew at m', as the ASan text's line and tail. *)
  #[local] Ltac cszA := cbn [cells_size csize fkhdr_cells fkband_cells fkband_sh wcells slotsA_run1 slotsA_run2 slotsA_run3
                             slotsA_run4 concat map repeat app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].

  Lemma sprivA_munch_S0 : forall F SPE s sv m m' W,
    sprivA F SPE s sv m -> munch W m m' -> wmono psegs m m' -> win_S0 F W -> lay_S0 F ->
    ac_sp F + A_TR_REAL <= SPE <= ac_sp F + A_TR_REAL + 32 -> SPE <= 2^47 ->
    (exists line, rw_cells psegs m' (ac_fr F + A_TR_LINE) [CB 240 line]) ->
    rw_cells psegs m' (shadow_of (ac_fr F) + 141)
      (map (fun v => C1 (Z_to_bv 8 v)) (repeat 0xf2 17 ++ repeat 0xf8 30 ++ repeat 0xf3 8)) ->
    sprivA F SPE s sv m'.
  Proof.
    intros F SPE s sv m m' W SPR MU WM HW L SP1 SP3 LN K7'.
    layS L F.
    destruct SPR as ((T1 & T2 & T3 & T4) & (j1 & P2) & P3 & PS & P5 & FK & Z1 & Z2 & SW).
    destruct PS as ((k1 & Q1) & (k2 & Q2) & (k3 & Q3) & (k4 & Q4) & (k5 & Q5) & Q6 & SH1 & SH2 & SH3 & SH4 & SH5 & SH6 & SH7 & SH8).
    destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j3 & K4) & K5 & K6 & K7).
    pose proof (shadow_band (ac_fr F) ltac:(lia)) as (B1 & B2). rewrite shadow_of_div in B1, B2.
    unfold sprivA, fkprivA, slots_cellsA, pscratchA.
    unfold A_TR_LINE, A_TR_SLOT_FR2, A_TR_SAVES, A_TR_REAL, A_TR_LOCALS, A_SLOT_RUN1, A_SLOT_RUN2, A_SLOT_RUN3,
      A_SLOT_RUN4, A_SCR1, A_SCR2, A_SCR3, A_SCR4 in *.
    (* the shadow of a real-frame piece [P, P + len): disjoint from the window *)
    assert (DZ : forall P len, ac_sp F <= P -> 0 < len -> P + len <= SPE ->
                   disjoint_from W (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len HP HL HE. rewrite nshz_val by lia. pose proof (div8_bounds P). pose proof (div8_bounds (P + len - 1)). djS HW. }
    split.
    { split; [eapply rw_cells_munchD; [exact T1| exact MU|]; cszA; djS HW|].
      split; [eapply rw_cells_munchD; [exact T2| exact MU|]; cszA; djS HW|].
      split; [eapply rw_cells_munchD; [exact T3| exact MU|]; cszA; djS HW|].
      eapply rw_cells_munchD; [exact T4| exact MU|]; cszA; djS HW. }
    split; [exists j1; eapply rw_cells_munchD; [exact P2| exact MU|]; cszA; djS HW|].
    split; [eapply rw_cells_munchD; [exact P3| exact MU|]; cszA; djS HW|].
    split.
    { split; [exists k1; eapply rw_cells_munchD; [exact Q1| exact MU|]; cszA; djS HW|].
      split; [exists k2; eapply rw_cells_munchD; [exact Q2| exact MU|]; cszA; djS HW|].
      split; [exists k3; eapply rw_cells_munchD; [exact Q3| exact MU|]; cszA; djS HW|].
      split; [exists k4; eapply rw_cells_munchD; [exact Q4| exact MU|]; cszA; djS HW|].
      split; [exists k5; eapply rw_cells_munchD; [exact Q5| exact MU|]; cszA; djS HW|].
      split; [eapply rw_cells_munchD; [exact Q6| exact MU|]; cszA; djS HW|].
      unfold shw in SH2, SH4, SH6, SH8 |- *.
      split; [eapply shz0_munchA; [exact SH1| exact MU| apply DZ; lia]|].
      split; [eapply wr_at_transport; [exact SH2| exact WM]|].
      split; [eapply shz0_munchA; [exact SH3| exact MU| apply DZ; lia]|].
      split; [eapply wr_at_transport; [exact SH4| exact WM]|].
      split; [eapply shz0_munchA; [exact SH5| exact MU| apply DZ; lia]|].
      split; [eapply wr_at_transport; [exact SH6| exact WM]|].
      split; [eapply shz0_munchA; [exact SH7| exact MU| apply DZ; lia]|].
      eapply wr_at_transport; [exact SH8| exact WM]. }
    split; [eapply rw_cells_munchD; [exact P5| exact MU|]; cbn [cells_size csize sv_cells saves_cells map Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; djS HW|].
    split.
    { split; [eapply rw_cells_munchD; [exact K1| exact MU|]; cszA; djS HW|].
      split; [exists j2; eapply rw_cells_munchD; [exact K2| exact MU|]; cszA; djS HW|].
      split; [exact LN|].
      split; [exists j3; eapply rw_cells_munchD; [exact K4| exact MU|]; cszA; djS HW|].
      split; [eapply rw_cells_munchD; [exact K5| exact MU|]; cszA; djS HW|].
      split; [eapply rw_cells_munchD; [exact K6| exact MU|]; cszA; djS HW| exact K7']. }
    split; [eapply shz0_munchA; [exact Z1| exact MU| apply DZ; lia]|].
    split; [eapply stk_munchA; [exact Z2| exact MU| exact WM| djS HW]|].
    unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
  Qed.

  Local Notation FK5 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake A_TR_FKC) (ac_fr F)
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)).

  (** the heap across the window: V and the line lie in target_run's fake block, stdout's FILE and buffer in client
      image ranges *)
  Lemma AHEAP_frame_S0 : forall F L RNG st m m' W,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st (map to_ablock (ac_lb F) ++ ac_fk F) m ->
    munch W m m' -> wmono psegs m m' -> win_S0 F W -> lay_S0 F -> In (FK5 F) (ac_fk F) ->
    (exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv) ->
    (exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st (map to_ablock (ac_lb F) ++ ac_fk F) m'.
  Proof.
    intros F L RNG st m m' W HP MU WM HW LY FK ACF ACB. layS LY F.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FK.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
    eapply Forall_impl; [| exact HW]. intros [l h] X. cbn in X |- *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
    assert (INF : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake A_TR_FKC) (ac_fr F) 2048)
                     (map to_ablock (ac_lb F) ++ ac_fk F)) by (apply in_or_app; right; exact FK).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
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
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st (map to_ablock (ac_lb F) ++ ac_fk F) m ->
    munch W m m' -> wmono psegs m m' -> win_S0 F W -> lay_S0 F -> In (FK5 F) (ac_fk F) ->
    (forall b, In b (ac_fk F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b)) ->
    presFA AI F (winFA F SPE) m m'.
  Proof.
    intros F SPE m m' W RNG st HP MU WM HW LY FK FKA a Ha HC. split; [| intros X; apply WM; exact X].
    layS LY F.
    apply MU. rewrite Mem.wa_unsigned by lia.
    assert (OUT : (a + 1 <= V_A F \/ V_A F + A_V_SIZE <= a) -> (a + 1 <= ac_lo F \/ ac_sp F <= a) ->
                  (a + 1 <= shadow_of (ac_lo F) \/ shadow_of (ac_sp F) <= a) -> (a + 1 <= ac_fr F + 1264 \/ ac_fr F + 1504 <= a) ->
                  (a + 1 <= shadow_of (ac_fr F) + 158 \/ shadow_of (ac_fr F) + 188 <= a) ->
                  (a + 1 <= RSTDOUT \/ RSTDOUT + 232 <= a) -> (a + 1 <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= a) -> outside W a).
    { intros O1 O2 O3 O4 O5 O6 O7. eapply (disjoint_outside W a 1); [eapply disjoint_from_S0; eassumption| lia]. }
    unfold aclientA, winFA in HC.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in HC, FK.
    unfold V_A, A_V_OFF, A_V_SIZE in OUT.
    destruct HC as [[HC1 HC2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - apply OUT; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO in *; lia.
    - destruct b as [[p A] n]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n)
                      (map to_ablock (ac_lb F) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity| exact Hb]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN) as (_ & ABR & _).
      destruct ABR as (ABK & _ & ATP & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN
                    (in_or_app _ _ _ (or_intror FK)) ltac:(discriminate)) as DJ.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in DJ.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
      apply OUT; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO in *; lia.
    - pose proof (FKA _ Hb) as FKb.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKb.
      apply OUT; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO in *; lia.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI1. unfold alib_w, A_DSLC_LO, A_DSLC_HI in NA.
      apply OUT; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO in *; lia.
    - (*           r2: the ASan low-memory end (ABase.KLS) and HIGHMEM_LO by name (    form; ablk's two windows) *)
      assert (A' : (ac_sp F <= a' < 2^47) \/ ((AddrAU.img_hi <= a' /\ a' + 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (HIGHMEM_LO <= a' /\ a' < ATOP))).
      { destruct Ha' as [X|(b & Hb & Hr)]; [left; exact X|]. pose proof (FKA _ Hb) as FKb.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, HIGHMEM_LO in FKb |- *. right. lia. }
      pose proof (div8_bounds a'). pose proof (div8_bounds ATOP).
      apply OUT; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in *; try lia.
  Qed.
End KitS0.
