(*        (inflate() G6 cases G / D,           ): g-residue's UWC socket (DUA/Zi/A_infwUwc.uwc_stmtA) discharged for
   updatewindow entered with the window UNSET.
   - The model: A_uwGDm.uw_unset_splitA turns updatewindow's run into the zalloc hook's run, then a pure tail.
   - The machine: A_uwhookA.uw_hook_okA (every contract laid) runs updatewindow from its entry to lv5_RU.
   - The memory: A_uwLmA moves LMEMA across the call (lmemA_agreeA for the frame, lmemA_coreA for the rest).
   - D (denied): LMEMA at the same state and constants.
   - G (granted): the call constants gain the new window (ictx_winA, iafp_winA). LMEMA is at the SEQ twin
     (A_uwGDm.uw_twin_seqA), since the grant's bytes are junk in memory and zeros in the model.
   One Section hypothesis, ACI_INF: inflate's tables lie in the client image. The instance's aci_I starts with
   (       ,        ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflMemS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwhookA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwLmA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Win.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).
  Local Notation vw W N := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwLmA.vwinA v W N).

  (** the call's constants with a new window [W, W + N): a heap grant below the callees' stack *)
  Lemma ictx_winA : forall W N, ictxA v -> ca_WB v = 0 -> ca_WN v = 0 ->
    0 < W -> W mod 16 = 0 -> 0 < N <= 2 ^ 23 -> N mod 8 = 0 -> W + N < 2 ^ 63 -> AddrAU.img_hi <= W ->
    amem_rng W N -> W + N <= CS -> CSP <= FA -> (NF + IA_NFR <= W \/ W + N <= NF) ->
    sep ZP 112 W N -> sep S 7176 W N -> (0 < NI -> sep I0 NI W N) -> (0 < NO -> sep P0 NO W N) ->
    ictxA (vw W N).
  Proof using .
    intros W N C EWB EWN W0 W16 HN N8 W63 WIMG WAM WCS WFA WNF DZ DS DI DP.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    pose proof (ia_d_fC v C) as DFC. pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2).
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    unfold IA_SAVE, IA_CSTK, IA_NFR in *.
    constructor; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwLmA.vwinA ca_sp ca_R0 ca_ZP ca_S ca_I0 ca_P0 ca_WB
                      ca_NI ca_NO ca_WN ca_flush ca_TOT0 ca_fa ca_ff ca_opq ca_NF ca_CSP ca_SCR ca_FK].
    all: first [ exact (ia_ret v C) | exact (ia_sp v C) | exact (ia_NF v C) | exact (ia_CSP v C) | exact (ia_ZP v C)
               | exact (ia_S v C) | exact (ia_I0 v C) | exact (ia_P0 v C) | exact (ia_flush v C) | exact (ia_TOT0 v C)
               | exact (ia_hooks v C) | exact (ia_d_fN v C) | exact (ia_d_fC v C) | exact (ia_d_NC v C)
               | exact (ia_d_sZ v C) | exact (ia_d_sS v C) | exact (ia_d_sI v C) | exact (ia_d_sP v C)
               | exact (ia_d_ZS v C) | exact (ia_d_ZI v C) | exact (ia_d_ZO v C) | exact (ia_d_SI v C)
               | exact (ia_d_SP v C) | exact (ia_d_IP v C) | exact (ia_o_Z v C) | exact (ia_o_S v C)
               | exact (ia_o_I v C) | exact (ia_o_P v C) | exact (ia_sh_CN v C) | exact (ia_CShi v C)
               | exact (ia_FK v C) | idtac ].
    all: try unfold IA_SAVE, IA_CSTK, IA_NFR.
    - (* ia_WB *) split; [lia|]. split; [lia|]. right. lia.
    - (* ia_d_sW *) intros x Hx. split; [lia|]. split; [lia|]. lia.
    - exact DZ.
    - exact DS.
    - exact DI.
    - exact DP.
    - intros _. exact WIMG.
    - pose proof (ia_am v C) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13).
      repeat split; try assumption. intros _. exact WAM.
    - intros P len HP. pose proof (ia_sh_Cx v C) as SX.
      destruct HP as [E|[E|[E|[E|[E|[E|[E|E]]]]]]];
        [ apply SX; left; exact E | apply SX; right; left; exact E | apply SX; do 2 right; left; exact E
        | apply SX; do 3 right; left; exact E | | apply SX; do 5 right; left; exact E
        | apply SX; do 6 right; left; exact E | apply SX; do 7 right; exact E ].
      injection E as -> ->. right.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMemS6a.nshz8S by (Z.to_euclidean_division_equations; lia).
      unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.to_euclidean_division_equations. lia.
    - Z.to_euclidean_division_equations. lia.
  Qed.

  Lemma iafp_winA : forall W N RNG RNG', IAFP v RNG -> ITreeAU2.fp_le RNG RNG' ->
    rng RNG' W N -> rng RNG' (shadow_of W) (Z.of_nat (nshz W N)) -> IAFP (vw W N) RNG'.
  Proof using .
    intros W N RNG RNG' FP LE RW RS. destruct FP as [Fo Fi Fp Fw Fimg Fsh Fsi Fwi Fwo].
    constructor; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwLmA.vwinA ca_sp ca_R0 ca_ZP ca_S ca_I0 ca_P0 ca_WB
                      ca_NI ca_NO ca_WN ca_flush ca_TOT0 ca_fa ca_ff ca_opq ca_NF ca_CSP ca_SCR ca_FK].
    - intros P L HP. exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fo P L HP)).
    - intros H. exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fi H)).
    - intros H. exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fp H)).
    - intros _. exact RW.
    - exact (ITreeAU2.rng_fp_le _ _ _ _ LE Fimg).
    - intros P L [H|[H|[H|(E & H)]]].
      + exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fsh P L (or_introl H))).
      + exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fsh P L (or_intror (or_introl H)))).
      + exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fsh P L (or_intror (or_intror (or_introl H))))).
      + injection E as -> ->. exact RS.
    - exact (ITreeAU2.rng_fp_le _ _ _ _ LE Fsi).
    - (* IAFP r11 (       ): the window-shadow fields; vw keeps I0 / NI / P0 / NO *)
      intros P n A B D. exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fwi P n A B D)).
    - intros P n A B D. exact (ITreeAU2.rng_fp_le _ _ _ _ LE (Fwo P n A B D)).
  Qed.
End Win.

(** ** LMEMA after the hook call, at (vwinA v W N) and a state s' that keeps lens / work / codes *)
Section Hook.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
  Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
  Hypothesis ACI_INF : exists iv, In iv CI /\ fst iv <= IA_ORDER /\ IA_DISTFIX + 128 <= snd iv.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).
  Local Notation vw W N := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwLmA.vwinA v W N).

  (** a writable range above the image is mapped *)
  Lemma mapped_of_wrA : forall (m : word -> option byte) A n P k, Mem.wr_at psegs m A n -> AddrAU.img_hi <= A ->
    A <= P -> P + k <= A + n -> mapped m P k.
  Proof using .
    intros m A n P k (W0 & W1 & W) H1 H2 H3 x Hx. pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R.
    specialize (W (bv_unsigned x - A) ltac:(lia)). replace (A + (bv_unsigned x - A)) with (bv_unsigned x) in W by lia.
    rewrite DAUImg.ref_wview_overlay in W by (rewrite Mem.wa_unsigned by lia; lia).
    rewrite <- (MState.Z_to_bv_bv_unsigned x). exact W.
  Qed.

  Lemma lmemA_hookA : forall (LB NL : list ablock) L RNG' st' (M m' : word -> option byte) lo
      (s s' : inflate_state) (c : icall) (r : iregs) (W N ws' wh' wn' : Z),
    ictxA v -> LMEMA v (mkW s c r) M -> 0 <= ir_put r <= NO ->
    AHEAPa L RNG' st' (NL ++ LB) m' ->
    (forall a, 0 <= a < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB CSP a ->
       ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a -> ~ (S + 68 <= a < S + 96) ->
       ~ (shadow_of (CSP - 112 - Callee6a.AM_STK) <= a < shadow_of (CSP - 112)) -> m' (Mem.wa a) = M (Mem.wa a)) ->
    Mem.mem_inv psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' ->
    Frame.stk psegs m' lo CSP -> StackA.stk_shz0 psegs m' (CSP - 112) Callee6a.AM_STK ->
    CSP = FA -> ATOP + 4096 <= lo -> lo <= CS -> NF = ca_FK v ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0)
          (ca_FK v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0)) LB ->
    (exists p A0 k, In (HB p A0 k) LB /\ A0 <= S /\ S + 7176 <= A0 + k) ->
    (exists p A0 k, In (HB p A0 k) LB /\ A0 <= ZP /\ ZP + 112 <= A0 + k) ->
    (exists p A0 k, In (HB p A0 k) LB /\ A0 <= I0 /\ I0 + NI <= A0 + k) ->
    (0 < NO -> exists p A0 k, In (HB p A0 k) LB /\ A0 <= P0 /\ P0 + NO <= A0 + k) ->
    is_lens s' = is_lens s -> is_work s' = is_work s -> is_codes s' = is_codes s ->
    (* the state's window block after the call, and the scalars it gives *)
    ca_WB v = 0 ->
    cell s6a_segs m' (S + 68) 4 (is_wbits s) -> cell s6a_segs m' (S + 72) 4 ws' -> cell s6a_segs m' (S + 76) 4 wh' ->
    cell s6a_segs m' (S + 80) 4 wn' -> cell s6a_segs m' (S + 88) 8 W ->
    isl_vals IA_LENFIX IA_DISTFIX (iset_head s' (ca_hd v)) (ISP ZP W) S
    = isl_vals IA_LENFIX IA_DISTFIX (iset_wnext (iset_whave (iset_wsize (iset_head s (ca_hd v)) ws') wh') wn') (ISP ZP W) S ->
    (N <> 0 -> cells s6a_segs m' W 1 1 N (arr_get (is_window s'))) -> (0 < N -> shz s6a_segs m' W N) ->
    (0 < N -> Callee6a.asan_win m' W N) -> (N <> 0 -> mapped m' W N) ->
    LMEMA (vw W N) (mkW s' c r) m'.
  Proof using ACI_INF.
    intros LB NL L RNG' st' M m' lo s s' c r W N ws' wh' wn' C HM Hput HA FR Hinv Hrt Hst Hstk ECSP ALO LOC ENF INF
      (pS & AS & kS & INS & BS1 & BS2) (pZ & AZ & kZ & INZ & BZ1 & BZ2) (pI & AI0 & kI & INI & BI1 & BI2) HPb
      Elens Ework Ecodes EWB C56 C60 C64 C68 C72 Eisl Cwin Shw Awi MW.
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    assert (INL : forall b, In b LB -> In b (NL ++ LB)) by (intros b Hb; apply in_or_app; right; exact Hb).
    assert (HF' : forall a, 0 <= a < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwLmA.hk_okA v CI LB a ->
                  m' (Mem.wa a) = M (Mem.wa a)) by (intros a Ha (Hc & Hx & Hs & He); exact (FR a Ha Hc Hx Hs He)).
    assert (HFA : CSP <= FA) by (rewrite ECSP; lia).
    assert (HFK : exists cls k, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cls) NF k) LB /\ IA_NFR <= k).
    { exists 0, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0). rewrite ENF. split; [exact INF|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize, IA_NFR. cbn. lia. }
    assert (HZb : exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= ZP
                  /\ ZP + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                                 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b)
      by (exists (HB pZ AZ kZ); split; [exact INZ | cbn; lia]).
    assert (HIb : exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= I0
                  /\ I0 + NI <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                                + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b)
      by (exists (HB pI AI0 kI); split; [exact INI | cbn; lia]).
    assert (HPb' : 0 < NO -> exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= P0
                  /\ P0 + NO <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                                + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b).
    { intros Hn. destruct (HPb Hn) as (pP & AP0 & kP & INP & BP1 & BP2). exists (HB pP AP0 kP). split; [exact INP | cbn; lia]. }
    assert (HSb : exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= S
                  /\ S + 7176 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                                 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b)
      by (exists (HB pS AS kS); split; [exact INS | cbn; lia]).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwLmA.lmemA_agreeA v CI LB M m' lo C HF' HFA ALO LOC HFK HZb HIb
                HPb' HSb ACI_INF)
      as (AZ' & AI' & AP' & AF' & AN' & AS1 & AS2 & AT1 & AT2 & AT3 & AH & AC1 & AC2).
    assert (ASx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwLmA.agree_onA M m' (S + 168) 6992)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwLmA.agree_on_subA; [exact AS2 | lia | lia]).
    assert (Csc : isl_scalars s6a_segs IA_LENFIX IA_DISTFIX m' S (ISP ZP W) (iset_head s' (ca_hd v))).
    { pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc. rewrite EWB in Msc.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwLmA.isl_win_updA M m' S ZP 0 W (iset_head s (ca_hd v)) ws' wh' wn'
                    Msc AS1 AS2 ltac:(lia) ltac:(lia) C56 C60 C64 C68 C72) as R.
      unfold isl_scalars in *. rewrite Eisl. exact R. }
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwLmA.lmemA_coreA v W N lo (mkW s c r) (mkW s' c r) M m' C HM Hput
              eq_refl eq_refl Elens Ework Ecodes AZ' AI' AP' AF' AN' ASx
              AT1 AT2 AT3 AH AC1 AC2 Hstk Hinv Hrt Hst LOC Csc Cwin).
      + eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwhookA.shz0_blkU AI _ _ _ _ _ _ _ _ S 7176 HA (INL _ INS));
          [lia | lia | Z.to_euclidean_division_equations; lia | reflexivity | lia].
      + eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwhookA.shz0_blkU AI _ _ _ _ _ _ _ _ ZP 112 HA (INL _ INZ));
          [lia | lia | Z.to_euclidean_division_equations; lia | reflexivity | lia].
      + intros Hn. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwhookA.shz_blkU AI _ _ _ _ _ _ _ _ I0 NI HA (INL _ INI));
          [lia | lia | lia].
      + intros Hn. destruct (HPb Hn) as (pP & AP0 & kP & INP & BP1 & BP2).
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwhookA.shz_blkU AI _ _ _ _ _ _ _ _ P0 NO HA (INL _ INP));
          [lia | lia | lia].
      + exact Shw.
      + exact Awi.
      + intros Hn. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwhookA.asan_win_blkU AI _ _ _ _ _ _ _ _ I0 NI HA (INL _ INI));
          [lia | lia | lia].
      + intros Hn. destruct (HPb Hn) as (pP & AP0 & kP & INP & BP1 & BP2).
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwhookA.asan_win_blkU AI _ _ _ _ _ _ _ _ P0 NO HA (INL _ INP));
          [lia | lia | lia].
      + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA (INL _ INS))
          as (_ & _ & _ & _ & _ & WR & _).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA (INL _ INS))
          as (B1 & _).
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr] in B1.
        eapply mapped_of_wrA; [exact WR | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B1; lia | lia | lia].
      + exact MW.
  Qed.
End Hook.
End FXG.
