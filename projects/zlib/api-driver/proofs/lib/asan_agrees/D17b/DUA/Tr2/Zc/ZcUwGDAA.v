(*                      (                     ): r2 port (ASan pin) of         D17b/DUA/Zc/ZcUwGDAA.v (replay 0) by           's relabel_a1 + repath_a1, then one hand line (                 ):       one settings line, #[local] Set Keyed Unification, which         inherited from AsanW/AInstanceF (Global there, #[local] in its r2 edition         ). Names and statements are kept otherwise. *)
(* unit-d            (zc item 6, piece Z3;           item 1): LMEMA after zlib's OWN zalloc hook call, the twin of
         's DUA/Zi/A_uwGDA.lmemA_hookA:
   - the hook keeps every client address but ZcHkStmtIA.zcXA (ZcUwLmA.lmemA_agreeZA in place of lmemA_agreeA);
   - the z_stream and the output may lie in ANY block of the list (uncompress2's sit in its fake frame), so their
     shadow facts at m' are premises: shz0 ZP 112, and for a non-empty output shz P0 NO and asan_win P0 NO (the fa
     lemma reads them off a heap block's AI_block; Z3's ZcUwGDBA gives them per case).
   ictx_winA / iafp_winA and mapped_of_wrA are A_uwGDA's, used as they are. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflMem6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflMemS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt A_uwhookA A_uwLmA A_uwGDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHkStmtIA ZcUwLmA.
#[local] Set Keyed Unification.   (*                        's AsanW/AInstanceF set it Global; its r2 edition          sets it #[local] *)
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Unset Lia Cache. Local Unset Nia Cache. Local Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** ** LMEMA after the zc hook call, at (vwinA v W N) and a state s' that keeps lens / work / codes *)
Section HookZ.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
  Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).
  Hypothesis ACI_INF : exists iv, In iv CI /\ fst iv <= IA_ORDER /\ IA_DISTFIX + 128 <= snd iv.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).
  Local Notation vw W N := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_uwLmA.vwinA v W N).

  Lemma lmemA_hookZA : forall (LB NL : list ablock) L RNG' st' (M m' : word -> option byte) lo
      (s s' : inflate_state) (c : icall) (r : iregs) (W N ws' wh' wn' : Z),
    ictxA v -> LMEMA v (mkW s c r) M -> 0 <= ir_put r <= NO ->
    AHEAPa L RNG' st' (NL ++ LB) m' ->
    (forall a, 0 <= a < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB CSP a ->
       ~ ZcHkStmtIA.zcXA a -> ~ (S + 68 <= a < S + 96) ->
       ~ (shadow_of (CSP - 112 - Callee6a.AM_STK) <= a < shadow_of (CSP - 112)) -> m' (Mem.wa a) = M (Mem.wa a)) ->
    Mem.mem_inv psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' ->
    Frame.stk psegs m' lo CSP -> StackA.stk_shz0 psegs m' (CSP - 112) Callee6a.AM_STK ->
    CSP = FA -> ATOP + 4096 <= lo -> lo <= CS -> NF = ca_FK v ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 0)
          (ca_FK v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 0)) LB ->
    (exists p A0 k, In (HB p A0 k) LB /\ A0 <= S /\ S + 7176 <= A0 + k) ->
    (* zc: the z_stream and the output in any block of the list, their shadow facts at m' given *)
    (exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= ZP
               /\ ZP + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b) ->
    (exists p A0 k, In (HB p A0 k) LB /\ A0 <= I0 /\ I0 + NI <= A0 + k) ->
    (0 < NO -> exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= P0
               /\ P0 + NO <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                             + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b) ->
    shz0 s6a_segs m' ZP 112 -> (0 < NO -> shz s6a_segs m' P0 NO) -> (0 < NO -> Callee6a.asan_win m' P0 NO) ->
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
  Proof.
    intros LB NL L RNG' st' M m' lo s s' c r W N ws' wh' wn' C HM Hput HA FR Hinv Hrt Hst Hstk ECSP ALO LOC ENF INF
      (pS & AS & kS & INS & BS1 & BS2) HZb (pI & AI0 & kI & INI & BI1 & BI2) HPb ZSHm PSHm PAWm
      Elens Ework Ecodes EWB C56 C60 C64 C68 C72 Eisl Cwin Shw Awi MW.
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    assert (INL : forall b, In b LB -> In b (NL ++ LB)) by (intros b Hb; apply in_or_app; right; exact Hb).
    assert (HF' : forall a, 0 <= a < 2 ^ 64 -> ZcUwLmA.hk_okZA v CI LB a -> m' (Mem.wa a) = M (Mem.wa a))
      by (intros a Ha (Hc & Hx & Hs & He); exact (FR a Ha Hc Hx Hs He)).
    assert (HFA : CSP <= FA) by (rewrite ECSP; lia).
    assert (HFK : exists cls k, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cls) NF k) LB /\ IA_NFR <= k).
    { exists 0, (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 0). rewrite ENF. split; [exact INF|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize, IA_NFR. cbn. lia. }
    assert (HIb : exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= I0
                  /\ I0 + NI <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b)
      by (exists (HB pI AI0 kI); split; [exact INI | cbn; lia]).
    assert (HSb : exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= S
                  /\ S + 7176 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b)
      by (exists (HB pS AS kS); split; [exact INS | cbn; lia]).
    destruct (ZcUwLmA.lmemA_agreeZA v CI LB M m' lo C HF' HFA ALO LOC HFK HZb HIb HPb HSb ACI_INF)
      as (AZ' & AI' & AP' & AF' & AN' & AS1 & AS2 & AT1 & AT2 & AT3 & AH & AC1 & AC2).
    assert (ASx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_uwLmA.agree_onA M m' (S + 168) 6992)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_uwLmA.agree_on_subA; [exact AS2 | lia | lia]).
    assert (Csc : isl_scalars s6a_segs IA_LENFIX IA_DISTFIX m' S (ISP ZP W) (iset_head s' (ca_hd v))).
    { pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc. rewrite EWB in Msc.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_uwLmA.isl_win_updA M m' S ZP 0 W (iset_head s (ca_hd v)) ws' wh' wn'
                    Msc AS1 AS2 ltac:(lia) ltac:(lia) C56 C60 C64 C68 C72) as R.
      unfold isl_scalars in *. rewrite Eisl. exact R. }
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_uwLmA.lmemA_coreA v W N lo (mkW s c r) (mkW s' c r) M m' C HM Hput
              eq_refl eq_refl Elens Ework Ecodes AZ' AI' AP' AF' AN' ASx
              AT1 AT2 AT3 AH AC1 AC2 Hstk Hinv Hrt Hst LOC Csc Cwin).
      + eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_uwhookA.shz0_blkU AI _ _ _ _ _ _ _ _ S 7176 HA (INL _ INS));
          [lia | lia | Z.to_euclidean_division_equations; lia | reflexivity | lia].
      + exact ZSHm.
      + intros Hn. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_uwhookA.shz_blkU AI _ _ _ _ _ _ _ _ I0 NI HA (INL _ INI));
          [lia | lia | lia].
      + exact PSHm.
      + exact Shw.
      + exact Awi.
      + intros Hn. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_uwhookA.asan_win_blkU AI _ _ _ _ _ _ _ _ I0 NI HA (INL _ INI));
          [lia | lia | lia].
      + exact PAWm.
      + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA (INL _ INS))
          as (_ & _ & _ & _ & _ & WR & _).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA (INL _ INS))
          as (B1 & _).
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr] in B1.
        eapply A_uwGDA.mapped_of_wrA; [exact WR | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B1; lia | lia | lia].
      + exact MW.
  Qed.
End HookZ.
End FXG.
