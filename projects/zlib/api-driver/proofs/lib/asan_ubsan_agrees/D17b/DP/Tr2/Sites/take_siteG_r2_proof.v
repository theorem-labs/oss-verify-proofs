(*                          for        (                          ,              's assignment       ): PROOF of the site
                                 (author          , md5 31330152), generic in the representation as stated (librep / hp free,
   the two laws LR_FRAME / LR_VM the statement's own first premises;                the Section-law form). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.take_siteG_r2_proof (   ).
   Route: the 11-15 w2 D17b/DP/Sp/A_takeGO.v take_siteG (l.115-246), the same steps, over the r2 homes of its library
   (     ): Tr2/Sp/P_take (P_dsl_take_spec, take_w, take_vmc, take_ptrP;            ), Tr2/Sp/PA_a26 (take_sim, takeD_prstep,
   takeD_bytes;           6acbbdb1), Tr2/Sp/PA_lib (u8_pre_ofA, implMD_run), Tr2/Sp/PA_minv (warm, the *_frame_arm transports,
   pconsts_transport with the r2 two-part band), Tr2/Sp/PA_fr_lib (scratch_ok_frame), Tr2/Sp/PA_model (prstep_mf, prstep_dinv),
   Tr2/Sp/P_stage (bytes_at_skipnP / firstnP), Tr2/Sp/P_u16_u64 (u16_bounds), ArmD/A26D (takeD, dsl_take_run).
   r2 changes in the text: V at SPF + 520 (P_V_OFF; 11-15: 536), the footprint bound SPF + P_SAVES_OFF = SPF + 1224 (11-15:
   1240), the r2 out-word bands of take_outO (four: scratch, the hn word, the line band, the locals), the 7-name pactx_ok
   (           C1), pconsts_transport's two disjointness goals (   ). fr_side is the 11-15 file's local tactic (l.61). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP RDriver_ctx.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag P_u16_u64 PA_fr_lib PA_lib PA_minv PA_model PA_mut P_take P_stage PA_a26.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec ArmKitP DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import take_siteG_r2.   (* LAST: the statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the side goals of PA_minv's transport lemmas (11-15 A_takeGO.v l.61) *)
Local Ltac fr_side WA HP SI CE MU WM := try first [exact WA| exact HP| exact SI| exact CE| exact MU| exact WM].

Section TakeSiteProof.
  Context {rc : runConstT}.

  Lemma take_siteG_r2_proof : forall (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
    take_siteG_r2_stmt librep hp.
  Proof.
    intros librep hp LR_FRAME LR_VM.
    intros F sp OA cap d st m c frame junk FR fc x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK MI DI FRM FSZ SP8 SPLO CAPR OC OUT.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    destruct OUT as [OA8 OAB].
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_HN_OFF, P_LOCALS_OFF, P_SAVES_OFF, P_TAKE_STACK, P_BAND_OFF, P_PRIME_OFF, P_S_OFF in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof PRE as (_ & _ & _ & _ & PL & PCFEc & FEPL & _ & _).
    pose proof (wf_pc c WFC) as Rpc. unfold zu64 in Rpc.
    assert (ZPL : zlength (d_prog d) = mv_prog_len c) by (rewrite <- PL, to_bytes_length; reflexivity).
    assert (PLEN : mv_prog c + mv_prog_len c <= ATOP) by (rewrite E1, <- ZPL; exact PTOP).
    assert (PCFE : d_pc d <= d_fe d) by (pose proof PCFEc as X; rewrite E3, E5 in X; exact X).
    pose proof (N2Z.is_nonneg cap) as CAP0.
    unfold wz in *.
    set (P := to_bytes (d_prog d)) in *.
    set (capz := Z.of_N cap) in *.
    (* ---- the model: dsl_take as one state function ---- *)
    eapply (implMD_run (DslPrimD.dsl_take (St:=PState) (ptr:=bptr) (T:=DslZlib.zt) (H:=DslZlib.zobj) DslZlib.Lz cap) (takeD cap));
      [intros st0; apply dsl_take_run|].
    pose proof (take_sim hp (ac_pay F) (ac_cfg F) cap d c REL WF CAPR) as (SB & SR & SW & SK).
    fold capz in SB, SR. fold P in SB, SR. unfold take_src in SB, SR. cbn [fst snd] in SB, SR.
    pose proof (takeD_prstep cap d) as PS.
    pose proof (takeD_bytes cap d (vw_prog _ WF)) as FBI.
    rewrite (surjective_pairing (takeD cap d)).
    set (lit := fst (takeD cap d)) in *. set (d' := snd (takeD cap d)) in *.
    assert (MF : mf 0 d d') by (apply prstep_mf; [exact PS| exact PCFE]).
    assert (DI' : dinv d') by (eapply prstep_dinv; [exact PS| exact PCFE| exact DI]).
    pose proof (take_w_range c P capz CAP0 PCFEc) as (TW0 & TW1 & TW2).
    pose proof (u16_bounds (mv_frame_end c) P (mv_pc c) PCFEc) as [U16R PC1R].
    change (snd (u16_fun (mv_frame_end c) P (mv_pc c))) with (u16_pc c P) in PC1R.
    assert (LENn : zlength lit = take_w c P capz).
    { pose proof (f_equal (@length _) SB) as SL. rewrite to_bytes_length, length_firstn, length_skipn in SL.
      unfold zlength. cbv delta [DslBytes.byte] in SL |- *. clear - SL TW0 TW1 FEPL PL PC1R Rpc. lia. }
    pose proof SK as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    (* ---- the machine: dsl_take ---- *)
    destruct (stk_split _ _ _ sp _ ST ltac:(clear - SPLO FSZ; lia)) as [STlo SThi].
    eapply evt_cut.
    { eapply (P_dsl_take_spec sp (ac_sp F + 520) OA c P capz (ac_lo F) junk m FR fc);
        [ exact V | rewrite E1; unfold u8ro; exact PAY | exact MEMI | exact PRE | clear - CAP0 CAPR; lia
        | exact OC | exact OA8 | unfold VSIZE; clear - OAB; lia | clear - OAB FSZ; lia
        | right; clear - PLEN CE ALO OAB; lia
        | exact STlo | clear - SPLO; lia | exact SP8 | clear - FSZ; lia | clear - PLEN CE; lia ]. }
    cbv beta. intros ms' PO. unfold P_dsl_take_post in PO.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & m' & -> & MU & WM & MI' & V' & PB' & ST' & OC').
    apply evt_done.
    (* ---- what the footprint leaves ---- *)
    assert (FRM2 : rw_cells psegs m' sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. cbn [disjoint_from]. clear - FSZ OAB. repeat split; try exact I; lia. }
    assert (WA : warm [(ac_sp F + 520 + 16, ac_sp F + 520 + 24); (OA, OA + 8); (sp - 32, sp)] (ac_lo F) (ac_sp F + 1224) []).
    { apply warm_cons_stk; [clear - ALO; lia| clear; lia|]. apply warm_cons_stk; [clear - ALO OAB; lia| clear - OAB; lia|].
      apply warm_cons_stk; [clear - SPLO; lia| clear - FSZ; lia|]. apply warm_nil. }
    assert (SI : scr_ivs LA []) by (intros iv []).
    pose proof (lb_not_tail st (ac_lb F) LA LBL m (ac_buf F) HP INB) as BNT.
    assert (INBL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (BAND' : PCONSTS_any F m').
    { eapply pconsts_transport; [exact BAND| exact MU| exact WM| |]; unfold P_BAND_OFF, P_PRIME_OFF; cbn [disjoint_from];
        clear - OAB SPLO FSZ; repeat split; try exact I; lia. }
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m' (ac_lo F) sp frame ST' FRM2 ltac:(clear - SPLO; lia)) as STF. rewrite FSZ in STF. exact STF. }
    assert (SO' : stdout_file m' (ps_so st)).
    { eapply RDriver_ctx.stdout_file_munch; [exact MU| exact WM| | exact SO]. intros a Ha. unfold RDriver_ctx.stdout_addr in Ha. cbn [outside].
      clear - Ha CE AL AH ALO SPLO FSZ OAB. repeat split; try exact I; lia. }
    assert (SCR' : scratch_ok m' d' LA).
    { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact KT| exact HP| | exact MU| exact WM|].
      - intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb.
      - constructor; [left; cbn; clear - CE ALO; lia|]. constructor; [left; cbn; clear - CE ALO OAB; lia|].
        constructor; [left; cbn; clear - CE SPLO; lia| constructor]. }
    (* ---- the relation at m': PA_minv.minvc_close_arm's lines at the bound SPF + 1224 ---- *)
    assert (MC' : MemInvPc librep hp F d' st m' (take_vmc c P capz)).
    { exists LA, LBL, errv.
      split; [exact V'|]. split; [exact SR|]. split; [exact SW|]. split; [exact BAND'|].
      split. { rewrite KA. change (mv_arena (take_vmc c P capz)) with (mv_arena c).
               eapply arena_chain_frame_arm; fr_side WA HP SI CE MU WM; [intros b Hb; exact Hb| exact CH]. }
      split; [exact SCR'|].
      split. { eapply RHEAP_frame_arm; fr_side WA HP SI CE MU WM. }
      split. { change (pws (take_vmc c P capz)) with (pws c).
               apply (LR_VM m' d d' (pws c) LA LBL); [| exact KH| exact KT| exact KB| exact KA].
               eapply librep_frame_arm; fr_side WA HP SI CE MU WM; first [exact LR_FRAME| exact LR| (eapply arena_chain_blocks_of; exact CH)]. }
      split. { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d) by (eapply aef_cells_frame_arm; fr_side WA HP SI CE MU WM; exact AEF).
               unfold aef_cells in AEF' |- *. rewrite KC, KS, KN. exact AEF'. }
      split; [exact SO'|].
      split. { rewrite KP. eapply bytes_at_blk_frame_arm; fr_side WA HP SI CE MU WM;
                 first [exact INBL| exact BNT| exact PAY| (unfold zlength in *; rewrite ?to_bytes_length; clear - IB1 IB2 IB3; lia)]. }
      split. { rewrite KC. eapply bytes_at_blk_frame_arm; fr_side WA HP SI CE MU WM;
                 first [exact INBL| exact BNT| exact CFG| (unfold zlength in *; rewrite ?to_bytes_length; clear - IB1 IB2 IB3; lia)]. }
      rewrite KP, KC.
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split. { eapply errno_frame_arm; fr_side WA HP SI CE MU WM. exact ERR. }
      split. { eapply stdout_ptr_cells_frame_arm; fr_side WA HP SI CE MU WM. exact UP. }
      split. { eapply prelro_cells0_frame_arm; fr_side WA HP SI CE MU WM. exact UR. }
      split; [exact MI'|]. split; [exact STF'|].
      eapply rauxv_ok_frame_arm; fr_side WA HP SI CE MU WM; [clear - AAB; lia| exact AUX]. }
    (* ---- a non-empty slice: inside the payload, the model's bytes ---- *)
    assert (SLICE : 0 < zlength lit ->
              ac_pay F <= take_ptrP c P /\ take_ptrP c P + zlength lit <= ac_pay F + zlength (d_prog d)
              /\ bytes_at psegs m' (take_ptrP c P) (to_bytes lit)).
    { intros POS. rewrite LENn in POS |- *.
      assert (TWE0 : mv_frame_end c <= u16_pc c P -> take_w c P capz = 0)
        by (intros GE; unfold take_w; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      destruct (Z_lt_ge_dec (u16_pc c P) (mv_frame_end c)) as [LT|GE];
        [| rewrite (TWE0 ltac:(clear - GE; lia)) in POS; clear - POS; lia].
      assert (TPE : take_ptrP c P = mv_prog c + u16_pc c P)
        by (unfold take_ptrP; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
      rewrite TPE, E1.
      split; [clear - PC1R Rpc; lia|]. split; [rewrite ZPL; clear - TW1 FEPL; lia|].
      rewrite SB.
      unfold u8ro in PB'.
      pose proof (bytes_at_skipnP m' (mv_prog c) P (Z.to_nat (u16_pc c P)) PB') as SK1.
      replace (Z.of_nat (Nat.min (Z.to_nat (u16_pc c P)) (length P))) with (u16_pc c P) in SK1
        by (clear - PC1R Rpc FEPL PL; lia).
      rewrite E1 in SK1. apply bytes_at_firstnP. exact SK1. }
    (* ---- the post ---- *)
    unfold takeG_post. cbv beta iota.
    exists y1, y11, y12, y13, y14, m', (take_ptrP c P).
    split; [reflexivity|]. split; [reflexivity|]. split; [exact MC'|].
    split; [exact SK|]. split; [exact MF|]. split; [exact DI'|].
    split; [rewrite LENn; exact TW2|]. split; [exact FBI|].
    split; [rewrite LENn; exact OC'|]. split; [exact SLICE|]. split; [exact FRM2|].
    split; [exact MU|]. split; [exact WM|].
    intros a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by (clear - Ha; lia).
    unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF in HC. cbv beta in HC. cbn [outside].
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[HC NU]]].
    - clear - H1 H2 FSZ. repeat split; try exact I; lia.
    - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (B1 & _ & _ & B4 & _).
      clear - Hr B1 B4 CE ALO SPLO OAB. repeat split; try exact I; lia.
    - clear - HC AL CE ALO SPLO OAB. repeat split; try exact I; lia.
  Qed.
End TakeSiteProof.
