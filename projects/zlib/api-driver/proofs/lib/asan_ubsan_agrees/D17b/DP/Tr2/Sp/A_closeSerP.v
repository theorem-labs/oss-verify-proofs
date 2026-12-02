(*                          (                      , the helpers; api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/A_closeSerP.v =
   the 11-15 D17b/DP/Sp/A_closeSerP.v (      source text, md5         ) RETARGETED to the r2 vocabulary (RULING      same module
   and lemma names, same statements over the r2 names), for the K_INF (         ) and K_DEF (         ) glue. Edits, as in
              's Tr2/Sp/A_closeXSP port: imports D17b.DP.Sp.PSpFrame -> D17b.DP.Tr2.PSpFrame, D17b.DslSpec.ArmStmtP ->
   D17b.DP.Tr2.ArmStmtP, PA_fr_lib / PA_lib / PA_minv / PA_minvR -> their D17b.DP.Tr2.Sp twins; DP.RMalloc_ifaceP -> RMalloc_ifaceP;
   the two destructs of pactx_ok take the 7th conjunct (           C1); [minvc_close_serP]'s band step follows the r2 PCONSTS
   (two exists af rp; band A [SPF+80, SPF+264) and the prime [SPF+272, SPF+280), both at / above sp and below S at SPF + 280).
   r2 dsl.c keeps the static ser_win (AddrP.d_ser_win, 32768 bytes, inside [PLIB_W_LO, PLIB_W_HI)). *)
(*         (Part D,           ; the PLAIN twin of                   , ported name for name): closing [MemInvPc] after dsl_serialize on a library kind (K_INF / K_DEF). The serializer writes
   below the caller's sp, S's 20 bytes (the caller's struct at sp + P_S_OFF, ABOVE sp) and dsl.c's static ser_win (the image).
   None of PA_minvR's armX or minvc_reframe's wbelow allows the last two, so this is PA_minvR's close over the
   exclusion [serXP]. Only the three "rides through" lemmas change (pr_img / pr_blk / pr_stk); every image cell the relation
   names is apart from ser_win by its table address. *)
(* unit-d            (G2 ORIG_S, the close family): Orig/ edition r1 of the mover's twin (        ), two edits by hand:
     - [minvc_close_serP] takes [PCONSTS_any F m] (the constant band AT m, as the other opened conjuncts) as ONE more
       premise, LAST, and carries it to m' itself: the band [SPF+96, SPF+288) is at / above sp and apart from S's 20 bytes
       at SPF + P_S_OFF = SPF + 296, so [pr_stk_serP] rides it through;
     - [vat_serP]: the bound is V's end by name, sp + P_V_OFF + 648 (the twin kept the patched frame's 1144; the Orig/
       PSpFrame has V at SPF + 536, ending at SPF + 1184). NOT COMPILED. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_minvR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** what dsl_serialize may write among the caller-visible addresses: the stack below the caller's sp, S's 20 bytes, ser_win *)
Definition serXP (lo sp : Z) (a : Z) : Prop :=
  (lo <= a < sp) \/ (sp + P_S_OFF <= a < sp + P_S_OFF + 20) \/ (AddrP.d_ser_win <= a < AddrP.d_ser_win + 32768).

(** a big CB cell's size as a Z literal (lia's zify does not take [Z.of_nat] of a large nat literal) *)
Ltac csz H v := match type of H with context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with v in H end.

Section CloseSerP.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.

  Section TransportsSerP.
    Variables (lo sp : Z) (st : PState) (LB LA LBL : list block) (m m' : mem).
    Let L := LB ++ LA ++ LBL.
    Hypothesis HP : RHEAP st L m.
    Hypothesis CE : ATOP <= lo.
    Hypothesis LOSP : lo <= sp.
    Hypothesis PR : rpres L sp (serXP lo sp) m m'.

    (** image data outside the allocator statics and ser_win rides through *)
    Lemma pr_img_serP : forall a, AddrP.img_lo <= a < AddrP.img_hi -> AddrP.seg2_lo <= a -> ~ ralloc_static a ->
      ~ (AddrP.d_ser_win <= a < AddrP.d_ser_win + 32768) ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof using HP CE LOSP PR.
      intros a Ha H35 NS NW. pose proof ATOP_lo as AL. apply PR; [Lia.lia| right; left; split; [Lia.lia| exact NS]|].
      intros [X|[X|X]]; [Lia.lia| unfold P_S_OFF in X; Lia.lia| exact (NW X)].
    Qed.

    (** a block of L rides through *)
    Lemma pr_blk_serP : forall b a, In b L -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof using HP CE LOSP PR.
      intros b a Hb Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact Hb| exact Ha]|].
      intros [X|[X|X]]; [Lia.lia| unfold P_S_OFF in X; Lia.lia| Lia.lia].
    Qed.

    (** the stack at / above sp outside S's 20 bytes rides through *)
    Lemma pr_stk_serP : forall a, sp <= a < 2^64 -> ~ (sp + P_S_OFF <= a < sp + P_S_OFF + 20) ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof using HP CE LOSP PR.
      intros a Ha NS. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. apply PR; [Lia.lia| left; Lia.lia|].
      intros [X|[X|X]]; [Lia.lia| exact (NS X)| Lia.lia].
    Qed.

    Lemma arena_chain_serP : forall head ar LA', arena_chain psegs m head ar LA' -> (forall b, In b LA' -> In b LA) ->
      arena_chain psegs m' head ar LA'.
    Proof using HP CE LOSP PR.
      intros head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH SUB; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_agree'; [exact CELLS|]. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pr_blk_serP (b', A, sz)); [unfold L; apply in_or_app; right; apply in_or_app; left; apply SUB; left; reflexivity| cbn; Lia.lia].
      - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma librep_serP : forall d ps, librep m d ps LA LBL -> arena_blocks_of d LA -> librep m' d ps LA LBL.
    Proof using HP CE LOSP PR LR_FRAME_S.
      intros d ps LR ABO. pose proof ATOP_lo as AL. apply (LR_FRAME_S m m' d ps LA LBL LR); [| exact ABO]. intros a Ha.
      destruct Ha as [Ha|[Ha|Ha]].
      - destruct Ha as (b & Hb & Hr). apply (pr_blk_serP b); [unfold L; apply in_or_app; right; apply in_or_app; right; exact Hb| exact Hr].
      - destruct Ha as (b & Hb & Hr). apply (pr_blk_serP b); [unfold L; apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb| exact Hr].
      - unfold PDSL_STATICS in Ha. apply pr_img_serP; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
    Qed.

    Lemma scratch_ok_serP : forall d, scratch_ok m d LA -> scratch_ok m' d LA.
    Proof using HP CE LOSP PR.
      intros d (F1 & F2 & F3 & F4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & C0 & C1 & C2 & C3).
      assert (INL : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b L)
        by (intros b Hb; unfold L; apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; exact Hb).
      split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      split. { eapply rw_cells_agree'; [exact C0|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PDSL_STATICS in Ha.
               apply pr_img_serP; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia. }
      split. { eapply rw_cells_agree'; [exact C1|]. intros a Ha. csz Ha 8192.
               apply (pr_blk_serP (p1, A1, 8208)); [apply INL; right; right; right; left; reflexivity| cbn; Lia.lia]. }
      split. { eapply rw_cells_agree'; [exact C2|]. intros a Ha. csz Ha 16384.
               apply (pr_blk_serP (p2, A2, 16400)); [apply INL; right; right; left; reflexivity| cbn; Lia.lia]. }
      eapply rw_cells_agree'; [exact C3|]. intros a Ha. csz Ha 32768.
      apply (pr_blk_serP (p3, A3, 32784)); [apply INL; right; left; reflexivity| cbn; Lia.lia].
    Qed.

    Lemma aef_cells_serP : forall d : DS, aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
    Proof using HP CE LOSP PR.
      intros d (E1 & E2 & E3 & (rest & ER & E4)).
      assert (IMG : forall a, PAEF_EXT <= a < PAEF_BLOCK + 24 -> m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
        by (intros a Ha; unfold PAEF_EXT, PAEF_BLOCK in Ha; apply pr_img_serP; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia).
      split; [eapply rw_cells_agree'; [exact E1|]; cbn [cells_size csize Nat.add]; intros a Ha; apply IMG; unfold PAEF_EXT, PAEF_BLOCK in *; Lia.lia|].
      split; [eapply rw_cells_agree'; [exact E2|]; cbn [cells_size csize Nat.add]; intros a Ha; apply IMG; unfold PAEF_EXT, PAEF_BLOCK in *; Lia.lia|].
      split; [eapply rw_cells_agree'; [exact E3|]; cbn [cells_size csize Nat.add]; intros a Ha; apply IMG; unfold PAEF_EXT, PAEF_BLOCK in *; Lia.lia|].
      exists rest. split; [exact ER|].
      eapply rw_cells_agree'; [exact E4|]. intros a Ha. csz Ha 4096. apply IMG. unfold PAEF_EXT, PAEF_BLOCK in *. Lia.lia.
    Qed.

    Lemma vat_serP : forall c, VAT psegs m (sp + P_V_OFF) c -> sp + P_V_OFF + 648 <= 2^64 -> VAT psegs m' (sp + P_V_OFF) c.
    Proof using HP CE LOSP PR.
      intros c V SPB. unfold P_V_OFF in SPB. unfold VAT in *. eapply rw_cells_agree'; [exact V|]. rewrite vcells_size. intros a Ha. unfold P_V_OFF, VSIZE in Ha.
      apply pr_stk_serP; unfold P_S_OFF; Lia.lia.
    Qed.

    Lemma stdout_ptr_cells_serP : stdout_ptr_cells m -> stdout_ptr_cells m'.
    Proof using HP CE LOSP PR.
      intros [U1 U2]. split.
      - eapply rw_cells_agree'; [exact U1|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PGOT_STDOUT in Ha.
        apply pr_img_serP; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply rw_cells_agree'; [exact U2|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PSTDOUT_CONST in Ha.
        apply pr_img_serP; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
    Qed.

    Lemma prelro_cells0_serP : prelro_cells0 m -> prelro_cells0 m'.
    Proof using HP CE LOSP PR.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *.
      destruct (pr_img_serP a ltac:(Lia.lia) ltac:(Lia.lia) ltac:(unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia) ltac:(Lia.lia))
        as [E _].
      unfold wa in E. unfold wz in UR |- *. rewrite E. apply UR. exact Ha.
    Qed.

    Lemma bytes_at_blk_serP : forall b A bs, In b L -> blk_addr b <= A -> A + Z.of_nat (length bs) <= blk_addr b + blk_size b ->
      bytes_at psegs m A bs -> bytes_at psegs m' A bs.
    Proof using HP CE LOSP PR.
      intros b A bs Hb LOb HIb BA. eapply bytes_at_agree'; [exact BA|]. intros a Ha. apply (pr_blk_serP b); [exact Hb| Lia.lia].
    Qed.

    Lemma stdout_file_serP : forall so, stdout_file m so -> stdout_file m' so.
    Proof using HP CE LOSP PR.
      intros so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply rw_cells_agree'; [exact F1|]. intros a Ha. pose proof (rw_cells_bound _ _ _ _ F1) as B. unfold file_cells in Ha, B. cbn in Ha, B.
        apply pr_img_serP; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply rw_cells_agree'; [exact F3|]. intros a Ha. cbn in Ha.
        apply pr_img_serP; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
    Qed.
  End TransportsSerP.

  (** THE CLOSE: the relation at m (opened, as MemInvPc's conjuncts) and dsl_serialize's post at m' *)
  Lemma minvc_close_serP : forall F (d : DS) st m m' (c : vmc) LA LBL errv errv',
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    librep m d (pws c) LA LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    pactx_ok F ->
    (* the serializer *)
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (serXP (ac_lo F) (ac_sp F)) m m' ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    RHEAP st (ac_lb F ++ LA ++ LBL) m' -> rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' (ac_ab F) ->
    PCONSTS_any F m ->   (* Orig/ r1: the constant band AT m, LAST; carried to m' below *)
    MemInvPc librep hp F d st m' c.
  Proof.
    intros F d st m m' c LA LBL errv errv' V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AOK PR MI' ST' HP' ERR' AUX' BAND.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (INBL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (LOSP : ac_lo F <= ac_sp F) by Lia.lia.
    (* Orig/ r1: the constant band rides through (at / above sp, below S); r2: band A and the prime *)
    assert (BAND' : PCONSTS_any F m').
    { destruct BAND as (af & rp & BD1 & BD2). exists af, rp. unfold PCONSTS. split.
      - eapply rw_cells_agree'; [exact BD1|]. rewrite const_cells_size. change (Z.of_nat 184) with 184. intros a Ha.
        apply (pr_stk_serP (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); unfold P_S_OFF, P_BAND_OFF in *; Lia.lia.
      - eapply rw_cells_agree'; [exact BD2|]. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pr_stk_serP (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); unfold P_S_OFF, P_PRIME_OFF in *; Lia.lia. }
    exists LA, LBL, errv'.
    split; [eapply (vat_serP (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); [exact V| unfold P_V_OFF; Lia.lia]|].
    split; [exact REL|]. split; [exact WF|]. split; [exact BAND'|].
    split; [eapply (arena_chain_serP (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); [exact CH| intros b Hb; exact Hb]|].
    split; [eapply (scratch_ok_serP (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact SCR|].
    split; [exact HP'|].
    split; [eapply (librep_serP (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); [exact LR| eapply arena_chain_blocks_of; exact CH]|].
    split; [eapply (aef_cells_serP (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact AEF|].
    split; [eapply (stdout_file_serP (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact SO|].
    split. { eapply (bytes_at_blk_serP (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR (ac_buf F));
               [exact INBL| unfold zlength in *; Lia.lia| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact PAY]. }
    split. { eapply (bytes_at_blk_serP (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR (ac_buf F));
               [exact INBL| exact IB1| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact CFG]. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|].
    split; [eapply (stdout_ptr_cells_serP (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact UP|].
    split; [eapply (prelro_cells0_serP (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact UR|].
    split; [exact MI'|]. split; [exact ST'|]. exact AUX'.
  Qed.

  (** [presP F (winVSP F)] from the serializer's client preservation (ser_win lies in plib_w's dsl.c statics) *)
  Lemma presP_ser_close : forall F st LA LBL m m',
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (serXP (ac_lo F) (ac_sp F)) m m' ->
    presP F (winVSP F) m m'.
  Proof.
    intros F st LA LBL m m' HP AOK PR a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    unfold pclient, winVSP, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply PR; [exact Ha| left; Lia.lia|]. intros [X|[X|X]]; [Lia.lia| apply H2; right; exact X| Lia.lia].
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply PR; [exact Ha| right; right; exists b; split; [exact HbL| exact Hr]|]. intros [X|[X|X]]; [Lia.lia| unfold P_S_OFF in X; Lia.lia| Lia.lia].
    - apply PR; [exact Ha| right; left; split; [Lia.lia| intros R; apply NU; right; left; exact R]|].
      intros [X|[X|X]]; [Lia.lia| unfold P_S_OFF in X; Lia.lia| apply NU; left; Lia.lia].
  Qed.
End CloseSerP.
