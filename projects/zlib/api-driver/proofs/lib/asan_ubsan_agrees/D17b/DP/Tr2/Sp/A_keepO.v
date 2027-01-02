(*                        for        (                             , sites/keep_siteO_stmt_r2.TAKEN;     path
   D17b/DP/Tr2/Sp/A_keepO.v): the 11-15 w2 D17b/DP/Sp/A_keepO.v retargeted to the r2 PLAIN vocabulary. Same lemma names and
   the same Section hypotheses (A_keepO.v:202-229). keep_siteO now proves the published site statement
                                      (         ,         ; = 11-15 A_keepO_stmt.keep_siteO_stmt on the r2 vocabulary).
   Changes, and only these:
   - imports -> Tr2/PSpFrame, Tr2/ArmStmtP (lr_file_stmt is there), Tr2/Sp/{P_aflag, P_u16_u64, P_vnote, P_hclear, P_mut_lib,
     PA_fr_lib, PA_lib, PA_minv, PA_model, PA_sites, PA_zsite (      ), PA_note, PA_mut (            for       ), PA_hput,
     PA_hputC (            for       )}; keep's machine walk H_keepP is the w2 text UNCHANGED (D17b/DP/Sp/H_keepP, it builds
     over the r2 image); zgrant / zgrow_c from the sites zinl_mallocO_r2 / zinl_grantO_r2, P_ZALLOC_STACK from dsl_zalloc_spec_r2;
     the unbuilt and unused U2Kit, ZtRepLawsP, PA_supd, P_zalloc, A_keepO_stmt, D17b/DslSpec/LibRepP are not imported;
   - V at SPF + 520 (11-15 536), the locals at SPF + 1168 (11-15 1184);
   - pactx_ok has 7 conjuncts (           C1): the destructs name the 7th PKC;
   -       's Tr2 pconsts_transport takes two disjointness facts (   ), and PCONSTS_any has two witnesses and two cell groups
     (band A at SPF + P_BAND_OFF, the prime at SPF + P_PRIME_OFF; 11-15: three witnesses, one band). *)
(*                    (OWED_KEEP_O;             's placement       ): THE PROOF OF THE PLAIN KEEP SITE ON THE ORIGINAL
   IMAGE, A_keepO_stmt.keep_siteO_stmt (        ): keep(&V, kind, p, n) called from an inlined arm at sp = SPF.
   It is        's patched DP/Sp/PA_keepS.keep_siteP (the call from dsl_step's frame at SPF - 304) PORTED: the call sp is
   ac_sp F with NO frame (so the stack facts need no release), V at ac_sp F + 536, the original invariant's band
   PCONSTS_any opened and carried, the post keepO_post (no frame clause). The site texts it stands on: keep's machine
   H_keepP (keep_enterP / keep_copyP / keep_nullP; generic in the call sp), PA_zsite (zalloc_siteP, minvc_close_growP),
   PA_hputC.hput_siteCP at sp = ac_sp F, frame [] (my Orig/ edition          over my PA_hput edition         , both for
   their owners' YES). The image-free helpers of        's PA_keepC (KeepBP: fresh_apartP, pieces_belowP, blk_below_loP,
   in_block_*, arena_chain_hdrP, presP_heap_write; and keep_copy_eqP / keep_copy_lengthP / lengthN_keepP) are restated
   here word for word: PA_keepC has no product at the original (it Requires the call-form P_a10_head / P_infpush_head). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.   (* edition 2 (      ,     's     leak scan): the
   unused 11-15 Requires ZRepP / ZRepLawsP / ZtRepP dropped; nothing from them was named *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D A12D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_mallocO_r2 zinl_grantO_r2 dsl_zalloc_spec_r2.   (* r2: zgrant, zgrow_c, P_ZALLOC_STACK *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag P_u16_u64 P_vnote P_hclear P_mut_lib PA_fr_lib PA_lib PA_minv PA_model PA_sites PA_zsite PA_note PA_mut PA_hput.   (* r2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import H_keepP.   (* the w2 text, unchanged, over the r2 image *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_hputC.   (* r2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import keep_siteO_stmt_r2.   (* r2: the statement keep_siteO_stmt_r2_stmt, keepO_post, P_KEEP_A *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlenP := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(* ===================================================================== *)
(** ** pure facts (       's PA_keepC, word for word)                     *)
(* ===================================================================== *)
Lemma keep_copy_eqP : forall (bs : list Z), Forall (fun b => 0 <= b < 256) bs ->
  map byte_of (ltakeN DslZlib.KEEP_MAX bs) ++ repeatN 0 0 = firstn (Z.to_nat (keep_nP (zlength bs))) bs.
Proof.
  intros bs FB. rewrite repeatN_repeat. cbn [N.to_nat repeat]. rewrite app_nil_r.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.map_byte_of_id by (apply bytes_ok_ltakeN; exact FB).
  rewrite ltakeN_firstn. unfold keep_nP, KEEP_MAXZP, zlength. change (N.to_nat DslZlib.KEEP_MAX) with (Z.to_nat 8192).
  destruct (Z_le_dec (Z.of_nat (length bs)) 8192) as [LE|GT].
  - rewrite Z.min_l by Lia.lia. rewrite Nat2Z.id. rewrite !firstn_all2 by Lia.lia. reflexivity.
  - rewrite Z.min_r by Lia.lia. reflexivity.
Qed.

Lemma keep_copy_lengthP : forall (bs : list Z), length (firstn (Z.to_nat (keep_nP (zlength bs))) bs) = Z.to_nat (keep_nP (zlength bs)).
Proof. intros bs. rewrite length_firstn. unfold keep_nP, KEEP_MAXZP, zlength. Lia.lia. Qed.

Lemma lengthN_keepP : forall (bs : list Z), (lengthN (ltakeN DslZlib.KEEP_MAX bs) + 0)%N = Z.to_N (keep_nP (zlength bs)).
Proof.
  intros bs. rewrite N.add_0_r, lengthN_length, ltakeN_firstn, length_firstn. unfold keep_nP, KEEP_MAXZP, zlength.
  change (N.to_nat DslZlib.KEEP_MAX) with (Z.to_nat 8192). Lia.lia.
Qed.

(** r2 (    speed, new, not an 11-15 name): the filed object of a K_RAW / K_ZBUF keep, as hput_siteCP's kind premise reads it;
    replaces the 11-15 per-goal [unfold obj_of_kind; ...; cbn; tauto] *)
Lemma obj_of_kind_casesP : forall (kind : Z) (bs : list Z), (kind = K_RAW \/ kind = K_ZBUF) ->
  (kind = K_RAW /\ DslZlib.obj_of_kind kind bs = ZO_raw bs) \/ (kind = K_ZBUF /\ DslZlib.obj_of_kind kind bs = ZO_zbuf bs).
Proof. intros kind bs [-> | ->]; [left| right]; split; reflexivity. Qed.

Section KeepBO.
  Context {rc : runConstT}.

  (** a fresh block is apart from every block of the list it joined *)
  Lemma fresh_apartP : forall st (LB LA LBL : list block) (b b' : block) m,
    RHEAP st (LB ++ (b :: LA) ++ LBL) m -> In b' (LB ++ LA ++ LBL) ->
    blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
  Proof.
    intros st LB LA LBL b b' m HP Hb'.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (ND' : List.NoDup (map blk_id (b :: (LB ++ LA ++ LBL)))).
    { eapply Permutation_NoDup; [| exact ND]. apply Permutation_map. apply Permutation_sym. apply Permutation_middle. }
    cbn [map] in ND'. inversion ND' as [|x l NI ND'']; subst.
    assert (NE : blk_id b <> blk_id b') by (intros E; apply NI; rewrite E; apply in_map; exact Hb').
    eapply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [apply in_or_app; right; left; reflexivity| | exact NE].
    apply in_app_or in Hb'. destruct Hb' as [H|H]; [apply in_or_app; left; exact H|]. apply in_or_app; right; right; exact H.
  Qed.

  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** the opened relation rides through a stack-only footprint below the frames (keep's prologue), names kept *)
  Lemma pieces_belowP : forall (F : actxP) (d : DS) (st : PState) (m m' : mem) (W : list (Z * Z)) (c : vmc) (LA LBL : list block) (errv : word) (hi : Z),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> rauxv_ok m (ac_ab F) ->
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) hi -> hi <= ac_sp F + P_V_OFF ->
    VAT psegs m' (ac_sp F + P_V_OFF) c /\ arena_chain psegs m' (mv_arena c) (d_arena d) LA /\ scratch_ok m' d LA
    /\ RHEAP st (ac_lb F ++ LA ++ LBL) m' /\ librep m' d (pws c) LA LBL /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d /\ stdout_file m' (ps_so st)
    /\ bytes_at psegs m' (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m' (ac_cfg F) (to_bytes (d_cfg d))
    /\ rw_cells psegs m' RERRNO [C4 errv] /\ stdout_ptr_cells m' /\ prelro_cells0 m' /\ rauxv_ok m' (ac_ab F).
  Proof.
    intros F d st m m' W c LA LBL errv hi AOK V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX MU WM WB0 HHI.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    assert (WB : wbelow W (ac_lo F) (ac_sp F + 1168)) by (eapply wbelow_weaken; [exact WB0| Lia.lia| Lia.lia]).
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    split. { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; unfold VSIZE; eapply wbelow_disjoint; [exact WB0| Lia.lia]]. }
    split. { eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| reflexivity| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. Lia.lia. }
    split. { apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (Q1 & _ & _ & Q4 & _). Lia.lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). Lia.lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by Lia.lia. eapply wbelow_outside; [exact WB| Lia.lia]. }
    split; [eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| Lia.lia]|].
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| Lia.lia]|].
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| zlenP; Lia.lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. Lia.lia. }
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. Lia.lia. }
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; Lia.lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| Lia.lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| Lia.lia]|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. Lia.lia.
  Qed.

  (** keep fix A (option B): an address in one of the entry's blocks lies below the arm stack (so outside V's window) *)
  Lemma blk_below_loP : forall (F : actxP) st (LB : list block) m a, pactx_ok F -> RHEAP st LB m -> in_block LB a -> a < ac_lo F.
  Proof.
    intros F st LB m a AOK HP (b & Hb & R).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (B1 & B2 & B3 & B4 & B5). Lia.lia.
  Qed.

  (** the empty frame (the call sp is ac_sp F itself): P_infO_lib.rw_cells_nil17's text, word for word *)
  Lemma rw_cells_nilK : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
  Proof.
    intros m A HA. split.
    - split; [exact I| apply bytes_at_nil; Lia.lia].
    - split; [Lia.lia| split; [cbn; Lia.lia| intros i Hi; cbn in Hi; Lia.lia]].
  Qed.

  Lemma in_block_subP : forall (L1 L2 : list block) a, (forall b, In b L1 -> In b L2) -> in_block L1 a -> in_block L2 a.
  Proof. intros L1 L2 a S (b & Hb & R). exists b. split; [apply S; exact Hb| exact R]. Qed.
  Lemma in_block_lb_laP : forall (LB LA LBL : list block) a, in_block (LB ++ LA) a -> in_block (LB ++ LA ++ LBL) a.
  Proof.
    intros LB LA LBL a. apply in_block_subP. intros b Hb. apply in_app_or in Hb.
    destruct Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right; apply in_or_app; left; exact Hb].
  Qed.
  Lemma in_block_lb_growP : forall (LB LA : list block) b0 a, in_block (LB ++ LA) a -> in_block (LB ++ b0 :: LA) a.
  Proof.
    intros LB LA b0 a. apply in_block_subP. intros b Hb. apply in_app_or in Hb.
    destruct Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right; right; exact Hb].
  Qed.
  (** the arena chain reads only each block's 16-byte header *)
  Lemma arena_chain_hdrP : forall m m' head ar LA,
    (forall b cs, In b LA -> 16 <= blk_size b -> rw_cells psegs m (blk_addr b) cs -> Z.of_nat (cells_size cs) = 16 -> rw_cells psegs m' (blk_addr b) cs) ->
    arena_chain psegs m head ar LA -> arena_chain psegs m' head ar LA.
  Proof.
    intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
    repeat (split; [first [reflexivity| assumption]|]). exists next. split.
    - apply (K (b, A, t)); [left; reflexivity| cbn; Lia.lia| exact RC| reflexivity].
    - apply IH; [| exact CH']. intros b0 cs Hb. apply K. right. exact Hb.
  Qed.

  Lemma presP_heap_write : forall (F : actxP) st (LB L2 : list block) (b : block) m m' (q n : Z),
    pactx_ok F -> RHEAP st (ac_lb F ++ (b :: LB) ++ L2) m ->
    blk_addr b <= q -> q + n <= blk_addr b + blk_size b ->
    munch [(q, q + n)] m m' -> wmono psegs m m' -> presP F (winVP F) m m'.
  Proof.
    intros F st LB L2 b m m' q n AOK HP B1 B2 MU WM a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (INbL : In b (ac_lb F ++ (b :: LB) ++ L2)) by (apply in_or_app; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by Lia.lia. cbn. split; [| exact I].
    unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - clear - H1 Q4 CE ALO B1 B2. Lia.lia.
    - destruct HC as (b' & Hb' & Hr'). pose proof (fresh_apartP st (ac_lb F) LB L2 b b' m HP ltac:(apply in_or_app; left; exact Hb')) as D. clear - D Hr' B1 B2. Lia.lia.
    - clear - HC Q5 B1 B2 Q1 Q3. Lia.lia.
  Qed.
End KeepBO.

Section KeepSO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).
  Hypothesis LR_CLEAR : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
      librep m (hclr i d) (set_nthN i ps 0) LA LBL.
  Hypothesis LR_FILE : lr_file_stmt librep.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis AM_KILL_DEF : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtP librep hp P_DEFLATE_END (zkillD_defP z ds) pv F i d.
  Hypothesis AM_KILL_INF : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtP librep hp P_INFLATE_END (zkillD_infP z st) pv F i d.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis MALLOC : rmalloc_stmt.
  Let pieces_belowO := pieces_belowP librep hp LR_FRAME.

  Theorem keep_siteO : keep_siteO_stmt_r2_stmt librep hp.
  Proof.
    intros F d st m c LA LBL errv kind bs psrc bsrc x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST DI PCFE KO FB BL63 PBS INS BS1 BS2 RA2 FRM0.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_KEEP_A in *. unfold wz in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INS) as (S1 & S2 & S3 & S4 & S5).
    pose proof (bytes_at_bound _ _ _ _ PBS) as PBB. rewrite to_bytes_length in PBB.
    assert (ZL : 0 <= zlength bs) by (unfold zlength; Lia.lia).
    assert (KZ : zu64 kind) by (destruct KO as [-> | ->]; unfold zu64, K_RAW, K_ZBUF; Lia.lia).
    (* ==== keep's prologue: n = 0 straight out | n <> 0 to dsl_zalloc ==== *)
    apply implM_prefix'. change H_keepP.P_KEEP with P_KEEP_A. unfold P_KEEP_A.
    eapply (keep_enterP x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
              FR fc (ac_sp F) (ac_sp F + 520) kind psrc (zlength bs) (ac_lo F) ltac:(unfold zu64; Lia.lia) ltac:(Lia.lia) _ m ST MEMI).
    - (* ======== n = 0: keepD files nothing ======== *)
      intros N0 m1 MU1 WM1 MI1 ST1.
      assert (Ebs : bs = []) by (destruct bs; [reflexivity| exfalso; unfold zlength in N0; cbn in N0; Lia.lia]). subst bs.
      unfold keepD. apply implMD_ret. apply evt_done.
      destruct (pieces_belowO F d st m m1 [(ac_sp F - 48, ac_sp F)] c LA LBL errv (ac_sp F) AOK V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX
                  MU1 WM1 ltac:(unfold wbelow; repeat constructor; cbn; Lia.lia) ltac:(unfold P_V_OFF; Lia.lia))
        as (V1 & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & ERR1 & UP1 & UR1 & AUX1).
      assert (BAND1 : PCONSTS_any F m1)
        by (eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| |]; cbn [disjoint_from]; unfold P_BAND_OFF, P_PRIME_OFF;
            repeat split; try exact I; Lia.lia).
      eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m1, c.
      split; [reflexivity|]. split; [exact FRM0|].
      split. { exists LA, LBL, errv. cbn [snd].
        split; [exact V1|]. split; [exact REL|]. split; [exact WF|]. split; [exact BAND1|]. split; [exact CH1|]. split; [exact SCR1|]. split; [exact HP1|]. split; [exact LR1|].
        split; [exact AEF1|]. split; [exact SO1|]. split; [exact PAY1|]. split; [exact CFG1|].
        split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
        split; [exact ERR1|]. split; [exact UP1|]. split; [exact UR1|]. split; [exact MI1|]. split; [exact ST1| exact AUX1]. }
      split. { eapply (presP_arm F st LA LBL m m1 _ []); [exact HP| exact AOK| exact MU1| exact WM1| | intros iv []].
               apply wpres_cons_stk; [Lia.lia| Lia.lia|]. apply wpres_nil. }
      cbn [snd]. split; [exact DI|]. split; [apply mf_refl; [Lia.lia| exact PCFE]| intros a _ _ W; apply WM1; exact W].
    - (* ======== n <> 0: dsl_dup = guards + dsl_zalloc(n') + the copy ======== *)
      intros Nn m1 MU1 WM1 MI1 ST1 KF1.
      set (n' := keep_nP (zlength bs)) in *.
      pose proof (keep_nP_range (zlength bs) ltac:(clear - ZL Nn; Lia.lia)) as NR. fold n' in NR.
      destruct bs as [|b0 bs0]; [exfalso; apply Nn; reflexivity|]. cbn [keepD]. set (bs := b0 :: bs0) in *. clearbody bs.
      apply evt_done. apply implMD_bind_cps. unfold DslPrimD.dsl_dup. change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. cbv zeta.
      assert (LENF : lengthN (ltakeN DslZlib.KEEP_MAX bs) = Z.to_N n').
      { pose proof (lengthN_keepP bs) as X. rewrite N.add_0_r in X. exact X. }
      rewrite LENF, N.add_0_r. change (65536 <? 0)%N with false. rewrite orb_false_r, orb_diag.
      replace (65536 <? Z.to_N n')%N with false by (symmetry; apply N.ltb_ge; clear - NR; Lia.lia).
      apply implMD_bind_cps.
      destruct (pieces_belowO F d st m m1 [(ac_sp F - 48, ac_sp F)] c LA LBL errv (ac_sp F) AOK V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX
                  MU1 WM1 ltac:(unfold wbelow; repeat constructor; cbn; Lia.lia) ltac:(unfold P_V_OFF; Lia.lia))
        as (V1 & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & ERR1 & UP1 & UR1 & AUX1).
      assert (BAND1 : PCONSTS_any F m1)
        by (eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| |]; cbn [disjoint_from]; unfold P_BAND_OFF, P_PRIME_OFF;
            repeat split; try exact I; Lia.lia).
      assert (PBS1 : bytes_at psegs m1 psrc (to_bytes bs)).
      { eapply bytes_at_transport; [exact PBS| exact MU1|]. rewrite to_bytes_length. cbn. clear - S4 CE ALO BS1 BS2 PBB. zlenP. Lia.lia. }
      assert (PR01 : presP F (winVP F) m m1).
      { eapply (presP_arm F st LA LBL m m1 _ []); [exact HP| exact AOK| exact MU1| exact WM1| | intros iv []]. apply wpres_cons_stk; [Lia.lia| Lia.lia|]. apply wpres_nil. }
      (* ==== dsl_zalloc(V, n') : su's site ==== *)
      eapply implMD_mono.
      { eapply (zalloc_siteP librep hp LR_FRAME MALLOC F d st m1 c LA LBL errv (ac_sp F + -48) n' FR fc);
          first [ exact AOK| exact V1| exact REL| exact WF| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1
                | exact IB1| exact IB2| exact IB3| exact ERR1| exact UP1| exact UR1| exact MI1| exact AUX1| exact FRM0 | idtac ].
        all: try (replace (ac_sp F + -48) with (ac_sp F - 48) by Lia.lia; exact ST1).
        all: try (unfold P_ZALLOC_STACK, RMALLOC_STACK; clear - ALO; Lia.lia).
        all: try (clear - A16; Z.div_mod_to_equations; Lia.lia).
        all: try (clear - NR; Lia.lia).
        all: try (clear - ALO; Lia.lia).
        all: fail "zalloc side". }
      cbv beta. intros [ok d1] st1 ms1 PO.
      destruct PO as (q0 & q1 & q2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & m2 & errv2 & -> & ZC & CASE).
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite (ret_pc_even P_KEEP_RET1) by (unfold P_KEEP_RET1; cbn; Lia.lia).
      pose proof ZC as (MI2 & ST2 & ERR2 & AUX2 & SOE2 & AEF2 & SO2 & PAY2 & CFG2 & UP2 & UR2 & FRK2 & PR12 & ZP2). unfold P_V_OFF in FRK2, ZP2.
      assert (KF2 : keep_frameP x1 x8 x9 x18 x19 x20 (ac_sp F) m2).
      { unfold keep_frameP in *. apply (FRK2 _ _ KF1); [Lia.lia| unfold P_V_OFF; cbn; Lia.lia]. }
      assert (BAND2 : PCONSTS_any F m2).
      { destruct BAND1 as (af & rp & PCA & PCB). exists af, rp. unfold PCONSTS in *.   (* r2: two witnesses, band A + the prime *)
        split.
        - apply (FRK2 _ _ PCA); [unfold P_BAND_OFF; Lia.lia| rewrite const_cells_size; unfold P_BAND_OFF, P_V_OFF; Lia.lia].
        - apply (FRK2 _ _ PCB); [unfold P_PRIME_OFF; Lia.lia| cbn [cells_size csize Nat.add]; unfold P_PRIME_OFF, P_V_OFF; Lia.lia]. }
      destruct ok.
      2:{ (* ======== refused: q = NULL, nothing filed ======== *)
        destruct CASE as (Ed1 & Ea0 & V2 & CH2 & SCR2 & HP2 & LR2). subst d1 ra0. unfold wz.
        apply implM_prefix'.
        eapply (keep_nullP x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                  FR fc (ac_sp F) (ac_sp F + 520) kind psrc (ac_lo F) ltac:(Lia.lia)); [exact ST2| exact KF2| exact MI2|].
        intros m3 -> ST3. apply implMD_ret. apply evt_done.
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m2, c.
        split; [reflexivity|]. split; [exact FRM0|].
        split. { exists LA, LBL, errv2. cbn [snd].
          split; [exact V2|]. split; [exact REL|]. split; [exact WF|]. split; [exact BAND2|]. split; [exact CH2|]. split; [exact SCR2|]. split; [exact HP2|]. split; [exact LR2|].
          split; [exact AEF2|]. split; [exact SO2|]. split; [exact PAY2|]. split; [exact CFG2|].
          split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
          split; [exact ERR2|]. split; [exact UP2|]. split; [exact UR2|]. split; [exact MI2|]. split; [exact ST3| exact AUX2]. }
        split; [eapply presP_trans; [exact PR01| exact PR12]|].
        cbn [snd]. split; [exact DI|]. split; [apply mf_refl; [Lia.lia| exact PCFE]|].
        intros a Ra IB W. apply (proj2 (ZP2 a Ra (or_intror (or_intror (in_block_lb_laP (ac_lb F) LA LBL a IB))) ltac:(pose proof (blk_below_loP F st _ m a AOK HP (in_block_lb_laP (ac_lb F) LA LBL a IB)); unfold vwin_al; Lia.lia))). apply WM1. exact W. }
      (* ======== granted: the fresh zeroed block (p, A, 16 + n') heads the arena ======== *)
      destruct CASE as (p & A & Ed1 & Ea0 & BR & LOK & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & BP2). subst ra0 d1. unfold wz.
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      set (COPY := firstn (Z.to_nat n') bs) in *.
      assert (ECOPY : map byte_of (ltakeN DslZlib.KEEP_MAX bs) ++ repeatN 0 0 = COPY) by (subst COPY n'; apply keep_copy_eqP; exact FB).
      rewrite ECOPY.
      assert (LCOPY : length COPY = Z.to_nat n') by (subst COPY n'; apply keep_copy_lengthP).
      assert (ZLC : zlength COPY = n') by (unfold zlength; rewrite LCOPY; clear - NR; Lia.lia).
      assert (FBC : Forall (fun b => 0 <= b < 256) COPY) by (subst COPY; apply bytes_ok_firstn; exact FB).
      assert (PBS2 : bytes_at psegs m2 psrc (to_bytes bs)).
      { eapply rpres_bytes_at; [exact ZP2| exact PBS1| right; right; exists bsrc; split; [exact INS| rewrite to_bytes_length; zlenP; Lia.lia]|].
        unfold vwin_al. rewrite to_bytes_length. intros a Ha. clear - Ha S4 CE ALO BS1 BS2 PBB. zlenP. Lia.lia. }
      assert (SRC2 : bytes_at psegs m2 psrc (to_bytes COPY)).
      { pose proof (firstn_skipn (Z.to_nat n') (to_bytes bs)) as E. rewrite <- E in PBS2.
        apply (proj1 (bytes_at_app _ _ _ _ _)) in PBS2. destruct PBS2 as [X _].
        subst COPY. unfold to_bytes in X |- *. rewrite firstn_map in X. exact X. }
      pose proof (fresh_apartP st1 (ac_lb F) LA LBL (p, A, 16 + n') bsrc m2 HP2 INS) as APART. cbn [blk_addr blk_size fst snd] in APART.
      (* ==== memcpy(A + 16, psrc, n') ; frame down ; tail jump to dsl_hput ==== *)
      apply implM_prefix'.
      eapply (keep_copyP x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                FR fc (ac_sp F) (ac_sp F + 520) kind psrc (ac_lo F) ltac:(unfold zu64; Lia.lia) ltac:(Lia.lia)
                _ m2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (A + 16) n' (to_bytes COPY) (repeat (Z_to_bv 8 0) (Z.to_nat n')));
        [exact ST2| exact KF2| exact MI2| clear - BA1; Lia.lia| clear - BA4 AH; Lia.lia| exact NR| clear - PBB BS2 S4 AH NR; unfold zlength in *; subst n'; unfold keep_nP, KEEP_MAXZP; Lia.lia
        | exact SRC2| rewrite to_bytes_length; exact LCOPY| exact BP2| | left; clear - BA4 CE; Lia.lia|].
      { subst n'. clear - APART BS1 BS2 ZL. unfold keep_nP, KEEP_MAXZP in *. zlenP. Lia.lia. }
      intros m3 z5 z6 z7 z14 z15 z16 z17 z28 z29 z30 z31 MU23 WM23 MI3 ST3 DST3 SRC3.
      (* ==== the relation re-packaged for the grown D-state after the copy (su's minvc_close_growP) ==== *)
      set (c2 := zgrow_c c A (16 + n')) in *.
      assert (EAR2 : mv_arena c2 = A) by (subst c2; unfold zgrow_c; vmcbn; reflexivity).
      assert (EHV2 : mv_h c2 = mv_h c) by (subst c2; unfold zgrow_c; vmcbn; reflexivity).
      assert (PWS2 : pws c2 = pws c) by (unfold pws; rewrite EHV2; reflexivity).
      pose proof (zgrant_fields d p (16 + n')) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob & G_rg).
      assert (V3 : VAT psegs m3 (ac_sp F + 520) c2).
      { unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU23| exact WM23| rewrite vcells_size; unfold VSIZE; cbn; clear - BA4 CE ALO; Lia.lia]. }
      assert (BAND3 : PCONSTS_any F m3)
        by (eapply pconsts_transport; [exact BAND2| exact MU23| exact WM23| |]; cbn [disjoint_from]; unfold P_BAND_OFF, P_PRIME_OFF;
            repeat split; try exact I; clear - BA4 CE ALO; Lia.lia).
      assert (MC3 : MINVC F (zgrant d p (16 + n')) st1 m3 c2).
      { eapply (minvc_close_growP librep hp LR_FRAME LR_ARENA F d _ st st1 m1 m2 m3 [(A + 16, A + 16 + n')] c c2 LA LBL errv2 p A n' (ac_sp F - 48));
          first [ exact AOK| exact IB1| exact IB2| exact IB3| exact ZC| exact CH2| exact SCR2| exact HP2| exact LR2| exact BR| exact MU23| exact WM23| exact MI3| exact ST3
                | exact V3| exact REL2| exact WF2| exact EAR2| exact EHV2| exact G_ar| exact G_h| exact G_t| exact G_bl| exact G_pg| exact G_cf| exact G_sc| exact G_an
                | exact BAND3 | idtac ].
        all: try (clear - ALO; Lia.lia). all: try (clear - NR; Lia.lia).
        all: try (unfold wgrow; constructor; [cbn; right; right; clear; Lia.lia| constructor]).
        all: fail "grow side". }
      assert (PR23 : presP F (winVP F) m2 m3).
      { eapply (presP_heap_write F st1 LA LBL (p, A, 16 + n') m2 m3 (A + 16) n'); [exact AOK| exact HP2| cbn; Lia.lia| cbn; Lia.lia| exact MU23| exact WM23]. }
      assert (DI1 : dinv (zgrant d p (16 + n'))) by (apply zgrant_dinv; [exact DI| clear - NR; Lia.lia| exact LOK]).
      (* ==== dsl_hput(V, kind, A + 16, n') : the hput site at sp = SPF, no frame ==== *)
      apply evt_done. apply implMD_bind_cps.
      replace (Z.of_N (lengthN COPY)) with (zlength COPY) by (rewrite lengthN_length; unfold zlength; clear; Lia.lia).
      replace (Z_to_bv 64 n') with (Z_to_bv 64 (zlength COPY)) by (rewrite ZLC; reflexivity).
      replace (A + 16) with (mv_arena c2 + 16) by (rewrite EAR2; reflexivity).
      change (Z_to_bv 64 P_KEEP_HPUT') with (wz P_DSL_HPUT).
      assert (AR4k : (4 <= length (d_arena d))%nat).
      { pose proof CH as CHL. apply arena_chain_length in CHL. rewrite <- CHL.
        pose proof SCR as (_ & _ & _ & _ & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ELAk & _).
        rewrite ELAk, length_app. cbn [length]. Lia.lia. }
      assert (CH3 : arena_chain psegs m3 (mv_arena c2) (d_arena (zgrant d p (16 + n'))) ((p, A, 16 + n') :: LA)).
      { rewrite EAR2. eapply arena_chain_hdrP; [| exact CH2]. intros b cs Hb S16 Hc Hs.
        eapply rw_cells_transport; [exact Hc| exact MU23| exact WM23|]. rewrite Hs.
        destruct Hb as [<-|Hb]; [cbn; Lia.lia|].
        pose proof (fresh_apartP st1 (ac_lb F) LA LBL (p, A, 16 + n') b m2 HP2
                      ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as AP'.
        cbn [blk_addr blk_size fst snd] in AP'. cbn. Lia.lia. }
      assert (FRM3 : rw_cells psegs m3 (ac_sp F) []) by (apply rw_cells_nilK; Lia.lia).
      eapply implMD_mono.
      {
        eapply (hput_siteCP librep hp LR_FRAME LR_VM LR_CLEAR librep LR_FILE LR_KINDS LR_ZSTRM LR_HP_SOME LR_HP_NONE
                  (zkillD_def raw_malloc raw_free) (zkillD_inf raw_malloc raw_free) AM_KILL_DEF AM_KILL_INF
                  F (zgrant d p (16 + n')) st1 m3 c2 kind (DslZlib.obj_of_kind kind COPY) COPY p (16 + n') (d_arena d) ((p, A, 16 + n') :: LA)
                  m d (pws c) LBL
                  (ac_sp F) []);
          first [ exact AOK| exact MC3| exact DI1| exact CH3| exact FRM3| exact FBC| exact RA2| exact FRM0| exact LR| exact (eq_sym G_t) | idtac ].
        all: try (cbn; clear; Lia.lia).
        all: try (clear - A16; Z.div_mod_to_equations; Lia.lia).
        all: try (unfold ARM_STACK_P, KILL_STACK_P; clear; Lia.lia).
        all: try (lazymatch goal with |- (_ = K_RAW /\ _) \/ (_ = K_ZBUF /\ _) =>   (*     speed: one lemma, no cbn / tauto *)
                    exact (obj_of_kind_casesP kind COPY KO) end).
        all: try (exact G_ar).
        all: try (rewrite ZLC; clear; Lia.lia).
        all: try (pose proof (rw_cells_bytes_at _ _ _ _ DST3) as X; cbn [cells_bytes cbytes app] in X; rewrite app_nil_r in X; exact X).
        all: try (rewrite G_h, PWS2, EAR2; intros j ob Hj Hpj Hl;
                  exact (grow_victims_outside librep LR_ZSTRM st1 (ac_lb F) m2 d c LA LBL p A (16 + n') LR2 HP2 j ob Hj Hpj Hl)).
        all: try (exact AR4k).
        all: try (rewrite G_h, PWS2, EAR2; intros j Hj Hn;
                  exact (grow_words_outside librep LR_ZSTRM LR_BYTES st1 (ac_lb F) m2 d c LA LBL p A (16 + n') LR2 HP2 ltac:(Lia.lia) j Hj Hn)).
        all: fail "hput side". }
      cbv beta. intros [slot d2] st2 ms2 PO2.
      destruct PO2 as (ra4 & u0 & u1 & u2 & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & u3 & u4 & u5 & u6 & FR4 & fc4 & m4 & dk & c4
                       & -> & FRM04 & MC4 & FRc4 & PR34 & Eslot & KFR & DIK & Ed2 & DI2 & WMh & _).
      apply implMD_ret. apply evt_done. cbn [snd].
      eexists ra4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR4, fc4, m4, c4.
      split; [reflexivity|]. split; [exact FRM04|]. split; [exact MC4|].
      split. { eapply presP_trans; [exact PR01|]. eapply presP_trans; [exact PR12|]. eapply presP_trans; [exact PR23| exact PR34]. }
      split; [exact DI2|].
      split; cycle 1.
      { intros a Ra IB W. apply (WMh a Ra (in_block_lb_growP (ac_lb F) LA (p, A, 16 + n') a IB)). apply WM23.
        apply (proj2 (ZP2 a Ra (or_intror (or_intror (in_block_lb_laP (ac_lb F) LA LBL a IB))) ltac:(pose proof (blk_below_loP F st _ m a AOK HP (in_block_lb_laP (ac_lb F) LA LBL a IB)); unfold vwin_al; Lia.lia))).
        apply WM1. exact W. }
      assert (M1 : mf 0 d (zgrant d p (16 + n'))).
      { unfold zgrant. destruct d; constructor; dvcbn; cbn; try reflexivity; try (clear - PCFE; cbn in PCFE; Lia.lia); try Lia.lia.
        - exists []. reflexivity.
        - eexists [_]. reflexivity. }
      assert (M2 : mf 0 d (snd (u8D (zgrant d p (16 + n'))))) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact M1| apply prstep_mf; [apply u8D_prstep| rewrite G_pc, G_fe; exact PCFE]| Lia.lia| Lia.lia]).
      assert (MK : forall k dd h, mf k d dd -> mf k d (sd_h dd h)) by (intros k dd h M; destruct M; destruct dd; constructor; cbn in *; assumption).
      assert (MB : forall k dd x, mf k d dd -> mf k d (sd_blocks dd x)) by (intros k dd x M; destruct M; destruct dd; constructor; cbn in *; assumption).
      rewrite Ed2. apply MK. rewrite (kf_eq _ _ KFR). apply MB. unfold hclr. apply MK. exact M2.
  Qed.
End KeepSO.
