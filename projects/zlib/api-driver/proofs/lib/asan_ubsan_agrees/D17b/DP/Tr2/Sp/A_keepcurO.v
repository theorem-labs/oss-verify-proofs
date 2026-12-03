(*                         for        (                     ;    ,    ): D17b/DP/Tr2/Sp/A_keepcurO.v = w2 D17b/DP/Sp/A_keepcurO.v
   (        ) retargeted to the r2 PLAIN vocabulary the way             ported its sibling A_keepO (k/tr2sp/A_keepO.v         ).
   Same lemma names. Changes, and only these:
   - imports as A_keepO's r2 text (Tr2/PSpFrame, Tr2/ArmStmtP, Tr2/Sp/{P_aflag .. PA_hput, PA_hputC}, Sp/H_keepP, the sites
     zinl_mallocO_r2 / zinl_grantO_r2 / dsl_zalloc_spec_r2 / keep_siteO_stmt_r2), plus Tr2/Sp/PA_supd (minvc_close_supd,
     presP_supd), Tr2/Sp/A_keepO, D17b/DP/U2Kit (stk_wmono), Tr2/LibRepP (LAST), and for the 11-15 A_keepcurO_stmt (no r2
     module) the published sites LibRepCurDef_r2 (zs_curwR), keep_cur_infO_stmt_r2 (keepO_postC_r2, keep_cur_infO_stmt_r2_stmt),
     keep_cur_defO_stmt_r2 (keep_cur_defO_stmt_r2_stmt); ZtRepLawsP, P_zalloc, ZdStmt2DP / ZiStmt2DP are not imported (unused);
     edition 2 (      ,     's word after         's leak scan              ): the unused Require of the 11-15 D17b.DP.ZtRepP is
     dropped (no line named it; trep's type is DslZlib-only); proof and statements unchanged;
   - V at SPF + 520 (11-15 536);
   - pactx_ok has 7 conjuncts (           C1): the destructs name the 7th PKC;
   -       's Tr2 pconsts_transport takes two disjointness facts, and PCONSTS_any has two witnesses and two cell groups (band A at
     SPF + P_BAND_OFF, the prime at SPF + P_PRIME_OFF), as in A_keepO's r2 text;
   - the post: keep_siteCO's is keepO_postC_r2 (the sites' keepO_postC with the cursor predicate fixed to zs_curwR at the words of
     Z values, = ZRepLawsP.zs_curwP's text), so its 11-15 [curs] parameter and the CURS law are dropped; keep_cur_defO /
     keep_cur_infO prove the site statements keep_cur_defO_stmt_r2_stmt / keep_cur_infO_stmt_r2_stmt at LIB, hpP;
   -     speed: hput_siteCP's kind premise by A_keepO's obj_of_kind_casesP (as in A_keepO's r2 text). *)
(*                    (OWED_KEEPCUR_O;             's placement       ): THE PROOF OF THE AFTER-KEEP CURSOR CLEAR ON THE
   ORIGINAL plain image,       's A_keepcurO_stmt (k0 b0b161a4): keep_cur_defO_stmt (plain arm 10's KEEP_CUR) and
   keep_cur_infO_stmt (plain arm 20's), at the concrete library relation LIB = librepP srep_def srep_inf trep tfp, hp = hpP.
   It is        's patched DP/Sp/PA_keepC.keep_siteCP (keep followed with the pushing stream's cursors; the call from
   dsl_step's frame at SPF - 304) PORTED the way my A_keepO ported keep_siteP: the call sp is ac_sp F with NO frame, V at
   ac_sp F + 536, s0 (x8) the arm's own and passed through keep's frame, the original invariant's band PCONSTS_any opened,
   carried and re-closed (pconsts_transport), the post A_keepcurO_stmt.keepO_postC (keep_siteO's post + the cursors).
   The cursor cells: the statement's curs (ZdStmt2DP.zs_cursors / ZiStmt2DP.zi_cursors) are ZRepLawsP.zs_curwP at
   Z_to_bv values (by their definitions); its four-range munch is weakened to keep_siteCP's two ranges (munch_weaken).
   Restated here from PA_keepC (it has no product on the original: it Requires the call-form P_a10_head / P_infpush_head):
   the cursor-cell helpers (l.204-302), Section KeepCP's clear lemmas (slot_apart_BP, lux_cur_clearP word for word;
   minvc_cur_clearP / minvc_openP / minvc_cur_clear_liveP / minvc_openPH with the band, here named ..O) and the x-form
   laws (the latP / lhP / amkP lemmas). The image-free keep helpers come from my A_keepO (        ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP U2Kit ZRepP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D A12D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_mallocO_r2 zinl_grantO_r2 dsl_zalloc_spec_r2.   (* r2: zgrant, zgrow_c, P_ZALLOC_STACK *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag P_u16_u64 P_vnote P_hclear P_mut_lib PA_fr_lib PA_lib PA_minv PA_model PA_sites PA_zsite PA_note PA_mut PA_hput PA_supd.   (* r2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import keep_siteO_stmt_r2.   (* r2: keepO_post, P_KEEP_A *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import H_keepP.   (* the w2 text, unchanged, over the r2 image *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_hputC.   (* r2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepCurDef_r2 keep_cur_infO_stmt_r2 keep_cur_defO_stmt_r2.   (* r2: zs_curwR, keepO_postC_r2, the two statements *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import A_keepO.   (* r2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** a writable heap byte is a readable byte: the cursor cells as words (       's PA_keepC l.204-302, word for word) *)
(* ===================================================================== *)
Lemma le8_of_bytesKP : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 8))%Z with (2^64)%Z in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply Z_to_le_bytes_to_Z.
Qed.

Lemma rw_cb_of_wviewP : forall (m : mem) A (n : nat), 0 <= A -> A + Z.of_nat n <= 2^64 ->
  (A + Z.of_nat n <= AddrP.img_lo \/ AddrP.img_hi <= A) ->
  (forall a, A <= a < A + Z.of_nat n -> wview psegs m (wa a) <> None) -> exists bs, rw_cells psegs m A [CB n bs].
Proof.
  intros m A n H0 H1 HR W.
  assert (S : stk psegs m A (A + Z.of_nat n)).
  { split; [lia|]. split; [lia|]. intros a Ha. pose proof (W a Ha) as Wa. split; [exact Wa|].
    rewrite ref_wview_overlay in Wa by (rewrite wa_unsigned by lia; lia).
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
    destruct (m (wa a)) as [b|]; [exists b; reflexivity| contradiction]. }
  destruct (stk_carve psegs m A (A + Z.of_nat n) n S ltac:(lia)) as [_ (junk & RW)].
  replace (A + Z.of_nat n - Z.of_nat n) with A in RW by lia. exists junk. exact RW.
Qed.

Lemma rw_C8_of_wviewP : forall (m : mem) A, 0 <= A -> A + 8 <= 2^64 -> (A + 8 <= AddrP.img_lo \/ AddrP.img_hi <= A) ->
  (forall a, A <= a < A + 8 -> wview psegs m (wa a) <> None) -> exists w, rw_cells psegs m A [C8 w].
Proof.
  intros m A H0 H1 HR W. destruct (rw_cb_of_wviewP m A 8 H0 H1 HR W) as (bs & [[Hwf Hb] Hw]).
  exists (le_bytes_to_word bs). destruct Hwf as [HL _]. cbn in HL.
  split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite app_nil_r in Hb |- *. rewrite le8_of_bytesKP by exact HL. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Lemma rw_C4_of_wviewP : forall (m : mem) A, 0 <= A -> A + 4 <= 2^64 -> (A + 4 <= AddrP.img_lo \/ AddrP.img_hi <= A) ->
  (forall a, A <= a < A + 4 -> wview psegs m (wa a) <> None) -> exists w, rw_cells psegs m A [C4 w].
Proof.
  intros m A H0 H1 HR W. destruct (rw_cb_of_wviewP m A 4 H0 H1 HR W) as (bs & [[Hwf Hb] Hw]).
  exists (le_bytes_to_word bs). destruct Hwf as [HL _]. cbn in HL.
  split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite app_nil_r in Hb |- *. rewrite F_fmt_fp_lib.le4_of_bytes by exact HL. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

(** the four cursor cells of a z_stream in the heap, writable, are words *)
Lemma curw_of_wviewP : forall (m : mem) pv, 0 <= pv -> pv + 36 <= 2^64 -> (pv + 36 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
  (forall a, ZRepLawsP.cur_ivlP pv a -> wview psegs m (wa a) <> None) -> exists ni ai no ao, ZRepLawsP.zs_curwP m pv ni ai no ao.
Proof.
  intros m pv H0 H1 HR W. unfold ZRepLawsP.zs_curwP.
  destruct (rw_C8_of_wviewP m (pv + AddrP.o_z_stream__next_in) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros a Ha; apply W; unfold ZRepLawsP.cur_ivlP; lia)) as (ni & Rni).
  destruct (rw_C4_of_wviewP m (pv + AddrP.o_z_stream__avail_in) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros a Ha; apply W; unfold ZRepLawsP.cur_ivlP; lia)) as (ai & Rai).
  destruct (rw_C8_of_wviewP m (pv + AddrP.o_z_stream__next_out) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros a Ha; apply W; unfold ZRepLawsP.cur_ivlP; lia)) as (no & Rno).
  destruct (rw_C4_of_wviewP m (pv + AddrP.o_z_stream__avail_out) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros a Ha; apply W; unfold ZRepLawsP.cur_ivlP; lia)) as (ao & Rao).
  exists ni, ai, no, ao. auto.
Qed.

(** the cells of a [ZRepLawsP.zs_curwP] are writable *)
Lemma wview_of_curwP : forall (m : mem) pv ni ai no ao, ZRepLawsP.zs_curwP m pv ni ai no ao -> forall a, ZRepLawsP.cur_ivlP pv a -> wview psegs m (wa a) <> None.
Proof.
  intros m pv ni ai no ao (R1 & R2 & R3 & R4) a Ha.
  assert (G : forall A cs, rw_cells psegs m A cs -> A <= a < A + Z.of_nat (cells_size cs) -> wview psegs m (wa a) <> None).
  { intros A cs [_ (_ & _ & Hw)] Ra. replace a with (A + (a - A)) by lia. apply Hw. lia. }
  unfold ZRepLawsP.cur_ivlP in Ha. destruct Ha as [Ha|[Ha|[Ha|Ha]]]; [exact (G _ _ R1 ltac:(cbn; lia))| exact (G _ _ R2 ltac:(cbn; lia))
                                                       | exact (G _ _ R3 ltac:(cbn; lia))| exact (G _ _ R4 ltac:(cbn; lia))].
Qed.

(** a property of the 16 slots holds at one of them or at none *)
Lemma slots16_decP : forall (P : nat -> Prop), (forall j, P j \/ ~ P j) ->
  (exists j, (j < 16)%nat /\ P j) \/ (forall j, (j < 16)%nat -> ~ P j).
Proof.
  intros P D. assert (G : forall n, (exists j, (j < n)%nat /\ P j) \/ (forall j, (j < n)%nat -> ~ P j)).
  { induction n as [|n IH]; [right; intros j Hj; lia|].
    destruct IH as [(j & Hj & Pj)| NP]; [left; exists j; split; [lia| exact Pj]|].
    destruct (D n) as [Pn|Nn]; [left; exists n; split; [lia| exact Pn]|].
    right. intros j Hj. destruct (Nat.eq_dec j n) as [->|NE]; [exact Nn| apply NP; lia]. }
  apply G.
Qed.

Lemma sd_h_d_hKP : forall (d : DS), sd_h d (d_h d) = d.
Proof. intros d. destruct d; reflexivity. Qed.

(** after dsl_hput: the table and the slots it did not file are the entry's *)
Lemma hput_d_factsP : forall (d0 dk : DS) (v : N) e, kill_frame (hclr v (snd (u8D d0))) dk ->
  d_t (sd_h dk (set_nthN v (d_h dk) e)) = d_t d0 /\ d_h (sd_h dk (set_nthN v (d_h dk) e)) = set_nthN v (set_nthN v (d_h d0) h_empty) e.
Proof.
  intros d0 dk v e KF. rewrite (kf_eq _ _ KF). destruct (u8D_prstep d0) as (pc & rng & E & _). rewrite E.
  destruct d0; split; reflexivity.
Qed.

(** the statement's four-range munch is keep_siteCP's two ranges (       ) *)
Lemma cur_munch4_2 : forall (m m' : mem) pv,
  munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32); (pv + 32, pv + 36)] m m' -> munch [(pv, pv + 12); (pv + 24, pv + 36)] m m'.
Proof.
  intros m m' pv MU. eapply munch_weaken; [| exact MU].
  intros x (H1 & H2 & _). cbn. repeat split; try exact I; lia.
Qed.

(* ===================================================================== *)
(** ** THE CLEAR: the representation after dsl.c zeroes a z_stream's four cursors *)
(* ===================================================================== *)
Section KeepCO.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  #[local] Abbreviation LAT := (librepPat srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBH HA := (librepPH srep_def srep_inf trep tfp HA).   (* route X on P: the fixed header map *)
  #[local] Abbreviation MINVC := (MemInvPc (librepP srep_def srep_inf trep tfp) hpP).
  (** the cursor laws over the plain cells (P_a10's SDC / SDCF, P_infpush's SIC / SICF; ZdLawsP / ZiLawsP prove them) *)
  Hypothesis SDC : forall m L HA pv z ds, srep_def m L HA pv z ds -> exists ni ai no ao : word, ZRepLawsP.zs_curwP m pv ni ai no ao.
  Hypothesis SIC : forall m L HA pv z st, srep_inf m L HA pv z st -> exists ni ai no ao : word, ZRepLawsP.zs_curwP m pv ni ai no ao.
  Hypothesis SDCF : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, (fp_strm pv a /\ ~ ZRepLawsP.cur_ivlP pv a) \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) ->
      (exists ni ai no ao : word, ZRepLawsP.zs_curwP m' pv ni ai no ao) -> srep_def m' L HA pv z ds.
  Hypothesis SICF : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, (fp_strm pv a /\ ~ ZRepLawsP.cur_ivlP pv a) \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) ->
      (exists ni ai no ao : word, ZRepLawsP.zs_curwP m' pv ni ai no ao) -> srep_inf m' L HA pv z st.

  (** an address of the arena block [B] whose payload starts at [pv] is touched by no slot holding another word *)
  Lemma slot_apart_BP : forall m d ps LA LBL HA st LB B pv j a,
    LIBX m d ps LA LBL HA -> RHEAP st (LB ++ LA ++ LBL) m -> In B (lib_arena LA) -> pv = blk_addr B + 16 ->
    (j < 16)%nat -> nth j ps 0 <> pv -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
    blk_addr B <= a < blk_addr B + blk_size B -> False.
  Proof.
    intros m d ps LA LBL HA st LB B pv j a LX HP INB EPV Hj NW Hs RB.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    assert (INB3 : In B (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact INB).
    destruct (slot_rep_blk srep_def srep_inf m (bmap (d_blocks d) LBL) HA LA (nth j ps 0) (nth j (d_h d) h_empty) (lux_slot_rep LX j Hj)
                (slot_fp_some _ _ _ _ Hs)) as (blk & n & Hblk & Epj & Rn & Hn & FP).
    destruct (FP a Hs) as [Ha|(b' & B' & Hb' & EB' & Ra')].
    - apply (rheap_apart st _ m B blk a HP INB3); [apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact Hblk| | exact RB| lia].
      apply (ids_apart_vals (LB ++ LA ++ LBL)); [exact NDH| exact INB3| apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact Hblk|].
      intros <-. apply NW. lia.
    - apply (rheap_apart st _ m B B' a HP INB3); [apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact EB'| | exact RB| exact Ra'].
      apply (ids_apart_parts LB LA LBL); [exact NDH| apply lib_arena_sub; exact INB| eapply bmap_In; exact EB'].
  Qed.

  (** the representation after the clear: alive (one slot holds [pv], a stream) or dead (none does) *)
  Lemma lux_cur_clearP : forall m m'' d ps LA LBL HA st LB B pv,
    LIBX m d ps LA LBL HA -> RHEAP st (LB ++ LA ++ LBL) m ->
    In B (lib_arena LA) -> pv = blk_addr B + 16 -> 16 + 112 <= blk_size B ->
    (forall a, fp_strm pv a -> tfp (d_t d) LA HA a -> False) ->
    (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 = pv -> lib_payload (h_p (nth j (d_h d) h_empty)) = true) ->
    (forall a, 0 <= a < 2^64 -> ~ ZRepLawsP.cur_ivlP pv a -> m'' (wa a) = m (wa a)) ->
    (exists ni ai no ao, ZRepLawsP.zs_curwP m'' pv ni ai no ao) ->
    LIBX m'' d ps LA LBL HA.
  Proof.
    intros m m'' d ps LA LBL HA st LB B pv LX HP INB EPV BSZ NT ONLY AG CUR.
    assert (INB3 : In B (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact INB).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB3) as (R1 & R2 & R3 & R4 & R5).
    pose proof ATOP_hi as AH. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    (* a cursor address lies in B *)
    assert (CB : forall a, ZRepLawsP.cur_ivlP pv a -> blk_addr B <= a < blk_addr B + blk_size B) by (intros a Ha; unfold ZRepLawsP.cur_ivlP in Ha; lia).
    (* the representation's footprint is in range *)
    assert (RNG : forall a, lib_fp tfp d ps LA LBL HA a -> 0 <= a < 2^64).
    { intros a Ha. destruct (lib_fp_sub srep_def srep_inf trep tfp trep_fp m d ps LA LBL HA a LX Ha) as [(b & Hb & Rb)|[(b & Hb & Rb)|Rs]].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact Hb))
          as (Q1 & _ & _ & Q4 & _). lia.
      - unfold PDSL_STATICS in Rs. lia. }
    (* the cursor cells are apart from the statics, the tables and the library's blocks *)
    assert (NS : forall a, ZRepLawsP.cur_ivlP pv a -> ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) by (intros a Ha; exact (rheap_not_statics st _ m B a HP INB3 (CB a Ha))).
    assert (NTc : forall a, ZRepLawsP.cur_ivlP pv a -> ~ tfp (d_t d) LA HA a).
    { intros a Ha Ht. apply (NT a); [unfold fp_strm, ZRepLawsP.cur_ivlP in *; change (Z.of_N SIZEOF_z_stream) with 112; lia| exact Ht]. }
    assert (NL : forall a, ZRepLawsP.cur_ivlP pv a -> ~ in_block LBL a).
    { intros a Ha (B' & HB' & RB'). apply (rheap_apart st _ m B B' a HP INB3); [apply in_or_app; right; apply in_or_app; right; exact HB'| | exact (CB a Ha)| exact RB'].
      apply (ids_apart_parts LB LA LBL); [exact NDH| apply lib_arena_sub; exact INB| exact HB']. }
    assert (DEC : forall j, (h_p (nth j (d_h d) h_empty) <> None /\ nth j ps 0 = pv) \/ ~ (h_p (nth j (d_h d) h_empty) <> None /\ nth j ps 0 = pv)).
    { intros j. destruct (h_p (nth j (d_h d) h_empty)) as [o|]; [| right; intros [X _]; exact (X eq_refl)].
      destruct (Z.eq_dec (nth j ps 0) pv) as [E|NE]; [left; split; [discriminate| exact E]| right; intros [_ X]; exact (NE X)]. }
    destruct (slots16_decP _ DEC) as [(j0 & Hj0 & Oc0 & Ew0)| NP].
    - (* ALIVE: slot j0 holds pv, a stream; re-file it at the same entry and word *)
      pose proof (ONLY j0 Hj0 Oc0 Ew0) as LP0.
      set (e0 := nth j0 (d_h d) h_empty) in *.
      assert (AGo : forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA HA a
                      \/ (exists j, (j < 16)%nat /\ j <> j0 /\ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a) ->
                      m'' (wa a) = m (wa a)).
      { intros a Ha. assert (Ra : 0 <= a < 2^64).
        { apply RNG. destruct Ha as [Ha|[Ha|(j & Hj & _ & Hs)]]; [left; exact Ha| right; left; exact Ha| right; right; exists j; split; assumption]. }
        apply AG; [exact Ra|]. intros C.
        destruct Ha as [Hs|[Ht|(j & Hj & NEj & Hsj)]].
        - apply (NS a C). lia.
        - exact (NTc a C Ht).
        - apply (slot_apart_BP m d ps LA LBL HA st LB B pv j a LX HP INB EPV Hj); [| exact Hsj| exact (CB a C)].
          rewrite <- Ew0. exact (lux_words_apart srep_def srep_inf trep tfp _ _ _ _ _ _ LX j j0 Hj Hj0 NEj (slot_fp_some _ _ _ _ Hsj) Oc0). }
      assert (SR'' : slot_rep srep_def srep_inf m'' (bmap (d_blocks d) LBL) HA LA pv e0).
      { pose proof (lux_slot_rep LX j0 Hj0) as SR. rewrite Ew0 in SR. fold e0 in SR. unfold slot_rep in SR |- *.
        destruct SR as (K & HPv & R). split; [exact K|]. split; [exact HPv|].
        assert (AGs : forall ids a, fp_strm pv a /\ ~ ZRepLawsP.cur_ivlP pv a \/ fp_blks (bmap (d_blocks d) LBL) ids a -> m'' (wa a) = m (wa a)).
        { intros ids a [[Fs NC]|(b' & B' & Hb' & EB' & Ra')].
          - apply AG; [unfold fp_strm in Fs; change (Z.of_N SIZEOF_z_stream) with 112 in Fs; lia| exact NC].
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact EB'))
              as (Q1 & _ & _ & Q4 & _).
            apply AG; [lia|]. intros C. apply (NL a C). exists B'. split; [eapply bmap_In; exact EB'| exact Ra']. }
        destruct (h_p e0) as [[bs|bs|z ds|z ist]|] eqn:Ee; [discriminate LP0| discriminate LP0| | | exact I].
        - destruct R as [IA SRd]. split; [exact IA|]. exact (SDCF m m'' _ HA pv z ds SRd (AGs (def_blks ds)) CUR).
        - destruct R as [IA SRi]. split; [exact IA|]. exact (SICF m m'' _ HA pv z ist SRi (AGs (inf_blks ist)) CUR). }
      pose proof (lu_same srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame
                    m m'' d ps LA LBL HA j0 e0 pv LX Hj0 (Permutation_refl _) AGo SR'') as LS.
      specialize (LS (fun _ a FS TF => NT a FS TF)).
      specialize (LS (fun _ j Hj NEj Oj => ltac:(rewrite <- Ew0; exact (lux_words_apart srep_def srep_inf trep tfp _ _ _ _ _ _ LX j j0 Hj Hj0 NEj Oj Oc0)))).
      specialize (LS (lux_slot_ok srep_def srep_inf trep tfp m d ps LA LBL HA j0 LX Hj0)).
      specialize (LS ltac:(LibRepP.btn)).   (* route X on P (          ): a stream re-filed, apart by [bytes_tfp_new] *)
      specialize (LS (LibRepP.lux_def_blk LX e0 ltac:(subst e0; apply nth_In; rewrite (lux_h16 LX); exact Hj0))).   (* Orig c2: the old slot (nth_In by apply: its argument order differs here) *)
      rewrite (set_nth_nth_error (d_h d) j0 e0) in LS by (apply nth_error_nth'; rewrite (lux_h16 LX); exact Hj0).
      rewrite (set_nth_nth_error ps j0 pv) in LS by (rewrite <- Ew0; apply nth_error_nth'; rewrite (lux_ps16 LX); exact Hj0).
      rewrite sd_h_d_hKP in LS. exact LS.
    - (* DEAD: no slot holds pv; the cells are outside the whole footprint *)
      eapply (lrx_frame_fine srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame m m'' d ps LA LBL HA LX).
      intros a Ha. apply AG; [exact (RNG a Ha)|]. intros C.
      destruct Ha as [Hs|[Ht|(j & Hj & Hsj)]].
      + apply (NS a C). lia.
      + exact (NTc a C Ht).
      + destruct (Z.eq_dec (nth j ps 0) pv) as [E|NE].
        * exact (NP j Hj (conj (slot_fp_some _ _ _ _ Hsj) E)).
        * exact (slot_apart_BP m d ps LA LBL HA st LB B pv j a LX HP INB EPV Hj NE Hsj (CB a C)).
  Qed.

  (** the invariant after the clear, at the x form's arena list and header map (ORIGINAL: the band opened and re-closed,
      V at 520; 11-15: 536) *)
  Lemma minvc_cur_clearO : forall F (d : DS) st m m'' c LA0 HA B pv,
    pactx_ok F -> MemInvPc (LAT LA0 HA) hpP F d st m c -> dinv d ->
    In B (lib_arena LA0) -> pv = blk_addr B + 16 -> 16 + 112 <= blk_size B ->
    (forall a, fp_strm pv a -> tfp (d_t d) LA0 HA a -> False) ->
    (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j (pws c) 0 = pv -> lib_payload (h_p (nth j (d_h d) h_empty)) = true) ->
    munch [(pv, pv + 12); (pv + 24, pv + 36)] m m'' -> wmono psegs m m'' -> mem_inv psegs m'' ->
    ZRepLawsP.zs_curwP m'' pv (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) ->
    MINVC F d st m'' c /\ presP F (winVP F) m m''.
  Proof.
    intros F d st m m'' c LA0 HA B pv AOK MI DI INB EPV BSZ NT ONLY MU WM MI'' CUR.
    destruct MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & [ELA LX] & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    subst LA0.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INBF & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    assert (INB3 : In B (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact INB).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB3) as (R1 & R2 & R3 & R4 & R5).
    set (XL := fun a => ZRepLawsP.cur_ivlP pv a).
    assert (XDOM : libdom LA LBL XL).
    { intros a Ha. right. exists B. split; [exact INB| unfold XL, ZRepLawsP.cur_ivlP in Ha; lia]. }
    assert (PR : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m m'').
    { eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ _ m m'' HP MU WM); [| exact CE| clear -AL CE; lia].
      constructor; [left; intros a Ra; right; unfold XL, ZRepLawsP.cur_ivlP; cbn [fst snd] in Ra; lia|].
      constructor; [left; intros a Ra; right; unfold XL, ZRepLawsP.cur_ivlP; cbn [fst snd] in Ra; lia| constructor]. }
    assert (PRU : presP F (winVP F) m m'') by (eapply (presP_supd F st LA LBL XL m m''); [exact HP| exact AOK| exact PR| exact XDOM]).
    assert (AGm : forall a, 0 <= a < 2^64 -> ~ ZRepLawsP.cur_ivlP pv a -> m'' (wa a) = m (wa a)).
    { intros a Ra NC. apply MU. rewrite wa_unsigned by lia. cbn [outside]. unfold ZRepLawsP.cur_ivlP in NC. split; [lia| split; [lia| exact I]]. }
    assert (LX'' : LIBX m'' d (pws c) LA LBL HA).
    { eapply (lux_cur_clearP m m'' d (pws c) LA LBL HA st (ac_lb F) B pv LX HP INB EPV BSZ NT ONLY AGm). exists (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0). exact CUR. }
    assert (STF'' : stk psegs m'' (ac_lo F) (ac_sp F)) by (eapply U2Kit.stk_wmono; [exact ST| clear -AL CE; lia| exact WM]).
    assert (HP'' : RHEAP st (ac_lb F ++ LA ++ LBL) m'').
    { eapply (RMalloc_ifaceP.RHEAP_frame_proof st _ m m'' _ HP MU WM).
      constructor; [right; right; exists B; split; [exact INB3| cbn [fst snd]; lia]|].
      constructor; [right; right; exists B; split; [exact INB3| cbn [fst snd]; lia]| constructor]. }
    assert (ERR'' : rw_cells psegs m'' RERRNO [C4 errv]).
    { eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. unfold RERRNO.
      cbn. lia. }
    assert (AUX'' : rauxv_ok m'' (ac_ab F)).
    { eapply (rauxv_ok_frame m m'' (ac_ab F) _ AUX MU WM). unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; cbn; lia|]. constructor; [cbn [fst snd]; cbn; lia| constructor]. }
    assert (V'' : VAT psegs m'' (ac_sp F + 520) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. unfold VSIZE. cbn [disjoint_from]. lia. }
    assert (BAND'' : PCONSTS_any F m'')
      by (eapply pconsts_transport; [exact BAND| exact MU| exact WM| |]; cbn [disjoint_from]; unfold P_BAND_OFF, P_PRIME_OFF;
          repeat split; try exact I; lia).
    split; [| exact PRU].
    eapply (minvc_close_supd LIB hpP F d d st m m'' XL c c LA LBL errv);
      [ exact V | exact REL | exact WF | exact CH | exact SCR | exact HP | exact AEF | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
      | exact UP | exact UR | exact SO | exact AOK | exact PR | exact XDOM | exact MI'' | exact STF'' | exact HP'' | exact ERR'' | exact AUX''
      | exists HA; exact LX'' | exact V'' | exact REL | exact WF | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
      | exact BAND'' ].
  Qed.

  (** opening the invariant at its arena list and header map (ORIGINAL: the band rides along) *)
  Lemma minvc_openO : forall F (d : DS) st m c, MINVC F d st m c -> exists LA0 HA, MemInvPc (LAT LA0 HA) hpP F d st m c.
  Proof.
    intros F d st m c (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & [HA LX] & REST).
    exists LA, HA, LA, LBL, errv. split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact BAND|]. split; [exact CH|]. split; [exact SCR|].
    split; [exact HP|]. split; [split; [reflexivity| exact LX]| exact REST].
  Qed.

  (** a live library stream's z_stream block *)
  Lemma live_blkP : forall m (d : DS) ps LA LBL HA i o, LIBX m d ps LA LBL HA -> (i < 16)%nat ->
    h_p (nth i (d_h d) h_empty) = Some o -> lib_payload (Some o) = true ->
    exists B, In B (lib_arena LA) /\ nth i ps 0 = blk_addr B + 16 /\ 16 + 112 <= blk_size B.
  Proof.
    intros m d ps LA LBL HA i o LX Hi Ho LP. pose proof (lux_slot_rep LX i Hi) as (K & HPv & R). rewrite Ho in R.
    destruct o as [bs|bs|z ds|z ist]; [discriminate LP| discriminate LP| |];
      destruct R as [(blk & Hb & E & Rs) _]; exists blk; change (Z.of_N SIZEOF_z_stream) with 112 in Rs; (split; [exact (LibRepP.pay_arena_sub _ _ Hb)| auto]).
  Qed.

  (** the clear while the stream keeps its slot (keep's paths that file nothing) *)
  Lemma minvc_cur_clear_liveO : forall F (d : DS) st m m'' c slot o pv,
    pactx_ok F -> MINVC F d st m c -> dinv d ->
    (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some o -> lib_payload (Some o) = true -> nthN slot (pws c) 0 = pv ->
    munch [(pv, pv + 12); (pv + 24, pv + 36)] m m'' -> wmono psegs m m'' -> mem_inv psegs m'' ->
    ZRepLawsP.zs_curwP m'' pv (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) ->
    MINVC F d st m'' c /\ presP F (winVP F) m m''.
  Proof.
    intros F d st m m'' c slot o pv AOK MC DI SLT HPS LPS PWSL MU WM MI'' CUR.
    destruct (minvc_openO F d st m c MC) as (LA0 & HA & MCx).
    pose proof MCx as (LA & LBL & errv & _ & _ & _ & _ & _ & _ & HP & [ELA LX] & _). subst LA0.
    rewrite nthN_nth in HPS. rewrite nthN_nth in PWSL. assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    destruct (live_blkP m d (pws c) LA LBL HA (N.to_nat slot) o LX SLT' HPS LPS) as (B & INB & EPV & BSZ). rewrite PWSL in EPV.
    apply (minvc_cur_clearO F d st m m'' c LA HA B pv AOK MCx DI INB EPV BSZ); try assumption.
    - intros a FS TF. refine (proj1 (proj2 (lux_apart_strm srep_def srep_inf trep tfp m d (pws c) LA LBL HA st (ac_lb F) (N.to_nat slot) a
                                              LX HP (proj2 (di_ids _ DI)) SLT' ltac:(rewrite HPS; exact LPS) ltac:(rewrite PWSL; exact FS))) TF).
    - intros j Hj Oj Ej. destruct (Nat.eq_dec j (N.to_nat slot)) as [->|NE]; [rewrite HPS; exact LPS|].
      exfalso. apply (lux_words_apart srep_def srep_inf trep tfp _ _ _ _ _ _ LX j (N.to_nat slot) Hj SLT' NE Oj ltac:(rewrite HPS; discriminate)). rewrite Ej, PWSL. reflexivity.
  Qed.

  (* ===================================================================== *)
  (** ** keep, with the pushing stream followed through                     *)
  (* ===================================================================== *)
  Hypothesis MALLOC : rmalloc_stmt.
  (** the two destructors in LibRepU's x form (the top's ZKD / ZKI; RewireR17c binds them) *)
  Hypothesis AM_KILL_DEFX : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    kill_stmtPx srep_def srep_inf trep tfp P_DEFLATE_END (zkillD_defP z ds) pv F i d.
  Hypothesis AM_KILL_INFX : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    kill_stmtPx srep_def srep_inf trep tfp P_INFLATE_END (zkillD_infP z st) pv F i d.
  Let LR_FRAME := lr_frame_ok srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame trep_fp.
  Let pieces_belowL := pieces_belowP LIB hpP LR_FRAME.

  (** the x form's representation (the arena list and header map fixed) and the laws hput_siteCP takes (PA_keepC, word
      for word) *)
  Lemma latP_frame : forall LA0 HA m m' d ps LA LBL, LAT LA0 HA m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> LAT LA0 HA m' d ps LA LBL.
  Proof.
    intros LA0 HA m m' d ps LA LBL [E X] AG _. split; [exact E|].
    eapply (lrx_frame srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame trep_fp); [exact X| exact AG].
  Qed.
  Lemma latP_vm : forall LA0 HA m d d' ps LA LBL, LAT LA0 HA m d ps LA LBL ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> LAT LA0 HA m d' ps LA LBL.
  Proof. intros LA0 HA m d d' ps LA LBL [E X] Eh Et Eb _. split; [exact E|]. eapply lrx_vm; eassumption. Qed.
  Lemma latP_clear : forall LA0 HA m d ps LA LBL i, LAT LA0 HA m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
    LAT LA0 HA m (hclr i d) (set_nthN i ps 0) LA LBL.
  Proof.
    intros LA0 HA m d ps LA LBL i [E X] NL. split; [exact E|]. rewrite nthN_nth in NL.
    pose proof (lrx_clear srep_def srep_inf trep tfp m d ps LA LBL HA (N.to_nat i) X NL) as R. rewrite N2Nat.id in R. rewrite set_nthN_set_nth. exact R.
  Qed.
  Lemma latP_file2 : forall LA0 HA m d ps LA LBL i kind o bs pv, LAT LA0 HA m d ps LA LBL -> (i < 16)%N -> nthN i (d_h d) h_empty = h_empty ->
    (kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs) -> 0 < pv < 2^64 -> bytes_at psegs m pv (to_bytes bs) ->
    (exists p A t, In (p, A, t) (pay_arena LA) /\ pv = A + 16 /\ 16 + zlength bs <= t) ->
    (forall j, (j < 16)%N -> j <> i -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> pv) ->
    forall (m0 : mem) (d0 : DS) ps0 LA0' LBL0 blk, LIBH HA m0 d0 ps0 LA0' LBL0 -> d_t d0 = d_t d -> LA = blk :: LA0' ->
    (forall a, pv <= a < pv + zlength bs -> ~ (PDSL_STATICS <= a < PDSL_STATICS + 88) /\ ~ in_block (lib_arena LA0') a) ->
    LAT LA0 HA m (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o; h_n := zlength bs |})) (set_nthN i ps pv) LA LBL.
  Proof.
    intros LA0 HA m d ps LA LBL i kind o bs pv [E X] Hi HE HK Hpv BY HB NW m0 d0 ps0 LA0' LBL0 blk H0 Et0 ELA FR. split; [exact E|].
    assert (FL : lr_file_stmt (LIBH HA)) by (eapply lrH_file; eassumption).
    exact (FL m d ps LA LBL i kind o bs pv X Hi HE HK Hpv BY HB NW m0 d0 ps0 LA0' LBL0 blk H0 Et0 ELA FR).
  Qed.
  Lemma lhP_frame : forall HA m m' d ps LA LBL, LIBH HA m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> LIBH HA m' d ps LA LBL.
  Proof. intros HA. eapply lrH_frame; eassumption. Qed.
  Lemma lhP_arena : forall HA m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b ->
    d_t d = d_t b -> d_blocks d = d_blocks b -> LIBH HA m b ps LA LBL -> LIBH HA m d ps ((p, A, n) :: LA) LBL.
  Proof. intros HA. eapply lrH_arena; eassumption. Qed.
  Lemma lhP_zstrm : forall HA m d ps LA LBL i o, LIBH HA m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
    lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  Proof. intros HA. eapply lrH_zstrm; eassumption. Qed.
  Lemma lhP_bytes : forall HA m d ps LA LBL i o bs, LIBH HA m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Proof. intros HA. eapply lrH_bytes; eassumption. Qed.
  (** opening the fixed-map invariant at its arena list (ORIGINAL: the band rides along) *)
  Lemma minvc_openOH : forall HA F (d : DS) st m c, MemInvPc (LIBH HA) hpP F d st m c -> exists LA0, MemInvPc (LAT LA0 HA) hpP F d st m c.
  Proof.
    intros HA F d st m c (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LX & REST).
    exists LA, LA, LBL, errv. split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact BAND|]. split; [exact CH|]. split; [exact SCR|].
    split; [exact HP|]. split; [split; [reflexivity| exact LX]| exact REST].
  Qed.
  Lemma latP_kinds : forall LA0 HA m d ps LA LBL e, LAT LA0 HA m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hpP (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Proof. intros LA0 HA m d ps LA LBL e [_ X] He. exact (lr_kinds_ok srep_def srep_inf trep tfp m d ps LA LBL e (ex_intro _ HA X) He). Qed.
  Lemma latP_zstrm : forall LA0 HA m d ps LA LBL i o, LAT LA0 HA m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
    lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  Proof. intros LA0 HA m d ps LA LBL i o [_ X] Hi Ho HL. exact (lr_zstrm_ok srep_def srep_inf trep tfp m d ps LA LBL i o (ex_intro _ HA X) Hi Ho HL). Qed.
  Lemma amkP_def : forall LA0 HA F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    kill_stmtP (LAT LA0 HA) hpP P_DEFLATE_END (zkillD_defP z ds) pv F i d.
  Proof. intros LA0 HA F d i z ds pv E. exact (AM_KILL_DEFX F d i z ds pv E LA0 HA). Qed.
  Lemma amkP_inf : forall LA0 HA F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    kill_stmtP (LAT LA0 HA) hpP P_INFLATE_END (zkillD_infP z st) pv F i d.
  Proof. intros LA0 HA F d i z st pv E. exact (AM_KILL_INFX F d i z st pv E LA0 HA). Qed.

  (** THE KEEP SITE WITH THE PUSHING STREAM'S CURSORS, at sp = SPF (r2: the post is the sites' keepO_postC_r2, whose cursor
      predicate is zs_curwR at the words of Z values, = ZRepLawsP.zs_curwP's text; 11-15: any [curs] that is zs_curwP at Z
      values, with its law CURS) *)
  Theorem keep_siteCO :
      forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block) (errv : word)
           (kind : Z) (bs : list Z) (psrc : Z) (bsrc : block) (slot : N) (o : DslZlib.zobj) (pv : Z)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F ->
      VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hpP (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
      arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIB m d (pws c) LA LBL ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
      bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
      stk psegs m (ac_lo F) (ac_sp F) ->
      dinv d -> d_pc d <= d_fe d ->
      (kind = K_RAW \/ kind = K_ZBUF) -> Forall (fun b => 0 <= b < 256) bs -> zlength bs < 2^63 ->
      bytes_at psegs m psrc (to_bytes bs) -> In bsrc (ac_lb F ++ LA ++ LBL) ->
      blk_addr bsrc + 16 <= psrc -> psrc + zlength bs <= blk_addr bsrc + blk_size bsrc ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      (* the pushing stream: a library stream in [slot] at word [pv] *)
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some o -> lib_payload (Some o) = true -> nthN slot (pws c) 0 = pv ->
      implM psegs (keepD raw_malloc raw_free kind bs d) st
        (keepO_postC_r2 LIB hpP F d m LA pv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (ac_sp F + P_V_OFF)) (wz kind) (wz psrc) (wz (zlength bs)) x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_KEEP_A) fc None m (seg_rom psegs)).
  Proof.
    intros F d st m c LA LBL errv kind bs psrc bsrc slot o pv x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST DI PCFE KO FB BL63 PBS INS BS1 BS2 RA2 FRM0
           SLT HPS LPS PWSL.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_KEEP_A in *. unfold wz in *.
    (* ==== the pushing stream at m: its z_stream block B, its cursor cells writable ==== *)
    pose proof LR as [HA0 LX0].
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    destruct (live_blkP m d (pws c) LA LBL HA0 (N.to_nat slot) o LX0 SLT' ltac:(rewrite <- (nthN_i16 slot (d_h d) h_empty); exact HPS) LPS)
      as (B & INBp & EPV & BSZ).
    rewrite <- (nthN_i16 slot (pws c) 0), PWSL in EPV.
    assert (INBL : In B LA) by (apply lib_arena_sub; exact INBp).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact INBL)) as (BR1 & BR2 & BR3 & BR4 & BR5).
    assert (CUR0 : exists ni ai no ao, ZRepLawsP.zs_curwP m pv ni ai no ao).
    { pose proof (lux_slot_rep LX0 (N.to_nat slot) SLT') as (_ & _ & R).
      rewrite <- (nthN_i16 slot (d_h d) h_empty), HPS, <- (nthN_i16 slot (pws c) 0), PWSL in R.
      destruct o as [bs0|bs0|z0 ds0|z0 ist0]; [discriminate LPS| discriminate LPS| |]; destruct R as [_ SR0]; [exact (SDC _ _ _ _ _ _ SR0)| exact (SIC _ _ _ _ _ _ SR0)]. }
    assert (WR0 : forall a, ZRepLawsP.cur_ivlP pv a -> wview psegs m (wa a) <> None).
    { destruct CUR0 as (ni0 & ai0 & no0 & ao0 & C0). exact (wview_of_curwP m pv ni0 ai0 no0 ao0 C0). }
    assert (CURIB : forall a, ZRepLawsP.cur_ivlP pv a -> 0 <= a < 2^64 /\ in_block (ac_lb F ++ LA) a).
    { intros a Ha. unfold ZRepLawsP.cur_ivlP in Ha. split; [lia|]. exists B. split; [apply in_or_app; right; exact INBL| lia]. }
    (* the statement's cursor conjunct from the writability of the entry's arena blocks *)
    assert (CURPOST : forall m', (forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None) ->
                        exists ni ai no ao : Z, zs_curwR m' pv (Z_to_bv 64 ni) (Z_to_bv 64 ai) (Z_to_bv 64 no) (Z_to_bv 64 ao)).
    { intros m' WRT. destruct (curw_of_wviewP m' pv ltac:(lia) ltac:(lia) ltac:(lia)) as (ni & ai & no & ao & C).
      { intros a Ha. destruct (CURIB a Ha) as [Ra IB]. exact (WRT a Ra IB (WR0 a Ha)). }
      exists (bv_unsigned ni), (bv_unsigned ai), (bv_unsigned no), (bv_unsigned ao).
      rewrite !MState.Z_to_bv_bv_unsigned. exact C. }   (* r2: zs_curwR is ZRepLawsP.zs_curwP's text *)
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
      destruct (pieces_belowL F d st m m1 [(ac_sp F - 48, ac_sp F)] c LA LBL errv (ac_sp F) AOK V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX
                  MU1 WM1 ltac:(unfold wbelow; repeat constructor; cbn; Lia.lia) ltac:(unfold P_V_OFF; Lia.lia))
        as (V1 & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & ERR1 & UP1 & UR1 & AUX1).
      assert (BAND1 : PCONSTS_any F m1)
        by (eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| |]; cbn [disjoint_from]; unfold P_BAND_OFF, P_PRIME_OFF;
            repeat split; try exact I; Lia.lia).
      assert (MC1 : MINVC F d st m1 c).
      { exists LA, LBL, errv.
        split; [exact V1|]. split; [exact REL|]. split; [exact WF|]. split; [exact BAND1|]. split; [exact CH1|]. split; [exact SCR1|]. split; [exact HP1|]. split; [exact LR1|].
        split; [exact AEF1|]. split; [exact SO1|]. split; [exact PAY1|]. split; [exact CFG1|].
        split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
        split; [exact ERR1|]. split; [exact UP1|]. split; [exact UR1|]. split; [exact MI1|]. split; [exact ST1| exact AUX1]. }
      assert (PR1 : presP F (winVP F) m m1).
      { eapply (presP_arm F st LA LBL m m1 _ []); [exact HP| exact AOK| exact MU1| exact WM1| | intros iv []].
        apply wpres_cons_stk; [Lia.lia| Lia.lia|]. apply wpres_nil. }
      assert (WRT1 : forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs m1 (wa a) <> None)
        by (intros a _ _ W; apply WM1; exact W).
      eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m1, c.
      split; [reflexivity|]. split; [exact FRM0|]. cbn [snd].
      split; [exact MC1|]. split; [exact PR1|].
      split; [exact DI|]. split; [apply mf_refl; [Lia.lia| exact PCFE]|].
      split; [exact WRT1|].
      split; [exact (CURPOST m1 WRT1)|].
      intros m'' MU WM MI CUR. apply cur_munch4_2 in MU.   (* r2: CUR is zs_curwR = zs_curwP's text *)
      destruct (minvc_cur_clear_liveO F d st m1 m'' c slot o pv AOK MC1 DI SLT HPS LPS PWSL MU WM MI CUR) as [MC'' PR''].
      split; [exact MC''| eapply presP_trans; [exact PR1| exact PR'']].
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
      (* route X on P: from here to dsl_hput at the entry's header map HA0 (the file law's          reads it) *)
      destruct (pieces_belowP (LIBH HA0) hpP (lhP_frame HA0) F d st m m1 [(ac_sp F - 48, ac_sp F)] c LA LBL errv (ac_sp F)
                  AOK V REL WF CH SCR HP LX0 AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX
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
      { eapply (zalloc_siteP (LIBH HA0) hpP (lhP_frame HA0) MALLOC F d st m1 c LA LBL errv (ac_sp F + -48) n' FR fc);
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
      (* keep fix A at m2: the entry's writable input / arena addresses stay writable *)
      assert (WRT2 : forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs m2 (wa a) <> None).
      { intros a Ra IB W. apply (proj2 (ZP2 a Ra (or_intror (or_intror (in_block_lb_laP (ac_lb F) LA LBL a IB)))
                                       ltac:(pose proof (blk_below_loP F st _ m a AOK HP (in_block_lb_laP (ac_lb F) LA LBL a IB)); unfold vwin_al; Lia.lia))).
        apply WM1. exact W. }
      destruct ok.
      2:{ (* ======== refused: q = NULL, nothing filed ======== *)
        destruct CASE as (Ed1 & Ea0 & V2 & CH2 & SCR2 & HP2 & LR2). subst d1 ra0. unfold wz.
        apply implM_prefix'.
        eapply (keep_nullP x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                  FR fc (ac_sp F) (ac_sp F + 520) kind psrc (ac_lo F) ltac:(Lia.lia)); [exact ST2| exact KF2| exact MI2|].
        intros m3 -> ST3. apply implMD_ret. apply evt_done.
        assert (MC2 : MINVC F d st1 m2 c).
        { exists LA, LBL, errv2.
          split; [exact V2|]. split; [exact REL|]. split; [exact WF|]. split; [exact BAND2|]. split; [exact CH2|]. split; [exact SCR2|]. split; [exact HP2|]. split; [exists HA0; exact LR2|].
          split; [exact AEF2|]. split; [exact SO2|]. split; [exact PAY2|]. split; [exact CFG2|].
          split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
          split; [exact ERR2|]. split; [exact UP2|]. split; [exact UR2|]. split; [exact MI2|]. split; [exact ST3| exact AUX2]. }
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m2, c.
        split; [reflexivity|]. split; [exact FRM0|]. cbn [snd].
        split; [exact MC2|]. split; [eapply presP_trans; [exact PR01| exact PR12]|].
        split; [exact DI|]. split; [apply mf_refl; [Lia.lia| exact PCFE]|].
        split; [exact WRT2|].
        split; [exact (CURPOST m2 WRT2)|].
        intros m'' MU WM MI CUR. apply cur_munch4_2 in MU.   (* r2: CUR is zs_curwR = zs_curwP's text *)
        destruct (minvc_cur_clear_liveO F d st1 m2 m'' c slot o pv AOK MC2 DI SLT HPS LPS PWSL MU WM MI CUR) as [MC'' PR''].
        split; [exact MC''| eapply presP_trans; [eapply presP_trans; [exact PR01| exact PR12]| exact PR'']]. }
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
      (* ... and from the pushing stream's block *)
      pose proof (fresh_apartP st1 (ac_lb F) LA LBL (p, A, 16 + n') B m2 HP2 ltac:(apply in_or_app; right; apply in_or_app; left; exact INBL)) as APB.
      cbn [blk_addr blk_size fst snd] in APB.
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
      assert (MC3 : MemInvPc (LIBH HA0) hpP F (zgrant d p (16 + n')) st1 m3 c2).
      { eapply (minvc_close_growP (LIBH HA0) hpP (lhP_frame HA0) (lhP_arena HA0) F d _ st st1 m1 m2 m3 [(A + 16, A + 16 + n')] c c2 LA LBL errv2 p A n' (ac_sp F - 48));
          first [ exact AOK| exact IB1| exact IB2| exact IB3| exact ZC| exact CH2| exact SCR2| exact HP2| exact LR2| exact BR| exact MU23| exact WM23| exact MI3| exact ST3
                | exact V3| exact REL2| exact WF2| exact EAR2| exact EHV2| exact G_ar| exact G_h| exact G_t| exact G_bl| exact G_pg| exact G_cf| exact G_sc| exact G_an
                | exact BAND3 | idtac ].
        all: try (clear - ALO; Lia.lia). all: try (clear - NR; Lia.lia).
        all: try (unfold wgrow; constructor; [cbn; right; right; clear; Lia.lia| constructor]).
        all: fail "grow side". }
      assert (PR23 : presP F (winVP F) m2 m3).
      { eapply (presP_heap_write F st1 LA LBL (p, A, 16 + n') m2 m3 (A + 16) n'); [exact AOK| exact HP2| cbn; Lia.lia| cbn; Lia.lia| exact MU23| exact WM23]. }
      assert (DI1 : dinv (zgrant d p (16 + n'))) by (apply zgrant_dinv; [exact DI| clear - NR; Lia.lia| exact LOK]).
      (* ==== dsl_hput(V, kind, A + 16, n') : hput_siteCP at sp = SPF, no frame, at the x form ==== *)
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
      assert (FRM3 : rw_cells psegs m3 (ac_sp F) []) by (apply rw_cells_nilK; clear - AL CE ALO AAB AB47; unfold P_TR_FRAME, ARM_STACK_P in *; Lia.lia).   (*      lia over the frame facts only (was 2.0 s) *)
      (* the x form at m3: the arena list is the grown chain; the facts the clear will need, read at hput's entry *)
      destruct (minvc_openOH HA0 F (zgrant d p (16 + n')) st1 m3 c2 MC3) as (LA3 & MC3x).   (* route X on P: at the entry's map HA0 *)
      pose proof MC3x as (LA3' & LBL3 & errv3 & _ & _ & _ & _ & CH3' & _ & HP3 & [ELA3' LX3] & _). subst LA3'.
      assert (ELA3 : LA3 = (p, A, 16 + n') :: LA) by exact (arena_chain_uniqCP _ _ _ _ _ CH3' CH3).
      assert (ND3 : List.NoDup (map fst (d_blocks (zgrant d p (16 + n'))))) by exact (proj2 (di_ids _ DI1)).
      assert (NT3 : forall a, fp_strm pv a -> tfp (d_t (zgrant d p (16 + n'))) LA3 HA0 a -> False).
      { intros a FS TF. refine (proj1 (proj2 (lux_apart_strm srep_def srep_inf trep tfp m3 (zgrant d p (16 + n')) (pws c2) LA3 LBL3 HA0 st1 (ac_lb F)
                                                (N.to_nat slot) a LX3 HP3 ND3 SLT' _ _)) TF).
        - rewrite G_h, <- (nthN_i16 slot (d_h d) h_empty), HPS. exact LPS.
        - rewrite PWS2, <- (nthN_i16 slot (pws c) 0), PWSL. exact FS. }
      eapply implMD_mono.
      { eapply (hput_siteCP (LAT LA3 HA0) hpP (latP_frame LA3 HA0) (latP_vm LA3 HA0) (latP_clear LA3 HA0) (LIBH HA0) (latP_file2 LA3 HA0) (latP_kinds LA3 HA0) (latP_zstrm LA3 HA0)
                  lr_hp_some_ok lr_hp_none_ok (zkillD_def raw_malloc raw_free) (zkillD_inf raw_malloc raw_free) (amkP_def LA3 HA0) (amkP_inf LA3 HA0)
                  F (zgrant d p (16 + n')) st1 m3 c2 kind (DslZlib.obj_of_kind kind COPY) COPY p (16 + n') (d_arena d) ((p, A, 16 + n') :: LA)
                  m d (pws c) LBL   (* route X on P: the          before the grant = keep's entry, at HA0 *)
                  (ac_sp F) []);
          first [ exact AOK| exact MC3x| exact DI1| exact CH3| exact FRM3| exact FBC| exact RA2| exact FRM0| exact LX0| exact (eq_sym G_t) | idtac ].
        all: try (cbn; clear; Lia.lia).
        all: try (clear - A16; Z.div_mod_to_equations; Lia.lia).
        all: try (unfold ARM_STACK_P, KILL_STACK_P; clear; Lia.lia).
        all: try (lazymatch goal with |- (_ = K_RAW /\ _) \/ (_ = K_ZBUF /\ _) =>   (*     speed: A_keepO's lemma, no cbn / tauto *)
                    exact (obj_of_kind_casesP kind COPY KO) end).
        all: try (exact G_ar).
        all: try (rewrite ZLC; clear; Lia.lia).
        all: try (pose proof (rw_cells_bytes_at _ _ _ _ DST3) as X; cbn [cells_bytes cbytes app] in X; rewrite app_nil_r in X; exact X).
        all: try (rewrite G_h, PWS2, EAR2; intros j ob Hj Hpj Hl;
                  exact (grow_victims_outside (LIBH HA0) (lhP_zstrm HA0) st1 (ac_lb F) m2 d c LA LBL p A (16 + n') LR2 HP2 j ob Hj Hpj Hl)).
        all: try (exact AR4k).
        all: try (rewrite G_h, PWS2, EAR2; intros j Hj Hn;
                  exact (grow_words_outside (LIBH HA0) (lhP_zstrm HA0) (lhP_bytes HA0) st1 (ac_lb F) m2 d c LA LBL p A (16 + n') LR2 HP2 ltac:(Lia.lia) j Hj Hn)).
        all: fail "hput side". }
      cbv beta. intros [vslot d2] st2 ms2 PO2.
      destruct PO2 as (ra4 & u0 & u1 & u2 & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & u3 & u4 & u5 & u6 & FR4 & fc4 & m4 & dk & c4
                       & -> & FRM04 & MC4 & FRc4 & PR34 & Eslot & KFR & DIK & Ed2 & DI2 & WMh & EPWS).
      apply implMD_ret. apply evt_done. cbn [snd].
      (* the graded frame: arena grew by one block, d_h / d_blocks moved, nothing mf sees *)
      assert (MF4 : mf 0 d d2).
      { assert (M1 : mf 0 d (zgrant d p (16 + n'))).
        { unfold zgrant. destruct d; constructor; dvcbn; cbn; try reflexivity; try (clear - PCFE; cbn in PCFE; Lia.lia); try Lia.lia.
          - exists []. reflexivity.
          - eexists [_]. reflexivity. }
        assert (M2 : mf 0 d (snd (u8D (zgrant d p (16 + n'))))) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact M1| apply prstep_mf; [apply u8D_prstep| rewrite G_pc, G_fe; exact PCFE]| Lia.lia| Lia.lia]).
        assert (MK : forall k dd h, mf k d dd -> mf k d (sd_h dd h)) by (intros k dd h M; destruct M; destruct dd; constructor; cbn in *; assumption).
        assert (MB : forall k dd x, mf k d dd -> mf k d (sd_blocks dd x)) by (intros k dd x M; destruct M; destruct dd; constructor; cbn in *; assumption).
        rewrite Ed2. apply MK. rewrite (kf_eq _ _ KFR). apply MB. unfold hclr. apply MK. exact M2. }
      (* keep fix A at m4 *)
      assert (WRT4 : forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs m4 (wa a) <> None).
      { intros a Ra IB W. apply (WMh a Ra (in_block_lb_growP (ac_lb F) LA (p, A, 16 + n') a IB)). apply WM23. exact (WRT2 a Ra IB W). }
      assert (PRE : presP F (winVP F) m m4).
      { eapply presP_trans; [exact PR01|]. eapply presP_trans; [exact PR12|]. eapply presP_trans; [exact PR23| exact PR34]. }
      eexists ra4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR4, fc4, m4, c4.
      split; [reflexivity|]. split; [exact FRM04|].
      split; [exact (MemInvPc_close srep_def srep_inf trep tfp F d2 st2 m4 c4 LA3 HA0 MC4)|]. split; [exact PRE|].
      split; [exact DI2|]. split; [exact MF4|].
      split; [exact WRT4|].
      split; [exact (CURPOST m4 WRT4)|].
      intros m'' MU WM MI CUR. apply cur_munch4_2 in MU.   (* r2: CUR is zs_curwR = zs_curwP's text *)
      (* the clear at m4: alive (vslot <> slot) or killed (vslot = slot), one argument *)
      assert (VS16 : (vslot < 16)%N)   (*      the mod bound in an empty context (was 3.4 s) *)
        by (rewrite Eslot; generalize (fst (u8D (zgrant d p (16 + n')))); intros x;
            repeat match goal with H : _ |- _ => clear H end; pose proof (Z.mod_pos_bound x 16 ltac:(lia)); lia).
      destruct (hput_d_factsP (zgrant d p (16 + n')) dk vslot (hput_e kind (DslZlib.obj_of_kind kind COPY) (zlength COPY)) KFR) as [DT2 DH2].
      rewrite <- Ed2 in DT2, DH2.
      assert (INB3 : In B (lib_arena LA3)).
      { rewrite ELA3. apply lib_arena_cons_in; [pose proof (lux_la3 LX0); Lia.lia| exact INBp]. }
      assert (NT4 : forall a, fp_strm pv a -> tfp (d_t d2) LA3 HA0 a -> False).
      { intros a FS TF. rewrite DT2 in TF. exact (NT3 a FS TF). }
      (* a slot holding pv after dsl_hput is the pushing stream's, kept: the filed slot holds the fresh block's word *)
      assert (ONLY4 : forall j, (j < 16)%nat -> h_p (nth j (d_h d2) h_empty) <> None -> nth j (pws c4) 0 = pv ->
                        lib_payload (h_p (nth j (d_h d2) h_empty)) = true).
      { intros j Hj Oj Ej. rewrite EPWS, PWS2 in Ej. rewrite DH2 in Oj |- *.
        rewrite <- (Nat2N.id j) in Ej, Oj |- *. rewrite <- nthN_i16 in Ej. rewrite <- nthN_i16 in Oj. rewrite <- nthN_i16.
        destruct (N.eq_dec (N.of_nat j) vslot) as [Ev|NEv].
        - exfalso. rewrite Ev, nthN_set_nthN_same in Ej by (rewrite (lux_ps16 LX0); Lia.lia).
          rewrite EAR2 in Ej. clear - Ej EPV APB BSZ NR. Lia.lia.
        - rewrite nthN_set_nthN_other in Ej by exact NEv. rewrite !nthN_set_nthN_other in Oj by exact NEv.
          rewrite !nthN_set_nthN_other by exact NEv.
          rewrite G_h in Oj |- *.
          destruct (N.eq_dec (N.of_nat j) slot) as [Es|NEs]; [rewrite Es, HPS; exact LPS|].
          exfalso. rewrite nthN_i16, Nat2N.id in Ej. rewrite nthN_i16, Nat2N.id in Oj.
          apply (lux_words_apart srep_def srep_inf trep tfp _ _ _ _ _ _ LX0 j (N.to_nat slot) Hj SLT' ltac:(intros X; apply NEs; rewrite X, N2Nat.id; reflexivity) Oj
                   ltac:(rewrite <- (nthN_i16 slot (d_h d) h_empty), HPS; discriminate)).
          rewrite Ej, <- (nthN_i16 slot (pws c) 0), PWSL. reflexivity. }
      destruct (minvc_cur_clearO F d2 st2 m4 m'' c4 LA3 HA0 B pv AOK MC4 DI2 INB3 EPV BSZ NT4 ONLY4 MU WM MI CUR) as [MC'' PR''].
      split; [exact MC''| eapply presP_trans; [exact PRE| exact PR'']].
  Qed.

  (** THE STATEMENT'S K_DEF FORM (plain arm 10's KEEP_CUR; r2: the site keep_cur_defO_stmt_r2) *)
  Theorem keep_cur_defO : keep_cur_defO_stmt_r2_stmt LIB hpP.
  Proof.
    unfold keep_cur_defO_stmt_r2_stmt.
    intros F d st m c LA LBL errv kind bs psrc bsrc slot z ds hn pv x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST DI PCFE KO FB BL63 PBS INS BS1 BS2 RA2 FRM0
           SLT NTH PWSL.
    exact (keep_siteCO
             F d st m c LA LBL errv kind bs psrc bsrc slot (ZO_def z ds) pv
             x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
             AOK V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST DI PCFE KO FB BL63 PBS INS BS1 BS2 RA2 FRM0
             SLT ltac:(rewrite NTH; reflexivity) eq_refl PWSL).
  Qed.

  (** THE STATEMENT'S K_INF FORM (plain arm 20's), the same site (r2: the site keep_cur_infO_stmt_r2) *)
  Theorem keep_cur_infO : keep_cur_infO_stmt_r2_stmt LIB hpP.
  Proof.
    unfold keep_cur_infO_stmt_r2_stmt.
    intros F d st m c LA LBL errv kind bs psrc bsrc slot z ist hn pv x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST DI PCFE KO FB BL63 PBS INS BS1 BS2 RA2 FRM0
           SLT NTH PWSL.
    exact (keep_siteCO
             F d st m c LA LBL errv kind bs psrc bsrc slot (ZO_inf z ist) pv
             x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
             AOK V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST DI PCFE KO FB BL63 PBS INS BS1 BS2 RA2 FRM0
             SLT ltac:(rewrite NTH; reflexivity) eq_refl PWSL).
  Qed.
End KeepCO.
