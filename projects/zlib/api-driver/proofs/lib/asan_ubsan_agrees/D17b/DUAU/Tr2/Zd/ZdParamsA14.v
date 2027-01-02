(*                                (                            ;                       assignment,           writer list; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdParamsA14.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DUA/Zd/ZdParamsA14.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   deflateParams, deflate and slide_hash are EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build.
   port_r4: no WARN / NAME / GONE line. retarget_r5: no image literal (output = port). Hand edits after the port (                       , then                       to            's A2 forms;     11-15 literals retarget_r5 leaves, to AU names): 5 x Z_to_bv 64 18446744073708690975; 5 x Z_to_bv 64       . Symbol
   plus offset only. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                  4 border Require(s) re-pointed at the twin's D17b/ texts, 37 line(s) changed; nothing else differs *)
(*              (               ),           , edition r0 of D17b/Both/DUA/Zd/ZdParamsA14.v (on             's word           relayed by
   team-lead: the class "half-moved pair", a numeral computed from a moved address is a hand's). BASE: the moved copy in
   trial tree tdl, md5                                   ONLY CHANGE: every 5 standing(s) of 18446744073708687359 (= 2^64 - 1 -       , the
   bitwise NOT of the PATCHED configuration_table        : the register of UBSan's `not a3,a2` row-pointer wrap check)
   -> 18446744073708690975 (= 2^64 - 1 -       , the NOT of         = AddrAU.d_configuration_table at 17b; the same
   registers already hold       ). Found by the tp3 build of ZdParamsA2 (l.209: the continuation's x24 read
   18446744073708687359, the machine's 18446744073708690975). *)
(*                     (                     , option A): `Require ZdSetDictA10` dropped; its one cited name srep_twin16A
   -> ZdParamsKitA.kitp_srep_twin16A (    local restate, statement word for word), 2 citations. Proof lines only. *)
(* BOTH-image text Both/DUA/Zd/ZdParamsA14.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT: none (+ 0x1e8 is + 0x228 by the laid both ZdParamsA6.apa_retA and ZdParamsA13.dp_swA). HAND EDITS (b5,           ), proof lines only: the frame's size (83 numbers, to 112); thirteen saved words (s10 and s11 too); the walk results apa_headA / apa_epiA cited in ZdParamsA1W; every machine state of the composition re-typed from the laid both statements (s0 = S, s1 = S + 200, s6 = the shadow of S + 196, s7 / s8 = the configuration table and its `not`, s3 = pv and s9 / s10 = level / strategy across deflate, the result code in a3 at the common exit, a3 = 0 at the switch's return). The template's comments below still name the ASan offsets and registers. *)
(*              (ASan deflateParams, part 14,           ): THE TOP, ZdParamsStmtA.deflateParams_stmtA (       's r3) over
   the inner deflate(strm, Z_BLOCK) as a Section premise (HKG : ZdDeflW4A.deflate_hkGA r1, which
   ZdDeflW4TopGA.deflate_hkGA_of discharges): U's ZdParamsU.deflateParams_stmtU_ok on this image. The entry
   (ZdParamsA1.apa_headA), the bad arguments (Z_STREAM_ERROR), + 0x144 (apa_cmpA), + 0x1c8 (apa_lfA), the no-flush
   switch (ZdParamsA13.dp_swA on the normalised twin) and the flush (apa_callA, HKG, apa_retA, then the error returns
   or dp_swA on the new state's twin).
   pc-inflate            (           the assembly taken from             's        skeleton): every branch, closed.
   Besides HKG, two named Section laws on the model's state after the inner flush, neither in deflate_hkGA's post:
   BS_ROOM_PA (strstart - block_start <= 2^61, as ZdSetDictA14's BS_ROOM_SDA; + 0x268 computes it in 64 bits) and
   AV0_PA (avail_in = 0, U's ZD_BLOCK conjunct, from DFACTS_GA's zpost_ok as ZdDeflBlockU.zd_block_of takes it;
   av0_of_dfactsP below proves it from ZdDeflW4TopGA's DFACTS_GA, copied word for word).
   r1 (pc-inflate,           (a)): ZdRepA r1's RDI conjunct. The input's dsk_rdi passes to the call's stream
   (ZdRdiStrmU.rdi_set_strm); the -2 / -5 returns read the result's from HKG (deflate_hkGA r2's srep_defA_hz); both
   switches take it from RDI_PSW_PA (r17g's text, ZdParamsA9.RDI_PSW17A). The switch's class-change facts: without the
   flush, D2's empty window (ZdParamsModelU.d2_window) and GSN_PA; after it, Params' own check and ZBLK0 (zblk0_ok) on the
   input, with GSN_PA in its first case. GSN_PA (the guard's fact on the input state) is the one input the guard
   settles. *)
(* Modified by Theorem Labs, 2026-12. Open the shared output condition at the model step. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Stream Require Result.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateGz DeflateHdrpDef DeflateParams.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FakeOkA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZDefKeepG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvBk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeqParamsU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.   (* patch C1 (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateInv.   (* patch C1: di_sn0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA1W. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsKitA.   (*               kitp_srep_twin16A, the     restate of ZdParamsKitA.kitp_srep_twin16A (                     ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdParamsModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStrmU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdZbTopU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit4A.   (*         rwin's two lemmas *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHzPswU.   (*               rdi_params_switch14 for deflateParams_stmtA_hk *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.

(** whether an address is outside a write set (decidable, for the keep below) *)
Lemma outside_decP : forall (W : list ivl) x, outside W x \/ ~ outside W x.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside]; [left; exact I|].
  destruct (IH x) as [H|H]; [| right; intros (_ & H'); exact (H H')].
  destruct (Z_le_gt_dec lo x) as [L1|L1]; [destruct (Z_lt_ge_dec x hi) as [L2|L2]|].
  - right. intros (N & _). apply N. lia.
  - left. split; [lia | exact H].
  - left. split; [lia | exact H].
Qed.

(** an address inside a write set lies in one of its intervals *)
Lemma not_outside_inP : forall (W : list ivl) x, ~ outside W x -> exists lo hi, In (lo, hi) W /\ lo <= x < hi.
Proof.
  induction W as [|[lo hi] W IH]; intros x H; cbn [outside] in H; [exfalso; exact (H I)|].
  destruct (Z_le_gt_dec lo x) as [L1|L1]; [destruct (Z_lt_ge_dec x hi) as [L2|L2]|].
  - exists lo, hi. split; [left; reflexivity | lia].
  - destruct (outside_decP W x) as [O|O]; [exfalso; apply H; split; [lia | exact O]|].
    destruct (IH x O) as (lo' & hi' & I & R). exists lo', hi'. split; [right; exact I | exact R].
  - destruct (outside_decP W x) as [O|O]; [exfalso; apply H; split; [lia | exact O]|].
    destruct (IH x O) as (lo' & hi' & I & R). exists lo', hi'. split; [right; exact I | exact R].
Qed.

(** outside a write set whose every interval's points are outside another *)
Lemma outside_coverP : forall (Wa Wb : list ivl) x,
  (forall lo hi, In (lo, hi) Wa -> lo <= x < hi -> ~ outside Wb x) -> outside Wb x -> outside Wa x.
Proof.
  induction Wa as [|[lo hi] Wa IH]; intros Wb x H O; cbn [outside]; [exact I|].
  split; [intros R; exact (H lo hi (or_introl eq_refl) R O)|].
  apply (IH Wb); [intros lo' hi' I R; exact (H lo' hi' (or_intror I) R) | exact O].
Qed.

Lemma fkk_transP : forall W LB (m1 m2 m3 : mem),
  FrameA.fk_keep_out W LB m1 m2 -> FrameA.fk_keep_out W LB m2 m3 -> FrameA.fk_keep_out W LB m1 m3.
Proof. intros W LB m1 m2 m3 H1 H2 a Ha NW K. rewrite (H2 a Ha NW K). exact (H1 a Ha NW K). Qed.

Lemma in_franges_appP : forall (A B : list (Z * Z)) x, MemRel.in_franges A x -> MemRel.in_franges (A ++ B) x.
Proof.
  induction A as [|[u v] A IH]; intros B x H; cbn [MemRel.in_franges app] in *; [destruct H|].
  destruct H as [H|H]; [left; exact H | right; exact (IH B x H)].
Qed.

Lemma in_franges_app_orP : forall (A B : list (Z * Z)) x,
  MemRel.in_franges (A ++ B) x -> MemRel.in_franges A x \/ MemRel.in_franges B x.
Proof.
  induction A as [|[u v] A IH]; intros B x H; cbn [MemRel.in_franges app] in *; [right; exact H|].
  destruct H as [H|H]; [left; left; exact H|]. destruct (IH B x H) as [H'|H']; [left; right; exact H' | right; exact H'].
Qed.

(** the stream's (start, length) rows, row by row *)
Lemma flat_map_forallP : forall (P : Z * Z -> Prop) (L : N -> option ablk3) ids,
  (forall b blk, In b ids -> L b = Some blk -> P (snd (fst blk), snd blk)) ->
  Forall P (flat_map (fun b => match L b with Some blk => [(snd (fst blk), snd blk)] | None => [] end) ids).
Proof.
  intros P L ids H. apply Forall_forall. intros r Hr. apply in_flat_map in Hr as (b & Hb & Hr).
  destruct (L b) as [blk|] eqn:Eb; [destruct Hr as [<-|[]]; exact (H b blk Hb Eb) | destruct Hr].
Qed.

(** a point of the stream's rows is the z_stream's or a block's (LibRepA's fp_strmA / fp_blksA) *)
Lemma rngs_fpP : forall (L : N -> option ablk3) pv ds a,
  MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.strm_rngsA L pv ds) a ->
  LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a.
Proof.
  intros L pv ds a H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.strm_rngsA in H.
  cbn [MemRel.in_franges] in H. destruct H as [H|H]; [left; exact H | right].
  revert H. generalize (LibRepA.def_blksA ds) as ids. intros ids.
  induction ids as [|b ids IH]; intros H; cbn [flat_map] in H; [destruct H|].
  apply in_franges_app_orP in H. destruct H as [H|H].
  - destruct (L b) as [blk|] eqn:Eb; cbn [MemRel.in_franges] in H; [|destruct H].
    destruct H as [H|[]]. exists b, blk. split; [left; reflexivity | split; [exact Eb | exact H]].
  - destruct (IH H) as (b' & blk' & I & E & R). exists b', blk'. split; [right; exact I | split; [exact E | exact R]].
Qed.

(** a window's shadow range over a shorter length *)
Lemma wsr_subP : forall RNG P n n', CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> 0 <= n' <= n ->
  CalleeF6a.win_shad_rng RNG P n'.
Proof.
  intros RNG P n n' H HP Hn. unfold CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad in *.
  eapply rng_sub; [exact H | lia |].
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(** the twin's keys and scalars a DEQs pair shares (one lemma, so the big contexts below never run deq_eq) *)
Lemma deq_keysP : forall s1 s2, DEQs s1 s2 ->
  ds_self_blk s2 = ds_self_blk s1 /\ ds_window_blk s2 = ds_window_blk s1 /\ ds_prev_blk s2 = ds_prev_blk s1
  /\ ds_head_blk s2 = ds_head_blk s1 /\ ds_pending_buf_blk s2 = ds_pending_buf_blk s1
  /\ ds_w_size s2 = ds_w_size s1 /\ ds_hash_size s2 = ds_hash_size s1
  /\ ds_block_start s2 = ds_block_start s1 /\ ds_strstart s2 = ds_strstart s1 /\ ds_lookahead s2 = ds_lookahead s1
  /\ ds_matches s2 = ds_matches s1 /\ ds_level s2 = ds_level s1.
Proof. intros s1 s2 DQ. repeat split; ZdTwinU.deq_eq DQ. Qed.

(** a callee's agree_out set as a munch write set (the same rows as intervals) *)
Definition ivlsP (F : list (Z * Z)) : list ivl := map (fun r => (fst r, fst r + snd r)) F.

Lemma munch_of_agreeP : forall F (m m' : mem), MemRel.agree_out F m m' -> munch (ivlsP F) m m'.
Proof.
  intros F m m' AG x O. apply AG. intros Hin. clear AG. revert O Hin. generalize (bv_unsigned x) as a. intros a O Hin.
  induction F as [|[u v] F IH]; cbn [ivlsP map MemRel.in_franges outside fst snd] in *; [exact Hin|].
  destruct O as (O1 & O2). destruct Hin as [H|H]; [exact (O1 H) | exact (IH O2 H)].
Qed.

(** a range each row ends below or starts above is disjoint from the rows' intervals *)
Lemma disj_ivlsP : forall F A n, Forall (fun r => fst r + snd r <= A \/ A + n <= fst r) F -> disjoint_from (ivlsP F) A n.
Proof.
  induction F as [|[u v] F IH]; intros A n H; [exact I|].
  apply Forall_cons_iff in H as (H1 & H2). cbn [fst snd] in H1.
  unfold ivlsP. cbn [map disjoint_from fst snd]. split; [lia | exact (IH A n H2)].
Qed.

(** the shadow of a client range apart from the fake region misses rows of client memory and the fake region's
    shadow (deflate's agree_out rows) *)
Lemma shad_clientP : forall (F : list (Z * Z)) af A n,
  Forall (fun r => fst r + snd r <= SHB \/ HIGHMEM_LO <= fst r \/ r = (shadow_of af, AFake_iface.FAKESZ / 8)) F ->
  af mod 8 = 0 -> 0 <= af -> 0 <= A -> 0 < n -> A + n <= 2 ^ 47 ->
  (A + n <= af \/ af + AFake_iface.FAKESZ <= A) ->
  disjoint_from (ivlsP F) (shadow_of A) (Z.of_nat (nshz A n)).
Proof.
  intros F af A n HF F8 F0 A0 N0 AN AP. apply disj_ivlsP. eapply Forall_impl; [| exact HF].
  intros [u v] H. cbn [fst snd] in *.
  assert (NZ : Z.of_nat (nshz A n) = (A + n - 1) / 8 - A / 8 + 1).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (A / 8 <= (A + n - 1) / 8) by (apply Z.div_le_mono; lia). rewrite Z2Nat.id by lia. reflexivity. }
  rewrite NZ. unfold shadow_of in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  unfold AFake_iface.FAKESZ, SHB, HIGHMEM_LO in *.
  destruct H as [H|[H|H]].
  - left. Z.div_mod_to_equations. lia.
  - right. Z.div_mod_to_equations. lia.
  - injection H as -> ->. Z.div_mod_to_equations. lia.
Qed.

(** all-zero shadow, and a slice's facts, across a write set that misses the range's shadow (A_uwbodyF.shz_munch's
    form) *)
Lemma shz0_munchP : forall W (m m' : mem) P len, shz0 psegs m P len -> munch W m m' ->
  disjoint_from W (shadow_of P) (Z.of_nat (nshz P len)) -> shz0 psegs m' P len.
Proof.
  intros W m m' P len H MU D. unfold shz0, u8ro in *. eapply bytes_at_transport; [exact H | exact MU |].
  rewrite repeat_length. exact D.
Qed.

Lemma shz_munchP : forall W (m m' : mem) P len, 0 <= P -> 0 < len -> shz psegs m P len -> munch W m m' ->
  disjoint_from W (shadow_of P) (Z.of_nat (nshz P len)) -> shz psegs m' P len.
Proof.
  intros W m m' P len P0 L0 (r & RL & U) MU D. exists r. split; [exact RL|]. unfold u8ro in *.
  eapply bytes_at_transport; [exact U | exact MU |]. unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
  assert (N1 : (1 <= nshz P len)%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
  replace (Nat.pred (nshz P len) + 1)%nat with (nshz P len) by lia. exact D.
Qed.

Lemma slice_munchP : forall RNG (m m' : mem) W A k,
  ZdStmtA.slice_okA RNG m A k -> munch W m m' -> wmono psegs m m' ->
  (forall P n, A <= P -> P + n <= A + k -> 0 < n -> disjoint_from W (shadow_of P) (Z.of_nat (nshz P n))) ->
  ZdStmtA.slice_okA RNG m' A k.
Proof.
  intros RNG m m' W A k H MU WM HW P n H1 H2 H3.
  destruct (H P n H1 H2 H3) as (SZ & (AM & NB & RLO & RHI & R1 & R2 & R3 & R4 & SW) & RG & WS).
  assert (PB : 0 <= P /\ P + n <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AM; lia).
  split; [exact (shz_munchP W m m' P n (proj1 PB) H3 SZ MU (HW P n H1 H2 H3))|].
  split; [| exact (conj RG WS)].
  split; [exact AM|]. split; [exact NB|]. exists RLO, RHI. split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
  split; [exact R4|]. unfold ShadowWrA.shw in *. exact (wr_at_transport psegs m m' _ _ SW WM).
Qed.

(** a grant of a block apart from the fake region is apart from it *)
Lemma grant_fakeP : forall hdr (L : N -> option ablk3) ids b ptr n AL, 0 <= hdr ->
  ZRepA.grant_atA hdr L b ptr n -> In b ids ->
  (forall b blk, In b ids -> L b = Some blk -> ZdParamsStmtA.fake_apartA AL (snd (fst blk)) (snd blk)) ->
  ptr + n <= ABase.al_fake AL \/ ABase.al_fake AL + AFake_iface.FAKESZ <= ptr.
Proof.
  intros hdr L ids b ptr n AL H0 (blk & Eb & Ep & En) Hb HF. pose proof (HF b blk Hb Eb) as Hf.
  unfold ZdParamsStmtA.fake_apartA in Hf. lia.
Qed.

(** two grants of one block are at one place *)
Lemma grant_sameP : forall hdr (L : N -> option ablk3) b p1 p2 n1 n2,
  ZRepA.grant_atA hdr L b p1 n1 -> ZRepA.grant_atA hdr L b p2 n2 -> p1 = p2.
Proof. intros hdr L b p1 p2 n1 n2 (blk & E & P & _) (blk' & E' & P' & _). rewrite E in E'. injection E' as <-. lia. Qed.

(** a block row of the stream as an interval of blk_ivlsA *)
Lemma in_ivls_blkP : forall (L : N -> option ablk3) ids u v,
  In (u, v) (ivlsP (flat_map (fun b => match L b with Some blk => [(snd (fst blk), snd blk)] | None => [] end) ids)) ->
  In (u, v) (ZdDeflRepA.blk_ivlsA L ids).
Proof.
  intros L ids u v I. unfold ivlsP in I. apply in_map_iff in I as ([a n] & E & I). cbn [fst snd] in E.
  apply in_flat_map in I as (b & Hb & I). unfold ZdDeflRepA.blk_ivlsA. apply in_flat_map. exists b. split; [exact Hb|].
  destruct (L b) as [blk|]; [| destruct I]. destruct I as [I|[]]. injection I as <- <-. rewrite <- E. left. reflexivity.
Qed.

(** the stream's (start, length) rows as intervals lie in its (lo, hi) rows *)
Lemma strm_out_ivlsP : forall (L : N -> option ablk3) pv ds x, outside (ZdStmtA.strm_ivlsA L pv ds) x ->
  outside (ivlsP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.strm_rngsA L pv ds)) x.
Proof.
  intros L pv ds x O. apply (outside_coverP _ (ZdStmtA.strm_ivlsA L pv ds)); [| exact O].
  intros u v I R O'. unfold ZdStmtA.strm_ivlsA in O'. cbn [outside] in O'. destruct O' as (O1 & O2).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.strm_rngsA, ivlsP in I. cbn [map] in I.
  destruct I as [E|I].
  - injection E as <- <-. cbn [fst snd] in R. exact (O1 R).
  - exact (ZdLiftKitA.outside_inA _ _ _ _ O2 (in_ivls_blkP L _ u v I) R).
Qed.

(** deflate's agree_out rows (the stream, the output, its stack, the fake region and its shadow) lie in
    deflateParams' write set *)
Lemma w2_weakP : forall (L : N -> option ablk3) pv ds outp oc spz lo AL x, lo <= spz - 112 - 32768 ->
  outside ((ZdStmtA.strm_ivlsA L pv ds ++ [(outp, outp + oc)] ++ ZdParamsStmtA.fake_ivlsA AL) ++ [(lo, spz)]) x ->
  outside (ivlsP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.strm_rngsA L pv ds
                  ++ [(outp, oc); (spz - 112 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.DEFL_STACK_A,
                                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.DEFL_STACK_A)]
                  ++ FrameA.fake_out AL)) x.
Proof.
  intros L pv ds outp oc spz lo AL x LS O.
  apply ZdLiftKitA.outside_appA in O as [O1 O4]. apply ZdLiftKitA.outside_appA in O1 as [O1 O23].
  apply ZdLiftKitA.outside_appA in O23 as [O2 O3].
  unfold ivlsP. rewrite !map_app.
  apply ZdLiftKitA.outside_app_introA; [exact (strm_out_ivlsP L pv ds x O1)|].
  unfold ZdParamsStmtA.fake_ivlsA in O3. unfold FrameA.fake_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.DEFL_STACK_A.
  cbn [map fst snd outside app] in *.
  destruct O2 as (O2 & _). destruct O3 as (O3a & O3b & _). destruct O4 as (O4 & _).
  split; [exact O2|]. split; [intros R; apply O4; lia|]. split; [exact O3a|]. split; [exact O3b | exact I].
Qed.

(** the output buffer gains an empty first chunk (U's ZdParamsU.dp_CB0_cons on this image) *)
Lemma CB0_consP : forall (m : mem) a n l, rw_cells psegs m a [CB n l] -> rw_cells psegs m a [CB 0 []; CB n l].
Proof.
  intros m a n l H. apply A_ckitF.rw_cons; [| replace (a + Z.of_nat (csize (CB 0 []))) with a by (cbn; lia); exact H].
  pose proof H as ((_ & B) & W). pose proof W as (W0 & W1 & _).
  split; [split|].
  - cbn. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [cells_size csize]. split; [lia|]. split; [cbn in *; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

(** the cursors across a write set apart from the z_stream *)
Lemma cursors_munchP : forall W (m m' : mem) pv ni ai no ao,
  ZdDeflRepA.zs_cursorsA m pv ni ai no ao -> munch W m m' -> wmono psegs m m' -> disjoint_from W pv 112 ->
  ZdDeflRepA.zs_cursorsA m' pv ni ai no ao.
Proof.
  intros W m m' pv ni ai no ao (C1 & C2 & C3 & C4) MU WM D.
  unfold ZdDeflRepA.zs_cursorsA in *.
  split; [|split; [|split]];
    (eapply rw_cells_transport; [eassumption | exact MU | exact WM |]); cbn [cells_size csize];
    (apply (ZdLiftKitA.disj_subA W pv 112 _ _ D); clear; lia).
Qed.

(** the code's function-pointer compare is the model's cfg_func compare *)
Lemma cfg_func_eqP : forall a b,
  DeflPremA.cfg_funcA a = DeflPremA.cfg_funcA b <-> DeflateParams.cfg_func a = DeflateParams.cfg_func b.
Proof.
  intros a b. unfold DeflPremA.cfg_funcA, DeflateParams.cfg_func.
  destruct (a =? 0), (a <=? 3), (b =? 0), (b <=? 3); split; intros H;
    first [reflexivity | exfalso; cbv in H; discriminate].
Qed.

(** a range the output's points (and the byte below it) all miss lies on one side of it *)
Lemma disj_ptsP : forall lo hi A n, 0 <= n -> lo < hi ->
  (forall a, A - 1 <= a < A + n -> ~ (lo <= a < hi)) -> A + n <= lo \/ hi <= A.
Proof.
  intros lo hi A n Hn Hlh H.
  destruct (Z_le_gt_dec (A + n) lo) as [E|E]; [left; exact E|].
  destruct (Z_le_gt_dec hi A) as [E2|E2]; [right; exact E2|]. exfalso.
  destruct (Z_le_gt_dec lo A) as [E3|E3].
  - destruct (Z.eq_dec n 0) as [E4|E4]; [apply (H (A - 1)); lia | apply (H A); lia].
  - apply (H lo); lia.
Qed.

(** a grant of one of the stream's blocks: inside a live block, inside the stream's (start, length) rows and its
    (lo, hi) rows, and every point of it in fp_blksA *)
Lemma grant_factsP : forall hdr (L : N -> option ablk3) pv ds b ptr n LBk, 0 <= hdr ->
  ZRepA.grant_atA hdr L b ptr n -> In b (LibRepA.def_blksA ds) ->
  (forall b blk, In b (LibRepA.def_blksA ds) -> L b = Some blk ->
     In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LBk) ->
  (exists bk, In bk LBk /\ ABase.ab_addr bk <= ptr /\ ptr + n <= ABase.ab_addr bk + ABase.ab_size bk)
  /\ (forall x, ptr <= x < ptr + n -> MemRel.in_franges (ZdParamsStmtA.strm_rngsA L pv ds) x)
  /\ (forall x, ptr <= x < ptr + n -> ~ outside (ZdStmtA.strm_ivlsA L pv ds) x)
  /\ (forall x, ptr <= x < ptr + n -> LibRepA.fp_blksA L (LibRepA.def_blksA ds) x).
Proof.
  intros hdr L pv ds b ptr n LBk H0 G Hb HB.
  pose proof G as (blk & Eb & Ep & En).
  split; [|split; [|split]].
  - exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk). split; [exact (HB b blk Hb Eb)|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock. cbn [ABase.ab_addr ABase.ab_size]. lia.
  - intros x Hx. unfold ZdParamsStmtA.strm_rngsA. cbn [MemRel.in_franges]. right.
    assert (IN : In (snd (fst blk), snd blk)
                   (flat_map (fun b0 => match L b0 with Some blk0 => [(snd (fst blk0), snd blk0)] | None => [] end)
                      (LibRepA.def_blksA ds))).
    { apply in_flat_map. exists b. split; [exact Hb|]. rewrite Eb. left. reflexivity. }
    revert IN. generalize (flat_map (fun b0 => match L b0 with Some blk0 => [(snd (fst blk0), snd blk0)] | None => [] end)
                              (LibRepA.def_blksA ds)).
    intros l IN. induction l as [|[u v] l IH]; [destruct IN|]. cbn [MemRel.in_franges].
    destruct IN as [E|IN]; [injection E as E1 E2; left; lia | right; exact (IH IN)].
  - intros x Hx O. destruct (ZdDeflRepA.grant_in_blkA hdr L _ b ptr n H0 Hb G) as (lo' & hi' & IN & L1 & L2 & _).
    unfold ZdStmtA.strm_ivlsA in O. cbn [outside] in O. destruct O as (_ & O).
    exact (ZdLiftKitA.outside_inA _ _ _ _ O IN ltac:(lia)).
  - intros x Hx. destruct (ZdDeflRepA.grant_in_blkA hdr L _ b ptr n H0 Hb G) as (_ & _ & _ & _ & _ & PT).
    destruct (PT x Hx) as (b' & blk' & Hb' & Eb' & Hr). exists b', blk'. split; [exact Hb'|]. split; [exact Eb'|].
    exact Hr.
Qed.

(** a table's shadow fact across a write set that misses the shadow band *)
Local Ltac shz_trP BF MU :=
  match goal with
  | H : shz0 _ ?m ?P ?n |- shz0 _ ?m' ?P ?n =>
      exact (A_u32.shz0_munch _ _ m m' P n ltac:(apply Z.leb_le; reflexivity) ltac:(apply Z.leb_le; reflexivity)
               ltac:(apply Z.ltb_lt; reflexivity) BF H MU)
  | H : shz _ ?m ?P ?n |- shz _ ?m' ?P ?n =>
      exact (A_u32.shz_munch _ _ m m' P n ltac:(apply Z.leb_le; reflexivity) ltac:(apply Z.leb_le; reflexivity)
               ltac:(apply Z.ltb_lt; reflexivity) BF H MU)
  end.

(** r1: the header record's extra field is bytes (ZBLK0's BYX premise): head_repA's obuf_cellsA *)
Lemma byx_of_trepP : forall (m : mem) t (LA : list ablk3) HA id, ZtRepA.trepA m t LA HA ->
  Forall (fun b => 0 <= b < 256)
    (match gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) id) with Some l => l | None => [] end).
Proof.
  intros m t LA HA id (_ & _ & HR & _). induction HR as [|[i h] l HH HR IH]; cbn [DslZlib.hd_lookup].
  - constructor.
  - destruct (i =? id); [| exact IH].
    destruct HH as (_ & _ & EX & _). unfold ZtRepA.obuf_cellsA in EX.
    destruct (gzh_extra h) as [l'|]; [| constructor]. destruct EX as (_ & _ & _ & _ & _ & _ & _ & FB). exact FB.
Qed.

Section Top.
Context {rc : runConstT}.
Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
Hypothesis HKG : ZdDeflW4A.deflate_hkGA AI ZRepA.HKA_FA.
(** the block_start room after the inner flush (+ 0x268 computes strstart - block_start in 64 bits): the same law as
    ZdSetDictA14's BS_ROOM_SDA, a named Section hypothesis until srep_defA carries a block_start bound (U's BS_ROOM) *)
Hypothesis BS_ROOM_PA : forall (m : word -> option byte) L HA pv z ds, ZdRepA.srep_defA m L HA pv z ds ->
  ds_strstart ds - ds_block_start ds <= 2^61.
(** the inner flush at next_in = NULL leaves avail_in = 0 in the model (U's ZD_BLOCK conjunct, which
    ZdDeflBlockU.zd_block_of takes from the twin's zpost_ok): DFACTS_GA's premises at inb = [], flush = Z_BLOCK; the
    deflate_hkGA post does not carry it. r2 (g-residue,           ): + the extra field's bytes when gzhead <> 0
    (ZdZbTopU.zblk0_ok's BYX; W4's dfactsGA_WG takes it), so ZdParamsAv0I.av0_paI closes it *)
Hypothesis AV0_PA : forall za zf hdr (m : word -> option byte) (L : N -> option ablk3) HA pv z ds gzh oc,
  ZdRepA.srep_defA_hz za zf hdr m L HA pv z ds -> DeflateHdrpDef.HDRP gzh ds ->
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
     /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= ZIface.zlength l)) ->
  (ds_gzhead ds <> 0 -> Forall (fun b => 0 <= b < 256) (match gzh_extra gzh with Some l => l | None => [] end)) ->
  0 <= oc < 2^31 -> ZArmsD.dslp_deflate_bad gzh ds 0 oc Z_BLOCK = false ->
  cs_avail_in (ds_strm (fst (DeflateGz.deflate_gm gzh ds (mkZCall [] oc z) Z_BLOCK))) = 0.
(** r1 (ZdRepA r1's RDI conjunct,          ): the switch keeps the RDI text, at             's r17g text
    (ZdParamsA9.RDI_PSW17A, word for word ZdRdiStmtU.RDI_PARAMS_SWITCH of         ) *)
Hypothesis RDI_PSW_PA : ZdParamsA9.RDI_PSW17A.
(** r1: the guard's fact on deflateParams' INPUT state (                   ): a class change to level 0 at a block
    boundary with nothing looked ahead finds no symbols. Guard C' / C gives it by refusing the other calls; under A it
    is SN0. It is the switch's one input the guard settles *)
(* patch C1 (       ): GSN_PA PROVED from C1 not refusing and DI's di_sn0 (ZdParamsU's gsn_okU at srep_defA) *)
Lemma GSN_PA : forall (m : word -> option byte) (L : N -> option ablk3) HA pv z ds level strategy,
  ZdRepA.srep_defA m L HA pv z ds -> ZArmsD.dslp_params_d2 ds level strategy = false ->
  ZArmsD.dslp_params_c1 ds level strategy = false -> 0 <= strategy <= Z_FIXED ->
  (negb (strategy =? ds_strategy ds)
   || negb (DeflateParams.cfg_func (ZdParamsA1.lvlA level) =? DeflateParams.cfg_func (ds_level ds))) = true ->
  ZdParamsA1.lvlA level = 0 -> ds_strstart ds = ds_block_start ds -> ds_lookahead ds = 0 -> ds_sym_next ds = 0.
Proof.
  intros m L HA pv z ds level strategy SR _ PC STR _ L0 SB LA.
  destruct (ZArmsD.c1_false_sym ds level strategy PC STR L0 SB LA) as [LV|SN]; [| exact SN].
  destruct SR as (ds' & _ & _ & _ & _ & _ & RD). destruct RD as (_ & D0 & DG & _).
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G|G].
  - destruct (D0 G) as [_ I]. exact (DeflateInv.di_sn0 _ _ _ _ I LV).
  - destruct (DG G) as ((DI1 & _) & _). destruct DI1 as [_ I]. pose proof (DeflateInv.di_sn0 _ _ _ _ I) as S0.
    assert (E : ds_level (ZdRdiDefU.r_hn ds) = ds_level ds /\ ds_sym_next (ZdRdiDefU.r_hn ds) = ds_sym_next ds)
      by (unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_zb, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg;
          destruct (ZdRdiDefU.r_hz ds); destruct ds; split; reflexivity).
    destruct E as (E1 & E2). change (ds_level (ZdRdiDefU.r_hn ds) = 0 -> ds_sym_next (ZdRdiDefU.r_hn ds) = 0) in S0.
    rewrite E1, E2 in S0. exact (S0 LV).
Qed.

(** off the stream and the output, the live blocks and the fake frames' shadow keep their bytes when the call writes
    only them and the stack above ATOP (the blocks end at ATOP, the fake frames' shadow lies below HighMem) *)
Lemma fkk_munchP : forall (Wk : list (Z * Z)) (Wm : list ivl) AL RNG st LBk (m m' : mem),
  AM.AHEAP AI AL RNG st LBk m -> munch Wm m m' ->
  (forall x, 0 <= x < 2 ^ 64 -> ~ outside Wm x -> MemRel.in_franges Wk x \/ ATOP + 4096 <= x) ->
  FrameA.fk_keep_out Wk LBk m m'.
Proof.
  intros Wk Wm AL RNG st LBk m m' HP MU HW a Ha NW K.
  apply MU. rewrite unsigned_lit by lia.
  destruct (outside_decP Wm a) as [O|O]; [exact O|]. exfalso.
  destruct (HW a Ha O) as [I|T]; [exact (NW I)|].
  pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL0.
  destruct K as [(b & Hb & B1 & B2) | (a' & (cls & A & n & Hf & F1 & F2) & Ea)].
  - pose proof (AM.AI_block_bounds AI _ _ _ _ _ b HP Hb) as (_ & _ & E). lia.
  - pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HP Hf) as (E0 & _ & E). cbn [ABase.ab_addr ABase.ab_size] in E0, E.
    subst a. unfold shadow_of, SHB in T. rewrite Z.shiftr_div_pow2 in T by lia. change (2 ^ 3) with 8 in T.
    unfold ABase.AIMG_HI in E0. Z.div_mod_to_equations. lia.
Qed.

Theorem deflateParams_stmtA_ok : ZdParamsStmtA.deflateParams_stmtA AI.
Proof.
  unfold ZdParamsStmtA.deflateParams_stmtA.
  unfold Result.output, Result.prefix. cbv beta iota zeta delta [ZIface.zlength].
  intros RNG L HA LA t m AL st LBk F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 lo pv level strategy outp oc z ds junk
    SR TR (MI & RTC & ST & SPL & LIH & LHM & SP47 & SP16 & SSH & RA2 & FRM) SAP (RI & RS & RF & RV & RB) DCF
    CUR OBUF OCR OB0 OBI OBS OBM OBA OSL LVL STG GUARD D2G PCP TRF HDP NXL LAS HP LBA FAK FAM FA8 SPT ATL TPE RST RSHS
    RIM RIS SSW TTS CKT PVB BLB PVF BLF OLB OFK LAB LAF GZI.
  unfold ZdStmtA.stk_apartA in SAP.
  unfold ZdParamsStmtA.PARAMS_STACK_A in SPL, SSH, RF, SSW.
  set (spz := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
  set (gzh := DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) in *.
  (* the twin at its witnesses *)
  pose proof SR as SR0.
  destruct SR0 as (X & DQ & (S & p & gh & SA) & R4x & R4y & R4z & RD).
  pose proof (conj R4x (conj R4y R4z)) as R4. clear R4x R4y R4z.
  pose proof R4 as (R4a & (CHK & MTR0 & _) & _).
  assert (EST : ds_status X = ds_status ds) by ZdTwinU.deq_eq DQ.
  destruct (deq_keysP _ _ DQ) as (ESB & EWB & EPB & EHB & EPBB & EWSZ & EHSZ & _).
  assert (ESG : ds_strategy X = ds_strategy ds) by ZdTwinU.deq_eq DQ.
  assert (ELV : ds_level X = ds_level ds) by ZdTwinU.deq_eq DQ.
  assert (ELF : ds_last_flush X = ds_last_flush ds) by ZdTwinU.deq_eq DQ.
  assert (EMT : ds_matches X = ds_matches ds) by ZdTwinU.deq_eq DQ.
  assert (EWZ : ds_w_size X = ds_w_size ds) by ZdTwinU.deq_eq DQ.
  assert (EBV : ds_bi_valid X = ds_bi_valid ds) by ZdTwinU.deq_eq DQ.
  assert (EPN : ds_pending X = ds_pending ds) by ZdTwinU.deq_eq DQ.
  assert (EPBS : ds_pending_buf_size X = ds_pending_buf_size ds) by ZdTwinU.deq_eq DQ.
  assert (EDB : LibRepA.def_blksA X = LibRepA.def_blksA ds) by exact (ZdLiftKitA.def_blksA_deq _ _ DQ).
  assert (EIV : ZdStmtA.strm_ivlsA L pv X = ZdStmtA.strm_ivlsA L pv ds)
    by (unfold ZdStmtA.strm_ivlsA; rewrite EDB; reflexivity).
  assert (CHKX : deflateStateCheck X = false) by (unfold deflateStateCheck; rewrite EST; exact CHK).
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdModelU.deflateStateCheck_false X) CHKX) as SOK.
  assert (H0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbn; unfold A_hookStmt.HOOK_HDR_A; lia).
  assert (ZA : 0 < ZRepA.hka_za ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZALLOC; lia).
  assert (ZF : 0 < ZRepA.hka_zf ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZFREE; lia).
  set (za := ZRepA.hka_za ZRepA.HKA_FA) in *. set (zf := ZRepA.hka_zf ZRepA.HKA_FA) in *.
  set (hdr := ZRepA.hka_hdr ZRepA.HKA_FA) in *.
  rewrite <- EIV in SAP.
  (* the representation's parts *)
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof ZS as ZS0.
  destruct ZS0 as (CST & CZA & CZF & _ & _ & _ & _ & _ & _ & _ & ZTI & ZTO & _ & ZDT & PV0 & PV8 & PVH).
  pose proof DI as DI0.
  destruct DI0 as (_ & LVR & BVR & _ & POR & POP & _ & _ & _ & _ & SIH & S47 & SAM & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & STI & STA & _ & _).
  rewrite PS in STI, STA.
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof BL as BL0. destruct BL0 as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & IW & IP & IH & IB).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH). specialize (IB bb EBB).
  pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0.
  change ZdRepA.DS_SIZE_A with 5968 in GS, AP0.
  cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & _).
  apply Forall_cons_iff in AV as [AVS _]. cbn [fst snd] in AVS.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IS GS) as KS.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IW GW) as KW.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IP GP) as KP.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IH GH) as KH.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IB GB) as KB.
  assert (KV : pv >= spz \/ pv + 112 <= lo).
  { unfold ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [SV _]. cbn [fst snd] in SV. exact SV. }
  (* the slices *)
  rewrite <- EDB in RB.
  pose proof (ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ S _ H0 GS IS RB) as SLS.
  destruct (ZdLiftKit2A.slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
  destruct (ZdLiftKit2A.slice_atA RNG m pv 112 RV ltac:(clear; lia)) as (_ & _ & RgV & WsV).
  destruct WR as (WRS & _ & _ & _ & _ & _).
  change ZdRepA.DS_SIZE_A with 5968 in WRS.
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAM; unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  (* the entry's premises *)
  assert (GEO : ZdParamsA1.apaA_geo spz lo pv S).
  { unfold ZdParamsA1.apaA_geo. pose proof STA as STAu.
    unfold amem_rng, SHB in SAM, STAu |- *.
    split; [clear - SPL; lia|]. split; [exact SP16|]. split; [exact SP47|]. split; [clear - SPL LHM; lia|].
    split; [exact PV0|]. split; [exact PV8|]. split; [exact STAu|]. split; [clear - KV; lia|].
    split; [exact S0|]. split; [exact S8|]. split; [exact SAM|]. split; [clear - KS; lia|].
    split; [clear - AVS; lia|]. split; [exact SIH|]. split; [exact STI | exact LIH]. }
  assert (FP : ZdParamsA1.apaA_fp RNG spz pv S).
  { unfold ZdParamsA1.apaA_fp.
    split; [exact RI|]. split; [apply (rng_sub RNG (spz - (112 + 32768)) (112 + 32768)); [exact RF | clear; lia | clear; lia]|].
    split; [exact RgV|].
    split; [exact (ZdLiftKitA.wsr_shadowA RNG pv 112 WsV ltac:(clear - PV0; lia) PV8 ltac:(clear; lia) eq_refl)|].
    split; [exact RgS|].
    exact (ZdLiftKitA.wsr_shadowA RNG S 5968 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl). }
  assert (ZSc : rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)]).
  { apply A_ckitF.rw_cons; [exact CST|]. cbn [csize].
    apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact CZA]; clear; lia|]. cbn [csize].
    eapply A_ckitF.rw_at_eq; [| exact CZF]; clear; lia. }
  pose proof (DS6a.ds6a_strm _ _ _ _ SC) as C0. pose proof (DS6a.ds6a_status _ _ _ _ SC) as C8s.
  rewrite PS in C0.
  assert (SCc : rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (ds_status X))]).
  { apply A_ckitF.rw_cons.
    - rewrite <- (Z.add_0_r S) at 1.
      apply A_ckitF.rw_of_cell8; [exact C0 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                | clear - S0; lia | clear - SB0; lia].
    - cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
        [exact C8s | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
        clear; lia. }
  pose proof SH as (SHZ & SHS & _). rewrite PS in SHZ. change ZdRepA.DS_SIZE_A with 5968 in SHS.
  (* the entry *)
  match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
  apply (ZdParamsA1W.apa_headA RNG F fc spz lo pv S QQ m za zf (ds_status X) level strategy
           ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           GEO FP ST MI RTC ZSc SCc SHZ SHS ZA ZF SOK LVL STG).
  - (* the arguments out of range: Z_STREAM_ERROR, only the frame written *)
    intros m1 y5 y11 y15 y16 y17 MU1 WM1 MI1 RT1 ST1 BAD.
    unfold QQ. rewrite <- ESP.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.dpm_bad gzh ds _ level strategy _ CHK eq_refl
               ltac:(unfold ZdParamsA1.lvlA in BAD; clear - BAD; lia)).
    cbv beta iota. cbn [zr_strm zr_output zr_rc zret_of_cs]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.zs_call_oc.
    replace (cs_output (cstrm_of_call (mkZCall [] oc z))) with (@nil Z) by reflexivity.
    assert (BF1 : forall x, SHB <= x < HIGHMEM_LO -> outside [(spz - 112, spz)] x).
    { intros x Hx. cbn [outside]. clear - Hx LHM SPL. unfold SHB, HIGHMEM_LO in *. split; [lia | exact I]. }
    assert (DF1 : forall A n, (A >= spz \/ A + n <= lo) -> disjoint_from [(spz - 112, spz)] A n).
    { intros A n H. cbn [disjoint_from]. clear - H SPL. split; [lia | exact I]. }
    unfold ZdStmtA.zd_retA.
    exists y5, t1, t2, y11, (Z_to_bv 64 strategy), (Z_to_bv 64 (-2)), (Z_to_bv 64 (pv + 56)), y15, y16, y17, t3, t4, t5, t6, fc, m1.
    change (bv_unsigned sp) with spz.
    split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_STREAM_ERROR; clear; lia|].
    split.
    { eapply munch_weaken; [| exact MU1]. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [_ Hx2].
      cbn [outside] in Hx2 |- *. destruct Hx2 as (Hl & _). clear - Hl SPL. split; [lia | exact I]. }
    split; [exact WM1|]. split; [exact MI1|]. split; [exact RT1|]. split; [exact ST1|].
    split.
    { unfold stk_shz0, ZdParamsStmtA.PARAMS_STACK_A in SSH |- *.
      exact (A_u32.shz0_munch psegs [(spz - 112, spz)] m m1 (spz - (112 + 32768)) (112 + 32768)
               ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear - SP47; lia) ltac:(clear; lia)
               BF1 SSH MU1). }
    assert (SH1 : ZdRepA.dsk_shA m1 X S p)
      by exact (ZdLiftKitA.dsk_shA_munchA m m1 _ X X S p SH MU1 BF1 DI DZ eq_refl eq_refl eq_refl eq_refl).
    pose proof (ZdLiftKitA.srep_keepA za zf hdr m m1 L HA pv z X S p gh [(spz - 112, spz)] SA MU1 WM1
                  (DF1 _ _ KV) (DF1 _ _ KS) (DF1 _ _ KW) (DF1 _ _ KP) (DF1 _ _ KH) (DF1 _ _ KB) SH1) as SA1.
    split.
    { exact (ZdParamsA9.srep_defA_tw za zf hdr m1 L HA pv z _ _ S p gh
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.deqs_set_strm ds X (cstrm_of_call (mkZCall [] oc z)) DQ) R4
               (ZdRdiStrmU.rdi_set_strm ds z _ RD)
               (ZdLiftKitA.srep_set_strmA za zf hdr m1 L HA pv z X S p gh _ SA1)). }
    split.
    { cbn [length Z.of_nat]. rewrite Z.add_0_r, Z.sub_0_r.
      exact (cursors_munchP [(spz - 112, spz)] m m1 pv 0 0 outp oc CUR MU1 WM1 (DF1 _ _ KV)). }
    split.
    { exists junk. cbn [length Z.of_nat]. rewrite Z.sub_0_r. change (Stdio.to_bytes []) with (@nil byte).
      apply CB0_consP.
      eapply rw_cells_transport; [exact OBUF | exact MU1 | exact WM1 |].
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. apply DF1. clear - OBS. lia. }
    split; [cbn [length Z.of_nat]; lia|]. split; [constructor|].
    split; [exact (ZdHdrpU.HDRP_hpk gzh _ ds eq_refl HDP)|].
    split.
    { apply (AM.AI_frame AI AL RNG st LBk m m1 [(spz - 112, spz)] HP MU1 WM1).
      constructor; [| constructor]. unfold AM.aclient_range, AM.aclient_app_range. left. left. cbn [fst snd].
      clear - ATL SPL SP47. lia. }
    apply (fkk_munchP _ [(spz - 112, spz)] AL RNG st LBk m m1 HP MU1).
    intros x Hx O. right. cbn [outside] in O.
    destruct (Z_le_gt_dec (spz - 112) x) as [H1|H1]; [clear - H1 ATL SPL; lia|].
    exfalso. apply O. split; [lia | exact I].
  - (* on to + 0x144 *)
    intros m0 j y5 y17 MU0 WM0 MI0 RT0 ST0 FR0 STR NLR.
    set (nl := ZdParamsA1.lvlA level) in *.
    (* the frame's writes [sp - 112, sp) at m0 *)
    assert (BF0 : forall x, SHB <= x < HIGHMEM_LO -> outside [(spz - 112, spz)] x).
    { intros x Hx. cbn [outside]. clear - Hx LHM SPL. unfold SHB, HIGHMEM_LO in *. split; [lia | exact I]. }
    assert (DF0 : forall A n, (A >= spz \/ A + n <= lo) -> disjoint_from [(spz - 112, spz)] A n).
    { intros A n H. cbn [disjoint_from]. clear - H SPL. split; [lia | exact I]. }
    assert (LOW0 : forall x, 0 <= x < AddrAU.img_hi -> outside [(spz - 112, spz)] x).
    { intros x Hx. cbn [outside]. clear - Hx LIH SPL. split; [lia | exact I]. }
    assert (SH0 : ZdRepA.dsk_shA m0 X S p)
      by exact (ZdLiftKitA.dsk_shA_munchA m m0 _ X X S p SH MU0 BF0 DI DZ eq_refl eq_refl eq_refl eq_refl).
    pose proof (ZdLiftKitA.srep_keepA za zf hdr m m0 L HA pv z X S p gh [(spz - 112, spz)] SA MU0 WM0
                  (DF0 _ _ KV) (DF0 _ _ KS) (DF0 _ _ KW) (DF0 _ _ KP) (DF0 _ _ KH) (DF0 _ _ KB) SH0) as SAm0.
    pose proof (ZdParamsA10.dcfg_munchA m m0 _ DCF MU0 LOW0 BF0) as DCF0.
    pose proof DCF0 as (RO0 & SZC0).
    pose proof SAm0 as (_ & _ & _ & _ & _ & _ & SC0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WR0 & _ & _ & _).
    destruct WR0 as (WRS0 & _). change ZdRepA.DS_SIZE_A with 5968 in WRS0.
    assert (MS0 : MemRel.mapped m0 S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS0 | right; exact SIH]).
    pose proof SH0 as (_ & SHS0 & _). change ZdRepA.DS_SIZE_A with 5968 in SHS0.
    pose proof (ZdReset2A1.drA_ms_rwA m0 S p X gh SC0 MS0 ltac:(clear - S0; lia) ltac:(clear - S47; lia)) as CMS0.
    assert (ZSc0 : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)]).
    { eapply rw_cells_transport; [exact ZSc | exact MU0 | exact WM0 |]. cbn [cells_size csize].
      apply (ZdLiftKitA.disj_subA _ pv 112 _ _ (DF0 _ _ KV)); clear; lia. }
    assert (SSH0 : stk_shz0 psegs m0 spz (112 + 32768)).
    { unfold stk_shz0 in SSH |- *.
      exact (A_u32.shz0_munch psegs [(spz - 112, spz)] m m0 (spz - (112 + 32768)) (112 + 32768)
               ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear - SP47; lia) ltac:(clear; lia)
               BF0 SSH MU0). }
    pose proof FP as (_ & _ & _ & _ & _ & RSS).
    destruct R4a as (SGR & LFR & _).
    (* sizes, placement and apartness of the state's struct, head and prev *)
    pose proof DZ as (WBR & HBR & EWS & _ & EHS & _ & _ & _ & _ & _ & EPL & EHL & _ & _).
    assert (WSP : 512 <= ds_w_size X)
      by (rewrite EWS; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; [clear; lia | exact (proj1 WBR)]).
    assert (HSP : 256 <= ds_hash_size X)
      by (rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; [clear; lia | exact (proj1 HBR)]).
    assert (WP : 0 < ds_w_size ds) by (rewrite <- EWZ; clear - WSP; lia).
    pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HIP & _ & AMP & _ & HIHd & _
                      & AMH & _).
    pose proof AP as AP1. unfold ZdRepA.dsk_apartA in AP1. change ZdRepA.DS_SIZE_A with 5968 in AP1.
    cbn [ZdRepA.all_apartA] in AP1. destruct AP1 as (AV1 & _). rewrite !Forall_cons_iff in AV1. cbn [fst snd] in AV1.
    destruct AV1 as (AVS1 & AVW1 & AVP1 & AVH1 & AVB1 & _).
    (* the stream's grants: the struct's, head's, prev's *)
    assert (ISd : In (ds_self_blk X) (LibRepA.def_blksA ds)) by (rewrite <- EDB; exact IS).
    assert (IHd : In bh (LibRepA.def_blksA ds)) by (rewrite <- EDB; exact IH).
    assert (IPd : In bp (LibRepA.def_blksA ds)) by (rewrite <- EDB; exact IP).
    destruct (grant_factsP hdr L pv ds _ _ _ LBk H0 GS ISd BLB) as (GFS1 & GFS2 & GFS3 & GFS4).
    destruct (grant_factsP hdr L pv ds _ _ _ LBk H0 GH IHd BLB) as (GFH1 & GFH2 & GFH3 & GFH4).
    destruct (grant_factsP hdr L pv ds _ _ _ LBk H0 GP IPd BLB) as (GFP1 & GFP2 & GFP3 & GFP4).
    (* the frame's write: the heap, the keep, the cursors and the output at m0 *)
    pose proof (AM.AI_frame AI AL RNG st LBk m m0 [(spz - 112, spz)] HP MU0 WM0
                  ltac:(constructor; [| constructor]; unfold AM.aclient_range, AM.aclient_app_range; left; left;
                        cbn [fst snd]; clear - ATL SPL SP47; lia)) as HP0.
    assert (FK0 : FrameA.fk_keep_out (ZdParamsStmtA.strm_rngsA L pv ds ++ [(outp, oc)]) LBk m m0).
    { apply (fkk_munchP _ [(spz - 112, spz)] AL RNG st LBk m m0 HP MU0).
      intros x Hx O. right. cbn [outside] in O.
      destruct (Z_le_gt_dec (spz - 112) x) as [H1|H1]; [clear - H1 ATL SPL; lia|].
      exfalso. apply O. split; [clear - H1; lia | exact I]. }
    pose proof (cursors_munchP [(spz - 112, spz)] m m0 pv 0 0 outp oc CUR MU0 WM0 (DF0 _ _ KV)) as CUR0.
    assert (OBUF0 : rw_cells psegs m0 outp [CB (Z.to_nat oc) junk]).
    { eapply rw_cells_transport; [exact OBUF | exact MU0 | exact WM0 |].
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (clear - OCR; lia). apply DF0. clear - OBS. lia. }
    assert (RSTK : rng RNG lo (spz - lo))
      by (apply (rng_sub RNG lo (ABase.al_top AL - lo)); [exact RST | clear; lia | clear - SPT; lia]).
    pose proof (ZdLiftKitA.slice_munchA RNG m m0 _ _ _ (ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ _ _ H0 GH IH RB)
                  MU0 WM0 BF0) as SLH0.
    pose proof (ZdLiftKitA.slice_munchA RNG m m0 _ _ _ (ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ _ _ H0 GP IP RB)
                  MU0 WM0 BF0) as SLP0.
    assert (SSK0 : stk_shz0 psegs m0 (spz - 112) Callee6a.AM_STK).
    { unfold stk_shz0, Callee6a.AM_STK in SSH0 |- *.
      apply (ShadowKitA.shz0_sub psegs m0 (spz - (112 + 32768)) (112 + 32768));
        [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia
        | exact SSH0]. }
    (* the switch's write set (dp_swA's), its points, and what it keeps.
                        , zlib 1.4: with the slid cell (S + 5960, S + 5964) slide_hash / CLEAR_HASH store *)
    set (Wsw := [(p_head p, p_head p + 2 * ds_hash_size X); (p_prev p, p_prev p + 2 * ds_w_size X);
                 (S + 5960, S + 5964); (S + 5928, S + 5932); (S + 152, S + 212); (lo, spz)]).
    assert (INSW : forall x, ~ outside Wsw x ->
              (p_head p <= x < p_head p + 2 * arr_len (ds_head X)) \/ (p_prev p <= x < p_prev p + 2 * arr_len (ds_prev X))
              \/ (S <= x < S + 5968) \/ (lo <= x < spz)).
    { intros x O. destruct (not_outside_inP Wsw x O) as (u & v & I & R). unfold Wsw in I. cbn [In] in I.
      destruct I as [E|[E|[E|[E|[E|[E|[]]]]]]]; injection E as E1 E2; subst u v.
      - left. clear - R EHL. lia.
      - right. left. clear - R EPL. lia.
      - right. right. left. clear - R. lia.
      - right. right. left. clear - R. lia.
      - right. right. left. clear - R. lia.
      - right. right. right. clear - R. lia. }
    assert (OUTW : forall x,
              outside ((ZdStmtA.strm_ivlsA L pv ds ++ [(outp, outp + oc)] ++ ZdParamsStmtA.fake_ivlsA AL) ++ [(lo, spz)]) x ->
              outside ([(spz - 112, spz)] ++ Wsw) x).
    { intros x O. apply ZdLiftKitA.outside_appA in O as [O1 O2]. apply ZdLiftKitA.outside_appA in O1 as [O1 _].
      cbn [outside] in O2. destruct O2 as (O2 & _).
      apply (outside_coverP _ (ZdStmtA.strm_ivlsA L pv ds)); [| exact O1].
      intros u v I R. unfold Wsw in I. cbn [In app] in I.
      destruct I as [E|[E|[E|[E|[E|[E|[E|[]]]]]]]]; injection E as E1 E2; subst u v.
      - exfalso. apply O2. clear - R SPL. lia.
      - apply GFH3. clear - R EHL. lia.
      - apply GFP3. clear - R EPL. lia.
      - apply GFS3. clear - R. lia.
      - apply GFS3. clear - R. lia.
      - apply GFS3. clear - R. lia.
      - exfalso. apply O2. clear - R. lia. }
    assert (SWP : forall (mS m' : mem) ni ai no ao (cs : list cell),
              AM.AHEAP AI AL RNG st LBk mS -> munch Wsw mS m' -> wmono psegs mS m' ->
              ZdDeflRepA.zs_cursorsA mS pv ni ai no ao -> rw_cells psegs mS outp cs -> Z.of_nat (cells_size cs) = oc ->
              rt_cellsA mS -> stk_shz0 psegs mS spz (112 + 32768) ->
              AM.AHEAP AI AL RNG st LBk m'
              /\ FrameA.fk_keep_out (ZdParamsStmtA.strm_rngsA L pv ds ++ [(outp, oc)]) LBk mS m'
              /\ ZdDeflRepA.zs_cursorsA m' pv ni ai no ao /\ rw_cells psegs m' outp cs
              /\ rt_cellsA m' /\ stk_shz0 psegs m' spz (112 + 32768)).
    { intros mS m' ni ai no ao cs HPS MUS WMS CURS OBS' SZ RTS SSHS.
      split; [|split; [|split; [|split; [|split]]]].
      - apply (AM.AI_frame AI AL RNG st LBk mS m' Wsw HPS MUS WMS).
        unfold Wsw.
        constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]]];
          unfold AM.aclient_range, AM.aclient_app_range; cbn [fst snd].
        + right. left. destruct GFH1 as (bk & Ib & B1 & B2). exists bk. split; [exact Ib | clear - B1 B2 EHL; lia].
        + right. left. destruct GFP1 as (bk & Ib & B1 & B2). exists bk. split; [exact Ib | clear - B1 B2 EPL; lia].
        + right. left. destruct GFS1 as (bk & Ib & B1 & B2). exists bk. split; [exact Ib | clear - B1 B2; lia].
        + right. left. destruct GFS1 as (bk & Ib & B1 & B2). exists bk. split; [exact Ib | clear - B1 B2; lia].
        + right. left. destruct GFS1 as (bk & Ib & B1 & B2). exists bk. split; [exact Ib | clear - B1 B2; lia].
        + left. left. clear - ATL SPL SP47. lia.
      - apply (fkk_munchP _ Wsw AL RNG st LBk mS m' HPS MUS).
        intros x Hx O. destruct (INSW x O) as [R|[R|[R|R]]].
        + left. apply in_franges_appP. exact (GFH2 x R).
        + left. apply in_franges_appP. exact (GFP2 x R).
        + left. apply in_franges_appP. exact (GFS2 x R).
        + right. clear - R ATL. lia.
      - apply (cursors_munchP Wsw mS m' pv ni ai no ao CURS MUS WMS).
        unfold Wsw. cbn [disjoint_from].
        repeat split; try exact I; clear - AVS1 AVP1 AVH1 KV EHL EPL SPL; lia.
      - eapply rw_cells_transport; [exact OBS' | exact MUS | exact WMS |]. rewrite SZ.
        assert (DH : outp + oc <= p_head p \/ p_head p + 2 * arr_len (ds_head X) <= outp).
        { apply disj_ptsP; [clear - OCR; lia | clear - EHL HSP; lia | intros a Ha R; exact (proj2 (OBA a Ha) (GFH4 a R))]. }
        assert (DPv : outp + oc <= p_prev p \/ p_prev p + 2 * arr_len (ds_prev X) <= outp).
        { apply disj_ptsP; [clear - OCR; lia | clear - EPL WSP; lia | intros a Ha R; exact (proj2 (OBA a Ha) (GFP4 a R))]. }
        assert (DSs : outp + oc <= S \/ S + 5968 <= outp).
        { apply disj_ptsP; [clear - OCR; lia | clear; lia | intros a Ha R; exact (proj2 (OBA a Ha) (GFS4 a R))]. }
        unfold Wsw. cbn [disjoint_from].
        repeat split; try exact I; clear - DH DPv DSs OBS EHL EPL; lia.
      - apply (A_dkitF.rt_cellsA_hiW Wsw mS m' RTS MUS WMS).
        unfold Wsw.
        constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]]];
          cbn [fst]; clear - HIP HIHd SIH LIH; lia.
      - unfold stk_shz0 in SSHS |- *.
        apply (A_u32.shz0_munch psegs Wsw mS m' (spz - (112 + 32768)) (112 + 32768)
                 ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear - SP47; lia) ltac:(clear; lia));
          [| exact SSHS | exact MUS].
        intros x Hx. unfold Wsw. cbn [outside].
        unfold amem_rng in AMP, AMH, SAM. unfold SHB, HIGHMEM_LO in *.
        repeat split; try exact I; clear - Hx AMP AMH SAM LHM SPL EHL EPL; lia. }
    (* the switch on the call's state (no flush): the normalised twin's dp_swA *)
    assert (NOFL : forall (x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x25 x26 x27 x28 x29 x30 x31 : word),
              ((strategy = ds_strategy ds /\ DeflateParams.cfg_func (ds_level ds) = DeflateParams.cfg_func nl)
               \/ ds_last_flush ds = -2) ->
              evtF psegs RNG QQ
                (MState.MS (mkR ra (Z_to_bv 64 (spz - 112)) gp tp x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 (S + 200)) x10
                         (Z_to_bv 64 nl) (Z_to_bv 64 strategy) x13 x14 x15 x16 x17
                         (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880) (Z_to_bv 64 (shadow_of (S + 200)))
                         (Z_to_bv 64 (shadow_of (S + 196))) (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (AddrAU.f_deflateParams + 0x228)) fc None m0 (seg_rom psegs))).
    { intros x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x25 x26 x27 x28 x29 x30 x31 NF.
      unfold QQ.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.dpm_noflush gzh ds _ level strategy nl CHK eq_refl NLR STR NF).
      cbv beta iota. cbn [zr_strm zr_output zr_rc zret_of_cs]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.zs_call_oc.
      replace (cs_output (cstrm_of_call (mkZCall [] oc z))) with (@nil Z) by reflexivity.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.deqs_twin16 ds X DQ WP) as DQY.
      pose proof (ZdParamsKitA.kitp_srep_twin16A za zf hdr m0 L HA pv z X S p gh SAm0) as SAY0.
      pose proof (ZdLiftKitA.srep_set_strmA za zf hdr m0 L HA pv z _ S p gh (cstrm_of_call (mkZCall [] oc z)) SAY0)
        as SAY.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.deqs_set_strm ds (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 X) (cstrm_of_call (mkZCall [] oc z)) DQY) as DQC.
      pose proof SAY as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZY & _ & _ & _ & _ & _ & _ & _ & _ & DIY & _).
      pose proof (ZdParamsA9.shape0A _ _ S p DQC DZY DIY) as SHC.
      set (Y := set_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 X) (cstrm_of_call (mkZCall [] oc z))) in *.
      assert (EHY : arr_len (ds_head Y) = arr_len (ds_head X)) by reflexivity.
      assert (EPY : arr_len (ds_prev Y) = arr_len (ds_prev X)) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16_len X).
      assert (EWY : arr_len (ds_window Y) = arr_len (ds_window X)) by reflexivity.
      assert (EBY : arr_len (ds_pending_buf Y) = arr_len (ds_pending_buf X)) by reflexivity.
      eapply (ZdParamsA13.dp_swA RNG F fc za zf hdr m0 L HA pv z Y S p gh lo spz nl strategy j _
                ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                ra gp tp x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x25 x26 x27 x28 x29 x30 x31
                SAY ltac:(clear - SPL; lia) SP16 SP47 LHM RI RS RSTK RgS RSS
                ltac:(rewrite EHY; exact SLH0) ltac:(rewrite EPY; exact SLP0)
                ltac:(clear - KS; lia) ltac:(rewrite EHY; clear - KH; lia) ltac:(rewrite EPY; clear - KP; lia)
                ltac:(clear - KV; lia) ltac:(rewrite EWY; clear - KW; lia) ltac:(rewrite EBY; clear - KB; lia)
                ST0 SSK0 MI0 RT0 FR0 DCF0 NLR ltac:(clear - STR; lia)
                ltac:(intros i Hi; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.head16 _ _ DQY); rewrite EHY, EHL in Hi; exact Hi)
                ltac:(intros i _; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16_range X i))
                ltac:(change (ds_matches Y) with (ds_matches X); rewrite EMT; exact MTR0)).
      intros m' y5' y6' y7' y11' y14' y15' y16' y17' y28' y29' y30' y31' MU' WM' MI' ST' SA'.
      cbv beta. rewrite <- ESP.
      destruct (SWP m0 m' 0 0 outp oc [CB (Z.to_nat oc) junk] HP0 MU' WM' CUR0 OBUF0
                  ltac:(cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by (clear - OCR; lia); reflexivity)
                  RT0 SSH0)
        as (HPm & FKm & CURm & OBm & RTm & SSHm).
      unfold ZdStmtA.zd_retA.
      exists y5', y6', y7', y11', (Z_to_bv 64 strategy), (Z_to_bv 64 0), y14', y15', y16', y17', y28', y29', y30', y31', fc, m'.
      change (bv_unsigned sp) with spz.
      split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; clear; lia|].
      split.
      { eapply munch_weaken; [exact OUTW|].
        apply (munch_trans _ m m0 m').
        - eapply munch_weaken; [| exact MU0]. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [Hx _]. exact Hx.
        - eapply munch_weaken; [| exact MU']. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [_ Hx]. exact Hx. }
      split; [exact (wmono_trans psegs m m0 m' WM0 WM')|]. split; [exact MI'|]. split; [exact RTm|].
      split; [exact ST'|].
      split; [unfold ZdParamsStmtA.PARAMS_STACK_A; exact SSHm|].
      (* r1: the RDI text across the switch; a class change here is D2's empty window plus the guard's fact *)
      assert (CCn : (negb (strategy =? ds_strategy (set_strm ds (cstrm_of_call (mkZCall [] oc z))))
                     || negb (DeflateParams.cfg_func nl
                              =? DeflateParams.cfg_func (ds_level (set_strm ds (cstrm_of_call (mkZCall [] oc z)))))) = true ->
                    ds_strstart (set_strm ds (cstrm_of_call (mkZCall [] oc z)))
                    = ds_block_start (set_strm ds (cstrm_of_call (mkZCall [] oc z)))
                    /\ ds_lookahead (set_strm ds (cstrm_of_call (mkZCall [] oc z))) = 0
                    /\ (nl = 0 -> ds_sym_next (set_strm ds (cstrm_of_call (mkZCall [] oc z))) = 0)).
      { change (ds_strategy (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_strategy ds).
        change (ds_level (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_level ds).
        change (ds_strstart (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_strstart ds).
        change (ds_block_start (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_block_start ds).
        change (ds_lookahead (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_lookahead ds).
        change (ds_sym_next (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_sym_next ds).
        intros CH. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.d2_window ds level strategy D2G NLR STR NF CH) as (W1 & W2).
        split; [exact W1|]. split; [exact W2|].
        intros L0. exact (GSN_PA m L HA pv z ds level strategy SR D2G PCP STR CH L0 W1 W2). }
      split; [exact (ZdParamsA9.srep_defA_sw RDI_PSW_PA za zf hdr m' L HA pv z _ _ S p gh nl strategy DQC SHC R4 NLR STR
                       (ZdRdiStrmU.rdi_set_strm ds z _ RD) CCn SA')|].
      split.
      { cbn [length Z.of_nat]. rewrite Z.add_0_r, Z.sub_0_r. exact CURm. }
      split.
      { exists junk. cbn [length Z.of_nat]. rewrite Z.sub_0_r. change (Stdio.to_bytes []) with (@nil byte).
        apply CB0_consP. exact OBm. }
      split; [cbn [length Z.of_nat]; clear - OCR; lia|]. split; [constructor|].
      split; [apply (ZdHdrpU.HDRP_hpk _ _ ds); [rewrite ZdHdrpU.hp_params_switch; reflexivity | exact HDP]|].
      split; [exact HPm|].
      exact (fkk_transP _ LBk m m0 m' FK0 FKm). }
    apply (ZdParamsA2.apa_cmpA RNG F fc pv S nl strategy (ds_strategy X) (ds_level X) za zf QQ m0
             _ _ _ _ _ _ _ _ _ _ _ _
             ra (Z_to_bv 64 (spz - 112)) gp tp y5 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) (Z_to_bv 64 9)
             (Z_to_bv 64 (shadow_of (pv + 56))) y17 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             RI RgS RSS RS RgV PV0 PV8 ltac:(clear - STA; unfold amem_rng, SHB, HIGHMEM_LO in STA; lia)
             S0 S8 ltac:(clear - S47; lia) ZSc0 CMS0 SHS0 SZC0 RO0 LVR NLR STR ltac:(rewrite ESG; exact SGR)).
    + (* strategy and function unchanged: no flush *)
      intros y13 y14 y15 E1 E2. apply NOFL. left. split; [rewrite <- ESG; exact E1|].
      apply cfg_func_eqP. rewrite <- ELV. exact E2.
    + (* changed: last_flush decides *)
      intros y13 y14 y15 NE.
      assert (CLF0 : rw_cells psegs m0 (S + 76) [C4 (Z_to_bv 64 (ds_last_flush X))]).
      { apply A_ckitF.rw_of_cell4; [exact (DS6a.ds6a_last_flush _ _ _ _ SC0)
                                  | eapply A_ckitF.mapped_sub'; [exact MS0 | clear; lia | clear; lia]
                                  | clear - S0; lia | clear - S47; lia]. }
      apply (ZdParamsA2.apa_lfA RNG F fc spz S (ds_last_flush X) QQ m0
               ra (Z_to_bv 64 (spz - 112)) gp tp y5 t1 t2 (Z_to_bv 64 (S + 200)) (Z_to_bv 64 pv) (Z_to_bv 64 nl)
               (Z_to_bv 64 strategy) y13 y14 y15 (Z_to_bv 64 (shadow_of (pv + 56))) y17 (Z_to_bv 64 (S + 196))
               s3 (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 (shadow_of (S + 196))) (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) s9 s10 s11
               t3 t4 t5 t6
               RI RgS RSS S0 S8 ltac:(clear - S47; lia) CLF0 SHS0 ltac:(rewrite ELF; exact LFR)).
      * intros y14' EL. apply NOFL. right. rewrite <- ELF. exact EL.
      * (* the flush: deflate(strm, Z_BLOCK), then its return's tests *)
        intros NLF.
        assert (FLc : strategy <> ds_strategy ds \/ DeflateParams.cfg_func (ds_level ds) <> DeflateParams.cfg_func nl).
        { destruct NE as [N|N]; [left; rewrite <- ESG; exact N|].
          right. intros E. apply N. apply cfg_func_eqP. rewrite ELV. exact E. }
        assert (LFN : ds_last_flush ds <> -2) by (rewrite <- ELF; exact NLF).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.pflush_true ds level strategy nl eq_refl NLR STR FLc LFN) as PF.
        assert (GD : ZArmsD.dslp_deflate_bad gzh ds 0 oc Z_BLOCK = false)
          by (destruct GUARD as [G|G]; [rewrite PF in G; discriminate | exact G]).
        (* the header progress for every outcome *)
        assert (HINs : ZdHdrpU.HIN (set_strm ds (cstrm_of_call (mkZCall [] oc z)))).
        { pose proof DZ as (_ & HBR' & _ & _ & _ & _ & _ & ELB & _ & _ & _ & _ & _ & EPBz).
          pose proof RG as (_ & PNR & _).
          assert (L7 : 128 <= ds_lit_bufsize X <= 32768).
          { rewrite ELB. split; [change 128 with (2 ^ 7) | change 32768 with (2 ^ 15)];
              apply Z.pow_le_mono_r; clear - HBR'; lia. }
          unfold ZdHdrpU.HIN.
          change (ds_bi_valid (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_bi_valid ds).
          change (ds_pending (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_pending ds).
          change (ds_pending_buf_size (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_pending_buf_size ds).
          change (cs_avail_out (ds_strm (set_strm ds (cstrm_of_call (mkZCall [] oc z))))) with oc.
          rewrite <- EBV, <- EPN, <- EPBS. clear - BVR PNR POR POP EPBz L7 OCR. lia. }
        pose proof (ZdHdrpU.HDRP_params_pm gzh ds (mkZCall [] oc z) level strategy HDP HINs) as HDPF.
        unfold QQ.
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.dpm_flush gzh ds _ level strategy nl CHK eq_refl NLR STR FLc LFN) in HDPF |- *.
        (* the inner call's premises at m0, sp - 112 *)
        assert (SPM : bv_unsigned (Z_to_bv 64 (spz - 112)) = spz - 112)
          by (apply unsigned_lit; clear - SP47 SPL LHM; unfold HIGHMEM_LO in LHM; lia).
        assert (PVLB : pv + 112 <= lo).
        { destruct PVB as (b & Ib & B1 & B2). pose proof (AM.AI_block_bounds AI _ _ _ _ _ b HP Ib) as (_ & _ & E).
          clear - B2 E ATL. lia. }
        assert (KR0 : Forall (fun r => fst r + snd r <= lo) (ZcDeflStmtA.strm_rngsA L pv ds)).
        { unfold ZcDeflStmtA.strm_rngsA. constructor; [cbn [fst snd]; exact PVLB|].
          apply flat_map_forallP. intros b blk Ib Eb. cbn [fst snd].
          pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HP (BLB b blk Ib Eb)) as (_ & _ & E).
          unfold ArmStmtA.to_ablock in E. cbn [ABase.ab_addr ABase.ab_size] in E. clear - E ATL. lia. }
        assert (KR1 : Forall (fun r => fst r + snd r <= lo \/ spz - 112 <= fst r) (ZcDeflStmtA.strm_rngsA L pv ds))
          by (eapply Forall_impl; [| exact KR0]; intros r Hr; left; exact Hr).
        assert (TTS0 : TreesApiF6a.trees_tab_shz m0).
        { pose proof TTS as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13).
          unfold TreesApiF6a.trees_tab_shz.
          refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))));
            shz_trP BF0 MU0. }
        assert (CKT0 : Ck6aStmt.ck_tabs_shz0 m0).
        { pose proof CKT as (T1 & T2 & T3). unfold Ck6aStmt.ck_tabs_shz0. refine (conj _ (conj _ _)); shz_trP BF0 MU0. }
        assert (SSZ1 : stk_shz0 psegs m0 (spz - 112) ZcDeflStmtA.DEFL_STACK_A).
        { unfold stk_shz0, ZcDeflStmtA.DEFL_STACK_A in SSH0 |- *.
          apply (ShadowKitA.shz0_sub psegs m0 (spz - (112 + 32768)) (112 + 32768));
            [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia
            | exact SSH0]. }
        assert (SSW1 : ShadowWrA.stk_shw psegs m0 (spz - 112) ZcDeflStmtA.DEFL_STACK_A).
        { unfold ShadowWrA.stk_shw, ZcDeflStmtA.DEFL_STACK_A in SSW |- *.
          pose proof (ZdLiftKit4A.shw_subA m (spz - (112 + 32768)) (112 + 32768) (spz - 112 - 32768) 32768
                        ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia) SSW) as W0.
          unfold ShadowWrA.shw in W0 |- *. exact (wr_at_transport psegs m m0 _ _ W0 WM0). }
        pose proof (ZdLiftKitA.slice_munchA RNG m m0 _ _ _ OSL MU0 WM0 BF0) as OSL0.
        destruct (ZdLiftKit2A.slice_atA RNG m0 outp (Z.max 1 oc) OSL0 ltac:(clear; lia)) as (_ & OW0 & OR0 & OWS0).
        assert (OBA2 : forall a, outp - 1 <= a < outp + oc ->
                  ~ MemRel.in_franges (ZcDeflStmtA.strm_rngsA L pv ds) a /\ ~ (0 - 1 <= a < 0 + zlength (@nil Z))).
        { intros a Ha. split.
          - intros Hin. destruct (rngs_fpP L pv ds a Hin) as [F1|F1];
              [exact (proj1 (OBA a Ha) F1) | exact (proj2 (OBA a Ha) F1)].
          - change (zlength (@nil Z)) with 0. clear - Ha OB0. lia. }
        assert (BLF2 : Forall (fun r => fst r + snd r <= ABase.al_fake AL \/ ABase.al_fake AL + AFake_iface.FAKESZ <= fst r)
                         (ZdDeflW4A.blk_rngsA L ds)).
        { unfold ZdDeflW4A.blk_rngsA. apply flat_map_forallP. intros b blk Ib Eb. exact (BLF b blk Ib Eb). }
        assert (LAF2 : Forall (fun blk => snd (fst blk) + snd blk <= ABase.al_fake AL
                                         \/ ABase.al_fake AL + AFake_iface.FAKESZ <= snd (fst blk)) LA).
        { apply Forall_forall. intros blk I. exact (LAF blk I). }
        assert (BY0 : bytes_at psegs m0 0 (Stdio.to_bytes [])).
        { change (Stdio.to_bytes []) with (@nil byte). unfold bytes_at.
          split; [clear; lia | split; [cbn; clear; lia | intros i Hi; cbn in Hi; clear - Hi; lia]]. }
        assert (TRF0 : forall m' : mem,
                  munch (ZdStmtA.strm_ivlsA L pv ds ++ [(outp - 1, outp + oc); (lo, bv_unsigned (Z_to_bv 64 (spz - 112)))])
                    m0 m' -> wmono psegs m0 m' -> ZtRepA.trepA m' t LA HA).
        { intros m' MU' WM'. rewrite SPM in MU'. apply TRF; [| exact (wmono_trans psegs m m0 m' WM0 WM')].
          apply (munch_trans _ m m0 m').
          - eapply munch_weaken; [| exact MU0]. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [_ Hx].
            cbn [outside] in Hx |- *. destruct Hx as (_ & Hx & _). split; [clear - Hx SPL; lia | exact I].
          - eapply munch_weaken; [| exact MU']. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [Hx1 Hx].
            apply ZdLiftKitA.outside_app_introA; [exact Hx1|]. cbn [outside] in Hx |- *.
            destruct Hx as (Hx2 & Hx3 & _). split; [exact Hx2|]. split; [clear - Hx3; lia | exact I]. }
        eapply (ZdParamsA6.apa_callA RNG F fc pv nl strategy _ m0
                  ra (Z_to_bv 64 (spz - 112)) gp tp y5 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 (S + 200))
                  (Z_to_bv 64 (ds_last_flush X)) (Z_to_bv 64 (-2)) y15 (Z_to_bv 64 (shadow_of (pv + 56))) y17
                  (Z_to_bv 64 (S + 196)) s3 (Z_to_bv 64 2147450880) (Z_to_bv 64 (shadow_of (S + 200)))
                  (Z_to_bv 64 (shadow_of (S + 196))) (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) s9 s10 s11 t3 t4 t5 t6 RI).
        eapply (evtF_cut psegs).
        { exact (HKG AL RNG st LBk m0 L HA t LA gzh F fc
                   (Z_to_bv 64 (AddrAU.f_deflateParams + 0x2a4)) (Z_to_bv 64 (spz - 112)) gp tp y5 t1 t2
                   (Z_to_bv 64 S) (Z_to_bv 64 (S + 200)) (Z_to_bv 64 strategy) (Z_to_bv 64 (ds_last_flush X)) (Z_to_bv 64 (-2)) y15
                   (Z_to_bv 64 (shadow_of (pv + 56))) y17 (Z_to_bv 64 (S + 196)) (Z_to_bv 64 pv)
                   (Z_to_bv 64 2147450880) (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 (shadow_of (S + 196))) (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table))
                   (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s11 t3 t4 t5 t6
                   lo pv Z_BLOCK 0 outp oc [] z ds junk
                   (ZdParamsA9.srep_defA_tw za zf hdr m0 L HA pv z ds X S p gh DQ R4 RD SAm0) eq_refl
                   (TRF0 m0 ltac:(apply munch_refl) (wmono_refl psegs m0)) TRF0 HDP
                   (fun G => conj (GZI G) (NXL G))
                   (fun blk I => ZdLiftKitA.slice_munchA RNG m m0 _ _ _ (LAS blk I) MU0 WM0 BF0) LAB LAF2 BLB PVB HP0 LBA
                   FAK FAM FA8 MI0 RT0 ltac:(rewrite SPM; exact ST0) ATL
                   ltac:(rewrite SPM; unfold ZcDeflStmtA.DEFL_STACK_A; clear - SPL; lia)
                   ltac:(rewrite SPM; clear - SPT; lia) ltac:(rewrite SPM; clear - SP16; Z.div_mod_to_equations; lia)
                   ltac:(rewrite SPM; exact SSZ1) ltac:(rewrite SPM; exact SSW1) TPE
                   ltac:(vm_compute; reflexivity) FRM TTS0 DCF0 CKT0 STI PVLB ltac:(rewrite SPM; exact KR1)
                   CUR0 BY0 (Forall_nil _) ltac:(change (zlength (@nil Z)) with 0; clear; lia) OBUF0 OCR
                   ltac:(clear; lia) OB0 OBI
                   ltac:(change (zlength (@nil Z)) with 0; clear; lia)
                   ltac:(clear - OBM; unfold amem_rng, SHB, HIGHMEM_LO in OBM; lia)
                   ltac:(right; change (zlength (@nil Z)) with 0; clear - LIH; lia)
                   ltac:(rewrite SPM; clear - OBS SPL; lia) OBA2 OFK
                   ltac:(intros H; change (zlength (@nil Z)) with 0 in H; clear - H; lia)
                   ltac:(intros H; exact (ZdLiftKit2A.slice_subA RNG m0 outp (Z.max 1 oc) outp oc OSL0
                                            ltac:(clear; lia) ltac:(clear; lia)))
                   (ZdLiftKit4A.rwin_of_winA m0 outp (Z.max 1 oc) oc OW0 ltac:(clear; lia) ltac:(clear - OCR; lia))
                   (wsr_subP RNG outp (Z.max 1 oc) oc OWS0 ltac:(clear - OB0; lia) ltac:(clear - OCR; lia))
                   (rng_sub RNG outp (Z.max 1 oc) outp oc OR0 ltac:(clear; lia) ltac:(clear; lia))
                   (or_introl (conj eq_refl eq_refl))
                   (ZdLiftKitA.slice_munchA RNG m m0 _ _ _ RV MU0 WM0 BF0) OLB BLF2
                   ltac:(unfold FakeOkA.fake_okA; cbn [fst snd];
                         unfold ZdParamsStmtA.fake_apartA in PVF; destruct PVF as [V|V]; [left | right; left]; exact V)
                   RST RSHS RIM RIS ltac:(unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES; clear; lia) GD). }
        intros ms1 POST1.
        (* the model: deflate's new state y1 and its return; its avail_in is 0 (AV0_PA) *)
        pose proof (AV0_PA za zf hdr m0 L HA pv z ds gzh oc
                      (ZdParamsA9.srep_defA_tw za zf hdr m0 L HA pv z ds X S p gh DQ R4 RD SAm0) HDP NXL
                      (fun _ => byx_of_trepP m t LA HA (ds_gzhead ds) TR) OCR GD) as AVL1.
        destruct (DeflateGz.deflate_gm gzh ds (mkZCall [] oc z) Z_BLOCK) as [y1 zr1] eqn:EDG.
        try (rewrite EDG in AVL1). try (rewrite EDG in HDPF). cbn [fst] in AVL1.
        pose proof (ZDefKeepG.deflate_gm_facts _ _ _ _ _ _ EDG CHK) as (BKE & _).
        pose proof BKE as BKE'. unfold DeflInvBk.bk in BKE'. injection BKE' as B1 B2 B3 B4 B5 B6 B7 B8.
        assert (EZR : zr1 = zret_of_cs (ds_strm y1) (zr_rc zr1)).
        { pose proof EDG as EDG'. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeqParamsU.deflate_gm_eq in EDG'. injection EDG' as E1 E2.
          rewrite <- E2, E1. reflexivity. }
        set (e1 := zr_rc zr1) in *. clearbody e1. subst zr1.
        cbv beta iota in POST1, HDPF |- *.
        destruct POST1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fc' & m2 & jk2
                           & E2 & FRM2 & RCR & AG2 & FK2 & GR2 & MI2 & RT2 & ST2 & SSZ2 & HP2 & TTS2 & DCF2 & CKT2
                           & SR2 & GZ2 & HDY1 & CUR2 & OBUF2 & CNS & OLE2 & OBY2).
        subst ms1. rewrite (ret_pc_even (AddrAU.f_deflateParams + 0x2a4)) by (first [clear; lia | reflexivity]).
        cbn [zr_rc zr_strm zr_output zr_consumed zret_of_cs] in RCR, CUR2, OBUF2, CNS, OLE2, OBY2 |- *.
        rewrite SPM in AG2, ST2, SSZ2.
        change (zlength (@nil Z)) with 0 in CUR2, CNS.
        (* the new state's twin y2 at the same struct *)
        destruct SR2 as (y2 & DQ2 & (S2 & p2 & gh2 & SAt2) & R42x & R42y & R42z & RD2).
        pose proof (conj R42x (conj R42y R42z)) as R42. clear R42x R42y R42z.
        destruct (deq_keysP _ _ DQ2) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12).
        pose proof SAt2 as (_ & PS2 & S20 & S28 & _ & _ & SC2 & _ & _ & RG2 & DZ2 & _ & _ & _ & _ & _ & BL2 & WR2 & AP2
                            & DI2 & SH2).
        pose proof BL2 as (GS2 & (bw2 & EBW2 & GW2) & (bp2 & EBP2 & GP2) & (bh2 & EBH2 & GH2) & (bb2 & EBB2 & GB2) & _).
        change ZdRepA.DS_SIZE_A with 5968 in GS2.
        assert (ES2 : S2 = S).
        { rewrite K1, B1, <- ESB in GS2. exact (grant_sameP _ _ _ _ _ _ _ GS2 GS). }
        subst S2.
        assert (EDB2 : LibRepA.def_blksA y2 = LibRepA.def_blksA ds).
        { rewrite (ZdLiftKitA.def_blksA_deq _ _ DQ2). unfold LibRepA.def_blksA. rewrite B1, B2, B3, B4, B5. reflexivity. }
        pose proof (ZdRepLawsA.in_def_blks y2) as (IS2 & IW2 & IP2 & IH2 & IB2).
        specialize (IW2 bw2 EBW2). specialize (IP2 bp2 EBP2). specialize (IH2 bh2 EBH2). specialize (IB2 bb2 EBB2).
        (* y2's grants on their side of the free stack (the stream's blocks are ds's) *)
        pose proof SAP as SAP2.
        assert (EIV2 : ZdStmtA.strm_ivlsA L pv y2 = ZdStmtA.strm_ivlsA L pv X)
          by (unfold ZdStmtA.strm_ivlsA; rewrite EDB2, EDB; reflexivity).
        rewrite <- EIV2 in SAP2.
        pose proof (ZdLiftKit2A.grant_stkA hdr L pv y2 lo spz _ _ _ H0 SAP2 IS2 GS2) as KS2.
        pose proof (ZdLiftKit2A.grant_stkA hdr L pv y2 lo spz _ _ _ H0 SAP2 IW2 GW2) as KW2.
        pose proof (ZdLiftKit2A.grant_stkA hdr L pv y2 lo spz _ _ _ H0 SAP2 IP2 GP2) as KP2.
        pose proof (ZdLiftKit2A.grant_stkA hdr L pv y2 lo spz _ _ _ H0 SAP2 IH2 GH2) as KH2.
        pose proof (ZdLiftKit2A.grant_stkA hdr L pv y2 lo spz _ _ _ H0 SAP2 IB2 GB2) as KB2.
        destruct WR2 as (WRS2 & _). change ZdRepA.DS_SIZE_A with 5968 in WRS2.
        pose proof DI2 as (_ & _ & _ & _ & _ & _ & SSn2 & LAR2 & _ & _ & SIH2 & S472 & _).
        unfold ZdRepA.DS_SIZE_A in S472.
        assert (MS2 : MemRel.mapped m2 S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS2 | right; exact SIH2]).
        pose proof (ZdReset2A1.drA_ms_rwA m2 S p2 y2 gh2 SC2 MS2 ltac:(clear - S0; lia) ltac:(clear - S47; lia)) as CMS2.
        pose proof SH2 as (SHZ2 & SHS2 & _). rewrite PS2 in SHZ2. change ZdRepA.DS_SIZE_A with 5968 in SHS2.
        pose proof RG2 as (_ & _ & _ & _ & SSR2 & _).
        pose proof DQ2 as (_ & _ & _ & BSS1 & _).
        pose proof (BS_ROOM_PA m2 L HA pv _ y1 (ZdParamsA9.srep_defA_tw za zf hdr m2 L HA pv _ y1 y2 S p2 gh2 DQ2 R42 RD2 SAt2))
          as ROOM.
        assert (EC0 : cs_next_in (ds_strm y1) = 0) by (clear - CNS; lia).
        rewrite EC0 in CUR2. rewrite Z.add_0_r, Z.sub_0_r in CUR2.
        change (zlength (cs_output (ds_strm y1))) with (Z.of_nat (length (cs_output (ds_strm y1)))) in CUR2, OBUF2, OLE2.
        pose proof CUR2 as (_ & CAI2 & _).
        pose proof FP as (_ & RFR & _ & RVS & _).
        (* deflate's writes W2 as a munch: client rows and the fake region's shadow *)
        pose proof (munch_of_agreeP _ _ _ AG2) as MU2.
        pose proof (ShadowKitA.wmono_grow psegs m0 m2 GR2) as WM2.
        pose proof (AM.AI_layout AI _ _ _ _ _ HP) as (_ & _ & _ & _ & _ & _ & FLA1 & FLA2).
        pose proof (@ATOP_hi rc) as AHI.
        assert (FAL0 : 0 <= ABase.al_fake AL) by (clear - FAM; unfold amem_rng, SHB, HIGHMEM_LO in FAM; lia).
        assert (CLW2 : Forall (fun r => fst r + snd r <= SHB \/ HIGHMEM_LO <= fst r
                                        \/ r = (shadow_of (ABase.al_fake AL), AFake_iface.FAKESZ / 8))
                         (ZcDeflStmtA.strm_rngsA L pv ds
                          ++ [(outp, oc); (spz - 112 - ZcDeflStmtA.DEFL_STACK_A, ZcDeflStmtA.DEFL_STACK_A)]
                          ++ FrameA.fake_out AL)).
        { apply Forall_app. split; [|apply Forall_app; split].
          - unfold ZcDeflStmtA.strm_rngsA. constructor.
            + cbn [fst snd]. clear - STA. unfold amem_rng, SHB, HIGHMEM_LO in *.
              destruct STA as [V|V]; [left | right; left]; lia.
            + apply flat_map_forallP. intros b blk Ib Eb. cbn [fst snd].
              pose proof (LBA _ (BLB b blk Ib Eb)) as AB. unfold ArmStmtA.to_ablock in AB.
              cbn [ABase.ab_addr ABase.ab_size] in AB. unfold ABase.ablk, ABase.KLS in AB. clear - AB.
              unfold SHB, HIGHMEM_LO. destruct AB as [V|V]; [left | right; left]; lia.
          - constructor; [|constructor; [|constructor]]; cbn [fst snd].
            + clear - OBM. unfold amem_rng, SHB, HIGHMEM_LO in *. destruct OBM as [V|V]; [left | right; left]; lia.
            + right. left. unfold ZcDeflStmtA.DEFL_STACK_A. clear - LHM SPL. lia.
          - unfold FrameA.fake_out. constructor; [|constructor; [|constructor]]; cbn [fst snd].
            + clear - FAM. unfold amem_rng, SHB, HIGHMEM_LO in *. destruct FAM as [V|V]; [left | right; left]; lia.
            + right. right. reflexivity. }
        (* the frame's save area and the frame's shadow at m2 *)
        assert (FR2 : ZdParamsA1.apaA_frame spz m2 j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
        { unfold ZdParamsA1.apaA_frame in FR0 |- *.
          eapply rw_cells_transport; [exact FR0 | exact MU2 | exact WM2 |].
          match goal with |- disjoint_from _ _ ?n => replace n with 112 by reflexivity end.
          apply disj_ivlsP. apply Forall_app. split; [|apply Forall_app; split].
          - eapply Forall_impl; [| exact KR0]. intros r Hr. cbv beta in Hr. left. clear - Hr SPL. lia.
          - constructor; [|constructor; [|constructor]]; cbn [fst snd].
            + clear - OBS SPL. destruct OBS as [V|V]; [left | right]; lia.
            + left. unfold ZcDeflStmtA.DEFL_STACK_A. clear; lia.
          - unfold FrameA.fake_out. constructor; [|constructor; [|constructor]]; cbn [fst snd]; left.
            + clear - FLA2 ATL SPL. unfold AFake_iface.FAKESZ. lia.
            + clear - FLA2 ATL SPL LHM AHI FAL0. unfold shadow_of, AFake_iface.FAKESZ, SHB, HIGHMEM_LO in *.
              rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
        assert (SSH2 : stk_shz0 psegs m2 spz (112 + 32768)).
        { assert (SF0 : shz0 psegs m0 (spz - 112) 112).
          { unfold stk_shz0 in SSH0.
            apply (ShadowKitA.shz0_sub psegs m0 (spz - (112 + 32768)) (112 + 32768));
              [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia
              | exact SSH0]. }
          pose proof (shz0_munchP _ m0 m2 (spz - 112) 112 SF0 MU2
                        (shad_clientP _ (ABase.al_fake AL) (spz - 112) 112 CLW2 FA8 FAL0
                           ltac:(clear - SPL LHM; unfold HIGHMEM_LO in *; lia) ltac:(clear; lia) ltac:(clear - SP47; lia)
                           ltac:(right; clear - FLA2 ATL SPL; unfold AFake_iface.FAKESZ; lia))) as SF2.
          unfold stk_shz0, ZcDeflStmtA.DEFL_STACK_A in SSZ2 |- *.
          replace (spz - (112 + 32768)) with (spz - 112 - 32768) by (clear; lia).
          replace (112 + 32768) with (32768 + 112) by (clear; lia).
          apply ShadowKitA.shz0_app; [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia
            | clear - SP16; Z.div_mod_to_equations; lia | clear - SP16; Z.div_mod_to_equations; lia | clear - SP47; lia
            | exact SSZ2 |].
          replace (spz - 112 - 32768 + 32768) with (spz - 112) by (clear; lia). exact SF2. }
        (* m to m2: the munch, the growth, the keep *)
        assert (MUA2 : munch ((ZdStmtA.strm_ivlsA L pv ds ++ [(outp, outp + oc)] ++ ZdParamsStmtA.fake_ivlsA AL)
                              ++ [(lo, spz)]) m m2).
        { apply (munch_trans _ m m0 m2).
          - eapply munch_weaken; [| exact MU0]. intros x Hx. pose proof (OUTW x Hx) as Hx'.
            apply ZdLiftKitA.outside_appA in Hx' as [Hx' _]. exact Hx'.
          - eapply munch_weaken; [| exact MU2]. intros x Hx.
            exact (w2_weakP L pv ds outp oc spz lo AL x ltac:(clear - SPL; lia) Hx). }
        pose proof (wmono_trans psegs m m0 m2 WM0 WM2) as WMA2.
        pose proof (fkk_transP _ LBk m m0 m2 FK0 FK2) as FKA2.
        (* the epilogue's post with the new state (Z_STREAM_ERROR, Z_BUF_ERROR): m2 to m3 over the frame *)
        assert (EPI : forall m3 : mem, munch [(spz - 112, spz)] m2 m3 -> wmono psegs m2 m3 ->
                  munch ((ZdStmtA.strm_ivlsA L pv ds ++ [(outp, outp + oc)] ++ ZdParamsStmtA.fake_ivlsA AL)
                         ++ [(lo, spz)]) m m3
                  /\ wmono psegs m m3 /\ rt_cellsA m3 /\ stk_shz0 psegs m3 spz (112 + 32768)
                  /\ ZdRepA.srep_defA m3 L HA pv (zstrm_of_cs (ds_strm y1)) y1
                  /\ ZdDeflRepA.zs_cursorsA m3 pv 0 0 (outp + Z.of_nat (length (cs_output (ds_strm y1))))
                       (oc - Z.of_nat (length (cs_output (ds_strm y1))))
                  /\ rw_cells psegs m3 outp
                       [CB (length (cs_output (ds_strm y1))) (Stdio.to_bytes (cs_output (ds_strm y1)));
                        CB (Z.to_nat (oc - Z.of_nat (length (cs_output (ds_strm y1))))) jk2]
                  /\ AM.AHEAP AI AL RNG st LBk m3
                  /\ FrameA.fk_keep_out (ZdParamsStmtA.strm_rngsA L pv ds ++ [(outp, oc)]) LBk m m3).
        { intros m3 MU3 WM3.
          split.
          { apply (munch_trans _ m m2 m3); [exact MUA2|].
            eapply munch_weaken; [| exact MU3]. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [_ Hx].
            cbn [outside] in Hx |- *. destruct Hx as (Hx & _). split; [clear - Hx SPL; lia | exact I]. }
          split; [exact (wmono_trans psegs m m2 m3 WMA2 WM3)|].
          split.
          { apply (A_dkitF.rt_cellsA_hiW [(spz - 112, spz)] m2 m3 RT2 MU3 WM3).
            constructor; [| constructor]. cbn [fst]. clear - LIH SPL. lia. }
          split.
          { unfold stk_shz0 in SSH2 |- *.
            exact (A_u32.shz0_munch psegs [(spz - 112, spz)] m2 m3 (spz - (112 + 32768)) (112 + 32768)
                     ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear - SP47; lia) ltac:(clear; lia)
                     BF0 SSH2 MU3). }
          pose proof (ZdLiftKitA.dsk_shA_munchA m2 m3 _ y2 y2 S p2 SH2 MU3 BF0 DI2 DZ2 eq_refl eq_refl eq_refl eq_refl)
            as SH3.
          pose proof (ZdLiftKitA.srep_keepA za zf hdr m2 m3 L HA pv _ y2 S p2 gh2 [(spz - 112, spz)] SAt2 MU3 WM3
                        (DF0 _ _ KV) (DF0 _ _ KS2) (DF0 _ _ KW2) (DF0 _ _ KP2) (DF0 _ _ KH2) (DF0 _ _ KB2) SH3) as SA3.
          split; [exact (ZdParamsA9.srep_defA_tw za zf hdr m3 L HA pv _ y1 y2 S p2 gh2 DQ2 R42 RD2 SA3)|].
          split; [exact (cursors_munchP [(spz - 112, spz)] m2 m3 pv 0 0 _ _ CUR2 MU3 WM3 (DF0 _ _ KV))|].
          split.
          { eapply rw_cells_transport; [exact OBUF2 | exact MU3 | exact WM3 |]. apply DF0.
            cbn [cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_add, Z2Nat.id by (clear - OLE2; lia).
            clear - OBS OLE2 SPL. lia. }
          split.
          { apply (AM.AI_frame AI AL RNG st LBk m2 m3 [(spz - 112, spz)] HP2 MU3 WM3).
            constructor; [| constructor]. unfold AM.aclient_range, AM.aclient_app_range. left. left. cbn [fst snd].
            clear - ATL SPL SP47. lia. }
          apply (fkk_transP _ LBk m m2 m3 FKA2).
          apply (fkk_munchP _ [(spz - 112, spz)] AL RNG st LBk m2 m3 HP2 MU3).
          intros x Hx O. right. cbn [outside] in O.
          destruct (Z_le_gt_dec (spz - 112) x) as [H1|H1]; [clear - H1 ATL SPL; lia|].
          exfalso. apply O. split; [clear - H1; lia | exact I]. }
        eapply (ZdParamsA6.apa_retA RNG F fc' pv S nl strategy e1 0 _ m2 _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (Z_to_bv 64 (AddrAU.f_deflateParams + 0x2a4)) (Z_to_bv 64 (spz - 112)) gp tp u0 u1 u2
                  (Z_to_bv 64 (S + 200)) b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 AddrAU.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAU.d_configuration_table)) s11 u3 u4 u5 u6
                  RI RgV RVS RgS RSS PV0 PV8 STA S0 S8 SAM CAI2 CMS2 SHZ2 SHS2 RCR ltac:(clear; lia)
                  ltac:(rewrite K9; clear - SSR2 K9; lia) ltac:(rewrite K8, K9 in *; clear - ROOM BSS1 SSR2; lia)
                  ltac:(clear - LAR2; lia)).
        -- (* deflate said Z_STREAM_ERROR: return it, the new state kept *)
           intros y11 y12 E. subst e1.
           replace (-2 =? Z_STREAM_ERROR) with true in HDPF |- * by reflexivity.
           cbv beta iota in HDPF |- *. cbn [fst] in HDPF.
           eapply (ZdParamsA1W.apa_epiA RNG F fc' spz lo _ m2 j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
             [clear - SPL; lia | exact SP16 | exact SP47 | clear - SPL LHM; unfold HIGHMEM_LO in *; lia | exact RI
             | exact RFR | exact ST2 | exact MI2 | exact FR2 |].
           intros m3 MU3 WM3 MI3 ST3. cbv beta. rewrite <- ESP.
           destruct (EPI m3 MU3 WM3) as (MUm & WMm & RTm & SSHm & SAm & CURm & OBm & HPm & FKm).
           unfold ZdStmtA.zd_retA.
           exists u0, u1, u2, y11, y12, (Z_to_bv 64 (-2)), b4, b5, b6, b7, u3, u4, u5, u6, fc', m3.
           change (bv_unsigned sp) with spz. cbn [zr_rc zr_strm zr_output zret_of_cs].
           split; [reflexivity|]. split; [exact FRM2|]. split; [clear; lia|].
           split; [exact MUm|]. split; [exact WMm|]. split; [exact MI3|]. split; [exact RTm|]. split; [exact ST3|].
           split; [unfold ZdParamsStmtA.PARAMS_STACK_A; exact SSHm|]. split; [exact SAm|]. split; [exact CURm|].
           split; [exists jk2; exact OBm|]. split; [exact OLE2|]. split; [exact OBY2|]. split; [exact HDPF|].
           split; [exact HPm | exact FKm].
        -- (* Z_BUF_ERROR: the window not drained (next_in is NULL: no input is left) *)
           intros v10 v14 v15 NE1 NZ.
           assert (EB1 : (e1 =? Z_STREAM_ERROR) = false) by (apply Z.eqb_neq; unfold Z_STREAM_ERROR; exact NE1).
           assert (EB2 : negb (cs_avail_in (ds_strm y1) =? 0)
                         || negb (ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 =? 0) = true).
           { destruct NZ as [NZ|NZ]; [exfalso; exact (NZ eq_refl)|]. rewrite K8, K9, K10 in NZ.
             apply orb_true_intro. right. apply negb_true_iff, Z.eqb_neq. exact NZ. }
           rewrite EB1, EB2 in HDPF |- *. cbv beta iota in HDPF |- *. cbn [fst] in HDPF.
           eapply (ZdParamsA1W.apa_epiA RNG F fc' spz lo _ m2 j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
             [clear - SPL; lia | exact SP16 | exact SP47 | clear - SPL LHM; unfold HIGHMEM_LO in *; lia | exact RI
             | exact RFR | exact ST2 | exact MI2 | exact FR2 |].
           intros m3 MU3 WM3 MI3 ST3. cbv beta. rewrite <- ESP.
           destruct (EPI m3 MU3 WM3) as (MUm & WMm & RTm & SSHm & SAm & CURm & OBm & HPm & FKm).
           unfold ZdStmtA.zd_retA.
           exists u0, u1, u2, (Z_to_bv 64 nl), (Z_to_bv 64 strategy), (Z_to_bv 64 (-5)), v14, v15, b6, b7, u3, u4, u5, u6, fc', m3.
           change (bv_unsigned sp) with spz. cbn [zr_rc zr_strm zr_output zret_of_cs].
           split; [reflexivity|]. split; [exact FRM2|]. split; [clear; unfold Z_BUF_ERROR; lia|].
           split; [exact MUm|]. split; [exact WMm|]. split; [exact MI3|]. split; [exact RTm|]. split; [exact ST3|].
           split; [unfold ZdParamsStmtA.PARAMS_STACK_A; exact SSHm|]. split; [exact SAm|]. split; [exact CURm|].
           split; [exists jk2; exact OBm|]. split; [exact OLE2|]. split; [exact OBY2|]. split; [exact HDPF|].
           split; [exact HPm | exact FKm].
        -- (* the window drained: the switch on the new state's normalised twin *)
           intros w10 w14 w15 NE1 _ EZ.
           rewrite K8, K9, K10 in EZ.
           assert (EB1 : (e1 =? Z_STREAM_ERROR) = false) by (apply Z.eqb_neq; unfold Z_STREAM_ERROR; exact NE1).
           assert (EB2 : negb (cs_avail_in (ds_strm y1) =? 0)
                         || negb (ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 =? 0) = false)
             by (rewrite AVL1, EZ; reflexivity).
           rewrite EB1, EB2 in HDPF |- *. cbv beta iota in HDPF |- *. cbn [fst] in HDPF.
           (* y2's head and prev are X's: one grant each, the same sizes *)
           rewrite K4, B4, <- EHB, EBH in EBH2. injection EBH2 as EBH2. subst bh2.
           rewrite K3, B3, <- EPB, EBP in EBP2. injection EBP2 as EBP2. subst bp2.
           pose proof (grant_sameP _ _ _ _ _ _ _ GH2 GH) as EHP2.
           pose proof (grant_sameP _ _ _ _ _ _ _ GP2 GP) as EPP2.
           pose proof DZ2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EPL2 & EHL2 & _ & _).
           assert (EHZ2 : ds_hash_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 y2) = ds_hash_size X).
           { change (ds_hash_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 y2)) with (ds_hash_size y2). clear - K7 B7 EHSZ; lia. }
           assert (EWZ2 : ds_w_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 y2) = ds_w_size X).
           { change (ds_w_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 y2)) with (ds_w_size y2). clear - K6 B6 EWSZ; lia. }
           assert (ELH2 : arr_len (ds_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 y2)) = arr_len (ds_head X)).
           { change (arr_len (ds_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 y2))) with (arr_len (ds_head y2)).
             clear - EHL2 EHL K7 B7 EHSZ; lia. }
           assert (ELP2 : arr_len (ds_prev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 y2)) = arr_len (ds_prev X)).
           { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16_len. clear - EPL2 EPL K6 B6 EWSZ; lia. }
           (* the slices of head and prev at m2 *)
           assert (SLH2 : ZdStmtA.slice_okA RNG m2 (p_head p) (2 * arr_len (ds_head X))).
           { pose proof (grant_fakeP hdr L _ _ _ _ AL H0 GH IHd BLF) as FKH.
             apply (slice_munchP RNG m0 m2 _ _ _ SLH0 MU2 WM2). intros P n H1 H2 H3.
             apply (shad_clientP _ (ABase.al_fake AL) P n CLW2 FA8 FAL0);
               [clear - H1 AMH EHL; unfold amem_rng, SHB, HIGHMEM_LO in AMH; lia | exact H3
               | clear - H2 AMH EHL; unfold amem_rng, SHB, HIGHMEM_LO in AMH; lia | clear - H1 H2 H3 FKH; lia]. }
           assert (SLP2 : ZdStmtA.slice_okA RNG m2 (p_prev p) (2 * arr_len (ds_prev X))).
           { pose proof (grant_fakeP hdr L _ _ _ _ AL H0 GP IPd BLF) as FKP.
             apply (slice_munchP RNG m0 m2 _ _ _ SLP0 MU2 WM2). intros P n H1 H2 H3.
             apply (shad_clientP _ (ABase.al_fake AL) P n CLW2 FA8 FAL0);
               [clear - H1 AMP EPL; unfold amem_rng, SHB, HIGHMEM_LO in AMP; lia | exact H3
               | clear - H2 AMP EPL; unfold amem_rng, SHB, HIGHMEM_LO in AMP; lia | clear - H1 H2 H3 FKP; lia]. }
           (* the normalised twin of y2 and the switch *)
           pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.deqs_twin16 y1 y2 DQ2 ltac:(rewrite B6; exact WP)) as DQY2.
           pose proof (ZdParamsKitA.kitp_srep_twin16A za zf hdr m2 L HA pv _ y2 S p2 gh2 SAt2) as SAY2.
           pose proof SAY2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZY2 & _ & _ & _ & _ & _ & _ & _ & _ & DIY2 & _).
           pose proof (ZdParamsA9.shape0A _ _ S p2 DQY2 DZY2 DIY2) as SHC2.
           pose proof R42 as (_ & (_ & MTR2 & _) & _).
           (* r1: the RDI text across the switch on y1. Params' check gave ss - bs + la = 0; ZBLK0 on the input ds
              gives sym_next: kept (then the guard's fact on ds), emptied, or bs < ss (refused by the check) *)
           assert (CC1 : (negb (strategy =? ds_strategy y1)
                          || negb (DeflateParams.cfg_func nl =? DeflateParams.cfg_func (ds_level y1))) = true ->
                         ds_strstart y1 = ds_block_start y1 /\ ds_lookahead y1 = 0 /\ (nl = 0 -> ds_sym_next y1 = 0)).
           { intros _. pose proof DQ2 as (_ & _ & _ & BS1 & LA1 & _).
             assert (W1 : ds_strstart y1 = ds_block_start y1 /\ ds_lookahead y1 = 0) by (clear - EZ BS1 LA1; lia).
             split; [exact (proj1 W1)|]. split; [exact (proj2 W1)|]. intros L0.
             pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdZbTopU.zblk0_ok gzh ds z [] oc R4 RD ZTI ZTO ZDT (Forall_nil _)
                           ltac:(change (zlength (@nil Z)) with 0; clear; lia) OCR GD HDP NXL
                           (fun _ => byx_of_trepP m t LA HA (ds_gzhead ds) TR)) as ZB.
             rewrite EDG in ZB. cbn [fst] in ZB.
             destruct ZB as [(Z1 & Z2 & Z3 & Z4) | [ZB | ZB]].
             - rewrite Z4. rewrite Z1, Z2, Z3 in W1.
               apply (GSN_PA m L HA pv z ds level strategy SR D2G PCP STR); [| exact L0 | exact (proj1 W1) | exact (proj2 W1)].
               apply orb_true_intro. destruct FLc as [N|N]; [left | right]; apply negb_true_iff, Z.eqb_neq;
                 [exact N | intros E; apply N; symmetry; exact E].
             - exact ZB.
             - exfalso. clear - W1 ZB. lia. }
           assert (SSK2 : stk_shz0 psegs m2 (spz - 112) Callee6a.AM_STK).
           { unfold stk_shz0, Callee6a.AM_STK, ZcDeflStmtA.DEFL_STACK_A in SSZ2 |- *.
             apply (ShadowKitA.shz0_sub psegs m2 (spz - 112 - 32768) 32768);
               [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia
               | exact SSZ2]. }
           assert (OSZ : Z.of_nat (cells_size
                           [CB (length (cs_output (ds_strm y1))) (Stdio.to_bytes (cs_output (ds_strm y1)));
                            CB (Z.to_nat (oc - Z.of_nat (length (cs_output (ds_strm y1))))) jk2]) = oc).
           { cbn [cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_add, Z2Nat.id by (clear - OLE2; lia). clear; lia. }
           eapply (ZdParamsA13.dp_swA RNG F fc' za zf hdr m2 L HA pv _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 y2) S p2 gh2 lo spz nl strategy
                     j _ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     (Z_to_bv 64 (AddrAU.f_deflateParams + 0x2a4)) gp tp u0 u1 u2 w10 (Z_to_bv 64 (-5)) w14 w15 b6 b7 (Z_to_bv 64 pv)
                     (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s11 u3 u4 u5 u6
                     SAY2 ltac:(clear - SPL; lia) SP16 SP47 LHM RI RS RSTK RgS RSS
                     ltac:(rewrite EHP2, ELH2; exact SLH2) ltac:(rewrite EPP2, ELP2; exact SLP2)
                     ltac:(clear - KS; lia) ltac:(rewrite EHP2, ELH2; clear - KH; lia)
                     ltac:(rewrite EPP2, ELP2; clear - KP; lia) ltac:(clear - KV; lia)
                     ltac:(change (arr_len (ds_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 y2))) with (arr_len (ds_window y2));
                           clear - KW2; lia)
                     ltac:(change (arr_len (ds_pending_buf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 y2))) with (arr_len (ds_pending_buf y2));
                           clear - KB2; lia)
                     ST2 SSK2 MI2 RT2 FR2 DCF2 NLR ltac:(clear - STR; lia)
                     ltac:(intros i Hi; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.head16 _ _ DQY2);
                           change (ds_hash_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 y2)) with (ds_hash_size y2);
                           change (arr_len (ds_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 y2))) with (arr_len (ds_head y2)) in Hi;
                           rewrite EHL2 in Hi; exact Hi)
                     ltac:(intros i _; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16_range y2 i))
                     ltac:(change (ds_matches (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 y2)) with (ds_matches y2); rewrite K11; exact MTR2)).
           intros m3 y5' y6' y7' y11' y14' y15' y16' y17' y28' y29' y30' y31' MU3 WM3 MI3 ST3 SA3.
           cbv beta. rewrite <- ESP.
           rewrite EHP2, EPP2, EHZ2, EWZ2 in MU3.
           destruct (SWP m2 m3 0 0 _ _ _ HP2 MU3 WM3 CUR2 OBUF2 OSZ RT2 SSH2) as (HPm & FKm & CURm & OBm & RTm & SSHm).
           unfold ZdStmtA.zd_retA.
           exists y5', y6', y7', y11', (Z_to_bv 64 strategy), (Z_to_bv 64 0), y14', y15', y16', y17', y28', y29', y30', y31', fc', m3.
           change (bv_unsigned sp) with spz. cbn [zr_rc zr_strm zr_output zret_of_cs].
           split; [reflexivity|]. split; [exact FRM2|]. split; [clear; unfold Z_OK; lia|].
           split.
           { apply (munch_trans _ m m2 m3); [exact MUA2|].
             eapply munch_weaken; [| exact MU3]. intros x Hx. pose proof (OUTW x Hx) as Hx'.
             apply ZdLiftKitA.outside_appA in Hx' as [_ Hx']. exact Hx'. }
           split; [exact (wmono_trans psegs m m2 m3 WMA2 WM3)|]. split; [exact MI3|]. split; [exact RTm|].
           split; [exact ST3|]. split; [unfold ZdParamsStmtA.PARAMS_STACK_A; exact SSHm|].
           split; [exact (ZdParamsA9.srep_defA_sw RDI_PSW_PA za zf hdr m3 L HA pv _ y1 _ S p2 gh2 nl strategy DQY2 SHC2
                            R42 NLR STR RD2 CC1 SA3)|].
           split; [exact CURm|]. split; [exists jk2; exact OBm|]. split; [exact OLE2|]. split; [exact OBY2|].
           split; [exact HDPF|]. split; [exact HPm | exact (fkk_transP _ LBk m m2 m3 FKA2 FKm)].
Qed.

End Top.

(**                               , ADDITIVE (                          (b)): deflateParams_stmtA_ok with two of its four
    Section Top premises discharged, so the AU site proof's PARAMS needs only HKG (item AU-DEFL) and AV0 (ZdParamsAv0I.av0_paI,
    after AU-DEFL): BS_ROOM_PA by ZdParamsKitA.kitp_bsroomA (the     restate of the ASan ZdSetDictA15.bsroom_sdA, over the
    placed                               ), RDI_PSW_PA by the placed                                    (as the ASan
    Sp/ASpMachTac closes it; ZdParamsA9.RDI_PSW17A is its statement). The AV0 premise is AV0_PA's statement exactly.
    deflateParams_stmtA_ok is unchanged. *)
Section TopHk.
Context {rc : runConstT}.

Theorem deflateParams_stmtA_hk : forall AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface,
  ZdDeflW4A.deflate_hkGA AI ZRepA.HKA_FA ->
  (forall za zf hdr (m : word -> option byte) (L : N -> option ablk3) HA pv z ds gzh oc,
    ZdRepA.srep_defA_hz za zf hdr m L HA pv z ds -> DeflateHdrpDef.HDRP gzh ds ->
    (ds_gzhead ds <> 0 ->
       (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
       /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= ZIface.zlength l)) ->
    (ds_gzhead ds <> 0 -> Forall (fun b => 0 <= b < 256) (match gzh_extra gzh with Some l => l | None => [] end)) ->
    0 <= oc < 2^31 -> ZArmsD.dslp_deflate_bad gzh ds 0 oc Z_BLOCK = false ->
    cs_avail_in (ds_strm (fst (DeflateGz.deflate_gm gzh ds (mkZCall [] oc z) Z_BLOCK))) = 0) ->
  ZdParamsStmtA.deflateParams_stmtA AI.
Proof.
  intros AI HKG AV0.
  exact (@deflateParams_stmtA_ok rc AI HKG ZdParamsKitA.kitp_bsroomA AV0
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdHzPswU.rdi_params_switch14).
Qed.

End TopHk.

(** AV0_PA from ZdDeflW4TopGA's DFACTS_GA (its statement, word for word) at inb = [], flush = Z_BLOCK: the twin's
    zpost_ok and the result twins' equal streams, as ZdDeflBlockU.zd_block_of's AV *)
Section Av0.
Variable SAFEG : GzHeader.gz_header -> deflate_state -> Z -> Prop.
Hypothesis DFACTS_GA : forall za zf hdr (m : mem) (BL : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm)
    (ds ds0 : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) (gzh : GzHeader.gz_header) (inb : list Z)
    (out_cap flush : Z),
  ZdRepA.srep_defA_hz za zf hdr m BL HA pv z ds -> ZdDeqU.DEQs ds ds0 ->
  ZdRepA.srep_defA_at_hz za zf hdr m BL HA pv z ds0 S p gh ->
  DeflateHdrpDef.HDRP gzh ds ->
  (ds_gzhead ds <> 0 ->
     (forall l, GzHeader.gzh_name gzh = Some l -> In 0 l) /\ (forall l, GzHeader.gzh_comment gzh = Some l -> In 0 l)
     /\ (forall l, GzHeader.gzh_extra gzh = Some l -> Z.land (GzHeader.gzh_extra_len gzh) 65535 <= zlength l)) ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 ->
  Z_NO_FLUSH <= flush <= Z_BLOCK -> ZArmsD.dslp_deflate_bad gzh ds (zlength inb) out_cap flush = false ->
  exists ds' : deflate_state, ZdDeqU.DEQs ds ds'
    /\ ZdRepA.srep_defA_at_hz za zf hdr m BL HA pv z ds' S p gh
    /\ ZdDeflW4A.dfactsGA SAFEG gzh gh ds ds' (mkZCall inb out_cap z) flush.

Lemma av0_of_dfactsP : forall za zf hdr (m : word -> option byte) (L : N -> option ablk3) HA pv z ds gzh oc,
  ZdRepA.srep_defA_hz za zf hdr m L HA pv z ds -> DeflateHdrpDef.HDRP gzh ds ->
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
     /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= ZIface.zlength l)) ->
  0 <= oc < 2^31 -> ZArmsD.dslp_deflate_bad gzh ds 0 oc Z_BLOCK = false ->
  cs_avail_in (ds_strm (fst (DeflateGz.deflate_gm gzh ds (mkZCall [] oc z) Z_BLOCK))) = 0.
Proof.
  intros za zf hdr m L HA pv z ds gzh oc SR HD HN OC GB.
  assert (GF : forall s, fst (DeflateGz.deflate_gm gzh s (mkZCall [] oc z) Z_BLOCK)
                         = fst (DeflateGz.deflate_core_g gzh (set_strm s (cstrm_of_call (mkZCall [] oc z))) Z_BLOCK)).
  { intros s. unfold DeflateGz.deflate_gm. cbv zeta.
    destruct (DeflateGz.deflate_core_g gzh (set_strm s (cstrm_of_call (mkZCall [] oc z))) Z_BLOCK); reflexivity. }
  pose proof SR as (ds0 & DQ0 & (S & p & gh & SA0) & _).
  destruct (DFACTS_GA za zf hdr m L HA pv z ds ds0 S p gh gzh [] oc Z_BLOCK SR DQ0 SA0 HD HN (Forall_nil _)
              ltac:(change (zlength (@nil Z)) with 0; lia) OC ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia) GB)
    as (ds' & _ & _ & (_ & _ & _ & EQD & ZP & _)).
  pose proof (ZdTwinU.DEQs_f _ _ EQD) as F2. do 44 (destruct F2 as (_ & F2)). rewrite <- F2.
  rewrite GF. destruct ZP as ((NI0 & AI0 & EIN) & _). cbn [zc_input] in EIN. change (zlength (@nil Z)) with 0 in EIN.
  lia.
Qed.

End Av0.
