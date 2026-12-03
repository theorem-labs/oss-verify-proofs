(*         (Part D,           ): ZI_P's init2 field (ZiStmtDP.inflateInit2_stmtP) on the concrete srep_inf (ZiRepP), on
(* reloc_lits: moved to the unpatched link (          ) *)
   the set-16 PLAIN build (AddrP.f_inflateInit2_), the twin of pc-inflate's                 a general windowBits (a1,
   kept in s0 across the zalloc hook), the version / size / NULL checks, the zalloc hook (HookRawP: denied ->
   Z_MEM_ERROR), the stores, inflateReset2(strm, windowBits): accepted ->        's KEEP run at W = 0
   (H_ir2RunP.ir2_run_keepP, as mmap-port's ZiInitP calls it) and Z_OK; refused ->        's ir2_run_badP (-2), then the
   zfree hook on the state (HookRawP.zfree_hook_raw) and strm->state = NULL, the z_stream as it was. Made by
                                   ZiInit2U's text with the P names (mmap-port's ZiInitP's lemmas, Imported), the walk
   re-cut for the plain code (no alignment traps; `mv s0,a1` first; the stores and the zfree call reordered). NEW.
                    , zlib 1.4 (the walk re-read against the plain 1.4 image, AddrP.f_inflateInit2_ = deflate_slow+0x800, 396
   bytes;                P inflateInit2_): the lemmas and the posts are DU/Zi/ZiInit2U's 1.4 text under the name map
   the two 1.3.1 twins show (                ; init_pre2Pi takes the two 1.4 setters, the twin is the model's own
   state over the zero oracle). What is the plain build's own:
   - a 32-byte frame after the checks and the zalloc test; s2 = windowBits; the zalloc hook returns to + 0x80;
   - the memset zeroes [S + 8, S + 7176) only (+ 0x98, back at + 0x9c): init_rep2Pi takes the zero block at S + 8,
     the strm cell comes from the grant's first 8 bytes (as DP/Zi/ZiInitP);
   - **inflateReset2 is INLINED**: the windowBits decode at + 0xc4 .. + 0x120 (stepped as H_reset2P.ir2_enter_ok /
     ir2_enter_bad step inflateReset2's own copy), accepted -> four `sw` (wrap, reqwrap, reqbits, wbits) at + 0x124
     and `jal inflateReset` (ra + 0x13c; H_ir2RunP.ir_run_keep with rb = wbits = w, rqw = wr, no window); refused ->
     the zfree call at + 0x148 (ra + 0x160) with a0 = -2 kept in s1. Each of the two tails is stated once
     (OKTAIL / BADTAIL) for the decode's paths.
   The statement is unchanged. *)
(*                      (      G10, r2): decimal addresses: 34 literal(s) of r2a held an 11-15 code or data address in DECIMAL, which       's rs2 relabel
   (hex only) left unchanged;                           wrote them by rs2's own map (11-15 twin -> r2 twin, same
   file, name and size; offset kept): 28 as symaddr ((SymR2P.s_<sym> + 0x<off>)%Z) (AddrP form first, SymR2P since rs5 added the symbols), 6 as symaddr ((SymR2P.s_<sym> + 0x<off>)%Z). *)
(*           decmap: added for the decimal-address relabel *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require SymR2P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool FMapPositive.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP ZRepP RMalloc_ifaceP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import HookRawP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import HookP ZiStmtDP ZiStmt2DP.   (*      HookP ZiStmtDP ZiStmt2DP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiInitCellP H_reset2P H_ir2RunP H_uwrunP ZiReset2KitP HookRawPProof IS6P.
(* image-free, by full name: H_reset2U's ir2_wb / ir2_ok / ir2_set_W, ZiReset2U's model lemmas, HookUProof's list lemmas *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require H_reset2U ZiReset2U HookUProof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiInitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*      (1): as ZiGetDictP and the other G10 texts *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** ** the fresh z_stream (dsl.c's new_stream), field by field *)
(** ** the model, windowBits general: inflateReset2 on inflateInit2_'s state (valid mode, no window) *)
Lemma ir2_init_keepPi : forall {St : Type} (hooks : zhooks St) (s : inflate_state) (z : zstrm) (wb wr w : Z) (g : St),
  Inflate.inflateStateCheck s = false -> is_window_blk s = None -> H_reset2U.ir2_wb wb = (false, wr, w) ->
  (w = 0 \/ 8 <= w <= 15) ->
  Inflate.inflateReset2 ivar_16 hooks s z wb g
  = Prog.MRet (Inflate.inflateReset ivar_16 (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s wr) wr) w) w) z, g).
Proof.
  intros St hooks s z wb wr w g C WB OK WOK. unfold Inflate.inflateReset2. rewrite C.
  unfold H_reset2U.ir2_wb in OK. revert OK.
  destruct (wb <? 0); intros OK; cbv beta iota zeta in OK |- *; ZiReset2U.ir2_split OK wr w; rewrite WB; reflexivity.
Qed.

Lemma ir2_init_badPi : forall {St : Type} (hooks : zhooks St) (s : inflate_state) (z : zstrm) (wb : Z) (g : St),
  Inflate.inflateStateCheck s = false -> ~ H_reset2U.ir2_ok wb ->
  Inflate.inflateReset2 ivar_16 hooks s z wb g = Prog.MRet ((s, z, Z_STREAM_ERROR), g).
Proof.
  intros St hooks s z wb g C NOK. unfold Inflate.inflateReset2. rewrite C.
  unfold H_reset2U.ir2_ok, H_reset2U.ir2_wb in NOK. revert NOK.
  destruct (wb <? 0); intros NOK; cbv beta iota zeta in NOK |- *.
  - destruct (wb <? -15) eqn:EB; [reflexivity|].
    match goal with |- (if ?b then _ else _) _ = _ => destruct b eqn:ER end; [reflexivity|].
    exfalso. apply NOK. split; [first [reflexivity| exact EB]| apply ZiReset2U.ir2_range_true; exact ER].
  - match goal with |- (if ?b then _ else _) _ = _ => destruct b eqn:ER end; [reflexivity|].
    exfalso. apply NOK. split; [reflexivity| apply ZiReset2U.ir2_range_true; exact ER].
Qed.

(** ** the state inflateInit2_ leaves: the oracle's fresh state, no window, HEAD, then inflateReset2's pure part
    (zlib 1.4: the four stores, wrap / reqwrap := wr and wbits / reqbits := w; board       ) *)
Definition init_pre2Pi (g : Z -> Z) (b : Prog.blk) (wr w : Z) : inflate_state :=
  iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap
    (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) g b) None) (arr_make 0 0)) HEAD) wr) wr) w) w.
Definition init_st2Pi (g : Z -> Z) (b : Prog.blk) (wr w : Z) : inflate_state :=
  fst (fst (Inflate.inflateReset ivar_16 (init_pre2Pi g b wr w) zstrm0)).

Lemma reset_init2Pi : forall g b wr w, Inflate.inflateReset ivar_16 (init_pre2Pi g b wr w) (zs_set_msg MSG_NULL zstrm0)
  = (init_st2Pi g b wr w, mkZS 0 0 (if wr =? 0 then 0 else Z.land wr 1) 0 MSG_NULL, Z_OK).
Proof.
  intros g b wr w. unfold init_st2Pi. rewrite (reset_fst (init_pre2Pi g b wr w) zstrm0 (zs_set_msg MSG_NULL zstrm0)).
  unfold init_pre2Pi, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn.
  destruct (wr =? 0); reflexivity.
Qed.

Lemma init_st2_wbitsPi : forall g b wr w, is_wbits (init_st2Pi g b wr w) = w.
Proof. intros. reflexivity. Qed.
Lemma init_st2_wrapPi : forall g b wr w, is_wrap (init_st2Pi g b wr w) = wr.
Proof. intros. reflexivity. Qed.

Lemma seq_init2Pi : forall g g' b wr w, 0 <= wr <= 7 -> 0 <= w <= 15 -> InflateIeq.SEQ (init_st2Pi g b wr w) (init_st2Pi g' b wr w).
Proof.
  intros g g' b wr w WRR WR. unfold InflateIeq.SEQ, InflateIeq.SEQX.
  rewrite ?init_st2_wbitsPi, ?init_st2_wrapPi.
  unfold init_st2Pi, init_pre2Pi, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn.
  repeat split; try reflexivity; try discriminate; try (intros; discriminate); try (intros; lia); try lia.
  (* SEQX's wbits range, on the unfolded state: wbits is w by conversion *)
  all: match goal with |- context [is_wbits ?t] => change (is_wbits t) with w end; lia.
Qed.

Lemma init_st2_selfPi : forall g b wr w, is_self_blk (init_st2Pi g b wr w) = b.
Proof. intros. unfold init_st2Pi, init_pre2Pi, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st2_wblkPi : forall g b wr w, is_window_blk (init_st2Pi g b wr w) = None.
Proof. intros. unfold init_st2Pi, init_pre2Pi, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st2_headPi : forall g b wr w, is_head (init_st2Pi g b wr w) = 0.
Proof. intros. unfold init_st2Pi, init_pre2Pi, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st2_wsizePi : forall g b wr w, is_wsize (init_st2Pi g b wr w) = 0.
Proof. intros. unfold init_st2Pi, init_pre2Pi, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.

(** zlib 1.4's state after inflateInit2_, field by field (ZiInitU.ist0 with wrap / wbits general) *)
Definition ist2 (b : Prog.blk) (wr w : Z) : inflate_state :=
  mkIS HEAD 0 wr 0 (-1) 32768 0 0 0 w 0 0 0 (arr_make 0 0) None 0 0 0 0 0 (CDyn 0) (CDyn 0) 0 0 0 0 0 0 0
       (iarr_u16_of (fun _ : Z => 0) 152 320) (iarr_u16_of (fun _ : Z => 0) 792 288) (iarr_u32_of (fun _ : Z => 0) 1368 1444)
       1 (-1) 0 b wr w.
Lemma init_st2_eq : forall b wr w, init_st2Pi (fun _ : Z => 0) b wr w = ist2 b wr w.
Proof. intros b wr w. reflexivity. Qed.

(** a cell across one step's write set; a zero cell of the memset's block (ZiInitU's tr5 / tr7 / zc8 / zc4, under
    names of this text) *)
Ltac tr5b C MU5 WM5 ARB := eapply rw_cells_transport; [exact C| exact MU5| exact WM5|
                  cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
Ltac tr37b C MU37 WM37 ARB := tr5b C MU37 WM37 ARB.
(*     speed (              for G10): the     extent cell [CB 4096 (map .. (sched_ext ..) ++ rest)] -- its size is the
   literal 4096 (Cells.csize), so name it before any cbn / simpl_sizes, which otherwise reduce the schedule *)
Ltac sz4096Pi := repeat match goal with |- context [Z.of_nat (cells_size ?cs)] =>
                          change (Z.of_nat (cells_size cs)) with 4096 end.
Ltac tr5bE C MU5 WM5 ARB := eapply rw_cells_transport; [exact C| exact MU5| exact WM5|
                  cbn [disjoint_from]; sz4096Pi; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
(*     speed: lia over the arithmetic hypotheses only (the proof context holds dozens of cell lists and records);
   falls back to plain lia if that fails *)
Ltac aonlyPi :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch type of T with Prop => idtac | _ => fail end;
      lazymatch T with
      | _ <= _ => fail | _ < _ => fail | _ >= _ => fail | _ > _ => fail
      | _ <= _ < _ => fail | _ <= _ <= _ => fail | _ < _ <= _ => fail | _ < _ < _ => fail
      | @eq Z _ _ => fail | @eq nat _ _ => fail | @eq N _ _ => fail
      | ~ _ => fail | _ /\ _ => fail | _ \/ _ => fail | False => fail
      | _ => clear H
      end
  end.
Ltac lia_aPi := first [ solve [ aonlyPi; lia ] | lia ].
(* carry one cell fact to the munch's target memory, under the same name (tr5b's disjointness over ARB) *)
(* hide a cell fact from the stepper across a store run (it is carried afterwards by trQPi) *)
Ltac hideQi H := let T := type of H in change (hide T) in H.
Ltac trQPi C MU WM ARB :=
  lazymatch type of C with
  | rw_cells ?segs _ ?A ?cs =>
      lazymatch type of MU with
      | munch _ _ ?m' =>
          let H' := fresh "Htr" in
          assert (H' : rw_cells segs m' A cs) by tr5b C MU WM ARB;
          clear C; rename H' into C
      end
  end.
(* the refuted side of a branch of the inlined windowBits decode: the zified condition [H] reads a register through
   its 64-bit mask (Z.land _ (2^64 - 1)), which lia does not open: as mod, then the division equations *)
Ltac landl H :=
  repeat match type of H with context [Z.land ?x 18446744073709551615] =>
    change (Z.land x 18446744073709551615) with (Z.land x (Z.ones 64)) in H; rewrite (Z.land_ones x 64) in H by lia
  end.
Ltac brlia H :=
  first [ lia
        | landl H; change (2^64) with 18446744073709551616 in H; Z.div_mod_to_equations; lia ].

(* [negw a1,a1] on windowBits in -15 .. -1, in the fast stepper's form (the register read through its 64-bit mask) *)
Lemma negw_land : forall wb, -15 <= wb < 0 -> bv_swrap 32 (0 - Z.land wb 18446744073709551615) = - wb.
Proof.
  intros wb H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2^64) with 18446744073709551616. exact (H_reset2U.negw_small wb H).
Qed.
Ltac tr7b C MU7 WM7 ARB := eapply rw_cells_transport; [exact C| exact MU7| exact WM7|
                  unfold H_reset2P.ir_body_W; cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
(* the plain memset's zero block is at S + 8 (7168 bytes): [o] is the offset in the block, the cell is named at
   S + (8 + o) *)
Ltac zc8b ZBl LZ S o NM :=
  let P := fresh "P" in
  pose proof (cells8_val _ _ _ (piece_cb _ (S + 8) (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) o 8 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
  change (bytes_le_to_Z (cells_bytes [CB 8 (ZiInitCellP.sl (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) o 8)])) with 0 in P;
  let z := eval vm_compute in (Z.of_nat o) in
  let zo := eval vm_compute in (8 + Z.of_nat o) in
  (change (Z.of_nat o) with z in P; replace (S + 8 + z) with (S + zo) in P by ring); rename P into NM.
Ltac zc4b ZBl LZ S o NM :=
  let P := fresh "P" in
  pose proof (cells4_val _ _ _ (piece_cb _ (S + 8) (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) o 4 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
  change (bytes_le_to_Z (cells_bytes [CB 4 (ZiInitCellP.sl (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) o 4)])) with 0 in P;
  let z := eval vm_compute in (Z.of_nat o) in
  let zo := eval vm_compute in (8 + Z.of_nat o) in
  (change (Z.of_nat o) with z in P; replace (S + 8 + z) with (S + zo) in P by ring); rename P into NM.

(** the state struct as zlib 1.4's inflateInit2_ leaves it, wrap / wbits general: ZiInitU.init_rep's text ([mb] the
    memory right after the memset, [m'] the memory at the return) *)
Lemma init_rep2Pi : forall (mb m' : mem) S pv b (iwr iw : Z),
  0 <= iwr < 2^31 -> 0 <= iw < 2^31 ->
  rw_cells psegs mb (S + 8) [CB 7168 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168)] ->
  (forall x, S + 36 <= x < S + 48 \/ S + 84 <= x < S + 96 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
             \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m' (wa x) = mb (wa x)) ->
  0 <= S -> S + 7176 <= 2^64 -> 0 <= pv < 2^64 ->
  rw_cells psegs m' S [C8 (Z_to_bv 64 pv)] -> rw_cells psegs m' (S + 8) [C8 (Z_to_bv 64 16180)] ->
  rw_cells psegs m' (S + 16) [C4 (Z_to_bv 64 iwr)] -> rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 iwr)] ->
  rw_cells psegs m' (S + 24) [C8 (Z_to_bv 64 18446744069414584320)] ->
  rw_cells psegs m' (S + 32) [C4 (Z_to_bv 64 32768)] ->
  rw_cells psegs m' (S + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 56) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 iw)] -> rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 iw)] ->
  rw_cells psegs m' (S + 72) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 80) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 96) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 104) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 120) [C8 (Z_to_bv 64 (S + 1384))] -> rw_cells psegs m' (S + 128) [C8 (Z_to_bv 64 (S + 1384))] ->
  rw_cells psegs m' (S + 160) [C8 (Z_to_bv 64 (S + 1384))] ->
  rw_cells psegs m' (S + 7160) [C8 (Z_to_bv 64 18446744069414584321)] ->
  IS6P.is6_scalars m' S (ISLayout.ISP pv 0) (iset_head (init_st2Pi (fun _ : Z => 0) b iwr iw) 0)
  /\ IS6P.is6_arrays m' S (init_st2Pi (fun _ : Z => 0) b iwr iw)
  /\ ZiRepP.isk_ranges (init_st2Pi (fun _ : Z => 0) b iwr iw).
Proof.
  intros mb m' S pv b iwr iw IWRR IWR B AG S0 SH PVR C0 C8 C16 C20 C24 C32 C48 C56 C64 C68 C72 C80 C96 C104 C120 C128 C160 C7160.
  assert (LBD : length (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) = 7168%nat) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb; apply repeat_length).
  assert (B' : rw_cells psegs mb (S + 8) [CB 7168 (ZiInitCellP.sl (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) 0 7168)]).
  { unfold ZiInitCellP.sl. rewrite skipn_O, firstn_all2 by (rewrite LBD; apply Nat.le_refl). exact B. }
  (* 7168 is a large nat literal (Nat.of_num_uint), opaque to lia: bound in Z, bridge to nat by hand *)
  assert (L0 : (0 + 7168 <= length (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168))%nat) by (rewrite LBD; apply Nat.le_refl).
  assert (SZ : S + 8 + Z.of_nat (0 + 7168) <= 2^64) by (change (Z.of_nat (0 + 7168)) with 7168; lia).
  assert (NB : forall (f w : nat), Z.of_nat f + Z.of_nat w <= 7168 -> (f + w <= 0 + 7168)%nat).
  { intros f w H. apply Nat2Z.inj_le. rewrite !Nat2Z.inj_add. change (Z.of_nat 0 + Z.of_nat 7168) with 7168. exact H. }
  assert (S80 : 0 <= S + 8) by lia.
  (* an unwritten field: the memset's zero, unchanged since. First at the block's own base S + 8 (J*b), then at S *)
  assert (J4b : forall f, 0 <= f -> f + 4 <= 7168 -> (forall x, S + 8 + f <= x < S + 8 + f + 4 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegs m' (S + 8 + f) 4 0).
  { intros f F0 Hf Ag.
    assert (H : MemRel.cell psegs m' (S + 8 + f) 4 (init_u32 (ZiInitCellP.bor (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168)) f 0)).
    { rewrite <- (Z2Nat.id f F0) in Hf, Ag |- *. eapply ZRepLawsP.cell_agree; [| exact Ag| lia| lia].
      eapply (ZiInitCellP.piece_u32 mb (S + 8) _ 0 7168 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) (Z.to_nat f) B');
        [reflexivity| exact L0| lia| exact (NB (Z.to_nat f) 4%nat Hf)| exact S80| exact SZ]. }
    rewrite u32_zb in H. exact H. }
  assert (J8b : forall f, 0 <= f -> f + 8 <= 7168 -> (forall x, S + 8 + f <= x < S + 8 + f + 8 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegs m' (S + 8 + f) 8 0).
  { intros f F0 Hf Ag.
    assert (H : MemRel.cell psegs m' (S + 8 + f) 8 (init_u64 (ZiInitCellP.bor (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168)) f 0)).
    { rewrite <- (Z2Nat.id f F0) in Hf, Ag |- *. eapply ZRepLawsP.cell_agree; [| exact Ag| lia| lia].
      eapply (ZiInitCellP.piece_u64 mb (S + 8) _ 0 7168 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) (Z.to_nat f) B');
        [reflexivity| exact L0| lia| exact (NB (Z.to_nat f) 8%nat Hf)| exact S80| exact SZ]. }
    rewrite u64_zb in H. exact H. }
  assert (J2b : forall f, 0 <= f -> f + 2 <= 7168 -> (forall x, S + 8 + f <= x < S + 8 + f + 2 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegs m' (S + 8 + f) 2 0).
  { intros f F0 Hf Ag.
    assert (H : MemRel.cell psegs m' (S + 8 + f) 2 (init_u16 (ZiInitCellP.bor (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168)) f 0)).
    { rewrite <- (Z2Nat.id f F0) in Hf, Ag |- *. eapply ZRepLawsP.cell_agree; [| exact Ag| lia| lia].
      eapply (ZiInitCellP.piece_u16 mb (S + 8) _ 0 7168 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) (Z.to_nat f) B');
        [reflexivity| exact L0| lia| exact (NB (Z.to_nat f) 2%nat Hf)| exact S80| exact SZ]. }
    rewrite u16_zb in H. exact H. }
  assert (J4 : forall f, 8 <= f -> f + 4 <= 7176 -> (forall x, S + f <= x < S + f + 4 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegs m' (S + f) 4 0).
  { intros f F0 Hf Ag. replace (S + f) with (S + 8 + (f - 8)) by lia.
    apply J4b; [lia| lia| intros x Hx; apply Ag; lia]. }
  assert (J8 : forall f, 8 <= f -> f + 8 <= 7176 -> (forall x, S + f <= x < S + f + 8 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegs m' (S + f) 8 0).
  { intros f F0 Hf Ag. replace (S + f) with (S + 8 + (f - 8)) by lia.
    apply J8b; [lia| lia| intros x Hx; apply Ag; lia]. }
  assert (J2 : forall f, 8 <= f -> f + 2 <= 7176 -> (forall x, S + f <= x < S + f + 2 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegs m' (S + f) 2 0).
  { intros f F0 Hf Ag. replace (S + f) with (S + 8 + (f - 8)) by lia.
    apply J2b; [lia| lia| intros x Hx; apply Ag; lia]. }
  (* the written int pairs, split *)
  apply ZiReset2KitP.rw_cells_split8P, rw_cells_cons2 in C8. destruct C8 as (C8a & C8b).
  apply ZiReset2KitP.rw_cells_split8P, rw_cells_cons2 in C24. destruct C24 as (C24a & C24b).
  apply ZiReset2KitP.rw_cells_split8P, rw_cells_cons2 in C72. destruct C72 as (C72a & C72b).
  apply ZiReset2KitP.rw_cells_split8P, rw_cells_cons2 in C7160. destruct C7160 as (C7160a & C7160b).
  cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in C8b, C24b, C72b, C7160b.
  replace (S + 8 + 4) with (S + 12) in C8b by lia. replace (S + 24 + 4) with (S + 28) in C24b by lia.
  replace (S + 72 + 4) with (S + 76) in C72b by lia. replace (S + 7160 + 4) with (S + 7164) in C7160b by lia.
  rewrite init_st2_eq.
  split; [|split].
  - (* the 34 scalars, in the layout's order *)
    unfold ist2. cbn.
    split; [rewrite Z.add_0_r; w8 C0|].
    split; [w4 C8a HEAD|]. split; [w4 C8b 0|]. split; [w4 C16 iwr|]. split; [w4 C24a 0|].
    split; [w4 C24b (-1)|]. split; [w4 C32 32768|].
    split; [jz J8 AG|].
    split; [w8 C48|]. split; [w8 C56|]. split; [w4 C68 iw|]. split; [w4 C72a 0|].
    split; [w4 C72b 0|]. split; [w4 C80 0|]. split; [jz J8 AG|]. split; [w8 C96|]. split; [w4 C104 0|].
    split; [jz J4 AG|]. split; [jz J4 AG|]. split; [jz J4 AG|].
    split; [rewrite Z.mul_0_r, Z.add_0_r; w8 C120|]. split; [rewrite Z.mul_0_r, Z.add_0_r; w8 C128|].
    split; [jz J4 AG|]. split; [jz J4 AG|]. split; [jz J4 AG|].
    split; [jz J4 AG|]. split; [jz J4 AG|]. split; [jz J4 AG|].
    split; [rewrite Z.mul_0_r, Z.add_0_r; w8 C160|].
    split; [w4 C7160a 1|]. split; [w4 C7160b (-1)|].
    split; [jz J4 AG|].
    split; [w4 C20 iwr|]. split; [w4 C64 iw| exact I].
  - (* the arrays: the memset's zeros *)
    split; [|split]; intros i Hi; unfold ist2; cbn [is_lens is_work is_codes];
      first [rewrite arr16_zero| rewrite arr32_zero].
    + replace (S + 168 + 2 * i) with (S + (168 + 2 * i)) by lia. jz J2 AG.
    + replace (S + 808 + 2 * i) with (S + (808 + 2 * i)) by lia. jz J2 AG.
    + replace (S + 1384 + 4 * i) with (S + (1384 + 4 * i)) by lia. jz J4 AG.
  - (* the ranges: literals, the two parameters and zeros *)
    unfold ZiRepP.isk_ranges, ist2.
    cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize is_whave is_wnext
         is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen
         is_ndist is_have is_next is_sane is_back is_was is_lens is_work is_codes is_window].
    unfold HEAD, SYNC.
    repeat match goal with |- _ /\ _ => split end; try
      first [ lia
            | intros i Hi; first [rewrite arr16_zero| rewrite arr32_zero]; lia
            | intros i Hi; cbn in Hi; lia
            | cbn; lia ].
Qed.

Section Init2P.
  Context {rc : runConstT}.

  (** a z_stream cell across a hook call: the z_stream is a client block, off the hook's statics *)
  (** r13: the z_stream lies in a heap block of LB ++ LBL, or in the caller's frame (at or above the entry sp): a
      client range / write / address goal for its cells, by the case at hand *)
  Ltac plcPi PLC := let pb := fresh "pb" in let PBin := fresh "PBin" in let PB0 := fresh "PB0" in
    let PB1 := fresh "PB1" in let F0 := fresh "F0" in let F1 := fresh "F1" in
    destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)];
    [ right; right; exists pb; cbn [fst snd]; simpl_sizes; split; [first [exact PBin| right; exact PBin]| lia]
    | left; cbn [fst snd]; simpl_sizes; lia ].
  Ltac zs_over_hookPi C RP PLC := eapply rpres_rw_cells; [exact RP| exact C| plcPi PLC
                                                     | simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia].
  Hypothesis ZAD : zalloc_hook_denied.
  Hypothesis ZAG : zalloc_hook_granted.

  Hypothesis ZFR : zfree_hook_raw.

  (** ZiStmtDP.inflateInit2_stmtP on ZiRepP.srep_inf, r12b's text: the z_stream lies in a block of LB ++ LBL *)
  Definition inflateInit2_stmtP2 : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv wb : Z) (errv : word),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      rw_cells psegs m pv fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE' <= ab)) ->
      pv + ZSTRM_SIZE' <= ab ->
      -2^31 <= wb < 2^31 ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist)
                              /\ ZiRepP.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells'
                          /\ exists ma, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma
                                       /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) (Z_to_bv 64 P_ZLIB_VERSION_STR') (Z_to_bv 64 ZSTRM_SIZE') a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATEINIT2_) fc None m (seg_rom psegs)).

  (** init2_P2_refused:      split of the walk lemma init2_P2 (              for G10): the text of base l.528-847 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  (** init2_P2_refused2:      split of the walk lemma init2_P2 (              for G10): the text of base l.700-806 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  Lemma init2_P2_refused2 :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (K0 : rw_cells psegs m pv [C8 z64])
      (K8 : rw_cells psegs m (pv + 8) [C4 z64])
      (K12 : rw_cells psegs m (pv + 12) [CB 4 (zb 4)])
      (K16 : rw_cells psegs m (pv + 16) [C8 z64])
      (K24 : rw_cells psegs m (pv + 24) [C8 z64])
      (K32 : rw_cells psegs m (pv + 32) [C4 z64])
      (K36 : rw_cells psegs m (pv + 36) [CB 4 (zb 4)])
      (K40 : rw_cells psegs m (pv + 40) [C8 z64])
      (K56 : rw_cells psegs m (pv + 56) [C8 z64])
      (K88 : rw_cells psegs m (pv + 88) [C4 z64])
      (K92 : rw_cells psegs m (pv + 92) [CB 4 (zb 4)])
      (K96 : rw_cells psegs m (pv + 96) [C8 z64])
      (K104 : rw_cells psegs m (pv + 104) [C8 z64])
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (bad : bool)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (bad, wr, w))
      (NOK : ~ H_reset2U.ir2_ok wb)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) hook_X m0 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (body1 : list byte)
      (S : Z)
      (ES : S = A1 + 32)
      (BODY1 : rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1])
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (MI3 : mem_inv psegs m3)
      (ST3 : stk psegs m3 lo (bv_unsigned sp - 32))
      (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RA5 : A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1)
      (ERR3h : rw_cells psegs m3 (addr! (AddrP.d_builtin_tls + 0x24)) [C4 errv3])
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (AH : ATOP <= 140737479966720)
      (ARB : hide ((pv + 112 <= S \/ S + 7176 <= pv) /\ (pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv) /\ S = A1 + 32 /\ 0 < A1 /\ A1 + (32 + 1 * 7176) <= ATOP /\ (A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1) /\ ATOP <= lo /\ lo + 16384 <= bv_unsigned sp /\ 140735332483072 <= ATOP /\ 0 < pv))
      (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (OPQ3 : rw_cells psegs m3 (pv + 80) [C8 z64])
      (LBODY : length body1 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))
      (PT : rw_cells psegs m3 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (ZiInitCellP.sl body1 8 (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))])
      (v0 : word)
      (t0m : word)
      (t1m : word)
      (t2m : word)
      (a1m : word)
      (a2m : word)
      (a3m : word)
      (a4m : word)
      (a5m : word)
      (a6m : word)
      (a7m : word)
      (t3m : word)
      (t4m : word)
      (t5m : word)
      (t6m : word)
      (m5 : mem)
      (m7 : mem)
      (MI5 : mem_inv psegs m7)
      (FR5 : rw_cells psegs m7 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (ST5 : stk psegs m7 lo (bv_unsigned sp - 32))
      (ZZA5 : rw_cells psegs m7 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF5 : rw_cells psegs m7 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (OPQ5 : rw_cells psegs m7 (pv + 80) [C8 z64])
      (MU5h : munch [(S + 8, S + 8 + 7168)] m3 m5)
      (WM5h : wmono psegs m3 m5)
      (LZ : length (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))
      (MU6 : munch [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12)] m5 m7)
      (WM6 : wmono psegs m5 m7)
      (Z56m : rw_cells psegs m7 (pv + 56) [C8 (Z_to_bv 64 S)])
      (C0 : rw_cells psegs m7 S [C8 (Z_to_bv 64 pv)])
      (CM : rw_cells psegs m7 (S + 8) [C4 (Z_to_bv 64 16180)])
      (y11 : word)
      (y14 : word)
      (y15 : word)
      (y16 : word)
      (MU37 : munch [(pv + 56, pv + 64); (S, S + 7176)] m3 m7)
      (WM37 : wmono psegs m3 m7)
      (FR7 : rw_cells psegs m7 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (ZZF7 : rw_cells psegs m7 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (OPQ7 : rw_cells psegs m7 (pv + 80) [C8 z64])
      (MI7 : mem_inv psegs m7)
      (ST7 : stk psegs m7 lo (bv_unsigned sp + -32))
      (L1 : block)
      (EL1 : L1 = ((q1, A1, req_fa 1 7176) : block))
      (WK37 : Forall (rclient_write_ok (L1 :: LB ++ LBL)) [(pv + 56, pv + 64); (S, S + 7176)])
      (HP7 : RHEAP pst3 (L1 :: LB ++ LBL) m7)
      (ERR7 : rw_cells psegs m7 RERRNO [C4 errv3])
      (AUX7 : rauxv_ok m7 ab)
      (pst8 : PState)
      (t0a : word)
      (t1a : word)
      (t2a : word)
      (a0a : word)
      (a1a : word)
      (a2a : word)
      (a3a : word)
      (a4a : word)
      (a5a : word)
      (a6a : word)
      (a7a : word)
      (t3a : word)
      (t4a : word)
      (t5a : word)
      (t6a : word)
      (m8 : mem)
      (HP8 : RHEAP pst8 (LB ++ LBL) m8)
      (SO8 : ps_so pst8 = ps_so pst3)
      (m9 : mem)
      (MI8 : mem_inv psegs m9)
      (AUX8 : rauxv_ok m8 ab)
      (RP8 : rpres (LB ++ LBL) (bv_unsigned sp - 32) (fun _ : Z => False) m7 m8)
      (NIN : ~ In q1 (map blk_id (LB ++ LBL)))
      (LBR : lb_remove q1 (L1 :: LB ++ LBL) = LB ++ LBL)
      (ERR8h : hide (rw_cells psegs m8 RERRNO [C4 errv3]))
      (MU9 : munch [(pv + 56, pv + 64)] m8 m9)
      (WM9 : wmono psegs m8 m9)
      (Z56c : rw_cells psegs m9 (pv + 56) [C8 z64])
      (ST8 : stk psegs m9 lo (bv_unsigned sp)),
    exists (t0'0 t1'0 t2'0 a1 a2 a3 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6a) TEmpty) (Some a5a) TEmpty) (Some t2a) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1a) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7a) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0a) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3a) (TNode TEmpty (Some t4a) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6a) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2a) (TNode TEmpty (Some t3a) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (-2))) (TNode TEmpty (Some s10) TEmpty)) (Some t1a) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (-2))) (TNode TEmpty (Some t5a) TEmpty))))) FR' (ret_pc ra) fc' None m9 (seg_rom psegs) = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc (zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_STREAM_ERROR)))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ sd_alloc_n (sd_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d))))) (m32 (d_alloc_n d + 1)) = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n (sd_alloc_n (sd_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d))))) (m32 (d_alloc_n d + 1)))) /\ d_alloc_n d <= d_alloc_n (sd_alloc_n (sd_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d))))) (m32 (d_alloc_n d + 1))) <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n (sd_alloc_n (sd_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d))))) (m32 (d_alloc_n d + 1)))) /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP pst8 (LB ++ NL ++ LBL) m' /\ ps_so pst8 = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n (sd_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d)) (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d))))) (m32 (d_alloc_n d + 1))) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc (zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_STREAM_ERROR) < 2147483648 /\ zr_rc (zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_STREAM_ERROR) <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm (zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_STREAM_ERROR))) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)].
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD NOK q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 OPQ3 LBODY PT v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m7 MI5 FR5 ST5 ZZA5 ZZF5 OPQ5 MU5h WM5h LZ MU6 WM6 Z56m C0 CM y11 y14 y15 y16 MU37 WM37 FR7 ZZF7 OPQ7 MI7 ST7 L1 EL1 WK37 HP7 ERR7 AUX7 pst8 t0a t1a t2a a0a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a m8 HP8 SO8 m9 MI8 AUX8 RP8 NIN LBR ERR8h MU9 WM9 Z56c ST8.
        (* ---- the post: Z_STREAM_ERROR, the grant freed again, the z_stream fresh ---- *)
        (* a z_stream cell to the end, from wherever its last fact lives (m3, m0 or m): across the three steps (MU37),
           the zfree hook (RP8; the z_stream's block), then the epilogue's store (MU9). Patterns cannot name the local
           memories, so the memory is matched as ?mm and compared by constr_eq. *)
        Ltac zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB :=
          match goal with K : rw_cells psegs ?mm ?A ?cs |- rw_cells psegs _ ?A ?cs =>
            let Ca := fresh "Ca" in let Cb := fresh "Cb" in let Cc := fresh "Cc" in let Cd := fresh "Cd" in
            first
              [ constr_eq mm m3;
                assert (Cc : rw_cells psegs m7 A cs) by tr37b K MU37 WM37 ARB;
                assert (Cd : rw_cells psegs m8 A cs)
                  by (eapply rpres_rw_cells; [exact RP8| exact Cc| plcPi PLC| intros a Ha []]);
                eapply rw_cells_transport; [exact Cd| exact MU9| exact WM9| cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia]
              | constr_eq mm m0;
                assert (Cb : rw_cells psegs m3 A cs) by zs_over_hookPi K RP3 PLC;
                assert (Cc : rw_cells psegs m7 A cs) by tr37b Cb MU37 WM37 ARB;
                assert (Cd : rw_cells psegs m8 A cs)
                  by (eapply rpres_rw_cells; [exact RP8| exact Cc| plcPi PLC| intros a Ha []]);
                eapply rw_cells_transport; [exact Cd| exact MU9| exact WM9| cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia]
              | constr_eq mm m;
                assert (Ca : rw_cells psegs m0 A cs) by zs_to_m0 K MU WM;
                assert (Cb : rw_cells psegs m3 A cs) by zs_over_hookPi Ca RP3 PLC;
                assert (Cc : rw_cells psegs m7 A cs) by tr37b Cb MU37 WM37 ARB;
                assert (Cd : rw_cells psegs m8 A cs)
                  by (eapply rpres_rw_cells; [exact RP8| exact Cc| plcPi PLC| intros a Ha []]);
                eapply rw_cells_transport; [exact Cd| exact MU9| exact WM9| cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia] ]
          end.
        clear Z56m ZZA3 ZZF3.
        assert (FRESH1 : rw_cells psegs m9 pv fresh_zstream_cells').
        { unfold P_FA_ZALLOC_HOOK'', P_FA_ZFREE_HOOK''.
          apply fresh_join.
          (*     speed: fresh_join's 17 premises one sentence each (independent goals, no evars; was one `all:` sentence) *)
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ].
          1: first [ exact Z56c | zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB ]. }
        assert (MSG1 : rw_cells psegs m9 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_endb m m0 m3 m7 m8 MU WM RP3 PLC MU37 WM37 RP8 MU9 WM9 ARB.
        (* the client addresses the run keeps: off the z_stream, the grant's block and the frames *)
        assert (CLI : forall a, rclient_addr (LB ++ LBL) (bv_unsigned sp) a -> ~ ziiX pv a ->
                        ~ (pv <= a < pv + 112) /\ ~ (A1 <= a < A1 + 7208) /\ ~ (bv_unsigned sp - 64 <= a < bv_unsigned sp)).
        { intros a HC HX. split; [intros H; apply HX; left; exact H|]. split.
          - pose proof (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 A1 (req_fa 1 7176) (bv_unsigned sp) a HP3 HC ltac:(clear - ATL LOSP; lia)) as NF.
            unfold req_fa, ZRepP.HOOK_HDR in NF. clear - NF. lia.
          - destruct HC as [H|[(H & _)|(b & Hb & Hr)]]; [clear - H; lia| clear - H AL ATL LOSP; lia|].
            pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _).
            clear - Hr R4 ATL LOSP. lia. }
        assert (RP7 : rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m3 m7).
        { eapply rpres_of_munch'; [exact MU37| exact WM37|]. intros a Ha HC HX. destruct (CLI a HC HX) as (NA1 & NA2 & NA3).
          cbn [outside]. clear - NA1 NA2 NA3 ES. repeat split; try exact I; lia. }
        unfold hide in ERR8h.
        do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
        split; [reflexivity|]. split; [exact FRM3|].
        split; [clear; destruct d; cbn; rewrite ?N.eqb_refl; reflexivity|].
        split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by lia; unfold ZI_TICKS; lia|].
        split; [intros b []|]. split; [constructor|].
        split; [exact I|].
        split.
        { cbn [app]. eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP8| exact MU9| exact WM9|].
          constructor; [plcPi PLC| constructor]. }
        split; [rewrite SO8; exact SO3|].
        split.
        { destruct AEF3 as (E1 & E2 & E3 & (rst & RL3 & E4)). unfold PAEF_BLOCK, PAEF_EXT in E1, E2, E3, E4.
          unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks dd_tick] in E2, E3, E4 |- *.
          split; [| split; [| split; [| exists rst; split; [exact RL3|]]]].
          (*     speed: the three small cells as before; the extent cell (last goal) with its size named 4096 first *)
          1-3: eapply rw_cells_transport; [| exact MU9| exact WM9| cbn [disjoint_from]; simpl_sizes; clear - ARB RL3; unfold hide in ARB; lia].
          1-3: eapply rpres_rw_cells; [exact RP8| | right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia| intros a Ha []].
          - tr37b E1 MU37 WM37 ARB.
          - tr37b E2 MU37 WM37 ARB.
          - tr37b E3 MU37 WM37 ARB.
          - eapply rw_cells_transport; [| exact MU9| exact WM9| cbn [disjoint_from]; sz4096Pi; simpl_sizes; clear - ARB RL3; unfold hide in ARB; lia].
            eapply rpres_rw_cells; [exact RP8| | right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; sz4096Pi; cbn; lia| intros a Ha []].
            tr5bE E4 MU37 WM37 ARB. }
        split; [exact MI8|]. split; [exact ST8|].
        split; [unfold RERRNO in ERR8h |- *; eapply rw_cells_transport; [exact ERR8h| exact MU9| exact WM9| cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia]|].
        split.
        { eapply rauxv_ok_frame; [exact AUX8| exact MU9| exact WM9|]. unfold RAUXV_CELL.
          repeat (constructor; [cbn [fst snd]; clear - PVAB PVB ES RA1 RA4 RA5 ATL LOSP SPAB AL; lia|]). constructor. }
        split.
        { eapply rpres_trans; [eapply rpres_trans; [eapply rpres_trans; [eapply rpres_trans|]|]|].
          - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| clear - AL ATL; lia].
            constructor; [right; cbn [fst snd]; clear - LOSP; split; lia|
                          constructor; [left; cbn [fst snd]; intros a Ha; unfold ziiX, ZSTRM_SIZE'; left; clear - Ha; lia| constructor]].
          - eapply rpres_weaken; [exact RP3| clear - LOSP; lia| auto| intros a Ha; right; exact Ha].
          - exact RP7.
          - eapply rpres_weaken; [exact RP8| clear - LOSP; lia| auto| intros a []].
          - eapply rpres_of_munch'; [exact MU9| exact WM9|]. intros a Ha HC HX.
            assert (NA : ~ (pv <= a < pv + 112)) by (intros H; apply HX; left; exact H).
            cbn [outside]. clear - NA. repeat split; try exact I; lia. }
        cbn [zr_rc zr_strm zret0 zs_msg zs_set_msg zc_strm].
        split; [unfold Z_STREAM_ERROR; lia|].
        split; [unfold Z_STREAM_ERROR, Z_OK; lia|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact FRESH1|].
        exists 0. split; [reflexivity| exact MSG1].
  Qed.
  (** init2_P2_refused1b:      split of the walk lemma init2_P2 (              for G10): the text of base l.892-1049 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  Lemma init2_P2_refused1b :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (K0 : rw_cells psegs m pv [C8 z64])
      (K8 : rw_cells psegs m (pv + 8) [C4 z64])
      (K12 : rw_cells psegs m (pv + 12) [CB 4 (zb 4)])
      (K16 : rw_cells psegs m (pv + 16) [C8 z64])
      (K24 : rw_cells psegs m (pv + 24) [C8 z64])
      (K32 : rw_cells psegs m (pv + 32) [C4 z64])
      (K36 : rw_cells psegs m (pv + 36) [CB 4 (zb 4)])
      (K40 : rw_cells psegs m (pv + 40) [C8 z64])
      (K56 : rw_cells psegs m (pv + 56) [C8 z64])
      (K88 : rw_cells psegs m (pv + 88) [C4 z64])
      (K92 : rw_cells psegs m (pv + 92) [CB 4 (zb 4)])
      (K96 : rw_cells psegs m (pv + 96) [C8 z64])
      (K104 : rw_cells psegs m (pv + 104) [C8 z64])
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (bad : bool)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (bad, wr, w))
      (NOK : ~ H_reset2U.ir2_ok wb)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) hook_X m0 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (body1 : list byte)
      (S : Z)
      (ES : S = A1 + 32)
      (BODY1 : rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1])
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (MI3 : mem_inv psegs m3)
      (ST3 : stk psegs m3 lo (bv_unsigned sp - 32))
      (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RA5 : A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1)
      (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3]))
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (AH : ATOP <= 140737479966720)
      (ARB : hide ((pv + 112 <= S \/ S + 7176 <= pv) /\ (pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv) /\ S = A1 + 32 /\ 0 < A1 /\ A1 + (32 + 1 * 7176) <= ATOP /\ (A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1) /\ ATOP <= lo /\ lo + 16384 <= bv_unsigned sp /\ 140735332483072 <= ATOP /\ 0 < pv))
      (Z56 : rw_cells psegs m3 (pv + 56) [C8 z64])
      (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (OPQ3 : rw_cells psegs m3 (pv + 80) [C8 z64])
      (FR1 : rw_cells psegs m3 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (LBODY : length body1 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))
      (PT : rw_cells psegs m3 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (ZiInitCellP.sl body1 8 (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))])
      (v0 : word)
      (C0m3 : rw_cells psegs m3 S [C8 v0])
      (t0m : word)
      (t1m : word)
      (t2m : word)
      (a1m : word)
      (a2m : word)
      (a3m : word)
      (a4m : word)
      (a5m : word)
      (a6m : word)
      (a7m : word)
      (t3m : word)
      (t4m : word)
      (t5m : word)
      (t6m : word)
      (m5 : mem)
      (MU5 : munch [(S + 8, S + 8 + 7168)] m3 m5)
      (WM5 : wmono psegs m3 m5)
      (MI5 : mem_inv psegs m5)
      (ZB : rw_cells psegs m5 (S + 8) [CB (Z.to_nat 7168) (repeat (Z_to_bv 8 0) (Z.to_nat 7168))]),
    evt psegs (fun ms' : machine_state => implM psegs (match (Some q1, d).1 with | Some p => modify (fun d0 : DS => sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d0));;; d0 <- getD;; match blk_lookup (Z.to_N (d_alloc_n d)) (d_blocks d0) with | Some (p1, _) => liftP (raw_free p1);;; modify (fun d1 : DS => sd_blocks d1 (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks d1)));;; ret () | None => ret () end | None => unrD end (Some q1, d).2) pst3 (fun (pr : () * DS) (s' : PState) (ms'0 : machine_state) => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (m32 (d_alloc_n d + 1)));;; ret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_STREAM_ERROR)) pr.2) s' (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'1 : machine_state) => let '(os, zr, d') := r in exists (t0'0 t1'0 t2'0 a1 a2 a3 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms'0) ms') (MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 (S + 8)) a1m a2m a3m a4m a5m a6m a7m (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m) FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z)))) fc' None m5 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD NOK q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB Z56 ZZA3 ZZF3 OPQ3 FR1 LBODY PT v0 C0m3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      match type of FR1 with rw_cells _ _ ?A ?cs => assert (FR5 : rw_cells psegs m5 A cs) by tr5b FR1 MU5 WM5 ARB end.
      assert (ST5 : stk psegs m5 lo (bv_unsigned sp - 32)).
      { eapply stk_transport_disjoint; [exact ST3| exact MU5| exact WM5|]. cbn. clear - ARB. unfold hide in ARB. lia. }
      assert (Z56m : rw_cells psegs m5 (pv + 56) [C8 (Z_to_bv 64 0)]) by tr5b Z56 MU5 WM5 ARB.
      assert (ZZA5 : rw_cells psegs m5 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))]) by tr5b ZZA3 MU5 WM5 ARB.
      assert (ZZF5 : rw_cells psegs m5 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))]) by tr5b ZZF3 MU5 WM5 ARB.
      assert (OPQ5 : rw_cells psegs m5 (pv + 80) [C8 (Z_to_bv 64 0)]) by tr5b OPQ3 MU5 WM5 ARB.
      assert (C0 : rw_cells psegs m5 S [C8 v0]) by tr5b C0m3 MU5 WM5 ARB.
      clear FR1 Z56 C0m3.
      assert (MU5h : hide (munch [(S + 8, S + 8 + 7168)] m3 m5)) by exact MU5.
      assert (WM5h : hide (wmono psegs m3 m5)) by exact WM5. clear MU5 WM5.
      change (Z.to_nat 7168) with 7168%nat in ZB. change (repeat (Z_to_bv 8 0) 7168) with (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) in ZB.
      assert (LZ : length (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) = 7168%nat) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb; apply repeat_length).
      assert (ZBl : rw_cells psegs m5 (S + 8) [CB (length (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168)) (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168)]) by (rewrite LZ; exact ZB).
      clear ZB.
      zc4b ZBl LZ S 0%nat CM.
      clear ZBl.
      pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12)] m5) as MU6.
      pose proof (wmono_refl psegs m5) as WM6.
      (* + 0x9c: mv a2,s1 ; sd s0,56(s1) (strm->state) ; lui a0,4 ; add a0,a0,-204 ; ld a1,64(s1) = zalloc ;
         ld a3,72(s1) = zfree ; sd s1,0(s0) (strm) ; sw a0,8(s0) (mode := HEAD) ; li a0,-2 ; beqz a1 (zalloc is set) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. bf B8.
      match type of MU6 with munch _ _ ?mm => rename mm into m7 end.
      (* the plain build has inflateReset2 INLINED here. The refusal's tail (+ 0x148: the zfree call) is stated once
         for the decode's four refusing paths: a1 / a4 / a5 / a6 are whatever the decode left *)
      (* (the stepper holds the registers as their tree, so the state is written out with mkR: ra = the memset's
         return, s0 = the state, s1 = a2 = strm, a0 = -2, a3 = zfree, s2 = windowBits; the others as the memset left
         them) *)
      lazymatch goal with
      | |- evt _ ?Q _ =>
          assert (BADTAIL : forall (y11 y14 y15 y16 : word),
                    evt psegs Q
                      (MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m
                               (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) y11 (Z_to_bv 64 pv) (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))
                               y14 y15 y16 a7m (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m)
                          FR' (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x148)%Z))) fc' None m7 (seg_rom psegs)))
      end.
      2: { (* the decode, refusing (as H_reset2P.ir2_enter_bad steps inflateReset2's own copy): + 0xc4 mv a1,s2 ;
              bltz s2. Each branch's refuted side is closed over the few facts it needs (brlia: the 64-bit masks as
              mod, then the division equations) *)
        zstep. zstep. unfold H_reset2U.ir2_ok, H_reset2U.ir2_wb in NOK. destruct (Z_lt_le_dec wb 0) as [WN|WP].
        - br_t_by DN ltac:(clear - DN WBR WN; brlia DN). clear DN. rewrite (proj2 (Z.ltb_lt _ _) WN) in NOK.
          (* + 0x104: li a4,-15 ; bltu a1,a4 *)
          zstep. zstep. destruct (Z_lt_le_dec wb (-15)) as [W15|W15].
          + br_t_by D1 ltac:(clear - D1 WBR WN W15; brlia D1). apply BADTAIL.
          + br_f_by D1 ltac:(clear - D1 WBR WN W15; brlia D1).
            rewrite (proj2 (Z.ltb_ge _ _) W15) in NOK. cbv beta iota zeta in NOK.
            assert (WS : 1 <= - wb <= 7).
            { destruct (Z_le_gt_dec 8 (- wb)) as [G|G]; [exfalso; apply NOK; split; [reflexivity| right; lia]| lia]. }
            (* li a4,0 ; negw a1,a1 ; add a5,a1,-8 ; li a6,8 ; bltu a5,a6 (not taken) ; + 0x120 bnez a1 (taken) *)
            zstep. zstep. first [rewrite (negw_land wb) by lia | rewrite (H_reset2U.negw_small wb) by lia].
            zstep. zstep. zstep. br_f_by D2 ltac:(clear - D2 WBR WS; brlia D2).
            zstep. br_t_by D3 ltac:(clear - D3 WBR WS; brlia D3). apply BADTAIL.
        - br_f_by DP ltac:(clear - DP WBR WP; brlia DP). clear DP. rewrite (proj2 (Z.ltb_ge _ _) WP) in NOK.
          (* + 0xcc: li a5,48 ; srlw a4,a1,4 ; bgeu a1,a5 *)
          zstep. zstep. rewrite (H_reset2U.srl4_small wb) by lia. zstep.
          destruct (Z_lt_le_dec wb 48) as [W48|W48].
          + rewrite (proj2 (Z.ltb_lt _ _) W48) in NOK. cbv beta iota zeta in NOK.
            br_f_by D1 ltac:(clear - D1 WBR WP W48; brlia D1).
            (* and a1,a1,15 ; add a4,a4,5 ; add a5,a1,-8 *)
            zstep. zstep. zstep.
            assert (LN : 0 <= Z.land wb 15) by (apply Z.land_nonneg; lia).
            assert (LH : Z.land wb 15 <= 15).
            { change (Z.land wb 15) with (Z.land wb (Z.ones 4)). rewrite (Z.land_ones wb 4) by lia.
              pose proof (Z.mod_pos_bound wb (2^4) ltac:(lia)). change (2^4) with 16 in *. lia. }
            assert (WS : 1 <= Z.land wb 15 <= 7).
            { destruct (Z.eq_dec (Z.land wb 15) 0) as [E0|E0];
                [exfalso; apply NOK; split; [reflexivity| left; exact E0]|].
              destruct (Z_le_gt_dec 8 (Z.land wb 15)) as [G|G]; [exfalso; apply NOK; split; [reflexivity| right; lia]| lia]. }
            (* li a6,8 ; bltu a5,a6 (not taken) ; j + 0x120 ; bnez a1 (taken) *)
            zstep. zstep. br_f_by D2 ltac:(clear - D2 WS; brlia D2).
            zstep. zstep. br_t_by D3 ltac:(clear - D3 WS; brlia D3). apply BADTAIL.
          + rewrite (proj2 (Z.ltb_ge _ _) W48) in NOK.
            br_t_by D1 ltac:(clear - D1 WBR WP W48; brlia D1).
            (* + 0xdc: add a4,a4,5 ; add a5,a1,-8 ; li a6,8 ; bltu a5,a6 (not taken) ; j + 0x120 ; bnez a1 (taken) *)
            zstep. zstep. zstep. zstep. br_f_by D2 ltac:(clear - D2 WBR W48; brlia D2).
            zstep. zstep. br_t_by D3 ltac:(clear - D3 WBR W48; brlia D3). apply BADTAIL. }
      intros y11 y14 y15 y16.
      unfold hide in MU5h, WM5h.
      (* the two steps since the hook (the memset, the init stores) as ONE write set *)
      assert (MU37 : munch [(pv + 56, pv + 64); (S, S + 7176)] m3 m7).
      { eapply munch_trans; [eapply H_ir2RunP.munch_sub; [| exact MU5h]; intros x H; cbn [outside] in H |- *; lia|].
        eapply H_ir2RunP.munch_sub; [| exact MU6]. intros x H. cbn [outside] in H |- *. lia. }
      assert (WM37 : wmono psegs m3 m7) by (eapply wmono_trans; [exact WM5h| exact WM6]).
      (* the frame, the stack, the z_stream's state / zfree / opaque cells at m7 (the stepper kept them) *)
      match type of FR5 with ?T => assert (FR7 : T) by exact FR5 end.
      assert (Z56b : rw_cells psegs m7 (pv + 56) [C8 (Z_to_bv 64 S)]) by exact Z56m.
      assert (ZZF7 : rw_cells psegs m7 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))]) by exact ZZF5.
      assert (OPQ7 : rw_cells psegs m7 (pv + 80) [C8 (Z_to_bv 64 0)]) by exact OPQ5.
      assert (MI7 : mem_inv psegs m7) by exact MI5.
      assert (ST7 : stk psegs m7 lo (bv_unsigned sp + -32)) by exact ST5.
      (* + 0x148: ld a1,80(a2) = opaque ; mv s2,a2 ; mv s1,a0 (= -2) ; mv a0,a1 ; mv a1,s0 ; jalr a3 (the zfree hook;
         ra = + 0x160) *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      apply evt_done.
        (* the replay: the grant's block joins the table, then ZF takes it out again: ONE raw_free, the zfree hook *)
        cbn [fst snd].
        apply implM_modify_seq.
        apply implM_getD'. cbv beta. cbn [d_blocks sd_blocks blk_lookup]. rewrite N.eqb_refl. cbv beta iota.
        apply implMD_bind_cps.
        (* the heap and the cells the hook reads, at m7 *)
        set (L1 := (q1, A1, req_fa 1 7176) : block).
        assert (WK37 : Forall (rclient_write_ok (L1 :: LB ++ LBL)) [(pv + 56, pv + 64); (S, S + 7176)]).
        { constructor; [plcPi PLC|].
          constructor; [right; right; exists L1; split; [left; reflexivity| unfold L1, req_fa; cbn [blk_addr blk_size fst snd]; clear - ES; lia]|].
          constructor. }
        assert (HP7 : RHEAP pst3 (L1 :: LB ++ LBL) m7) by (eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU37| exact WM37| exact WK37]).
        unfold hide in ERR3h. unfold RERRNO in ERR3h.
        assert (ERR7 : rw_cells psegs m7 RERRNO [C4 errv3]) by (unfold RERRNO; tr37b ERR3h MU37 WM37 ARB).
        assert (AUX7 : rauxv_ok m7 ab).
        { eapply rauxv_ok_frame; [exact AUX3| exact MU37| exact WM37|]. unfold RAUXV_CELL.
          repeat (constructor; [cbn [fst snd]; clear - PVAB PVB ES RA1 RA4 RA5 ATL LOSP SPAB AL; lia|]). constructor. }
        replace (Z_to_bv 64 S) with (Z_to_bv 64 (A1 + HOOK_HDR)) by (unfold HOOK_HDR; rewrite ES; reflexivity).
        eapply implMD_liftP.
        { eapply ZFR with (st := pst3) (LB := L1 :: LB ++ LBL) (p := q1) (A := A1) (n := req_fa 1 7176) (lo := lo) (ab := ab) (errv := errv3).
          - exact HP7.
          - left; reflexivity.
          - exact ERR7.
          - exact AUX7.
          - exact MI7.
          - rewrite USP. replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia. exact ST7.
          - exact ATL.
          - rewrite USP. unfold HOOK_STACK_P. clear - LOSP. lia.
          - rewrite USP. clear - SPAB. lia.
          - exact AB.
          - exact TP. }
        cbv beta. intros [] pst8 ms8
          (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m8
           & E8 & HP8 & SO8 & MI8 & ST8 & ERR8 & AUX8 & RP8).
        subst ms8. rewrite USP in RP8, ST8.
        apply evt_done. apply implM_modify_seq. apply implMD_ret.
        (* the heap after the free: the grant's block out again (its id is fresh: NoDup) *)
        assert (NIN : ~ In q1 (map blk_id (LB ++ LBL))).
        { pose proof (DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND3. cbn [map] in ND3.
          inversion ND3 as [| ? ? NIN' ND']. exact NIN'. }
        assert (LBR : lb_remove q1 (L1 :: LB ++ LBL) = LB ++ LBL).
        { rewrite (HookUProof.lb_remove_cons_drop q1 L1 (LB ++ LBL) eq_refl). apply HookUProof.lb_remove_notin'. exact NIN. }
        rewrite LBR in HP8, RP8.
        (* the cells the epilogue reads / writes, across the zfree hook (RP8: client memory of the heap without the
           grant, X empty): the frame (stack), strm->state (the z_stream's block) *)
        match type of FR7 with rw_cells _ _ ?A ?cs =>
          assert (FR8 : rw_cells psegs m8 A cs) by (eapply rpres_rw_cells; [exact RP8| exact FR7| left; lia| intros a Ha []])
        end.
        assert (Z56c : rw_cells psegs m8 (pv + 56) [C8 (Z_to_bv 64 S)]).
        { eapply rpres_rw_cells; [exact RP8| exact Z56b| plcPi PLC| intros a Ha []]. }
        clear Z56b.
        assert (ERR8h : hide (rw_cells psegs m8 RERRNO [C4 errv3])) by exact ERR8. clear ERR8.
        pose proof (munch_refl [(pv + 56, pv + 64)] m8) as MU9.
        pose proof (wmono_refl psegs m8) as WM9.
        replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x160)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x160)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        (* + 0x160: mv a4,s1 (= -2) ; sd zero,56(s2) (strm->state = NULL) ; ld ra / s0 / s1 / s2 ; addi sp ; mv a0,a4 ;
           ret *)
        zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR8 ST8 (bv_unsigned sp). zstep. zstep. zstep.
        match type of MU9 with munch _ _ ?mm => rename mm into m9 end.
        apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done.
        exact (init2_P2_refused2 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD NOK q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 OPQ3 LBODY PT v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m7 MI5 FR5 ST5 ZZA5 ZZF5 OPQ5 MU5h WM5h LZ MU6 WM6 Z56m C0 CM y11 y14 y15 y16 MU37 WM37 FR7 ZZF7 OPQ7 MI7 ST7 L1 eq_refl WK37 HP7 ERR7 AUX7 pst8 t0a t1a t2a a0a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a m8 HP8 SO8 m9 MI8 AUX8 RP8 NIN LBR ERR8h MU9 WM9 Z56c ST8).
  Qed.
  Lemma init2_P2_refused :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (ZKh : hide (rw_cells psegs m pv [C8 z64] /\ rw_cells psegs m (pv + 8) [C4 z64] /\ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 16) [C8 z64] /\ rw_cells psegs m (pv + 24) [C8 z64] /\ rw_cells psegs m (pv + 32) [C4 z64] /\ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 40) [C8 z64] /\ rw_cells psegs m (pv + 56) [C8 z64] /\ rw_cells psegs m (pv + 88) [C4 z64] /\ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 96) [C8 z64] /\ rw_cells psegs m (pv + 104) [C8 z64]))
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (FR0 : rw_cells psegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (bad : bool)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (bad, wr, w))
      (NOK : ~ H_reset2U.ir2_ok wb),
    evt psegs (fun ms' : machine_state => implM psegs (match Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_fa G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) wb {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}) (fun p : inflate_state * zstrm * Z * zghost => (let '(s, z, ret) := p.1 in if negb (ret =? Z_OK) then fun s12 : zghost => ZIface.sret (None, zret0 z ret) {| zg_tick := zg_tick s12; zg_sched32 := zg_sched32 s12; zg_cfg := zg_cfg s12; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log s12 |} else ZIface.sret (Some s, zret0 z ret)) p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 112)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 wb)) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (-6))) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z))) fc None m0 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST junk FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD NOK.
      (* windowBits refused: inflateReset2 answers Z_STREAM_ERROR and the state is freed again *)
      rewrite (ir2_init_badPi _ _ _ wb) by first [reflexivity| exact NOK].
      cbn [Prog.mbind fst snd negb Z.eqb Z_OK Z_STREAM_ERROR Pos.eqb].
      cbn [ZIface.sbind ZIface.sret zfree hooksD zg_log zg_tick zg_sched32 zg_cfg Prog.mbind fst snd].
      apply evt_done. cbn [rev app zg_log replayD].
      apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
      cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A1
                  & E4 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4. rewrite USP in RP3, ST3.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      (* the grant: its block, the state struct S = A1 + 32 and its 7176 junk bytes *)
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
      unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
      unfold HOOK_HDR in *.
      change (Z.to_nat (1 * 7176)) with 7176%nat in BODY1.
      assert (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3])) by exact ERR3.
      (* the new block lies apart from the z_stream's block (a client block of the old heap) *)
      assert (PVS : pv + 112 <= A1 + 32 \/ A1 + 32 + 7176 <= pv).
      { apply apart_of_pointwise; [lia| lia|]. intros a Ha Hb.
        apply (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 A1 _ (bv_unsigned sp) a HP3); [| lia| unfold req_fa; lia].
        plcPi PLC. }
      remember (A1 + 32) as S eqn:ES.
      pose proof (@ATOP_hi rc) as AH.
      pose proof (conj PVS (conj PVB (conj ES (conj RA1 (conj RA4 (conj RA5 (conj ATL (conj LOSP (conj AL PV0))))))))) as ARB0.
      match type of ARB0 with ?T => assert (ARB : hide T) by exact ARB0 end. clear ARB0.
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      assert (K56' : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K56 MU WM.
      assert (Z56 : rw_cells psegs m3 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi K56' RP3 PLC. clear K56'.
      assert (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))]) by zs_over_hookPi ZZA RP3 PLC.
      assert (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))]) by zs_over_hookPi ZZF RP3 PLC.
      assert (OPQ3 : rw_cells psegs m3 (pv + 80) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi ZOP RP3 PLC.
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegs m3 A cs)
          by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
      (* the grant's own bytes: the first 8 (the strm cell, stored after the memset) and the 7168 bytes the plain
         memset zeroes *)
      assert (BODYS : rw_cells psegs m3 S [CB 7176 body1]) by (first [exact BODY1 | rewrite ES; exact BODY1]).
      assert (LBODY : length body1 = 7176%nat) by (destruct BODYS as [[[W _] _] _]; exact W).
      rewrite <- LBODY in BODYS.
      pose proof (piece_cb m3 S body1 0 8 BODYS ltac:(rewrite LBODY; apply Nat.leb_le; vm_compute; reflexivity)) as P0.
      pose proof (piece_cb m3 S body1 8 7168 BODYS ltac:(rewrite LBODY; apply Nat.leb_le; vm_compute; reflexivity)) as PT.
      change (Z.of_nat 0) with 0 in P0. rewrite Z.add_0_r in P0. change (Z.of_nat 8) with 8 in PT.
      destruct (cells8_c8 _ _ _ P0 eq_refl) as (v0 & C0m3). clear P0 BODYS.
      (* + 0x80: beqz a0 ; mv s0,a0 ; add a0,a0,8 ; li a2,7 ; sll a2,a2,10 ; li a1,0 ; jal memset (zlib 1.4's zmemzero;
         the plain build zeroes the state from its second field on: [S + 8, S + 7176)) *)
      zstep. first [ br_f_by B7 ltac:(pose proof (@ATOP_hi rc) as AHq; clear - B7 ES RA1 RA4 AHq; brlia B7); try clear B7 | bf B7 ].   (*     speed: beqz on S = A1 + 32, refuted over its range only *) zstep. zstep. zstep. zstep. zstep. zstep.
      eapply memset_Z0 with (D := S + 8) (n := 7168) (junk := ZiInitCellP.sl body1 8 7168);
        [clear - ES RA1; lia| clear - ES RA4 AH; lia| lia| exact PT| exact MI3|].
      intros t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB.
        exact (init2_P2_refused1b d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD NOK q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB Z56 ZZA3 ZZF3 OPQ3 FR1 LBODY PT v0 C0m3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB).
  Qed.
  (** init2_P2_tail:      split of the walk lemma init2_P2 (              for G10): the text of base l.1071-1230 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  Lemma init2_P2_tail :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (K0 : rw_cells psegs m pv [C8 z64])
      (K8 : rw_cells psegs m (pv + 8) [C4 z64])
      (K12 : rw_cells psegs m (pv + 12) [CB 4 (zb 4)])
      (K16 : rw_cells psegs m (pv + 16) [C8 z64])
      (K24 : rw_cells psegs m (pv + 24) [C8 z64])
      (K32 : rw_cells psegs m (pv + 32) [C4 z64])
      (K36 : rw_cells psegs m (pv + 36) [CB 4 (zb 4)])
      (K40 : rw_cells psegs m (pv + 40) [C8 z64])
      (K56 : rw_cells psegs m (pv + 56) [C8 z64])
      (K88 : rw_cells psegs m (pv + 88) [C4 z64])
      (K92 : rw_cells psegs m (pv + 92) [CB 4 (zb 4)])
      (K96 : rw_cells psegs m (pv + 96) [C8 z64])
      (K104 : rw_cells psegs m (pv + 104) [C8 z64])
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (false, wr, w))
      (WOK : w = 0 \/ 8 <= w <= 15)
      (WRR : 0 <= wr <= 7)
      (ist1 : inflate_state)
      (Eist1 : ist1 = init_st2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) hook_X m0 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (body1 : list byte)
      (S : Z)
      (ES : S = A1 + 32)
      (BODY1 : rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1])
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (MI3 : mem_inv psegs m3)
      (ST3 : stk psegs m3 lo (bv_unsigned sp - 32))
      (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RA5 : A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1)
      (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3]))
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (AH : ATOP <= 140737479966720)
      (ARB : hide ((pv + 112 <= S \/ S + 7176 <= pv) /\ (pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv) /\ S = A1 + 32 /\ 0 < A1 /\ A1 + (32 + 1 * 7176) <= ATOP /\ (A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1) /\ ATOP <= lo /\ lo + 16384 <= bv_unsigned sp /\ 140735332483072 <= ATOP /\ 0 < pv))
      (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (LBODY : length body1 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))
      (BODYh : hide (rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1]))
      (PT : rw_cells psegs m3 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (ZiInitCellP.sl body1 8 (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))])
      (v0 : word)
      (t0m : word)
      (t1m : word)
      (t2m : word)
      (a1m : word)
      (a2m : word)
      (a3m : word)
      (a4m : word)
      (a5m : word)
      (a6m : word)
      (a7m : word)
      (t3m : word)
      (t4m : word)
      (t5m : word)
      (t6m : word)
      (m5 : mem)
      (m6 : mem)
      (MI5 : mem_inv psegs m6)
      (FR5 : rw_cells psegs m6 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (ST5 : stk psegs m6 lo (bv_unsigned sp - 32))
      (ZZA5 : rw_cells psegs m6 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF5 : rw_cells psegs m6 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (Z16m : rw_cells psegs m6 (pv + 16) [C8 z64])
      (Z40m : rw_cells psegs m6 (pv + 40) [C8 z64])
      (Z48m : rw_cells psegs m6 (pv + 48) [C8 z64])
      (Z88m : rw_cells psegs m6 (pv + 88) [C4 z64])
      (Z96m : rw_cells psegs m6 (pv + 96) [C8 z64])
      (MU5h : hide (munch [(S + 8, S + 8 + 7168)] m3 m5))
      (WM5h : hide (wmono psegs m3 m5))
      (LZ : length (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))
      (ZBh : hide (rw_cells psegs m5 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))]))
      (MU6 : munch [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); ( S + 16, S + 24); (S + 64, S + 72)] m5 m6)
      (WM6 : wmono psegs m5 m6)
      (Z56m : rw_cells psegs m6 (pv + 56) [C8 (Z_to_bv 64 S)])
      (C0 : rw_cells psegs m6 S [C8 (Z_to_bv 64 pv)])
      (CM : rw_cells psegs m6 (S + 8) [C4 (Z_to_bv 64 16180)])
      (y15 : word)
      (y16 : word)
      (Q16 : rw_cells psegs m6 (S + 16) [C4 (Z_to_bv 64 wr)])
      (Q20 : rw_cells psegs m6 (S + 20) [C4 (Z_to_bv 64 wr)])
      (Q64 : rw_cells psegs m6 (S + 64) [C4 (Z_to_bv 64 w)])
      (Q68 : rw_cells psegs m6 (S + 68) [C4 (Z_to_bv 64 w)])
      (Q12 : rw_cells psegs m6 (S + 12) [C4 z64])
      (Q24 : rw_cells psegs m6 (S + 24) [C8 z64])
      (Q32 : rw_cells psegs m6 (S + 32) [C4 z64])
      (Q48 : rw_cells psegs m6 (S + 48) [C8 z64])
      (Q56 : rw_cells psegs m6 (S + 56) [C8 z64])
      (Q72 : rw_cells psegs m6 (S + 72) [C8 z64])
      (Q80 : rw_cells psegs m6 (S + 80) [C4 z64])
      (C88 : rw_cells psegs m6 (S + 88) [C8 z64])
      (Q96 : rw_cells psegs m6 (S + 96) [C8 z64])
      (Q104 : rw_cells psegs m6 (S + 104) [C4 z64])
      (Q120 : rw_cells psegs m6 (S + 120) [C8 z64])
      (Q128 : rw_cells psegs m6 (S + 128) [C8 z64])
      (Q160 : rw_cells psegs m6 (S + 160) [C8 z64])
      (Q7160 : rw_cells psegs m6 (S + 7160) [C8 z64])
      (SPZ : bv_unsigned sp + -32 = bv_unsigned sp - 32)
      (m7 : mem)
      (z11 : word)
      (z12 : word)
      (z13 : word)
      (z14 : word)
      (z15 : word)
      (MU7 : munch ((bv_unsigned sp + -32 - 32, bv_unsigned sp + -32) :: (S + 68, S + 72) :: H_reset2U.ir_body_W pv S) m6 m7)
      (WM7 : wmono psegs m6 m7)
      (MI7 : mem_inv psegs m7)
      (ST7 : stk psegs m7 lo (bv_unsigned sp + -32))
      (N68 : rw_cells psegs m7 (S + 68) [C4 (Z_to_bv 64 w)])
      (NEW7 : H_ir2RunP.ir_new pv S m7 wr z64),
    implM psegs (match (Some q1, d).1 with | Some p => modify (fun d0 : DS => sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (fun (pr : () * DS) (s' : PState) (ms' : machine_state) => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}));;; ret (Some ist1, zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := if wr =? 0 then 0 else Z.land wr 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) pr.2) s' (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0'0 t1'0 t2'0 a1 a2 a3 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms') (MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x13c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m (Z_to_bv 64 S) (Z_to_bv 64 pv) z64 z11 z12 z13 z14 z15 y16 a7m (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m) FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x13c)%Z)))) fc' None m7 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 Eist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 LBODY BODYh PT v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m6 MI5 FR5 ST5 ZZA5 ZZF5 Z16m Z40m Z48m Z88m Z96m MU5h WM5h LZ ZBh MU6 WM6 Z56m C0 CM y15 y16 Q16 Q20 Q64 Q68 Q12 Q24 Q32 Q48 Q56 Q72 Q80 C88 Q96 Q104 Q120 Q128 Q160 Q7160 SPZ m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 ST7 N68 NEW7.
        match type of FR5 with rw_cells _ _ ?A ?cs => assert (FR7 : rw_cells psegs m7 A cs) by tr7b FR5 MU7 WM7 ARB end.
        assert (N20 : rw_cells psegs m7 (S + 20) [C4 (Z_to_bv 64 wr)]) by tr7b Q20 MU7 WM7 ARB.
        assert (N64 : rw_cells psegs m7 (S + 64) [C4 (Z_to_bv 64 w)]) by tr7b Q64 MU7 WM7 ARB.
        apply implM_prefix'.
        replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x13c)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x13c)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        (* + 0x13c: beqz a0 (taken, to + 0x184) ; li a4,0 ; j + 0x168 ; ld ra / s0 / s1 / s2 ; addi sp ; mv a0,a4 ; ret *)
        zstep. bt B9. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR7 ST7 (bv_unsigned sp). zstep. zstep. zstep.
        apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done.
        (* ---- the post ---- *)
        unfold hide in ZBh, ERR3h, MU5h, WM5h, BODYh. unfold RERRNO in ERR3h.
        assert (EI : ist1 = init_st2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w) by exact Eist1.   (* split: ist1 is a premise now *)
        set (L1 := (q1, A1, req_fa 1 7176) : block).
        destruct NEW7 as (N8 & N16 & N24 & N32 & N48 & N56 & N72 & N80 & N96 & N104 & N120 & N128 & N160 & N7160
                          & P16 & P40 & P48 & P88 & P96).
        (* the three steps since the hook (the memset, the init stores, inflateReset2) as ONE write set *)
        assert (MU37 : munch [(bv_unsigned sp - 64, bv_unsigned sp - 32); (pv + 16, pv + 24); (pv + 40, pv + 64); (pv + 88, pv + 92);
                              (pv + 96, pv + 104); (S, S + 7176)] m3 m7).
        { eapply munch_trans; [eapply H_ir2RunP.munch_sub; [| exact MU5h]; intros x H; cbn [outside] in H |- *; lia|].
          eapply munch_trans; [eapply H_ir2RunP.munch_sub; [| exact MU6]; intros x H; cbn [outside] in H |- *; lia|].
          eapply H_ir2RunP.munch_sub; [| exact MU7]. intros x H. unfold H_reset2P.ir_body_W. cbn [outside] in H |- *. lia. }
        assert (WM37 : wmono psegs m3 m7) by (eapply wmono_trans; [exact WM5h| eapply wmono_trans; [exact WM6| exact WM7]]).
        (* the write set lies in the grown heap's client blocks (or the frame below sp) *)
        assert (WK37 : Forall (rclient_write_ok (L1 :: LB ++ LBL))
                         [(bv_unsigned sp - 64, bv_unsigned sp - 32); (pv + 16, pv + 24); (pv + 40, pv + 64); (pv + 88, pv + 92);
                          (pv + 96, pv + 104); (S, S + 7176)]).
        { constructor; [left; cbn [fst]; clear - ATL LOSP; lia|].
          do 4 (constructor; [plcPi PLC|]).
          constructor; [right; right; exists L1; split; [left; reflexivity| unfold L1, req_fa; cbn [blk_addr blk_size fst snd]; clear - ES; lia]|].
          constructor. }
        assert (HP7 : RHEAP pst3 (L1 :: LB ++ LBL) m7) by (eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU37| exact WM37| exact WK37]).
        assert (AUX7 : rauxv_ok m7 ab).
        { eapply rauxv_ok_frame; [exact AUX3| exact MU37| exact WM37|]. unfold RAUXV_CELL.
          repeat (constructor; [cbn [fst snd]; clear - PVAB PVB ES RA1 RA4 RA5 ATL LOSP SPAB AL; lia|]). constructor. }
        assert (ERR7 : rw_cells psegs m7 RERRNO [C4 errv3]) by (unfold RERRNO; tr37b ERR3h MU37 WM37 ARB).
        assert (AEF7 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m7 (dd_tick d)).
        { destruct AEF3 as (E1 & E2 & E3 & (rst & RL3 & E4)). unfold PAEF_BLOCK, PAEF_EXT in *.
          split; [tr37b E1 MU37 WM37 ARB|]. split; [tr37b E2 MU37 WM37 ARB|]. split; [tr37b E3 MU37 WM37 ARB|].
          exists rst. split; [exact RL3| tr5bE E4 MU37 WM37 ARB]. }
        (* the client addresses the run keeps: off the z_stream, the fresh block and the frames *)
        assert (CLI : forall a, rclient_addr (LB ++ LBL) (bv_unsigned sp) a -> ~ ziiX pv a ->
                        ~ (pv <= a < pv + 112) /\ ~ (A1 <= a < A1 + 7208) /\ ~ (bv_unsigned sp - 64 <= a < bv_unsigned sp)).
        { intros a HC HX. split; [intros H; apply HX; left; exact H|]. split.
          - pose proof (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 A1 (req_fa 1 7176) (bv_unsigned sp) a HP3 HC ltac:(clear - ATL LOSP; lia)) as NF.
            unfold req_fa, ZRepP.HOOK_HDR in NF. clear - NF. lia.
          - destruct HC as [H|[(H & _)|(b & Hb & Hr)]]; [clear - H; lia| clear - H AL ATL LOSP; lia|].
            pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _).
            clear - Hr R4 ATL LOSP. lia. }
        assert (RP7 : rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m3 m7).
        { eapply rpres_of_munch'; [exact MU37| exact WM37|]. intros a Ha HC HX. destruct (CLI a HC HX) as (NA1 & NA2 & NA3).
          cbn [outside]. clear - NA1 NA2 NA3 ES. repeat split; try exact I; lia. }
        (* the z_stream's cells at m7 *)
        assert (OPQ7 : rw_cells psegs m7 (pv + 80) [C8 (Z_to_bv 64 0)]).
        { assert (C : rw_cells psegs m3 (pv + 80) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi ZOP RP3 PLC. tr37b C MU37 WM37 ARB. }
        Ltac zs_m7b K m0 m3 MU WM RP3 PLC MU37 WM37 ARB :=
          match type of K with rw_cells _ _ ?A ?cs =>
            let C := fresh "C" in let C' := fresh "C" in
            assert (C : rw_cells psegs m0 A cs) by zs_to_m0 K MU WM;
            assert (C' : rw_cells psegs m3 A cs) by zs_over_hookPi C RP3 PLC;
            tr37b C' MU37 WM37 ARB
          end.
        assert (Y0 : rw_cells psegs m7 pv [C8 (Z_to_bv 64 0)]) by zs_m7b K0 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y8 : rw_cells psegs m7 (pv + 8) [C4 (Z_to_bv 64 0)]) by zs_m7b K8 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y24 : rw_cells psegs m7 (pv + 24) [C8 (Z_to_bv 64 0)]) by zs_m7b K24 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y32 : rw_cells psegs m7 (pv + 32) [C4 (Z_to_bv 64 0)]) by zs_m7b K32 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y104 : rw_cells psegs m7 (pv + 104) [C8 (Z_to_bv 64 0)]) by zs_m7b K104 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y56 : rw_cells psegs m7 (pv + 56) [C8 (Z_to_bv 64 S)]) by tr7b Z56m MU7 WM7 ARB.
        assert (Y64 : rw_cells psegs m7 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))]) by tr37b ZZA3 MU37 WM37 ARB.
        assert (Y72 : rw_cells psegs m7 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))]) by tr37b ZZF3 MU37 WM37 ARB.
        (* isk_wr r7 (pc-inflate): the z_stream's 112 bytes are writable at m7, piece by piece (the padding at 12 / 36 / 92
           carried as the other fresh cells are) *)
        assert (WZ7 : wr_at psegs m7 pv 112).
        { assert (Y12 : rw_cells psegs m7 (pv + 12) [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 4)]) by zs_m7b K12 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
          assert (Y36 : rw_cells psegs m7 (pv + 36) [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 4)]) by zs_m7b K36 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
          assert (Y92 : rw_cells psegs m7 (pv + 92) [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 4)]) by zs_m7b K92 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
          apply ZiRepP.wr_at_strm_parts;
            [exact (proj2 Y0)| exact (proj2 Y8)| exact (proj2 Y12)| exact (proj2 P16)| exact (proj2 Y24)| exact (proj2 Y32)
            | exact (proj2 Y36)| exact (proj2 P40)| exact (proj2 P48)| exact (proj2 Y56)| exact (proj2 Y64)| exact (proj2 Y72)
            | exact (proj2 OPQ7)| exact (proj2 P88)| exact (proj2 Y92)| exact (proj2 P96)| exact (proj2 Y104)]. }
        (* the state struct at m7: the init stores' cells, inflateReset2's, and the memset's zeros elsewhere *)
        assert (AG : forall x, S + 36 <= x < S + 48 \/ S + 84 <= x < S + 96 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
                             \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m7 (wa x) = m5 (wa x)).
        { intros x Hx. assert (X0 : 0 <= x < 2^64) by (clear - Hx ES RA1 RA4 AH; lia).
          transitivity (m6 (wa x)).
          - apply MU7. rewrite wa_unsigned by (clear - X0; lia). unfold H_reset2P.ir_body_W. cbn [outside].
            clear - Hx PVS ES RA4 ATL LOSP. repeat split; try exact I; lia.
          - apply MU6. rewrite wa_unsigned by (clear - X0; lia). cbn [outside].
            clear - Hx PVS ES. repeat split; try exact I; lia. }
        assert (C0' : rw_cells psegs m7 S [C8 (Z_to_bv 64 pv)]) by tr7b C0 MU7 WM7 ARB.
        destruct (init_rep2Pi m5 m7 S pv (Z.to_N (d_alloc_n d)) wr w ltac:(clear - WRR; lia) ltac:(clear - WOK; lia) ZBh AG
                    ltac:(clear - ES RA1; lia) ltac:(clear - ES RA4 AH; lia) ltac:(clear - PV0 PVB AH; lia)
                    C0' N8 N16 N20 N24 N32 N48 N56 N64 N68 N72 N80 N96 N104 N120 N128 N160 N7160) as (IS1 & IS2 & IS3).
        assert (WA5 : wr_at psegs m5 S 7176).
        { (* the plain memset leaves the first 8 bytes: the whole block is writable since the grant *)
          eapply wr_at_transport; [| exact WM5h].
          eapply rw_cells_wr_at; [exact BODYh|]. change (Z.of_nat (cells_size [CB 7176 body1])) with 7176. lia. }
        (* the post, conjunct by conjunct *)
        do 16 eexists. exists m7, errv3, [(Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state))], [L1].
        split; [reflexivity|]. split; [exact FRM3|].
        split; [rewrite d_alloc_n_sd; reflexivity|].
        split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by (clear - AN0 AN1; lia); unfold ZI_TICKS; clear - AN0 AN1; lia|].
        split.
        { intros b0 Hb. cbn [map fst In] in Hb. destruct Hb as [<-|[]]. rewrite d_alloc_n_sd. cbn [zg_tick].
          rewrite m32_small by (clear - AN0 AN1; lia). rewrite Z2N.id by (clear - AN0; lia). clear - AN0 AN1. lia. }
        split; [cbn [map fst]; constructor; [intros []| constructor]|].
        split; [unfold L1; cbn; repeat split|].
        split; [eapply DP.RMalloc_iface.RHEAP_perm; [exact HP7| cbn [app]; apply Permutation.Permutation_middle]|].
        split; [exact SO3|].
        split; [unfold dd_tick in AEF7; exact AEF7|].
        split; [exact MI7|]. split; [exact ST7|]. split; [exact ERR7|]. split; [exact AUX7|].
        split.
        { eapply rpres_trans; [eapply rpres_trans|].
          - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| clear - AL ATL; lia].
            constructor; [right; cbn [fst snd]; clear - LOSP; split; lia|
                          constructor; [left; cbn [fst snd]; intros a Ha; unfold ziiX, ZSTRM_SIZE'; left; clear - Ha; lia| constructor]].
          - eapply rpres_weaken; [exact RP3| clear - LOSP; lia| auto| intros a Ha; right; exact Ha].
          - exact RP7. }
        cbn [zr_rc zr_strm zret0].
        split; [unfold Z_OK; clear - AN0; lia|]. split; [reflexivity|].
        rewrite EI.
        split; [unfold inf_blks; rewrite init_st2_selfPi, init_st2_wblkPi; cbn [map fst oblk]; apply Permutation.Permutation_refl|].
        split; [| apply init_st2_headPi].
        unfold ZiRepP.srep_inf, ZiRepP.srep_inf_hz, ZiRepP.srep_inf_x, ZiRepP.srep_inf_x_hz.
        (* the twin is the model's own state: zlib 1.4 zeroes the grant, so neither reads its bytes *)
        exists (init_st2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w).
        split; [split; [apply seq_init2Pi; [clear - WRR; lia| clear - WOK; lia]| reflexivity]|].
        exists S, 0, 0. unfold ZiRepP.srep_inf_at, ZiRepP.srep_inf_at_hz.
        split.
        { unfold ZRepP.zsrep, ZRepP.zsrep_hz. cbn [zs_total_in zs_total_out zs_data_type zs_adler zs_msg].
          split; [exact Y56|]. split; [exact Y64|]. split; [exact Y72|]. split; [exact OPQ7|].
          split; [exact P16|]. split; [exact P40|]. split; [exact P88|]. split; [destruct (wr =? 0); exact P96|].
          split; [exists 0; split; [reflexivity| exact P48]|].
          split; [exists (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0);
                  split; [rewrite Z.add_0_r; exact Y0| split; [exact Y8| split; [exact Y24| split; [exact Y32| exact Y104]]]]|].
          assert (LA : 0 <= Z.land wr 1 <= 1)
            by (pose proof (Z.land_ones wr 1 ltac:(lia)) as E; change (Z.ones 1) with 1 in E; rewrite E;
                pose proof (Z.mod_pos_bound wr (2^1) ltac:(lia)); lia).
          clear - PV0 PV8 PVB AH LA. destruct (wr =? 0); repeat match goal with |- _ /\ _ => split end; lia. }
        split; [rewrite init_st2_headPi; exact eq_refl|].
        split; [exact IS1|]. split; [exact IS2|].
        split; [intros H; exfalso; apply H; reflexivity|].
        split; [exact IS3|].
        split.
        { unfold ZiRepP.isk_blocks, ZiRepP.isk_blocks_hz. rewrite init_st2_selfPi, init_st2_wblkPi. split; [| exact eq_refl].
          unfold ZRepP.grant_at, ZRepP.grant_at_hz. exists L1. split; [cbn [bmap app]; rewrite N.eqb_refl; reflexivity|].
          unfold L1, ZiRepP.IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, req_fa. cbn [blk_addr blk_size fst snd]. clear - ES. lia. }
        split.
        { unfold ZiRepP.isk_wr. split; [| split; [intros H; exfalso; apply H; reflexivity| exact WZ7]].
          unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE.
          eapply wr_at_transport; [eapply wr_at_transport; [exact WA5| exact WM6]| exact WM7]. }
        split; [unfold ZiRepP.isk_apart, ZiRepP.IS_SIZE, ISLayout.isl_SIZE; split; [exact PVS| intros H; exfalso; apply H; reflexivity]|].
        unfold ZiRepP.isk_inv, ZiRepP.IS_SIZE, ISLayout.isl_SIZE. rewrite init_st2_wblkPi, init_st2_wsizePi.
        split; [clear - ES RA2; lia|].
        split; [clear - ES RA1 RA5; lia|].
        split; [clear - ES RA4 AH; lia|].
        split; [split; intros _; reflexivity|].
        split; [intros H; exfalso; apply H; reflexivity|].
        split; [left; reflexivity|].
        split; intros H; exfalso; apply H; reflexivity.
  Qed.
  (** init2_P2_acc2:      split of the walk lemma init2_P2 (              for G10): the text of base l.1513-1569 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  Lemma init2_P2_acc2 :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (K0 : rw_cells psegs m pv [C8 z64])
      (K8 : rw_cells psegs m (pv + 8) [C4 z64])
      (K12 : rw_cells psegs m (pv + 12) [CB 4 (zb 4)])
      (K16 : rw_cells psegs m (pv + 16) [C8 z64])
      (K24 : rw_cells psegs m (pv + 24) [C8 z64])
      (K32 : rw_cells psegs m (pv + 32) [C4 z64])
      (K36 : rw_cells psegs m (pv + 36) [CB 4 (zb 4)])
      (K40 : rw_cells psegs m (pv + 40) [C8 z64])
      (K56 : rw_cells psegs m (pv + 56) [C8 z64])
      (K88 : rw_cells psegs m (pv + 88) [C4 z64])
      (K92 : rw_cells psegs m (pv + 92) [CB 4 (zb 4)])
      (K96 : rw_cells psegs m (pv + 96) [C8 z64])
      (K104 : rw_cells psegs m (pv + 104) [C8 z64])
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (false, wr, w))
      (WOK : w = 0 \/ 8 <= w <= 15)
      (WRR : 0 <= wr <= 7)
      (ist1 : inflate_state)
      (Eist1 : ist1 = init_st2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) hook_X m0 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (body1 : list byte)
      (S : Z)
      (ES : S = A1 + 32)
      (BODY1 : rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1])
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (MI3 : mem_inv psegs m3)
      (ST3 : stk psegs m3 lo (bv_unsigned sp - 32))
      (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RA5 : A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1)
      (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3]))
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (AH : ATOP <= 140737479966720)
      (ARB : hide ((pv + 112 <= S \/ S + 7176 <= pv) /\ (pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv) /\ S = A1 + 32 /\ 0 < A1 /\ A1 + (32 + 1 * 7176) <= ATOP /\ (A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1) /\ ATOP <= lo /\ lo + 16384 <= bv_unsigned sp /\ 140735332483072 <= ATOP /\ 0 < pv))
      (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (LBODY : length body1 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))
      (BODYh : hide (rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1]))
      (PT : rw_cells psegs m3 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (ZiInitCellP.sl body1 8 (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))])
      (v0 : word)
      (t0m : word)
      (t1m : word)
      (t2m : word)
      (a1m : word)
      (a2m : word)
      (a3m : word)
      (a4m : word)
      (a5m : word)
      (a6m : word)
      (a7m : word)
      (t3m : word)
      (t4m : word)
      (t5m : word)
      (t6m : word)
      (m5 : mem)
      (mm6 : mem)
      (MI5 : mem_inv psegs mm6)
      (FR5 : rw_cells psegs mm6 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (ST5 : stk psegs mm6 lo (bv_unsigned sp - 32))
      (ZZA5 : rw_cells psegs mm6 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF5 : rw_cells psegs mm6 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (Z16m : rw_cells psegs mm6 (pv + 16) [C8 z64])
      (Z40m : rw_cells psegs mm6 (pv + 40) [C8 z64])
      (Z48m : rw_cells psegs mm6 (pv + 48) [C8 z64])
      (Z88m : rw_cells psegs mm6 (pv + 88) [C4 z64])
      (Z96m : rw_cells psegs mm6 (pv + 96) [C8 z64])
      (MU5h : hide (munch [(S + 8, S + 8 + 7168)] m3 m5))
      (WM5h : hide (wmono psegs m3 m5))
      (LZ : length (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))
      (ZBl : hide (rw_cells psegs m5 (S + 8) [CB (length (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))) (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))]))
      (ZBh : hide (rw_cells psegs m5 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))]))
      (Q16 : rw_cells psegs mm6 (S + 16) [C4 z64])
      (Q20 : rw_cells psegs mm6 (S + 20) [C4 z64])
      (Q64 : rw_cells psegs mm6 (S + 64) [C4 z64])
      (Q68 : rw_cells psegs mm6 (S + 68) [C4 z64])
      (MU6 : munch [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); ( S + 16, S + 24); (S + 64, S + 72)] m5 mm6)
      (WM6 : wmono psegs m5 mm6)
      (Z56m : rw_cells psegs mm6 (pv + 56) [C8 (Z_to_bv 64 S)])
      (C0 : rw_cells psegs mm6 S [C8 (Z_to_bv 64 pv)])
      (CM : rw_cells psegs mm6 (S + 8) [C4 (Z_to_bv 64 16180)])
      (y15 : word)
      (y16 : word),
    evt psegs (fun ms' : machine_state => implM psegs (match (Some q1, d).1 with | Some p => modify (fun d0 : DS => sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (fun (pr : () * DS) (s' : PState) (ms'0 : machine_state) => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}));;; ret (Some ist1, zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := if wr =? 0 then 0 else Z.land wr 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) pr.2) s' (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'1 : machine_state) => let '(os, zr, d') := r in exists (t0'0 t1'0 t2'0 a1 a2 a3 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms'0) ms') (MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) (Z_to_bv 64 w) (Z_to_bv 64 pv) (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z))) (Z_to_bv 64 wr) y15 y16 a7m (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m) FR' (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x124)%Z))) fc' None mm6 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 Eist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 LBODY BODYh PT v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 mm6 MI5 FR5 ST5 ZZA5 ZZF5 Z16m Z40m Z48m Z88m Z96m MU5h WM5h LZ ZBl ZBh Q16 Q20 Q64 Q68 MU6 WM6 Z56m C0 CM y15 y16.
      (* + 0x124: sw a4,16(s0) (wrap) ; sw a4,20(s0) (reqwrap) ; sw a1,64(s0) (reqbits) ; sw a1,68(s0) (wbits) ;
         mv a0,a2 ; jal inflateReset *)
      (*     speed: the run below writes only Q16 / Q20 / Q64 / Q68: the other eleven cells ride hidden, carried after it by MUs *)
      pose proof (munch_refl [(S + 16, S + 24); (S + 64, S + 72)] mm6) as MUs. pose proof (wmono_refl psegs mm6) as WMs.
      hideQi FR5. hideQi ZZA5. hideQi ZZF5. hideQi Z16m. hideQi Z40m. hideQi Z48m. hideQi Z88m. hideQi Z96m.
      hideQi Z56m. hideQi C0. hideQi CM.
      zstep. zstep. zstep. zstep. zstep. zstep.
      match type of MU6 with munch _ _ ?mm => rename mm into m6 end.
      unfold hide in FR5, ZZA5, ZZF5, Z16m, Z40m, Z48m, Z88m, Z96m, Z56m, C0, CM.
      trQPi FR5 MUs WMs ARB. trQPi ZZA5 MUs WMs ARB. trQPi ZZF5 MUs WMs ARB. trQPi Z16m MUs WMs ARB.
      trQPi Z40m MUs WMs ARB. trQPi Z48m MUs WMs ARB. trQPi Z88m MUs WMs ARB. trQPi Z96m MUs WMs ARB.
      trQPi Z56m MUs WMs ARB. trQPi C0 MUs WMs ARB. trQPi CM MUs WMs ARB.
      clear MUs WMs.
      (*     speed: the fourteen cells the runs did not write, cut out of the zero block (at m5) and carried by MU6 *)
      unfold hide in ZBl.
      zc4b ZBl LZ S 4%nat Q12. trQPi Q12 MU6 WM6 ARB.
      zc8b ZBl LZ S 16%nat Q24. trQPi Q24 MU6 WM6 ARB.
      zc4b ZBl LZ S 24%nat Q32. trQPi Q32 MU6 WM6 ARB.
      zc8b ZBl LZ S 40%nat Q48. trQPi Q48 MU6 WM6 ARB.
      zc8b ZBl LZ S 48%nat Q56. trQPi Q56 MU6 WM6 ARB.
      zc8b ZBl LZ S 64%nat Q72. trQPi Q72 MU6 WM6 ARB.
      zc4b ZBl LZ S 72%nat Q80. trQPi Q80 MU6 WM6 ARB.
      zc8b ZBl LZ S 80%nat C88. trQPi C88 MU6 WM6 ARB.
      zc8b ZBl LZ S 88%nat Q96. trQPi Q96 MU6 WM6 ARB.
      zc4b ZBl LZ S 96%nat Q104. trQPi Q104 MU6 WM6 ARB.
      zc8b ZBl LZ S 112%nat Q120. trQPi Q120 MU6 WM6 ARB.
      zc8b ZBl LZ S 120%nat Q128. trQPi Q128 MU6 WM6 ARB.
      zc8b ZBl LZ S 152%nat Q160. trQPi Q160 MU6 WM6 ARB.
      zc8b ZBl LZ S 7152%nat Q7160. trQPi Q7160 MU6 WM6 ARB.
      clear ZBl.
      (* inflateReset:        's run re-cut on the 1.4 code (H_ir2RunP.ir_run_keep): reqbits = wbits = w, no window (the
         memset's zero at S + 88), so nothing is freed *)
      assert (SPZ : bv_unsigned sp + -32 = bv_unsigned sp - 32) by lia.
      eapply (H_ir2RunP.ir_run_keep FR' fc' (bv_unsigned sp + -32) lo pv S
                ltac:(clear - LOSP; lia) ltac:(clear - SPAB AB; lia) ltac:(clear - PV0 PV8 PVB AH; lia)
                ltac:(clear - ES RA1 RA2 RA4 AH; lia) ltac:(clear - PVB ATL LOSP; lia) ltac:(clear - ES RA4 ATL; lia)
                ltac:(clear - AL ATL; lia) ltac:(clear - ES RA5; lia) ltac:(clear - PVB; lia) PVS)
        with (W := 0) (rb := w) (wbits := w) (rqw := wr) (za := (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z))) (zf := (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z))) (mode := 16180)
             (p96 := Z_to_bv 64 0).
      + unfold H_reset2P.ir2_pre. rewrite SPZ.
        split; [exact ST5|]. split; [exact MI5|]. split; [exact Z56m|]. split; [exact ZZA5|]. split; [exact ZZF5|].
        split; [apply (proj2 (rw_cells_cons2 _ _ _ _ _)); split; [exact C0| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; exact CM]|].
        lia.
      + exact Q20.
      + exact Q64.
      + exact Q68.
      + exact C88.
      + lia.
      + clear - WOK; lia.
      + clear - WOK; lia.
      + clear - WRR; lia.
      + intros (NE & _). apply NE. reflexivity.
      + eexists. exact Q16.
      + unfold H_ir2RunP.ir_old.
        split.
        { apply (cells8_c8 _ _ [C4 (Z_to_bv 64 16180); C4 (Z_to_bv 64 0)]); [| reflexivity].
          apply (proj2 (rw_cells_cons2 _ _ _ _ _)). split; [exact CM|].
          cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]. replace (S + 8 + 4) with (S + 12) by lia. exact Q12. }
        split; [eexists; exact Q24|]. split; [eexists; exact Q32|]. split; [eexists; exact Q48|].
        split; [eexists; exact Q56|]. split; [eexists; exact Q72|]. split; [eexists; exact Q80|].
        split; [eexists; exact Q96|]. split; [eexists; exact Q104|]. split; [eexists; exact Q120|].
        split; [eexists; exact Q128|]. split; [eexists; exact Q160|]. split; [eexists; exact Q7160|].
        split; [eexists; exact Z16m|]. split; [eexists; exact Z40m|]. split; [eexists; exact Z48m|].
        split; [eexists; exact Z88m| exact Z96m].
      + intros m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 ST7 N68 NEW7.
        exact (init2_P2_tail d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 Eist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 LBODY BODYh PT v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m6 MI5 FR5 ST5 ZZA5 ZZF5 Z16m Z40m Z48m Z88m Z96m MU5h WM5h LZ ZBh MU6 WM6 Z56m C0 CM y15 y16 Q16 Q20 Q64 Q68 Q12 Q24 Q32 Q48 Q56 Q72 Q80 C88 Q96 Q104 Q120 Q128 Q160 Q7160 SPZ m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 ST7 N68 NEW7).
  Qed.
  (** init2_P2_accepted:      split of the walk lemma init2_P2 (              for G10): the text of base l.1347-1513 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  (** init2_P2_accepted1b:      split of the walk lemma init2_P2 (              for G10): the text of base l.1889-1980 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  Lemma init2_P2_accepted1b :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (K0 : rw_cells psegs m pv [C8 z64])
      (K8 : rw_cells psegs m (pv + 8) [C4 z64])
      (K12 : rw_cells psegs m (pv + 12) [CB 4 (zb 4)])
      (K16 : rw_cells psegs m (pv + 16) [C8 z64])
      (K24 : rw_cells psegs m (pv + 24) [C8 z64])
      (K32 : rw_cells psegs m (pv + 32) [C4 z64])
      (K36 : rw_cells psegs m (pv + 36) [CB 4 (zb 4)])
      (K40 : rw_cells psegs m (pv + 40) [C8 z64])
      (K56 : rw_cells psegs m (pv + 56) [C8 z64])
      (K88 : rw_cells psegs m (pv + 88) [C4 z64])
      (K92 : rw_cells psegs m (pv + 92) [CB 4 (zb 4)])
      (K96 : rw_cells psegs m (pv + 96) [C8 z64])
      (K104 : rw_cells psegs m (pv + 104) [C8 z64])
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (false, wr, w))
      (WOK : w = 0 \/ 8 <= w <= 15)
      (WRR : 0 <= wr <= 7)
      (ist1 : inflate_state)
      (Eist1 : ist1 = init_st2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegs (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) hook_X m0 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (body1 : list byte)
      (S : Z)
      (ES : S = A1 + 32)
      (BODY1 : rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1])
      (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (MI3 : mem_inv psegs m3)
      (ST3 : stk psegs m3 lo (bv_unsigned sp - 32))
      (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RA5 : A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1)
      (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3]))
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (AH : ATOP <= 140737479966720)
      (ARB : hide ((pv + 112 <= S \/ S + 7176 <= pv) /\ (pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv) /\ S = A1 + 32 /\ 0 < A1 /\ A1 + (32 + 1 * 7176) <= ATOP /\ (A1 + (32 + 1 * 7176) <= 65536 \/ AddrP.img_hi <= A1) /\ ATOP <= lo /\ lo + 16384 <= bv_unsigned sp /\ 140735332483072 <= ATOP /\ 0 < pv))
      (Z56 : rw_cells psegs m3 (pv + 56) [C8 z64])
      (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (Z16 : rw_cells psegs m3 (pv + 16) [C8 z64])
      (Z40 : rw_cells psegs m3 (pv + 40) [C8 z64])
      (Z48' : rw_cells psegs m3 (pv + 48) [C8 z64])
      (Z88 : rw_cells psegs m3 (pv + 88) [C4 z64])
      (Z96 : rw_cells psegs m3 (pv + 96) [C8 z64])
      (FR1 : rw_cells psegs m3 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (LBODY : length body1 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))
      (BODYh : hide (rw_cells psegs m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1]))
      (PT : rw_cells psegs m3 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (ZiInitCellP.sl body1 8 (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))])
      (v0 : word)
      (C0m3 : rw_cells psegs m3 S [C8 v0])
      (t0m : word)
      (t1m : word)
      (t2m : word)
      (a1m : word)
      (a2m : word)
      (a3m : word)
      (a4m : word)
      (a5m : word)
      (a6m : word)
      (a7m : word)
      (t3m : word)
      (t4m : word)
      (t5m : word)
      (t6m : word)
      (m5 : mem)
      (MU5 : munch [(S + 8, S + 8 + 7168)] m3 m5)
      (WM5 : wmono psegs m3 m5)
      (MI5 : mem_inv psegs m5)
      (ZB : rw_cells psegs m5 (S + 8) [CB (Z.to_nat 7168) (repeat (Z_to_bv 8 0) (Z.to_nat 7168))]),
    evt psegs (fun ms' : machine_state => implM psegs (match (Some q1, d).1 with | Some p => modify (fun d0 : DS => sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (fun (pr : () * DS) (s' : PState) (ms'0 : machine_state) => implM psegs ((modify (fun d0 : DS => sd_alloc_n d0 (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}));;; ret (Some ist1, zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := if wr =? 0 then 0 else Z.land wr 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) pr.2) s' (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'1 : machine_state) => let '(os, zr, d') := r in exists (t0'0 t1'0 t2'0 a1 a2 a3 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms'0) ms') (MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 (S + 8)) a1m a2m a3m a4m a5m a6m a7m (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m) FR' (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z)))) fc' None m5 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 Eist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB Z56 ZZA3 ZZF3 Z16 Z40 Z48' Z88 Z96 FR1 LBODY BODYh PT v0 C0m3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      (* what the walk needs across the memset: the frame, the stack, the z_stream's cells *)
      match type of FR1 with rw_cells _ _ ?A ?cs => assert (FR5 : rw_cells psegs m5 A cs) by tr5b FR1 MU5 WM5 ARB end.
      assert (ST5 : stk psegs m5 lo (bv_unsigned sp - 32)).
      { eapply stk_transport_disjoint; [exact ST3| exact MU5| exact WM5|]. cbn. clear - ARB. unfold hide in ARB. lia. }
      assert (Z56m : rw_cells psegs m5 (pv + 56) [C8 (Z_to_bv 64 0)]) by tr5b Z56 MU5 WM5 ARB.
      assert (ZZA5 : rw_cells psegs m5 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))]) by tr5b ZZA3 MU5 WM5 ARB.
      assert (ZZF5 : rw_cells psegs m5 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))]) by tr5b ZZF3 MU5 WM5 ARB.
      assert (Z16m : rw_cells psegs m5 (pv + 16) [C8 (Z_to_bv 64 0)]) by tr5b Z16 MU5 WM5 ARB.
      assert (Z40m : rw_cells psegs m5 (pv + 40) [C8 (Z_to_bv 64 0)]) by tr5b Z40 MU5 WM5 ARB.
      assert (Z48m : rw_cells psegs m5 (pv + 48) [C8 (Z_to_bv 64 0)]) by tr5b Z48' MU5 WM5 ARB.
      assert (Z88m : rw_cells psegs m5 (pv + 88) [C4 (Z_to_bv 64 0)]) by tr5b Z88 MU5 WM5 ARB.
      assert (Z96m : rw_cells psegs m5 (pv + 96) [C8 (Z_to_bv 64 0)]) by tr5b Z96 MU5 WM5 ARB.
      assert (C0 : rw_cells psegs m5 S [C8 v0]) by tr5b C0m3 MU5 WM5 ARB.
      clear FR1 Z56 Z16 Z40 Z48' Z88 Z96 C0m3.
      (* the memset's own facts, hidden from the stepper: it is to find one munch / wmono ending at m5 *)
      assert (MU5h : hide (munch [(S + 8, S + 8 + 7168)] m3 m5)) by exact MU5.
      assert (WM5h : hide (wmono psegs m3 m5)) by exact WM5. clear MU5 WM5.
      (* the zero block (at S + 8), and the cells of it the walk stores into or inflateReset overwrites *)
      change (Z.to_nat 7168) with 7168%nat in ZB. change (repeat (Z_to_bv 8 0) 7168) with (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) in ZB.
      assert (LZ : length (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168) = 7168%nat) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb; apply repeat_length).
      assert (ZBl : rw_cells psegs m5 (S + 8) [CB (length (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168)) (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168)]) by (rewrite LZ; exact ZB).
      assert (ZBh : hide (rw_cells psegs m5 (S + 8) [CB 7168 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 7168)])) by exact ZB. clear ZB.
      (*     speed (              for G10): only the cells the two store runs below write (CM, Q16, Q20, Q64, Q68) are cut
         out here; the zero block rides hidden, and the other fourteen are cut out of it after the runs and carried across
         them by MU6 (they lie outside its ranges), one sentence each. Every store of the runs carried all nineteen. *)
      zc4b ZBl LZ S 0%nat CM. zc4b ZBl LZ S 8%nat Q16. zc4b ZBl LZ S 12%nat Q20.
      zc4b ZBl LZ S 56%nat Q64. zc4b ZBl LZ S 60%nat Q68.
      let T := type of ZBl in change (hide T) in ZBl.
      pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); (S + 16, S + 24); (S + 64, S + 72)] m5) as MU6.
      pose proof (wmono_refl psegs m5) as WM6.
      (*     speed: the run below writes pv + 56, S, S + 8 and reads pv + 64 / 72: the other ten cells ride hidden, carried
         after it by MUr (MU6 cannot carry Q16 .. Q68: its ranges hold them) *)
      pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12)] m5) as MUr. pose proof (wmono_refl psegs m5) as WMr.
      hideQi FR5. hideQi Z16m. hideQi Z40m. hideQi Z48m. hideQi Z88m. hideQi Z96m.
      hideQi Q16. hideQi Q20. hideQi Q64. hideQi Q68.
      (* + 0x9c: mv a2,s1 ; sd s0,56(s1) (strm->state) ; lui a0,4 ; add a0,a0,-204 ; ld a1,64(s1) = zalloc ;
         ld a3,72(s1) = zfree ; sd s1,0(s0) (strm) ; sw a0,8(s0) (mode := HEAD) ; li a0,-2 ; beqz a1 (zalloc is set) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. bf B8.
      (* the plain build has inflateReset2 INLINED here. The accepted decode's tail (+ 0x124: the four stores and
         `jal inflateReset`) is stated once for the decode's three accepting paths: a1 holds w, a4 holds wr *)
      match type of MU6 with munch _ _ ?mm => rename mm into mm6 end.
      unfold hide in FR5, Z16m, Z40m, Z48m, Z88m, Z96m, Q16, Q20, Q64, Q68.
      trQPi FR5 MUr WMr ARB. trQPi Z16m MUr WMr ARB. trQPi Z40m MUr WMr ARB. trQPi Z48m MUr WMr ARB.
      trQPi Z88m MUr WMr ARB. trQPi Z96m MUr WMr ARB. trQPi Q16 MUr WMr ARB. trQPi Q20 MUr WMr ARB.
      trQPi Q64 MUr WMr ARB. trQPi Q68 MUr WMr ARB.
      clear MUr WMr.
      (* (the stepper holds the registers as their tree, so the state is written out with mkR: ra = the memset's
         return, s0 = the state, s1 = a2 = strm, a0 = -2, a3 = zfree, s2 = windowBits; the others as the memset left
         them) *)
      lazymatch goal with
      | |- evt _ ?Q _ =>
          assert (OKTAIL : forall (y11 y14 y15 y16 : word), y11 = Z_to_bv 64 w -> y14 = Z_to_bv 64 wr ->
                    evt psegs Q
                      (MS (mkR (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x9c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m
                               (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) y11 (Z_to_bv 64 pv) (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))
                               y14 y15 y16 a7m (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m)
                          FR' (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x124)%Z))) fc' None mm6 (seg_rom psegs)))
      end.
      2: { (* the decode, accepting (as H_reset2P.ir2_enter_ok steps inflateReset2's own copy): + 0xc4 mv a1,s2 ;
              bltz s2. Each branch's refuted side is closed over the few facts it needs (brlia) *)
        pose proof WBD as OK.
        zstep. zstep. unfold H_reset2U.ir2_wb in OK. destruct (Z_lt_le_dec wb 0) as [WN|WP].
        - br_t_by DN ltac:(clear - DN WBR WN; brlia DN). clear DN.
          rewrite (proj2 (Z.ltb_lt _ _) WN) in OK. cbv beta iota zeta in OK.
          assert (Ew : (wb <? -15) = false /\ wr = 0 /\ w = - wb) by (repeat split; congruence).
          destruct Ew as (EB & EWR & EW). clear OK.
          assert (W8 : 8 <= - wb <= 15) by (clear - WOK EW WN; lia).
          (* + 0x104: li a4,-15 ; bltu a1,a4 (not taken) ; li a4,0 ; negw a1,a1 ; add a5,a1,-8 ; li a6,8 ;
             bltu a5,a6 (taken, to + 0x124) *)
          apply Z.ltb_ge in EB. zstep. zstep. br_f_by D1 ltac:(clear - D1 WBR WN EB; brlia D1).
          zstep. zstep. first [rewrite (negw_land wb) by lia | rewrite (H_reset2U.negw_small wb) by lia].
          zstep. zstep. zstep. br_t_by D2 ltac:(clear - D2 WBR W8; brlia D2).
          apply OKTAIL; [rewrite EW; reflexivity| rewrite EWR; reflexivity].
        - br_f_by DP ltac:(clear - DP WBR WP; brlia DP). clear DP.
          rewrite (proj2 (Z.ltb_ge _ _) WP) in OK. cbv beta iota zeta in OK.
          assert (Ew : wr = Z.shiftr wb 4 + 5 /\ w = (if wb <? 48 then Z.land wb 15 else wb)) by (split; congruence).
          destruct Ew as (EWR & EW). clear OK.
          (* + 0xcc: li a5,48 ; srlw a4,a1,4 ; bgeu a1,a5 *)
          zstep. zstep. rewrite (H_reset2U.srl4_small wb) by lia. zstep.
          destruct (Z_lt_le_dec wb 48) as [W48|W48].
          + rewrite (proj2 (Z.ltb_lt _ _) W48) in EW.
            br_f_by D1 ltac:(clear - D1 WBR WP W48; brlia D1).
            (* and a1,a1,15 ; add a4,a4,5 ; add a5,a1,-8 *)
            zstep. zstep. zstep.
            assert (LN : 0 <= Z.land wb 15) by (apply Z.land_nonneg; lia).
            assert (LH : Z.land wb 15 <= 15).
            { change (Z.land wb 15) with (Z.land wb (Z.ones 4)). rewrite (Z.land_ones wb 4) by lia.
              pose proof (Z.mod_pos_bound wb (2^4) ltac:(lia)). change (2^4) with 16 in *. lia. }
            (* li a6,8 ; bltu a5,a6 *)
            zstep. zstep.
            destruct (Z.eq_dec (Z.land wb 15) 0) as [L0|L0].
            * (* w = 0: not taken ; j + 0x120 ; bnez a1 (not taken) *)
              br_f_by D2 ltac:(clear - D2 L0; brlia D2).
              zstep. zstep. br_f_by D3 ltac:(clear - D3 L0; brlia D3).
              apply OKTAIL; [rewrite EW; reflexivity| rewrite EWR; reflexivity].
            * assert (W8 : 8 <= Z.land wb 15 <= 15) by (clear - WOK EW L0; lia).
              br_t_by D2 ltac:(clear - D2 W8; brlia D2).
              apply OKTAIL; [rewrite EW; reflexivity| rewrite EWR; reflexivity].
          + rewrite (proj2 (Z.ltb_ge _ _) W48) in EW. exfalso. clear - WOK EW W48. lia. }
      intros y11 y14 y15 y16 -> ->.
        exact (init2_P2_acc2 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 Eist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 LBODY BODYh PT v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 mm6 MI5 FR5 ST5 ZZA5 ZZF5 Z16m Z40m Z48m Z88m Z96m MU5h WM5h LZ ZBl ZBh Q16 Q20 Q64 Q68 MU6 WM6 Z56m C0 CM y15 y16).
  Qed.
  Lemma init2_P2_accepted :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (ZKh : hide (rw_cells psegs m pv [C8 z64] /\ rw_cells psegs m (pv + 8) [C4 z64] /\ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 16) [C8 z64] /\ rw_cells psegs m (pv + 24) [C8 z64] /\ rw_cells psegs m (pv + 32) [C4 z64] /\ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 40) [C8 z64] /\ rw_cells psegs m (pv + 56) [C8 z64] /\ rw_cells psegs m (pv + 88) [C4 z64] /\ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 96) [C8 z64] /\ rw_cells psegs m (pv + 104) [C8 z64]))
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (FR0 : rw_cells psegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (bad : bool)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (bad, wr, w))
      (BF : bad = false)
      (WOK : w = 0 \/ 8 <= w <= 15),
    evt psegs (fun ms' : machine_state => implM psegs (match Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_fa G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) wb {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}) (fun p : inflate_state * zstrm * Z * zghost => (let '(s, z, ret) := p.1 in if negb (ret =? Z_OK) then fun s12 : zghost => ZIface.sret (None, zret0 z ret) {| zg_tick := zg_tick s12; zg_sched32 := zg_sched32 s12; zg_cfg := zg_cfg s12; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log s12 |} else ZIface.sret (Some s, zret0 z ret)) p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 112)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 wb)) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (-6))) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z))) fc None m0 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST junk FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD BF WOK.
      subst bad.
      pose proof (H_ir2RunP.ir2_wb_wrap wb wr w WBR WBD WOK) as WRR.
      rewrite (ir2_init_keepPi _ _ _ wb wr w) by first [reflexivity| exact WBD| exact WOK].
      cbn [Prog.mbind fst snd].
      (* inflateReset's result by reset_init2Pi, over the model's ZERO oracle (zlib 1.4's zmemzero) *)
      match goal with |- context [Inflate.inflateReset ivar_16 ?s0 ?z0] =>
        change (Inflate.inflateReset ivar_16 s0 z0)
          with (Inflate.inflateReset ivar_16 (init_pre2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w) (zs_set_msg MSG_NULL zstrm0))
      end.
      rewrite reset_init2Pi.
      set (ist1 := init_st2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w).
      cbn [negb Z.eqb Z_OK ZIface.sret].
      apply evt_done. cbn [rev app zg_log replayD].
      apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
      cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A1
                  & E4 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4. rewrite USP in RP3, ST3.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      (* the grant: its block, the state struct S = A1 + 32 and its 7176 junk bytes *)
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
      unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
      unfold HOOK_HDR in *.
      change (Z.to_nat (1 * 7176)) with 7176%nat in BODY1.
      assert (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3])) by exact ERR3.
      (* the new block lies apart from the z_stream's block (a client block of the old heap) *)
      assert (PVS : pv + 112 <= A1 + 32 \/ A1 + 32 + 7176 <= pv).
      { apply apart_of_pointwise; [lia| lia|]. intros a Ha Hb.
        apply (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 A1 _ (bv_unsigned sp) a HP3); [| lia| unfold req_fa; lia].
        plcPi PLC. }
      remember (A1 + 32) as S eqn:ES.
      pose proof (@ATOP_hi rc) as AH.
      (* the placement facts, hidden: the context's other lia calls do not split their disjunctions *)
      pose proof (conj PVS (conj PVB (conj ES (conj RA1 (conj RA4 (conj RA5 (conj ATL (conj LOSP (conj AL PV0))))))))) as ARB0.
      match type of ARB0 with ?T => assert (ARB : hide T) by exact ARB0 end. clear ARB0.
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      (* the z_stream's cells the walk reads and inflateReset overwrites, at m3 *)
      assert (K56' : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K56 MU WM.
      assert (Z56 : rw_cells psegs m3 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi K56' RP3 PLC. clear K56'.
      assert (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))]) by zs_over_hookPi ZZA RP3 PLC.
      assert (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))]) by zs_over_hookPi ZZF RP3 PLC.
      assert (K16' : rw_cells psegs m0 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K16 MU WM.
      assert (Z16 : rw_cells psegs m3 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi K16' RP3 PLC. clear K16'.
      assert (K40' : rw_cells psegs m0 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K40 MU WM.
      assert (Z40 : rw_cells psegs m3 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi K40' RP3 PLC. clear K40'.
      assert (Z48' : rw_cells psegs m3 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi Z48 RP3 PLC.
      assert (K88' : rw_cells psegs m0 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K88 MU WM.
      assert (Z88 : rw_cells psegs m3 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_over_hookPi K88' RP3 PLC. clear K88'.
      assert (K96' : rw_cells psegs m0 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K96 MU WM.
      assert (Z96 : rw_cells psegs m3 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi K96' RP3 PLC. clear K96'.
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegs m3 A cs)
          by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
      (* the grant's own bytes: their length, the whole block (kept hidden, for the writability at the end), the first
         8 bytes (the strm cell, stored after the memset) and the 7168 bytes the plain memset zeroes *)
      assert (BODYS : rw_cells psegs m3 S [CB 7176 body1]) by (first [exact BODY1 | rewrite ES; exact BODY1]).
      assert (LBODY : length body1 = 7176%nat) by (destruct BODYS as [[[W _] _] _]; exact W).
      assert (BODYh : hide (rw_cells psegs m3 S [CB 7176 body1])) by exact BODYS.
      rewrite <- LBODY in BODYS.
      pose proof (piece_cb m3 S body1 0 8 BODYS ltac:(rewrite LBODY; apply Nat.leb_le; vm_compute; reflexivity)) as P0.
      pose proof (piece_cb m3 S body1 8 7168 BODYS ltac:(rewrite LBODY; apply Nat.leb_le; vm_compute; reflexivity)) as PT.
      change (Z.of_nat 0) with 0 in P0. rewrite Z.add_0_r in P0. change (Z.of_nat 8) with 8 in PT.
      destruct (cells8_c8 _ _ _ P0 eq_refl) as (v0 & C0m3). clear P0 BODYS.
      (* + 0x80: beqz a0 ; mv s0,a0 ; add a0,a0,8 ; li a2,7 ; sll a2,a2,10 ; li a1,0 ; jal memset (zlib 1.4's zmemzero;
         the plain build zeroes the state from its second field on: [S + 8, S + 7176)) *)
      zstep. first [ br_f_by B7 ltac:(pose proof (@ATOP_hi rc) as AHq; clear - B7 ES RA1 RA4 AHq; brlia B7); try clear B7 | bf B7 ].   (*     speed: beqz on S = A1 + 32, refuted over its range only *) zstep. zstep. zstep. zstep. zstep. zstep.
      eapply memset_Z0 with (D := S + 8) (n := 7168) (junk := ZiInitCellP.sl body1 8 7168);
        [clear - ES RA1; lia| clear - ES RA4 AH; lia| lia| exact PT| exact MI3|].
      intros t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB.
        exact (init2_P2_accepted1b d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 eq_refl q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB Z56 ZZA3 ZZF3 Z16 Z40 Z48' Z88 Z96 FR1 LBODY BODYh PT v0 C0m3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB).
  Qed.
  (** init2_P2_zrefused:      split of the walk lemma init2_P2 (              for G10): the text of base l.1272-1331 as a named
      lemma; premises = the hypotheses that text uses, in context order, with their context names (a let-bound name is a
      variable and its equation). Generated by             's                         (copy) from a Show dump. *)
  Lemma init2_P2_zrefused :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : DslSpec.LibRepP.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegs m0 AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegs m0 (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegs m0 (AddrP.d_allocinj_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegs m0 AddrP.d_allocinj_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegs m0)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrP.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegs m0 (pv + 80) [C8 z64])
      (ZKh : hide (rw_cells psegs m pv [C8 z64] /\ rw_cells psegs m (pv + 8) [C4 z64] /\ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 16) [C8 z64] /\ rw_cells psegs m (pv + 24) [C8 z64] /\ rw_cells psegs m (pv + 32) [C4 z64] /\ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 40) [C8 z64] /\ rw_cells psegs m (pv + 56) [C8 z64] /\ rw_cells psegs m (pv + 88) [C4 z64] /\ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 96) [C8 z64] /\ rw_cells psegs m (pv + 104) [C8 z64]))
      (ERRh : rw_cells psegs m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegs m m0)
      (Z48 : rw_cells psegs m0 (pv + 48) [C8 z64])
      (ST : stk psegs m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (FR0 : rw_cells psegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegs m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true),
    evt psegs (fun ms' : machine_state => implM psegs (match Prog.mbind (Prog.MRet (None, {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (d_alloc_n d)] |})) (fun p : option (Prog.blk * (Z -> Z)) * zghost => match p.1 with | Some (b, _) => fun s : zghost => Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_fa G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ : Z => 0) b) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) wb s) (fun p1 : inflate_state * zstrm * Z * zghost => (let '(s12, z, ret) := p1.1 in if negb (ret =? Z_OK) then fun s13 : zghost => Prog.mbind (Prog.MRet ((), {| zg_tick := zg_tick s13; zg_sched32 := zg_sched32 s13; zg_cfg := zg_cfg s13; zg_log := ZF b :: zg_log s13 |})) (fun p3 : () * zghost => ZIface.sret (None, zret0 z ret) p3.2) else ZIface.sret (Some s12, zret0 z ret)) p1.2) | None => ZIface.sret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_MEM_ERROR) end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ DslSpec.LibRepP.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (DslSpec.LibRepP.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 112)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 wb)) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (-6))) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z))) fc None m0 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST junk FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1.
      cbn [Prog.mbind fst snd].
      eapply evt_cut.
      { eapply ZAD with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
      cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2
                            & E1 & FRM' & HP' & ALLOCINJ' & MI' & ST' & ERR' & AUX' & RP').
      subst ms1. rewrite USP in RP', ST'.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegs m2 A cs)
          by (eapply rpres_rw_cells; [exact RP'| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
      (* + 0x80: beqz a0 (taken, to + 0xfc) ; li a4,-4 ; j + 0x168 ; ld ra / s0 / s1 / s2 ; addi sp ; mv a0,a4 ; ret *)
      zstep. bt B6. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR1 ST' (bv_unsigned sp). zstep. zstep. zstep.
      apply evt_done.
      cbn [rev app zg_log replayD zg_tick].
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      (* the z_stream at m2: fresh as it was, msg = 0 *)
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      assert (FRESH2 : rw_cells psegs m2 pv fresh_zstream_cells').
      { unfold P_FA_ZALLOC_HOOK'', P_FA_ZFREE_HOOK''.
        apply fresh_join.
        - assert (C : rw_cells psegs m0 pv [C8 (Z_to_bv 64 0)]) by zs_to_m0 K0 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 8) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K8 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 12) [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 4)]) by zs_to_m0 K12 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K16 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 24) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K24 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 32) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K32 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 36) [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 4)]) by zs_to_m0 K36 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K40 MU WM. zs_over_hookPi C RP' PLC.
        - zs_over_hookPi Z48 RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K56 MU WM. zs_over_hookPi C RP' PLC.
        - zs_over_hookPi ZZA RP' PLC.
        - zs_over_hookPi ZZF RP' PLC.
        - zs_over_hookPi ZOP RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K88 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 92) [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 4)]) by zs_to_m0 K92 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K96 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 104) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K104 MU WM. zs_over_hookPi C RP' PLC. }
      assert (MSG2 : rw_cells psegs m2 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi Z48 RP' PLC.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM'|].
      split; [apply sd_alloc_n_selfx|].
      split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by lia; unfold ZI_TICKS; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP'|].
      split; [reflexivity|].
      split; [unfold dd_tick in ALLOCINJ'; exact ALLOCINJ'|].
      split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|].
      split.
      { eapply rpres_trans.
        - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
          constructor; [right; cbn [fst snd]; split; lia| constructor; [left; cbn [fst snd]; intros a Ha; unfold ziiX, ZSTRM_SIZE'; left; lia| constructor]].
        - eapply rpres_weaken; [exact RP'| lia| auto| intros a Ha; right; exact Ha]. }
      cbn [zr_rc zr_strm zret0 zs_msg zs_set_msg zc_strm]. split; [unfold Z_MEM_ERROR; lia|].
      split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact FRESH2|].
      exists 0. split; [reflexivity| exact MSG2].
  Qed.
  Theorem init2_P2 : inflateInit2_stmtP2.
  Proof.
    unfold inflateInit2_stmtP2. intros until errv.
    intros HP LBL0 ALLOCINJ ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZSF PV8 PV0 PVBLK PVAB WBR.
    destruct ALLOCINJ as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
    unfold ZI_STACK_P in LOSP. unfold ZI_TICKS in AN1. unfold ZSTRM_SIZE', P_ZLIB_VERSION_STR', P_INFLATEINIT2_ in *.
    (* the z_stream's block: off the image, below ATOP *)
    rename PVBLK into PLC.
    assert (PVB : (pv + 112 <= ATOP /\ (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv))
                  \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2^47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)).
    { destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)]; [left| right; lia].
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP PBin) as (QB0 & QB1 & QB2 & QB3 & QB4). lia. }
    destruct (fresh_split m pv ZSF) as (Z0 & Z8 & Z12 & Z16 & Z24 & Z32 & Z36 & Z40 & Z48 & Z56 & ZZA & ZZF & ZOP & Z88 & Z92 & Z96 & Z104).
    clear ZSF.
    (* the cells the prologue only keeps, hidden from the stepper *)
    assert (ZKh : hide (rw_cells psegs m pv [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 12) [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 4)] /\ rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 36) [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 4)] /\ rw_cells psegs m (pv + 40) [C8 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 92) [CB 4 (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.ZiInitP.zb 4)] /\ rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 104) [C8 (Z_to_bv 64 0)])) by (unfold hide; tauto).
    clear Z0 Z8 Z12 Z16 Z24 Z32 Z36 Z40 Z56 Z88 Z92 Z96 Z104.
    assert (ERRh : hide (rw_cells psegs m RERRNO [C4 errv])) by exact ERR. clear ERR.
    unfold P_FA_ZALLOC_HOOK'', P_FA_ZFREE_HOOK'' in *.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    unfold zliftD. apply implM_getD'. unfold Inflate.inflateInit2_m.
    apply implM_prefix'.
    (* li a4,-6 ; beqz a2 ; li a5,112 ; bne a3,a5 ; lbu a2,0(a2) ; li a3,49 ; bne a2,a3 ; beqz a0 *)
    zstep. zstep. bf B0. zstep. zstep. bf B1. zstep. zstep. zstep. bf B2. zstep. bf B3.
    (* ld a3 = zalloc ; sd zero,48(a0) ; bnez a3 (taken, to + 0x3c: the hook is set, no install) *)
    zstep. zstep. zstep. bt B4.
    (* + 0x3c: addi sp,sp,-32 ; sd ra / s0 / s1 / s2 *)
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
    (* mv s2,a1 (windowBits, kept across the calls) ; ld a1 = zfree ; bnez a1 (taken, to + 0x68) *)
    zstep. zstep. zstep. bt B5.
    (* + 0x68: mv s1,a0 ; ld a0 = opaque ; lui a1,2 ; addw a2,a1,-1016 (= 7176) ; li a1,1 ; jalr a3 (the zalloc hook;
       ra = + 0x80) *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    (* the memory after the prologue's stores, by name *)
    match type of MU with munch _ _ ?mm => first [constr_eq mm m0 | rename mm into m0] end.
    (* the hook's PRE at m0 *)
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32) by (rewrite unsigned_lit by lia; lia).
    unfold hide in ERRh.
    assert (ERR0 : rw_cells psegs m0 RERRNO [C4 errv]).
    { eapply rw_cells_transport; [exact ERRh| exact MU| exact WM| cbn [disjoint_from]; unfold RERRNO; simpl_sizes; lia]. }
    assert (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)]).
    { constructor; [left; cbn [fst]; lia| constructor; [| constructor]].
      plcPi PLC. }
    assert (HP0 : RHEAP st (LB ++ LBL) m0) by (eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| exact WOKS]).
    assert (AUX0 : rauxv_ok m0 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]. }
    assert (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab).
    { unfold hook_preR. rewrite USP.
      split; [exact HP0|].
      split; [unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|];
              exists rest; split; [exact RL| exact EXT]|].
      split; [exact ERR0|]. split; [exact AUX0|]. split; [exact MI|].
      split; [match type of ST with stk _ _ _ ?h => replace (bv_unsigned sp - 32) with h by lia; exact ST end|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
      split; [lia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [lia|]. exact CFG. }
    unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log].
    destruct (allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:GB1.
    - (* the state's zalloc is refused: Z_MEM_ERROR *)
        exact (init2_P2_zrefused d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST junk FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1).
    - (* the state's zalloc is granted *)
      cbn [Prog.mbind fst snd].
      (* windowBits accepted (inflateReset2 keeps going) or refused (-2: the state is freed again) *)
      destruct (H_reset2U.ir2_wb wb) as [[bad wr] w] eqn:WBD.
      assert (DEC : (bad = false /\ (w = 0 \/ 8 <= w <= 15)) \/ ~ H_reset2U.ir2_ok wb).
      { unfold H_reset2U.ir2_ok. rewrite WBD. destruct bad; [right; intros (Hb & _); discriminate|].
        destruct (Z.eq_dec w 0) as [W0|W0]; [left; split; [reflexivity| left; exact W0]|].
        destruct (Z_le_dec 8 w) as [W8|W8]; [destruct (Z_le_dec w 15) as [W15|W15]|].
        - left. split; [reflexivity| right; lia].
        - right. intros (_ & [Hw|Hw]); lia.
        - right. intros (_ & [Hw|Hw]); lia. }
      destruct DEC as [(BF & WOK)|NOK].
      2: { (* ---- windowBits refused ---- *)
        exact (init2_P2_refused d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST junk FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD NOK).
      }
        exact (init2_P2_accepted d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST junk FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD BF WOK).
  Qed.
End Init2P.

(** the hook steps from malloc's and free's contracts (HookRawPProof) *)
Section Discharge2.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.

  Theorem init2_P2_ok : inflateInit2_stmtP2.
  Proof.
    exact (init2_P2 HookRawPProof.zalloc_hook_denied_ok (HookRawPProof.zalloc_hook_granted_ok MALLOC)
                    (HookRawPProof.zfree_hook_raw_ok FREE)).
  Qed.

  (** ZI_P's zi_init2 field at the concrete representation, by conversion *)
  Theorem init2_P_ok : ZiStmtDP.inflateInit2_stmtP ZiRepP.srep_inf.
  Proof. exact init2_P2_ok. Qed.
End Discharge2.
