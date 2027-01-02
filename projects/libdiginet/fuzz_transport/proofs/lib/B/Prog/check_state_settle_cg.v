(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: 1 comment reworded. *)
(* Modified by Theorem Labs, 2026-12: 2 comments reworded. *)
(* check_state_settle_cg: image B's check_state_settle, its footprint contract (check_state_settle_F_c.v) translated
   to the leaf form of the shared kit lib/B/Prog/LeafCgKit.v (SRr world walk; image B's twin of
   lib/A/Prog/LeafCgKit.v), as a STATEMENT (a Definition of a Prop), with the mechanical translation lemma
   transport_check_state_settle_cg_of_F.
   The premises of transport_check_state_settle_cg are check_state_settle_contract_F's premises VERBATIM, read at the
   call state (registers from regs, memory mem, footprint RNG_W W). The function has no argument, writes nothing
   outside its own 16-byte frame and returns nothing, so the post is dleaf_post with RES = None and WR = [], and the
   statement does not mention aowned: the closing file reads it at this unit's model through
   DgnTransportBCg.transport_leaf_at.
   X is the plain contract's model fact Bw' = Bw. The world relation after the call is not in X: dleaf_post keeps
   every byte outside the call's stack window [sp - ESTACK, sp), and the harness globals lie in the image, far below
   the stack.
   The caller is settle (the call at 0x838d4, return address 0x838d8; DgnTransportBList.v PCall
   TB_check_state_settle). It holds the world relation at the view aview (image B's segments) (w_H W) mem; on the
   harness globals' payloads, which are image bytes (never hidden), that view is csw_view mem. asan_cells and the two
   cells' addresses come from the record's constant cells (DgnTransportBCg.v transport_cells), and the two
   addressable premises from the zero shadow of GOT's and OW's payloads, (0x5e4f60, 224) and (0x5f2ce0, 304) (image
   B's own asan_globals descriptors: whole granules, shadow 0 after start-up), each a range of the start-up record's
   Tfib_zero_shadow (as_zero_shadow B), read at the call state through DgnTransportBCg.v decode_zshadow_at /
   decode_zshadow_rd (as image A's diginet_session_config_default_cg.v reads g_cfg's).
   The proof of transport_check_state_settle_cg_of_F takes the kit's leaf_cg_of_evtF_stmt as the Section Hypothesis
   HGLUE (proved by the B kit, as lib/A/Prog/LeafCgGlue.v and LeafCgClose.v do for image A).
   Form: lib/A/Prog/check_state_settle_cg.v. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Lib Require Import PropExec MState Mem Exec Frame ExecF.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.B Require Import Img0 AsanCells.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.A.Prog Require Import TWorldG.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.B.Prog Require Import AsanKA TWorldB check_state_wake_c.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.B.Prog Require Import check_state_settle_c.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YK11.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.B.Prog Require Import check_state_settle_F_c LeafCgKit.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.B.Prog Require DgnTransportBSyms DgnTransportBAddr.
Import ListNotations.
Open Scope Z_scope.

(* The entry agrees with the listing layer's address of check_state_settle. *)
Lemma check_state_settle_at_sigma :
  CHECK_STATE_SETTLE = DgnTransportBAddr.transportb_sigma DgnTransportBSyms.TB_check_state_settle.
Proof. reflexivity. Qed.

Section LeafCg.
Context {fx : YK11.FPState}.
Variable world : Type.                                                (* YA0n.v:18 *)
Variable w_H : world -> word -> bool.                                 (* YA0n.v:19 *)
Variable SRr : world -> config -> (world -> config -> Prop) -> Prop.    (* YA0n.v:35 *)
Variable alayout : Type.                                              (* YG0f.v:43 *)
Variable astate : Type.                                               (* common/Reusable/YG00.v *)
Variable AR : alayout -> astate -> world -> (word -> option byte) -> Model -> Prop.  (* YG0n.v:489 *)
Variable aview : (word -> bool) -> (word -> option byte) -> Z -> option Z.          (* YG0n.v:17 *)
Variable same_but_materialized : Model -> Model -> Prop.              (* YK04.v *)
Variable ly_stk_lo ly_stk_hi : alayout -> Z.                          (* YG0f.v *)
Variable ret_ok : word -> Prop.                                       (* YK0s.v *)
Variable as_gp as_tp : Z.                                             (* asyms B *)
Variable aowned : alayout -> astate -> Z -> Prop.                     (* YG0n.v:235 *)
(* The kit's definitions and facts at these names (LeafCgKit.v; argument order = the kit's Section order). *)
Let ecall_pre := @LeafCgKit.ecall_pre world w_H alayout astate AR ly_stk_lo ly_stk_hi ret_ok as_gp as_tp.
Let RNG_W := @LeafCgKit.RNG_W world w_H.
Let dleaf_post := @LeafCgKit.dleaf_post fx world w_H alayout astate AR aview same_but_materialized.
Let leaf_cg_of_evtF_stmt := @LeafCgKit.leaf_cg_of_evtF_stmt fx world w_H SRr alayout astate AR aview
  same_but_materialized ly_stk_lo ly_stk_hi ret_ok as_gp as_tp aowned.

Definition transport_check_state_settle_cg : Prop :=
  forall ly S (W : world) regs mem md (lo : Z) (Bw Bw' : list byte),
    ecall_pre ly S W regs mem md ->
    let RNG := RNG_W W in let m := mem in let F := fp_regs in let fc := fp_csr in
    let ra := YK11.getr regs (Z_to_bv 5 1) in let sp := YK11.getr regs (Z_to_bv 5 2) in let gp := YK11.getr regs (Z_to_bv 5 3) in let tp := YK11.getr regs (Z_to_bv 5 4) in let t0 := YK11.getr regs (Z_to_bv 5 5) in let t1 := YK11.getr regs (Z_to_bv 5 6) in let t2 := YK11.getr regs (Z_to_bv 5 7) in let s0 := YK11.getr regs (Z_to_bv 5 8) in let s1 := YK11.getr regs (Z_to_bv 5 9) in let a0 := YK11.getr regs (Z_to_bv 5 10) in let a1 := YK11.getr regs (Z_to_bv 5 11) in let a2 := YK11.getr regs (Z_to_bv 5 12) in let a3 := YK11.getr regs (Z_to_bv 5 13) in let a4 := YK11.getr regs (Z_to_bv 5 14) in let a5 := YK11.getr regs (Z_to_bv 5 15) in let a6 := YK11.getr regs (Z_to_bv 5 16) in let a7 := YK11.getr regs (Z_to_bv 5 17) in let s2 := YK11.getr regs (Z_to_bv 5 18) in let s3 := YK11.getr regs (Z_to_bv 5 19) in let s4 := YK11.getr regs (Z_to_bv 5 20) in let s5 := YK11.getr regs (Z_to_bv 5 21) in let s6 := YK11.getr regs (Z_to_bv 5 22) in let s7 := YK11.getr regs (Z_to_bv 5 23) in let s8 := YK11.getr regs (Z_to_bv 5 24) in let s9 := YK11.getr regs (Z_to_bv 5 25) in let s10 := YK11.getr regs (Z_to_bv 5 26) in let s11 := YK11.getr regs (Z_to_bv 5 27) in let t3 := YK11.getr regs (Z_to_bv 5 28) in let t4 := YK11.getr regs (Z_to_bv 5 29) in let t5 := YK11.getr regs (Z_to_bv 5 30) in let t6 := YK11.getr regs (Z_to_bv 5 31) in
    tw_at TMAP_B (csw_view m) Bw ->
    TC.check_state_settle_m Bw = Some (Bw', tt) ->
    stk rsegs m lo (bv_unsigned sp) ->
    lo + CHECK_STATE_SETTLE_FRAME <= bv_unsigned sp ->
    off_stk sp CHECK_STATE_SETTLE_FRAME TG.G_HARNESS_B_LO (TG.G_HARNESS_B_HI - TG.G_HARNESS_B_LO) ->
    app_mem (bv_unsigned sp - CHECK_STATE_SETTLE_FRAME) -> app_mem (bv_unsigned sp - 1) ->
    asan_cells m ->
    off_stk sp CHECK_STATE_SETTLE_FRAME GOT_CELL_K 8 ->
    off_stk sp CHECK_STATE_SETTLE_FRAME CELL_K 8 ->
    addressable m CHECK_STATE_SETTLE_GOT_T CHECK_STATE_SETTLE_T_LEN ->
    addressable m CHECK_STATE_SETTLE_OW_T CHECK_STATE_SETTLE_T_LEN ->
    ExecF.rng RNG (bv_unsigned sp - CHECK_STATE_SETTLE_FRAME) CHECK_STATE_SETTLE_FRAME ->
    ExecF.rng RNG GOT_CELL_K 8 ->
    ExecF.rng RNG CELL_K 8 ->
    ExecF.rng RNG CHECK_STATE_SETTLE_GOT CHECK_STATE_SETTLE_RD ->
    ExecF.rng RNG CHECK_STATE_SETTLE_OW CHECK_STATE_SETTLE_RD ->
    ExecF.rng RNG CHECK_STATE_SETTLE_S_STATE 4 ->
    ExecF.rng RNG CHECK_STATE_SETTLE_M_STATE 4 ->
    ExecF.rng RNG (shadow_addr CHECK_STATE_SETTLE_GOT_T)
      (shadow_addr (CHECK_STATE_SETTLE_GOT_T + CHECK_STATE_SETTLE_T_LEN - 1) - shadow_addr CHECK_STATE_SETTLE_GOT_T + 1) ->
    ExecF.rng RNG (shadow_addr CHECK_STATE_SETTLE_OW_T)
      (shadow_addr (CHECK_STATE_SETTLE_OW_T + CHECK_STATE_SETTLE_T_LEN - 1) - shadow_addr CHECK_STATE_SETTLE_OW_T + 1) ->
    SRr W (cfg_at CHECK_STATE_SETTLE regs mem md)
      (dleaf_post ly S W regs mem md None [] (fun _ => Bw' = Bw)).

Definition transport_check_state_settle_cg_of_F_stmt : Prop :=
  check_state_settle_contract_F -> transport_check_state_settle_cg.

(* The proof applies the kit's generic translation (HGLUE) to the footprint run: check_state_settle_contract_F at
   RNG := RNG_W W and the call state's registers. Its post gives the rest: the window is its munch range, the
   window's bytes come from its stk (as mrd), the callee-saved registers are the mkR fields read back (only
   caller-saved registers change), and X is its Bw' = Bw. *)
Hypothesis HGLUE : leaf_cg_of_evtF_stmt.

Lemma transport_check_state_settle_cg_of_F : transport_check_state_settle_cg_of_F_stmt.
Proof.
  (* no unfold: it would zeta-reduce the statement's lets; intros head-reduces transport_check_state_settle_cg and
     keeps them as local definitions named as in check_state_settle_contract_F *)
  intros HF ly S W regs mem md lo Bw Bw' HPRE
    RNG m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    HW HM HSTK HLO HOFF APW1 APW2 CELLS DG DC AGT AOT RFR RGOT RCELL RGRD RORD RSS RMS RSGT RSOT.
  (* the run: check_state_settle_contract_F, its premises in order, at the call state's registers *)
  pose proof (HF RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m lo Bw Bw' HW HM HSTK HLO HOFF APW1 APW2 CELLS DG DC AGT AOT RFR RGOT RCELL RGRD RORD RSS RMS RSGT RSOT)
    as RUN.
  refine (HGLUE ly S W regs mem md CHECK_STATE_SETTLE CHECK_STATE_SETTLE_FRAME _ [] None (fun _ => Bw' = Bw)
    HPRE _ _ RUN _).
  - (* the window bound *)
    unfold CHECK_STATE_SETTLE_FRAME, LeafCgKit.ESTACK. lia.
  - (* WR is empty *)
    intros x Hx. unfold LeafCgKit.in_wr in Hx. inversion Hx.
  - (* the post *)
    intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & m' &
                -> & MU & _ & STK' & EB & _).
    eexists _, m'. split; [reflexivity|].
    split; [exact MU|].
    split.
    + intros x [Hx | Hx]; [| unfold LeafCgKit.in_wr in Hx; inversion Hx].
      change (LeafCgKit.spZ regs) with (bv_unsigned sp) in Hx.
      destruct STK' as (_ & _ & STKx).
      destruct (STKx x ltac:(lia)) as (_ & b & Hb).
      exists b. exact Hb.
    + split.
      * intros k Hk. unfold LeafCgKit.acallee_saved in Hk.
        destruct Hk as [-> | [-> | [-> | [-> | [-> | Hk]]]]]; [reflexivity .. |].
        assert (E : k = 18 \/ k = 19 \/ k = 20 \/ k = 21 \/ k = 22 \/ k = 23 \/ k = 24 \/ k = 25 \/ k = 26 \/ k = 27)
          by lia.
        destruct E as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]; reflexivity.
      * split; [intros k Hk; discriminate Hk | exact EB].
Qed.

End LeafCg.
