(*                          (api r2          UBSAN, pin                     , lps         ;                       ; asked by
                , owner of U_Vchk_lib,       , on              's order): D17b/DU/Tr2/Pf/U_Vchk_lib2.v, the SECOND shared module of
   the UBSan VM check rows U_V1..U_V6, on top of the frozen U_Vchk_lib (        ). It is the UBSan twin of the parts of the plain
   D17b/DP/Tr2/Pf/P_Vchk_lib.v (        ) that U_Vchk_lib does not hold, with the 11-15 names and statements carried to the r2
   UBSan vocabulary (V at SPF + P_V_OFF = SPF+504, frame 1312, scratch band [SPF, SPF+48) below band C, locals at SPF+1152).
   Contents and 11-15 sources:
   - pure: udigits_aux_length, udecZ_length, sdecZ_length, hex_aux_length, hex16_length (P_fr_note.v:82-99);
   - tactics: reframe_sides (P_fr_vop.v:104; DU: the minv_reframe window bound P_LOCALS_OFF), note_side LINE (P_fr_vchk.v:70,
     over the DU site's fmt_static_r2 / args_static_r2, stack words below P_BANDC_OFF = 48), close_mid ra ED3 (P_fr_vchk.v:206);
   - Section VchkLib2 (Variables librep hp; the two librep laws are explicit premises LRF : LR_FRAME_law librep,
     LRV : LR_VM_law librep, as U_Vchk_lib.chk_finish takes them = arm_machP's lr_frame / lr_vm, RULING    ):
     l0_pre (P_fr_loop.v:166) in the UBSan reader form (u8ro + U_u8.u8_pre instead of the plain hdr_pre),
     l0_rd (U_Vchk_lib.rd_ok, the read-state bundle, out of the opened invariant),
     minv_advance (P_fr_vchk.v:175: the invariant after a cursor advance sd_pc d pc', V = set_pc c pc', footprint below
     SPF + P_V_OFF + 24, e.g. U_Vchk_lib.rdW).
     Calls after the Section: l0_pre hp F K ..., l0_rd hp F K ..., minv_advance librep hp LRF LRV F K ...
   Reused, not restated: U_Vchk_lib's pactx_parts, spriv_frame, spriv_band, presP_of_munch, minv_machine, rd_ok, rdW;       's
   DU Tr2/Sp/PA_fr_lib (wbelow, wbelow_disjoint, dvcbn, minv_reframe, presP_trans, to_bytes_length).
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib.                                     
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U_S06_VOP_wH.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U_Vchk_lib.   (* LAST:              's frozen first module *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* =================================================================== *)
(** ** Length facts of the kit's renderers (11-15 P_fr_note.v:82-99) *)
(* =================================================================== *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hex_aux_length : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_length : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_length. reflexivity. Qed.

(* =================================================================== *)
(** ** Tactics of the check arms *)
(* =================================================================== *)
(** the side goals [minv_reframe] leaves, by shape (11-15 P_fr_vop.v:104; DU: the window bound is SPF + P_LOCALS_OFF) *)
Ltac reframe_sides :=
  lazymatch goal with
  | |- pactx_ok _ => assumption
  | |- arena_blocks_of _ _ => eapply arena_chain_blocks_of; eassumption
  | |- wbelow _ _ _ => unfold wbelow, P_LOCALS_OFF, P_V_OFF; repeat constructor; cbn; lia
  | |- stk _ _ _ _ => eapply stk_transport_disjoint; [eassumption| eassumption| eassumption| cbn; lia]
  | |- PCONSTS_any _ _ => idtac
  | |- vm_rel _ _ _ _ _ => idtac
  | |- vm_wf _ => idtac
  | |- _ <= _ => unfold zlength in *; lia
  | |- _ => idtac
  end.

(** the line side conditions of the DU note_siteP_r2, by goal shape (11-15 P_fr_vchk.v:70; DU: stack words below P_BANDC_OFF) *)
Ltac note_side LINE :=
  lazymatch goal with
  | |- fmt_static_r2 _ _ = true => vm_compute; reflexivity
  | |- fp_calls _ _ _ = [] => vm_compute; reflexivity
  | |- args_static_r2 _ [] => exact I
  | |- renders _ _ _ => apply LINE
  | |- 1 <= zlength _ < _ => unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
  | |- Forall _ _ => repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_hex16| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
  | |- bytes_at _ _ _ _ => apply bytes_at_nil; lia
  | |- 8 * zlength _ <= _ => unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia
  end.

(** the end of a check arm's note: [ret ok] at the note's ra (11-15 P_fr_vchk.v:206) *)
Ltac close_mid ra ED3 :=
  cbv beta; intros [] ?d3 ?st3 ?ms3 PO;
  destruct PO as (?t0 & ?t1 & ?t2 & ?a0 & ?a1 & ?a2 & ?a3 & ?a4 & ?a5 & ?a6 & ?a7 & ?t3 & ?t4 & ?t5 & ?t6 & ?FR3 & ?fc3 & ?m3 & -> & ?FRM3 & ?MI3 & ?SPR3 & ?PR3 & ED3);
  cbn [snd] in *; rewrite (ret_pc_even ra) by (cbn; lia); apply implMD_ret.

(* =================================================================== *)
(** ** The invariant side of the check arms *)
(* =================================================================== *)
Section VchkLib2.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  #[local] Abbreviation MINV := (MemInvP librep hp).

  (** what the walk wants besides the V chunk, out of the opened invariant (11-15 P_fr_loop.v:166; the UBSan readers' form:
      U_u8.u8_pre at V = SPF + P_V_OFF instead of the plain hdr_pre) *)
  Lemma l0_pre : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) ->
    u8ro psegs m (mv_prog c) (to_bytes (d_prog d)) /\ u8_pre (ac_sp F + P_V_OFF) c (to_bytes (d_prog d))
    /\ mv_prog c + mv_prog_len c <= ac_lo F /\ mv_budget c <= mv_step_max c.
  Proof.
    intros F K d st m c LA LBL SP DC V REL WF CH HP PAY.
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_budget _ WF) as BUD.
    split; [| split; [| split]].
    - unfold u8ro. rewrite E1. exact PAY.
    - unfold u8_pre, VSIZE, P_V_OFF. rewrite E1, E2, E3, E5, to_bytes_length. unfold zlength in *.
      split; [exact WFC|]. repeat split; lia.
    - rewrite E1, E2. unfold zlength in *. lia.
    - rewrite E10, E11. lia.
  Qed.

  (** the read-state bundle U_Vchk_lib.rd_ok, out of the opened invariant (V, the payload, the stack) *)
  Lemma l0_rd : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> mem_inv psegs m -> stk psegs m (ac_lo F) (ac_sp F) ->
    rd_ok (ac_sp F) (ac_lo F) c (to_bytes (d_prog d)) m.
  Proof.
    intros F K d st m c LA LBL SP DC V REL WF CH HP PAY MEMI ST.
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & _).
    pose proof (l0_pre F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & _ & _).
    unfold rd_ok. split; [exact V|]. split; [exact WFC|]. split; [exact MEMI|]. split; [exact PB|]. split; [exact PRE| exact ST].
  Qed.

  (** the MemInvP of a cursor advance (dsl_u8 / dsl_u32 / dsl_vop_u64 out of line, or inline): [d2 = sd_pc d pc'],
      V = set_pc c pc', a footprint below SPF + P_V_OFF + 24 that misses [SPF, SPF + P_V_OFF) (11-15 P_fr_vchk.v:175) *)
  Lemma minv_advance : forall (LRF : LR_FRAME_law librep) (LRV : LR_VM_law librep) F K (d : DS) st m m' s sv c LA LBL errv pc' W,
    spctx_ok F K -> spriv F s sv m -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> stk psegs m (ac_lo F) (ac_sp F) -> rauxv_ok m (ac_ab F) ->
    d_pc d <= pc' <= d_fe d ->
    VAT psegs m' (ac_sp F + P_V_OFF) (set_pc c pc') -> munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + P_V_OFF + 24) ->
    disjoint_from W (ac_sp F) P_V_OFF ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    MINV F (sd_pc d pc') st m' /\ spriv F s sv m' /\ presP F (winF F) m m' /\ dconst K (sd_pc d pc') /\ vm_wf (sd_pc d pc').
  Proof.
    intros LRF LRV F K d st m m' s sv c LA LBL errv pc' W SP SPR DC V REL WF BANDA CH SC HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
      PCR V' MU WM WB WD MI' ST'.
    pose proof (proj1 SP) as AOK. destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof DC as (DP & DCF & DR & DT & DSM). pose proof (vw_cur _ WF) as CUR.
    assert (WB' : wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF)).
    { eapply Forall_impl; [| exact WB]. intros [l h] Hx. unfold P_LOCALS_OFF, P_V_OFF in *. cbn in *. lia. }
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_pc d pc') (set_pc c pc')).
    { pose proof REL as RL. unfold vm_rel, set_pc in RL |- *. dvcbn_in RL. dvcbn.
      repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
    assert (WF2 : vm_wf (sd_pc d pc')) by (destruct WF; constructor; dvcbn; try assumption; lia).
    assert (SPR2 : spriv F s sv m').
    { eapply spriv_frame; [exact SPR| exact MU| exact WM| exact WD|]. eapply wbelow_disjoint; [exact WB|]. unfold P_V_OFF. lia. }
    split; [| split; [exact SPR2| split; [| split; [exact DC| exact WF2]]]].
    - eapply (minv_reframe librep hp LRF LRV F d (sd_pc d pc') st m m' _ c (set_pc c pc') LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact V'| exact ST'| exact REL2| exact WF2| exact WB'
                  | reflexivity].
      all: try solve [eapply spriv_band; exact SPR2].
      all: try solve [dvcbn; reflexivity].
      all: try solve [unfold zlength in *; lia].
      all: try solve [eapply arena_chain_blocks_of; exact CH].
    - eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM|].
      eapply Forall_impl; [| exact WB]. intros [l h] Hx. unfold P_V_OFF in *. cbn in *. lia.
  Qed.
End VchkLib2.
