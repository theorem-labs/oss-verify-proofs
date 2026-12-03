(*                                  PROOF of the DU site                                 (md5                                 );
   placement        (       R3 step 4; the     's word         dsl_serialize is       's layer, the DU twin is proved by its
   author); tree path                                         11-15                                        (ser_siteP and its
   proof), the walk D17b/DP/Sp/P_tr_Vo.v:83-109 (tr_ser_default), helpers P_fr_vobj.v:150 (rw_cells_presP), :170 (presP_below),
   P_fr_td.v:233-264 (Z_nat_N, pws_nthN, slot_facts), P_fr_loop.v:51 (minv_machine), P_tr_Vc.v:192 (land_ones64).
   Byte comparison (                      ,      ): dsl_serialize@dsl.c DIFFERS between the r2 UBSan pin (194 instructions)
   and the 11-15 UBSan build (471: it inlines deflateBound / deflatePending), so its default path is walked afresh here, on the
   r2 UBSan pin by symbol + offset: dsl_serialize+0x0 .. +0x38 (48-byte frame, four saves: ra s0 s1 s2; kind - 1 <u 2 ->
   +0x14c, kind = 3 -> +0x15c, kind <> 4 -> +0x2d4), +0x2d4 (a0 := 1), +0x2ec .. +0x300 (epilogue, ret). The kinds 1..4 are
   the AMP fields am_ser_raw / am_ser_zbuf / am_ser_def / am_ser_inf at the entry, as in 11-15.
   Print Assumptions ser_siteP_r2_proof (check text D17b/DU/Tr2/Pf/Chk_U_V1_HEAD.v): the 13 kernel primitives
   PrimArray.array, PrimInt63.{eqb, int, land, leb, lor, lsl, lsr, ltb, sub}, PrimString.{get, length, string}. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes Frame Step.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_fr_lib.   (* minvc_reframe only, by its full name *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib.   (*       's DU twin of 11-15 P_fr_lib *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import ser_siteP_r2.   (* LAST: the site statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** 11-15 D17b/DP/Sp/P_tr_Vc.v:192 *)
Lemma land_ones64 : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.

(** ** dsl_serialize (r2 UBSan), "default: return 1" (kind not in 1..4): prologue (48-byte frame, 4 saves), the kind dispatch,
    a0 := 1, epilogue (11-15 P_tr_Vo.v:83, the 11-15 code had a 64-byte frame with 7 saves) *)
Lemma tr_ser_default : forall (Q : machine_state -> Prop) (sp lo kind : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  stk psegs m lo sp -> lo + 48 <= sp -> mem_inv psegs m -> 0 <= kind < 2^31 -> kind <> 1 -> kind <> 2 -> kind <> 3 -> kind <> 4 ->
  (forall (m' : word -> option byte) (y12 : word),
     munch [(sp - 48, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) (Z_to_bv 64 4) y12 (Z_to_bv 64 2) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 kind) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_DSL_SERIALIZE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros ST LO MI KR N1 N2 N3 N4 K. unfold P_DSL_SERIALIZE.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* addi sp,-48 ; 4 sd *)
  zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep.
  (* mv s0,a3 ; mv s2,a2 ; addi a2,kind,-1 ; li a3,2 ; mv s1,a1 ; bltu a2,a3 (no: kind-1 >=u 2) *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:Br;
    [ exfalso; zify_cond Br; rewrite ?land_ones64 in Br; destruct (Z.eq_dec kind 0) as [KZ|KN0];
      [ subst kind; cbv in Br; discriminate| rewrite Z.mod_small in Br by lia; lia] | zify_cond Br ] end. clear Br.
  (* li a1,3 ; beq kind,3 (no) ; li a1,4 ; bne kind,4 (yes) *)
  zstep. zstep. br_f Br. clear Br. zstep. zstep. br_t Br. clear Br.
  (* +0x2d4: li a0,1 ; j +0x2ec ; 4 ld ; addi sp,48 ; ret *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
  eapply K; [exact MU| exact WM| exact MI| exact ST].
Qed.

Section SerSiteProof.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the site statement's premise (11-15 P_fr_vobj.v:57) *)
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.

  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  Ltac reframe_sides :=
    lazymatch goal with
    | |- pactx_ok _ => assumption
    | |- arena_blocks_of _ _ => eapply arena_chain_blocks_of; eassumption
    | |- wbelow _ _ _ => unfold wbelow; repeat constructor; cbn; unfold P_LOCALS_OFF; lia
    | |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_fr_lib.wbelow _ _ _ =>
        unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; unfold P_LOCALS_OFF; lia
    | |- stk _ _ _ _ => eapply stk_transport_disjoint; [eassumption| eassumption| eassumption| cbn; lia]
    | |- PCONSTS_any _ _ => idtac
    | |- vm_rel _ _ _ _ _ => idtac
    | |- vm_wf _ => idtac
    | |- _ <= _ => unfold zlength in *; lia
    | |- _ => idtac
    end.

  (** 11-15 D17b/DP/Sp/P_fr_loop.v:51 (r2 UBSan frame 1312, AddrU) *)
  Lemma minv_machine : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    vmc_wf c
    /\ ATOP + 65536 <= ac_sp F /\ AddrU.img_hi + 65536 <= ac_sp F /\ ac_sp F + 1312 <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP <= ac_lo F /\ ac_lo F + 65536 <= ac_sp F
    /\ 0 < blk_addr (ac_buf F) /\ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP
    /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ blk_addr (ac_buf F) < ac_cfg F /\ ac_cfg F <= ac_pay F.
  Proof.
    intros F K d st m c LA LBL (AOK & C1 & C2 & C3 & C4 & FB1 & FB2 & KR & KS) (DP & DCF & DR & DT & DSM) V REL WF CH HP.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    rewrite <- DP, <- DCF in *.
    split.
    - eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      exact (proj1 (VAT_lengths _ _ _ V)).
    - unfold zlength in *. repeat split; lia.
  Qed.

  (** 11-15 D17b/DP/Sp/P_fr_td.v:90-127 (U_S08_TD's r2 UBSan copy) *)
  Lemma hs_rel_nth_error : forall hs cs i kd p n,
    hs_rel hp hs cs -> nth_error cs i = Some (kd, p, n) -> h_rel hp (nth i hs h_empty) (kd, p, n).
  Proof.
    intros hs cs i kd p n R E. pose proof (hs_rel_length _ _ _ R) as L.
    assert (Hi : (i < length cs)%nat) by (apply nth_error_Some; congruence).
    rewrite <- (nth_error_nth _ _ hzero E). apply hs_rel_nth; [exact R| lia].
  Qed.

  (** 11-15 P_fr_td.v:233-238 *)
  Lemma Z_nat_N : forall i, 0 <= i -> N.to_nat (Z.to_N i) = Z.to_nat i.
  Proof. intros i Hi. apply Nat2Z.inj. rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia. reflexivity. Qed.
  Lemma pws_nthN : forall c i kd p n, 0 <= i -> nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> nthN (Z.to_N i) (pws c) 0 = p.
  Proof.
    intros c i kd p n Hi NTH. rewrite nthN_nth, Z_nat_N by lia. unfold pws. apply nth_error_nth. rewrite nth_error_map, NTH. reflexivity.
  Qed.

  (** 11-15 P_fr_td.v:242 *)
  Lemma slot_facts : forall F (d : DS) c m ps LA LBL i,
    vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> librep m d ps LA LBL -> 0 <= i < 16 ->
    exists kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n)
      /\ kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ hp (h_p (nthN (Z.to_N i) (d_h d) h_empty)) p /\ 0 <= p < 2^64
      /\ n = h_n (nthN (Z.to_N i) (d_h d) h_empty)
      /\ (kd = K_DEF <-> exists z ds, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_def z ds))
      /\ (kd = K_INF <-> exists z st, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_inf z st))
      /\ (kd = 0 -> h_p (nthN (Z.to_N i) (d_h d) h_empty) = None)
      /\ 0 <= kd <= 64.
  Proof.
    intros F d c m ps LA LBL i REL WF LR IR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
    destruct (nth_error (mv_h c) (Z.to_nat i)) as [[[kd p] n]|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    exists kd, p, n. split; [reflexivity|].
    pose proof (hs_rel_nth_error _ _ _ _ _ _ HS E) as HR. rewrite nthN_nth, Z_nat_N by lia.
    destruct HR as (E1 & E2 & E3 & E4).
    assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
    pose proof (lr_kinds _ _ _ _ _ _ _ AMP m d ps LA LBL _ LR IN) as (KD & KI & K0 & _).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
    subst kd n. repeat (split; [first [assumption| reflexivity]|]). exact KR.
  Qed.

  (** 11-15 P_fr_vobj.v:150 *)
  Lemma rw_cells_presP : forall F (Wn : Z -> Prop) m m' A cs,
    presP F Wn m m' -> rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
  Proof.
    intros F Wn m m' A cs PR [[Hwf HB] HW0] LoA HiA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi.
  Qed.

  (** 11-15 P_fr_vobj.v:170: changes strictly below sp are invisible to every client window *)
  Lemma presP_below : forall F st L m m' W (Wn : Z -> Prop),
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> munch W m m' -> wmono psegs m m' ->
    wbelow W (ac_lo F) (ac_sp F) -> presP F Wn m m'.
  Proof.
    intros F st L m m' W Wn HP CE MU WM WB a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB|].
    destruct HC as [[H1 H2]|[HC|[HC _]]]; unfold PRELRO_LO in *; [lia| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - unfold GLOBALS_TOP in HC. lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the dsl_serialize site (11-15 P_fr_vobj.v:197-287)               *)
  (* ------------------------------------------------------------------ *)
  Lemma ser_siteP_body_proof : ser_siteP_r2_body zser_def zser_inf librep hp.
  Proof.
    unfold ser_siteP_r2_body.
    intros until fc. intros SP DC DI MIC HS IR NTH KNZ HRA FRM. cbv zeta.
    pose proof MIC as MIC0. destruct MIC as (LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    destruct (slot_facts F d c m (pws c) LA LBL i REL WF LR IR) as (kd' & p' & n' & NTH' & EKD & HPP & PR & EN & KD & KI & K0 & KDR).
    rewrite NTH in NTH'. symmetry in NTH'. injection NTH' as En Ep Ek. subst kd' p' n'.
    set (e := nthN (Z.to_N i) (d_h d) h_empty) in *.
    assert (INE : In e (d_h d)) by (subst e; rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ WF); lia).
    pose proof (lr_kinds _ _ _ _ _ _ _ AMP m d (pws c) LA LBL e LR INE) as (IKD & IKI & IK0 & _ & IKR & IKZ).
    split; [symmetry; exact EKD|]. split; [symmetry; exact EN|].
    pose proof (pws_nthN c i kd p n ltac:(lia) NTH) as PWS.
    assert (EE : e = {| h_kind := kd; h_p := h_p e; h_n := n |}) by (rewrite EKD, EN; destruct e; reflexivity).
    unfold wz in *.
    (* S's three written cells vs the 220-byte rest *)
    pose proof HS as HS3. unfold ser_cells in HS3.
    change ([C8 (Z_to_bv 64 P_FNV_BASIS); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 220 rest]) with ([C8 (Z_to_bv 64 P_FNV_BASIS); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] ++ [CB 220 rest]) in HS3.
    apply (proj1 (rw_cells_app psegs _ _ _ _)) in HS3. destruct HS3 as [HS0 HREST]. cbn [cells_size csize Nat.add] in HREST.
    replace (ac_sp F + P_S_OFF + Z.of_nat 20) with (ac_sp F + P_S_OFF + 20) in HREST by lia.
    assert (PS0 : PS_cells0 m F) by (unfold PS_cells0, wz; exact HS0).
    assert (HRA' : Z_to_bv 64 ra = (Z_to_bv 64 P_SER_RA_SNAP : word) \/ Z_to_bv 64 ra = (Z_to_bv 64 P_SER_RA_OBJ : word)) by (destruct HRA as [-> | ->]; [left| right]; reflexivity).
    assert (RAE : ret_pc (Z_to_bv 64 ra) = Z_to_bv 64 ra) by (destruct HRA as [-> | ->]; unfold P_SER_RA_SNAP, P_SER_RA_OBJ; (apply ret_pc_even; [cbn; lia| reflexivity])).
    (* the common packaging of the four serializer contracts *)
    assert (LIB : forall (o : DslZlib.zobj) (stream : list Z) streamf (SPEC : ser_stmtP librep hp kd streamf),
              h_p e = Some o -> streamf d o n = Some stream -> ser_val zser_def zser_inf d (h_p e) n = Some stream ->
              evt psegs (ser_sitepost zser_def zser_inf librep hp F d st m e rest ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
                (MS (mkR (Z_to_bv 64 ra) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 kd) (Z_to_bv 64 p) (Z_to_bv 64 n)
                       (Z_to_bv 64 (ac_sp F + P_S_OFF)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 P_DSL_SERIALIZE) fc None m (seg_rom psegs))).
    { intros o stream streamf SPEC HPO SF SV.
      eapply evt_mono.
      { eapply (SPEC F d st c (Z.to_N i) o n stream); try reflexivity; try first [exact AOK| exact MIC0| exact DI| exact PS0| exact FRM| exact SF| lia].
        - fold e. rewrite EE, <- HPO. reflexivity.
        - exact HRA'.
        - rewrite PWS. reflexivity. }
      intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR' & fc' & m' & -> & FRM' & MI' & PSN & PRS).
      rewrite RAE. unfold wz in *.
      exists 0, u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR', fc', m'.
      split; [reflexivity|]. split; [exact FRM'|]. split; [exact MI'|]. split; [exact PRS|].
      split.
      { eapply (rw_cells_presP F (winVSP F)); [exact PRS| exact HREST| unfold P_S_OFF; lia| unfold P_S_OFF; cbn; lia
          | cbn; unfold winVSP, winVP, P_V_OFF, P_S_OFF; intros a Ha X; lia]. }
      rewrite <- EN, SV. split; [reflexivity| exact PSN]. }
    (* by kind *)
    destruct (Z.eq_dec kd 1) as [K1|N1].
    { destruct (proj1 IKR ltac:(rewrite <- EKD; exact K1)) as [bs HPO].
      apply (LIB (DslZlib.ZO_raw bs) bs ser_bytes_streamf); [rewrite K1; exact (am_ser_raw _ _ _ _ _ _ _ AMP)| exact HPO| reflexivity| rewrite HPO; reflexivity]. }
    destruct (Z.eq_dec kd 2) as [K2|N2].
    { destruct (proj1 IKZ ltac:(rewrite <- EKD; exact K2)) as [bs HPO].
      apply (LIB (DslZlib.ZO_zbuf bs) bs ser_bytes_streamf); [rewrite K2; exact (am_ser_zbuf _ _ _ _ _ _ _ AMP)| exact HPO| reflexivity| rewrite HPO; reflexivity]. }
    destruct (Z.eq_dec kd 3) as [K3|N3].
    { destruct (proj1 IKD ltac:(rewrite <- EKD; exact K3)) as (z & ds & HPO).
      apply (LIB (DslZlib.ZO_def z ds) (zser_def (d_t d) n z ds) (ser_def_streamf zser_def)); [rewrite K3; exact (am_ser_def _ _ _ _ _ _ _ AMP)| exact HPO| reflexivity| rewrite HPO; reflexivity]. }
    destruct (Z.eq_dec kd 4) as [K4|N4].
    { destruct (proj1 IKI ltac:(rewrite <- EKD; exact K4)) as (z & ist & HPO).
      apply (LIB (DslZlib.ZO_inf z ist) (zser_inf (d_t d) n z ist) (ser_inf_streamf zser_inf)); [rewrite K4; exact (am_ser_inf _ _ _ _ _ _ _ AMP)| exact HPO| reflexivity| rewrite HPO; reflexivity]. }
    (* no such kind: the payload is None, dsl_serialize returns 1 by itself *)
    assert (HPN : h_p e = None).
    { destruct (h_p e) as [[bs|bs|z ds|z ist]|] eqn:HPE; [| | | | reflexivity]; exfalso.
      - apply N1. rewrite EKD. apply (proj2 IKR). exists bs. reflexivity.
      - apply N2. rewrite EKD. apply (proj2 IKZ). exists bs. reflexivity.
      - apply N3. rewrite EKD. apply (proj2 IKD). exists z, ds. reflexivity.
      - apply N4. rewrite EKD. apply (proj2 IKI). exists z, ist. reflexivity. }
    eapply (tr_ser_default _ (ac_sp F) (ac_lo F) kd); [exact ST| lia| exact MEMI| lia| exact N1| exact N2| exact N3| exact N4|].
    intros m' y12 MU WM MI' ST'. rewrite RAE. apply evt_done.
    assert (BAND' : PCONSTS_any F m').
    { destruct BANDA as (af & rp & PC). exists af, rp. unfold PCONSTS, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *.
      destruct PC as (BC & BA & BB). split; [| split];
        (eapply rw_cells_transport; [eassumption| exact MU| exact WM| cbn; lia]). }
    assert (V' : VAT psegs m' (ac_sp F + P_V_OFF) c).
    { unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; unfold P_V_OFF; cbn; lia]. }
    exists 1, t0, t1, t2, (Z_to_bv 64 4), y12, (Z_to_bv 64 2), a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|].
    split.
    { exists c. eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_fr_lib.minvc_reframe librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d d st m m' _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact BAND'| exact AOK| exact MU| exact WM| exact MI'| exact ST'| exact V'| reflexivity].
      all: reframe_sides. }
    split; [eapply (presP_below F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow; repeat constructor; cbn; lia]|].
    split; [eapply rw_cells_transport; [exact HREST| exact MU| exact WM| unfold P_S_OFF; cbn; lia]|].
    rewrite HPN. cbn [ser_val]. split; [reflexivity|].
    unfold P_FNV_BASIS in *. eapply rw_cells_transport; [exact HS0| exact MU| exact WM| unfold P_S_OFF; cbn; lia].
  Qed.
End SerSiteProof.

(** THE SITE PROOF:                                's statement holds *)
Theorem ser_siteP_r2_proof {rc : runConstT} : ser_siteP_r2_stmt.
Proof.
  intros zstepD zkill_def zkill_inf zser_def zser_inf librep hp AMP.
  exact (ser_siteP_body_proof zstepD zkill_def zkill_inf zser_def zser_inf librep hp AMP).
Qed.
