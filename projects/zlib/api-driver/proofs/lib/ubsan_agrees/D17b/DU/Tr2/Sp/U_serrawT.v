(*                          (                      ;                     , form agreed with                     ): the UBSan
   arm_machP fields am_ser_raw / am_ser_zbuf (      D17b/DU/Tr2/ArmStmtP.v 57331415 l.419-420), i.e.
   ArmStmtP.ser_stmtP librep hp K_RAW / K_ZBUF ser_bytes_streamf, at the r2 UBSan dsl_serialize, generic in librep / hp (R7).
   Section hypotheses: the three arm_machP laws the proof uses, word for word (ArmStmtP l.354-356 lr_frame, l.363-364 lr_vm,
   l.392-395 lr_bytes). No library premise.
   Route: 11-15 D17b/DU/Sp/U_serraw.v l.32-174 (       ): dsl_serialize for kind 1 / 2 is one dsl_ser_bytes(S, p, n) and
   return 0. The 11-15 code had a 64-byte frame with 6 saves and its call at +0x708; r2's (            dsl_serialize DIFFERS)
   is walked afresh by symbol + offset on the r2 UBSan pin: dsl_serialize+0x0 .. +0x28 (48-byte frame, saves ra s0 s1 s2;
   kind - 1 <u 2 taken), +0x14c .. +0x158 (a0 a1 a2 := S, p, n; j +0x2cc), +0x2cc jal dsl_ser_bytes (      H_serbytes,
   built), +0x2d0 j +0x2e8, +0x2e8 a0 := 0, +0x2ec .. +0x300 epilogue and ret.
       copies: to_bytes_unsigned_sr (U_serraw.v l.85), presP_ser (U_serraw.v l.110 presU_ser, P names).
   New: scells_nil (S's entry cells as H_serbytes.scells of the empty stream, without computing the 4 MiB nat). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import H_serbytes.   (* dsl_ser_bytes (     , built) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_fr_lib.   (* minvc_reframe, In_lib_arena: full names *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require SerKindsU.   (* the statement header: full names *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** 11-15 D17b/DP/Sp/P_tr_Vc.v:192 *)
Lemma land_ones64 : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.

(** dsl_serialize for kind 1 / 2: the frame, one dsl_ser_bytes, a0 = 0 (11-15 U_serraw.v l.32) *)
Definition dsl_ser_rawz_post (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp lo A : Z) (s : list Z) (bs : list byte) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 : word) (m' : mem),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(sp - 48, sp); (A, A + 20)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo sp
    /\ scells m' A (s ++ map bv_unsigned bs).

(** the walk (11-15 U_serraw.v l.41 dsl_ser_rawz_spec, r2 code) *)
Lemma tr_ser_rawz : forall (sp lo kind A P n : Z) (s : list Z) (bs : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegs m -> stk psegs m lo sp -> lo + 48 <= sp ->
  kind = 1 \/ kind = 2 ->
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> sp <= A ->
  bytes_at psegs m P bs -> 0 < P -> Z.of_nat (length bs) = n -> P + n <= lo ->
  scells m A s ->
  evt psegs (dsl_ser_rawz_post x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp lo A s bs m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 kind) (Z_to_bv 64 P) (Z_to_bv 64 n) (Z_to_bv 64 A)
             x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DSL_SERIALIZE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros MI ST LO KR A8 A0 AB ASP PB P0 LEN PLO SC.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB. unfold scells in SC.
  pose proof (munch_refl [(sp - 48, sp); (A, A + 20)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold P_DSL_SERIALIZE.
  (* addi sp,-48 ; sd ra s0 s1 s2 *)
  zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep.
  (* mv s0,a3 ; mv s2,a2 ; addi a2,a0,-1 ; li a3,2 ; mv s1,a1 ; bltu a2,a3 (taken: kind in {1,2}) *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:Br;
    [ clear Br | exfalso; destruct KR as [-> | ->]; cbv in Br; discriminate ] end.
  (* +0x14c: mv a0,s0 ; mv a1,s1 ; mv a2,s2 ; j +0x2cc ; +0x2cc: jal dsl_ser_bytes *)
  zstep. zstep. zstep. zstep. zstep.
  eapply evt_cut.
  { eapply (dsl_ser_bytes_spec A P n s bs _ F fc); [exact A8| exact A0| exact AB| exact PB| exact P0| exact LEN| left; lia| exact MI| exact SC]. }
  intros ms2 PO2. destruct PO2 as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & SC2).
  rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + 0x2d0))) by (cbn; lia).
  match goal with H : rw_cells psegs ?m1 (sp + -48) _ |- _ => rename H into FR1 end.
  match goal with H : stk psegs ?m1 lo (sp + -48) |- _ => rename H into ST1 end.
  assert (FR2 : rw_cells psegs m2 (sp + -48) _) by (eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; lia]).
  assert (ST2 : stk psegs m2 lo (sp + -48)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
  clear FR1 ST1.
  (* +0x2d0: j +0x2e8 ; li a0,0 ; ld ra s0 s1 s2 ; addi sp,48 ; ret *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 sp. zstep.
  apply evt_done. unfold dsl_ser_rawz_post. do 11 eexists.
  split; [reflexivity|].
  split. { eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]]. unfold sub_fp. cbn [outside]. intros x (_ & H & _). split; [exact H| exact I]. }
  split; [eapply wmono_trans; [exact WM| exact WM2]|].
  split; [exact MI2|]. split; [exact ST2| exact SC2].
Qed.

(** 11-15 D17b/DU/Sp/U_serraw.v l.85 (A26.to_bytes_unsigned, restated) *)
Lemma to_bytes_unsigned_sr : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  intros l FB. unfold to_bytes. rewrite map_map. induction FB as [|x l Hx FB IH]; cbn; [reflexivity|]. f_equal; [| exact IH].
  apply unsigned_lit8. exact Hx.
Qed.

(** S's entry cells (ArmStmtP.PS_cells0) are H_serbytes.scells of the empty stream *)
Lemma scells_nil : forall m A, rw_cells psegs m A [C8 (Z_to_bv 64 fnv_basis); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] -> scells m A [].
Proof. intros m A H. unfold scells. rewrite firstn_nil. exact H. Qed.

Section SerRaw.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the arm_machP laws used, word for word (ArmStmtP l.354-356, l.363-364, l.392-395) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
      librep m d' ps LA LBL.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
      h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
      h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
      /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.

  (** 11-15 U_serraw.v l.110 (presU_ser): dsl_serialize's footprint (its 48-byte frame below SPF, the 20 bytes of S) keeps the
      caller's memory outside V and S *)
  Lemma presP_ser : forall F st L m m',
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch [(ac_sp F - 48, ac_sp F); (ac_sp F + P_S_OFF, ac_sp F + P_S_OFF + 20)] m m' ->
    wmono psegs m m' -> presP F (winVSP F) m m'.
  Proof.
    intros F st L m m' HP AOK MU WM a Ha HC. pose proof ATOP_lo as AL.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn [outside].
    destruct HC as [[H1 H2]|[HC|[HC _]]]; unfold winVSP, winVP, P_V_OFF, P_S_OFF in *.
    - refine (conj _ (conj _ I)); lia.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
      refine (conj _ (conj _ I)); lia.
    - unfold GLOBALS_TOP in HC. refine (conj _ (conj _ I)); lia.
  Qed.

  (** K_RAW and K_ZBUF: the slot's own bytes (11-15 U_serraw.v l.126 ser_rawz_U) *)
  Theorem ser_rawz_U : forall kind, kind = K_RAW \/ kind = K_ZBUF -> ser_stmtP librep hp kind ser_bytes_streamf.
  Proof.
    intros kind KK F d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m
           AOK MC DI S0 Hi NTH SF -> -> -> RA -> -> -> -> FRM.
    pose proof MC as (LA & LBL & errv & V & REL & WF & BANDA & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    (* the object's bytes and its arena block *)
    assert (OB : o = ZO_raw stream \/ o = ZO_zbuf stream) by (destruct o; cbn in SF; try discriminate SF; injection SF as <-; tauto).
    assert (HPo : h_p (nthN i (d_h d) h_empty) = Some o) by (rewrite NTH; reflexivity).
    destruct (LR_BYTES m d (pws c) LA LBL i o stream LR Hi HPo OB) as (HN & BY & (p & A0 & t & INA & EP & SZ)).
    rewrite NTH in HN. cbn [h_n] in HN.
    assert (SB : Forall (fun b => 0 <= b < 256) stream).
    { assert (INE : In (nthN i (d_h d) h_empty) (d_h d)) by (rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ WF); lia).
      exact (proj1 (Forall_forall _ _) (di_bytes _ DI) _ INE stream ltac:(rewrite HPo; destruct OB as [-> | ->]; [left| right]; reflexivity)). }
    assert (INAL : In (p, A0, t) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_fr_lib.In_lib_arena; exact INA).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INAL) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    assert (LEN : Z.of_nat (length (to_bytes stream)) = n) by (rewrite HN; unfold to_bytes, zlength; rewrite length_map; reflexivity).
    assert (ZN : 0 <= zlength stream) by (unfold zlength; lia).
    assert (S0' : scells m (ac_sp F + P_S_OFF) []) by (apply scells_nil; exact S0).
    unfold wz in *.
    eapply evt_mono.
    { eapply (tr_ser_rawz (ac_sp F) (ac_lo F) kind (ac_sp F + P_S_OFF) (nthN i (pws c) 0) n [] (to_bytes stream) m FR fc);
        [ exact MEMI | exact ST | clear - ALO; lia
        | unfold K_RAW, K_ZBUF in KK; exact KK
        | unfold P_S_OFF; clear - A16; Z.div_mod_to_equations; lia | unfold P_S_OFF; clear - CE ALO AL; lia
        | unfold P_S_OFF; clear - AAB AB47; lia | unfold P_S_OFF; clear; lia
        | exact BY | rewrite EP; clear - B1; lia | exact LEN | rewrite EP; clear - B4 SZ CE HN ZN; lia
        | exact S0' ]. }
    intros ms' PO. destruct PO as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & m' & -> & MU & WM & MI' & ST' & SC').
    cbn [app] in SC'. rewrite (to_bytes_unsigned_sr stream SB) in SC'.
    unfold ser_postP. exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, t3, t4, t5, t6, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|].
    split.
    { assert (BAND' : PCONSTS_any F m').
      { destruct BANDA as (af & rp & PC). exists af, rp. unfold PCONSTS, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *.
        destruct PC as (BC & BA & BB). split; [| split];
          (eapply rw_cells_transport; [eassumption| exact MU| exact WM| unfold P_S_OFF; cbn; lia]). }
      assert (V' : VAT psegs m' (ac_sp F + P_V_OFF) c).
      { unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; unfold P_V_OFF, P_S_OFF; cbn; lia]. }
      exists c. eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_fr_lib.minvc_reframe librep hp LR_FRAME LR_VM F d d s m m' _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact BAND'| exact AOK| exact MU| exact WM| exact MI'| exact ST'| exact V'| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; unfold P_LOCALS_OFF, P_S_OFF; lia).
      all: try (unfold zlength in *; lia). }
    split; [unfold PS_cellsN, wz; cbv zeta; exact SC'|].
    eapply (presP_ser F s (LA ++ LBL) m m' HP AOK); [exact MU| exact WM].
  Qed.

End SerRaw.

(** THE TWO FIELDS, at the header's types (D17b/DU/Tr2/Sp/SerKindsU.v) *)
Theorem ser_raw_U {rc : runConstT} : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.SerKindsU.ser_raw_U_stmt.
Proof. intros librep hp LRF LRV LRB. exact (ser_rawz_U librep hp LRF LRV LRB K_RAW (or_introl eq_refl)). Qed.
Theorem ser_zbuf_U {rc : runConstT} : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.SerKindsU.ser_zbuf_U_stmt.
Proof. intros librep hp LRF LRV LRB. exact (ser_rawz_U librep hp LRF LRV LRB K_ZBUF (or_intror eq_refl)). Qed.
