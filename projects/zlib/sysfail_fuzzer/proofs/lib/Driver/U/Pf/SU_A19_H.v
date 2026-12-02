(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Common.PrintfL Require Import Printf_zconvs.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma mf_sd_h19U : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma mf_plus0_19U : forall k (d d1 d2 : DS), mf k d d1 -> mf 0 d1 d2 -> 0 <= k -> mf k d d2.
Proof. intros k d d1 d2 M1 M2 K0. replace k with (k + 0) by lia. eapply mf_trans; [exact M1| exact M2| exact K0| lia]. Qed.

Lemma upd_pr_upd19U : forall (d : DS) p1 r1 p2 r2, PA_model.upd_pr (PA_model.upd_pr d p1 r1) p2 r2 = PA_model.upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_pc19U : forall (d : DS) p r, d_pc (PA_model.upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rng19U : forall (d : DS) p r, d_rng (PA_model.upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_fe19U : forall (d : DS) p r, d_fe (PA_model.upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_steps19U : forall (d : DS) p r, d_steps (PA_model.upd_pr d p r) = d_steps d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_trans19U : forall d1 d2 d3, PA_model.prstep d1 d2 -> PA_model.prstep d2 d3 -> PA_model.prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd19U.
  rewrite upd_pr_pc19U, upd_pr_fe19U in B2. rewrite upd_pr_rng19U in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.
Lemma prstep_steps19U : forall d1 d2, PA_model.prstep d1 d2 -> d_steps d2 = d_steps d1.
Proof. intros d1 d2 (p & r & -> & _ & _). apply upd_pr_steps19U. Qed.
Lemma set_pc2_19U : forall v a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros v a b. destruct v; reflexivity. Qed.

 
Lemma u16_sim19U : forall (hp : option DslZlibS.zobj -> Z -> Prop) PAY CFG (d : DS) c,
  vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (A26D.u16D d) = H_u16.u16_val c (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (A26D.u16D d)) (set_pc c (H_u16.u16_pc c (to_bytes (d_prog d))))
  /\ vm_wf (snd (A26D.u16D d)) /\ PA_model.dkeep d (snd (A26D.u16D d)) /\ PA_model.prstep d (snd (A26D.u16D d)).
Proof.
  intros hp PAY CFG d c R WF.
  pose proof (PA_model.u8_sim hp PAY CFG d c R WF) as (U1 & R1 & W1 & K1).
  pose proof (PA_model.u8D_prstep d) as S1.
  unfold A26D.u16D. destruct (A26D.u8D d) as [a d1] eqn:E1. cbn [fst snd] in U1, R1, W1, K1, S1.
  pose proof (PA_model.u8_sim hp PAY CFG d1 _ R1 W1) as (U2 & R2 & W2 & K2).
  pose proof (PA_model.u8D_prstep d1) as S2.
  destruct (A26D.u8D d1) as [b d2] eqn:E2. cbn [fst snd] in U2, R2, W2, K2, S2 |- *.
  pose proof K1 as (P1 & _). rewrite P1 in U2.
  set (P := to_bytes (d_prog d)) in *.
  assert (OB : forall (c0 : vmc), U_u32.obyte (mv_frame_end c0) P (mv_pc c0) = (U_u8.u8_val c0 P, U_u8.u8_pc c0)).
  { intros c0. rewrite (U_u32.u8_val_obyte c0 P), (U_u32.u8_pc_obyte c0 P).
    destruct (U_u32.obyte _ _ _); reflexivity. }
  assert (FE : forall (c0 : vmc) p, mv_frame_end (set_pc c0 p) = mv_frame_end c0) by (intros [] p; reflexivity).
  assert (PC : forall (c0 : vmc) p, mv_pc (set_pc c0 p) = p) by (intros [] p; reflexivity).
  pose proof (OB c) as O1. rewrite <- U1 in O1.
  pose proof (OB (set_pc c (U_u8.u8_pc c))) as O2. rewrite <- U2, FE, PC in O2.
  rewrite set_pc2_19U in R2.
  unfold H_u16.u16_val, H_u16.u16_pc, H_u16.u16_fun.
  rewrite O1. cbn beta iota. rewrite O2. cbn [fst snd].
  split; [reflexivity|]. split; [exact R2|]. split; [exact W2|]. split.
  - eapply PA_model.dkeep_trans; [exact K1| exact K2].
  - eapply prstep_trans19U; [exact S1| exact S2].
Qed.

 
Lemma choice_u8_19U : forall d : DS, A26D.choiceD 19 d = ((Z.to_N (fst (A26D.u8D d)) mod 19)%N, snd (A26D.u8D d)).
Proof. intros d. unfold A26D.choiceD. destruct (A26D.u8D d) as [b d1]. reflexivity. Qed.

 
Lemma bits_eq19U : forall u, 0 <= u -> -1 + Z.of_N ((Z.to_N u mod 19)%N) = u mod 19 - 1.
Proof. intros u U. rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 19) with 19. lia. Qed.

 
Lemma snez_rc_okZ19U : forall r, (if r =? 0 then 0 else 1) = ZArmsD.rc_okZ r.
Proof. intros r. unfold ZArmsD.rc_okZ. reflexivity. Qed.

 
 
 
 
Definition ZF_inf_primeSU19 : list Z := str "inf_prime bits=%d val=%d rc=%d"%string ++ [10] ++ [0].
Definition prime_line19U (b v r : Z) : list Z :=
  s"inf_prime bits=" ++ sdecZ b ++ s" val=" ++ sdecZ v ++ s" rc=" ++ sdecZ r ++ DslZlib.nl.
Lemma zline_inf_primeSU19 : forall b v r, -2^31 <= b < 2^31 -> -2^31 <= v < 2^31 -> -2^31 <= r < 2^31 ->
  renders ZF_inf_primeSU19 [PA_i b; PA_i v; PA_i r] (prime_line19U b v r).
Proof. intros. unfold ZF_inf_primeSU19, prime_line19U, DslZlib.nl. pp_zline. Qed.
Lemma prime_line19U_len : forall b v r, 1 <= zlength (prime_line19U b v r) <= 239.
Proof.
  intros b v r. unfold prime_line19U, zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length b) as L1. pose proof (PA_model.sdecZ_length v) as L2. pose proof (PA_model.sdecZ_length r) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ b). generalize dependent (sdecZ v). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma prime_line19U_bytes : forall b v r, Forall (fun ch => 0 <= ch < 256) (prime_line19U b v r).
Proof.
  intros b v r. unfold prime_line19U, DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
 
 
Lemma rw_cells_nil19U : forall m A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Lemma cs_mapC8_19U : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

 
 
 
Section NLStores19U.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Lemma minvnl_reframe19U : forall F (d d' : DS) st (m m' : mem) W (c c' : vmc) (LA LBL : list block),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    munch W m m' -> wmono psegsUS m m' -> PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) -> mem_inv psegsUS m' ->
    stk psegsUS m' (ac_lo F) (ac_sp F) ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d ->
    MemInvSUcNL hp F d' st m' c' LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d'))).
  Proof using.
    intros F d d' st m m' W c c' LA LBL AOK NL MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
    destruct NL as (V & REL & WF & CH & SCR & HP & C6B & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX
                    & G23).
    pose (R := fun (_ : mem) (_ : DS) (_ : list Z) (LA0 LBL0 : list block) => LA0 = LA /\ LBL0 = LBL).
    assert (MC : MemInvSUc R hp F d' st m' c').
    { eapply (PA_fr_lib.minvc_reframe R hp (fun _ _ _ _ _ _ H _ _ => H) (fun _ _ _ _ _ _ H _ _ _ _ => H)
                F d d' st m m' W c c' LA LBL);
        try first [ exact V | exact REL | exact WF | exact CH | exact SCR | exact HP | exact C6B | exact AEF | exact SO | exact PAY
                  | exact CFG | exact IB1 | exact IB2 | exact IB3 | exact ERR | exact UP | exact UR | exact SYS | exact SB | exact AUX | exact G23
                  | exact AOK | exact MU | exact WM | exact WB | exact MI' | exact ST' | exact V' | exact REL' | exact WF'
                  | exact EAR | exact EHV | exact EA | exact EH | exact ET | exact EB | exact EP | exact EC | exact ES | exact EN | exact EST
                  | (split; reflexivity) ].
      all: try (eapply PA_fr_lib.arena_chain_blocks_of; exact CH).
      all: unfold zlength in *; clear - IB1 IB2 IB3; lia. }
    destruct MC as (LA' & LBL' & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & (E1 & E2) & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                    & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & G232).
    subst LA' LBL'.
    exact (conj V2 (conj REL2 (conj WF2 (conj CH2 (conj SCR2 (conj HP2 (conj CB2 (conj AEF2 (conj SO2 (conj PAY2 (conj CFG2
          (conj IB12 (conj IB22 (conj IB32 (conj ERR2 (conj UP2 (conj UR2 (conj SYS2 (conj SB2 (conj MEMI2 (conj ST2 (conj AUX2 G232)))))))))))))))))))))).
  Qed.

  Lemma nl_mem_inv19U : forall F (d : DS) st (m : mem) c LA LBL errv, MemInvSUcNL hp F d st m c LA LBL errv -> mem_inv psegsUS m.
  Proof using. intros F d st m c LA LBL errv NL. destruct NL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _). exact MI. Qed.
  Lemma nl_heap19U : forall F (d : DS) st (m : mem) c LA LBL errv, MemInvSUcNL hp F d st m c LA LBL errv -> RHEAP st (ac_lb F ++ LA ++ LBL) m.
  Proof using. intros F d st m c LA LBL errv NL. destruct NL as (_ & _ & _ & _ & _ & HP & _). exact HP. Qed.
  Lemma nl_stk19U : forall F (d : DS) st (m : mem) c LA LBL errv, MemInvSUcNL hp F d st m c LA LBL errv -> stk psegsUS m (ac_lo F) (ac_sp F).
  Proof using. intros F d st m c LA LBL errv NL. destruct NL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & _). exact ST. Qed.
End NLStores19U.

 
Lemma presSU_w19U {rc : runConstT} : forall F st (L : list block) (m m' : mem),
  suactx_ok F -> RHEAP st (ac_lb F ++ L) m ->
  munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m m' ->
  wmono psegsUS m m' -> presSU F (winArmSU F) m m'.
Proof.
  intros F st L m m' AOK HP MU WM a Ha HC.
  pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  unfold ARM_STACK_SU, SU_DS_FRAME in *. pose proof PA_fr_lib.SU_V_OFF_val as EVO.
  assert (IMGT : AddrUS.img_hi <= ATOP) by (clear - AL; cbn; lia).
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. cbn [outside].
  unfold pclientSU, GLOBALS_TOP, PRELRO_LO, SU_DS_FRAME in HC.
  destruct HC as [[H1 H2]|[HC|[HC _]]].
  - assert (NV : ~ (ac_sp F + SU_V_OFF <= a < ac_sp F + SU_V_OFF + 648)) by (intros X; apply H2; left; exact X).
    split; [lia| split; [lia| exact I]].
  - destruct HC as (b & Hb & Hr).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
    split; [lia| split; [lia| exact I]].
  - split; [lia| split; [lia| exact I]].
Qed.
