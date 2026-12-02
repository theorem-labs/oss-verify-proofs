(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec SpinePure LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles SUSpFrame ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8 PA_fr_lib PA_lib PA_minv PA_sites PA_model P_aflag P_mut_lib A_sitesHP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import minvc_reframe_hSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require minvc_reframe_hSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import GzCloseSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_hput.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_dsl_hclear_seg_SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require HclearListS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import hput_siteSUK.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Local Lemma Z_nat_N : forall i, 0 <= i -> N.to_nat (Z.to_N i) = Z.to_nat i.
Proof. intros i Hi. apply Nat2Z.inj. rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia. reflexivity. Qed.




Local Ltac arith_only :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch type of T with
      | Prop =>
          lazymatch T with
          | @eq Z _ _ => fail | Z.le _ _ => fail | Z.lt _ _ => fail | Z.ge _ _ => fail | Z.gt _ _ => fail
          | _ /\ _ => fail | ~ _ => fail | @eq nat _ _ => fail | lt _ _ => fail | le _ _ => fail
          | _ => clear H
          end
      end
  end.


Local Lemma hput_list_set_nthU : forall (hs : list (Z * Z * Z)) i e, (i < length hs)%nat -> H_hput.hput_list hs i e = set_nth i hs e.
Proof.
  unfold H_hput.hput_list. induction hs as [|h hs IH]; intros [|i] e Hi; cbn in *; try lia; try reflexivity.
  f_equal. apply IH. lia.
Qed.



Local Lemma gz_run_file : forall (hs : list (handle DslZlibS.zobj)) (slot : N) (e : handle DslZlibS.zobj) st0,
  (forall i g, (i < 16)%N -> h_p (nthN i hs h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU st0 g) ->
  (forall g, h_p e = Some (ZO_gz g) -> GzBoundS.gz_runU st0 g) ->
  forall i g, (i < 16)%N -> h_p (nthN i (set_nthN slot hs e) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU st0 g.
Proof.
  intros hs slot e st0 OLD NEW i g Hi Hg.
  destruct (BudKeepD.nthN_set_nthN_cases hs slot i e h_empty) as [E|E]; rewrite E in Hg; [exact (NEW g Hg)| exact (OLD i g Hi Hg)].
Qed.

 
Local Lemma nthN_set_nthN_otherK : forall {A} (l : list A) i j (a d0 : A), j <> i -> nthN j (set_nthN i l a) d0 = nthN j l d0.
Proof. intros A l i j a d0 NE. rewrite !nthN_nth, set_nthN_set_nth. apply nth_set_nth_other. lia. Qed.



Local Lemma arena_chain_uniqS : forall m head ar LA1 LA2,
  arena_chain psegsUS m head ar LA1 -> arena_chain psegsUS m head ar LA2 -> LA1 = LA2.
Proof.
  intros m head ar. revert head.
  induction ar as [|[b t] ar IH]; intros head [|[[b1 A1] s1] L1] [|[[b2 A2] s2] L2] C1 C2; cbn in C1, C2;
    try contradiction; try reflexivity.
  destruct C1 as (E1 & F1 & H1 & P1 & T1 & n1 & R1 & C1').
  destruct C2 as (E2 & F2 & H2 & P2 & T2 & n2 & R2 & C2').
  subst b1 b2 s1 s2 A1 A2.
  assert (EN : Z_to_bv 64 n1 = Z_to_bv 64 n2).
  { destruct R1 as [CA1 _]. destruct R2 as [CA2 _].
    pose proof (Cells.cells_at_read psegsUS m head _ 0 _ CA1 eq_refl) as X1.
    pose proof (Cells.cells_at_read psegsUS m head _ 0 _ CA2 eq_refl) as X2.
    cbn [Cells.csize Cells.cbytes] in X1, X2. rewrite X1 in X2.
    apply (f_equal (fun o => match o with Some l => le_bytes_to_word l | None => Z_to_bv 64 0 end)) in X2.
    cbv beta iota in X2. rewrite !Mem.le_bytes_to_word_le8 in X2. exact X2. }
  assert (NE : n1 = n2).
  { destruct ar as [|[b' t'] ar'].
    - destruct L1; destruct L2; cbn in C1', C2'; try contradiction. lia.
    - destruct L1 as [|[[c1 B1] z1] L1]; [cbn in C1'; contradiction|].
      destruct L2 as [|[[c2 B2] z2] L2]; [cbn in C2'; contradiction|].
      cbn in C1', C2'.
      destruct C1' as (_ & _ & HN1 & _ & _ & k1 & RR1 & _). destruct C2' as (_ & _ & HN2 & _ & _ & k2 & RR2 & _).
      pose proof (Step.rw_cells_bound psegsUS _ _ _ RR1) as BD1. pose proof (Step.rw_cells_bound psegsUS _ _ _ RR2) as BD2.
      cbn [Cells.cells_size Cells.csize Nat.add] in BD1, BD2. subst B1 B2.
      apply (f_equal bv_unsigned) in EN. rewrite !unsigned_lit in EN by lia. exact EN. }
  subst n2. f_equal. eapply IH; eassumption.
Qed.



Local Lemma rw_cells_keep_wv : forall m m' A cs,
  rw_cells psegsUS m A cs -> (forall a, A <= a < A + Z.of_nat (Cells.cells_size cs) -> m' (wa a) = m (wa a)) ->
  (forall a, A <= a < A + Z.of_nat (Cells.cells_size cs) -> wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None) ->
  rw_cells psegsUS m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & HB)] HW] EQ WV. pose proof (Cells.cells_bytes_length cs Hwf) as CL.
  split; [split; [exact Hwf|]|].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold Mem.mrd. rewrite EQ by (rewrite CL in Hi; lia). reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi. apply WV; [lia| exact (WW i Hi)].
Qed.



Local Lemma arena_chain_presAS : forall m m' head ar LA pv,
  arena_chain psegsUS m head ar LA -> presASU LA pv m m' ->
  (forall a, 0 <= a < 2^64 -> in_block LA a -> wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None) ->
  (forall b a, In b LA -> blk_addr b <= a < blk_addr b + 16 -> ~ (pv <= a < pv + 112)) ->
  arena_chain psegsUS m' head ar LA.
Proof.
  intros m m' head ar LA pv CH PA WV HD. revert head LA CH PA WV HD.
  induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH PA WV HD; cbn in CH |- *; try exact CH.
  destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
  pose proof (Step.rw_cells_bound psegsUS _ _ _ CELLS) as BD. cbn [Cells.cells_size Cells.csize Nat.add] in BD.
  assert (INB : forall a, A <= a < A + 16 -> in_block ((b', A, sz) :: LA) a).
  { intros a Ha. exists (b', A, sz). split; [left; reflexivity| unfold blk_addr, blk_size; cbn; lia]. }
  exists next. split.
  - eapply rw_cells_keep_wv; [exact CELLS| |]; cbn [Cells.cells_size Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
    + intros a Ha. apply PA; [apply INB; lia|]. apply (HD (b', A, sz) a); [left; reflexivity| unfold blk_addr; cbn; lia].
    + intros a Ha. apply WV; [lia| apply INB; lia].
  - apply IH.
    + exact CH'.
    + intros a Ha NV. apply PA; [| exact NV]. destruct Ha as (k & Hk & Rk). exists k. split; [right; exact Hk| exact Rk].
    + intros a Ra Ha. apply WV; [exact Ra|]. destruct Ha as (k & Hk & Rk). exists k. split; [right; exact Hk| exact Rk].
    + intros b0 a Hb0 Ha. apply (HD b0 a); [right; exact Hb0| exact Ha].
Qed.

Section HputGenSUK.
  Context {rc : runConstT}.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawSU hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Let MINVC_RE : minvc_reframe_hSU_stmt librep hp := minvc_reframe_hSU_proof.minvc_reframe_hSU_proof librep hp.



  Local Lemma kinds_entry_of : forall Pv : mem -> DS -> list Z -> list block -> list block -> Prop,
    LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv Pv hp ->
    forall m d ps LA LBL e, Pv m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs))
      /\ (h_kind e = K_GZ <-> exists g, h_p e = Some (ZO_gz g)) /\ (h_kind e = K_FD <-> exists fd, h_p e = Some (ZO_fd fd)).
  Proof.
    intros Pv LK m d ps LA LBL e LR IN.
    first [ exact (proj1 (LK m d ps LA LBL LR) e IN) | exact (proj1 LK m d ps LA LBL e LR IN) ].
  Qed.


  Local Lemma kinds_api_of : forall Pv : mem -> DS -> list Z -> list block -> list block -> Prop,
    LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv Pv hp ->
    forall m d ps LA LBL e, Pv m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Proof.
    intros Pv LK m d ps LA LBL e LR IN.
    destruct (kinds_entry_of Pv LK m d ps LA LBL e LR IN) as (A & B & C & D & E & G & _ & _).
    exact (conj A (conj B (conj C (conj D (conj E G))))).
  Qed.


  Local Lemma kill_frame_gz_refl : forall d : DS, kill_frame_gz d d.
  Proof.
    intros d. constructor; [| apply incl_refl| unfold GZCLOSE_TICKS_S; lia].
    destruct d. repeat match goal with t : DslZlibS.zt |- _ => destruct t end. reflexivity.
  Qed.


  Local Lemma kill_frame_to_gz : forall d d' : DS, kill_frame d d' -> kill_frame_gz d d'.
  Proof.
    intros d d' [E S]. constructor; [| exact S| rewrite E; destruct d; cbn; unfold GZCLOSE_TICKS_S; lia].
    rewrite E. destruct d. repeat match goal with t : DslZlibS.zt |- _ => destruct t end. reflexivity.
  Qed.

  Local Lemma wf_set_hS : forall v hs, vmc_wf v -> length hs = NHANDLES -> Forall h_wf hs -> vmc_wf (set_h v hs).
  Proof. intros v hs [] L H; constructor; vmcbn; assumption. Qed.
  Local Lemma h_wf_zeroS : h_wf hzero.
  Proof. unfold h_wf, hzero, zi31, zu64. lia. Qed.



  Local Lemma presSU_V_of_arm : forall F m m' W, presSU F (winArmSU F) m m' -> munch W m m' -> wmono psegsUS m m' ->
    (forall a, winDSU F a -> outside W a) -> presSU F (winVSU F) m m'.
  Proof.
    intros F m m' W PA MU WM HDS a Ha HC.
    destruct (Z_lt_le_dec a (ac_sp F - SU_DS_FRAME)) as [L1|L1];
      [| destruct (Z_lt_le_dec a (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF)) as [L2|L2]].
    - apply PA; [exact Ha|]. unfold pclientSU in HC |- *. destruct HC as [[H1 H2]|HC]; [lia| right; exact HC].
    - split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. apply HDS. unfold winDSU. lia.
    - apply PA; [exact Ha|]. unfold pclientSU in HC |- *. destruct HC as [[H1 H2]|HC]; [| right; exact HC].
      left. split; [exact H1|]. unfold winArmSU, winDSU. intros [X|X]; [exact (H2 X)| lia].
  Qed.

  Theorem hput_siteSUK_gen : hput_siteSU_stmtK zkill_def zkill_inf zkill_gz gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Proof.
    unfold hput_siteSU_stmtK. intros P F d st m c kind o pv n sp frame
      x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc.
    intros PL AOK MI DINV FRM FSZ SP16 SPD SPLO KO GZR NR RA2 FRM0 HBO LOK TK.
    destruct PL as [PV PLF PLVM PLK PLC PLKILL PLFILE].
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LRP & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & PRL
                      & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).

    pose proof (Z.le_max_l KILL_STACK_SU GZCLOSE_STACK_SU) as MXL. pose proof (Z.le_max_r KILL_STACK_SU GZCLOSE_STACK_SU) as MXR.
    unfold HPUT_DEPTH_SU, KILL_STACK_SU, SU_DS_FRAME, SU_DSL_HPUT in *. unfold wz in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FB0.
    destruct (stk_split _ _ _ sp _ ST ltac:(first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ])) as [STlo SThi].
    pose proof PAY as PAY0.

    unfold DslPrimD.dsl_hput. change (DSL_HANDLES DslZlib.Lz) with 16%N.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 16) (choiceD 16)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB & REL1 & WF1 & K1).
    destruct (u8D d) as [b d1] eqn:EU. cbn [fst snd] in UB, REL1, WF1, K1.
    unfold choiceD. rewrite EU. cbn [fst snd N.eqb].
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- UB in BR.
    set (slotZ := b mod 16). pose proof (Z.mod_pos_bound b 16 ltac:(first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ])) as SLR. fold slotZ in SLR.
    replace (Z.to_N b mod 16)%N with (Z.to_N slotZ) by (subst slotZ; rewrite Z2N.inj_mod by lia; reflexivity).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).

    assert (LR1 : P m d1 (pws c) LA LBL) by (eapply PLVM; [exact LRP| exact KH| exact KT| exact KB| exact KA]).

    destruct (slot_factsA P hp (kinds_api_of P PLK) F d c m (pws c) LA LBL slotZ REL WF LRP ltac:(first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ]))
      as (kd & p0 & n0 & NTH & EKD & HPP & P0R & EN0 & KD & KI & K0 & KDR & KRW & KZB & EP0).
    set (e0 := nthN (Z.to_N slotZ) (d_h d) h_empty) in *.
    assert (Ee0 : nth (Z.to_nat slotZ) (d_h d) h_empty = e0) by (subst e0; rewrite nthN_nth, Z_nat_N by lia; reflexivity).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS0 & _).
    pose proof (hs_rel_length _ _ _ HS0) as HSL. pose proof (vw_h_len _ WF) as DHL.
    assert (HL16 : length (mv_h c) = 16%nat) by (rewrite <- HSL; exact DHL).
    assert (DINV1 : dinv d1).
    { rewrite <- (f_equal snd EU : snd (u8D d) = d1). eapply prstep_dinv; [apply u8D_prstep| destruct (vw_cur _ WF) as (_ & X & _); exact X| exact DINV]. }

    assert (DST1 : d_steps d1 = d_steps d)
      by (rewrite <- (f_equal snd EU : snd (u8D d) = d1); unfold u8D; destruct (d_fe d <=? d_pc d); reflexivity).

    assert (TK1 : d_alloc_n d1 + GzCloseM.GZCLOSE_TICKS_S < 2^31)
      by (rewrite <- (f_equal snd EU : snd (u8D d) = d1); unfold u8D; destruct (d_fe d <=? d_pc d); exact TK).
    assert (SL16 : (Z.to_N slotZ < 16)%N) by (change 16%N with (Z.to_N 16); apply Z2N.inj_lt; lia).
    assert (DHL1 : (N.to_nat (Z.to_N slotZ) < length (d_h d1))%nat) by (rewrite KH, DHL, Z_nat_N by lia; lia).
    set (enew := hput_eS kind o n).

    apply implMD_bind_cps. unfold DslPrimD.dsl_hclear, DslPrimD.handle_at. apply implMD_pure_bind. cbn [fst snd]. rewrite KH. fold e0. rewrite <- EKD.

    pose proof AOK as (A16 & ALO & ASTK & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof PRE as (WFp & ALp & VPp & VBp & PLp & PCFE & FEPL & PPp & SEPp). unfold VSIZE in *.

    assert (ARF : AddrUS.img_hi <= ac_lo F /\ 0 <= ac_lo F /\ ac_sp F + SU_V_OFF + 648 <= 2^64)
      by (unfold SU_V_OFF in *; arith_only; lia).
    assert (KR : 0 <= kind < 2^31) by (destruct o; cbn in KO; subst kind; unfold K_RAW, K_ZBUF, K_DEF, K_INF, K_GZ, K_FD; lia).
    assert (KR6 : 1 <= kind <= 6) by (destruct o; cbn in KO; subst kind; unfold K_RAW, K_ZBUF, K_DEF, K_INF, K_GZ, K_FD; lia).

    assert (IN0 : In e0 (d_h d)) by (rewrite <- Ee0; apply nth_In; rewrite DHL; lia).
    destruct (kinds_entry_of _ PLK m d (pws c) LA LBL e0 LRP IN0) as (_ & _ & _ & _ & _ & _ & KG & _).

    assert (HSL0 : H_hput.hput_slot c (to_bytes (d_prog d)) = slotZ) by (unfold H_hput.hput_slot; rewrite <- UB; reflexivity).
    assert (RPC : ret_pc (Z_to_bv 64 H_hput.U_HPUT_RET) = Z_to_bv 64 H_hput.U_HPUT_RET)
      by (apply ret_pc_even; unfold H_hput.U_HPUT_RET; vm_compute; [split; congruence| reflexivity]).
    apply implM_prefix'.
    rewrite <- E1 in PAY.
    match goal with |- evt _ ?Q _ => set (QQ := Q) end.

    assert (EXITB : forall (D : Z) (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 : word),
        (kd = 3 /\ D = U_dsl_hclear_seg_SU.SU_HCLR_DEFLATE_END) \/ (kd = 4 /\ D = U_dsl_hclear_seg_SU.SU_HCLR_INFLATE_END)
          \/ (kd = 5 /\ D = U_dsl_hclear_seg_SU.SU_HCLR_GZCLOSE) ->
        VAT psegsUS m' (ac_sp F + SU_V_OFF)
          (set_h (H_hput.hput_v1 c) (HclearListS.hclear_list (mv_h c) (Z.to_nat (H_hput.hput_slot c (to_bytes (d_prog d)))))) ->
        u8ro psegsUS m' (mv_prog c) (to_bytes (d_prog d)) -> mem_inv psegsUS m' ->
        stk psegsUS m' (ac_lo F) (sp + -48) -> rw_cells psegsUS m' (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
        munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24);
               (ac_sp F + SU_V_OFF + 192 + 24 * H_hput.hput_slot c (to_bytes (d_prog d)),
                ac_sp F + SU_V_OFF + 192 + 24 * H_hput.hput_slot c (to_bytes (d_prog d)) + 24); (sp - 48, sp)] m m' ->
        wmono psegsUS m m' ->
        evt psegsUS QQ (MS (mkR (Z_to_bv 64 H_hput.U_HPUT_RET) (Z_to_bv 64 (sp + -48)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7
                                (Z_to_bv 64 n) (Z_to_bv 64 pv) (Z_to_bv 64 p0) y11 y12 y13 y14 y15 y16 y17
                                (Z_to_bv 64 kind) (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (H_hput.hput_slot c (to_bytes (d_prog d))))
                                x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (Z_to_bv 64 D) fc None m' (seg_rom psegsUS))).
    { intros D m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 HD V' PB' MI' ST' FRh MU WM.
      apply evt_done. unfold QQ. cbv beta.
      rewrite HSL0 in V', MU |- *. change (H_hput.hput_v1 c) with (set_pc c (u8_pc c)) in V'.
      set (cK := set_h (set_pc c (u8_pc c)) (HclearListS.hclear_list (mv_h c) (Z.to_nat slotZ))) in *.
      assert (KNZ : kd <> 0) by (destruct HD as [[-> _]|[[-> _]|[-> _]]]; lia).
      rewrite (proj2 (Z.eqb_neq kd 0) KNZ). apply implMD_modify_bind.
      change (sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) h_empty)) with (hclr (Z.to_N slotZ) d1).
      assert (FRM' : rw_cells psegsUS m' sp frame)
        by (eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; unfold SU_V_OFF in *; first [ (clear - ARF SPLO SPD FSZ SLR FB0 MXL MXR; lia) | lia ]]).
      assert (STF : stk psegsUS m' (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegsUS m' (ac_lo F) (sp + -48) _ ST' FRh ltac:(first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ])) as X.
        cbn [cells_size csize Nat.add] in X.
        replace (sp + -48 + Z.of_nat 48) with sp in X by lia.
        pose proof (stk_release psegsUS m' (ac_lo F) sp frame X FRM' ltac:(first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ])) as Y.
        destruct (stk_split _ _ _ (sp + Z.of_nat (cells_size frame)) _ SThi ltac:(first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ])) as [_ Z1].
        assert (Z1' : stk psegsUS m' (sp + Z.of_nat (cells_size frame)) (ac_sp F))
          by (eapply stk_transport_disjoint; [exact Z1| exact MU| exact WM| cbn; unfold SU_V_OFF in *; first [ (clear - ARF SPLO SPD FSZ SLR FB0 MXL MXR; lia) | lia ]]).
        eapply stk_merge; [exact Y| exact Z1'| first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ]]. }
      assert (WB : wbelow [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24);
                           (ac_sp F + SU_V_OFF + 192 + 24 * slotZ, ac_sp F + SU_V_OFF + 192 + 24 * slotZ + 24); (sp - 48, sp)]
                          (ac_lo F) (ac_sp F + SU_V_OFF + 648))
        by (unfold wbelow; repeat constructor; cbn; unfold SU_V_OFF in *; clear - ARF SPLO SPD SLR PV KR NR MXL MXR; lia).
      assert (RELK1 : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slotZ) d1) cK).
      { subst cK. unfold hclr. pose proof REL1 as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite set_nthN_set_nth, Z_nat_N by lia. apply (hs_rel_clearA hp LR_HP_NONE); [assumption| rewrite HL16; lia]. }
      assert (PWSK : set_nthN (Z.to_N slotZ) (pws cK) p0 = pws c).
      { subst cK. rewrite pws_set_h. rewrite <- (pws_set_h c). apply (pws_hclear_restore c slotZ kd p0 n0 NTH). lia. }
      assert (MKc : MemInvSUKc P hp F (Z.to_N slotZ) p0 d1 st m' cK LA LBL).
      { eapply (minvKc_reframeA P hp PLF PLVM F d d1 (Z.to_N slotZ) p0 st m m' _ c cK LA LBL);
          try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact BRK| exact LRP| exact AEF| exact SO| exact PAY0
                    | exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact PRL| exact SYS| exact SB| exact AUX| exact GZ
                    | exact AOK| exact MU| exact WM| exact WB| exact MI'| exact STF| exact V'| exact RELK1| exact WF1| exact PWSK
                    | exact KH| exact KT| exact KB| exact KA| exact KP| exact KC| exact KS| exact KN| exact DST1].
        all: try reflexivity. all: subst cK; vmcbn; reflexivity. }
      assert (WFK : vmc_wf cK).
      { subst cK. rewrite HclearListS.hclear_list_set_nth by (rewrite HL16; lia).
        apply wf_set_hS; [apply u8_wf; [exact WFC| exact PCFE]| rewrite length_set_nth; exact (wf_h_len _ WFC)| apply Forall_set_nth; [exact (wf_h _ WFC)| exact h_wf_zeroS]]. }
      assert (HLK : length (mv_h cK) = 16%nat)
        by (subst cK; vmcbn; rewrite HclearListS.hclear_list_set_nth, length_set_nth by (rewrite HL16; lia); exact HL16).

      assert (POSTK : forall (KF : DS -> DS -> Prop) (dk0 : DS) (st2 : PState) (ms2 : machine_state),
          (forall a b, KF a b -> kill_frame_gz a b) ->
          kill_postPSU P hp KF F LA p0 cK (hclr (Z.to_N slotZ) d1) m' (Z_to_bv 64 H_hput.U_HPUT_RET) (Z_to_bv 64 (sp + -48))
            (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (Z_to_bv 64 n) (Z_to_bv 64 pv) (Z_to_bv 64 kind) (Z_to_bv 64 (ac_sp F + SU_V_OFF))
            (Z_to_bv 64 slotZ) x21 x22 x23 x24 x25 x26 x27 (tt, dk0) st2 ms2 ->
          implM psegsUS ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify
                           (fun d0 : DS => sd_h d0 (set_nthN (Z.to_N slotZ) (d_h d0) {| h_kind := kind; h_p := Some o; h_n := n |})) ;;;
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret (Z.to_N slotZ)) dk0) st2
            (hput_postSUK librep hp F d m c sp frame kind o pv n x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ms2).
      { intros KF dk0 st2 ms2 KFG PO.
        unfold kill_postPSU in PO. cbn [snd] in PO.
        destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2
                        & STK2 & DINV2 & KF2 & WMk).
        rewrite (unsigned_lit (sp + -48)) in STK2, PR2 by (clear - ARF SPLO SPD MXL MXR; unfold SU_V_OFF in *; lia).
        rewrite RPC.
        pose proof MIc2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & BRK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3'
                            & ERR2 & UP2 & PRL2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZ2).
        destruct (stk_split _ _ _ (sp + -48) _ ST2 ltac:(first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ])) as [ST2lo ST2hi].
        assert (FRh2 : rw_cells psegsUS m2 (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
        { eapply (rw_cells_restore m' m2); [exact FRh| intros a Ha; apply STK2;
            cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha;
            first [ (clear - Ha ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ]| ].
          cbn [cells_size csize Nat.add].
          destruct (stk_split _ _ _ (sp + -48 + Z.of_nat 48) _ ST2hi ltac:(cbn; lia)) as [X _]. exact X. }
        assert (FRM2' : rw_cells psegsUS m2 sp frame).
        { eapply (rw_cells_restore m' m2); [exact FRM'| intros a Ha; apply STK2; first [ (clear - Ha ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ]| ].
          destruct (stk_split _ _ _ sp _ ST2hi ltac:(first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ])) as [_ X].
          destruct (stk_split _ _ _ (sp + Z.of_nat (cells_size frame)) _ X ltac:(first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ])) as [Y _]. exact Y. }
        pose proof (kg_eq _ _ (KFG _ _ KF2)) as EDK.
        assert (DKH : d_h dk0 = set_nthN (Z.to_N slotZ) (d_h d1) h_empty) by (rewrite EDK; reflexivity).
        assert (DSTK : d_steps dk0 = d_steps d) by (rewrite EDK; exact DST1).
        apply implM_prefix'.
        eapply evt_cut.
        { eapply (H_hput.dsl_hput_tail sp (ac_sp F + SU_V_OFF) cK slotZ kind pv n (ac_lo F) m2 FR2 fc2);
          [ exact V2| exact WFK| clear - A16; unfold SU_V_OFF; Z.div_mod_to_equations; lia
          | clear - ARF SPLO SPD MXL MXR; unfold SU_V_OFF in *; lia| unfold VSIZE; clear - ARF; unfold SU_V_OFF in *; lia| exact MEMI2
          | clear - SLR; lia| exact KR| unfold zu64; clear - PV; lia| unfold zu64; clear - NR; lia| exact ST2lo
          | clear - ARF; lia| clear - SPLO MXL MXR; lia| clear - ARF SPLO SPD; unfold SU_V_OFF in *; lia| clear - ARF SPLO SPD; unfold SU_V_OFF in *; lia
          | exact FRh2]. }
        cbv beta. intros ms3 PT. unfold H_hput.hput_tail_post in PT.
        destruct PT as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & ST3).
        rewrite hput_list_set_nthU in V3 by (rewrite HLK; lia).
        apply evt_done. apply implMD_modify_bind. apply implMD_ret. apply evt_done.
        set (c3 := set_h cK (set_nth (Z.to_nat slotZ) (mv_h cK) (kind, pv, n))) in *.
        set (d3 := sd_h dk0 (set_nthN (Z.to_N slotZ) (d_h dk0) {| h_kind := kind; h_p := Some o; h_n := n |})).
        assert (PWS3 : pws c3 = set_nthN (Z.to_N slotZ) (pws cK) pv).
        { subst c3. rewrite pws_set_h, map_set_nth, set_nthN_set_nth, Z_nat_N by (rewrite ?HLK; lia). reflexivity. }
        assert (FRM3 : rw_cells psegsUS m3 sp frame)
          by (eapply rw_cells_transport; [exact FRM2'| exact MU3| exact WM3| cbn; unfold SU_V_OFF in *; first [ (clear - ARF SPLO SPD FSZ SLR FB0 MXL MXR; lia) | lia ]]).
        assert (STF3 : stk psegsUS m3 (ac_lo F) (ac_sp F)).
        { pose proof (stk_release psegsUS m3 (ac_lo F) sp frame ST3 FRM3 ltac:(first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ])) as X.
          destruct (stk_split _ _ _ (sp + Z.of_nat (cells_size frame)) _ ST2hi ltac:(first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ])) as [_ Z1].
          assert (Z1' : stk psegsUS m3 (sp + Z.of_nat (cells_size frame)) (ac_sp F))
            by (eapply stk_transport_disjoint; [exact Z1| exact MU3| exact WM3| cbn; unfold SU_V_OFF in *; first [ (clear - ARF SPLO SPD FSZ SLR FB0 MXL MXR; lia) | lia ]]).
          eapply stk_merge; [exact X| exact Z1'| first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ]]. }
        assert (WB3 : Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F + SU_V_OFF + 648)
                        [(ac_sp F + SU_V_OFF + 192 + 24 * slotZ, ac_sp F + SU_V_OFF + 192 + 24 * slotZ + 24); (sp - 48, sp)])
          by (repeat constructor; cbn; unfold SU_V_OFF in *; clear - ARF SPLO SPD SLR PV KR NR MXL MXR; lia).
        assert (DHLK : length (d_h dk0) = 16%nat) by (rewrite DKH, length_set_nthN, KH; exact DHL).
        assert (DINV3 : dinv d3).
        { subst d3. apply dinv_set_h; [exact DINV2| | | |]; rewrite ?set_nthN_set_nth.
          - rewrite length_set_nth. exact DHLK.
          - apply Forall_set_nth; [exact (vw_h _ (di_wf _ DINV2))|]. cbn. lia.
          - apply Forall_set_nth; [exact (di_h0 _ DINV2)|]. cbn. intros; lia.
          - apply Forall_set_nth; [exact (di_bytes _ DINV2)|]. exact HBO. }
        assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3).
        { subst c3 d3. pose proof REL2 as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
          repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
          rewrite set_nthN_set_nth, Z_nat_N by (rewrite ?HLK; lia).
          apply hs_rel_put; [assumption| rewrite HLK; lia|]. unfold h_rel. cbn. repeat split; try (first [ (clear - KR KR6 NR SLR; lia) | lazymatch goal with |- context [hp] => fail | _ => lia end ]).
          apply LR_HP_SOME. exact PV. }
        assert (WF3 : vm_wf d3) by exact (di_wf _ DINV3).
        assert (LRF3 : librep m2 d3 (pws c3) LA2 LBL2).
        { rewrite PWS3. subst d3.
          assert (E0 : nthN (Z.to_N slotZ) (d_h dk0) h_empty = h_empty) by (rewrite DKH; apply nthN_set_nthN_same; exact DHL1).
          exact (PLFILE m2 dk0 (pws cK) LA2 LBL2 (Z.to_N slotZ) LR2 SL16 E0). }
        assert (MC3 : MemInvSUc librep hp F d3 st2 m3 c3).
        { eapply (MINVC_RE LR_FRAME LR_VM F dk0 d3 st2 m2 m3 _ cK c3 LA2 LBL2);
            try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact BRK2| exact LRF3| exact AEF2| exact SO2
                      | exact PAY2| exact CFG2| exact IB1'| exact IB2'| exact IB3'| exact ERR2| exact UP2| exact PRL2| exact SYS2| exact SB2
                      | exact AUX2| exact GZ2| exact AOK| exact MU3| exact WM3| exact WB3| exact MI3| exact STF3| exact V3| exact REL3| exact WF3].
          all: subst d3 c3; vmcbn; dvcbn; try reflexivity; try assumption.

          all: split; [apply gz_run_file; [exact (proj1 GZ2)| cbn; intros g' E; injection E as ->; rewrite DSTK; apply GZR; reflexivity]| exact (proj2 GZ2)]. }
      

      assert (KCK : mv_arena cK = mv_arena c) by (subst cK; vmcbn; reflexivity).
      assert (KB1 : forall i, (i < 16)%N -> i <> Z.to_N slotZ -> nthN i (pws c3) 0 = nthN i (pws c) 0).
      { intros i _ Hne. rewrite PWS3, nthN_set_nthN_otherK by exact Hne. rewrite <- PWSK, nthN_set_nthN_otherK by exact Hne. reflexivity. }
      assert (KB2 : mv_arena c3 = mv_arena c) by (subst c3; vmcbn; exact KCK).
      assert (DKA : d_arena dk0 = d_arena d1) by (rewrite EDK; reflexivity).
      assert (KDB : d_arena d3 = d_arena d) by (change (d_arena d3) with (d_arena dk0); rewrite DKA; exact KA).
      assert (KB3 : forall LA0, arena_chain psegsUS m (mv_arena c) (d_arena d) LA0 ->
                (forall b a, In b LA0 -> blk_addr b <= a < blk_addr b + 16 ->
                   ~ (nthN (Z.to_N slotZ) (pws c) 0 <= a < nthN (Z.to_N slotZ) (pws c) 0 + 112)) ->
                arena_chain psegsUS m3 (mv_arena c3) (d_arena d3) LA0).
      { intros LA0 CH0 HD0. rewrite (arena_chain_uniqS m (mv_arena c) (d_arena d) LA0 LA CH0 CH) in HD0 |- *.
        assert (P0E : nthN (Z.to_N slotZ) (pws c) 0 = p0).
        { rewrite <- PWSK. apply nthN_set_nthN_same. rewrite Z_nat_N by lia. unfold pws. rewrite length_map, HLK. lia. }
        rewrite P0E in HD0.
        assert (CHm1 : arena_chain psegsUS m' (mv_arena c) (d_arena d) LA).
        { eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL));
            [exact CH| exact HP| intros bq Hbq; apply in_or_app; right; apply in_or_app; left; exact Hbq| exact MU| exact WM| exact WB| exact ALO]. }
        assert (CHm2 : arena_chain psegsUS m2 (mv_arena c) (d_arena d) LA).
        { eapply (arena_chain_presAS m' m2 _ _ LA p0); [exact CHm1| exact PA2| | exact HD0].
          intros a Ra INa WVa. apply (WMk a Ra); [| exact WVa].
          destruct INa as (k & Hk & Rk). exists k. split; [apply in_or_app; right; exact Hk| exact Rk]. }
        assert (ELA2 : LA2 = LA).
        { eapply arena_chain_uniqS; [exact CH2|]. rewrite KCK, DKA, KA. exact CHm2. }
        rewrite KB2, KDB.
        eapply (arena_chain_frame st2 (ac_lb F ++ LA2 ++ LBL2));
          [exact CHm2| exact HP2| intros bq Hbq; apply in_or_app; right; apply in_or_app; left; rewrite ELA2; exact Hbq
          | exact MU3| exact WM3| exact WB3| exact ALO]. }
      assert (KB4 : forall LA0 a, arena_chain psegsUS m (mv_arena c) (d_arena d) LA0 -> 0 <= a < 2^64 -> in_block (ac_lb F ++ LA0) a ->
                wview psegsUS m (wa a) <> None -> wview psegsUS m3 (wa a) <> None).
      { intros LA0 a CH0 Ra INa Wa. rewrite (arena_chain_uniqS m (mv_arena c) (d_arena d) LA0 LA CH0 CH) in INa.
        exact (WM3 _ (WMk a Ra INa (WM _ Wa))). }
        unfold hput_postSUK. unfold wz.
        exists x1, z5, z6, z7, z10, z11, z12, z13, z14, z15, a6, a7, t3, t4, t5, t6, FR2, fc2, m3, dk0, c3.
        split; [reflexivity|]. split; [exact FRM2|]. split; [exact MC3|]. split; [exact FRM3|].
        split.
        { eapply presSU_trans; [| eapply presSU_trans].
          - eapply presSU_V_of_arm; [| exact MU| exact WM| ].
            + eapply (presSU_arm F st LA LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
              apply wpres_cons_V; [unfold SU_V_OFF in *; clear - ARF SPLO SPD SLR PV KR NR MXL MXR; lia| unfold SU_V_OFF in *; clear - ARF SPLO SPD SLR PV KR NR MXL MXR; lia|].
              apply wpres_cons_V; [unfold SU_V_OFF in *; clear - ARF SPLO SPD SLR PV KR NR MXL MXR; lia| unfold SU_V_OFF in *; clear - ARF SPLO SPD SLR PV KR NR MXL MXR; lia|].
              apply wpres_cons_stk; [unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; clear - ARF SPLO SPD SLR PV KR NR MXL MXR; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; clear - ARF SPLO SPD SLR PV KR NR MXL MXR; lia|].
              apply wpres_nil.
            + intros a Ha. unfold winDSU in Ha. cbn. unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *. clear - Ha ARF SPLO SPD SLR. repeat split; lia.
          - intros a Ha HCl. apply PR2; [exact Ha|]. unfold pclientSU in HCl |- *.
            destruct HCl as [[H1 H2]|[HB|HCl]]; [left; split; [exact H1| unfold SU_DS_FRAME in *; clear - H1 SPD; lia]
                                                | right; left; exact HB| right; right; exact HCl].
          - eapply presSU_V_of_arm; [| exact MU3| exact WM3| ].
            + eapply (presSU_arm F st2 LA2 LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| | intros iv []].
              apply wpres_cons_V; [unfold SU_V_OFF in *; clear - ARF SPLO SPD SLR PV KR NR MXL MXR; lia| unfold SU_V_OFF in *; clear - ARF SPLO SPD SLR PV KR NR MXL MXR; lia|].
              apply wpres_cons_stk; [unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; clear - ARF SPLO SPD SLR PV KR NR MXL MXR; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; clear - ARF SPLO SPD SLR PV KR NR MXL MXR; lia|].
              apply wpres_nil.
            + intros a Ha. unfold winDSU in Ha. cbn. unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *. clear - Ha ARF SPLO SPD SLR. repeat split; lia. }
        change (u8DS d) with (u8D d).
        split; [rewrite EU; reflexivity|].
        split; [rewrite EU; cbn [snd]; exact (KFG _ _ KF2)|].
        split; [exact DINV2|].
        split; [reflexivity|]. split; [exact DINV3|]. split; [exact SL16|].
        split; [rewrite PWS3; apply nthN_set_nthN_same; rewrite Z_nat_N by lia; unfold pws; rewrite length_map, HLK; lia|].
        split; [exact KB1|]. split; [exact KB2|]. split; [exact KB3| exact KB4]. }

      pose proof (PLKILL F d1 (Z.to_N slotZ) p0) as KSt. unfold kill_stmtSU in KSt. rewrite KH in KSt. fold e0 in KSt.

      pose proof (LocalePresSU.LOCALE_OK_munchSU _ _ _ m m' MU WM WB (proj1 ARF) LOK) as LOKk.
      unfold DslZlibDS.z_killS.
      destruct HD as [[EK ->]|[[EK ->]|[EK ->]]].
      + destruct (proj1 KD EK) as (z & ds & EP). rewrite EP in KSt |- *. cbv beta iota.
        unfold U_dsl_hclear_seg_SU.SU_HCLR_DEFLATE_END, SU_DEFLATE_END in *. unfold wz in KSt.
        eapply implMD_mono.
        { eapply (KSt st); [exact AOK| exact MKc| exact DINV1
                           | rewrite unsigned_lit by (clear - ARF SPLO SPD MXL MXR; unfold SU_V_OFF in *; lia); try unfold KILL_STACK_SU; clear - ARF SPLO SPD MXL MXR; unfold SU_V_OFF in *; lia
                           | rewrite unsigned_lit by (clear - ARF SPLO SPD MXL MXR; unfold SU_V_OFF in *; lia); clear -SP16; Z.div_mod_to_equations; lia
                           | reflexivity| reflexivity| unfold H_hput.U_HPUT_RET; vm_compute; reflexivity| reflexivity| exact FRM0| exact LOKk| exact TK1]. }
        cbv beta. intros [[] dk0] st2 ms2 PO. exact (POSTK kill_frame dk0 st2 ms2 kill_frame_to_gz PO).
      + destruct (proj1 KI EK) as (z & s0 & EP). rewrite EP in KSt |- *. cbv beta iota.
        unfold U_dsl_hclear_seg_SU.SU_HCLR_INFLATE_END, SU_INFLATE_END in *. unfold wz in KSt.
        eapply implMD_mono.
        { eapply (KSt st); [exact AOK| exact MKc| exact DINV1
                           | rewrite unsigned_lit by (clear - ARF SPLO SPD MXL MXR; unfold SU_V_OFF in *; lia); try unfold KILL_STACK_SU; clear - ARF SPLO SPD MXL MXR; unfold SU_V_OFF in *; lia
                           | rewrite unsigned_lit by (clear - ARF SPLO SPD MXL MXR; unfold SU_V_OFF in *; lia); clear -SP16; Z.div_mod_to_equations; lia
                           | reflexivity| reflexivity| unfold H_hput.U_HPUT_RET; vm_compute; reflexivity| reflexivity| exact FRM0| exact LOKk| exact TK1]. }
        cbv beta. intros [[] dk0] st2 ms2 PO. exact (POSTK kill_frame dk0 st2 ms2 kill_frame_to_gz PO).
      + assert (EKg : h_kind e0 = K_GZ) by (rewrite <- EKD; exact EK).
        destruct (proj1 KG EKg) as (g & EP). rewrite EP in KSt |- *. cbv beta iota.
        unfold U_dsl_hclear_seg_SU.SU_HCLR_GZCLOSE, SU_GZCLOSE in *. unfold wz in KSt.
        eapply implMD_mono.
        { eapply (KSt st); [exact AOK| exact MKc| exact DINV1
                           | rewrite unsigned_lit by (clear - ARF SPLO SPD MXL MXR; unfold SU_V_OFF in *; lia); try unfold KILL_STACK_SU; clear - ARF SPLO SPD MXL MXR; unfold SU_V_OFF in *; lia
                           | rewrite unsigned_lit by (clear - ARF SPLO SPD MXL MXR; unfold SU_V_OFF in *; lia); clear -SP16; Z.div_mod_to_equations; lia
                           | reflexivity| reflexivity| unfold H_hput.U_HPUT_RET; vm_compute; reflexivity| reflexivity| exact FRM0| exact LOKk| exact TK1]. }
        cbv beta. intros [[] dk0] st2 ms2 PO. exact (POSTK kill_frame_gz dk0 st2 ms2 (fun a b H => H) PO). }

    eapply H_hput.dsl_hput_seg with (lo := ac_lo F) (k0 := kd) (p0 := p0) (n0 := n0) (payload := to_bytes (d_prog d)).
    all: try first [exact PRE| exact V| exact PAY| exact MEMI| exact STlo| exact KR| (rewrite HSL0; exact NTH)
                   | exact x14].
    all: try (lazymatch goal with
              | |- forall _, _ => fail
              | |- _ -> _ => fail
              | |- _ => clear - ARF SPLO SPD FSZ SP16 PV NR E1 E2 E3 E4 E5 ALp VPp VBp PLp PCFE FEPL PPp SEPp PPOS PTOP IB1 IB2 IB3
                                A16 ALO ASTK ATR AB47 AL AH MXL MXR;
                         unfold zu64, SU_V_OFF, zlength in *; lia
              end).

    1: { intros NK3 NK4 NK5 m' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 V' PB' MI' ST' MU WM.
         apply evt_done. unfold QQ. cbv beta.
         unfold H_hput.hput_vmc, H_hput.hput_v1 in V'. rewrite HSL0 in V', MU.
         rewrite hput_list_set_nthU in V' by (rewrite HL16; lia).
         set (c' := set_h (set_pc c (u8_pc c)) (set_nth (Z.to_nat slotZ) (mv_h c) (kind, pv, n))) in *.
         assert (PWS' : pws c' = set_nthN (Z.to_N slotZ) (pws c) pv).
         { subst c'. rewrite pws_set_h, map_set_nth, set_nthN_set_nth, Z_nat_N by (rewrite ?HL16; lia). reflexivity. }
         assert (FRM' : rw_cells psegsUS m' sp frame)
           by (eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; unfold SU_V_OFF in *; first [ (clear - ARF SPLO SPD FSZ SLR FB0 MXL MXR; lia) | lia ]]).
         assert (STF : stk psegsUS m' (ac_lo F) (ac_sp F)).
         { pose proof (stk_release psegsUS m' (ac_lo F) sp frame ST' FRM' ltac:(first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ])) as X.
           destruct (stk_split _ _ _ (sp + Z.of_nat (cells_size frame)) _ SThi ltac:(first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ])) as [_ Y].
           assert (Y' : stk psegsUS m' (sp + Z.of_nat (cells_size frame)) (ac_sp F))
             by (eapply stk_transport_disjoint; [exact Y| exact MU| exact WM| cbn; unfold SU_V_OFF in *; first [ (clear - ARF SPLO SPD FSZ SLR FB0 MXL MXR; lia) | lia ]]).
           eapply stk_merge; [exact X| exact Y'| first [ (clear - ARF SPLO SPD FSZ FB0 MXL MXR; lia) | lia ]]. }

         assert (WB : Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F + SU_V_OFF + 648)
                        [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24);
                         (ac_sp F + SU_V_OFF + 192 + 24 * slotZ, ac_sp F + SU_V_OFF + 192 + 24 * slotZ + 24); (sp - 48, sp)])
           by (repeat constructor; cbn; unfold SU_V_OFF in *; clear - ARF SPLO SPD SLR PV KR NR; lia).
         set (d' := sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) enew)).
         assert (DINV' : dinv d').
         { subst d'. apply dinv_set_h; [exact DINV1| | | |]; rewrite ?set_nthN_set_nth.
           - rewrite length_set_nth, KH. exact DHL.
           - apply Forall_set_nth; [rewrite KH; exact (vw_h _ WF)|]. subst enew. cbn. lia.
           - apply Forall_set_nth; [rewrite KH; exact (di_h0 _ DINV)|]. subst enew. cbn. intros; lia.
           - apply Forall_set_nth; [rewrite KH; exact (di_bytes _ DINV)|]. subst enew. exact HBO. }
         assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d' c').
         { subst d' c'. pose proof REL1 as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
           repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
           repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
           rewrite set_nthN_set_nth, Z_nat_N, KH by (rewrite ?HL16; lia).
           apply hs_rel_put; [rewrite <- KH; assumption| rewrite HL16; lia|]. subst enew. unfold h_rel, hput_eS. cbn. repeat split; try (first [ (clear - KR KR6 NR SLR; lia) | lazymatch goal with |- context [hp] => fail | _ => lia end ]).
           apply LR_HP_SOME. exact PV. }
         assert (WF' : vm_wf d') by exact (di_wf _ DINV').

         assert (LRF : librep m d' (pws c') LA LBL).
         { rewrite PWS'. subst d'.
           destruct (Z.eq_dec kd 0) as [KZ|KNZ].
           - assert (E0 : nthN (Z.to_N slotZ) (d_h d1) h_empty = h_empty).
             { rewrite KH. fold e0. pose proof (proj1 (Forall_forall _ _) (di_h0 _ DINV) e0) as X. apply X; [exact IN0| rewrite <- EKD; exact KZ]. }
             exact (PLFILE m d1 (pws c) LA LBL (Z.to_N slotZ) LR1 SL16 E0).
           - assert (NLP : kill_noneS (h_p (nthN (Z.to_N slotZ) (d_h d1) h_empty)) = true).
             { rewrite KH. fold e0. unfold kill_noneS. destruct (h_p e0) as [o0|] eqn:EPe; [destruct o0|]; try reflexivity; exfalso.
               - apply NK3. apply (proj2 KD). do 2 eexists. first [reflexivity| exact EPe].
               - apply NK4. apply (proj2 KI). do 2 eexists. first [reflexivity| exact EPe].
               - apply NK5. rewrite EKD. apply (proj2 KG). eexists. first [reflexivity| exact EPe]. }
             pose proof (PLC m d1 (pws c) LA LBL (Z.to_N slotZ) LR1 NLP) as LR2.
             assert (E0 : nthN (Z.to_N slotZ) (d_h (hclr (Z.to_N slotZ) d1)) h_empty = h_empty).
             { unfold hclr. rewrite d_h_sd_h. apply nthN_set_nthN_same. exact DHL1. }
             pose proof (PLFILE m (hclr (Z.to_N slotZ) d1) (set_nthN (Z.to_N slotZ) (pws c) 0) LA LBL (Z.to_N slotZ) LR2 SL16 E0) as LF.
             unfold hclr in LF. rewrite d_h_sd_h, sd_h_sd_h, !set_nthN_twice in LF. exact LF. }
         assert (MC' : MemInvSUc librep hp F d' st m' c').
         { eapply (MINVC_RE LR_FRAME LR_VM F d d' st m m' _ c c' LA LBL);
             try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact BRK| exact LRF| exact AEF| exact SO| exact PAY0
                       | exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact PRL| exact SYS| exact SB| exact AUX
                       | exact GZ| exact AOK| exact MU| exact WM| exact WB| exact MI'| exact STF| exact V'| exact REL'| exact WF'].
           all: subst d' c'; vmcbn; dvcbn; try reflexivity; try assumption.

           all: rewrite ?DST1; split; [apply gz_run_file; [rewrite KH; exact (proj1 GZ)| try subst enew; unfold hput_eS; cbn; intros g' E; injection E as ->; apply GZR; reflexivity]| exact (proj2 GZ)]. }

         assert (PRS : presSU F (winVSU F) m m').
         { eapply presSU_V_of_arm; [| exact MU| exact WM| ].
           - eapply (presSU_arm F st LA LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
             apply wpres_cons_V; [unfold SU_V_OFF in *; clear - ARF SPLO SPD SLR PV KR NR; lia| unfold SU_V_OFF in *; clear - ARF SPLO SPD SLR PV KR NR; lia|].
             apply wpres_cons_V; [unfold SU_V_OFF in *; clear - ARF SPLO SPD SLR PV KR NR; lia| unfold SU_V_OFF in *; clear - ARF SPLO SPD SLR PV KR NR; lia|].
             apply wpres_cons_stk; [unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; clear - ARF SPLO SPD SLR PV KR NR; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; clear - ARF SPLO SPD SLR PV KR NR; lia|]. apply wpres_nil.
           - intros a Ha. unfold winDSU in Ha. cbn. unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *. clear - Ha ARF SPLO SPD SLR. repeat split; lia. }

          
         assert (KA1 : forall i, (i < 16)%N -> i <> Z.to_N slotZ -> nthN i (pws c') 0 = nthN i (pws c) 0).
         { intros i _ Hne. rewrite PWS'. apply nthN_set_nthN_otherK. exact Hne. }
         assert (KA2 : mv_arena c' = mv_arena c) by (subst c'; vmcbn; reflexivity).
         assert (KDA : d_arena d' = d_arena d) by (change (d_arena d') with (d_arena d1); exact KA).
         assert (KA3 : forall LA0, arena_chain psegsUS m (mv_arena c) (d_arena d) LA0 ->
                   (forall b a, In b LA0 -> blk_addr b <= a < blk_addr b + 16 ->
                      ~ (nthN (Z.to_N slotZ) (pws c) 0 <= a < nthN (Z.to_N slotZ) (pws c) 0 + 112)) ->
                   arena_chain psegsUS m' (mv_arena c') (d_arena d') LA0).
         { intros LA0 CH0 _. rewrite (arena_chain_uniqS m (mv_arena c) (d_arena d) LA0 LA CH0 CH). rewrite KA2, KDA.
           eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL));
             [exact CH| exact HP| intros bq Hbq; apply in_or_app; right; apply in_or_app; left; exact Hbq| exact MU| exact WM| exact WB| exact ALO]. }
         assert (KA4 : forall LA0 a, arena_chain psegsUS m (mv_arena c) (d_arena d) LA0 -> 0 <= a < 2^64 -> in_block (ac_lb F ++ LA0) a ->
                   wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
         { intros LA0 a _ _ _ Wa. exact (WM (wa a) Wa). }
         assert (TAIL : forall dm : DS, dm = d1 \/ dm = hclr (Z.to_N slotZ) d1 ->
           implM psegsUS ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify
                            (fun d0 : DS => sd_h d0 (set_nthN (Z.to_N slotZ) (d_h d0) {| h_kind := kind; h_p := Some o; h_n := n |})) ;;;
                          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret (Z.to_N slotZ)) dm) st
             (hput_postSUK librep hp F d m c sp frame kind o pv n x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
             (MS (mkR y1 (Z_to_bv 64 sp) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m' (seg_rom psegsUS))).
         { intros dm Hdm. apply implMD_modify_bind. apply implMD_ret. apply evt_done.
           unfold hput_postSUK. unfold wz.
           exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, FR, fc, m', (hclr (Z.to_N slotZ) d1), c'.
           assert (ED : sd_h dm (set_nthN (Z.to_N slotZ) (d_h dm) {| h_kind := kind; h_p := Some o; h_n := n |}) = d').
           { subst d' enew. unfold hput_eS. destruct Hdm as [-> | ->]; [reflexivity|]. unfold hclr. rewrite d_h_sd_h, sd_h_sd_h, set_nthN_twice. reflexivity. }
           cbn beta. rewrite ED.
           split; [reflexivity|]. split; [exact FRM0|]. split; [exact MC'|]. split; [exact FRM'|]. split; [exact PRS|].
           change (u8DS d) with (u8D d).
           split; [rewrite EU; reflexivity|].
           split; [rewrite EU; cbn [snd]; apply kill_frame_gz_refl|].
           split; [apply dinv_clear_slot; exact DINV1|].
           split; [subst d' enew; unfold hclr, hput_eS; rewrite d_h_sd_h, sd_h_sd_h, set_nthN_twice; reflexivity|].
           split; [exact DINV'|]. split; [exact SL16|].
           split; [rewrite PWS'; apply nthN_set_nthN_same; rewrite Z_nat_N by lia; unfold pws; rewrite length_map, HL16; lia|].
           split; [exact KA1|]. split; [exact KA2|]. split; [exact KA3| exact KA4]. }
         destruct (Z.eq_dec kd 0) as [KZ|KNZ].
         + rewrite (proj2 (Z.eqb_eq _ _) KZ). apply implMD_ret. apply evt_done. cbn [fst snd]. apply TAIL. left. reflexivity.
         + rewrite (proj2 (Z.eqb_neq _ _) KNZ). apply implMD_modify_bind.

           assert (KRET : forall st0, (DslZlibDS.z_killS zkill_def zkill_inf zkill_gz kd (h_p e0) (h_n e0) : MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
                                        (hclr (Z.to_N slotZ) d1) st0 = mret (tt, hclr (Z.to_N slotZ) d1) st0).
           { intros st0. unfold DslZlibDS.z_killS. destruct (h_p e0) as [o0|] eqn:EPe; [destruct o0|]; try reflexivity; exfalso.
             - apply NK3. apply (proj2 KD). do 2 eexists. first [reflexivity| exact EPe].
             - apply NK4. apply (proj2 KI). do 2 eexists. first [reflexivity| exact EPe].
             - apply NK5. rewrite EKD. apply (proj2 KG). eexists. first [reflexivity| exact EPe]. }
           unfold hclr in KRET |- *.
           eapply (implMD_run _ (fun dd => (tt, dd))); [intros st0; apply KRET|]. apply evt_done. cbn [fst snd]. apply TAIL. right. reflexivity. }

    1: { intros EK m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 V' PB' MI' ST' FRh MU WM.
         exact (EXITB _ m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 (or_introl (conj EK eq_refl)) V' PB' MI' ST' FRh MU WM). }
    1: { intros EK m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 V' PB' MI' ST' FRh MU WM.
         exact (EXITB _ m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 (or_intror (or_introl (conj EK eq_refl))) V' PB' MI' ST' FRh MU WM). }
    1: { intros EK m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 V' PB' MI' ST' FRh MU WM.
         exact (EXITB _ m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 (or_intror (or_intror (conj EK eq_refl))) V' PB' MI' ST' FRh MU WM). }
  Qed.
End HputGenSUK.
