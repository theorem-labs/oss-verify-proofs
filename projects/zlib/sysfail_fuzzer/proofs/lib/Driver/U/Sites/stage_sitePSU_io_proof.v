(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RDriver_ctx TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32 H_u16 H_bounded H_take H_fill H_hget H_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_lib PA_minv PA_model PA_zsite A26_sim A26_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_stageSU PA_stageSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import stage_consts_r2 stage_sitePSU stage_sitePSU_io.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Instance Op_SU_TR_FRAME_i : ZifyClasses.CstOp SU_TR_FRAME := { TCst := 1184 ; TCstInj := eq_refl }.
Add Zify CstOp Op_SU_TR_FRAME_i.
#[local] Instance Op_SU_V_OFF_i : ZifyClasses.CstOp SU_V_OFF := { TCst := 432 ; TCstInj := eq_refl }.
Add Zify CstOp Op_SU_V_OFF_i.
#[local] Instance Op_SU_DS_FRAME_i : ZifyClasses.CstOp SU_DS_FRAME := { TCst := 352 ; TCstInj := eq_refl }.
Add Zify CstOp Op_SU_DS_FRAME_i.
#[local] Instance Op_SU_DS_SAVES_OFF_i : ZifyClasses.CstOp SU_DS_SAVES_OFF := { TCst := 248 ; TCstInj := eq_refl }.
Add Zify CstOp Op_SU_DS_SAVES_OFF_i.
#[local] Instance Op_ARM_STACK_SU_i : ZifyClasses.CstOp ARM_STACK_SU := { TCst := 65536 ; TCstInj := eq_refl }.
Add Zify CstOp Op_ARM_STACK_SU_i.
#[local] Instance Op_STAGE_DEPTHP_i : ZifyClasses.CstOp STAGE_DEPTHP := { TCst := 96 ; TCstInj := eq_refl }.
Add Zify CstOp Op_STAGE_DEPTHP_i.
#[local] Instance Op_STAGE_DEPTH_i : ZifyClasses.CstOp STAGE_DEPTH := { TCst := 96 ; TCstInj := eq_refl }.
Add Zify CstOp Op_STAGE_DEPTH_i.
#[local] Instance Op_VSIZE_i : ZifyClasses.CstOp VSIZE := { TCst := 648 ; TCstInj := eq_refl }.
Add Zify CstOp Op_VSIZE_i.
#[local] Instance Op_SU_SC_IO_i : ZifyClasses.CstOp SU_SC_IO := { TCst := AddrUS.d_sc_io ; TCstInj := eq_refl }.
Add Zify CstOp Op_SU_SC_IO_i.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Local Ltac djW := cbn [disjoint_from outside cells_size csize Nat.add Nat.mul Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia.



Local Lemma io_join : forall m A (n : nat) l1 l2 jl0, (length l1 <= n)%nat ->
    rw_cells psegsUS m A [CB (length l1) l1; CB (n - length l1) l2] -> rw_cells psegsUS m (A + Z.of_nat n) [CB 1 jl0] ->
    rw_cells psegsUS m A [CB (S n) ((l1 ++ l2) ++ jl0)].
Proof.
  intros m A n l1 l2 jl0 LE H1 H2.
  pose proof (rw_cells_merge psegsUS m A [] [CB (length l1) l1; CB (n - length l1) l2] [] ltac:(rewrite app_nil_r; exact H1)) as X.
  cbn [cells_size csize cells_bytes cbytes app Nat.add] in X. rewrite app_nil_r in X.
  replace (length l1 + (n - length l1 + 0))%nat with n in X by lia.
  assert (XY : rw_cells psegsUS m A ([CB n (l1 ++ l2)] ++ [CB 1 jl0])).
  { apply (proj2 (rw_cells_app psegsUS m A _ _)). split; [exact X|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  pose proof (rw_cells_merge psegsUS m A [] [CB n (l1 ++ l2); CB 1 jl0] [] ltac:(rewrite app_nil_r; exact XY)) as Y.
  cbn [cells_size csize cells_bytes cbytes app Nat.add] in Y. rewrite !app_nil_r in Y.
  replace (S n) with (n + 1)%nat by lia. exact Y.
Qed.



Local Lemma io_sys_cells : forall m m' V sp z,
    munch [(V + 16, V + 24); (V + 168, V + 176); (SU_SC_IO, SU_SC_IO + 32768); (sp - 96, sp)] m m' -> wmono psegsUS m m' ->
    AddrUS.img_hi <= V -> AddrUS.img_hi + 96 <= sp -> TrampSysStmtSU.sys_cells m z -> TrampSysStmtSU.sys_cells m' z.
Proof.
  intros m m' V sp z MU WM HV HSP SC.
  unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
  destruct SC as (S1 & S2 & S3 & S4 & (junkS & S5) & WFS).
  pose proof WFS as (_ & _ & LF & _ & _ & LL & LP & LC & _).
  assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
  { induction l as [|xx l IH]; cbn; [reflexivity| rewrite IH; lia]. }
  assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
  { induction l as [|xx l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
  split; [| split; [| split; [| split; [| split]]]].
  - eapply rw_cells_transport; [exact S1| exact MU| exact WM|]. djW.
  - eapply rw_cells_transport; [exact S2| exact MU| exact WM|].
    rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. cbn [Nat.mul Nat.add]. djW.
  - eapply rw_cells_transport; [exact S3| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity. djW.
  - eapply rw_cells_transport; [exact S4| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity). djW.
  - exists junkS. eapply rw_cells_transport; [exact S5| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 4096 junkS])) with 4096 by reflexivity. djW.
  - exact WFS.
Qed.

Local Lemma io_sbufs3 : forall m m' V sp,
    munch [(V + 16, V + 24); (V + 168, V + 176); (SU_SC_IO, SU_SC_IO + 32768); (sp - 96, sp)] m m' -> wmono psegsUS m m' ->
    AddrUS.img_hi <= V -> AddrUS.img_hi + 96 <= sp ->
    (exists fb, rw_cells psegsUS m SU_SC_FILE [CB 65536 fb]) /\ (exists sa, rw_cells psegsUS m SU_SC_ASTR [CB 40001 sa])
      /\ (exists sw, rw_cells psegsUS m SU_SER_WIN [CB 32768 sw]) ->
    (exists fb, rw_cells psegsUS m' SU_SC_FILE [CB 65536 fb]) /\ (exists sa, rw_cells psegsUS m' SU_SC_ASTR [CB 40001 sa])
      /\ (exists sw, rw_cells psegsUS m' SU_SER_WIN [CB 32768 sw]).
Proof.
  intros m m' V sp MU WM HV HSP ((fb & B2) & (sa & B3) & (sw & B4)).
  split; [| split].
  - exists fb. eapply rw_cells_transport; [exact B2| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). unfold SU_SC_FILE. djW.
  - exists sa. eapply rw_cells_transport; [exact B3| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). unfold SU_SC_ASTR. djW.
  - exists sw. eapply rw_cells_transport; [exact B4| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). unfold SU_SER_WIN. djW.
Qed.

Local Lemma io_aef : forall m m' V sp (d : DS),
    munch [(V + 16, V + 24); (V + 168, V + 176); (SU_SC_IO, SU_SC_IO + 32768); (sp - 96, sp)] m m' -> wmono psegsUS m m' ->
    AddrUS.img_hi <= V -> AddrUS.img_hi + 96 <= sp ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros m m' V sp d MU WM HV HSP (A1 & A2 & A3 & rest & LRS & A4). unfold PAEF_BLOCK, PAEF_EXT in *.
  split; [| split; [| split]].
  - eapply rw_cells_transport; [exact A1| exact MU| exact WM|]. djW.
  - eapply rw_cells_transport; [exact A2| exact MU| exact WM|]. djW.
  - eapply rw_cells_transport; [exact A3| exact MU| exact WM|]. djW.
  - exists rest. split; [exact LRS|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
    change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096. djW.
Qed.

Section StageIoSiteSU.
  Context {rc : runConstT}.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_BYTES : LR_BYTES_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawSU hp.

  Local Lemma kinds_api_ofD : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Proof.
    intros m d ps LA LBL e LR IN. destruct (LR_KINDS m d ps LA LBL LR) as (H & _ & _).
    destruct (H e IN) as (A & B & C & D & E & G & _ & _). exact (conj A (conj B (conj C (conj D (conj E G))))).
  Qed.

  Theorem stage_sitePSU_io_gen : stage_sitePSU_io_stmt librep hp.
  Proof using LR_FRAME_S LR_VM LR_BYTES LR_KINDS LR_HP_NONE.    
    intros F d st m c sp junk FR fc x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK MI DI IOC SPLO SPHI SP8.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SBF & MEMI & ST & AUX & GZB).
    lazymatch type of GZB with _ /\ _ => destruct GZB as [GZB ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    unfold wz in *.
    set (D := SU_SC_IO) in *. set (cap := Z.of_N SC_IO) in *. set (kind := K_RAW) in *.
    assert (ECAP : cap = 32768) by reflexivity.
    assert (ED : D = AddrUS.d_sc_io) by reflexivity.
     
    replace (Z.to_nat (Z.of_N SC_IO + 1)) with (Z.to_nat cap + 1)%nat in IOC by (rewrite ECAP; reflexivity).
    pose proof (rw_cells_split_CB psegsUS m D [] (Z.to_nat cap + 1) junk [] [Z.to_nat cap; 1%nat] IOC ltac:(cbn [sum_nat]; lia)) as IO2.
    cbn [mk_CB_cells app] in IO2.
    pose proof (proj1 (rw_cells_app psegsUS m D [_] _) IO2) as [DCk DCl]. cbn [cells_size csize Nat.add] in DCl.
    replace (D + Z.of_nat (Z.to_nat cap + 0)) with (D + cap) in DCl by (rewrite ECAP; reflexivity).
    set (jk := firstn (Z.to_nat cap) junk) in *. set (jl := firstn 1 (skipn (Z.to_nat cap) junk)) in *.
     
    assert (PSEP : D + cap <= ac_pay F \/ ac_pay F + zlength (d_prog d) <= D).
    { cbn in Q1, Q4, Q5. clear - Q1 Q4 Q5 IB1 IB2 IB3 ECAP ED PPOS. unfold zlength in *. lia. }
    set (P := to_bytes (d_prog d)) in *.
     
    assert (HS : forall k p nn, hget_res (set_pc c (u8_pc c)) P kind = Some (k, p, nn) -> p <> 0 ->
       bytes_at psegsUS m p (hsrc_of kind d) /\ Z.of_nat (length (hsrc_of kind d)) = nn
       /\ (p + nn <= D \/ D + cap <= p) /\ (p + nn <= ac_sp F + SU_V_OFF \/ ac_sp F + SU_V_OFF + VSIZE <= p) /\ (p + nn <= ac_lo F \/ sp <= p)).
    { intros k p nn HG PNZ.
      pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (_ & R1 & W1 & KK1).
      remember (snd (u8D d)) as du eqn:Edu.
      assert (EPGu : d_prog du = d_prog d) by (destruct KK1 as [X _]; exact X).
      pose proof (hget_sim hp (ac_pay F) (ac_cfg F) kind du (set_pc c (u8_pc c)) R1 W1) as HGS. rewrite EPGu in HGS. fold P in HGS.
      destruct (hgetD kind du) as [g du2] eqn:EG.
      assert (HGeq : fst (hgetD kind (snd (choiceD 3 d))) = g).
      { unfold choiceD. rewrite (surjective_pairing (u8D d)). cbn [snd]. rewrite <- Edu, EG. reflexivity. }
      destruct g as [[slot e]|].
      2:{ destruct HGS as (_ & _ & _ & HN). rewrite HN in HG. discriminate HG. }
      destruct HGS as (_ & _ & _ & Ee & SLT & HKe & pw & HRES & Hp & Pr & PW). vmcbn_in PW.
      rewrite HRES in HG. injection HG as <- <- <-.
      destruct (h_p e) as [o|] eqn:EO.
      2:{ exfalso. apply PNZ. apply (proj1 (LR_HP_NONE pw)). exact Hp. }
      destruct (stage_hit librep hp LR_BYTES kinds_api_ofD m d c LA LBL (ac_pay F) (ac_cfg F) kind (or_introl eq_refl) LR REL WF slot e o HGeq EO)
        as (bs & pA & A & t & Ho & Eb & EN & EA & INA & SZ & BA & HSRC).
      rewrite HSRC. rewrite PW, EA.
      assert (INAL : In (pA, A, t) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INA).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INAL) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G3, G4, G5.
      assert (ZL : 0 <= zlength bs) by (clear; unfold zlength; lia). unfold DslBytes.byte in SZ, ZL.
      split; [exact BA|].
      split. { rewrite to_bytes_length. rewrite EN. reflexivity. }
      rewrite EN. unfold zlength, DslBytes.byte in *.
      split. { clear - SZ ZL G1 G4 G5 ECAP ED. lia. }
      clear - SZ ZL G4 CE ALO SPHI. split; lia. }
     
    eapply (implMD_run (stageD (St:=PState) (ptr:=bptr) SC_IO kind) (stageDf SC_IO kind)); [intros st0; apply stageD_run|].
    pose proof (stage_sim hp (ac_pay F) (ac_cfg F) SC_IO kind d c (hsrc_of kind d) REL WF ltac:(fold cap; clear - ECAP; lia)
                  ltac:(subst kind; cbv; discriminate)
                  (fun pv H => proj1 (LR_HP_NONE pv) H)
                  (stage_hit_sim librep hp LR_BYTES kinds_api_ofD st m d c LA LBL (ac_pay F) (ac_cfg F) kind (or_introl eq_refl) LR REL WF
                     (or_intror (fun p A t HIN => proj1 (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                        ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact HIN)))))) as (SBY & SR & SW & SK).
    fold cap in SBY, SR. fold P in SBY, SR.
    pose proof (stageDf_prstep SC_IO kind d) as PS.
    pose proof (stageDf_bytes SC_IO kind d DI) as FBI.
    rewrite (surjective_pairing (stageDf SC_IO kind d)).
    set (inb := fst (stageDf SC_IO kind d)) in *. set (d' := snd (stageDf SC_IO kind d)) in *.
    set (staged := fst (stage_res c P cap kind (hsrc_of kind d))) in *.
    set (vf := snd (stage_res c P cap kind (hsrc_of kind d))) in *.
    assert (PCFE : d_pc d <= d_fe d) by (pose proof PRE as (_ & _ & _ & _ & _ & X & _); rewrite E3, E5 in X; exact X).
    assert (MF : mf 0 d d') by (apply prstep_mf; [exact PS| exact PCFE]).
    assert (DI' : dinv d') by (eapply prstep_dinv; [exact PS| exact PCFE| exact DI]).
    assert (KST : d_steps d' = d_steps d) by (exact (prstep_steps _ _ PS)).
    pose proof (stage_len c P cap kind (hsrc_of kind d) ltac:(clear - ECAP; lia) ltac:(destruct PRE as (_ & _ & _ & _ & _ & X & _); exact X)) as SL. fold staged in SL.
    assert (LENn : Z.of_nat (length staged) = zlength inb) by (rewrite <- SBY; unfold to_bytes, zlength; rewrite length_map; reflexivity).
    pose proof SK as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
     
    destruct (stk_split _ _ _ sp _ ST ltac:(clear - SPLO SPHI ALO; lia)) as [STlo SThi].
    eapply evt_cut.
    { eapply (dsl_stage_specW sp (ac_sp F + SU_V_OFF) D c P cap kind (ac_lo F) jk (hsrc_of kind d) m FR fc);
        [ exact V | rewrite E1; unfold u8ro; exact PAY | exact MEMI | exact PRE | subst kind; unfold K_RAW; lia
        | clear - ECAP; lia | exact DCk | clear - ED; lia
        | left; clear - ED ECAP CE AL ALO SPHI; lia | left; clear - ED ECAP CE AL; lia | rewrite E1, E2; exact PSEP | exact HS
        | exact STlo | clear - SPLO; lia | exact SP8 | clear - SPHI; lia | rewrite E1, E2; clear -PTOP CE; unfold zlength in *; lia ]. }
    cbv beta. intros ms' PO. unfold stage_postW in PO.
    destruct PO as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & junk' & m' & -> & MU & WM & MI' & V' & PB' & ST' & DC').
    fold staged vf in DC', V'.
    apply evt_done.
     
    assert (STF' : stk psegsUS m' (ac_lo F) (ac_sp F)).
    { assert (S2 : stk psegsUS m' sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM| clear - ED ECAP CE AL ALO SPLO SPHI; djW]).
      eapply stk_merge; [exact ST'| exact S2| clear - SPLO SPHI; lia]. }
    assert (EARf : mv_arena vf = mv_arena c) by (subst vf; apply stage_same_arena).
    assert (EHVf : mv_h vf = mv_h c) by (subst vf; apply (proj2 (proj2 (proj2 (stage_same_prog _ _ _ _ _))))).
    assert (INLA : forall b, In b LA -> In b (ac_lb F ++ LA ++ LBL)) by (intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb).
     
    assert (HEAPD : forall b A0 n, In b (ac_lb F ++ LA ++ LBL) -> blk_addr b <= A0 -> A0 + n <= blk_addr b + blk_size b ->
              disjoint_from [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F + SU_V_OFF + 168, ac_sp F + SU_V_OFF + 176); (D, D + cap); (sp - 96, sp)] A0 n).
    { intros b A0 n Hb B1 B2. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & _ & _ & R4 & R5).
      clear - R1 R4 R5 B1 B2 ED ECAP CE AL ALO SPLO SPHI. djW. }
    assert (CH' : arena_chain psegsUS m' (mv_arena vf) (d_arena d') LA).
    { rewrite EARf, KA. eapply arena_chain_keep; [| exact CH].
      intros b A0 cs Hb B1 B2 H. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. eapply HEAPD; [apply INLA; exact Hb| exact B1| exact B2]. }
    assert (SCR' : scratch_ok m' d' LA).
    { destruct SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
      unfold scratch_ok. rewrite KT. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (I1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply INLA; rewrite ELA; apply in_or_app; right; cbn; tauto).
      assert (I2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply INLA; rewrite ELA; apply in_or_app; right; cbn; tauto).
      assert (I3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL)) by (apply INLA; rewrite ELA; apply in_or_app; right; cbn; tauto).
      split. { eapply rw_cells_transport; [exact SCC| exact MU| exact WM|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
               unfold PDSL_STATICS. clear - ED ECAP CE AL ALO SPLO SPHI. djW. }
      split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 8192 j1])) with 8192.
               eapply HEAPD; [exact I1| cbn; lia| cbn; lia]. }
      split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 16384 j2])) with 16384.
               eapply HEAPD; [exact I2| cbn; lia| cbn; lia]. }
      eapply rw_cells_transport; [exact J3| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 32768 j3])) with 32768.
      eapply HEAPD; [exact I3| cbn; lia| cbn; lia]. }
    assert (HP' : RHEAP st (ac_lb F ++ LA ++ LBL) m').
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP.
      constructor; [left; cbn; clear - CE ALO; lia|]. constructor; [left; cbn; clear - CE ALO; lia|].
      constructor; [right; left; cbn; clear - ED ECAP; lia|]. constructor; [left; cbn; clear - CE ALO SPLO; lia| constructor]. }
    assert (LR' : librep m' d' (pws vf) LA LBL).
    { unfold pws. rewrite EHVf. apply (LR_VM m' d d' (pws c) LA LBL); [| exact KH| exact KT| exact KB| exact KA].
      apply (LR_FRAME_S m m' d (pws c) LA LBL LR); [| eapply arena_chain_blocks_of; exact CH].
      intros a Ha.
      assert (R : 0 <= a < 2^64 /\ outside [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F + SU_V_OFF + 168, ac_sp F + SU_V_OFF + 176); (D, D + cap); (sp - 96, sp)] a).
      { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Ha]].
        - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5).
          split; [lia|]. clear - Hr R1 R4 R5 ED ECAP CE AL ALO SPLO SPHI. djW.
        - apply In_lib_arena in Hb.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5).
          split; [lia|]. clear - Hr R1 R4 R5 ED ECAP CE AL ALO SPLO SPHI. djW.
        - unfold PDSL_STATICS in Ha. split; [lia|]. clear - Ha ED ECAP CE AL ALO SPLO SPHI. djW. }
      destruct R as [Ra Ro]. apply MU. rewrite wa_unsigned by exact Ra. exact Ro. }
    assert (HV : AddrUS.img_hi <= ac_sp F + SU_V_OFF) by (clear - CE AL ALO; lia).
    assert (HSP : AddrUS.img_hi + 96 <= sp) by (clear - CE AL SPLO; lia).
    assert (AEF' : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d').
    { unfold aef_cells. rewrite KC, KS, KN. exact (io_aef m m' _ sp d MU WM HV HSP AEF). }
    assert (SO' : stdout_file m' (ps_so st)).
    { eapply RDriver_ctx.stdout_file_munch; [exact MU| exact WM| | exact SO]. intros a Ha. unfold RDriver_ctx.stdout_addr in Ha.
      clear - Ha ED ECAP CE AL AH ALO SPLO SPHI. djW. }
    assert (PAY' : bytes_at psegsUS m' (ac_pay F) (to_bytes (d_prog d'))).
    { rewrite KP. eapply bytes_at_transport; [exact PAY| exact MU|]. rewrite to_bytes_length.
      eapply (HEAPD (ac_buf F)); [apply in_or_app; left; exact INB| unfold zlength in *; lia| unfold zlength in *; lia]. }
    assert (CFG' : bytes_at psegsUS m' (ac_cfg F) (to_bytes (d_cfg d'))).
    { rewrite KC. eapply bytes_at_transport; [exact CFG| exact MU|]. rewrite to_bytes_length.
      eapply (HEAPD (ac_buf F)); [apply in_or_app; left; exact INB| exact IB1| unfold zlength in *; lia]. }
    assert (ERR' : rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d')))]).
    { rewrite KT. eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. unfold RERRNO, RATP. clear - ED ECAP CE AL ALO SPLO SPHI. djW. }
    assert (UP' : stdout_ptr_cells m').
    { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UP as [U1 U2]. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM|]. clear - ED ECAP CE AL ALO SPLO SPHI. djW.
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM|]. clear - ED ECAP CE AL ALO SPLO SPHI. djW. }
    assert (UR' : prelro_cells0 m').
    { intros a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha). apply MU. unfold wz. rewrite unsigned_lit by lia.
      clear - Ha ED ECAP CE AL ALO SPLO SPHI. djW. }
    assert (SYS' : TrampSysStmtSU.sys_cells m' (DslZlibS.zt_sys (d_t d'))).
    { rewrite KT. exact (io_sys_cells m m' _ sp _ MU WM HV HSP SYS). }
    assert (SB' : sbufs_cellsSU m').
    { destruct SBF as (_ & REST).
      unfold sbufs_cellsSU. split; [| exact (io_sbufs3 m m' _ sp MU WM HV HSP REST)].
       
      assert (DCl' : rw_cells psegsUS m' (D + cap) [CB 1 jl]).
      { eapply rw_cells_transport; [exact DCl| exact MU| exact WM|]. cbn [cells_size csize Nat.add]. clear - ED ECAP CE AL ALO SPLO SPHI. djW. }
      exists ((staged ++ junk') ++ jl).
      replace 32769%nat with (S (Z.to_nat cap)) by (rewrite ECAP; reflexivity).
      apply (io_join m' D (Z.to_nat cap) staged junk' jl ltac:(clear - SL ECAP; lia) DC').
      replace (D + Z.of_nat (Z.to_nat cap)) with (D + cap) by (rewrite Z2Nat.id; [reflexivity| clear - ECAP; lia]). exact DCl'. }
    assert (AUX' : rauxv_ok m' (ac_ab F)).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL.
      constructor; [cbn; clear - AAB AL CE ALO; lia|]. constructor; [cbn; clear - AAB AL CE ALO; lia|].
      constructor; [cbn; clear - AAB AL CE ALO ED ECAP; lia|]. constructor; [cbn; clear - AAB AL CE ALO SPLO SPHI; lia| constructor]. }
     
    assert (GZB' : forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g).
    { intros i0 g Hi Hg. rewrite KST. rewrite KH in Hg. exact (GZB i0 g Hi Hg). }
    assert (MC' : MemInvSUc librep hp F d' st m' vf).
    { exists LA, LBL.
      split; [exact V'|]. split; [exact SR|]. split; [exact SW|]. split; [exact CH'|]. split; [exact SCR'|]. split; [exact HP'|].
      split; [exact BRK|]. split; [exact LR'|]. split; [exact AEF'|]. split; [exact SO'|]. split; [exact PAY'|]. split; [exact CFG'|].
      split; [exact IB1|]. split; [rewrite KC; exact IB2|]. split; [rewrite KP; exact IB3|]. split; [exact ERR'|].
      split; [exact UP'|]. split; [exact UR'|]. split; [exact SYS'|]. split; [exact SB'|].
      split; [exact MI'|]. split; [exact STF'|]. split; [exact AUX'|].
      lazymatch goal with |- _ /\ _ => split; [exact GZB'|] | |- _ => exact GZB' end.
      all: destruct ASTRm as (saK & CK & AOKK).
      all: exists saK; split; [| exact AOKK].
      all: eapply rw_cells_transport; [exact CK| exact MU| exact WM|].
      all: replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity).
      all: unfold SU_SC_ASTR.
      all: clear - HV HSP ED ECAP CE AL ALO SPLO SPHI.
      all: djW. }
    assert (PRA : presSU F (winVSU F) m m').
    { intros a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
      unfold pclientSU, winVSU, plib_wSU, PLIB_W_LO, PLIB_W_HI, GLOBALS_TOP, PRELRO_LO in HC.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[HC NU]]].
      - clear - H1 H2 ED ECAP CE AL ALO SPLO SPHI. djW.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        clear - Hr R1 R4 R5 ED ECAP CE AL ALO SPLO SPHI. djW.
      - assert (NW : ~ (AddrUS.d_fa_n <= a < AddrUS.d_environ)) by (intro X; apply NU; left; exact X).
        clear - HC NW ED ECAP CE AL ALO SPLO SPHI. djW. }
     
    unfold stageP_postSU. cbv beta iota.
    rewrite LENn.
    exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m', vf.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact MC'|]. split; [exact EHVf|]. split; [exact EARf|].
    split; [exact SK|]. split; [exact MF|]. split; [exact DI'|].
    split; [rewrite <- LENn; clear - SL; lia|]. split; [exact FBI|].
    split. { rewrite SBY. pose proof (proj1 (proj1 (rw_cells_app psegsUS m' D [_] _) DC')) as X.
             pose proof (rw_cells_bytes_at _ _ _ _ X) as Y. cbn [cells_bytes cbytes] in Y. rewrite app_nil_r in Y. exact Y. }
    split; [exact MU|]. split; [exact WM| exact PRA].
  Qed.
End StageIoSiteSU.
