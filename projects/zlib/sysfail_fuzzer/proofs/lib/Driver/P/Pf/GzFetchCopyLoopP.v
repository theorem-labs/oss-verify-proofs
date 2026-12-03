(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP GzLoadWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Nodes Decode FP InitMem Frame CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzErrNullP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts GzReadRunPf StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require StrErrorStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzFetchWalkP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation PS := DPSImg.psegsS.
#[local] Abbreviation SB := AddrPS.d_fabsent.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz := (Z_to_bv 64).

Section GfCopyLoop.
  

  Variables (p lo spk : Z) (gp tp : word) (fd oa len ea : Z) (s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
            (fc : bv 32).
   
  Variables (m0 : mem) (D0 : list byte).
  #[local] Abbreviation PT := (TrampSysStmt.PLAN_TAB SB).
  #[local] Abbreviation SE := (TrampSysStmt.SYS_END SB).

   
  Definition gf_copy_W : list (Z * Z) := [(spk - 48, spk); (PT, SE); (oa, oa + len); (ea, ea + 4); (p, p + 4)].

   
  Definition gf_copy_I (acc : list Z) (s : SysState.sysS) (e : Z) (ms : machine_state) : Prop :=
    exists (ra' t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m1 : mem),
      ms = MS (mkR ra' (wz spk) gp tp t0 t1 t2 (wz p) (wz ea) a0 (wz (Z.of_nat (length acc))) a2 a3 a4 a5 a6 a7
                   (wz oa) (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz (AddrPS.f_gz_fetch + 208)) fc None m1 (seg_rom PS)
      /\ Frame.munch gf_copy_W m0 m1 /\ Frame.wmono PS m0 m1 /\ mem_inv PS m1 /\ stk PS m1 lo spk
      /\ TrampSysStmt.sys_cells PS SB m1 s /\ rw_cells PS m1 ea [C4 (wz e)]
      /\ rw_cells PS m1 p [C4 (wz (Z.of_nat (length acc)))]
      /\ rw_cells PS m1 oa [CB (length acc) (zbytes acc)]
      /\ rw_cells PS m1 (oa + Z.of_nat (length acc))
           [CB (Z.to_nat (len - Z.of_nat (length acc))) (skipn (length acc) D0)]
      /\ 0 <= e < 2 ^ 31 /\ Z.of_nat (length acc) <= len /\ Forall (fun b => 0 <= b < 256) acc.

   
  Definition gf_copy_E (r : Z) (acc : list Z) (s : SysState.sysS) (e : Z) (ms : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m1 : mem) (g0 : Z),
      ms = MS (mkR (wz (AddrPS.f_gz_fetch + 244)) (wz spk) gp tp t0 t1 t2 (wz p) (wz ea) (wz r) a1 a2 a3 a4 a5 a6 a7
                   (wz oa) (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz (AddrPS.f_gz_fetch + 244)) fc None m1 (seg_rom PS)
      /\ (r <= 0 -> g0 = Z.of_nat (length acc)) /\ (0 < r -> g0 + r = Z.of_nat (length acc) /\ len <= g0 + r)
      /\ 0 <= g0
      /\ Frame.munch gf_copy_W m0 m1 /\ Frame.wmono PS m0 m1 /\ mem_inv PS m1 /\ stk PS m1 lo spk
      /\ TrampSysStmt.sys_cells PS SB m1 s /\ rw_cells PS m1 ea [C4 (wz e)]
      /\ rw_cells PS m1 p [C4 (wz g0)]
      /\ rw_cells PS m1 oa [CB (length acc) (zbytes acc)]
      /\ rw_cells PS m1 (oa + Z.of_nat (length acc))
           [CB (Z.to_nat (len - Z.of_nat (length acc))) (skipn (length acc) D0)]
      /\ (r < 0 -> r = -1 /\ 0 < e < 4096) /\ (0 <= r -> 0 <= e < 2 ^ 31)
      /\ Z.of_nat (length acc) <= len /\ Forall (fun b => 0 <= b < 256) acc.

   
  Definition gf_copy_turn_stmt : Prop :=
    forall (acc : list Z) (s : SysState.sysS) (e : Z) (ms : machine_state),
      gf_copy_I acc s e ms -> SysState.sys_wf s -> Z.of_nat (length acc) < len ->
      let '(r, e', bs, s') :=
        SysState.sys_read s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false in
      evt PS (fun ms' => if r <=? 0 then gf_copy_E r acc s' e' ms'
                         else if Z.of_nat (length acc) + r <? len then gf_copy_I (acc ++ bs) s' e' ms'
                         else gf_copy_E r (acc ++ bs) s' e' ms') ms.

   
  Definition gf_copy_loop_stmt : Prop :=
    forall (s : SysState.sysS) (e : Z) (ms : machine_state),
      gf_copy_I [] s e ms -> SysState.sys_wf s ->
      evt PS (fun ms' => let '(r, acc', s', e') := GzLoadKitP.load_run (S (Z.to_nat len)) fd len [] s e in
                         gf_copy_E r acc' s' e' ms') ms.

  Lemma gf_copy_loop : 0 < len -> gf_copy_turn_stmt -> gf_copy_loop_stmt.
  Proof using Type.
    intros HL T s e ms HI Hwf.
    eapply (GzLoadKitP.load_loop_evt PS fd len gf_copy_I gf_copy_E).
    - exact T.
    - exact HI.
    - exact Hwf.
    - cbn [length Z.of_nat]. exact HL.
  Qed.

   
   
  Hypothesis TSR : TrampSysStmt.tramp_sys_read_stmt PS SB AddrPS.f_tramp_sys_read.
   
  #[local] Abbreviation K_READ_NEG := GzLoadWalkKitP.pf_sys_read_neg.
  #[local] Abbreviation K_READ_NONNEG := GzLoadWalkKitP.pf_sys_read_nonneg.
  #[local] Abbreviation K_READ_NOPOS := GzLoadWalkKitP.pf_sys_read_nopos.
  #[local] Abbreviation K_CB2 := GzLoadWalkKitP.pf_cb2.
  #[local] Abbreviation K_ACC_GROW := GzLoadWalkKitP.pf_acc_grow.

   
  Hypothesis HEA : errno_addr tp = ea.
  Hypothesis HFDC : rw_cells PS m0 (p + 28) [C4 (wz fd)].
  Hypothesis HP : 0 < p /\ p + 248 <= lo.
  Hypothesis HSP : lo <= spk - 48 /\ spk < 2 ^ 63.
  Hypothesis HLEN : 0 < len < 2 ^ 30.
  Hypothesis HOA : 0 < oa /\ oa + len <= lo.
  Hypothesis HFD : - 2 ^ 31 <= fd < 2 ^ 31.
  Hypothesis HTP : 164 <= bv_unsigned tp /\ 0 <= ea /\ ea + 4 <= lo.
  Hypothesis HSYF : SE <= spk - 48 \/ spk <= PT.
  Hypothesis HESY : SE <= ea \/ ea + 4 <= PT.
  Hypothesis HISY : oa + len <= PT \/ SE <= oa.
  Hypothesis HIE : oa + len <= ea \/ ea + 4 <= oa.
  Hypothesis HPO : oa + len <= p \/ p + 248 <= oa.
  Hypothesis HPE : ea + 4 <= p \/ p + 248 <= ea.
  Hypothesis HPS : p + 248 <= PT \/ SE <= p.

  Lemma gf_copy_turn : gf_copy_turn_stmt.
  Proof using All.
    intros acc s e ms HI Hwf Hlt.
    destruct HI as (ra' & t0 & t1 & t2 & a0 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & Ems & MU & WM
                    & MI & STK & SC & ER & CNT & ACC & FREE & Erng & Hle & Hby).
    subst ms.
    pose proof STK as (LO0 & _ & _).
    set (got := Z.of_nat (length acc)) in *.
    assert (G0 : 0 <= got) by (unfold got; lia).
    assert (Emin : Z.min (len - got) GzReadM.GZ_LOAD_MAX = len - got) by (unfold GzReadM.GZ_LOAD_MAX; lia).
    rewrite Emin.
    destruct (SysState.sys_read s e fd (len - got) false) as [[[r e'] bs] s'] eqn:ER'.
    cbv beta iota.
    pose proof (GzReadFacts.sys_read_len s e fd (len - got) false ltac:(lia)) as HLB.
    rewrite ER' in HLB. cbn [fst snd] in HLB.
    pose proof (GzReadFacts.sys_read_ret_len s e fd (len - got) false Hwf) as HRL.
    rewrite ER' in HRL. cbv beta iota in HRL.
    pose proof (K_READ_NEG s e fd (len - got) false r e' bs s' ltac:(lia) ER') as HNEG.
    pose proof (K_READ_NONNEG s e fd (len - got) false r e' bs s' ER') as HNN.
    pose proof (K_READ_NOPOS s e fd (len - got) false r e' bs s' ltac:(lia) ER') as HNP.
    pose proof (GzReadRunPf.sys_read_bytes s e fd (len - got) false Hwf) as HBY.
    rewrite ER' in HBY. cbn [fst snd] in HBY.
    assert (FD1 : rw_cells PS m1 (p + 28) [C4 (wz fd)]).
    { apply (rw_cells_transport PS gf_copy_W m0 m1 (p + 28) _ HFDC MU WM). unfold gf_copy_W.
      cbn [Frame.disjoint_from cells_size csize]. repeat split; clear - HP HSP HPS HPO HPE; lia. }
    assert (BND : 0 < p /\ p + 248 <= 2 ^ 64 /\ 0 <= oa /\ oa + len <= 2 ^ 64 /\ 0 <= got < len /\ len < 2 ^ 30
                  /\ 0 <= spk < 2 ^ 64 /\ 0 <= oa + got < 2 ^ 64 /\ oa + got <> 0 /\ 0 < len - got < 2 ^ 30
                  /\ lo <= spk - 48)
      by (clear - HP HSP HOA HLEN G0 Hlt LO0; lia).
    destruct BND as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
     
    eapply evt_cut.
    { eapply gf_copy_read_call with (P := eq _) (p := p) (fd := fd) (oa := oa) (len := len) (got := got);
        [reflexivity| reflexivity| reflexivity| reflexivity| exact B1| exact B2| exact HFD| exact B3| exact B4|
         exact B5| exact B6| exact FD1| reflexivity]. }
    intros ms1 <-.
     
    assert (U1 : bv_unsigned (wz spk) = spk) by (apply unsigned_lit; exact B7).
    assert (U2 : bv_unsigned (wz e) = e) by (apply unsigned_lit; clear - Erng; lia).
    assert (U3 : bv_unsigned (wz (oa + got)) = oa + got) by (apply unsigned_lit; exact B8).
    assert (RDL : TrampSysStmt.read_dst_len (len - got) = len - got).
    { clear - B10. unfold TrampSysStmt.read_dst_len, SysState.zmin, SysState.SSIZE_MAX, SysState.MAX_RW_COUNT.
      rewrite Z.gtb_ltb. destruct (Z.ltb_spec (2 ^ 63 - 1) (len - got)); [lia|].
      destruct (Z.ltb_spec (len - got) 2147479552); lia. }
    rewrite <- HEA in ER.
    pose proof (TSR (wz (AddrPS.f_gz_fetch + 244)) (wz spk) gp tp t0 t1 t2 (wz p) (wz ea) (wz fd)
                  (wz (oa + got)) (wz (len - got)) a3 a4 a5 a6 a7 (wz oa) (wz len)
                  s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 s (wz e) fd (len - got)
                  (skipn (length acc) D0) lo SC ER) as HT.
    rewrite U1, U2, U3, RDL, HEA in HT.
    assert (AP1 : ea + 4 <= spk - TrampSysStmt.READ_DEPTH \/ spk <= ea)
      by (unfold TrampSysStmt.READ_DEPTH; clear - HTP HSP; lia).
    assert (AP2 : (oa + got + (len - got) <= PT \/ SE <= oa + got)
                  /\ (oa + got + (len - got) <= spk - TrampSysStmt.READ_DEPTH \/ spk <= oa + got)
                  /\ (oa + got + (len - got) <= ea \/ ea + 4 <= oa + got))
      by (unfold TrampSysStmt.READ_DEPTH; clear - HISY HOA HSP HIE B5; lia).
    specialize (HT STK B11 eq_refl HFD eq_refl ltac:(clear - B10; lia) (fun _ => FREE) MI AP1 HSYF HESY
                  (fun _ => AP2) (proj1 HTP)).
    replace (oa + got =? 0) with false in HT by (symmetry; apply Z.eqb_neq; exact B9).
    rewrite ER' in HT.
    eapply evt_cut; [exact HT|]. clear HT.
    intros ms2 (t0'' & t1'' & t2'' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3'' & t4'' & t5'' & t6'' & m2 & Ems2 & MU2
                & WM2 & MI2 & STK2 & SC2 & ER2 & DST).
    subst ms2.
    replace (ret_pc (wz (AddrPS.f_gz_fetch + 244))) with (wz (AddrPS.f_gz_fetch + 244))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    specialize (DST B9). rewrite U1 in STK2. rewrite HEA in ER2. rewrite U1, HEA in MU2.
    unfold TrampSysStmt.READ_DEPTH in MU2.
     
    assert (MUW : Frame.munch gf_copy_W m0 m2).
    { apply (Frame.munch_trans gf_copy_W m0 m1 m2 MU). eapply Frame.munch_weaken; [| exact MU2].
      intros x Hx. unfold gf_copy_W in Hx. destruct Hx as (H1 & H2 & H3 & H4 & _).
      clear - H1 H2 H3 H4 G0. repeat split; lia. }
    assert (WMW : Frame.wmono PS m0 m2) by exact (Frame.wmono_trans PS m0 m1 m2 WM WM2).
    assert (ACC2 : rw_cells PS m2 oa [CB (length acc) (zbytes acc)]).
    { apply (rw_cells_transport PS _ m1 m2 _ _ ACC MU2 WM2). cbn [Frame.disjoint_from cells_size csize].
      rewrite Nat.add_0_r. fold got. repeat split; clear - HOA HSP HISY HIE B5; lia. }
    assert (CNT2 : rw_cells PS m2 p [C4 (wz got)]).
    { apply (rw_cells_transport PS _ m1 m2 _ _ CNT MU2 WM2). cbn [Frame.disjoint_from cells_size csize].
      repeat split; clear - HP HSP HPS HPO HPE B5; lia. }
    destruct (Z.leb_spec r 0) as [Hr0|Hr0].
    -  
      cbv beta iota. apply evt_done.
      rewrite (HNP Hr0) in DST. cbn [length map] in DST.
      exists t0'', t1'', t2'', b1, b2, b3, b4, b5, b6, b7, t3'', t4'', t5'', t6'', m2, got.
      split; [reflexivity|].
      split; [intros _; reflexivity|]. split; [clear - Hr0; lia|]. split; [exact G0|].
      split; [exact MUW|]. split; [exact WMW|]. split; [exact MI2|]. split; [exact STK2|].
      split; [exact SC2|]. split; [exact ER2|]. split; [exact CNT2|]. split; [exact ACC2|].
      split.
      { fold got. pose proof (K_CB2 PS m2 (oa + got) _ _ _ _ DST) as D2. cbn [app] in D2.
        replace (Z.to_nat (len - got)) with (0 + (Z.to_nat (len - got) - 0))%nat by (clear; lia). cbn [skipn] in D2.
        exact D2. }
      split; [exact HNEG|]. split; [intros H0; rewrite (HNN H0); exact Erng|]. split; [clear - B5; lia|]. exact Hby.
    -  
      pose proof (HRL Hr0) as Lbs.
      assert (Ee : e' = e) by (apply HNN; clear - Hr0; lia). subst e'.
      destruct (K_ACC_GROW PS m2 oa acc bs (Z.to_nat (len - got)) (skipn (length acc) D0) ACC2 DST) as [ACC3 FREE3].
      assert (LEN3 : Z.of_nat (length (acc ++ bs)) = got + r) by (rewrite length_app; unfold got; clear - Lbs; lia).
      assert (FREE4 : rw_cells PS m2 (oa + Z.of_nat (length (acc ++ bs)))
                        [CB (Z.to_nat (len - Z.of_nat (length (acc ++ bs)))) (skipn (length (acc ++ bs)) D0)]).
      { match goal with |- rw_cells _ _ _ ?cs' =>
          match type of FREE3 with rw_cells _ _ _ ?cs => replace cs' with cs; [exact FREE3|] end end.
        rewrite skipn_skipn, length_app. f_equal. f_equal; [unfold got; clear; lia| f_equal; clear; lia]. }
      assert (BY3 : Forall (fun b => 0 <= b < 256) (acc ++ bs)) by (apply Forall_app; split; assumption).
      destruct (Z.ltb_spec (got + r) len) as [Hmore|Hdone].
      +  
        cbv beta iota.
        eapply gf_copy_ret_more with (p := p) (len := len) (got := got) (r := r);
          [reflexivity| reflexivity| reflexivity| exact B1| exact B2| exact G0| exact Hr0| exact Hmore| exact B6|
           exact CNT2| exact MI2| ].
        intros m3 MU3 WM3 MI3 C3.
        pose proof (GzErrNullP.magree1 m2 m3 _ _ MU3 WM3) as AG3.
        exists (wz (AddrPS.f_gz_fetch + 244)), t0'', t1'', t2'', (wz r), b2, b3, b4, b5, b6, b7, t3'', t4'', t5'', t6'', m3.
        rewrite LEN3.
        split; [reflexivity|].
        split.
        { apply (Frame.munch_trans gf_copy_W m0 m2 m3 MUW). eapply Frame.munch_weaken; [| exact MU3].
          intros x Hx. unfold gf_copy_W in Hx. destruct Hx as (_ & _ & _ & _ & H5 & _). split; [exact H5| exact I]. }
        split; [exact (Frame.wmono_trans PS m0 m2 m3 WMW WM3)|]. split; [exact MI3|].
        split.
        { apply (Frame.stk_transport PS [(p, p + 4)] m2 m3 lo spk STK2 MU3 WM3). intros x Hx. left.
          cbn [Frame.outside]. split; [clear - Hx HP; lia| exact I]. }
        split.
        { apply (SysCellsP.sys_cells_magree PS SB _ m2 m3 _ AG3); [| exact SC2]. intros a Ha. cbv beta.
          clear - Ha HPS. lia. }
        split.
        { apply (DrvAgree.rw_cells_magree PS _ m2 m3 _ _ AG3 ER2). intros a Ha.
          cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha. cbv beta. clear - Ha HPE. lia. }
        split; [exact C3|].
        split.
        { apply (DrvAgree.rw_cells_magree PS _ m2 m3 _ _ AG3 ACC3). intros a Ha.
          cbn [cells_size csize] in Ha. cbv beta. clear - Ha HPO LEN3 Hmore G0 Hr0. lia. }
        split.
        { rewrite <- LEN3. apply (DrvAgree.rw_cells_magree PS _ m2 m3 _ _ AG3 FREE4). intros a Ha.
          cbn [cells_size csize] in Ha. cbv beta. clear - Ha HPO LEN3 Hmore G0 Hr0. lia. }
        split; [exact Erng|]. split; [clear - Hmore; lia | exact BY3].
      +  
        cbv beta iota. apply evt_done.
        exists t0'', t1'', t2'', b1, b2, b3, b4, b5, b6, b7, t3'', t4'', t5'', t6'', m2, got.
        split; [reflexivity|].
        split; [intros X; clear - X Hr0; lia|]. split; [intros _; rewrite LEN3; clear - Hdone; lia|]. split; [exact G0|].
        split; [exact MUW|]. split; [exact WMW|]. split; [exact MI2|]. split; [exact STK2|].
        split; [exact SC2|]. split; [exact ER2|]. split; [exact CNT2|]. split; [exact ACC3|]. split; [exact FREE4|].
        split; [intros X; clear - X Hr0; lia|]. split; [intros _; exact Erng|].
        split; [rewrite LEN3; clear - HLB Lbs B5; lia | exact BY3].
  Qed.

   
   
  Definition gf_copy_WX : list (Z * Z) :=
    [(spk - 48, spk); (PT, SE); (oa, oa + len); (ea, ea + 4); (p, p + 4); (p + 76, p + 80); (p + 88, p + 92)].
   
  Definition gf_copy_mem (acc : list Z) (s : SysState.sysS) (e : Z) (m1 : mem) : Prop :=
    Frame.munch gf_copy_WX m0 m1 /\ Frame.wmono PS m0 m1 /\ stk PS m1 lo spk
    /\ TrampSysStmt.sys_cells PS SB m1 s /\ rw_cells PS m1 ea [C4 (wz e)]
    /\ rw_cells PS m1 oa [CB (length acc) (zbytes acc)]
    /\ rw_cells PS m1 (oa + Z.of_nat (length acc))
         [CB (Z.to_nat (len - Z.of_nat (length acc))) (skipn (length acc) D0)].
  

  Definition gf_copy_X (agv efv : option Z) (rv : Z) (acc : list Z) (s : SysState.sysS) (e : Z) (ms : machine_state)
      : Prop :=
    exists (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m1 : mem),
      ms = MS (mkR ra' (wz spk) gp tp t0 t1 t2 (wz p) (wz rv) a0 a1 a2 a3 a4 a5 a6 a7
                   (wz oa) (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz (AddrPS.f_gz_fetch + 388)) fc None m1 (seg_rom PS)
      /\ gf_copy_mem acc s e m1 /\ mem_inv PS m1
      /\ rw_cells PS m1 p [C4 (wz (Z.of_nat (length acc)))]
      /\ match agv with
         | Some v => rw_cells PS m1 (p + 76) [C4 (wz v)]
         | None => forall x : word, p + 76 <= bv_unsigned x < p + 80 -> m1 x = m0 x
         end
      /\ match efv with
         | Some v => rw_cells PS m1 (p + 88) [C4 (wz v)]
         | None => forall x : word, p + 88 <= bv_unsigned x < p + 92 -> m1 x = m0 x
         end
      /\ Z.of_nat (length acc) <= len /\ Forall (fun b => 0 <= b < 256) acc.

   
  Variables agw efw : word.
  Hypothesis HAGC : rw_cells PS m0 (p + 76) [C4 agw].
  Hypothesis HEFC : rw_cells PS m0 (p + 88) [C4 efw].

  Lemma gf_copy_W_out : forall (m1 : mem) (x : word),
    Frame.munch gf_copy_W m0 m1 -> p + 4 <= bv_unsigned x < p + 248 -> m1 x = m0 x.
  Proof using HP HSP HPS HPO HPE.
    intros m1 x MU Ha. apply MU. unfold gf_copy_W.
    repeat split; [clear - Ha HP HSP; lia| clear - Ha HPS; lia| clear - Ha HPO; lia| clear - Ha HPE; lia|
                   clear - Ha; lia].
  Qed.

  Lemma gf_copy_mem_of_W : forall (acc : list Z) (s : SysState.sysS) (e : Z) (m1 : mem),
    Frame.munch gf_copy_W m0 m1 -> Frame.wmono PS m0 m1 -> stk PS m1 lo spk ->
    TrampSysStmt.sys_cells PS SB m1 s -> rw_cells PS m1 ea [C4 (wz e)] ->
    rw_cells PS m1 oa [CB (length acc) (zbytes acc)] ->
    rw_cells PS m1 (oa + Z.of_nat (length acc))
      [CB (Z.to_nat (len - Z.of_nat (length acc))) (skipn (length acc) D0)] ->
    gf_copy_mem acc s e m1.
  Proof using Type.
    intros acc s e m1 MU WM STK SC ER ACC FREE.
    split; [| exact (conj WM (conj STK (conj SC (conj ER (conj ACC FREE)))))].
    eapply Frame.munch_weaken; [| exact MU].
    intros x Hx. unfold gf_copy_WX in Hx. destruct Hx as (H1 & H2 & H3 & H4 & H5 & _).
    unfold gf_copy_W. cbn [Frame.outside]. exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 I))))).
  Qed.

   
  Lemma gf_copy_mem_store : forall (acc : list Z) (s : SysState.sysS) (e : Z) (m1 m2 : mem) (l h : Z),
    gf_copy_mem acc s e m1 -> Z.of_nat (length acc) <= len ->
    (l = p /\ h = p + 4) \/ (l = p + 76 /\ h = p + 80) \/ (l = p + 88 /\ h = p + 92) ->
    Frame.munch [(l, h)] m1 m2 -> Frame.wmono PS m1 m2 ->
    gf_copy_mem acc s e m2.
  Proof using HP HPS HPO HPE.
    intros acc s e m1 m2 l h (MU & WM & STK & SC & ER & ACC & FREE) HLE HLH MU2 WM2.
    pose proof (GzErrNullP.magree1 m1 m2 l h MU2 WM2) as AG.
    assert (LH : p <= l /\ h <= p + 248) by (clear - HLH; lia).
    split.
    { apply (Frame.munch_trans gf_copy_WX m0 m1 m2 MU). eapply Frame.munch_weaken; [| exact MU2].
      intros x Hx. unfold gf_copy_WX in Hx. destruct Hx as (_ & _ & _ & _ & H5 & H6 & H7 & _).
      cbn [Frame.outside]. split; [| exact I]. clear - H5 H6 H7 HLH. lia. }
    split; [exact (Frame.wmono_trans PS m0 m1 m2 WM WM2)|].
    split.
    { apply (Frame.stk_transport PS [(l, h)] m1 m2 lo spk STK MU2 WM2). intros x Hx. left.
      cbn [Frame.outside]. split; [clear - Hx HP LH; lia| exact I]. }
    split.
    { apply (SysCellsP.sys_cells_magree PS SB _ m1 m2 _ AG); [| exact SC]. intros a Ha. cbv beta.
      clear - Ha HPS LH. lia. }
    split.
    { apply (DrvAgree.rw_cells_magree PS _ m1 m2 _ _ AG ER). intros a Ha.
      cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha. cbv beta. clear - Ha HPE LH. lia. }
    split.
    { apply (DrvAgree.rw_cells_magree PS _ m1 m2 _ _ AG ACC). intros a Ha.
      cbn [cells_size csize] in Ha. cbv beta. clear - Ha HPO LH HLE. lia. }
    apply (DrvAgree.rw_cells_magree PS _ m1 m2 _ _ AG FREE). intros a Ha.
    cbn [cells_size csize] in Ha. cbv beta. clear - Ha HPO LH HLE. lia.
  Qed.

   
  Lemma gf_copy_end_full : forall (r : Z) (acc : list Z) (s : SysState.sysS) (e : Z) (ms : machine_state),
    gf_copy_E r acc s e ms -> 0 < r -> evt PS (gf_copy_X None None 0 acc s e) ms.
  Proof using HP HSP HLEN HPS HPO HPE.
    intros r acc s e ms HE Hr.
    destruct HE as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & g0 & Ems & _ & HG
                    & G0 & MU & WM & MI & STK & SC & ER & CNT & ACC & FREE & _ & _ & Hle & Hby).
    subst ms. destruct (HG Hr) as [EG LG].
    pose proof STK as (LO0 & _ & _).
    assert (B : 0 < p /\ p + 248 <= 2 ^ 64 /\ g0 + r < 2 ^ 31 /\ 0 <= len < 2 ^ 30)
      by (clear - HP HSP HLEN LO0 EG Hle; lia).
    destruct B as (B1 & B2 & B3 & B4).
    eapply gf_copy_ret_full with (p := p) (len := len) (got := g0) (r := r);
      [reflexivity| reflexivity| reflexivity| exact B1| exact B2| exact G0| exact Hr| exact LG| exact B3| exact B4|
       exact CNT| exact MI| ].
    intros m2 MU2 WM2 MI2 C2. rewrite EG in C2.
    exists (wz (AddrPS.f_gz_fetch + 244)), t0, t1, t2, (wz r), (wz (g0 + r)), a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m2.
    split; [reflexivity|].
    split.
    { apply (gf_copy_mem_store acc s e m1 m2 p (p + 4) (gf_copy_mem_of_W acc s e m1 MU WM STK SC ER ACC FREE) Hle
               (or_introl (conj eq_refl eq_refl)) MU2 WM2). }
    split; [exact MI2|]. split; [exact C2|].
    split.
    { intros x Hx. rewrite (GzErrNullP.munch1w m1 m2 _ _ x MU2) by (clear - Hx; lia).
      apply (gf_copy_W_out m1 x MU). clear - Hx. lia. }
    split.
    { intros x Hx. rewrite (GzErrNullP.munch1w m1 m2 _ _ x MU2) by (clear - Hx; lia).
      apply (gf_copy_W_out m1 x MU). clear - Hx. lia. }
    exact (conj Hle Hby).
  Qed.

   
  Lemma gf_copy_end_eof : forall (r : Z) (acc : list Z) (s : SysState.sysS) (e : Z) (ms : machine_state),
    gf_copy_E r acc s e ms -> r = 0 -> evt PS (gf_copy_X None (Some 1) 0 acc s e) ms.
  Proof using HP HSP HPS HPO HPE HEFC.
    intros r acc s e ms HE Hr.
    destruct HE as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & g0 & Ems & HG0 & _
                    & G0 & MU & WM & MI & STK & SC & ER & CNT & ACC & FREE & _ & _ & Hle & Hby).
    subst ms. rewrite (HG0 ltac:(clear - Hr; lia)) in CNT.
    pose proof STK as (LO0 & _ & _).
    assert (B : 0 < p /\ p + 248 <= 2 ^ 64) by (clear - HP HSP LO0; lia).
    destruct B as (B1 & B2).
    assert (EF1 : rw_cells PS m1 (p + 88) [C4 efw]).
    { apply (rw_cells_transport PS gf_copy_W m0 m1 (p + 88) _ HEFC MU WM). unfold gf_copy_W.
      cbn [Frame.disjoint_from cells_size csize]. repeat split; clear - HP HSP HPS HPO HPE; lia. }
    eapply gf_copy_ret_eof with (p := p) (r := r);
      [reflexivity| reflexivity| exact B1| exact B2| exact Hr| exact EF1| exact MI| ].
    intros a1' m2 MU2 WM2 MI2 C2.
    pose proof (GzErrNullP.magree1 m1 m2 _ _ MU2 WM2) as AG.
    exists (wz (AddrPS.f_gz_fetch + 244)), t0, t1, t2, (wz 1), a1', a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m2.
    split; [reflexivity|].
    split.
    { apply (gf_copy_mem_store acc s e m1 m2 (p + 88) (p + 92) (gf_copy_mem_of_W acc s e m1 MU WM STK SC ER ACC FREE)
               Hle (or_intror (or_intror (conj eq_refl eq_refl))) MU2 WM2). }
    split; [exact MI2|].
    split.
    { apply (DrvAgree.rw_cells_magree PS _ m1 m2 _ _ AG CNT). intros a Ha.
      cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha. cbv beta. clear - Ha. lia. }
    split.
    { intros x Hx. rewrite (GzErrNullP.munch1w m1 m2 _ _ x MU2) by (clear - Hx; lia).
      apply (gf_copy_W_out m1 x MU). clear - Hx. lia. }
    split; [exact C2|].
    exact (conj Hle Hby).
  Qed.

   
  Lemma gf_copy_end_again : forall (r : Z) (acc : list Z) (s : SysState.sysS) (e : Z) (ms : machine_state),
    gf_copy_E r acc s e ms -> r < 0 -> e = 11 -> acc <> [] -> evt PS (gf_copy_X (Some 1) None 0 acc s e) ms.
  Proof using HP HSP HLEN HTP HPS HPO HPE HAGC.
    intros r acc s e ms HE Hr He Hacc.
    destruct HE as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & g0 & Ems & HG0 & _
                    & G0 & MU & WM & MI & STK & SC & ER & CNT & ACC & FREE & HNEG & _ & Hle & Hby).
    subst ms. pose proof (HG0 ltac:(clear - Hr; lia)) as EG. destruct (HNEG Hr) as [R1 _].
    pose proof STK as (LO0 & _ & _).
    assert (GP : 0 < Z.of_nat (length acc)) by (destruct acc; [exfalso; exact (Hacc eq_refl)| cbn [length]; lia]).
    assert (B : 0 < p /\ p + 248 <= 2 ^ 64 /\ 0 <= ea /\ ea + 4 <= 2 ^ 64 /\ 0 < g0 < 2 ^ 31 /\ - 2 ^ 31 <= r < 0)
      by (clear - HP HSP HLEN HTP LO0 EG GP Hle R1; lia).
    destruct B as (B1 & B2 & B3 & B4 & B5 & B6).
    assert (AG1 : rw_cells PS m1 (p + 76) [C4 agw]).
    { apply (rw_cells_transport PS gf_copy_W m0 m1 (p + 76) _ HAGC MU WM). unfold gf_copy_W.
      cbn [Frame.disjoint_from cells_size csize]. repeat split; clear - HP HSP HPS HPO HPE; lia. }
    eapply evt_cut.
    { eapply gf_copy_ret_err with (r := r)
        (P := fun ms => exists a1' : word,
                ms = MS (mkR (wz (AddrPS.f_gz_fetch + 244)) (wz spk) gp tp t0 t1 t2 (wz p) (wz ea) (wz r) a1' a2 a3 a4 a5
                             a6 a7 (wz oa) (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz (AddrPS.f_gz_fetch + 332)) fc None m1 (seg_rom PS));
        [reflexivity| exact B6| ].
      intros a1'. exists a1'. reflexivity. }
    intros ms1 (a1' & ->).
    eapply gf_copy_err_again_ret with (p := p) (ea := ea) (e := e) (got := g0);
      [reflexivity| reflexivity| exact B1| exact B2| exact B3| exact B4| exact HPE| exact He| exact B5| exact ER|
       exact CNT| exact AG1| exact MI| ].
    intros m2 MU2 WM2 MI2 C2.
    pose proof (GzErrNullP.magree1 m1 m2 _ _ MU2 WM2) as AG.
    exists (wz (AddrPS.f_gz_fetch + 244)), t0, t1, t2, (wz g0), (wz 1), a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m2.
    split; [reflexivity|].
    split.
    { apply (gf_copy_mem_store acc s e m1 m2 (p + 76) (p + 80) (gf_copy_mem_of_W acc s e m1 MU WM STK SC ER ACC FREE)
               Hle (or_intror (or_introl (conj eq_refl eq_refl))) MU2 WM2). }
    split; [exact MI2|].
    split.
    { rewrite <- EG. apply (DrvAgree.rw_cells_magree PS _ m1 m2 _ _ AG CNT). intros a Ha.
      cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha. cbv beta. clear - Ha. lia. }
    split; [exact C2|].
    split.
    { intros x Hx. rewrite (GzErrNullP.munch1w m1 m2 _ _ x MU2) by (clear - Hx; lia).
      apply (gf_copy_W_out m1 x MU). clear - Hx. lia. }
    exact (conj Hle Hby).
  Qed.

   
   
  Definition gf_copy_S (agv : option Z) (acc : list Z) (s : SysState.sysS) (e : Z) (ms : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m1 : mem),
      ms = MS (mkR (wz (AddrPS.f_gz_fetch + 368)) (wz spk) gp tp t0 t1 t2 (wz p) (wz ea) (wz e) a1 a2 a3 a4 a5 a6 a7
                   (wz oa) (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz AddrPS.f_strerror) fc None m1 (seg_rom PS)
      /\ - 2 ^ 31 <= e < 2 ^ 31
      /\ gf_copy_mem acc s e m1 /\ mem_inv PS m1
      /\ rw_cells PS m1 p [C4 (wz (Z.of_nat (length acc)))]
      /\ match agv with
         | Some v => rw_cells PS m1 (p + 76) [C4 (wz v)]
         | None => forall x : word, p + 76 <= bv_unsigned x < p + 80 -> m1 x = m0 x
         end
      /\ (forall x : word, p + 88 <= bv_unsigned x < p + 92 -> m1 x = m0 x)
      /\ Z.of_nat (length acc) <= len /\ Forall (fun b => 0 <= b < 256) acc.

   
  Lemma gf_copy_end_s_other : forall (r : Z) (acc : list Z) (s : SysState.sysS) (e : Z) (ms : machine_state),
    gf_copy_E r acc s e ms -> r < 0 -> e <> 11 -> evt PS (gf_copy_S None acc s e) ms.
  Proof using HP HSP HTP HPS HPO HPE.
    intros r acc s e ms HE Hr He.
    destruct HE as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & g0 & Ems & HG0 & _
                    & G0 & MU & WM & MI & STK & SC & ER & CNT & ACC & FREE & HNEG & _ & Hle & Hby).
    subst ms. pose proof (HG0 ltac:(clear - Hr; lia)) as EG. destruct (HNEG Hr) as [R1 E1].
    pose proof STK as (LO0 & _ & _).
    assert (B : 0 <= ea /\ ea + 4 <= 2 ^ 64 /\ - 2 ^ 31 <= e < 2 ^ 31 /\ - 2 ^ 31 <= r < 0)
      by (clear - HP HSP HTP LO0 R1 E1; lia).
    destruct B as (B3 & B4 & B5 & B6).
    pose proof (gf_copy_mem_of_W acc s e m1 MU WM STK SC ER ACC FREE) as MEM1.
    eapply evt_cut.
    { eapply gf_copy_ret_err with (r := r)
        (P := fun ms => exists a1' : word,
                ms = MS (mkR (wz (AddrPS.f_gz_fetch + 244)) (wz spk) gp tp t0 t1 t2 (wz p) (wz ea) (wz r) a1' a2 a3 a4 a5
                             a6 a7 (wz oa) (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz (AddrPS.f_gz_fetch + 332)) fc None m1 (seg_rom PS));
        [reflexivity| exact B6| ].
      intros a1'. exists a1'. reflexivity. }
    intros ms1 (a1' & ->).
    eapply gf_copy_err_other with (ea := ea) (e := e);
      [reflexivity| exact B3| exact B4| exact B5| exact He| exact ER| ].
    exists t0, t1, t2, (wz 11), a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m1.
    split; [reflexivity|]. split; [exact B5|]. split; [exact MEM1|]. split; [exact MI|].
    split; [rewrite <- EG; exact CNT|].
    split; [intros x Hx; apply (gf_copy_W_out m1 x MU); clear - Hx; lia|].
    split; [intros x Hx; apply (gf_copy_W_out m1 x MU); clear - Hx; lia|].
    exact (conj Hle Hby).
  Qed.

   
  Lemma gf_copy_end_s_again : forall (r : Z) (acc : list Z) (s : SysState.sysS) (e : Z) (ms : machine_state),
    gf_copy_E r acc s e ms -> r < 0 -> e = 11 -> acc = [] -> evt PS (gf_copy_S (Some 1) acc s e) ms.
  Proof using HP HSP HTP HPS HPO HPE HAGC.
    intros r acc s e ms HE Hr He Hacc.
    destruct HE as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & g0 & Ems & HG0 & _
                    & G0 & MU & WM & MI & STK & SC & ER & CNT & ACC & FREE & HNEG & _ & Hle & Hby).
    subst ms. pose proof (HG0 ltac:(clear - Hr; lia)) as EG. destruct (HNEG Hr) as [R1 E1].
    pose proof STK as (LO0 & _ & _).
    assert (B : 0 < p /\ p + 248 <= 2 ^ 64 /\ 0 <= ea /\ ea + 4 <= 2 ^ 64 /\ - 2 ^ 31 <= e < 2 ^ 31
                /\ - 2 ^ 31 <= r < 0)
      by (clear - HP HSP HTP LO0 R1 E1; lia).
    destruct B as (B1 & B2 & B3 & B4 & B5 & B6).
    assert (G00 : g0 = 0) by (rewrite EG, Hacc; reflexivity).
    pose proof (gf_copy_mem_of_W acc s e m1 MU WM STK SC ER ACC FREE) as MEM1.
    assert (AG1 : rw_cells PS m1 (p + 76) [C4 agw]).
    { apply (rw_cells_transport PS gf_copy_W m0 m1 (p + 76) _ HAGC MU WM). unfold gf_copy_W.
      cbn [Frame.disjoint_from cells_size csize]. repeat split; clear - HP HSP HPS HPO HPE; lia. }
    eapply evt_cut.
    { eapply gf_copy_ret_err with (r := r)
        (P := fun ms => exists a1' : word,
                ms = MS (mkR (wz (AddrPS.f_gz_fetch + 244)) (wz spk) gp tp t0 t1 t2 (wz p) (wz ea) (wz r) a1' a2 a3 a4 a5
                             a6 a7 (wz oa) (wz len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz (AddrPS.f_gz_fetch + 332)) fc None m1 (seg_rom PS));
        [reflexivity| exact B6| ].
      intros a1'. exists a1'. reflexivity. }
    intros ms1 (a1' & ->).
    eapply gf_copy_err_again_err with (p := p) (ea := ea) (e := e) (got := g0);
      [reflexivity| reflexivity| exact B1| exact B2| exact B3| exact B4| exact HPE| exact He| exact G00| exact ER|
       exact CNT| exact AG1| exact MI| ].
    intros m2 MU2 WM2 MI2 C2.
    pose proof (gf_copy_mem_store acc s e m1 m2 (p + 76) (p + 80) MEM1 Hle
                  (or_intror (or_introl (conj eq_refl eq_refl))) MU2 WM2) as MEM2.
    pose proof (GzErrNullP.magree1 m1 m2 _ _ MU2 WM2) as AG.
    exists t0, t1, t2, (wz 1), a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m2.
    split; [reflexivity|]. split; [exact B5|]. split; [exact MEM2|]. split; [exact MI2|].
    split.
    { rewrite <- EG. apply (DrvAgree.rw_cells_magree PS _ m1 m2 _ _ AG CNT). intros a Ha.
      cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha. cbv beta. clear - Ha. lia. }
    split; [exact C2|].
    split.
    { intros x Hx. rewrite (GzErrNullP.munch1w m1 m2 _ _ x MU2) by (clear - Hx; lia).
      apply (gf_copy_W_out m1 x MU). clear - Hx. lia. }
    exact (conj Hle Hby).
  Qed.
End GfCopyLoop.



Section GfCopyHead.
  #[local] Abbreviation K_NIL := GzLoadWalkKitP.pf_rw_cells_nil.
  Variables (p lo spk : Z) (gp tp : word) (fd oa size ea : Z) (s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
            (fc : bv 32).
   
  Variables (m : mem) (D0 : list byte) (s : SysState.sysS).
  Variables (hv nx ag efw ev : word).
  #[local] Abbreviation PT := (TrampSysStmt.PLAN_TAB SB).
  #[local] Abbreviation SE := (TrampSysStmt.SYS_END SB).
  Hypothesis HEA : errno_addr tp = ea.
  Hypothesis CH : rw_cells PS m p [C4 hv].
  Hypothesis CNX : rw_cells PS m (p + 8) [C8 nx].
  Hypothesis CFD : rw_cells PS m (p + 28) [C4 (wz fd)].
  Hypothesis CSZ : rw_cells PS m (p + 40) [C4 (wz size)].
  Hypothesis COA : rw_cells PS m (p + 56) [C8 (wz oa)].
  Hypothesis CHOW : rw_cells PS m (p + 72) [C4 (wz 1)].
  Hypothesis CAG : rw_cells PS m (p + 76) [C4 ag].
  Hypothesis CEF : rw_cells PS m (p + 88) [C4 efw].
  Hypothesis CER : rw_cells PS m ea [C4 ev].
  Hypothesis CBUF : rw_cells PS m oa [CB (Z.to_nat (2 * size)) D0].
  Hypothesis STK : stk PS m lo spk.
  Hypothesis SC : TrampSysStmt.sys_cells PS SB m s.
  Hypothesis MI : mem_inv PS m.
  Hypothesis HP : 0 < p /\ p + 248 <= lo.
  Hypothesis HSP : lo <= spk - 48 /\ spk < 2 ^ 63.
  Hypothesis HSZ : 0 < size <= 65536.
  Hypothesis HOA : 0 < oa /\ oa + 2 * size <= lo.
  Hypothesis HTP : 164 <= bv_unsigned tp /\ 0 <= ea /\ ea + 4 <= lo.
  Hypothesis HESY : SE <= ea \/ ea + 4 <= PT.
  Hypothesis HIE : oa + 2 * size <= ea \/ ea + 4 <= oa.
  Hypothesis HPO : oa + 2 * size <= p \/ p + 248 <= oa.
  Hypothesis HPE : ea + 4 <= p \/ p + 248 <= ea.
  Hypothesis HPS : p + 248 <= PT \/ SE <= p.

  Lemma gf_copy_head : forall (xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 s3 t3 t4 t5 t6 : word),
    evt PS (fun ms' => exists m0 : mem,
              Frame.munch [(p, p + 4); (p + 8, p + 16); (p + 76, p + 80); (ea, ea + 4)] m m0 /\ Frame.wmono PS m m0
              /\ rw_cells PS m0 (p + 8) [C8 (wz oa)] /\ rw_cells PS m0 (p + 76) [C4 (wz 0)]
              /\ rw_cells PS m0 (p + 28) [C4 (wz fd)] /\ rw_cells PS m0 (p + 88) [C4 efw]
              /\ gf_copy_I p lo spk gp tp oa (2 * size) ea s4 s5 s6 s7 s8 s9 s10 s11 F fc m0 D0 [] s 0 ms')
      (MS (mkR xra (wz spk) gp tp t0 t1 t2 (wz p) xs1 a0 a1 a2 a3 a4 a5 a6 a7 (wz 2) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz (AddrPS.f_gz_fetch + 56)) fc None m (seg_rom PS)).
  Proof using All.
    intros xra t0 t1 t2 xs1 a0 a1 a2 a3 a4 a5 a6 a7 s3 t3 t4 t5 t6.
    pose proof STK as (LO0 & _ & _).
    assert (B : 0 < p /\ p + 248 <= 2 ^ 64 /\ 0 <= size <= 65536 /\ 0 <= oa < 2 ^ 64 /\ 0 <= ea /\ ea + 4 <= 2 ^ 64
                /\ 0 <= oa <= 2 ^ 64)
      by (clear - HP HSP HSZ HOA HTP LO0; lia).
    destruct B as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
    eapply evt_cut.
    { eapply gf_head_copy with (p := p) (how := 1) (size := size) (oa := oa)
        (P := fun ms => exists m2 : mem,
                (Frame.munch [(p + 8, p + 16); (p + 76, p + 80)] m m2 /\ Frame.wmono PS m m2 /\ mem_inv PS m2
                 /\ rw_cells PS m2 (p + 8) [C8 (wz oa)] /\ rw_cells PS m2 (p + 76) [C4 (wz 0)])
                /\ ms = MS (mkR (wz (AddrPS.f_gz_fetch + 192)) (wz spk) gp tp t0 t1 t2 (wz p) xs1 (wz size) (wz 1) a2 a3
                                a4 a5 a6 a7 (wz oa) (wz (2 * size)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (wz AddrPS.f___errno_location) fc None m2 (seg_rom PS));
        [reflexivity| reflexivity| exact B1| exact B2| reflexivity| exact B3| exact B4| exact CNX| exact CSZ| exact COA|
         exact CHOW| exact CAG| exact MI| ].
      intros m2 MU2 WM2 MI2 C8' C76'. exists m2.
      exact (conj (conj MU2 (conj WM2 (conj MI2 (conj C8' C76')))) eq_refl). }
    intros ms0 (m2 & (MU2 & WM2 & MI2 & C8' & C76') & ->).
     
    eapply evt_cut.
    { eapply gf_errno_location with (P := eq _); [exact (proj1 HTP)| reflexivity]. }
    intros ms1 <-.
    replace (ret_pc (wz (AddrPS.f_gz_fetch + 192))) with (wz (AddrPS.f_gz_fetch + 192))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    assert (CH2 : rw_cells PS m2 p [C4 hv]).
    { apply (rw_cells_transport PS _ m m2 _ _ CH MU2 WM2). cbn [Frame.disjoint_from cells_size csize].
      repeat split; clear; lia. }
    assert (CER2 : rw_cells PS m2 ea [C4 ev]).
    { apply (rw_cells_transport PS _ m m2 _ _ CER MU2 WM2). cbn [Frame.disjoint_from cells_size csize].
      repeat split; clear - HPE; lia. }
    eapply gf_copy_errno_ret with (p := p) (ea := ea);
      [reflexivity| rewrite <- HEA; reflexivity| exact B1| exact B2| exact B5| exact B6| exact HPE| exact CER2|
       exact CH2| exact MI2| ].
    intros m3 MU3 WM3 MI3 CE3 CH3.
    exists m3.
    split.
    { apply (Frame.munch_trans _ m m2 m3).
      - eapply Frame.munch_weaken; [| exact MU2]. intros x (H1 & H2 & H3 & H4 & _). exact (conj H2 (conj H3 I)).
      - eapply Frame.munch_weaken; [| exact MU3]. intros x (H1 & H2 & H3 & H4 & _). exact (conj H4 (conj H1 I)). }
    split; [exact (Frame.wmono_trans PS m m2 m3 WM2 WM3)|].
    split.
    { apply (rw_cells_transport PS _ m2 m3 _ _ C8' MU3 WM3). cbn [Frame.disjoint_from cells_size csize].
      repeat split; clear - HPE; lia. }
    split.
    { apply (rw_cells_transport PS _ m2 m3 _ _ C76' MU3 WM3). cbn [Frame.disjoint_from cells_size csize].
      repeat split; clear - HPE; lia. }
    split.
    { apply (rw_cells_transport PS _ m2 m3 _ _ (rw_cells_transport PS _ m m2 _ _ CFD MU2 WM2 ltac:(
               cbn [Frame.disjoint_from cells_size csize]; repeat split; clear; lia)) MU3 WM3).
      cbn [Frame.disjoint_from cells_size csize]. repeat split; clear - HPE; lia. }
    split.
    { apply (rw_cells_transport PS _ m2 m3 _ _ (rw_cells_transport PS _ m m2 _ _ CEF MU2 WM2 ltac:(
               cbn [Frame.disjoint_from cells_size csize]; repeat split; clear; lia)) MU3 WM3).
      cbn [Frame.disjoint_from cells_size csize]. repeat split; clear - HPE; lia. }
    assert (BUF3 : rw_cells PS m3 oa [CB (Z.to_nat (2 * size)) D0]).
    { apply (rw_cells_transport PS _ m2 m3 _ _ (rw_cells_transport PS _ m m2 _ _ CBUF MU2 WM2 ltac:(
               cbn [Frame.disjoint_from cells_size csize]; repeat split; clear - HPO HSZ; lia)) MU3 WM3).
      cbn [Frame.disjoint_from cells_size csize]. repeat split; clear - HPO HIE HSZ; lia. }
    exists (wz (AddrPS.f_gz_fetch + 192)), t0, t1, t2, (wz (bv_unsigned tp + -164)), a2, a3, a4, a5, a6, a7, t3, t4, t5,
      t6, m3.
    split; [reflexivity|].
    split; [exact (Frame.munch_refl _ m3)|]. split; [exact (Frame.wmono_refl PS m3)|]. split; [exact MI3|].
    split.
    { assert (STK2 : stk PS m2 lo spk).
      { apply (Frame.stk_transport PS _ m m2 lo spk STK MU2 WM2). intros x Hx. left.
        repeat split; clear - Hx HP; lia. }
      apply (Frame.stk_transport PS _ m2 m3 lo spk STK2 MU3 WM3).
      intros x Hx. left. repeat split; clear - Hx HP HTP; lia. }
    split.
    { apply (SysCellsP.sys_cells_magree PS SB _ m2 m3 _ (DrvAgree.magree_of_munch PS _ m2 m3 MU3 WM3));
        [intros a Ha; repeat split; clear - Ha HPS HESY; lia|].
      apply (SysCellsP.sys_cells_magree PS SB _ m m2 _ (DrvAgree.magree_of_munch PS _ m m2 MU2 WM2));
        [intros a Ha; repeat split; clear - Ha HPS; lia| exact SC]. }
    split; [exact CE3|]. split; [exact CH3|].
    split; [exact (K_NIL PS m3 oa B7)|].
    split.
    { cbn [length Z.of_nat skipn]. replace (oa + 0) with oa by (clear; lia).
      replace (2 * size - 0) with (2 * size) by (clear; lia). exact BUF3. }
    split; [clear; lia|]. split; [cbn [length Z.of_nat]; clear - HSZ; lia| constructor].
  Qed.
End GfCopyHead.
