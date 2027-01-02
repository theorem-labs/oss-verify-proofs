(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Common.PrintfL Require Import Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A8_zlines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface Pf_iface P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_hnO PA_model P_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require HdNewT dsethdr_siteOS note_siteGS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import LibRepPin_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A08_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15_lib S_A15_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A08_stages.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Section Run8T.
  Context {St : Type}.
  Lemma hd_new_run8T : forall (g : gz_header) (d : DS) (st : St),
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_new g : MD St bptr DslZlibS.zt DslZlibS.zobj Z) d st
    = mret (fst (zt_new_head (d_t d) g), sd_t d (snd (zt_new_head (d_t d) g))) st.
  Proof.
    intros g d st. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_new, DslPrimD.tget, DslPrimD.tput.
    unfold DslPrimD.ret, DslPrimD.modify, bindD, pureD, retD, modifyD, getD, putD, mbind, mret.
    cbn [ITree.ebind ITree.bind fst snd].
    destruct (zt_new_head (d_t d) g) as [id t']. reflexivity.
  Qed.
End Run8T.

Lemma rc_okZ_eq8T : forall r, ZArmsD.rc_okZ r = (if r =? 0 then 0 else 1).
Proof. intros r. unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. reflexivity. Qed.

Lemma mf_sd_t8T : forall k (d d' : DS) t, mf k d d' -> mf k d (sd_t d' t).
Proof. intros k d d' t M. destruct M. constructor; assumption. Qed.

 
Lemma rw_cells_eqmem8T : forall (m m' : mem) A cs,
  rw_cells psegsS m A cs -> (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a)) -> rw_cells psegsS m' A cs.
Proof.
  intros m m' A cs [[Hwf HB] HW0] EQ. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    rewrite (EQ (A + Z.of_nat i)) by lia. reflexivity.
  - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    specialize (W2 i Hi). unfold wview in *. rewrite (EQ (A + i)) by lia. exact W2.
Qed.

 
Lemma o01_hbuf8T : forall {rc : runConstT} (st : PState) (LB : list block) (m : mem) (L : list block) (o : option (list Z)) (bb : block) (p : Z),
  RHEAP st LB m -> (forall b, In b L -> In b LB) -> hbufO m L o bb p ->
  0 <= p < 2^64 /\ (if p =? 0 then 0 else 1) = match o with Some _ => 1 | None => 0 end.
Proof.
  intros rc st LB m L o bb p HP SUB HB. revert HB. unfold hbufO. destruct o as [l|]; intros HB.
  - destruct HB as (Hb & Ep & Sz & _).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ Hb)) as (Q1 & _ & _ & Q4 & _).
    pose proof ATOP_hi as AH.
    assert (PNZ : p <> 0) by (clear - Ep Q1; lia). apply Z.eqb_neq in PNZ. rewrite PNZ.
    split; [clear - Ep Sz Q1 Q4 AH; lia| reflexivity].
  - rewrite HB. split; [lia| reflexivity].
Qed.

Lemma u64lit8T : forall p, 0 <= p < 2^64 -> bv_unsigned (Z_to_bv 64 p) = p.
Proof.
  intros p Hp. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64). apply Z.mod_small. exact Hp.
Qed.

 
Lemma wb_of8T : forall h, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF h = S_A15_walk.wbS h.
Proof. intros h. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_BIAS, S_A15_walk.wbS. reflexivity. Qed.
Lemma wbS_range8T : forall h, -64 <= S_A15_walk.wbS h < 192.
Proof. intros h. unfold S_A15_walk.wbS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound h (2^8) ltac:(lia)). lia. Qed.

 
Lemma arg_u_of8T : forall u, 0 <= u < 2^32 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_u u).
Proof.
  intros u Hu. cbn [Pf_iface.arg_static]. split; [exact Hu|]. rewrite u64lit8T by lia. apply Z.mod_small. exact Hu.
Qed.

 
Definition dheader_line8T (wb xl nm cm hc rw rcz : Z) : list Z :=
  s"def_header wb=" ++ sdecZ wb ++ s" xlen=" ++ udecZ xl ++ s" name=" ++ sdecZ nm ++ s" comm=" ++ sdecZ cm
  ++ s" hcrc=" ++ sdecZ hc ++ s" rw=" ++ sdecZ rw ++ s" rc=" ++ sdecZ rcz ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl.
Lemma dheader_line8T_len : forall wb xl nm cm hc rw rcz, 1 <= zlength (dheader_line8T wb xl nm cm hc rw rcz) <= 239.
Proof.
  intros. unfold dheader_line8T, zlength, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length wb) as L1. pose proof (PA_model.udecZ_length xl) as L2.
  pose proof (PA_model.sdecZ_length nm) as L3. pose proof (PA_model.sdecZ_length cm) as L4.
  pose proof (PA_model.sdecZ_length hc) as L5. pose proof (PA_model.sdecZ_length rw) as L6.
  pose proof (PA_model.sdecZ_length rcz) as L7.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6, L7.
  generalize dependent (sdecZ wb). generalize dependent (udecZ xl). generalize dependent (sdecZ nm).
  generalize dependent (sdecZ cm). generalize dependent (sdecZ hc). generalize dependent (sdecZ rw). generalize dependent (sdecZ rcz).
  intros. repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma dheader_line8T_bytes : forall wb xl nm cm hc rw rcz, Forall (fun ch => 0 <= ch < 256) (dheader_line8T wb xl nm cm hc rw rcz).
Proof.
  intros. unfold dheader_line8T, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma cells_size_map_C8_8T : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.

Lemma rw_cells_nil8T : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

 
Lemma locals_close8T : forall m A (a w b : word) j1 j2 j3,
  rw_cells psegsS m A [C8 a] -> rw_cells psegsS m (A + 8) [CB 56 j1; C8 b; CB 40 j2] ->
  rw_cells psegsS m (A + 112) [C8 w] -> rw_cells psegsS m (A + 120) [CB 112 j3] ->
  exists loc', rw_cells psegsS m A [CB 232 loc'].
Proof.
  intros m A a w b j1 j2 j3 H0 H1 H2 H3.
  assert (H23 : rw_cells psegsS m (A + 112) ([C8 w] ++ [CB 112 j3])).
  { apply (proj2 (rw_cells_app psegsS m (A + 112) [C8 w] [CB 112 j3])). split; [exact H2|].
    cbn [cells_size csize Nat.add]. replace (A + 112 + Z.of_nat 8) with (A + 120) by lia. exact H3. }
  assert (H123 : rw_cells psegsS m (A + 8) ([CB 56 j1; C8 b; CB 40 j2] ++ ([C8 w] ++ [CB 112 j3]))).
  { apply (proj2 (rw_cells_app psegsS m (A + 8) [CB 56 j1; C8 b; CB 40 j2] _)). split; [exact H1|].
    cbn [cells_size csize Nat.add]. replace (A + 8 + Z.of_nat 104) with (A + 112) by lia. exact H23. }
  assert (H0123 : rw_cells psegsS m A ([C8 a] ++ ([CB 56 j1; C8 b; CB 40 j2] ++ ([C8 w] ++ [CB 112 j3])))).
  { apply (proj2 (rw_cells_app psegsS m A [C8 a] _)). split; [exact H0|].
    cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 8) with (A + 8) by lia. exact H123. }
  destruct (rw_cells_forget psegsS m A _ H0123) as (junk & J). exists junk. exact J.
Qed.

Section S8T.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawS librep.
  Hypothesis LR_ARENA : LR_ARENA_lawS librep.
  Hypothesis LR_SLOT_DEFHDR : HdNewT.LR_SLOT_DEFHDR_B_lawS trep tfp srep_def librep.
  Hypothesis TREP_FP : HdNewT.TREP_FP_T trep tfp.
  Hypothesis SLOTW : HdNewT.SLOTW_T librep.
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_iface.towrite_stmt.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
  Hypothesis DSH : dsethdr_siteOS.dsethdr_siteOS_stmt librep hp srep_def trep tfp.

   
  Lemma s8_T_of : s8_T_stmt librep hp.
  Proof using LR_FRAME LR_VM LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LR_ZSTRM LR_ARENA LR_SLOT_DEFHDR TREP_FP SLOTW TW NOTE DSH.
    unfold s8_T_stmt, s8_ms.
    intros F d dT m mT st cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv g hb eb nb cb pe pn pcm FR fc
           y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK ROOM K HCELLS HFITS EXM ENM ECM EDN XLR HCR HNUL HXLEN HBE HBN HBC DE DN DC FRM.
    pose proof K as ((LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZR) & PA & PH & PT & PB & DI & MF & BLK & SLT & NTH & PWSL & PVR & HNR & USED
                     & RWR & INhb & HBS & BD & PRA).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof PA_fr_lib.S_V_OFF_val as EVO.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    pose proof LR as (pre' & _ & _ & _ & _ & _ & LRB).
    destruct BD as ((w0 & j1 & w64 & j2 & j3 & LC0 & LC3) & HNC & LSV & SV).
    pose proof (proj1 (rw_cells_app psegsS mT _ [C8 w0] _) LC0) as (W0 & LC0r).
    cbn [cells_size csize Nat.add] in LC0r. change (Z.of_nat 8) with 8 in LC0r. clear LC0.
    assert (SUBP : forall bb, In bb pre -> In bb (ac_lb F ++ (pre ++ LA0) ++ LBL))
      by (intros bb Hb; apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUBP hb INhb)) as (RH1 & RH2 & RH3 & RH4 & RH5).
    rewrite HBS in RH4.
    pose proof (o01_hbuf8T st _ mT pre (gzh_name g) nb pn HP SUBP HBN) as PNF.
    pose proof (o01_hbuf8T st _ mT pre (gzh_comment g) cb pcm HP SUBP HBC) as PCM.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (WBR : -2^31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF hnv < 2^31)
      by (rewrite wb_of8T; pose proof (wbS_range8T hnv) as X; clear - X; lia).
    assert (NMR : -2^31 <= (match gzh_name g with Some _ => 1 | None => 0 end) < 2^31) by (destruct (gzh_name g); lia).
    assert (CMR : -2^31 <= (match gzh_comment g with Some _ => 1 | None => 0 end) < 2^31) by (destruct (gzh_comment g); lia).
    assert (RWR' : -2^31 <= rw < 2^31) by (destruct RWR as [-> | ->]; lia).
    assert (DD : (dsethdr_siteOS.DSETHDR_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in DD.
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
     
    unfold HT8.hdr_hset8.
    eapply (S_A15_lib.implMD_run_bindS _ (fun d0 : DS => (fst (zt_new_head (d_t d0) g), sd_t d0 (snd (zt_new_head (d_t d0) g)))));
      [intros st0; apply hd_new_run8T|]. cbv beta.
    rewrite (surjective_pairing (deflateSetHeader_m ds1 (fst (zt_new_head (d_t dT) g)))). cbv beta iota.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbv beta.
    set (rcz := snd (deflateSetHeader_m ds1 (fst (zt_new_head (d_t dT) g)))).
    lazymatch goal with |- implM _ (bindD _ _ ?X) _ _ _ => change X with (dsethdr_siteOS.dsethdr_d dT g slot z1 ds1 hn1) end.
    set (dD := dsethdr_siteOS.dsethdr_d dT g slot z1 ds1 hn1).
     
    apply PA_fr_lib.implM_prefix'.
    eapply t8_dsh.
    rewrite <- PWSL.
    eapply evt_cut.
    { eapply (DSH LR_SLOT_DEFHDR LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LR_ZSTRM LR_ARENA TREP_FP SLOTW
                F dT b st mT cT LA0 pre LBL g hb eb nb cb pe pn pcm slot z1 ds1 hn1 (ac_sp F - 336) []);
        [ exact AOK | exact V0 | exact REL | exact WF | exact CH | exact SCR | exact HP | exact CBK | exact PA | exact PH | exact PT
        | exact PB | exact LRB | exact AEF | exact SO | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3 | exact ERR | exact UP
        | exact UR | exact SYS | exact SB | exact MEMI | exact ST | exact AUX | first [exact GZR | exact (proj1 GZR)] | exact DI | exact BLK
        | (apply rw_cells_nil8T; clear - AL ALO ARS ATR AB47; lia) | (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; clear; lia) | exact SPD16
        | (unfold S_DS_FRAME; clear; lia) | (clear - DD ARS; lia) | exact SLT | exact NTH | exact USED | exact INhb | exact HBS
        | exact HCELLS | exact HFITS | exact EXM | exact ENM | exact ECM | exact EDN | exact HNUL | exact HXLEN | exact HBE | exact HBN
        | exact HBC | exact DE | exact DN | exact DC | (vm_compute; reflexivity) | exact FRM ]. }
    intros ms6 PO6. unfold dsethdr_siteOS.dsethdr_postOS in PO6.
    destruct PO6 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc6 & m6 & -> & FRM6 & RCR
                     & MC6 & DI6 & PR6 & PRE6 & FR6).
    change (dsethdr_siteOS.dsethdr_rc dT g ds1) with rcz in *. fold dD in MC6, DI6.
    rewrite PWSL.
    unfold wz in *.
    rewrite (ret_pc_even S_T8_RET_DSH) by (unfold S_T8_RET_DSH; cbn; lia).
    pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & CBK6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36
                       & ERR6 & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6).
     
    assert (KEEP6 : forall A cs, rw_cells psegsS mT A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                      rw_cells psegsS m6 A cs).
    { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR6| unfold S_DS_FRAME; clear - HA; lia| clear - HB EVO AB47 ATR; lia|].
      intros a Ha X. unfold winVS in X. clear - Ha X HB. lia. }
    pose proof (KEEP6 _ _ W0 ltac:(clear; lia) ltac:(cbn; clear - EVO; lia)) as W06.
    pose proof (KEEP6 _ _ LC0r ltac:(clear; lia) ltac:(cbn; clear - EVO; lia)) as LC0r6.
    pose proof (KEEP6 _ _ HNC ltac:(clear; lia) ltac:(cbn; clear - EVO; lia)) as HN6.
    pose proof (KEEP6 _ _ LC3 ltac:(clear; lia) ltac:(cbn; clear - EVO; lia)) as LC36.
    pose proof (KEEP6 _ _ SV ltac:(unfold S_DS_SAVES_OFF; clear; lia)
                  ltac:(rewrite cells_size_map_C8_8T, LSV; unfold S_DS_SAVES_OFF; clear - EVO; lia)) as SV6.
    clear KEEP6.
    assert (EQS : forall a, blk_addr hb + 16 <= a < blk_addr hb + 96 -> m6 (wa a) = mT (wa a))
      by (intros a Ha; apply PRE6; exists hb; split; [exact INhb| rewrite HBS; clear - Ha; lia]).
    destruct HCELLS as (HC1 & HC2 & HC3 & HC4 & HC5 & HC6 & HC7 & HC8 & HC9 & HC10 & HC11 & HC12 & HC13).
    assert (C6' : rw_cells psegsS m6 (blk_addr hb + 16 + AddrPS.o_gz_header__extra_len) [C4 (Z_to_bv 64 (gzh_extra_len g))])
      by (eapply rw_cells_eqmem8T; [exact HC6| intros a Ha; apply EQS; cbn in Ha; clear - Ha; lia]).
    assert (C8' : rw_cells psegsS m6 (blk_addr hb + 16 + AddrPS.o_gz_header__name) [C8 (Z_to_bv 64 pn)])
      by (eapply rw_cells_eqmem8T; [exact HC8| intros a Ha; apply EQS; cbn in Ha; clear - Ha; lia]).
    assert (C10' : rw_cells psegsS m6 (blk_addr hb + 16 + AddrPS.o_gz_header__comment) [C8 (Z_to_bv 64 pcm)])
      by (eapply rw_cells_eqmem8T; [exact HC10| intros a Ha; apply EQS; cbn in Ha; clear - Ha; lia]).
    assert (C12' : rw_cells psegsS m6 (blk_addr hb + 16 + AddrPS.o_gz_header__hcrc) [C4 (Z_to_bv 64 (gzh_hcrc g))])
      by (eapply rw_cells_eqmem8T; [exact HC12| intros a Ha; apply EQS; cbn in Ha; clear - Ha; lia]).
     
    eapply (t8_dshback _ (ac_sp F - 336) (blk_addr hb + 16) hnv (gzh_extra_len g) pn pcm (gzh_hcrc g) rcz w0 m6 FR fc6);
      [ clear - AL ALO ARS; lia | clear - ATR AB47; lia | clear - RH1; lia | clear - RH4 AH; lia | exact MEMI6 | exact RCR | exact HNR
      | exact XLR | exact (proj1 PNF) | exact (proj1 PCM) | exact HCR | exact W06 | exact HN6 | exact C6' | exact C8' | exact C10'
      | exact C12' |].
    intros m7 RC7 MU7 WM7 MI7.
    rewrite (proj2 PNF), (proj2 PCM), <- wb_of8T.
     
    assert (ST7 : stk psegsS m7 (ac_lo F) (ac_sp F)).
    { eapply (S_A15_lib.stk_store_cellS m6 m7 (ac_lo F) (ac_sp F) (ac_sp F - 336) [C8 (Z_to_bv 64 rcz)]
                [(ac_sp F - 336, ac_sp F - 336 + 8)]);
        [exact ST6| clear - ARS; lia| cbn; clear; lia| exact MU7| exact WM7| cbn; split; [clear; lia| exact I]
        | cbn; split; [clear; lia| exact I]| exact RC7]. }
    assert (V7 : VAT psegsS m7 (ac_sp F + S_V_OFF) cT).
    { unfold VAT in *. eapply rw_cells_transport; [exact V6| exact MU7| exact WM7| rewrite vcells_size; cbn; repeat split; try exact I; clear - EVO; lia]. }
    destruct (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F dD dD st m6 m7 cT cT (ac_sp F - 336) (ac_sp F - 336 + 8)
                AOK MC6 MU7 WM7 MI7 ST7 ltac:(unfold S_DS_FRAME; clear; lia) ltac:(clear - EVO; lia) V7 REL6 WF6
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [MC7 PR67].
    assert (PR67' : presS F (winArmS F) m6 m7).
    { eapply P_fr_lib.presS_mono; [| exact PR67]. intros a Ha. right. unfold winDS, S_DS_FRAME, S_DS_SAVES_OFF. cbv beta in Ha. clear - Ha. lia. }
    assert (LC0r7 : rw_cells psegsS m7 (ac_sp F - 336 + 8) [CB 56 j1; C8 w64; CB 40 j2])
      by (eapply rw_cells_transport; [exact LC0r6| exact MU7| exact WM7| cbn; repeat split; try exact I; clear; lia]).
    assert (HN7 : rw_cells psegsS m7 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 hnv)])
      by (eapply rw_cells_transport; [exact HN6| exact MU7| exact WM7| cbn; repeat split; try exact I; clear; lia]).
    assert (LC37 : rw_cells psegsS m7 (ac_sp F - 336 + 120) [CB 112 j3])
      by (eapply rw_cells_transport; [exact LC36| exact MU7| exact WM7| cbn; repeat split; try exact I; clear; lia]).
    assert (SV7 : rw_cells psegsS m7 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
      by (eapply rw_cells_transport; [exact SV6| exact MU7| exact WM7| cbn; rewrite cells_size_map_C8_8T, LSV; unfold S_DS_SAVES_OFF; repeat split; try exact I; clear; lia]).
     
    assert (MFD : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0) d dD).
    { unfold dD, dsethdr_siteOS.dsethdr_d, LibRepDef_r2.def_slot_set.
      eapply mf_trans; [apply mf_sd_t8T; exact MF| apply (S_A15_lib.hstore_mf0S (6 + GzCloseM.GZCLOSE_TICKS_S) d); apply mf_sd_t8T; exact MF
                       | unfold GzCloseM.GZCLOSE_TICKS_S; clear; lia| clear; lia]. }
    assert (OBD : d_out_bytes dD + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MFD) as OBH. clear - OBH RM3. unfold GzCloseM.GZCLOSE_TICKS_S in *. lia. }
    assert (PCD : d_pc dD <= d_fe dD) by exact (PA_model.mf_pcfe _ _ _ MFD).
     
    apply evt_done. cbv beta.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) dD st m7 cT Printf_zfmts.ZF_def_header_wb _
                [PA_i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF hnv); PA_u (gzh_extra_len g);
                 PA_i (match gzh_name g with Some _ => 1 | None => 0 end); PA_i (match gzh_comment g with Some _ => 1 | None => 0 end);
                 PA_i (gzh_hcrc g); PA_i rw; PA_i rcz] S_T8_FMT [Z_to_bv 64 rcz] []).
      - exact AOK.
      - exact MC7.
      - apply rw_cells_nil8T; clear - AL ALO ARS ATR AB47; lia.
      - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; clear; lia.
      - exact SPD16.
      - unfold S_DS_FRAME; clear; lia.
      - clear - ND ARS; lia.
      - pose proof (rw_cells_bytes_at _ _ _ _ RC7) as B; cbn [cells_bytes cbytes u64s map app] in B |- *; exact B.
      - vm_compute; reflexivity.
      - cbn [Pf_iface.args_static app].
        split; [apply S_A15_lib.arg_i_ofS; exact WBR|].
        split; [apply arg_u_of8T; clear - XLR; lia|].
        split; [apply S_A15_lib.arg_i_ofS; exact NMR|].
        split; [apply S_A15_lib.arg_i_ofS; exact CMR|].
        split; [apply S_A15_lib.arg_i_ofS; clear - HCR; lia|].
        split; [apply S_A15_lib.arg_i_ofS; exact RWR'|].
        split; [apply S_A15_lib.arg_i_ofS; exact RCR| exact I].
      - apply A8_zlines.zline_def_header; [exact WBR| clear - XLR; lia| exact NMR| exact CMR| clear - HCR; lia| exact RWR'| exact RCR].
      - vm_compute; reflexivity.
      - exact (dheader_line8T_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF hnv) (gzh_extra_len g)
                 (match gzh_name g with Some _ => 1 | None => 0 end) (match gzh_comment g with Some _ => 1 | None => 0 end)
                 (gzh_hcrc g) rw rcz).
      - exact (dheader_line8T_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF hnv) (gzh_extra_len g)
                 (match gzh_name g with Some _ => 1 | None => 0 end) (match gzh_comment g with Some _ => 1 | None => 0 end)
                 (gzh_hcrc g) rw rcz).
      - unfold zlength; cbn [Datatypes.length]; clear - EVO; lia.
      - exact OBD.
      - exact FRM6. }
    cbv beta. intros [] d9' st9 ms9 PO9.
    destruct PO9 as (o0 & o1 & o2 & h0 & h1' & h2' & h3' & h4' & h5' & h6' & h7' & o3 & o4 & o5 & o6 & FR9 & fc9 & m9 & -> & FRM9 & Ed9
                     & MC9 & FC9 & PR9 & MU9 & WM9).
    cbn [snd] in Ed9, MC9. subst d9'.
    pose proof (PA_model.vnote_d_mf true _ dD (proj2 (dheader_line8T_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF hnv)
                  (gzh_extra_len g) (match gzh_name g with Some _ => 1 | None => 0 end)
                  (match gzh_comment g with Some _ => 1 | None => 0 end) (gzh_hcrc g) rw rcz)) PCD) as MFN.
    pose proof (mf_trans _ _ _ _ _ MFD MFN ltac:(unfold GzCloseM.GZCLOSE_TICKS_S; clear; lia) ltac:(clear; lia)) as MF9.
    apply implMD_ret.
    rewrite (ret_pc_even S_T8_RET_NOTE) by (unfold S_T8_RET_NOTE; cbn; lia).
    eapply (t8_post _ rcz m9 FR9 fc9); [exact RCR|].
    assert (KEEP9 : forall A cs, rw_cells psegsS m7 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                      rw_cells psegsS m9 A cs).
    { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR9| unfold S_DS_FRAME; clear - HA; lia| clear - HB EVO AB47 ATR; lia|].
      intros a Ha X. unfold winVS in X. clear - Ha X HB. lia. }
    destruct (locals_close8T m9 (ac_sp F - 336) (Z_to_bv 64 rcz) (Z_to_bv 64 hnv) w64 j1 j2 j3
                (KEEP9 _ _ RC7 ltac:(clear; lia) ltac:(cbn; clear - EVO; lia)) (KEEP9 _ _ LC0r7 ltac:(clear; lia) ltac:(cbn; clear - EVO; lia))
                (KEEP9 _ _ HN7 ltac:(clear; lia) ltac:(cbn; clear - EVO; lia)) (KEEP9 _ _ LC37 ltac:(clear; lia) ltac:(cbn; clear - EVO; lia)))
      as (loc9 & LOC9).
    pose proof (KEEP9 _ _ SV7 ltac:(unfold S_DS_SAVES_OFF; clear; lia)
                  ltac:(rewrite cells_size_map_C8_8T, LSV; unfold S_DS_SAVES_OFF; clear - EVO; lia)) as SV9.
     
    apply evt_done. unfold arm_postS. cbv beta iota. rewrite rc_okZ_eq8T.
    do 31 eexists. split; [reflexivity|].
    split; [exact FRM9|]. split; [destruct (rcz =? 0); clear; lia|].
    split; [eexists; exact MC9|].
    split; [exact SV9|]. split; [exact LOC9|].
    split.
    { eapply PA_fr_lib.presS_trans; [exact PRA|].
      eapply PA_fr_lib.presS_trans; [eapply P_fr_lib.presS_mono; [| exact PR6]; intros a X; left; exact X|].
      eapply PA_fr_lib.presS_trans; [exact PR67'|].
      eapply P_fr_lib.presS_mono; [| exact PR9]. intros a X. left. exact X. }
    eapply mf_arm_frame; [exact MF9| unfold ARM_OUT_MAX, ARM_NOTES_MAX, GzCloseM.GZCLOSE_TICKS_S; clear; lia].
  Qed.
End S8T.
