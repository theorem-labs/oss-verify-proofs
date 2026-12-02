(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A8_zlines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_hnO PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require HdNewTU dsethdr_siteOSU note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A08_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_A08_stages.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepPin_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Section Run8T.
  Context {St : Type}.
  Lemma hd_new_run8 : forall (g : gz_header) (d : DS) (st : St),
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
  rw_cells psegsUS m A cs -> (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a)) -> rw_cells psegsUS m' A cs.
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
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ Hb)) as (Q1 & _ & _ & Q4 & _).
    pose proof ATOP_hi as AH.
    assert (PNZ : p <> 0) by (clear - Ep Q1; lia). apply Z.eqb_neq in PNZ. rewrite PNZ.
    split; [clear - Ep Sz Q1 Q4 AH; lia| reflexivity].
  - rewrite HB. split; [lia| reflexivity].
Qed.

Lemma u64lit8T : forall p, 0 <= p < 2^64 -> bv_unsigned (Z_to_bv 64 p) = p.
Proof.
  intros p Hp. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64). apply Z.mod_small. exact Hp.
Qed.

Lemma wb_of8T : forall h, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF h = h mod 256 + -64.
Proof.
  intros h. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_BIAS.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity.
Qed.

 
Lemma mod64_32U8T : forall i, (i mod 18446744073709551616) mod 4294967296 = i mod 4294967296.
Proof. intros i. Z.div_mod_to_equations. lia. Qed.
Lemma lit_i32U8T : forall i, bv_unsigned (Z_to_bv 64 i) mod 2^32 = i mod 2^32.
Proof. intros i. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616. apply mod64_32U8T. Qed.
Lemma sx32_lit32U8T : forall p, bv_unsigned (sx32 (Z_to_bv 64 p)) mod 2^32 = p mod 2^32.
Proof.
  intros p. unfold sx32. rewrite lit_i32U8T. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^32) with 4294967296. Z.div_mod_to_equations. lia.
Qed.

 
Definition dheader_line8T (wb xl nm cm hc rw rcz : Z) : list Z :=
  s"def_header wb=" ++ sdecZ wb ++ s" xlen=" ++ udecZ xl ++ s" name=" ++ sdecZ nm ++ s" comm=" ++ sdecZ cm
  ++ s" hcrc=" ++ sdecZ hc ++ s" rw=" ++ sdecZ rw ++ s" rc=" ++ sdecZ rcz ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl.
Lemma dheader_line8T_len : forall wb xl nm cm hc rw rcz, 1 <= zlength (dheader_line8T wb xl nm cm hc rw rcz) <= 239.
Proof.
  intros. unfold dheader_line8T, zlength, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (SU_A15_lib.sdecZ_lengthSU wb) as L1. pose proof (SU_A15_lib.udecZ_lengthSU xl) as L2.
  pose proof (SU_A15_lib.sdecZ_lengthSU nm) as L3. pose proof (SU_A15_lib.sdecZ_lengthSU cm) as L4.
  pose proof (SU_A15_lib.sdecZ_lengthSU hc) as L5. pose proof (SU_A15_lib.sdecZ_lengthSU rw) as L6.
  pose proof (SU_A15_lib.sdecZ_lengthSU rcz) as L7.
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

Lemma rw_cells_nil8T : forall m A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

 
Lemma locals_close8T : forall m A (a w b : word) j1 j2 j3,
  rw_cells psegsUS m A [C8 a] -> rw_cells psegsUS m (A + 8) [CB 72 j1; C8 b; CB 40 j2] ->
  rw_cells psegsUS m (A + 128) [C8 w] -> rw_cells psegsUS m (A + 136) [CB 112 j3] ->
  exists loc', rw_cells psegsUS m A [CB 248 loc'].
Proof.
  intros m A a w b j1 j2 j3 H0 H1 H2 H3.
  assert (H23 : rw_cells psegsUS m (A + 128) ([C8 w] ++ [CB 112 j3])).
  { apply (proj2 (rw_cells_app psegsUS m (A + 128) [C8 w] [CB 112 j3])). split; [exact H2|].
    cbn [cells_size csize Nat.add]. replace (A + 128 + Z.of_nat 8) with (A + 136) by lia. exact H3. }
  assert (H123 : rw_cells psegsUS m (A + 8) ([CB 72 j1; C8 b; CB 40 j2] ++ ([C8 w] ++ [CB 112 j3]))).
  { apply (proj2 (rw_cells_app psegsUS m (A + 8) [CB 72 j1; C8 b; CB 40 j2] _)). split; [exact H1|].
    cbn [cells_size csize Nat.add]. replace (A + 8 + Z.of_nat 120) with (A + 128) by lia. exact H23. }
  assert (H0123 : rw_cells psegsUS m A ([C8 a] ++ ([CB 72 j1; C8 b; CB 40 j2] ++ ([C8 w] ++ [CB 112 j3])))).
  { apply (proj2 (rw_cells_app psegsUS m A [C8 a] _)). split; [exact H0|].
    cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 8) with (A + 8) by lia. exact H123. }
  destruct (rw_cells_forget psegsUS m A _ H0123) as (junk & J). exists junk. exact J.
Qed.

Section SU8T.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawSU librep.
  Hypothesis LR_ARENA : LR_ARENA_lawSU librep.
  Hypothesis LR_SLOT_DEFHDR : HdNewTU.LR_SLOT_DEFHDR_B_lawSU trep tfp srep_def librep.
  Hypothesis TREP_FP : HdNewTU.TREP_FP_T trep tfp.
  Hypothesis SLOTW : HdNewTU.SLOTW_T librep.
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.towrite_stmt.
  Hypothesis note_siteGSU : note_siteGSU.note_siteGSU_stmt.
  Hypothesis SETH : dsethdr_siteOSU.dsethdr_siteOSU_stmt librep hp srep_def trep tfp.

   
  Lemma presSU_store1_8T : forall F st (L : list block) m m' (W : Z -> Prop) l h,
    RHEAP st (ac_lb F ++ L) m -> suactx_ok F -> ac_sp F - SU_DS_FRAME <= l ->
    munch [(l, h)] m m' -> wmono psegsUS m m' -> (forall a, l <= a < h -> W a) -> presSU F W m m'.
  Proof using Type.
    intros F st L m m' W l h HP AOK SPL MU WM HW a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_SU in ALO.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn.
    unfold pclientSU, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - split; [intros Hin; exact (H2 (HW a Hin))| exact I].
    - destruct HC as (b & Hb & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
      split; [lia| exact I].
    - split; [lia| exact I].
  Qed.

   
  Lemma su8_T_of : su8_T_stmt librep hp.
  Proof using LR_FRAME LR_VM LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LR_ZSTRM LR_ARENA LR_SLOT_DEFHDR TREP_FP SLOTW TW note_siteGSU SETH.
    unfold su8_T_stmt, su8_ms.
    intros F d dT m mT st cT sv LA0 pre b slot hnv ds1 z1 hn1 rw pv g hb eb nb cb pe pn pcm FR fc
           y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK ROOM K HCELLS HFITS EXM ENM ECM EDN XLR HCR HNUL HXLEN HBE HBN HBC DE DN DC FRM.
    pose proof K as ((LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23) & PA & PH & PT & PB & DI & MF & BLK & SLT & NTH & PWSL & PVR & HNR & USED
                     & RWR & INhb & HBS & BD & PRA).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm_G23] | _ => idtac end.    
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    pose proof LR as (pre' & _ & _ & _ & _ & _ & LRB).
    destruct BD as ((w0 & j1 & w80 & j2 & j3 & LC0 & LC3) & HNC & LSV & SV).
    pose proof (proj1 (rw_cells_app psegsUS mT _ [C8 w0] _) LC0) as (W0 & LC0r).
    cbn [cells_size csize Nat.add] in LC0r. change (Z.of_nat 8) with 8 in LC0r. clear LC0.
    assert (SUBP : forall bb, In bb pre -> In bb (ac_lb F ++ (pre ++ LA0) ++ LBL))
      by (intros bb Hb; apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUBP hb INhb)) as (RH1 & RH2 & RH3 & RH4 & RH5).
    rewrite HBS in RH4.
    pose proof (o01_hbuf8T st _ mT pre (gzh_name g) nb pn HP SUBP HBN) as PNF.
    pose proof (o01_hbuf8T st _ mT pre (gzh_comment g) cb pcm HP SUBP HBC) as PCM.
    assert (SPD16 : (ac_sp F - SU_DS_FRAME) mod 16 = 0) by (unfold SU_DS_FRAME; rewrite Zminus_mod, A16; reflexivity).
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.
    assert (WBR : -2^31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF hnv < 2^31).
    { rewrite wb_of8T. pose proof (Z.mod_pos_bound hnv 256 ltac:(lia)) as X. clear - X. lia. }
    assert (NMR : -2^31 <= (match gzh_name g with Some _ => 1 | None => 0 end) < 2^31) by (destruct (gzh_name g); lia).
    assert (CMR : -2^31 <= (match gzh_comment g with Some _ => 1 | None => 0 end) < 2^31) by (destruct (gzh_comment g); lia).
    assert (RWR' : -2^31 <= rw < 2^31) by (destruct RWR as [-> | ->]; lia).
     
    unfold HT8.hdr_hset8.
    eapply (SU_A15_lib.implMD_run_bindSU _ (fun d0 : DS => (fst (zt_new_head (d_t d0) g), sd_t d0 (snd (zt_new_head (d_t d0) g)))));
      [intros st0; apply hd_new_run8|]. cbv beta.
    rewrite (surjective_pairing (deflateSetHeader_m ds1 (fst (zt_new_head (d_t dT) g)))). cbv beta iota.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbv beta.
    set (rcz := snd (deflateSetHeader_m ds1 (fst (zt_new_head (d_t dT) g)))).
    lazymatch goal with |- implM _ (bindD _ _ ?X) _ _ _ => change X with (dsethdr_siteOSU.dsethdr_d dT g slot z1 ds1 hn1) end.
    set (dD := dsethdr_siteOSU.dsethdr_d dT g slot z1 ds1 hn1).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply su8_s21.
    rewrite <- PWSL.
    eapply evt_cut.
    { eapply (SETH LR_SLOT_DEFHDR LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LR_ZSTRM LR_ARENA TREP_FP SLOTW
                F dT b st mT cT LA0 pre LBL g hb eb nb cb pe pn pcm slot z1 ds1 hn1 (ac_sp F - 352) []);
        [ exact AOK | exact V0 | exact REL | exact WF | exact CH | exact SCR | exact HP | exact CBK | exact PA | exact PH | exact PT
        | exact PB | exact LRB | exact AEF | exact SO | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3 | exact ERR | exact UP
        | exact UR | exact SYS | exact SB | exact MEMI | exact ST | exact AUX
        | first [ exact G23 | split; [exact G23 | exact ASTRm_G23] ]    
        | exact DI | exact BLK
        | (apply rw_cells_nil8T; lia) | (unfold SU_DS_FRAME; cbn [cells_size Z.of_nat]; lia) | exact SPD16 | (unfold SU_DS_FRAME; lia)
        | (unfold dsethdr_siteOSU.DSETHDR_DEPTH_SU; lia) | exact SLT | exact NTH | exact USED | exact INhb | exact HBS | exact HCELLS
        | exact HFITS | exact EXM | exact ENM | exact ECM | exact EDN | exact HNUL | exact HXLEN | exact HBE | exact HBN | exact HBC
        | exact DE | exact DN | exact DC | (vm_compute; reflexivity) | exact FRM ]. }
    intros ms6 PO6. unfold dsethdr_siteOSU.dsethdr_postOSU in PO6.
    destruct PO6 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc6 & m6 & -> & FRM6 & RCR
                     & MC6 & DI6 & PR6 & PRE6 & FR6).
    change (dsethdr_siteOSU.dsethdr_rc dT g ds1) with rcz in *. fold dD in MC6, DI6.
    rewrite PWSL.
    unfold wz in *.
    rewrite (ret_pc_even SU8_RET_SETH) by (unfold SU8_RET_SETH; cbn; lia).
    pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & CBK6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36
                       & ERR6 & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6 & G236).
    lazymatch type of G236 with _ /\ _ => destruct G236 as [G236 ASTRm_G236] | _ => idtac end.    
     
    assert (KEEP6 : forall A cs, rw_cells psegsUS mT A cs -> ac_sp F - 352 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF ->
                      rw_cells psegsUS m6 A cs).
    { intros A cs H HA HB. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO; [exact H| exact PR6| unfold SU_DS_FRAME; lia| lia|].
      intros a Ha X. unfold winVSU in X. lia. }
    pose proof (KEEP6 _ _ W0 ltac:(lia) ltac:(cbn; lia)) as W06.
    pose proof (KEEP6 _ _ LC0r ltac:(lia) ltac:(cbn; lia)) as LC0r6.
    pose proof (KEEP6 _ _ HNC ltac:(lia) ltac:(cbn; lia)) as HN6.
    pose proof (KEEP6 _ _ LC3 ltac:(lia) ltac:(cbn; lia)) as LC36.
    pose proof (KEEP6 _ _ SV ltac:(unfold SU_DS_SAVES_OFF; lia)
                  ltac:(rewrite cells_size_map_C8_8T, LSV; unfold SU_DS_SAVES_OFF; lia)) as SV6.
    clear KEEP6.
    assert (EQS : forall a, blk_addr hb + 16 <= a < blk_addr hb + 96 -> m6 (wa a) = mT (wa a))
      by (intros a Ha; apply PRE6; exists hb; split; [exact INhb| lia]).
    destruct HCELLS as (HC1 & HC2 & HC3 & HC4 & HC5 & HC6 & HC7 & HC8 & HC9 & HC10 & HC11 & HC12 & HC13).
    assert (C6' : rw_cells psegsUS m6 (blk_addr hb + 16 + 32) [C4 (Z_to_bv 64 (gzh_extra_len g))])
      by (eapply rw_cells_eqmem8T; [exact HC6| intros a Ha; apply EQS; cbn in Ha; lia]).
    assert (C8' : rw_cells psegsUS m6 (blk_addr hb + 16 + 40) [C8 (Z_to_bv 64 pn)])
      by (eapply rw_cells_eqmem8T; [exact HC8| intros a Ha; apply EQS; cbn in Ha; lia]).
    assert (C10' : rw_cells psegsUS m6 (blk_addr hb + 16 + 56) [C8 (Z_to_bv 64 pcm)])
      by (eapply rw_cells_eqmem8T; [exact HC10| intros a Ha; apply EQS; cbn in Ha; lia]).
    assert (C12' : rw_cells psegsUS m6 (blk_addr hb + 16 + 68) [C4 (Z_to_bv 64 (gzh_hcrc g))])
      by (eapply rw_cells_eqmem8T; [exact HC12| intros a Ha; apply EQS; cbn in Ha; lia]).
     
    eapply (su8_s22 _ (ac_sp F - 352) (blk_addr hb + 16) hnv rcz w0 _ _ _ _ m6 FR fc6);
      [ lia | lia | clear - A16; Z.div_mod_to_equations; lia | exact HNR | exact RCR | lia | lia
      | clear - RH2; Z.div_mod_to_equations; lia | exact MEMI6 | exact HN6 | exact W06 | exact C6' | exact C8' | exact C10' | exact C12' |].
    intros m7 MU7 WM7 MI7 RC7.
    rewrite (u64lit8T pn (proj1 PNF)), (u64lit8T pcm (proj1 PCM)), (proj2 PNF), (proj2 PCM), <- wb_of8T.
     
    assert (ST7 : stk psegsUS m7 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsUS m6 (ac_lo F) (ac_sp F - 352) (ac_sp F) ST6 ltac:(lia)) as [XSA XSB].
      destruct (stk_split psegsUS m6 (ac_sp F - 352) (ac_sp F - 352 + 8) (ac_sp F) XSB ltac:(lia)) as [_ XSC].
      eapply stk_merge; [eapply stk_transport_disjoint; [exact XSA| exact MU7| exact WM7| cbn; lia]| |lia].
      eapply stk_merge; [apply stk_of_rw_cells; exact RC7| eapply stk_transport_disjoint; [exact XSC| exact MU7| exact WM7| cbn; lia]| cbn; lia]. }
    assert (V7 : VAT psegsUS m7 (ac_sp F + SU_V_OFF) cT).
    { unfold VAT in *. eapply rw_cells_transport; [exact V6| exact MU7| exact WM7| rewrite vcells_size; cbn; unfold VSIZE; lia]. }
    assert (MC7 : MemInvSUc librep hp F dD st m7 cT).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F dD dD st m6 m7 [(ac_sp F - 352, ac_sp F - 352 + 8)] cT cT);
        try eassumption; try reflexivity.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow. repeat constructor; cbn; unfold SU_V_OFF in *; lia. }
    assert (PR67 : presSU F (winArmSU F) m6 m7).
    { eapply (presSU_store1_8T F st (LA6 ++ LBL6) m6 m7 (winArmSU F) (ac_sp F - 352) (ac_sp F - 352 + 8));
        [exact HP6| exact AOK| unfold SU_DS_FRAME; lia| exact MU7| exact WM7|].
      intros a Ha; right; unfold winDSU, SU_DS_FRAME, SU_DS_SAVES_OFF; lia. }
    assert (LC0r7 : rw_cells psegsUS m7 (ac_sp F - 352 + 8) [CB 72 j1; C8 w80; CB 40 j2])
      by (eapply rw_cells_transport; [exact LC0r6| exact MU7| exact WM7| cbn; lia]).
    assert (HN7 : rw_cells psegsUS m7 (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 hnv)])
      by (eapply rw_cells_transport; [exact HN6| exact MU7| exact WM7| cbn; lia]).
    assert (LC37 : rw_cells psegsUS m7 (ac_sp F - 352 + 136) [CB 112 j3])
      by (eapply rw_cells_transport; [exact LC36| exact MU7| exact WM7| cbn; lia]).
    assert (SV7 : rw_cells psegsUS m7 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv))
      by (eapply rw_cells_transport; [exact SV6| exact MU7| exact WM7| cbn; rewrite cells_size_map_C8_8T, LSV; unfold SU_DS_SAVES_OFF; lia]).
     
    assert (MFD : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0) d dD).
    { unfold dD, dsethdr_siteOSU.dsethdr_d, LibRepDef_r2.def_slot_set.
      eapply mf_trans; [apply mf_sd_t8T; exact MF| apply (SU_A15_lib.hstore_mf0SU (6 + GzCloseM.GZCLOSE_TICKS_S) d); apply mf_sd_t8T; exact MF
                       | unfold GzCloseM.GZCLOSE_TICKS_S; lia| lia]. }
    assert (OBD : d_out_bytes dD + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MFD) as OBH. clear - OBH RM3. unfold GzCloseM.GZCLOSE_TICKS_S in *. lia. }
    assert (PCD : d_pc dD <= d_fe dD) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MFD).
    assert (ND : (SU_VNOTE_DEPTH <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
     
    apply evt_done. cbv beta.
    eapply implMD_bind.
    { eapply (note_siteGSU librep hp LR_FRAME LR_VM TW F (ac_sp F - 352) dD st m7 cT Printf_zfmts.ZF_def_header_wb _
                [PA_i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF hnv); PA_u (gzh_extra_len g);
                 PA_i (match gzh_name g with Some _ => 1 | None => 0 end); PA_i (match gzh_comment g with Some _ => 1 | None => 0 end);
                 PA_i (gzh_hcrc g); PA_i rw; PA_i rcz] SU8_FMT [Z_to_bv 64 rcz] []).
      - exact AOK.
      - exact MC7.
      - apply rw_cells_nil8T; lia.
      - unfold SU_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - exact SPD16.
      - unfold SU_DS_FRAME; lia.
      - lia.
      - pose proof (rw_cells_bytes_at _ _ _ _ RC7) as B; cbn [cells_bytes cbytes u64s map app] in B |- *; exact B.
      - vm_compute; reflexivity.
      - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static app].
        split; [apply SU_A15_lib.arg_i_ofSU; exact WBR|].
        split; [split; [lia| rewrite sx32_lit32U8T; apply Z.mod_small; lia]|].
        split; [apply SU_A15_lib.arg_i_ofSU; exact NMR|].
        split; [apply SU_A15_lib.arg_i_ofSU; exact CMR|].
        split; [split; [lia| apply sx32_lit32U8T]|].
        split; [apply SU_A15_lib.arg_i_ofSU; exact RWR'|].
        split; [apply SU_A15_lib.arg_i_ofSU; exact RCR| exact I].
      - apply A8_zlines.zline_def_header; [exact WBR| lia| exact NMR| exact CMR| lia| exact RWR'| exact RCR].
      - vm_compute; reflexivity.
      - exact (dheader_line8T_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF hnv) (gzh_extra_len g)
                 (match gzh_name g with Some _ => 1 | None => 0 end) (match gzh_comment g with Some _ => 1 | None => 0 end)
                 (gzh_hcrc g) rw rcz).
      - exact (dheader_line8T_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF hnv) (gzh_extra_len g)
                 (match gzh_name g with Some _ => 1 | None => 0 end) (match gzh_comment g with Some _ => 1 | None => 0 end)
                 (gzh_hcrc g) rw rcz).
      - unfold zlength; cbn [Datatypes.length]; lia.
      - exact OBD.
      - exact FRM6. }
    cbv beta. intros [] d9' st9 ms9 PO9.
    destruct PO9 as (o0 & o1 & o2 & h0 & h1' & h2' & h3' & h4' & h5' & h6' & h7' & o3 & o4 & o5 & o6 & FR9 & fc9 & m9 & -> & FRM9 & Ed9
                     & MC9 & FC9 & PR9 & MU9 & WM9).
    cbn [snd] in Ed9, MC9. subst d9'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf true _ dD (proj2 (dheader_line8T_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF hnv)
                  (gzh_extra_len g) (match gzh_name g with Some _ => 1 | None => 0 end)
                  (match gzh_comment g with Some _ => 1 | None => 0 end) (gzh_hcrc g) rw rcz)) PCD) as MFN.
    pose proof (mf_trans _ _ _ _ _ MFD MFN ltac:(unfold GzCloseM.GZCLOSE_TICKS_S; lia) ltac:(lia)) as MF9.
    apply implMD_ret.
    rewrite (ret_pc_even SU8_RET_NOTE) by (unfold SU8_RET_NOTE; cbn; lia).
    eapply (su8_s23 _ rcz m9 FR9 fc9); [exact RCR|].
    assert (KEEP9 : forall A cs, rw_cells psegsUS m7 A cs -> ac_sp F - 352 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF ->
                      rw_cells psegsUS m9 A cs).
    { intros A cs H HA HB. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO; [exact H| exact PR9| unfold SU_DS_FRAME; lia| lia|].
      intros a Ha X. unfold winVSU in X. lia. }
    destruct (locals_close8T m9 (ac_sp F - 352) (Z_to_bv 64 rcz) (Z_to_bv 64 hnv) w80 j1 j2 j3
                (KEEP9 _ _ RC7 ltac:(lia) ltac:(cbn; lia)) (KEEP9 _ _ LC0r7 ltac:(lia) ltac:(cbn; lia))
                (KEEP9 _ _ HN7 ltac:(lia) ltac:(cbn; lia)) (KEEP9 _ _ LC37 ltac:(lia) ltac:(cbn; lia))) as (loc9 & LOC9).
    pose proof (KEEP9 _ _ SV7 ltac:(unfold SU_DS_SAVES_OFF; lia)
                  ltac:(rewrite cells_size_map_C8_8T, LSV; unfold SU_DS_SAVES_OFF; lia)) as SV9.
     
    apply evt_done. unfold arm_postSU. cbv beta iota. rewrite rc_okZ_eq8T.
    do 31 eexists. split; [reflexivity|].
    split; [exact FRM9|]. split; [destruct (rcz =? 0); lia|].
    split; [eexists; exact MC9|].
    split; [exact SV9|]. split; [exact LOC9|].
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply SU_A15_lib.presSU_mono; [| exact PR6]; intros a X; left; exact X|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR67|].
      eapply SU_A15_lib.presSU_mono; [| exact PR9]. intros a X. left. exact X. }
    eapply mf_arm_frame; [exact MF9| unfold ARM_OUT_MAX, ARM_NOTES_MAX, GzCloseM.GZCLOSE_TICKS_S; lia].
  Qed.
End SU8T.
