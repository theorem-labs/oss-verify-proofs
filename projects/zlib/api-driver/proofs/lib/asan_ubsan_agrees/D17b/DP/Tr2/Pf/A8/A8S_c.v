(*                       r2 PLAIN ARM 8, STAGE C, THE COMMENT,                 11-15 text                        (      ;
   w2 plain source) to the r2 frame and the FREE librep (R7). From target_run+0x3784 (the comment flag) to the arm's post:
   the flag out of V's reservoir (A8M_xn.dh_c0); no comment: the tail at once; a comment: dsl_cstr(V) (A8P_site.cstr_pinO,
   the generic site at the pinned relation), the pointer stored into the struct (A8M_xn.dh_c1), then the tail (A8S_t).
   The model text is A8_model.a8_cMO. Also here, for the stages before this one: [flag_stepO], [keepb_vO], [xlenO],
   [dhdr_seth] (A8S_t.dhdr_tail in the bundle's words), [dhdr_comm_fin].
   r2 registers: s0 = the struct's block, s1 = the struct, s3 = 8, s4 = the stream, s5 = 1, s6 = cfg, s7 = &V.h[16],
   s8 = rewound, s9 = basis, s10 = cfg_len; a0 = the reservoir's count at the flag, the string after dsl_cstr.
   SECTION HYPOTHESES: LR_FRAME, LR_VM (   ; 11-15 l.107-117 the six representation laws); acct_post_generic_r2,
   dsethdr_siteO_r2, note_siteG_r2, TW (A8S_t's; 11-15 l.118-120 TW, ZD2, HDNEW); cstr_siteG_r2 : forall R,
   cstr_siteG_r2_stmt R hp (sites/cstr_siteG_r2.v; 11-15 l.121 MALLOC + A_cstrGO.cstr_siteG). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader Api14.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag PA_model PA_lib PA_fr_lib PA_minv PA_hnO PA_mut PA_zsite P_take.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2 note_siteG_r2 LibRepPin_r2 LibRepDef_r2 HdNew_r2
     dsethdr_siteO_r2 dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2 cstr_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.A8 Require Import A8M_head A8M_mem A8M_xn A8_model A8_defs A8S_x A8P_pin A8P_site A8S_t.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** small facts (11-15 l.65-99)                                       *)
(* ===================================================================== *)
Lemma a8_gzh_xlenO : forall text time os xf hcrc ex nm cm, ZtInvU.hdr_xlen (a8_gzhO text time os xf hcrc ex nm cm).
Proof.
  intros text time os xf hcrc ex nm cm l E. unfold a8_gzhO in *. cbn [gzh_extra gzh_extra_len] in *. subst ex. cbv beta iota.
  change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. pose proof (Z.mod_le (zlength l) (2^16)) as X.
  cbv beta delta [ZIface.zlength Prelim.zlength] in *. pose proof (Nat2Z.is_nonneg (length l)). apply X; lia.
Qed.

Ltac zl8g := cbv beta delta [ZIface.zlength Prelim.zlength DslBytes.byte].
Ltac zl8h H := cbv beta delta [ZIface.zlength Prelim.zlength DslBytes.byte] in H.

(** the model's extra_len of an optional buffer (11-15 l.129) *)
Definition xlenO (ex : option (list Z)) : Z := match ex with Some l => zlength l | None => 0 end.

Section Flag.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** a flag out of a NON-EMPTY reservoir: the model's step against V's record *)
  Lemma flag_stepO : forall (F : actxP) (dC : DS) (cC : vmc), vm_rel hp (ac_pay F) (ac_cfg F) dC cC -> vm_wf dC -> dinv dC -> mv_nbits cC <> 0 ->
    Z.b2z (fst (PA_model.flagD dC)) = Z.land (mv_bits cC) 1
    /\ vm_rel hp (ac_pay F) (ac_cfg F) (snd (PA_model.flagD dC)) (set_bits cC (Z.shiftr (mv_bits cC) 1) (mv_nbits cC + -1))
    /\ vm_wf (snd (PA_model.flagD dC)) /\ dkeep dC (snd (PA_model.flagD dC)) /\ dinv (snd (PA_model.flagD dC))
    /\ mf 0 dC (snd (PA_model.flagD dC)) /\ flag_ok cC /\ 0 <= Z.land (mv_bits cC) 1 <= 1.
  Proof.
    intros F dC cC REL WF DI NZ.
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) dC cC REL WF) as (FV & FREL & FWF & FKEEP).
    assert (EBN : mv_bits cC = d_bits dC /\ mv_nbits cC = d_nbits dC).
    { pose proof REL as RR. unfold vm_rel in RR. repeat match type of RR with _ /\ _ /\ _ => destruct RR as [_ RR] end. exact RR. }
    destruct EBN as [EBT ENB].
    assert (EC : flag_vmc cC (to_bytes (d_prog dC)) = set_bits cC (Z.shiftr (mv_bits cC) 1) (mv_nbits cC + -1)).
    { unfold flag_vmc, flag_bits, flag_nbits, flag_pc. rewrite (proj2 (Z.eqb_neq _ _) NZ). destruct cC; reflexivity. }
    assert (EV : flag_val cC (to_bytes (d_prog dC)) = Z.land (mv_bits cC) 1).
    { unfold flag_val, flag_bits. rewrite (proj2 (Z.eqb_neq _ _) NZ). reflexivity. }
    rewrite EV in FV. rewrite EC in FREL.
    assert (PC : d_pc dC <= d_fe dC) by (pose proof (vw_cur _ WF) as X; lia).
    assert (FOK : flag_ok cC) by (unfold flag_ok; rewrite EBT, ENB; split; [exact (vw_bits _ WF)| exact (vw_nbits _ WF)]).
    split; [exact FV|]. split; [exact FREL|]. split; [exact FWF|]. split; [exact FKEEP|].
    split; [exact (PA_model.flagD_dinv dC DI)|]. split; [exact (PA_model.flagD_mf dC PC)|].
    split; [exact FOK|]. exact (land1_rangeO (mv_bits cC) (proj1 FOK)).
  Qed.

  (** a store above SPF keeps every cell inside a block of [pre] (11-15 l.132) *)
  Lemma keepb_vO : forall F st pre LA0 LBL (m m' : mem) W, pactx_ok F -> RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m ->
    munch W m m' -> wmono psegs m m' -> Forall (fun iv : Z * Z => ac_sp F <= fst iv) W ->
    forall b A0 cs, In b pre -> rw_cells psegs m A0 cs -> blk_addr b <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b ->
      rw_cells psegs m' A0 cs.
  Proof.
    intros F st pre LA0 LBL m m' W AOK HP MU WM FW b A0 cs Hb RC H1 H2.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct (pre_rangeO st (ac_lb F) pre LA0 LBL m b HP Hb) as (Q1 & Q3 & Q4 & Q5).
    pose proof ATOP_lo as AL.
    eapply rw_cells_transport; [exact RC| exact MU| exact WM|].
    clear MU. induction W as [|[l h] W IH]; cbn [disjoint_from]; [exact I|].
    apply Forall_cons_iff in FW. destruct FW as [F1 F2]. cbn [fst snd] in F1.
    split; [cbn [fst snd]; lia| apply IH; exact F2].
  Qed.
End Flag.

Section Arm8C.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.
  Hypothesis dsethdr_siteO_r2 : dsethdr_siteO_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis TW : towrite_stmt.
  Hypothesis cstr_siteG_r2 : forall R, cstr_siteG_r2_stmt R hp.
  #[local] Abbreviation A8K := (a8K librep hp).
  #[local] Abbreviation A8K_STORE := (a8K_storeO librep hp LR_FRAME).
  #[local] Abbreviation A8K_NEXT := (a8K_next librep hp).
  #[local] Abbreviation TAIL := (dhdr_tail librep hp LR_FRAME LR_VM acct_post_generic_r2 dsethdr_siteO_r2 note_siteG_r2 TW).

  (* ------------------------------------------------------------------- *)
  (** *** the tail, in the bundle's words (11-15 l.149)                   *)
  (* ------------------------------------------------------------------- *)
  Lemma dhdr_seth : forall (F : actxP) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc)
      (LA0 : list block) (bD : DS) (pre : list block)
      (slot : N) (hn hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm cm : option (list Z))
      (hb eb nb cb : block) (pe pn pc : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC st mC cC ->
    a8_struct mC (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO ex) (if hcrc then 1 else 0) pe pn pc ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
    hbufO mC pre ex eb pe -> hbufO mC pre nm nb pn -> hbufO mC pre cm cb pc ->
    (ex <> None -> eb <> hb) -> (nm <> None -> nb <> hb /\ (ex <> None -> nb <> eb)) ->
    (cm <> None -> cb <> hb /\ (ex <> None -> cb <> eb) /\ (nm <> None -> cb <> nb)) ->
    (forall l, nm = Some l -> In 0 l) -> (forall l, cm = Some l -> In 0 l) -> frm0 fc ->
    implM psegs (a8_tailMO slot hn ds1 z1 hn1 rw (a8_gzhO text time os xf hcrc ex nm cm) dC) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 8%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 8%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 (blk_addr hb)) (Z_to_bv 64 (blk_addr hb + 16)) x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 8)
               (Z_to_bv 64 pv) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 rw)
               (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 P8_SETH) fc None mC (seg_rom psegs)).
  Proof using LR_FRAME LR_VM acct_post_generic_r2 dsethdr_siteO_r2 note_siteG_r2 TW.
    intros F d dC m mC st cC LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm cm hb eb nb cb pe pn pc FR fc
           y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK K STR TR OSR XFR HBE HBN HBC DE DN DC NULN NULC FRM.
    destruct K as (MC & DI & MF & SLT & NTH & PWSL & USED & WBE & RWR & INhb & HBS & BD & PRA).
    destruct STR as (S1 & S2 & S3 & S4).
    assert (XLR : 0 <= xlenO ex < 2^16).
    { revert HBE. unfold hbufO, xlenO. destruct ex as [l|]; intros HBE0; [| lia].
      destruct HBE0 as (_ & _ & _ & _ & _ & LN). zl8h LN. zl8g. lia. }
    set (g := a8_gzhO text time os xf hcrc ex nm cm).
    assert (E1 : gzh_time g = time) by reflexivity. assert (E2 : gzh_extra_len g = xlenO ex) by reflexivity.
    assert (E3 : gzh_extra_max g = 0) by reflexivity. assert (E4 : gzh_name_max g = 0) by reflexivity.
    assert (E5 : gzh_comm_max g = 0) by reflexivity. assert (E6 : gzh_text g = if text then 1 else 0) by reflexivity.
    assert (E7 : gzh_xflags g = Z.of_N xf) by reflexivity. assert (E8 : gzh_os g = Z.of_N os) by reflexivity.
    assert (E9 : gzh_hcrc g = if hcrc then 1 else 0) by reflexivity. assert (E10 : gzh_done g = 0) by reflexivity.
    assert (FITS : hdr_fitsO g).
    { unfold hdr_fitsO. rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10.
      repeat split; try lia; first [destruct text; lia | destruct hcrc; lia]. }
    assert (XL31 : 0 <= gzh_extra_len g < 2^31) by (rewrite E2; lia).
    assert (HC31 : 0 <= gzh_hcrc g < 2^31) by (rewrite E9; destruct hcrc; lia).
    eapply (TAIL F d dC m mC st cC LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv g hb eb nb cb pe pn pc FR fc);
      [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC | exact DI | exact MF | exact SLT | exact NTH | exact PWSL
      | exact USED | exact WBE | exact RWR | exact INhb | exact HBS | exact S1 | exact S2 | exact S3 | exact S4
      | reflexivity | reflexivity | reflexivity | reflexivity | exact FITS | exact XL31 | exact HC31
      | split; [exact NULN| exact NULC] | exact (a8_gzh_xlenO text time os xf hcrc ex nm cm)
      | exact HBE | exact HBN | exact HBC | exact DE | exact DN | exact DC
      | exact BD | exact PRA | exact FRM ].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** from the comment's return address (11-15 l.207)                 *)
  (* ------------------------------------------------------------------- *)
  (** +0x3a74: a0 = the comment's pointer [q] (0: none): sd a0,72(s0) ; then the tail *)
  Lemma dhdr_comm_fin : forall (F : actxP) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc)
      (LA0 : list block) (bD : DS) (pre : list block)
      (slot : N) (hn hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm cm : option (list Z))
      (hb eb nb cb : block) (pe pn q : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC st mC cC ->
    a8_struct mC (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO ex) (if hcrc then 1 else 0) pe pn 0 ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
    hbufO mC pre ex eb pe -> hbufO mC pre nm nb pn -> hbufO mC pre cm cb q ->
    (ex <> None -> eb <> hb) -> (nm <> None -> nb <> hb /\ (ex <> None -> nb <> eb)) ->
    (cm <> None -> cb <> hb /\ (ex <> None -> cb <> eb) /\ (nm <> None -> cb <> nb)) ->
    (forall l, nm = Some l -> In 0 l) -> (forall l, cm = Some l -> In 0 l) -> frm0 fc ->
    implM psegs (a8_tailMO slot hn ds1 z1 hn1 rw (a8_gzhO text time os xf hcrc ex nm cm) dC) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 8%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 8%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 (blk_addr hb)) (Z_to_bv 64 (blk_addr hb + 16)) (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 8)
               (Z_to_bv 64 pv) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 rw)
               (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 P8_RET_C2) fc None mC (seg_rom psegs)).
  Proof using LR_FRAME LR_VM acct_post_generic_r2 dsethdr_siteO_r2 note_siteG_r2 TW.
    intros F d dC m mC st cC LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm cm hb eb nb cb pe pn q FR fc
           y1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK K STR TR OSR XFR HBE HBN HBC DE DN DC NULN NULC FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof K as (MC & DI & MF & SLT & NTH & PWSL & USED & WBE & RWR & INhb & HBS & BD & PRA).
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & [ELA LRX] & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    subst LA.
    destruct (pre_rangeO st (ac_lb F) pre LA0 LBL mC hb HP INhb) as (RH1 & RH3 & RH4 & RH5).
    pose proof STR as (S1 & S2 & S3 & S4).
    assert (PC : d_pc dC <= d_fe dC) by (pose proof (vw_cur _ WF) as X; lia).
    apply implM_prefix'.
    eapply (dh_c1 _ (ac_sp F) (blk_addr hb) q pe (xlenO ex) pn 0 cC mC FR fc);
      [ lia | lia | exact RH1 | clear - RH4 HBS CE ALO AL; lia | exact V | exact MEMI | exact S2 |].
    intros m3 V3 MID3 MI3 MU3 WM3.
    apply evt_done.
    assert (K3 : A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC st m3 cC).
    { eapply (A8K_STORE F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC dC st mC m3 cC cC [(blk_addr hb + 72, blk_addr hb + 80)]);
        first [ exact AOK | exact K | exact MU3 | exact WM3 | exact MI3 | exact V3 | exact REL | exact WF | exact DI
              | exact (mf_refl 0 dC ltac:(lia) PC) | exact (dkeep_refl dC) | reflexivity
              | (unfold wsA; constructor; [right; exists hb; cbn [fst snd]; split; [exact INhb| lia]| constructor]) ]. }
    assert (STR3 : a8_struct m3 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO ex) (if hcrc then 1 else 0) pe pn q).
    { split; [eapply rw_cells_transport; [exact S1| exact MU3| exact WM3| cbn; lia]|].
      split; [exact MID3|].
      split; [eapply rw_cells_transport; [exact S3| exact MU3| exact WM3| cbn; lia]|].
      eapply rw_cells_transport; [exact S4| exact MU3| exact WM3| cbn; lia]. }
    assert (HBE3 : hbufO m3 pre ex eb pe)
      by (eapply (hbufO_storeO st (ac_lb F) pre LA0 LBL mC m3 ex eb pe hb); [exact HP| exact INhb| exact DE| | | exact MU3| exact WM3| exact HBE]; lia).
    assert (HBN3 : hbufO m3 pre nm nb pn)
      by (eapply (hbufO_storeO st (ac_lb F) pre LA0 LBL mC m3 nm nb pn hb); [exact HP| exact INhb| intros X; exact (proj1 (DN X))| | | exact MU3| exact WM3| exact HBN]; lia).
    assert (HBC3 : hbufO m3 pre cm cb q)
      by (eapply (hbufO_storeO st (ac_lb F) pre LA0 LBL mC m3 cm cb q hb); [exact HP| exact INhb| intros X; exact (proj1 (DC X))| | | exact MU3| exact WM3| exact HBC]; lia).
    eapply (dhdr_seth F d dC m m3 st cC LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm cm hb eb nb cb pe pn q FR fc);
      [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K3 | exact STR3 | exact TR | exact OSR | exact XFR
      | exact HBE3 | exact HBN3 | exact HBC3 | exact DE | exact DN | exact DC | exact NULN | exact NULC | exact FRM ].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** the comment (11-15 l.273)                                       *)
  (* ------------------------------------------------------------------- *)
  (** +0x3784: a0 = the reservoir's bit count (not 0): the comment flag ; dsl_cstr(V) ; the store ; the tail *)
  Lemma dhdr_comm : forall (F : actxP) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc)
      (LA0 : list block) (bD : DS) (pre : list block)
      (slot : N) (hn hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm : option (list Z))
      (hb eb nb : block) (pe pn : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC st mC cC ->
    mv_nbits cC <> 0 ->
    a8_struct mC (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO ex) (if hcrc then 1 else 0) pe pn 0 ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
    hbufO mC pre ex eb pe -> hbufO mC pre nm nb pn ->
    (ex <> None -> eb <> hb) -> (nm <> None -> nb <> hb /\ (ex <> None -> nb <> eb)) ->
    (forall l, nm = Some l -> In 0 l) -> frm0 fc ->
    implM psegs (a8_cMO slot hn ds1 z1 hn1 rw text time os xf hcrc ex nm dC) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 8%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 8%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 (blk_addr hb)) (Z_to_bv 64 (blk_addr hb + 16)) (Z_to_bv 64 (mv_nbits cC)) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 8)
               (Z_to_bv 64 pv) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 rw)
               (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 P8_CMF) fc None mC (seg_rom psegs)).
  Proof using LR_FRAME LR_VM acct_post_generic_r2 dsethdr_siteO_r2 note_siteG_r2 TW cstr_siteG_r2.
    intros F d dC m mC st cC LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm hb eb nb pe pn FR fc
           y1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK K NZ STR TR OSR XFR HBE HBN DE DN NULN FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof K as (MC & DI & MF & SLT & NTH & PWSL & USED & WBE & RWR & INhb & HBS & BD & PRA).
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & [ELA LRX] & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    subst LA.
    destruct (flag_stepO hp F dC cC REL WF DI NZ) as (FV & FREL & FWF & FKEEP & FDI & FMF & FOK & FBR).
    (* ==== the model's flag ==== *)
    unfold a8_cMO.
    eapply (implMD_run_bind DslPrimD.dsl_flag PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|]. cbv beta.
    set (dF := snd (PA_model.flagD dC)) in *.
    set (c1 := set_bits cC (Z.shiftr (mv_bits cC) 1) (mv_nbits cC + -1)) in *.
    assert (STEP : forall m1, VAT psegs m1 (ac_sp F + 520) c1 -> mem_inv psegs m1 ->
                     munch [(ac_sp F + 520 + 576, ac_sp F + 520 + 584)] mC m1 -> wmono psegs mC m1 ->
                     A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dF st m1 c1
                     /\ a8_struct m1 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO ex) (if hcrc then 1 else 0) pe pn 0
                     /\ hbufO m1 pre ex eb pe /\ hbufO m1 pre nm nb pn).
    { intros m1 V1 MI1 MU1 WM1.
      assert (KV : forall b A0 cs, In b pre -> rw_cells psegs mC A0 cs -> blk_addr b <= A0 ->
                     A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegs m1 A0 cs).
      { eapply (keepb_vO F st pre LA0 LBL mC m1 _ AOK HP MU1 WM1). constructor; [cbn [fst snd]; lia| constructor]. }
      split.
      { eapply (A8K_STORE F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC dF st mC m1 cC c1 [(ac_sp F + 520 + 576, ac_sp F + 520 + 584)]);
          first [ exact AOK | exact K | exact MU1 | exact WM1 | exact MI1 | exact V1 | exact FREL | exact FWF | exact FDI | exact FMF | exact FKEEP
                | reflexivity | (unfold wsA; constructor; [left; cbn [fst snd]; lia| constructor]) ]. }
      split; [exact (a8_struct_keepO mC m1 hb _ _ _ _ _ _ _ _ _ HBS STR (fun A0 cs => KV hb A0 cs INhb))|].
      split; [exact (hbufO_keepO mC m1 pre pre ex eb pe HBE (fun x H => H) KV)|].
      exact (hbufO_keepO mC m1 pre pre nm nb pn HBN (fun x H => H) KV). }
    apply implM_prefix'.
    eapply (dh_c0 _ (ac_sp F) cC mC FR fc); [lia| lia| exact V| exact FOK| exact NZ| exact MEMI| |].
    - (* ===== no comment: the tail at once ===== *)
      intros m1 y10 y11 y12 FZ V1 MI1 MU1 WM1.
      destruct (STEP m1 V1 MI1 MU1 WM1) as (K1 & STR1 & HBE1 & HBN1).
      rewrite FZ in FV. revert FV. destruct (fst (PA_model.flagD dC)); intros FV; [cbn in FV; lia|].
      apply evt_done. cbv beta iota.
      eapply (implMD_run_bind _ (fun d0 : DS => (@None (list Z), d0))); [intros st0; reflexivity|]. cbv beta. cbn [fst snd].
      eapply (dhdr_seth F d dF m m1 st c1 LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm None hb eb nb hb pe pn 0 FR fc);
        [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K1 | exact STR1 | exact TR | exact OSR | exact XFR
        | exact HBE1 | exact HBN1 | exact eq_refl | exact DE | exact DN | intros X; exfalso; apply X; reflexivity
        | exact NULN | intros l X; discriminate X | exact FRM ].
    - (* ===== a comment: dsl_cstr(V) ===== *)
      intros m1 y11 y12 FNZ V1 MI1 MU1 WM1.
      destruct (STEP m1 V1 MI1 MU1 WM1) as (K1 & STR1 & HBE1 & HBN1).
      assert (FB1 : Z.land (mv_bits cC) 1 = 1) by (clear - FBR FNZ; lia).
      rewrite FB1 in FV. revert FV. destruct (fst (PA_model.flagD dC)); intros FV; [| cbn in FV; lia].
      apply evt_done. cbv beta iota.
      pose proof K1 as (MC1 & DI1 & MF1 & _ & _ & _ & _ & _ & _ & _ & _ & BD1 & _).
      eapply implMD_bind.
      { eapply (cstr_pinO librep hp LR_FRAME cstr_siteG_r2 F dF st m1 c1 LA0 bD pre FR fc);
          [exact AOK| exact MC1| exact DI1| exact FRM]. }
      intros o d2 st2 ms2 PO. cbv beta.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & c2 & -> & MF2 & DI2 & EH2 & EB2 & ENB2 & EPW2 & TRC & PR2 & KEEPB & CASE).
      cbn [fst snd] in MF2, DI2, EH2, CASE.
      rewrite (ret_pc_even P8_RET_C2) by (unfold P8_RET_C2; cbn; lia).
      unfold wz in *.
      assert (STR2 : a8_struct m2 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO ex) (if hcrc then 1 else 0) pe pn 0)
        by exact (a8_struct_keepO m1 m2 hb _ _ _ _ _ _ _ _ _ HBS STR1 (fun A0 cs => KEEPB hb A0 cs INhb)).
      assert (BD2 : a8_bands F m2 hnv) by exact (a8_bands_siteO F m1 m2 hnv AOK BD1 TRC PR2).
      assert (PRW : presP F (winArmP F) m1 m2) by exact (presP_weakenO F (winVP F) (winArmP F) m1 m2 (winVP_armO F) PR2).
      destruct o as [bs|]; cbv beta iota in CASE.
      + (* granted: the string in the payload of the new block *)
        destruct CASE as (nbk & EA0 & MC2 & NIN & NSZ & CELLS & LEN & BYTES & NUL). subst a0.
        assert (K2 : A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb (nbk :: pre) d2 st2 m2 c2)
          by exact (A8K_NEXT F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre (nbk :: pre) dF d2 st st2 m1 m2 c1 c2
                      K1 MC2 DI2 MF2 EH2 EPW2 (fun b H => or_intror H) BD2 PRW).
        assert (HBE2 : hbufO m2 (nbk :: pre) ex eb pe) by exact (hbufO_keepO m1 m2 pre (nbk :: pre) ex eb pe HBE1 (fun x H => or_intror H) KEEPB).
        assert (HBN2 : hbufO m2 (nbk :: pre) nm nb pn) by exact (hbufO_keepO m1 m2 pre (nbk :: pre) nm nb pn HBN1 (fun x H => or_intror H) KEEPB).
        assert (HBC2 : hbufO m2 (nbk :: pre) (Some bs) nbk (blk_addr nbk + 16)).
        { unfold hbufO. split; [left; reflexivity|]. split; [reflexivity|].
          split; [rewrite NSZ; zl8g; lia|]. split; [exact CELLS|].
          split; [exact BYTES|]. zl8h LEN. zl8g. lia. }
        assert (NHB : nbk <> hb) by (intros E; apply NIN; rewrite E; exact INhb).
        eapply (dhdr_comm_fin F d d2 m m2 st2 c2 LA0 bD (nbk :: pre) slot hn hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm (Some bs)
                  hb eb nb nbk pe pn (blk_addr nbk + 16) FR fc);
          [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K2 | exact STR2 | exact TR | exact OSR | exact XFR
          | exact HBE2 | exact HBN2 | exact HBC2 | exact DE | exact DN
          | intros _; split; [exact NHB|]; split
          | exact NULN | intros l X; injection X as <-; exact NUL | exact FRM ].
        * intros EX E. apply NIN. rewrite E. revert HBE1. unfold hbufO. destruct ex as [l|]; [intros (Hb & _); exact Hb| congruence].
        * intros NX E. apply NIN. rewrite E. revert HBN1. unfold hbufO. destruct nm as [l|]; [intros (Hb & _); exact Hb| congruence].
      + (* refused: no comment *)
        destruct CASE as (EA0 & MC2). subst a0.
        assert (K2 : A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre d2 st2 m2 c2)
          by exact (A8K_NEXT F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre pre dF d2 st st2 m1 m2 c1 c2
                      K1 MC2 DI2 MF2 EH2 EPW2 (fun b H => H) BD2 PRW).
        assert (HBE2 : hbufO m2 pre ex eb pe) by exact (hbufO_keepO m1 m2 pre pre ex eb pe HBE1 (fun x H => H) KEEPB).
        assert (HBN2 : hbufO m2 pre nm nb pn) by exact (hbufO_keepO m1 m2 pre pre nm nb pn HBN1 (fun x H => H) KEEPB).
        eapply (dhdr_comm_fin F d d2 m m2 st2 c2 LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm None
                  hb eb nb hb pe pn 0 FR fc);
          [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K2 | exact STR2 | exact TR | exact OSR | exact XFR
          | exact HBE2 | exact HBN2 | exact eq_refl | exact DE | exact DN | intros X; exfalso; apply X; reflexivity
          | exact NULN | intros l X; discriminate X | exact FRM ].
  Qed.
End Arm8C.
