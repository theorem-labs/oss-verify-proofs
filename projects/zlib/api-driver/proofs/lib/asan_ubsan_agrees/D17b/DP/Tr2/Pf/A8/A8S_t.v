(*                       r2 PLAIN ARM 8, STAGE T, THE TAIL,                 11-15 text                           (dhdr_tail;
         ; w2 plain source) to the r2 frame and the FREE librep (R7). From target_run+0x3a78 (the struct filled, its three
   optional buffers granted and stored, the relation PINNED: A8P_pin.rpinE) to the arm's post:
     the model's hd_new g ; deflateSetHeader_m ; hstore slot  = ONE site on r2 (sites/dsethdr_siteO_r2, the     's word       
       (3)): 11-15's three steps HDNEW + ZD2.zd2_setheader + P_dhdrO_refile.refile_def_out_zG;
     the note "def_header wb=%d xlen=%u name=%d comm=%d hcrc=%d rw=%d rc=%d\n" (A8M_xn.dh_j0, then sites/note_siteG_r2 with
       rc as the stack word at 0(sp));
     s11 := (rc != 0) (A8M_xn.dh_j1) and the exit (A8S_x.dhdr_exit).
   r2 registers at +0x3a78: s0 = the struct's block, s1 = the struct, s3 = 8, s4 = the stream, s5 = 1, s6 = cfg,
   s7 = &V.h[16], s8 = rewound, s9 = basis, s10 = cfg_len (11-15: s0 = struct, s8 = block, s4 = rewound, s5 = stream).
   Local copies (   , 11-15 names): hdr_line8 .. hdr_line8_bytes, o01, rc_ok8, vm_wf_sd_tO, dinv_sd_tO, mf_sd_tO,
   implMD_hd_new8, hdr_cells_of_partsO (P_dhdrO_tail.v l.77-175); rw_catO, rw_bandO (P_dhdrO_e.v l.72-82); hstore_mf0
   (D17b/DslSpec/ArmGrowP, as r2 P_A22_proof l.427 carries it).
   SECTION HYPOTHESES: LR_FRAME, LR_VM (arm_machP lr_frame / lr_vm,    ; 11-15 l.183-193 the six representation laws);
   acct_post_generic_r2 (A8S_x); dsethdr_siteO_r2 (sites/dsethdr_siteO_r2.v; 11-15 l.195 ZD2 + l.196 HDNEW + the re-file);
   note_siteG_r2 (sites/note_siteG_r2.v; 11-15 A_noteGO.note_siteG); TW : towrite_stmt (11-15 l.194). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A8_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag PA_model PA_lib PA_fr_lib PA_minv PA_hnO PA_mut PA_zsite P_take P_infO_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require P_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2 note_siteG_r2 LibRepPin_r2 LibRepDef_r2 HdNew_r2
     dsethdr_siteO_r2 dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2 cstr_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.A8 Require Import A8M_head A8M_mem A8M_xn A8_model A8_defs A8S_x A8P_pin A8P_site.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the note's line (11-15 l.77-110, word for word)                   *)
(* ===================================================================== *)
Definition hdr_line8 (wb xlen nm cm hcrc rw rcv : Z) : list Z :=
  s"def_header wb=" ++ sdecZ wb ++ s" xlen=" ++ udecZ xlen ++ s" name=" ++ sdecZ nm ++ s" comm=" ++ sdecZ cm
  ++ s" hcrc=" ++ sdecZ hcrc ++ s" rw=" ++ sdecZ rw ++ s" rc=" ++ sdecZ rcv ++ nl.

Lemma hdr_line8_renders : forall wb xlen nm cm hcrc rw rcv,
  -2^31 <= wb < 2^31 -> 0 <= xlen < 2^32 -> -2^31 <= nm < 2^31 -> -2^31 <= cm < 2^31 -> -2^31 <= hcrc < 2^31 ->
  -2^31 <= rw < 2^31 -> -2^31 <= rcv < 2^31 ->
  renders ZF_def_header_wb [PA_i wb; PA_u xlen; PA_i nm; PA_i cm; PA_i hcrc; PA_i rw; PA_i rcv] (hdr_line8 wb xlen nm cm hcrc rw rcv).
Proof. intros. unfold hdr_line8, nl. apply A8_zlines.zline_def_header; assumption. Qed.

Lemma hdr_line8_len : forall wb xlen nm cm hcrc rw rcv, 1 <= zlength (hdr_line8 wb xlen nm cm hcrc rw rcv) <= 239.
Proof.
  intros. unfold hdr_line8, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length wb) as L1. pose proof (udecZ_length xlen) as L2. pose proof (sdecZ_length nm) as L3.
  pose proof (sdecZ_length cm) as L4. pose proof (sdecZ_length hcrc) as L5. pose proof (sdecZ_length rw) as L6.
  pose proof (sdecZ_length rcv) as L7. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6, L7.
  generalize dependent (sdecZ wb). generalize dependent (udecZ xlen). generalize dependent (sdecZ nm).
  generalize dependent (sdecZ cm). generalize dependent (sdecZ hcrc). generalize dependent (sdecZ rw).
  generalize dependent (sdecZ rcv). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma hdr_line8_bytes : forall wb xlen nm cm hcrc rw rcv, Forall (fun ch => 0 <= ch < 256) (hdr_line8 wb xlen nm cm hcrc rw rcv).
Proof.
  intros. unfold hdr_line8, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Definition o01 (o : option (list Z)) : Z := match o with Some _ => 1 | None => 0 end.

Lemma rc_ok8 : forall r, (if r =? 0 then 0 else 1) = rc_okZ r.
Proof. intros r. unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. reflexivity. Qed.

(* ===================================================================== *)
(** ** the model's state under a new header table (11-15 l.115-149)      *)
(* ===================================================================== *)
Lemma vm_wf_sd_tO : forall (d : DS) t, vm_wf d -> vm_wf (sd_t d t).
Proof. intros d t W. destruct W. constructor; assumption. Qed.
Lemma dinv_sd_tO : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof.
  intros d t D. destruct D as [W L A H0 B Ids].
  constructor; [apply vm_wf_sd_tO; exact W| exact L| exact A| exact H0| exact B| exact Ids].
Qed.
Lemma mf_sd_tO : forall k (d d' : DS) t, mf k d d' -> mf k d (sd_t d' t).
Proof. intros k d d' t M. destruct M. constructor; assumption. Qed.
Lemma hstore_mf0 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** [hd_new] files the record under the table's next id: no machine step *)
Lemma implMD_hd_new8 : forall {B} (g : gz_header) (k : Z -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k (zt_next_hid (d_t d)) (sd_t d (snd (zt_new_head (d_t d) g)))) st Q ms ->
  implM psegs (bindD (ZArmsGen.hd_new g) k d) st Q ms.
Proof.
  intros B g k d st Q ms H. unfold ZArmsGen.hd_new.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (zt_next_hid (d_t d), sd_t d (snd (zt_new_head (d_t d) g))) /\ s' = st /\ ms' = ms).
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget.
    apply implMD_pure_bind. cbn [fst snd].
    destruct (zt_new_head (d_t d) g) as [id t'] eqn:E.
    assert (EI : zt_next_hid (d_t d) = id) by exact (f_equal fst E).
    rewrite <- EI. cbv beta iota. cbn [snd].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput.
    apply implMD_modify_bind. cbv beta.
    apply implMD_ret. apply evt_done. split; [reflexivity|]. split; reflexivity.
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.

(* ===================================================================== *)
(** ** cells                                                             *)
(* ===================================================================== *)
Local Ltac at8 H :=
  lazymatch type of H with
  | rw_cells _ _ ?a _ => lazymatch goal with |- rw_cells _ _ ?b _ => replace b with a by lia; exact H end
  end.

Lemma hdr_cells_of_partsO : forall m A (g : gz_header) pe pn pc,
  rw_cells psegs m (A + 16) [C4 (Z_to_bv 64 (gzh_text g)); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 (gzh_time g));
                             C4 (Z_to_bv 64 (gzh_xflags g)); C4 (Z_to_bv 64 (gzh_os g))] ->
  rw_cells psegs m (A + 40) (midT pe (gzh_extra_len g) pn pc) ->
  rw_cells psegs m (A + 84) [C4 (Z_to_bv 64 (gzh_hcrc g))] ->
  rw_cells psegs m (A + 88) [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)] ->
  gzh_extra_max g = 0 -> gzh_name_max g = 0 -> gzh_comm_max g = 0 -> gzh_done g = 0 ->
  hdr_cellsO m (A + 16) g pe pn pc.
Proof.
  intros m A g pe pn pc H1 H2 H3 H4 E1 E2 E3 E4.
  destruct (hdr_scalars _ _ _ _ _ _ H1) as (S1 & S2 & S3 & S4).
  destruct (midT_fields _ _ _ _ _ _ H2) as (M1 & M2 & M3 & M4 & M5 & M6 & M7).
  pose proof (hdr_done _ _ H4) as D.
  unfold hdr_cellsO. rewrite E1, E2, E3, E4.
  split; [at8 S1|]. split; [at8 S2|]. split; [at8 S3|]. split; [at8 S4|]. split; [at8 M1|]. split; [at8 M2|].
  split; [at8 M3|]. split; [at8 M4|]. split; [at8 M5|]. split; [at8 M6|]. split; [at8 M7|]. split; [at8 H3|]. at8 D.
Qed.

(** two adjacent cell runs are one; a run is one byte cell of its size (11-15 P_dhdrO_e.v l.72, l.77) *)
Lemma rw_catO : forall m A A2 cs1 cs2, rw_cells psegs m A cs1 -> rw_cells psegs m A2 cs2 -> A2 = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegs m A (cs1 ++ cs2).
Proof. intros m A A2 cs1 cs2 R1 R2 E. subst A2. apply (proj2 (rw_cells_app psegs m A cs1 cs2)). split; assumption. Qed.
Lemma rw_bandO : forall m A cs N, rw_cells psegs m A cs -> cells_size cs = N -> exists bs, rw_cells psegs m A [CB N bs].
Proof.
  intros m A cs N R E.
  assert (R' : rw_cells psegs m A ([] ++ cs ++ [])) by (cbn [app]; rewrite app_nil_r; exact R).
  pose proof (rw_cells_merge psegs m A [] cs [] R') as Y. cbn [app] in Y. rewrite E in Y. eexists. exact Y.
Qed.

(** cells whose bytes a step left as they were (the dsethdr site's [pre] clause) *)
Lemma rw_cells_eqO : forall (m m' : mem) A cs, rw_cells psegs m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a)) -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf HB] HW0] EQ. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi by exact Hwf.
    rewrite (EQ (A + Z.of_nat i)) by lia. reflexivity.
  - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    pose proof (W2 i Hi) as X. unfold wview in *. rewrite (EQ (A + i)) by lia. exact X.
Qed.

Section Arm8T.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.
  Hypothesis dsethdr_siteO_r2 : dsethdr_siteO_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis TW : towrite_stmt.
  #[local] Abbreviation RPIN := (rpinE librep).

  (** +0x3a78: deflateSetHeader (with hd_new and the re-file) ; the note ; s11 := (rc != 0) ; the exit *)
  Lemma dhdr_tail : forall (F : actxP) (d dT : DS) (m mT : mem) (st : PState) (cT : vmc)
      (LA0 : list block) (bD : DS) (pre : list block)
      (slot : N) (hn hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (g : gz_header) (hb eb nb cb : block) (pe pn pcm : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc (RPIN LA0 bD pre) hp F dT st mT cT -> dinv dT -> mf 6 d dT ->
    (slot < 16)%N ->
    nthN slot (d_h dT) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} -> nthN slot (pws cT) 0 = pv ->
    Z.land hn1 DEF_USED = 0 \/ WB_OF hn1 <= 15 ->
    WB_OF hnv = WB_OF hn -> -2^31 <= rw < 2^31 ->
    In hb pre -> blk_size hb = 96 ->
    rw_cells psegs mT (blk_addr hb + 16) [C4 (Z_to_bv 64 (gzh_text g)); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 (gzh_time g));
                                           C4 (Z_to_bv 64 (gzh_xflags g)); C4 (Z_to_bv 64 (gzh_os g))] ->
    rw_cells psegs mT (blk_addr hb + 40) (midT pe (gzh_extra_len g) pn pcm) ->
    rw_cells psegs mT (blk_addr hb + 84) [C4 (Z_to_bv 64 (gzh_hcrc g))] ->
    rw_cells psegs mT (blk_addr hb + 88) [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)] ->
    gzh_extra_max g = 0 -> gzh_name_max g = 0 -> gzh_comm_max g = 0 -> gzh_done g = 0 ->
    hdr_fitsO g -> 0 <= gzh_extra_len g < 2^31 -> 0 <= gzh_hcrc g < 2^31 ->
    ZtInvU.hdr_nul g -> ZtInvU.hdr_xlen g ->
    hbufO mT pre (gzh_extra g) eb pe -> hbufO mT pre (gzh_name g) nb pn -> hbufO mT pre (gzh_comment g) cb pcm ->
    (gzh_extra g <> None -> eb <> hb) ->
    (gzh_name g <> None -> nb <> hb /\ (gzh_extra g <> None -> nb <> eb)) ->
    (gzh_comment g <> None -> cb <> hb /\ (gzh_extra g <> None -> cb <> eb) /\ (gzh_name g <> None -> cb <> nb)) ->
    a8_bands F mT hnv -> presP F (winArmP F) m mT -> frm0 fc ->
    implM psegs (a8_tailMO slot hn ds1 z1 hn1 rw g dT) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 8%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 8%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 (blk_addr hb)) (Z_to_bv 64 (blk_addr hb + 16)) x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 8)
               (Z_to_bv 64 pv) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 rw)
               (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 P8_SETH) fc None mT (seg_rom psegs)).
  Proof using LR_FRAME LR_VM acct_post_generic_r2 dsethdr_siteO_r2 note_siteG_r2 TW.
    intros F d dT m mT st cT LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv g hb eb nb cb pe pn pcm FR fc
           y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK MCT DIT MFT SLT NTH PWSL USED WBE RWR INhb HBS HS1 HMID HHC HDN
           EXM ENM ECM EDN HFITS XLR HCR HNUL HXLEN HBE HBN HBC DE DN DC BDT PRAT FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    destruct MCT as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & [ELA [L4 LP]] & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    subst LA.
    destruct (pin_inv librep LA0 bD pre mT dT (pws cT) LBL LP) as (EAR & EHb & ETb & EBb & LRb).
    (* ---- the struct's block ---- *)
    assert (INhbL : In hb (ac_lb F ++ (pre ++ LA0) ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact INhb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INhbL) as (RH1 & RH2 & RH3 & RH4 & RH5).
    assert (HCELLS : hdr_cellsO mT (blk_addr hb + 16) g pe pn pcm) by (apply hdr_cells_of_partsO; assumption).
    (* ---- the two pointers the note tests ---- *)
    assert (PNF : 0 <= pn < 2^64 /\ (if pn =? 0 then 0 else 1) = o01 (gzh_name g)).
    { revert HBN. unfold hbufO, o01. destruct (gzh_name g) as [l|]; intros HBN0.
      - destruct HBN0 as (Hb & Ep & Sz & _).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                      ltac:(apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
        assert (PNZ : pn <> 0) by (clear - Ep Q1; lia). apply Z.eqb_neq in PNZ. rewrite PNZ.
        split; [clear - Ep Sz Q1 Q4 AH; lia| reflexivity].
      - rewrite HBN0. split; [lia| reflexivity]. }
    assert (PCM : 0 <= pcm < 2^64 /\ (if pcm =? 0 then 0 else 1) = o01 (gzh_comment g)).
    { revert HBC. unfold hbufO, o01. destruct (gzh_comment g) as [l|]; intros HBC0.
      - destruct HBC0 as (Hb & Ep & Sz & _).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                      ltac:(apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
        assert (PCZ : pcm <> 0) by (clear - Ep Q1; lia). apply Z.eqb_neq in PCZ. rewrite PCZ.
        split; [clear - Ep Sz Q1 Q4 AH; lia| reflexivity].
      - rewrite HBC0. split; [lia| reflexivity]. }
    assert (WBR : -2^31 <= WB_OF hn < 2^31).
    { unfold WB_OF, WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound hn (2^8) ltac:(lia)) as X. clear - X. lia. }
    assert (NMR : -2^31 <= o01 (gzh_name g) < 2^31) by (unfold o01; destruct (gzh_name g); lia).
    assert (CMR : -2^31 <= o01 (gzh_comment g) < 2^31) by (unfold o01; destruct (gzh_comment g); lia).
    assert (XLR32 : 0 <= gzh_extra_len g < 2^32) by (clear - XLR; lia).
    assert (HCRi : -2^31 <= gzh_hcrc g < 2^31) by (clear - HCR; lia).
    (* ==== the model: hd_new ; deflateSetHeader_m ; hstore ==== *)
    unfold a8_tailMO. apply implMD_hd_new8. cbv beta.
    set (hid := zt_next_hid (d_t dT)) in *.
    set (t' := snd (zt_new_head (d_t dT) g)) in *.
    destruct (deflateSetHeader_m ds1 hid) as [ds2 rcz] eqn:ESH. cbv beta iota.
    unfold hstore. apply implMD_modify_bind. cbv beta.
    assert (ED6 : dsethdr_d dT g slot z1 ds1 hn1
                  = sd_h (sd_t dT t') (set_nthN slot (d_h (sd_t dT t')) {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |})).
    { unfold dsethdr_d, def_slot_set, dsethdr_hid. change (fst (zt_new_head (d_t dT) g)) with hid. rewrite ESH. reflexivity. }
    assert (ERC : dsethdr_rc dT g ds1 = rcz).
    { unfold dsethdr_rc, dsethdr_hid. change (fst (zt_new_head (d_t dT) g)) with hid. rewrite ESH. reflexivity. }
    set (d6 := sd_h (sd_t dT t') (set_nthN slot (d_h (sd_t dT t')) {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |})) in *.
    assert (MF6 : mf 6 d d6).
    { assert (MFT' : mf 6 d (sd_t dT t')) by (apply mf_sd_tO; exact MFT).
      replace 6 with (6 + 0) by reflexivity. eapply mf_trans; [exact MFT'| eapply hstore_mf0; exact MFT'| lia| lia]. }
    assert (PCF6 : d_pc d6 <= d_fe d6) by (pose proof (mf_pc _ _ _ MF6); pose proof (mf_fe _ _ _ MF6); lia).
    assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF6) as OBX; clear - OBX RM3; lia).
    (* ==== +0x3a78: deflateSetHeader(strm, head), the combined site ==== *)
    pose proof (dsethdr_siteO_r2 F dT bD st mT cT LA0 pre LBL errv g hb eb nb cb pe pn pcm slot z1 ds1 hn1) as SITE.
    rewrite PWSL in SITE.
    apply implM_prefix'.
    eapply (dh_i0 _ (ac_sp F) mT FR fc).
    eapply evt_cut.
    { eapply SITE; clear SITE;
        [ exact AOK | exact V | exact REL | exact WF | exact BAND | exact CH | exact SCR | exact HP
        | exact EAR | exact EHb | exact ETb | exact EBb | exact LRb
        | exact AEF | exact SO | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3 | exact ERR | exact UP | exact UR
        | exact MEMI | exact ST | exact AUX | exact DIT
        | exact SLT | exact NTH | exact USED
        | exact INhb | exact HBS | exact HCELLS | exact HFITS | exact EXM | exact ENM | exact ECM | exact EDN | exact HNUL | exact HXLEN
        | exact HBE | exact HBN | exact HBC | exact DE | exact DN | exact DC
        | unfold P8_RET_SH; vm_compute; reflexivity | exact FRM ]. }
    intros ms6 PO6. unfold dsethdr_postO in PO6.
    destruct PO6 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc6 & m6 & -> & FRM6 & RCR & MC6 & DI6 & PR56 & KPRE).
    rewrite ERC in RCR |- *. rewrite ED6 in MC6, DI6. fold d6 in MC6, DI6.
    rewrite (ret_pc_even P8_RET_SH) by (unfold P8_RET_SH; cbn; lia).
    unfold wz in *.
    pose proof MC6 as (LA6 & LBL6 & errv6 & V6 & REL6 & WF6 & BAND6 & CH6 & SCR6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & UP6 & UR6 & MEMI6 & ST6 & AUX6).
    (* ---- the struct's two parts the note reads, at m6 (in the block hb of [pre]) ---- *)
    assert (KHB : forall A0 cs, rw_cells psegs mT A0 cs -> blk_addr hb <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr hb + blk_size hb ->
                  rw_cells psegs m6 A0 cs).
    { intros A0 cs RC0 H1 H2. apply (rw_cells_eqO mT m6 A0 cs RC0). intros a Ha. apply KPRE. exists hb. split; [exact INhb| lia]. }
    assert (HMID6 : rw_cells psegs m6 (blk_addr hb + 40) (midT pe (gzh_extra_len g) pn pcm))
      by (apply KHB; [exact HMID| lia| rewrite HBS; unfold midT; cbn [cells_size csize Nat.add]; lia]).
    assert (HHC6 : rw_cells psegs m6 (blk_addr hb + 84) [C4 (Z_to_bv 64 (gzh_hcrc g))])
      by (apply KHB; [exact HHC| lia| rewrite HBS; cbn [cells_size csize Nat.add]; lia]).
    (* ---- the bands at m6 (the site's window is V's) ---- *)
    pose proof (a8_bands_keepVO F mT m6 hnv AOK BDT PR56) as ((scr & B0) & (h0 & B1) & B2 & (h2 & B3) & (loc & B4)).
    pose proof (rw_cells_split_CB psegs m6 (ac_sp F) [] 80 scr [] [8; 72]%nat B0 ltac:(reflexivity)) as SS. cbn [mk_CB_cells app] in SS.
    lazymatch type of SS with rw_cells _ _ _ (CB 8 ?a :: CB 72 ?b :: _) => set (sc0 := a) in SS; set (sc1 := b) in SS end.
    pose proof (rw_cells_cb_words m6 (ac_sp F) [] 1 sc0 [CB 72 sc1] SS) as SS1. cbn [zcells zjunks app map firstn skipn] in SS1. clear SS.
    pose proof (proj1 (rw_cells_app psegs m6 (ac_sp F) [_] [CB 72 sc1]) SS1) as [SC0 SC1]. cbn [cells_size csize Nat.add] in SC1.
    change (Z.of_nat 8) with 8 in SC1. clear SS1.
    (* ==== +0x3a84: s1 := rc ; the note's seven arguments, rc at 0(SPF) ; dsl_note ==== *)
    eapply (dh_j0 _ (ac_sp F) (blk_addr hb) rcz hnv pe (gzh_extra_len g) pn pcm (gzh_hcrc g) _ cT m6 FR fc6);
      [ lia | lia | exact RH1 | clear - RH4 HBS CE ALO AL; lia | exact RCR | exact XLR | exact HCR | exact (proj1 PNF) | exact (proj1 PCM)
      | exact V6 | exact MEMI6 | exact B2 | exact SC0 | exact HMID6 | exact HHC6 |].
    intros m7 V7 RC7 HN7 MID7 HC7 MI7 MU67 WM67.
    rewrite (proj2 PNF), (proj2 PCM), WBE.
    apply evt_done.
    (* ---- the invariant at m7 (one store into the outgoing band) ---- *)
    assert (BAND7 : PCONSTS_any F m7)
      by (eapply pconsts_transport; [exact BAND6| exact MU67| exact WM67| cbn; unfold P_BAND_OFF; lia| cbn; unfold P_PRIME_OFF; lia]).
    assert (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST6| exact MU67| exact WM67| cbn; lia]).
    assert (MC7 : MemInvPc librep hp F d6 st m7 cT).
    { eapply (minvc_step librep hp LR_FRAME LR_VM F d6 d6 st m6 m7 _ cT cT);
        first [ exact AOK| exact MC6| exact MU67| exact WM67| exact MI7| exact V7| exact REL6| exact WF6| exact BAND7| exact ST7| reflexivity
              | (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia)]. }
    assert (PR67 : presP F (winArmP F) m6 m7).
    { eapply (presP_storeO F st (LA6 ++ LBL6) m6 m7 (winArmP F) (ac_sp F) (ac_sp F + 8)); [exact HP6| exact AOK| lia| exact MU67| exact WM67|].
      intros a Ha. unfold winArmP, P_BAND_OFF. left. lia. }
    assert (SC1_7 : rw_cells psegs m7 (ac_sp F + 8) [CB 72 sc1]) by (eapply rw_cells_transport; [exact SC1| exact MU67| exact WM67| cbn; lia]).
    assert (B1_7 : rw_cells psegs m7 (ac_sp F + 264) [CB 8 h0]) by (eapply rw_cells_transport; [exact B1| exact MU67| exact WM67| cbn; lia]).
    assert (B3_7 : rw_cells psegs m7 (ac_sp F + 288) [CB 232 h2]) by (eapply rw_cells_transport; [exact B3| exact MU67| exact WM67| cbn; lia]).
    assert (B4_7 : rw_cells psegs m7 (ac_sp F + 1168) [CB 56 loc]) by (eapply rw_cells_transport; [exact B4| exact MU67| exact WM67| cbn; lia]).
    (* ==== the model's note ==== *)
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st m7 cT ZF_def_header_wb _
                [PA_i (WB_OF hn); PA_u (gzh_extra_len g); PA_i (o01 (gzh_name g)); PA_i (o01 (gzh_comment g)); PA_i (gzh_hcrc g);
                 PA_i rw; PA_i rcz] P8_FMT [Z_to_bv 64 rcz] []);
        [ exact AOK | exact MC7 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_vnote.P_VNOTE_DEPTH; lia
        | pose proof (rw_cells_bytes_at _ _ _ _ RC7) as B; cbn [cells_bytes cbytes u64s] in B |- *; exact B
        | vm_compute; reflexivity
        | cbn [Pf_iface.args_static Pf_iface.arg_static app];
          split; [li17 WBR|]; split; [lu17 XLR|]; split; [li17 NMR|]; split; [li17 CMR|]; split; [li17 HCR|];
          split; [li17 RWR|]; split; [li17 RCR| exact I]
        | exact (hdr_line8_renders (WB_OF hn) (gzh_extra_len g) (o01 (gzh_name g)) (o01 (gzh_comment g)) (gzh_hcrc g) rw rcz
                   WBR XLR32 NMR CMR HCRi RWR RCR)
        | vm_compute; reflexivity
        | exact (hdr_line8_len (WB_OF hn) (gzh_extra_len g) (o01 (gzh_name g)) (o01 (gzh_comment g)) (gzh_hcrc g) rw rcz)
        | exact (hdr_line8_bytes (WB_OF hn) (gzh_extra_len g) (o01 (gzh_name g)) (o01 (gzh_comment g)) (gzh_hcrc g) rw rcz)
        | unfold zlength; cbn [length Z.of_nat]; lia
        | exact OB6
        | exact FRM6 ]. }
    cbv beta. intros [] d9 st9 ms9 PO9.
    destruct PO9 as (g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & FR9 & fc9 & m9 & -> & FRM9 & Ed9 & MC9 & FRc9 & PR9 & MU9 & WM9).
    cbn [snd] in Ed9. subst d9. cbn [snd] in MC9.
    lazymatch type of MC9 with context [PA_model.vnote_d true ?l d6] => set (l9 := l) in * end.
    assert (LL9 : 1 <= zlength l9 <= 239)
      by exact (hdr_line8_len (WB_OF hn) (gzh_extra_len g) (o01 (gzh_name g)) (o01 (gzh_comment g)) (gzh_hcrc g) rw rcz).
    assert (DI9 : dinv (PA_model.vnote_d true l9 d6)) by (apply vnote_d_dinv; [clear - LL9; lia| exact OB6| exact DI6]).
    assert (MF9 : mf 7 d (PA_model.vnote_d true l9 d6)).
    { replace 7 with (6 + 1) by reflexivity. eapply mf_trans; [exact MF6| apply vnote_d_mf; [clear - LL9; lia| exact PCF6]| lia| lia]. }
    set (d9 := PA_model.vnote_d true l9 d6) in *.
    set (c9 := P_vnote.vnote_vmc_f true l9 cT (zlength l9) (P_vnote.vnote_emitted cT (zlength l9))) in *.
    rewrite (ret_pc_even P8_RET_NT) by (unfold P8_RET_NT; cbn; lia).
    unfold wz in *.
    (* ---- the bands at m9 (the note's window is V's) ---- *)
    assert (KV : forall A0 cs, rw_cells psegs m7 A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + 1224 ->
                 (A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF \/ ac_sp F + P_V_OFF + 648 <= A0) -> rw_cells psegs m9 A0 cs).
    { intros A0 cs RC0 H1 H2 H3. eapply rw_cells_presP_keepO; [exact RC0| exact PR9| exact H1| lia|].
      intros a Ha Y. unfold winVP in Y. lia. }
    assert (RC9 : rw_cells psegs m9 (ac_sp F) [C8 (Z_to_bv 64 rcz)]) by (apply KV; [exact RC7| lia| cbn; lia| left; cbn; unfold P_V_OFF; lia]).
    assert (SC1_9 : rw_cells psegs m9 (ac_sp F + 8) [CB 72 sc1]) by (apply KV; [exact SC1_7| lia| cbn; lia| left; cbn; unfold P_V_OFF; lia]).
    assert (B1_9 : rw_cells psegs m9 (ac_sp F + 264) [CB 8 h0]) by (apply KV; [exact B1_7| lia| cbn; lia| left; cbn; unfold P_V_OFF; lia]).
    assert (HN9 : rw_cells psegs m9 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (apply KV; [exact HN7| lia| cbn; lia| left; cbn; unfold P_V_OFF; lia]).
    assert (B3_9 : rw_cells psegs m9 (ac_sp F + 288) [CB 232 h2]) by (apply KV; [exact B3_7| lia| cbn; lia| left; cbn; unfold P_V_OFF; lia]).
    assert (B4_9 : rw_cells psegs m9 (ac_sp F + 1168) [CB 56 loc]) by (apply KV; [exact B4_7| lia| cbn; lia| right; unfold P_V_OFF; lia]).
    assert (BD9 : a8_bands F m9 hnv).
    { split; [eapply rw_bandO; [eapply rw_catO; [exact RC9| exact SC1_9| cbn; lia]| reflexivity]|].
      split; [exists h0; exact B1_9|]. split; [exact HN9|]. split; [exists h2; exact B3_9| exists loc; exact B4_9]. }
    assert (PSCR9 : pscratch F m9) by exact (a8_bands_pscratchO F m9 hnv BD9).
    assert (PRA9 : presP F (winArmP F) m m9).
    { eapply presP_trans; [exact PRAT|]. eapply presP_trans; [exact (presP_weakenO F (winVP F) (winArmP F) mT m6 (winVP_armO F) PR56)|].
      eapply presP_trans; [exact PR67| exact (presP_weakenO F (winVP F) (winArmP F) m7 m9 (winVP_armO F) PR9)]. }
    assert (AF9 : arm_frame d d9) by (eapply mf_arm_frame; [exact MF9| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    assert (RCB : 0 <= rc_okZ rcz <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcz =? 0); lia).
    (* ==== ret (rc_okZ rc): the accounting; +0x3ac0: s11 := (rc != 0), the exit ==== *)
    apply implMD_ret. apply evt_done. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    eapply (dh_j1 _ (ac_sp F) rcz m9 FR9 fc9); [exact RCR|].
    rewrite (rc_ok8 rcz).
    eapply (dhdr_exit librep hp LR_FRAME LR_VM acct_post_generic_r2 F d d9 m m9 st9 c9 (rc_okZ rcz) FR9 fc9);
      [exact AOK| exact NOK| exact NLE| exact NSK| exact RCB| exact MC9| exact PSCR9| exact PRA9| exact DI9| exact AF9| exact FRM9].
  Qed.
End Arm8T.
