(*                      for           (             's assignment       ,                   ): PROOF of STAGE T of r2 UBSan arm 8
   (def_header), U_A08_stages.a8_tail_stmt (                            ), as a Section over the free librep / hp.
   PORT of the 11-15 D17b/DP/Sp/P_dhdrO_tail.v dhdr_tail (l.207-485), carried to r2 UBSan: the 11-15 HDNEW + ZD2 + re-file steps
   are ONE site in r2 (sites/du/dsethdr_siteO_r2.v), so the proof is: the model's hd_new ; deflateSetHeader_m ; hstore (silent),
   then target_run+0x17b8 (U_A08_seg.us21) and the site, +0x17c4 the note's arguments (us22h below: U_A08_seg.us22's
   instructions with the struct read from du/HdNew_r2.hdr_cellsO's cells, which do not carry the 4 pad bytes us22's midT names),
   the note (sites/du/note_siteG_r2), +0x1800 (us23) and the exit (U_A08_core.u8_exit).
   SECTION HYPOTHESES: LR_FRAME, LR_VM (   ; 11-15 dhdr_tail :201-202 via lr_frame_ok / lr_vm_ok), TW (:194), dsethdr_siteO_r2
   (sites/du/dsethdr_siteO_r2.v           11-15 HDNEW :196, ZD2 :195 and the re-file), note_siteG_r2 (sites/du/note_siteG_r2.v;
   11-15 A_noteGO.note_siteG at :421), tail_generic_r2 + acct_from_tailK_r2 (sites/du/acct_tailK_r2.v; 11-15 dhdr_exit at :483).
   Local pure lemmas by RULING    , each with its 11-15 source. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A8_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepPin_r2 HdNew_r2 dsethdr_siteO_r2 note_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_tail U_A08_seg U_A08_model U_A08_head U_A08_core U_A08_reset U_A08_stages.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** local kit (RULING    )                                             *)
(* ===================================================================== *)
(** 11-15 PA_model.v l.67-79 (decimal lengths) *)
Lemma udigits_aux_lengthT : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthT : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthT 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthT : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_lengthT (- v)). pose proof (udecZ_lengthT v). destruct (v <? 0); cbn [length]; lia. Qed.

(** 11-15 P_dhdrO_tail.v l.109 rc_ok8 and l.115-124 (the model's state under a new header table) *)
Lemma rc_ok8 : forall r, (if r =? 0 then 0 else 1) = rc_okZ r.
Proof. intros r. unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. reflexivity. Qed.
Lemma mf_sd_tO : forall k (d d' : DS) t, ArmKitP.mf k d d' -> ArmKitP.mf k d (sd_t d' t).
Proof. intros k d d' t M. destruct M. constructor; assumption. Qed.

(** 11-15 P_dhdrO_tail.v l.134 implMD_hd_new8: hd_new files the record under the table's next id, no machine step *)
Lemma implMD_hd_new8 : forall {B} (g : gz_header) (k : Z -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k (zt_next_hid (d_t d)) (sd_t d (snd (zt_new_head (d_t d) g)))) st Q ms ->
  implM psegs (bindD (ZArmsGen.hd_new g) k d) st Q ms.
Proof.
  intros B g k d st Q ms H. unfold ZArmsGen.hd_new.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (zt_next_hid (d_t d), sd_t d (snd (zt_new_head (d_t d) g))) /\ s' = st /\ ms' = ms).
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget.
    apply PSpMD.implMD_pure_bind. cbn [fst snd].
    destruct (zt_new_head (d_t d) g) as [id t'] eqn:E.
    assert (EI : zt_next_hid (d_t d) = id) by exact (f_equal fst E).
    rewrite <- EI. cbv beta iota. cbn [snd].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tput.
    apply PSpMD.implMD_modify_bind. cbv beta.
    apply implMD_ret. apply evt_done. split; [reflexivity|]. split; reflexivity.
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.

(** cells whose bytes are unchanged (the site's post for the arm's own blocks) are the same cells (the shape of 11-15
    PA_hnO.rw_cells_presP_keepO with pointwise equality) *)
Lemma rw_cells_eqmemU : forall (m m' : mem) A cs,
  rw_cells psegs m A cs -> (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a)) -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf HB] HW0] EQ. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    rewrite (EQ (A + Z.of_nat i)) by lia. reflexivity.
  - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    specialize (W2 i Hi). unfold wview in *. rewrite (EQ (A + i)) by lia. exact W2.
Qed.

(** 11-15 P_infO_lib.v l.139 li17 / lu17: a note's signed / unsigned 32-bit register argument *)
Lemma mod64_mod32U : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. replace (2^64) with (2^32 * 2^32) by reflexivity. rewrite Z.rem_mul_r by lia. Z.div_mod_to_equations. nia. Qed.
Local Ltac liT H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32U].
Local Ltac luT H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); rewrite mod64_mod32U; apply Z.mod_small; clear - H; lia].

(** +0x17c4 (U_A08_seg.us22's instructions, the same proof) with the struct's four fields as du/HdNew_r2.hdr_cellsO's cells:
    [mv s1,a0 ; lbu a0,264(sp) ; lw a3,32(s0) ; ld a1,40(s0) ; ld a5,56(s0) ; lw a6,68(s0) ; add a2,a0,-64 ; snez a4,a1 ;
    snez a5,a5 ; auipc a0 ; add a1,a0,<the format> ; add a0,sp,504 ; sd s1,0(sp) ; mv a7,s4 ; jal dsl_note] *)
Lemma us22h : forall (Q : machine_state -> Prop) (SP h rcz hnv xl nm cm hc : Z) (w0 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < h -> h + 80 <= SP ->
  -2^31 <= rcz < 2^31 -> 0 <= xl < 2^31 -> 0 <= hc < 2^31 -> 0 <= nm < 2^64 -> 0 <= cm < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 hnv)] -> rw_cells psegs m SP [C8 w0] ->
  rw_cells psegs m (h + AddrU.o_gz_header__extra_len) [C4 (Z_to_bv 64 xl)] ->
  rw_cells psegs m (h + AddrU.o_gz_header__name) [C8 (Z_to_bv 64 nm)] ->
  rw_cells psegs m (h + AddrU.o_gz_header__comment) [C8 (Z_to_bv 64 cm)] ->
  rw_cells psegs m (h + AddrU.o_gz_header__hcrc) [C4 (Z_to_bv 64 hc)] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' SP [C8 (Z_to_bv 64 rcz)] -> mem_inv psegs m' -> munch [(SP, SP + 8)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_NT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) (Z_to_bv 64 rcz)
                      (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U8_FMT) (Z_to_bv 64 (DslZlib.WB_OF hnv)) (Z_to_bv 64 xl)
                      (Z_to_bv 64 (if nm =? 0 then 0 else 1)) (Z_to_bv 64 (if cm =? 0 then 0 else 1)) (Z_to_bv 64 hc) x20
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_note) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_SH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB H0 HSP RC XLR HCR NMR CMR MI HN W0 HXL HNM HCM HHC K.
  unfold U8_RET_SH, U8_RET_NT, U8_FMT in *.
  pose proof (munch_refl [(SP, SP + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* mv s1,a0 ; lbu a0,264(sp) *)
  zstep.
  pose proof (rw_cells_C8_lo _ _ _ HN) as HN1.
  zstep. clear HN1.
  (* lw a3,32(s0) ; ld a1,40(s0) ; ld a5,56(s0) ; lw a6,68(s0) *)
  zstep. rewrite (sx32_small xl) by lia. zstep. zstep. zstep. rewrite (sx32_small hc) by lia.
  (* add a2,a0,-64 ; snez a4,a1 ; snez a5,a5 *)
  zstep. rewrite ?wb_of_lbu64. zstep. zstep.
  rewrite ?(snez_ptrO nm NMR), ?(snez_ptrO cm CMR), ?(snez_ptrO2 nm NMR), ?(snez_ptrO2 cm CMR).
  (* auipc a0 ; add a1 = the format ; add a0,sp,504 ; sd s1,0(sp) ; mv a7,s4 ; jal dsl_note *)
  do 6 zstep.
  eapply K; [eassumption| eassumption| exact MU| exact WM].
Qed.

(** a note is a 1-graded frame and keeps dinv with headroom (11-15 PA_model.v l.172-195 vnote_d_mf / vnote_d_dinv), for the
    note site's vnote_d_r2 (whether the site names it by a definition or an abbreviation) *)
Ltac unfold_vnoteT := lazymatch goal with
  | |- context [vnote_d_r2 ?f ?l ?d] => let X := constr:(vnote_d_r2 f l d) in let Y := eval red in X in change X with Y
  end.
Lemma vnote_d_mfT : forall fold l (d : DS), zlength l <= 239 -> d_pc d <= d_fe d -> ArmKitP.mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold_vnoteT. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.
Lemma vnote_d_dinvT : forall fold l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold_vnoteT. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.

(** "is the buffer there": 1 / 0 for an optional buffer (11-15 P_dhdrO_tail.v l.106 o01, the model's own match written out) *)
Lemma o01_hbufT : forall {rc : runConstT} (st : PState) (LB : list block) (m : mem) (L : list block) (o : option (list Z)) (bb : block) (p : Z),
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

Section U8T.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).
  Hypothesis TW : towrite_stmt.
  Hypothesis dsethdr_siteO_r2 : dsethdr_siteO_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis tail_generic_r2 : acct_tailK_r2.tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_tailK_r2.acct_from_tailK_r2_stmt librep hp.

  Theorem a8_tail_proof : a8_tail_stmt librep hp.
  Proof.
    unfold a8_tail_stmt.
    intros F d dT m mT st cT LA0 pre b slot hnv ds1 z1 hn1 rw pv g hb eb nb cb pe pn pcm FR fc
           y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x26 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK AK HCELLS HFITS EXM ENM ECM EDN XLR HCR HNUL HXLEN HBE HBN HBC DE DN DC FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    destruct AK as ((LBL & errv & V & REL & WF & BAND & CH & SCR & HP & EAR & EH & ET & EB & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                     & ERR & UP & UR & MEMI & ST & AUX) & DIT & MFT & SLT & NTH & PWSL & USED & RWR & INhb & HBS & BD & PRAT).
    (* ---- the struct's block ---- *)
    assert (SUBP : forall bb, In bb pre -> In bb (ac_lb F ++ (pre ++ LA0) ++ LBL))
      by (intros bb Hb; apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUBP hb INhb)) as (RH1 & RH2 & RH3 & RH4 & RH5).
    pose proof (o01_hbufT st _ mT pre (gzh_name g) nb pn HP SUBP HBN) as PNF.
    pose proof (o01_hbufT st _ mT pre (gzh_comment g) cb pcm HP SUBP HBC) as PCM.
    assert (WBR : -2^31 <= WB_OF hnv < 2^31).
    { unfold WB_OF, WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound hnv (2^8) ltac:(lia)) as X. clear - X. lia. }
    assert (NMR : -2^31 <= (match gzh_name g with Some _ => 1 | None => 0 end) < 2^31) by (destruct (gzh_name g); lia).
    assert (CMR : -2^31 <= (match gzh_comment g with Some _ => 1 | None => 0 end) < 2^31) by (destruct (gzh_comment g); lia).
    assert (XLR32 : 0 <= gzh_extra_len g < 2^32) by (clear - XLR; lia).
    assert (HCRi : -2^31 <= gzh_hcrc g < 2^31) by (clear - HCR; lia).
    assert (RWR' : -2^31 <= rw < 2^31) by (destruct RWR as [-> | ->]; lia).
    (* ==== the model: hd_new ; deflateSetHeader_m ; hstore (silent) ==== *)
    unfold a8_tailMO. apply implMD_hd_new8. cbv beta.
    rewrite (surjective_pairing (deflateSetHeader_m ds1 (zt_next_hid (d_t dT)))). cbv beta iota.
    unfold hstore. apply PSpMD.implMD_modify_bind. cbv beta.
    set (rcz := snd (deflateSetHeader_m ds1 (zt_next_hid (d_t dT)))).
    lazymatch goal with |- implM _ (bindD _ _ ?X) _ _ _ => change X with (dsethdr_d dT g slot z1 ds1 hn1) end.
    set (dD := dsethdr_d dT g slot z1 ds1 hn1).
    (* ==== +0x17b8: deflateSetHeader (the site) ==== *)
    apply implM_prefix'.
    eapply us21.
    rewrite <- PWSL.
    eapply evt_cut.
    { eapply (dsethdr_siteO_r2 F dT b st mT cT LA0 pre LBL errv g hb eb nb cb pe pn pcm slot z1 ds1 hn1);
        first [eassumption | (vm_compute; reflexivity)]. }
    intros ms6 PO6. unfold dsethdr_postO in PO6.
    destruct PO6 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc6 & m6 & -> & FRM6 & RCR & MC6 & DI6 & PR6 & PRE6).
    change (dsethdr_rc dT g ds1) with rcz in *. fold dD in MC6, DI6.
    rewrite PWSL.
    rewrite (ret_pc_even U8_RET_SH) by (unfold U8_RET_SH; cbn; lia).
    (* the struct's cells at m6: the site keeps the arm's own blocks *)
    assert (EQS : forall a, blk_addr hb + 16 <= a < blk_addr hb + 96 -> m6 (wa a) = mT (wa a))
      by (intros a Ha; apply PRE6; exists hb; split; [exact INhb| lia]).
    destruct HCELLS as (HC1 & HC2 & HC3 & HC4 & HC5 & HC6 & HC7 & HC8 & HC9 & HC10 & HC11 & HC12 & HC13).
    assert (C6' : rw_cells psegs m6 (blk_addr hb + 16 + AddrU.o_gz_header__extra_len) [C4 (Z_to_bv 64 (gzh_extra_len g))])
      by (eapply rw_cells_eqmemU; [exact HC6| intros a Ha; apply EQS; cbn in Ha; lia]).
    assert (C8' : rw_cells psegs m6 (blk_addr hb + 16 + AddrU.o_gz_header__name) [C8 (Z_to_bv 64 pn)])
      by (eapply rw_cells_eqmemU; [exact HC8| intros a Ha; apply EQS; cbn in Ha; lia]).
    assert (C10' : rw_cells psegs m6 (blk_addr hb + 16 + AddrU.o_gz_header__comment) [C8 (Z_to_bv 64 pcm)])
      by (eapply rw_cells_eqmemU; [exact HC10| intros a Ha; apply EQS; cbn in Ha; lia]).
    assert (C12' : rw_cells psegs m6 (blk_addr hb + 16 + AddrU.o_gz_header__hcrc) [C4 (Z_to_bv 64 (gzh_hcrc g))])
      by (eapply rw_cells_eqmemU; [exact HC12| intros a Ha; apply EQS; cbn in Ha; lia]).
    (* the frame bands at m6 *)
    Local Ltac kpT X PR := eapply rw_cells_presP_keepO; [exact X| exact PR| lia| cbn; lia|
      let a := fresh "a" in let Ha := fresh "Ha" in let Y := fresh "Y" in
      intros a Ha Y; unfold winVP, P_V_OFF in Y; cbn in Ha; lia].
    destruct BD as ((scr & S0) & (sc2 & S1) & (sc3 & S2) & HNb & (h2 & SH) & (loc & SL)).
    assert (S06 : rw_cells psegs m6 (ac_sp F) [CB 48 scr]) by kpT S0 PR6.
    assert (S16 : rw_cells psegs m6 (ac_sp F + 64) [CB 32 sc2]) by kpT S1 PR6.
    assert (S26 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]) by kpT S2 PR6.
    assert (HN6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by kpT HNb PR6.
    assert (SH6 : rw_cells psegs m6 (ac_sp F + 272) [CB 232 h2]) by kpT SH PR6.
    assert (SL6 : rw_cells psegs m6 (ac_sp F + 1152) [CB 56 loc]) by kpT SL PR6.
    pose proof (rw_cells_split_CB psegs m6 (ac_sp F) [] 48 scr [] [8; 40]%nat S06 ltac:(reflexivity)) as S0s.
    cbn [mk_CB_cells app] in S0s.
    lazymatch type of S0s with rw_cells _ _ _ (CB 8 ?a :: CB 40 ?b :: _) => set (s0a := a) in S0s; set (s0b := b) in S0s end.
    pose proof (rw_cells_cb_words m6 (ac_sp F) [] 1 s0a [CB 40 s0b] S0s) as S0w.
    cbn [zcells zjunks app map firstn skipn] in S0w. clear S0s.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) S0w) as [W06 R06]. cbn [cells_size csize Nat.add] in R06.
    change (Z.of_nat 8) with 8 in R06. clear S0w.
    pose proof MC6 as (LA6 & LBL6 & errv6 & V6 & REL6 & WF6 & BAND6 & CH6 & SCR6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36
                       & ERR6 & UP6 & UR6 & MEMI6 & ST6 & AUX6).
    (* ==== +0x17c4: s1 := rc ; the note's seven arguments, rc at 0(SPF) ; dsl_note ==== *)
    eapply (us22h _ (ac_sp F) (blk_addr hb + 16) rcz hnv (gzh_extra_len g) pn pcm (gzh_hcrc g) _ m6 FR fc6);
      [ lia | lia | clear - RH1; lia | clear - RH4 HBS CE ALO; lia | exact RCR | exact XLR | exact HCR | exact (proj1 PNF) | exact (proj1 PCM)
      | exact MEMI6 | exact HN6 | exact W06 | exact C6' | exact C8' | exact C10' | exact C12' |].
    intros m7 RC7 MI7 MU67 WM67.
    rewrite (proj2 PNF), (proj2 PCM).
    apply evt_done.
    (* ---- the invariant at m7 (one store into the outgoing-arguments band) ---- *)
    assert (V7 : VAT psegs m7 (ac_sp F + P_V_OFF) cT).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V6| exact MU67| exact WM67| rewrite vcells_size; cbn; lia]. }
    assert (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST6| exact MU67| exact WM67| cbn; lia]).
    assert (BAND7 : PCONSTS_any F m7)
      by (eapply pconsts_transport; [exact BAND6| exact MU67| exact WM67| unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia..]).
    assert (MC7 : MINVC F dD st m7 cT).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F dD dD st m6 m7 _ cT cT LA6 LBL6 errv6);
        try first [exact V6| exact REL6| exact WF6| exact CH6| exact SCR6| exact HP6| exact LR6| exact AEF6| exact SO6| exact PAY6| exact CFG6
                  | exact IB16| exact IB26| exact IB36| exact ERR6| exact UP6| exact UR6| exact AUX6| exact AOK| exact BAND7| exact MU67| exact WM67
                  | exact MI7| exact ST7| exact V7| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH6).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (R07 : rw_cells psegs m7 (ac_sp F + 8) [CB 40 s0b]) by (eapply rw_cells_transport; [exact R06| exact MU67| exact WM67| cbn; lia]).
    assert (S17 : rw_cells psegs m7 (ac_sp F + 64) [CB 32 sc2]) by (eapply rw_cells_transport; [exact S16| exact MU67| exact WM67| cbn; lia]).
    assert (S27 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3]) by (eapply rw_cells_transport; [exact S26| exact MU67| exact WM67| cbn; lia]).
    assert (HN7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (eapply rw_cells_transport; [exact HN6| exact MU67| exact WM67| cbn; lia]).
    assert (SH7 : rw_cells psegs m7 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH6| exact MU67| exact WM67| cbn; lia]).
    assert (SL7 : rw_cells psegs m7 (ac_sp F + 1152) [CB 56 loc]) by (eapply rw_cells_transport; [exact SL6| exact MU67| exact WM67| cbn; lia]).
    assert (MFD : ArmKitP.mf 6 d dD).
    { unfold dD, dsethdr_d. apply (mf_def_slot_set d (sd_t dT (snd (zt_new_head (d_t dT) g))) slot z1 _ hn1). apply mf_sd_tO. exact MFT. }
    assert (OB6 : d_out_bytes dD + 239 < 2^63) by (pose proof (ArmKitP.mf_out_bytes _ _ _ MFD) as Xa; clear - Xa RM3; lia).
    (* ==== the model's note ==== *)
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) dD st m7 cT ZF_def_header_wb _
                [PA_i (WB_OF hnv); PA_u (gzh_extra_len g); PA_i (match gzh_name g with Some _ => 1 | None => 0 end);
                 PA_i (match gzh_comment g with Some _ => 1 | None => 0 end); PA_i (gzh_hcrc g); PA_i rw; PA_i rcz] U8_FMT [Z_to_bv 64 rcz] []).
      - (* N1  pactx_ok F *) exact AOK.
      - (* N2  MINVC *) exact MC7.
      - (* N3  FRAME: none *) split; [split; [exact I| apply bytes_at_nil; lia]| split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]]].
      - (* N4  FRAME-SIZE *) cbn; lia.
      - (* N5  SP-ALIGN *) exact A16.
      - (* N6  SP-LOW *) unfold P_VNOTE_DEPTH_r2; lia.
      - (* N7  STW-BYTES: the rc word at 0(SPF) *)
        pose proof (rw_cells_bytes_at _ _ _ _ RC7) as B; cbn [cells_bytes cbytes u64s map app] in B |- *; exact B.
      - (* N8  FMT *) vm_compute; reflexivity.
      - (* N9  ARGS *)
        cbn [args_static_r2 arg_static_r2 app].
        split; [liT WBR|]. split; [luT XLR32|]. split; [liT NMR|]. split; [liT CMR|]. split; [liT HCRi|].
        split; [liT RWR'|]. split; [liT RCR| exact I].
      - (* N10 RENDERS *) unfold nl. apply A8_zlines.zline_def_header; assumption.
      - (* N11 FP-CALLS *) vm_compute; reflexivity.
      - (* N12 LINE-LEN *)
        unfold zlength, nl. cbv delta [DslBytes.byte].
        pose proof (sdecZ_lengthT (WB_OF hnv)) as L1. pose proof (udecZ_lengthT (gzh_extra_len g)) as L2.
        pose proof (sdecZ_lengthT (match gzh_name g with Some _ => 1 | None => 0 end)) as L3.
        pose proof (sdecZ_lengthT (match gzh_comment g with Some _ => 1 | None => 0 end)) as L4.
        pose proof (sdecZ_lengthT (gzh_hcrc g)) as L5. pose proof (sdecZ_lengthT rw) as L6. pose proof (sdecZ_lengthT rcz) as L7.
        cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6, L7.
        generalize dependent (sdecZ (WB_OF hnv)). generalize dependent (udecZ (gzh_extra_len g)).
        generalize dependent (sdecZ (match gzh_name g with Some _ => 1 | None => 0 end)).
        generalize dependent (sdecZ (match gzh_comment g with Some _ => 1 | None => 0 end)).
        generalize dependent (sdecZ (gzh_hcrc g)). generalize dependent (sdecZ rw). generalize dependent (sdecZ rcz). intros.
        repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
      - (* N13 LINE-BYTES *)
        unfold nl.
        repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
      - (* N14 STW-TOP *) unfold zlength; cbn [length Z.of_nat]; lia.
      - (* N15 OUT-ROOM *) exact OB6.
      - (* N16 frm0 fc *) exact FRM6. }
    cbv beta. intros [] d9' st9 ms9 PO9.
    destruct PO9 as (g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & FR9 & fc9 & m9 & -> & FRM9 & Ed9 & MC9 & FRc9 & PR9 & MU9 & WM9).
    cbn [snd] in Ed9. subst d9'.
    set (l9 := s"def_header wb=" ++ _ ++ _) in *.
    rewrite (ret_pc_even U8_RET_NT) by (unfold U8_RET_NT; cbn; lia).
    set (d9 := vnote_d_r2 true l9 dD) in *.
    match type of MC9 with MemInvPc _ _ _ _ _ _ ?cx => set (c9 := cx) in * end.
    (* ---- the bands at m9 (the note writes below SPF, in V's out words and in stdout) ---- *)
    Local Ltac trT X MU WM := eapply rw_cells_transport; [exact X| exact MU| exact WM| unfold noteW_G_r2; cbn; unfold P_V_OFF; lia].
    assert (RC9 : rw_cells psegs m9 (ac_sp F) [C8 (Z_to_bv 64 rcz)]) by trT RC7 MU9 WM9.
    assert (R09 : rw_cells psegs m9 (ac_sp F + 8) [CB 40 s0b]) by trT R07 MU9 WM9.
    assert (S19 : rw_cells psegs m9 (ac_sp F + 64) [CB 32 sc2]) by trT S17 MU9 WM9.
    assert (S29 : rw_cells psegs m9 (ac_sp F + 144) [CB 8 sc3]) by trT S27 MU9 WM9.
    assert (HN9 : rw_cells psegs m9 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by trT HN7 MU9 WM9.
    assert (SH9 : rw_cells psegs m9 (ac_sp F + 272) [CB 232 h2]) by trT SH7 MU9 WM9.
    assert (SL9 : rw_cells psegs m9 (ac_sp F + 1152) [CB 56 loc]) by trT SL7 MU9 WM9.
    assert (S09 : exists scr', rw_cells psegs m9 (ac_sp F) [CB 48 scr']).
    { assert (X : rw_cells psegs m9 (ac_sp F) ([] ++ [C8 (Z_to_bv 64 rcz); CB 40 s0b] ++ [])).
      { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact RC9|]. cbn [cells_size csize Nat.add].
        change (Z.of_nat 8) with 8. exact R09. }
      pose proof (rw_cells_merge psegs m9 _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y. eexists. exact Y. }
    assert (BD9 : a8_bands F m9 hnv).
    { destruct S09 as (scr' & S09). split; [exists scr'; exact S09|]. split; [exists sc2; exact S19|]. split; [exists sc3; exact S29|].
      split; [exact HN9|]. split; [exists h2; exact SH9| exists loc; exact SL9]. }
    (* ---- the window from m to m9 ---- *)
    assert (VWA : forall a, winVP F a -> winArmP F a) by (intros a Ha; unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia).
    assert (PR67 : presP F (winArmP F) m6 m7).
    { intros a Ha HC. pose proof AOK as (_ & CE' & ALO' & _). split; [| intros X; apply WM67; exact X]. apply MU67.
      rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
      unfold pclient, winArmP, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF,
        P_S_OFF, P_SAVES_OFF in *.
      destruct HC as [[H1 H2]|[HC|[HC NU]]]; [lia| |].
      - destruct HC as (bb & Hb & Hr).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP6 ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & Q5).
        clear - Hr Q1 Q4 Q5 CE ALO AL AH. lia.
      - unfold ralloc_static in NU. clear - HC NU CE ALO AL AH. lia. }
    assert (PRA9 : presP F (winArmP F) m m9).
    { eapply presP_trans; [exact PRAT|]. eapply presP_trans; [eapply presP_weakenO; [exact VWA| exact PR6]|].
      eapply presP_trans; [exact PR67| eapply presP_weakenO; [exact VWA| exact PR9]]. }
    (* ---- the model's frame and invariants ---- *)
    assert (LL9 : 1 <= zlength l9 <= 239).
    { subst l9. unfold zlength, nl. cbv delta [DslBytes.byte].
      pose proof (sdecZ_lengthT (WB_OF hnv)) as L1. pose proof (udecZ_lengthT (gzh_extra_len g)) as L2.
      pose proof (sdecZ_lengthT (match gzh_name g with Some _ => 1 | None => 0 end)) as L3.
      pose proof (sdecZ_lengthT (match gzh_comment g with Some _ => 1 | None => 0 end)) as L4.
      pose proof (sdecZ_lengthT (gzh_hcrc g)) as L5. pose proof (sdecZ_lengthT rw) as L6. pose proof (sdecZ_lengthT rcz) as L7.
      cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6, L7.
      generalize dependent (sdecZ (WB_OF hnv)). generalize dependent (udecZ (gzh_extra_len g)).
      generalize dependent (sdecZ (match gzh_name g with Some _ => 1 | None => 0 end)).
      generalize dependent (sdecZ (match gzh_comment g with Some _ => 1 | None => 0 end)).
      generalize dependent (sdecZ (gzh_hcrc g)). generalize dependent (sdecZ rw). generalize dependent (sdecZ rcz). intros.
      repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia. }
    assert (PCD : d_pc dD <= d_fe dD) by (pose proof MFD as M; destruct M; lia).
    assert (DI9 : dinv d9) by (subst d9; apply (vnote_d_dinvT true l9 dD); [clear - LL9; lia| exact OB6| exact DI6]).
    assert (MF9 : ArmKitP.mf 7 d d9).
    { replace 7 with (6 + 1) by reflexivity. eapply ArmKitP.mf_trans; [exact MFD| subst d9; apply vnote_d_mfT; [clear - LL9; lia| exact PCD]| lia| lia]. }
    assert (AF9 : arm_frame d d9) by (eapply (ArmKitP.mf_arm_frame 7); [exact MF9| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    assert (RCB : 0 <= rc_okZ rcz <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcz =? 0); lia).
    pose proof MC9 as (LA9 & LBL9 & errv9 & _ & _ & _ & BAND9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI9 & _ & _).
    destruct BAND9 as (af9 & rp9 & (PC9c & PC9a & PC9b)).
    unfold const_cells, P_BAND_OFF in PC9a.
    pose proof (proj2 (proj1 (rw_cells_app psegs m9 (ac_sp F + 96) [_; _; _; _; _] [_]) PC9a)) as SV9.
    cbn [cells_size csize Nat.add] in SV9. replace (ac_sp F + 96 + Z.of_nat 40) with (ac_sp F + 136) in SV9 by lia.
    (* ==== ret (rc_okZ rc): the accounting ; +0x1800: s10 := (rc != 0), s8 := statics ; the exit ==== *)
    apply implMD_ret. apply evt_done. unfold a8_qacc. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    eapply (us23 _ (ac_sp F) rcz PDSL_STATICS m9 FR9 fc9); [lia| lia| exact RCR| exact MEMI9| exact SV9|].
    rewrite (rc_ok8 rcz).
    eapply (u8_exit librep hp LR_FRAME LR_VM tail_generic_r2 acct_from_tailK_r2 F d d9 m m9 st9 c9 (rc_okZ rcz) FR9 fc9);
      [ exact AOK | exact NOK | exact NLE | exact NSK | exact RCB | exact MC9
      | exact (a8_bands_pscratch F m9 hnv BD9) | exact PRA9 | exact DI9 | exact AF9 | exact FRM9 ].
  Qed.
End U8T.
