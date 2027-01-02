(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzBoundS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model PA_lib PA_minv PA_stageSU PA_zsite PA_sites U_u8 H_u16 H_hget H_fill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ExitKitUS tr_hget_SU tr_hget_SU_proof U_u16_SU U_u16_SU_proof U_fill_SU U_fill_SU_proof F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2 dsl_flag_spec_r2_proof dsl_zalloc_spec_r2 zalloc_siteA_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_siteGSU report_siteGPSU HdNewTU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require keep_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU keep_capSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A27.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A27_walk SU_A27_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A27_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac tr27 H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; unfold SU_V_OFF, SU_DS_SAVES_OFF, VSIZE in *; lia].
Local Ltac tr27s H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; rewrite ?cs_mapC8_27U; unfold SU_V_OFF, SU_DS_SAVES_OFF, VSIZE in *; lia].
Local Ltac subfp27 := unfold sub_fp; intros xx HXX; cbn [outside] in HXX |- *;
  repeat match type of HXX with _ /\ _ => let H := fresh in destruct HXX as [H HXX] end; repeat split; try exact I; lia.
Local Ltac bnd27 := unfold SU_DS_FRAME, SU_DS_SAVES_OFF, SU_V_OFF in *; lia.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma su27_entry_arm : SU27_ENTRY = SU_ARM_ENTRY 27.
Proof. vm_compute. reflexivity. Qed.
Lemma su27_exit_depi : SU27_EXIT = SU_DEPI.
Proof. vm_compute. reflexivity. Qed.

Section Arm27SU.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable GZCLOSE_STACK_SU : Z.

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_ARENA : LR_ARENA_lawSU librep.
  Hypothesis LR_BYTES : LR_BYTES_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawSU hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis SLOTW : HdNewTU.SLOTW_T librep.
   
  Hypothesis MAL : RMallocE.rmalloc_stmt_e.
  Hypothesis TW : F_printf_iface.towrite_stmt.
   
  Hypothesis ZS : zalloc_siteA_r2.zalloc_siteA_r2_stmt librep hp.
   
  Hypothesis HPUT : hput_siteSU_stmt zkill_def zkill_inf zkill_gz gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis KEEPFILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    pend_lawsSU zkill_def zkill_inf zkill_gz gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU
      (keep_viewSU librep bs pv) kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
   
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis REP : report_siteGPSU.report_siteGPSU_stmt.
   
  Hypothesis BK27S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 27%N.
  Hypothesis BKK27S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 27%N.

   
  Lemma exit27U : forall F (d d' : DS) (m m' : mem) (sv : list word) (gp tp : word) (st' : PState) (rcv : Z) (loc : list byte)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
    frm0 fc' -> 0 <= rcv <= 2 -> MemInvSU librep hp F d' st' m' ->
    rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) [CB 248 loc] ->
    presSU F (winArmSU F) m m' -> arm_frame d d' ->
    arm_postSU librep hp F 27%N d m sv gp tp (rcv, d') st'
      (MS (mkR ra (wz (ac_sp F - SU_DS_FRAME)) gp tp t0 t1 t2 s0 (wz rcv) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6) FR' (wz SU_DEPI) fc' None m' (seg_rom psegsUS)).
  Proof using.
    intros until fc'. intros FC RR MS SV B1 PR AF.
    unfold arm_postSU. cbv beta iota.
    exists ra, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR', fc', m', loc.
    split; [reflexivity|]. split; [exact FC|]. split; [exact RR|]. split; [exact MS|].
    split; [exact SV|]. split; [exact B1|]. split; [exact PR| exact AF].
  Qed.

   
  Lemma kinds_api27 : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Proof using LR_KINDS.
    intros m d ps LA LBL e LR IN. destruct (LR_KINDS m d ps LA LBL LR) as (H & _ & _).
    destruct (H e IN) as (A & B & C & D & E & G & _ & _). exact (conj A (conj B (conj C (conj D (conj E G))))).
  Qed.

   
  Lemma run_bind27 : forall {A B} (f : MD PState bptr DslZlibS.zt DslZlibS.zobj A) (a : A) (d' : DS)
      (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
    (forall st0, f d st0 = mret (a, d') st0) ->
    implM psegsUS (k a d') st Q ms -> implM psegsUS (bindD f k d) st Q ms.
  Proof using. intros A B f a d' k d st Q ms R H. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.implMD_run_bind f (fun _ => (a, d')) k d st Q ms R H). Qed.

   
  Lemma plen27 : forall F (d d' : DS) c', vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> d_prog d' = d_prog d ->
    ac_pay F + zlength (d_prog d) <= ATOP -> ATOP <= ac_lo F -> mv_prog c' = ac_pay F /\ mv_prog c' + mv_prog_len c' <= ac_lo F.
  Proof using.
    intros F d d' c' R E H1 H2. pose proof R as (F1 & F2 & _). rewrite F1, F2, E. split; [reflexivity|].
    unfold zlength in *. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. lia.
  Qed.

   
  Lemma presSU_fill27 : forall (F : actxSU) st (LB L2 : list block) (b : block) m m' (q n : Z),
    suactx_ok F -> RHEAP st (ac_lb F ++ (b :: LB) ++ L2) m ->
    blk_addr b <= q -> q + n <= blk_addr b + blk_size b ->
    munch [(ac_sp F + SU_V_OFF + 168, ac_sp F + SU_V_OFF + 176); (q, q + n)] m m' -> wmono psegsUS m m' ->
    presSU F (winVSU F) m m'.
  Proof using.
    intros F st LB L2 b m m' q n AOK HP B1 B2 MU WM a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU in *.
    assert (INbL : In b (ac_lb F ++ (b :: LB) ++ L2)) by (apply in_or_app; right; left; reflexivity).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. cbn [outside].
    unfold pclientSU, winVSU, plib_wSU, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI, SU_V_OFF, SU_DS_FRAME in HC.
    unfold SU_DS_FRAME in ALO. unfold SU_V_OFF.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - split; [lia| split; [lia| exact I]].
    - destruct HC as (b' & Hb' & Hr').
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.fresh_apartSU st (ac_lb F) LB L2 b b' m HP
                    ltac:(apply in_or_app; left; exact Hb')) as D.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb')) as (R1 & R2 & R3 & R4 & R5).
      split; [lia| split; [lia| exact I]].
    - split; [lia| split; [lia| exact I]].
  Qed.

   
  Lemma close27 : forall F (d6 dM : DS) st st1 (m8 m9 m11 : mem) W (c6 cM : vmc) LA8 LBL8 (p9 : bptr) (A9 nn : Z) (copy' : list Z),
    suactx_ok F ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d6) <= ac_pay F ->
    ac_pay F + zlength (d_prog d6) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    zalloc_siteA_r2.zsite_common F st st1 d6 LA8 LBL8 (ac_sp F - 352) m8 m9 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d6))) ->
    arena_chain psegsUS m9 A9 (d_arena (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d6 p9 (16 + nn))) ((p9, A9, 16 + nn) :: LA8) ->
    scratch_ok m9 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d6 p9 (16 + nn)) ((p9, A9, 16 + nn) :: LA8) ->
    RHEAP st1 (ac_lb F ++ ((p9, A9, 16 + nn) :: LA8) ++ LBL8) m9 -> Malloc.c_brk (Malloc.s_ctx (ps_m st1)) <> Malloc.BrkUntried ->
    RHEAP st (ac_lb F ++ LA8 ++ LBL8) m8 ->
    rblock_range A9 (16 + nn) -> 1 <= nn ->
    ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d6) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d6) g) /\ astr_okSU m8) ->
    librep m9 d6 (pws c6) LA8 LBL8 -> arena_chain psegsUS m8 (mv_arena c6) (d_arena d6) LA8 ->
    munch W m9 m11 -> wmono psegsUS m9 m11 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.wgrow W (ac_lo F) (ac_sp F - 352) (ac_sp F + SU_V_OFF) A9 nn ->
    mem_inv psegsUS m11 -> stk psegsUS m11 (ac_lo F) (ac_sp F) ->
    VAT psegsUS m11 (ac_sp F + SU_V_OFF) cM -> vm_rel hp (ac_pay F) (ac_cfg F) dM cM -> vm_wf dM -> mv_arena cM = A9 -> mv_h cM = mv_h c6 ->
    d_arena dM = (p9, 16 + nn) :: d_arena d6 -> d_h dM = d_h d6 -> d_t dM = d_t d6 -> d_blocks dM = d_blocks d6 ->
    d_prog dM = d_prog d6 -> d_cfg dM = d_cfg d6 -> d_sched32 dM = d_sched32 d6 -> d_alloc_n dM = d_alloc_n d6 -> d_steps dM = d_steps d6 ->
    bytes_at psegsUS m11 (A9 + 16) (to_bytes copy') -> zlength copy' = nn ->
    MemInvSUc (keep_viewSU librep copy' (A9 + 16)) hp F dM st1 m11 cM.
  Proof using LR_FRAME SLOTW.
    intros F d6 dM st st1 m8 m9 m11 W c6 cM LA8 LBL8 p9 A9 nn copy' AOK IB1 IB2 IB3 ZC CH9 SCR9 HP9 CBK9 HP8 BR NN1 G23 LR9 CH8
           MU WM WG MI ST V REL WF EAR EHV EA EH ET EB EP EC ES EN EST BA ZL.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    destruct G23 as [G23 ASTR8].
     
    assert (ASTR9 : astr_okSU m9).
    { pose proof ZC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RPZ).
      destruct ASTR8 as (sa27 & CK27 & AOK27). exists sa27. split; [| exact AOK27].
      assert (ZA27 : Z.of_nat (cells_size [CB 40001 sa27]) = 40001) by (vm_compute; reflexivity).
      assert (IA27 : SU_SC_ASTR + 40001 <= 2^40) by (clear - CK27; unfold SU_SC_ASTR; cbn; lia).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells; [exact RPZ| exact CK27| |]; rewrite ZA27.
      - clear - CK27. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range, SU_SC_ASTR, RLIBC, RCTX, RERRNO,
          RSSP_GUARD, RGOT_SSP.
        right; left; cbn; lia.
      - intros a27 Ha27 Xa27. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al in Xa27.
        first [ clear - Ha27 Xa27 IA27 AL AH A16 CE ALO EVO; try unfold SU_V_OFF in *; lia
              | try unfold SU_V_OFF in *; lia ]. }
    assert (NL : MemInvSUcNL hp F dM st1 m11 cM ((p9, A9, 16 + nn) :: LA8) LBL8 (Z_to_bv 64 (DslZlibS.zt_errno (d_t dM)))).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.minvc_close_growP_NL hp F d6 dM st st1 m8 m9 m11 W c6 cM LA8 LBL8 p9 A9 nn (ac_sp F - 352));
        first [ exact AOK| exact IB1| exact IB2| exact IB3| exact ZC| exact CH9| exact SCR9| exact HP9| exact CBK9| exact BR
              | exact MU| exact WM| exact WG| exact MI| exact ST| exact V| exact REL| exact WF| exact EAR| exact EHV| exact (conj G23 ASTR9)
              | exact EA| exact EH| exact ET| exact EB| exact EP| exact EC| exact ES| exact EN| exact EST| idtac ].
      all: try lia.
      all: pose proof ZC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SYS & SB & _); first [exact SYS| exact SB]. }
    assert (LR11 : librep m11 d6 (pws c6) LA8 LBL8).
    { apply (LR_FRAME m9 m11 d6 (pws c6) LA8 LBL8 LR9); [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.arena_chain_blocks_of; exact CH8].
      intros a Ha. apply MU.
      assert (R : 0 <= a < ATOP /\ (a < A9 + 16 \/ A9 + 16 + nn <= a)).
      { destruct Ha as [Ha|[Ha|Ha]].
        - destruct Ha as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA8 ++ LBL8)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.fresh_apartSU st1 (ac_lb F) LA8 LBL8 (p9, A9, 16 + nn) b m9 HP9 HbL) as D.
          cbn [blk_addr blk_size fst snd] in D.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 HbL) as (Q1 & _ & _ & Q4 & _). clear - Hr D Q1 Q4 AH AL. lia.
        - destruct Ha as (b & Hb & Hr). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.In_lib_arena in Hb.
          assert (HbL : In b (ac_lb F ++ LA8 ++ LBL8)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.fresh_apartSU st1 (ac_lb F) LA8 LBL8 (p9, A9, 16 + nn) b m9 HP9 HbL) as D.
          cbn [blk_addr blk_size fst snd] in D.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 HbL) as (Q1 & _ & _ & Q4 & _). clear - Hr D Q1 Q4 AH AL. lia.
        - unfold PLIB_W_LO, PLIB_W_HI in Ha. clear - Ha BA1 BA4 BA5 AL AH. cbn in *. lia. }
      rewrite wa_unsigned by lia.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.wgrow_outside; [exact WG| lia| unfold VSIZE; lia| lia]. }
    assert (PWS : pws cM = pws c6) by (unfold pws; rewrite EHV; reflexivity).
    assert (VIEW : keep_viewSU librep copy' (A9 + 16) m11 dM (pws cM) ((p9, A9, 16 + nn) :: LA8) LBL8).
    { split; [| split].
      - exists p9, A9, (16 + nn), LA8, d6. split; [reflexivity|]. split; [exact EA|]. split; [exact EH|]. split; [exact ET|].
        split; [exact EB|]. rewrite PWS. exact LR11.
      - exact BA.
      - exists p9, A9, (16 + nn), LA8. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
        split; [lia|].
        split.
        + intros a Ha. split.
          * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.PDSL_STATICS. clear - Ha ZL BA1 BA4 BA5 AH. cbn in *. lia.
          * intros (b & Hb & Hr). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.In_lib_arena in Hb.
            assert (HbL : In b (ac_lb F ++ LA8 ++ LBL8)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.fresh_apartSU st1 (ac_lb F) LA8 LBL8 (p9, A9, 16 + nn) b m9 HP9 HbL) as D.
            cbn [blk_addr blk_size fst snd] in D. clear - Ha Hr D ZL. lia.
        + intros j Hj Hocc. rewrite PWS. rewrite EH in Hocc. rewrite !nthN_nth in *.
          pose proof (SLOTW m9 d6 (pws c6) LA8 LBL8 st1 (ac_lb F) (p9, A9, 16 + nn) m9 LR9 HP9 ltac:(cbn; lia) ltac:(cbn; lia)
                        (N.to_nat j) ltac:(lia)) as X.
          cbn [blk_addr fst] in X. apply X. exact Hocc. }
    apply (proj2 (MemInvSUc_NL (keep_viewSU librep copy' (A9 + 16)) hp F dM st1 m11 cM)).
    exists ((p9, A9, 16 + nn) :: LA8), LBL8. split; [exact NL| exact VIEW].
  Qed.

   
  Lemma locp27 : forall F W a, ExitKitUS.locale_tlsSU a -> pclientSU F W a.
  Proof using.
    intros F W a Ha. right. right.
    pose proof (ExitKitUS.exit_kit_cells_imgSU a (or_intror (or_intror Ha))) as (I1 & I2 & I3 & I4 & I5).
    assert (B : (PRELRO_LO <=? RATP - 48) && (RATP - 40 <=? GLOBALS_TOP) = true) by (vm_compute; reflexivity).
    apply andb_prop in B. destruct B as [B1 B2]. apply Z.leb_le in B1, B2. unfold ExitKitUS.locale_tlsSU in Ha.
    split; [lia|]. unfold plib_wSU.
    intros [H|[H|[H|H]]]; [exact (I2 H)| exact (I3 H)| exact (I4 H)| exact (I5 H)].
  Qed.

   
  Lemma tail27 : forall F (d : DS) (m0 : mem) (sv : list word) (dM : DS) stM (mM : mem) (cM : vmc) (locM : list byte)
      (copy' : list Z) (kf : bool) (mode sn off lenr lenS mask nn C : Z)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> length sv = 13%nat ->
    MemInvSUc (keep_viewSU librep copy' C) hp F dM stM mM cM -> dinv dM ->
    mf 0 d dM -> arm_room d ->
    rw_cells psegsUS mM (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsUS mM (ac_sp F - 352) [CB 248 locM] ->
    rw_cells psegsUS mM (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 sn)] ->
    presSU F (winArmSU F) m0 mM ->
    GzLocaleP.LOCALE_OK psegsUS m0 (Z_to_bv 64 RATP) ->
    Forall (fun b => 0 <= b < 256) copy' -> zlength copy' = nn -> 1 <= nn <= 65536 ->
    0 < C -> C + nn < 2^64 ->
    0 <= mode < 3 -> 0 < sn < 2^64 -> 0 <= off < sn -> 0 <= lenS < 2^64 -> 1 <= mask <= 255 ->
    (mode = 2 -> lenr = lenS) -> frm0 fc ->
    implM psegsUS
      (bindD (znote ps_so set_so_ps (mut_line27U kf (Z.to_N mode) sn off lenr mask)) (fun _ =>
       bindD (zreport ps_so set_so_ps (s"  out") 0 copy') (fun _ =>
       bindD (DslPrimD.dsl_hput DslZlib.Lz (z_killS zkill_def zkill_inf zkill_gz) (Z.b2z kf + 1)
                (Some (DslZlibS.obj_of_kind (Z.b2z kf + 1) copy')) nn) (fun _ =>
       retD DSL_OK))) dM) stM
      (arm_postSU librep hp F 27 d m0 sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - 352)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 (ac_sp F + SU_V_OFF))
             (Z_to_bv 64 mask) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (Z.b2z kf + 1)) (Z_to_bv 64 (Z.b2z kf))
             (Z_to_bv 64 nn) (Z_to_bv 64 off) (Z_to_bv 64 mode) x23 (Z_to_bv 64 lenS) (Z_to_bv 64 C) x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 SU27_KIND) fc None mM (seg_rom psegsUS)).
  Proof using HPUT KEEPFILE GZS_LE NOTE REP TW.
    intros until fc. intros AOK LSV MC DI MF0 ROOM SV LOC SN PRA LOC0 FBC ZLC NNR CP CBND MDR SNR OFR LSR MKR LEN FC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    assert (SPD16 : (ac_sp F - 352) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (SPDB : 0 <= ac_sp F - 352 <= 2^64) by lia.
    assert (ND : (SU_VNOTE_DEPTH <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (KK : Z.b2z kf + 1 = K_RAW \/ Z.b2z kf + 1 = K_ZBUF) by (destruct kf; [right| left]; reflexivity).
    pose proof (KEEPFILE (Z.b2z kf + 1) copy' C KK ltac:(lia)) as PL.
    pose proof PL as [PLV PLFR PLVM PLK PLC PLKILL PLFILE].
    set (Pv := keep_viewSU librep copy' C) in *.
    set (fr := CB 248 locM :: map C8 sv).
    assert (FRM : rw_cells psegsUS mM (ac_sp F - 352) fr).
    { unfold fr. change (CB 248 locM :: map C8 sv) with ([CB 248 locM] ++ map C8 sv).
      apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact LOC|]. cbn [cells_size csize].
      replace (ac_sp F - 352 + Z.of_nat 248) with (ac_sp F - 352 + SU_DS_SAVES_OFF) by (unfold SU_DS_SAVES_OFF; lia). exact SV. }
    assert (FSZ : Z.of_nat (cells_size fr) = 352) by (unfold fr; cbn [cells_size csize]; rewrite cs_mapC8_27U, LSV; reflexivity).
    pose proof MC as (LAm & LBLm & Vm & RELm & WFm & CHm & SCRm & HPm & CBKm & LRm & AEFm & SOm & PAYm & CFGm & IB1m & IB2m & IB3m
                      & ERRm & UPm & URm & SYSm & SBm & MEMIm & STm & AUXm & GZm).
    lazymatch type of GZm with _ /\ _ => destruct GZm as [GZm ASTRm] | _ => idtac end.
    assert (PCM : d_pc dM <= d_fe dM) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF0).
    pose proof (mf_out_bytes _ _ _ MF0) as OBM.
    pose proof (mut_line_len27U kf (Z.to_N mode) sn off lenr mask) as LLN.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su27_s9 _ (ac_sp F - 352) (Z.b2z kf) mode sn off lenS mask mM FR fc);
      [destruct kf; [right| left]; reflexivity| lia| lia| lia| exact MEMIm| exact SN|].
    apply evt_done.
    change AddrUS.f_dsl_note with note_siteGSU.P_DSL_NOTE_SU.
    eapply implMD_bind.
    { eapply (NOTE Pv hp PLFR PLVM TW F (ac_sp F - 352) dM stM mM cM ZF_mutate_kind _
                (mut_args27U kf mode sn off lenS mask) SU27_FMT [] fr).
      - exact AOK.
      - exact MC.
      - exact FRM.
      - rewrite FSZ; bnd27.
      - exact SPD16.
      - bnd27.
      - bnd27.
      - cbn [u64s map app]. apply bytes_at_nil. exact SPDB.
      - vm_compute. reflexivity.
      - apply mut_args_static27U; lia.
      - rewrite (mut_line_lenr27U kf mode sn off lenr lenS mask ltac:(lia) LEN). apply mut_renders27U; lia.
      - apply mut_fp_calls27U.
      - exact LLN.
      - apply mut_line_bytes27U.
      - unfold zlength. cbn [Datatypes.length Z.of_nat]. lia.
      - bnd27.
      - exact FC. }
    cbv beta. intros [] dN stN msN PON.
    destruct PON as (o0 & o1 & o2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & o3 & o4 & o5 & o6 & FRN & fcN & mN & -> & FCN & EDN & MCN
                     & FRMN & PRN & MUN & WMN).
    cbn [snd] in EDN, MCN. subst dN.
    set (lineN := mut_line27U kf (Z.to_N mode) sn off lenr mask) in *.
    set (dN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true lineN dM) in *.
    rewrite (ret_pc_even SU27_RET_NOTE) by (unfold SU27_RET_NOTE; cbn; lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf true lineN dM (proj2 LLN) PCM) as MFN. fold dN in MFN.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_dinv true lineN dM (proj2 LLN) ltac:(lia) DI) as DIN. fold dN in DIN.
    assert (MF0N : mf 1 d dN) by (apply (mf_mono (0 + 1)); [eapply mf_trans; [exact MF0| exact MFN| lia| lia]| lia]).
    pose proof (mf_out_bytes _ _ _ MF0N) as OBN.
    assert (PCN : d_pc dN <= d_fe dN) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF0N).
     
    pose proof MCN as (LAn & LBLn & Vn & RELn & WFn & CHn & SCRn & HPn & CBKn & LRn & AEFn & SOn & PAYn & CFGn & IB1n & IB2n & IB3n
                       & ERRn & URn' & URn & SYSn & SBn & MEMIn & STn & AUXn & GZn).
    pose proof LRn as (_ & BAn & _).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su27_s10 _ (ac_sp F - 352) mN FRN fcN). apply evt_done.
    change AddrUS.f_dsl_report with report_siteGPSU.P_DSL_REPORT_SU.
    replace (Z_to_bv 64 nn) with (Z_to_bv 64 (zlength copy')) by (rewrite ZLC; reflexivity).
    eapply implMD_bind.
    { eapply (REP Pv hp PLFR PLVM TW F (ac_sp F - 352) dN stN mN _ (s"  out") copy' SU27_OUT C 0 fr).
      - exact AOK.
      - exact MCN.
      - exact FRMN.
      - rewrite FSZ; bnd27.
      - exact SPD16.
      - bnd27.
      - bnd27.
      - vm_compute. reflexivity.
      - cbn. lia.
      - bnd27.
      - exact FBC.
      - unfold u8ro. exact BAn.
      - exact CP.
      - bnd27.
      - bnd27.
      - exact FCN. }
    cbv beta. intros [] dR stR msR POR.
    destruct POR as (r0 & r1 & r2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & r3 & r4 & r5 & r6 & FRR & fcR & mR & -> & FCR & EDR & MCR
                     & FRMR & PRR & MUR & WMR).
    cbn [snd] in EDR, MCR. subst dR.
    lazymatch type of MCR with MemInvSUc _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (firstn 239 ?l) _) _ _ _ => set (lineR := firstn 239 l) in * end.
    assert (LLR : zlength lineR <= 239) by (unfold lineR, zlength; rewrite length_firstn; lia).
    set (dR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true lineR dN) in *.
    rewrite (ret_pc_even SU27_RET_REP) by (unfold SU27_RET_REP; cbn; lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf true lineR dN LLR PCN) as MFR. fold dR in MFR.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_dinv true lineR dN LLR ltac:(lia) DIN) as DIR. fold dR in DIR.
    assert (MF0R : mf 2 d dR) by (apply (mf_mono (1 + 1)); [eapply mf_trans; [exact MF0N| exact MFR| lia| lia]| lia]).
    pose proof (mf_alloc_n _ _ _ MF0R) as ANR.
    assert (PCR : d_pc dR <= d_fe dR) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF0R).
     
    assert (PRAR : presSU F (winArmSU F) m0 mR).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans.
      - eapply SU_A15_lib.presSU_mono; [| exact PRN]. intros a X; left; exact X.
      - eapply SU_A15_lib.presSU_mono; [| exact PRR]. intros a X; left; exact X. }
    assert (LOCR : GzLocaleP.LOCALE_OK psegsUS mR (Z_to_bv 64 RATP))
      by exact (ExitKitUS.LOCALE_OK_magreeSU (pclientSU F (winArmSU F)) m0 mR PRAR (locp27 F _) LOC0).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su27_s11 _ (ac_sp F - 352) mR FRR fcR). apply evt_done.
    change AddrUS.f_dsl_hput with SU_DSL_HPUT.
    assert (ELN : Z.of_N (lengthN copy') = nn) by (rewrite lengthN_length; unfold zlength in ZLC; lia).
    rewrite <- ELN.
    replace (Z_to_bv 64 (zlength copy')) with (Z_to_bv 64 (Z.of_N (lengthN copy'))) by (rewrite ELN, ZLC; reflexivity).
    eapply implMD_bind.
    { eapply (HPUT Pv F dR stR mR _ (Z.b2z kf + 1) (DslZlibS.obj_of_kind (Z.b2z kf + 1) copy') C (Z.of_N (lengthN copy'))
                (ac_sp F - 352) fr).
      - exact PL.
      - exact AOK.
      - exact MCR.
      - exact DIR.
      - exact FRMR.
      - rewrite FSZ; bnd27.
      - exact SPD16.
      - bnd27.
      - unfold HPUT_DEPTH_SU, KILL_STACK_SU. pose proof GZS_LE as G. unfold GzCloseS.GZCLOSE_STACK_S in G. lia.
      - destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.obj_of_kind_casesSU (Z.b2z kf + 1) copy' KK)
          as [[EK E]|[EK E]]; rewrite E; unfold HdropModelS.kind_okS; exact EK.
      - intros g Eg. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.obj_of_kind_casesSU (Z.b2z kf + 1) copy' KK)
          as [[_ E]|[_ E]]; rewrite E in Eg; discriminate Eg.
      - bnd27.
      - unfold SU27_RET_HPUT. rewrite unsigned_lit by (cbn; lia). cbn. reflexivity.
      - exact FCR.
      - intros bs1 Hb. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.obj_of_kind_casesSU (Z.b2z kf + 1) copy' KK)
          as [[_ E]|[_ E]]; rewrite E in Hb; cbn in Hb.
        all: destruct Hb as [Hb|Hb]; inversion Hb; subst; exact FBC.
      - exact LOCR.
      - gzt. lia. }
    cbv beta. intros slot7 d7 st7 ms7 PO7.
    destruct PO7 as (ra7 & j0 & j1 & j2 & i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & j3 & j4 & j5 & j6 & FR7 & fc7 & m7 & dk & c7
                     & -> & FC7 & MC7 & FRM7 & PR7 & SLE & KFG & DIK & -> & DI7 & SLT7 & PW7).
    rewrite (ret_pc_even SU27_RET_HPUT) by (unfold SU27_RET_HPUT; cbn; lia).
     
    apply implMD_ret.
    eapply (su27_s12 _ (ac_sp F - 352) m7 FR7 fc7). apply evt_done.
    rewrite su27_exit_depi.
    unfold fr in FRM7. change (CB 248 locM :: map C8 sv) with ([CB 248 locM] ++ map C8 sv) in FRM7.
    pose proof (proj1 (rw_cells_app psegsUS _ _ _ _) FRM7) as [LOC7 SV7]. cbn [cells_size csize] in SV7.
    replace (ac_sp F - 352 + Z.of_nat 248) with (ac_sp F - 352 + SU_DS_SAVES_OFF) in SV7 by (unfold SU_DS_SAVES_OFF; lia).
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.u8DS_mfKU dR PCR) as M2.
    set (d1u := snd (HdropModelS.u8DS dR)) in *.
    assert (PC1 : d_pc d1u <= d_fe d1u) by (rewrite (mf_fe _ _ _ M2); exact (proj2 (mf_pc _ _ _ M2))).
    assert (M3' : mf 0 d1u (hclr slot7 d1u))
      by (unfold hclr; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.sd_h_mfKU; apply mf_refl; [lia| exact PC1]).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.kill_gz_mfKU (hclr slot7 d1u) dk KFG PC1) as M3.
    assert (MT : mf (2 + (0 + (0 + GzCloseM.GZCLOSE_TICKS_S))) d dk).
    { eapply mf_trans; [exact MF0R| | lia| gzt; lia].
      eapply mf_trans; [exact M2| | lia| gzt; lia].
      eapply mf_trans; [exact M3'| exact M3| lia| gzt; lia]. }
    eapply (exit27U F d _ m0 m7 sv _ _ st7 0 locM); [exact FC7| lia| exists c7; exact MC7| exact SV7| exact LOC7| |].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRAR|]. eapply SU_A15_lib.presSU_mono; [| exact PR7]. intros a X; left; exact X.
    - eapply mf_arm_frame; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.sd_h_mfKU; exact MT|].
      unfold ARM_OUT_MAX, ARM_NOTES_MAX. gzt. lia.
  Qed.

  

  Lemma mutate27_from_mask :
    forall (F : actxSU),
    forall (d : dstate bptr zt zobj),
    forall (st : PState),
    forall (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : bv 64),
    forall (sv : list (bv 64)),
    forall (loc : list (bv 8)),
    forall (FR : bvmap 5 (bv 64)),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : suactx_ok F),
    forall (c : vmc),
    forall (MC : MemInvSUc librep hp F d st m c),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (NB0 : eq (d_nbits d) 0),
    forall (LSV : eq (Datatypes.length sv) 13%nat),
    forall (SVC : rw_cells psegsUS m (Z.add (Z.sub (ac_sp F) 352) SU_DS_SAVES_OFF) (map C8 sv)),
    forall (LOC : rw_cells psegsUS m (Z.sub (ac_sp F) 352) (cons (CB 248 loc) nil)),
    forall (FC : frm0 fc),
    forall (GZR : gz_roomSU d),
    forall (XK : ExitKitUS.exit_kitSU m),
    forall (A16 : eq (Z.modulo (ac_sp F) 16) 0),
    forall (ALO : Z.le ATOP (ac_lo F)),
    forall (ALS : Z.le (Z.add (ac_lo F) 65536) (Z.sub (ac_sp F) 352)),
    forall (AAB : Z.le (Z.add (ac_sp F) 1184) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (PKC : eq (pk_cfg (ac_k F)) (ac_cfg F)),
    forall (RM1 : Z.le (d_pc d) (d_fe d)),
    forall (RM2 : Z.lt (Z.add (d_alloc_n d) 64) (Z.pow 2 31)),
    forall (RM3 : Z.lt (Z.add (d_out_bytes d) (Z.mul 239 64)) (Z.pow 2 62)),
    forall (EVO : eq SU_V_OFF 432),
    forall (SPD16 : eq (Z.modulo (Z.sub (ac_sp F) 352) 16) 0),
    forall (LA LBL : list block),
    forall (V : VAT psegsUS m (Z.add (ac_sp F) SU_V_OFF) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegsUS m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_ok m d LA),
    forall (HP : RHEAP st (app (ac_lb F) (app LA LBL)) m),
    forall (CBK : not (eq (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (LR : librep m d (pws c) LA LBL),
    forall (Hc27 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (ps_so st)),
    let P : list (bv 8) := to_bytes (d_prog d) in
    forall (PAY : bytes_at psegsUS m (ac_pay F) P),
    forall (CFG : bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB2 : Z.le (Z.add (ac_cfg F) (zlength (d_cfg d))) (ac_pay F)),
    forall (IB3 : Z.le (Z.add (ac_pay F) (zlength (d_prog d))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR : rw_cells psegsUS m RERRNO (cons (C4 (Z_to_bv 64 (zt_errno (d_t d)))) nil)),
    forall (UP : stdout_ptr_cells m),
    forall (UR : prelro_cells0 m),
    forall (SYS : TrampSysStmtSU.sys_cells m (zt_sys (d_t d))),
    forall (SB : sbufs_cellsSU m),
    forall (MEMI : mem_inv psegsUS m),
    forall (ST : stk psegsUS m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_ok m (ac_ab F)),
    forall (GZ : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : eq (h_p (nthN i (d_h d) h_empty)) (Some (ZO_gz g))), GzBoundS.gz_runU (d_steps d) g),
    forall (WFC : vmc_wf c),
    forall (PRE : U_u8.u8_pre (Z.add (ac_sp F) SU_V_OFF) c P),
    forall (PPOS : Z.lt 0 (ac_pay F)),
    forall (PTOP : Z.le (Z.add (ac_pay F) (zlength (d_prog d))) ATOP),
    forall (E1 : eq (mv_prog c) (ac_pay F)),
    forall (E2 : eq (mv_prog_len c) (zlength (d_prog d))),
    forall (E3 : eq (mv_pc c) (d_pc d)),
    forall (E4 : eq (mv_op_off c) (d_op_off d)),
    forall (E5 : eq (mv_frame_end c) (d_fe d)),
    forall (Erest : and (eq (mv_cfg c) (ac_cfg F)) (and (eq (mv_cfg_len c) (zlength (d_cfg d))) (and (eq (mv_repeats c) (d_repeats d)) (and (eq (mv_terse c) (zb (d_terse d))) (and (eq (mv_step_max c) (d_step_max d)) (and (eq (mv_budget c) (d_budget d)) (and (eq (mv_steps c) (d_steps d)) (and (eq (mv_n_ok c) (d_n_ok d)) (and (eq (mv_n_liberr c) (d_n_liberr d)) (and (eq (mv_n_skip c) (d_n_skip d)) (and (eq (mv_saw_liberr c) (zb (d_saw_liberr d))) (and (eq (mv_last_rc c) (d_last_rc d)) (and (eq (mv_n_chk c) (d_n_chk d)) (and (eq (mv_n_fail c) (d_n_fail d)) (and (eq (mv_failed c) (zb (d_failed d))) (and (eq (mv_alloc_base c) (d_alloc_base d)) (and (eq (mv_out_bytes c) (d_out_bytes d)) (and (eq (mv_out_written c) (d_out_written d)) (and (eq (mv_digest c) (d_digest d)) (and (eq (mv_rng c) (d_rng d)) (and (eq (mv_live c) (d_live d)) (and (hs_rel hp (d_h d) (mv_h c)) (and (eq (mv_bits c) (d_bits d)) (eq (mv_nbits c) (d_nbits d))))))))))))))))))))))))),
    forall (EB : eq (mv_bits c) (d_bits d)),
    forall (ENB : eq (mv_nbits c) (d_nbits d)),
    forall (PB : u8ro psegsUS m (mv_prog c) P),
    forall (FOK : dsl_flag_spec_r2.flag_ok c),
    forall (STlo : stk psegsUS m (ac_lo F) (Z.sub (ac_sp F) 352)),
    forall (SThi : stk psegsUS m (Z.sub (ac_sp F) 352) (ac_sp F)),
    let kf : bool := fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d) in
    forall (FV : eq (Z.b2z kf) (dsl_flag_spec_r2.flag_val c (to_bytes (d_prog d)))),
    let d1 : dstate bptr zt zobj := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d) in
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (dsl_flag_spec_r2.flag_vmc c (to_bytes (d_prog d)))),
    forall (WF1 : vm_wf d1),
    forall (DK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d d1),
    forall (MF1 : mf 0 d d1),
    forall (DI1 : dinv d1),
    let c1 : vmc := dsl_flag_spec_r2.flag_vmc c P in
    forall (KP : eq (d_prog d1) (d_prog d)),
    forall (KC : eq (d_cfg d1) (d_cfg d)),
    forall (KFE : eq (d_fe d1) (d_fe d)),
    forall (KH : eq (d_h d1) (d_h d)),
    forall (KT : eq (d_t d1) (d_t d)),
    forall (KA : eq (d_arena d1) (d_arena d)),
    forall (KB : eq (d_blocks d1) (d_blocks d)),
    forall (KS : eq (d_sched32 d1) (d_sched32 d)),
    forall (KN : eq (d_alloc_n d1) (d_alloc_n d)),
    forall (KOB : eq (d_out_bytes d1) (d_out_bytes d)),
    forall (KOW : eq (d_out_written d1) (d_out_written d)),
    forall (KDG : eq (d_digest d1) (d_digest d)),
    forall (KTE : eq (d_terse d1) (d_terse d)),
    let mb : Z := fst (A26D.u8D d1) in
    forall (EV2 : eq mb (U_u8.u8_val c1 P)),
    let d2 : dstate bptr zt zobj := snd (A26D.u8D d1) in
    let c2 : vmc := set_pc c1 (U_u8.u8_pc c1) in
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF2 : vm_wf d2),
    forall (DK2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d1 d2),
    forall (slot : N),
    forall (e : handle zobj),
    forall (d3 : dstate bptr zt zobj),
    forall (EG : eq (A26D.hgetD (Z.add (Z.b2z kf) 1) d2) (pair (Some (pair slot e)) d3)),
    let c3 : vmc := set_pc c2 (U_u8.u8_pc c2) in
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF3 : vm_wf d3),
    forall (DK3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d2 d3),
    forall (Ee : eq e (nthN slot (d_h d2) h_empty)),
    forall (SLT : N.lt slot 16),
    forall (HKe : eq (h_kind e) (Z.add (Z.b2z kf) 1)),
    forall (p : Z),
    let sn : Z := h_n e in
    forall (HRES : eq (H_hget.hget_res c2 P (Z.add (Z.b2z kf) 1)) (Some (pair (pair (Z.add (Z.b2z kf) 1) p) sn))),
    forall (o : zobj),
    forall (EO : eq (h_p e) (Some o)),
    forall (Hp : hp (Some o) p),
    forall (Pr : and (Z.le 0 p) (Z.lt p (Z.pow 2 64))),
    forall (PW : eq p (PA_stageSU.pword slot (mv_h c2))),
    forall (KP2 : eq (d_prog d2) (d_prog d1)),
    forall (EP2 : eq (to_bytes (d_prog d2)) P),
    forall (PS3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d2 d3),
    forall (PS2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d1 d2),
    forall (y1 y11 y12 y13 : bv 64),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (MU1 : munch (cons (pair (Z.add (Z.add (ac_sp F) SU_V_OFF) 16) (Z.add (Z.add (ac_sp F) SU_V_OFF) 24)) (cons (pair (Z.add (Z.add (ac_sp F) SU_V_OFF) 576) (Z.add (Z.add (ac_sp F) SU_V_OFF) 584)) (cons (pair (Z.sub (Z.sub (ac_sp F) 352) 16) (Z.sub (ac_sp F) 352)) nil))) m m1),
    forall (WM1 : wmono psegsUS m m1),
    forall (MI1 : mem_inv psegsUS m1),
    forall (V1 : VAT psegsUS m1 (Z.add (ac_sp F) SU_V_OFF) c1),
    forall (PB1 : u8ro psegsUS m1 (mv_prog c) P),
    forall (STlo1 : stk psegsUS m1 (ac_lo F) (Z.sub (ac_sp F) 352)),
    forall (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F)),
    forall (DST1 : eq (d_steps d1) (d_steps d)),
    forall (MC1 : MemInvSUc librep hp F d1 st m1 c1),
    forall (la lc lf : list (bv 8)),
    forall (w72 w128 : bv 64),
    forall (LL0 : rw_cells psegsUS m (Z.sub (ac_sp F) 352) (cons (CB 72 la) nil)),
    forall (L720 : rw_cells psegsUS m (Z.add (Z.sub (ac_sp F) 352) 72) (cons (C8 w72) nil)),
    forall (LC0 : rw_cells psegsUS m (Z.add (Z.sub (ac_sp F) 352) 80) (cons (CB 48 lc) nil)),
    forall (L1280 : rw_cells psegsUS m (Z.add (Z.sub (ac_sp F) 352) 128) (cons (C8 w128) nil)),
    forall (LF0 : rw_cells psegsUS m (Z.add (Z.sub (ac_sp F) 352) 136) (cons (CB 112 lf) nil)),
    forall (SV1 : rw_cells psegsUS m1 (Z.add (Z.sub (ac_sp F) 352) SU_DS_SAVES_OFF) (map C8 sv)),
    forall (LL1 : rw_cells psegsUS m1 (Z.sub (ac_sp F) 352) (cons (CB 72 la) nil)),
    forall (L721 : rw_cells psegsUS m1 (Z.add (Z.sub (ac_sp F) 352) 72) (cons (C8 w72) nil)),
    forall (LC1 : rw_cells psegsUS m1 (Z.add (Z.sub (ac_sp F) 352) 80) (cons (CB 48 lc) nil)),
    forall (L1281 : rw_cells psegsUS m1 (Z.add (Z.sub (ac_sp F) 352) 128) (cons (C8 w128) nil)),
    forall (LF1 : rw_cells psegsUS m1 (Z.add (Z.sub (ac_sp F) 352) 136) (cons (CB 112 lf) nil)),
    forall (PRA1 : presSU F (winArmSU F) m m1),
    forall (LA1 LBL1 : list block),
    forall (V1' : VAT psegsUS m1 (Z.add (ac_sp F) SU_V_OFF) c1),
    forall (REL1' : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1),
    forall (WF1' : vm_wf d1),
    forall (CH1 : arena_chain psegsUS m1 (mv_arena c1) (d_arena d1) LA1),
    forall (SCR1 : scratch_ok m1 d1 LA1),
    forall (HP1 : RHEAP st (app (ac_lb F) (app LA1 LBL1)) m1),
    forall (CBK1 : not (eq (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (LR1 : librep m1 d1 (pws c1) LA1 LBL1),
    forall (AEF1 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m1 d1),
    forall (SO1 : stdout_file m1 (ps_so st)),
    forall (PAY1 : bytes_at psegsUS m1 (ac_pay F) P),
    forall (CFG1 : bytes_at psegsUS m1 (ac_cfg F) (to_bytes (d_cfg d1))),
    forall (IB11 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB21 : Z.le (Z.add (ac_cfg F) (zlength (d_cfg d1))) (ac_pay F)),
    forall (IB31 : Z.le (Z.add (ac_pay F) (zlength (d_prog d1))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR1 : rw_cells psegsUS m1 RERRNO (cons (C4 (Z_to_bv 64 (zt_errno (d_t d1)))) nil)),
    forall (UP1 : stdout_ptr_cells m1),
    forall (UR1 : prelro_cells0 m1),
    forall (SYS1 : TrampSysStmtSU.sys_cells m1 (zt_sys (d_t d1))),
    forall (SB1 : sbufs_cellsSU m1),
    forall (MEMI1 : mem_inv psegsUS m1),
    forall (ST1' : stk psegsUS m1 (ac_lo F) (ac_sp F)),
    forall (AUX1 : rauxv_ok m1 (ac_ab F)),
    forall (GZ1 : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : eq (h_p (nthN i (d_h d1) h_empty)) (Some (ZO_gz g))), GzBoundS.gz_runU (d_steps d1) g),
    forall (WFC1 : vmc_wf c1),
    forall (PRE1 : U_u8.u8_pre (Z.add (ac_sp F) SU_V_OFF) c1 P),
    forall (PTOP1 : Z.le (Z.add (ac_pay F) (zlength (d_prog d))) ATOP),
    forall (E11 : eq (mv_prog c1) (ac_pay F)),
    forall (E21 : eq (mv_prog_len c1) (zlength (d_prog d1))),
    forall (E31 : eq (mv_pc c1) (d_pc d1)),
    forall (E41 : eq (mv_op_off c1) (d_op_off d1)),
    forall (E51 : eq (mv_frame_end c1) (d_fe d1)),
    forall (PBc1 : u8ro psegsUS m1 (mv_prog c1) P),
    forall (z11 z12 z13 : bv 64),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (MU2 : munch (cons (pair (Z.add (Z.add (ac_sp F) SU_V_OFF) 16) (Z.add (Z.add (ac_sp F) SU_V_OFF) 24)) nil) m1 m2),
    forall (WM2 : wmono psegsUS m1 m2),
    forall (MI2 : mem_inv psegsUS m2),
    forall (V2 : VAT psegsUS m2 (Z.add (ac_sp F) SU_V_OFF) c2),
    forall (PB2 : u8ro psegsUS m2 (mv_prog c1) P),
    forall (MBR : and (Z.le 0 mb) (Z.lt mb 256)),
    forall (PRE2 : U_u8.u8_pre (Z.add (ac_sp F) SU_V_OFF) c2 P),
    forall (SV2 : rw_cells psegsUS m2 (Z.add (Z.sub (ac_sp F) 352) SU_DS_SAVES_OFF) (map C8 sv)),
    forall (L1282 : rw_cells psegsUS m2 (Z.add (Z.sub (ac_sp F) 352) 128) (cons (C8 w128) nil)),
    forall (STlo2 : stk psegsUS m2 (ac_lo F) (Z.sub (ac_sp F) 352)),
    forall (m3 : forall _ : bv 64, option (bv 8)),
    forall (C3 : rw_cells psegsUS m3 (Z.add (Z.sub (ac_sp F) 352) 128) (cons (C8 (Z_to_bv 64 0)) nil)),
    forall (MU3 : munch (cons (pair (Z.add (Z.sub (ac_sp F) 352) 128) (Z.add (Z.sub (ac_sp F) 352) 136)) nil) m2 m3),
    forall (WM3 : wmono psegsUS m2 m3),
    forall (MI3 : mem_inv psegsUS m3),
    forall (V3 : VAT psegsUS m3 (Z.add (ac_sp F) SU_V_OFF) c2),
    forall (F21 : eq (mv_prog c2) (ac_pay F)),
    forall (F22 : eq (mv_prog_len c2) (zlength (d_prog d2))),
    forall (PLEN2 : Z.le (Z.add (mv_prog c2) (mv_prog_len c2)) (ac_lo F)),
    forall (PB3 : u8ro psegsUS m3 (mv_prog c2) P),
    forall (STlo3 : stk psegsUS m3 (ac_lo F) (Z.sub (ac_sp F) 352)),
    forall (h1 h11 h12 h13 h14 h15 : bv 64),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (MU4 : munch (cons (pair (Z.add (Z.add (ac_sp F) SU_V_OFF) 16) (Z.add (Z.add (ac_sp F) SU_V_OFF) 24)) (cons (pair (Z.add (Z.sub (ac_sp F) 352) 128) (Z.add (Z.add (Z.sub (ac_sp F) 352) 128) 8)) (cons (pair (Z.sub (Z.sub (ac_sp F) 352) 32) (Z.sub (ac_sp F) 352)) nil))) m3 m4),
    forall (WM4 : wmono psegsUS m3 m4),
    forall (MI4 : mem_inv psegsUS m4),
    forall (V4 : VAT psegsUS m4 (Z.add (ac_sp F) SU_V_OFF) c3),
    forall (PB4 : u8ro psegsUS m4 (mv_prog c2) P),
    forall (STlo4 : stk psegsUS m4 (ac_lo F) (Z.sub (ac_sp F) 352)),
    forall (OC4 : rw_cells psegsUS m4 (Z.add (Z.sub (ac_sp F) 352) 128) (cons (C8 (Z_to_bv 64 sn)) nil)),
    let W14 : list (prod Z Z) := cons (pair (Z.add (Z.add (ac_sp F) SU_V_OFF) 16) (Z.add (Z.add (ac_sp F) SU_V_OFF) 24)) (cons (pair (Z.add (Z.sub (ac_sp F) 352) 128) (Z.add (Z.sub (ac_sp F) 352) 136)) (cons (pair (Z.sub (Z.sub (ac_sp F) 352) 32) (Z.sub (ac_sp F) 352)) nil)) in
    forall (MU14 : munch W14 m1 m4),
    forall (WM14 : wmono psegsUS m1 m4),
    forall (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F)),
    forall (DK13 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d1 d3),
    forall (QP : eq (d_prog d3) (d_prog d1)),
    forall (QC : eq (d_cfg d3) (d_cfg d1)),
    forall (QFE : eq (d_fe d3) (d_fe d1)),
    forall (QH : eq (d_h d3) (d_h d1)),
    forall (QT : eq (d_t d3) (d_t d1)),
    forall (QA : eq (d_arena d3) (d_arena d1)),
    forall (QB : eq (d_blocks d3) (d_blocks d1)),
    forall (QS : eq (d_sched32 d3) (d_sched32 d1)),
    forall (QN : eq (d_alloc_n d3) (d_alloc_n d1)),
    forall (PS13 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d1 d3),
    forall (MC4 : MemInvSUc librep hp F d3 st m4 c3),
    forall (SV4 : rw_cells psegsUS m4 (Z.add (Z.sub (ac_sp F) 352) SU_DS_SAVES_OFF) (map C8 sv)),
    forall (LL4 : rw_cells psegsUS m4 (Z.sub (ac_sp F) 352) (cons (CB 72 la) nil)),
    forall (L724 : rw_cells psegsUS m4 (Z.add (Z.sub (ac_sp F) 352) 72) (cons (C8 w72) nil)),
    forall (LC4 : rw_cells psegsUS m4 (Z.add (Z.sub (ac_sp F) 352) 80) (cons (CB 48 lc) nil)),
    forall (LF4 : rw_cells psegsUS m4 (Z.add (Z.sub (ac_sp F) 352) 136) (cons (CB 112 lf) nil)),
    forall (loc4 : list (bv 8)),
    forall (LOC4 : rw_cells psegsUS m4 (Z.sub (ac_sp F) 352) (cons (CB 248 loc4) nil)),
    forall (PRA4 : presSU F (winArmSU F) m m4),
    forall (PC1 : Z.le (d_pc d1) (d_fe d1)),
    forall (MF3 : mf 0 d d3),
    forall (AF3 : arm_frame d d3),
    forall (INe : In e (d_h d2)),
    forall (VH : forall (x : handle zobj) (_ : In x (d_h d2)), and (and (Z.le 0 (h_kind x)) (Z.le (h_kind x) 64)) (and (Z.le 0 (h_n x)) (Z.lt (h_n x) (Z.pow 2 64)))),
    forall (HNR : and (Z.le 0 sn) (Z.lt sn (Z.pow 2 64))),
    forall (PPOS' : Z.lt 0 p),
    forall (SNZ : not (eq sn 0)),
    forall (HG1 : eq (fst (A26D.hgetD (Z.add (Z.b2z kf) 1) (snd (A26D.choiceD 3 d1)))) (Some (pair slot e))),
    forall (HKK : or (eq (Z.add (Z.b2z kf) 1) K_RAW) (eq (Z.add (Z.b2z kf) 1) K_ZBUF)),
    forall (bs : list Z),
    forall (pA : bptr),
    forall (A0 tA : Z),
    forall (Ho : or (eq o (ZO_raw bs)) (eq o (ZO_zbuf bs))),
    forall (Eb : eq (zobj_bytes o) bs),
    forall (EN : eq sn (zlength bs)),
    forall (EA : eq (PA_stageSU.pword slot (mv_h c1)) (Z.add A0 16)),
    forall (INA : In (pair (pair pA A0) tA) (lib_arena LA1)),
    forall (SZ : Z.le (Z.add 16 (zlength bs)) tA),
    forall (BA : bytes_at psegsUS m1 (Z.add A0 16) (to_bytes bs)),
    forall (PA0 : eq p (Z.add A0 16)),
    forall (FBS : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) bs),
    let o16 : Z := fst (A26D.u16D d3) in
    forall (EV4 : eq o16 (H_u16.u16_val c3 P)),
    let d4 : dstate bptr zt zobj := snd (A26D.u16D d3) in
    let c4 : vmc := set_pc c3 (H_u16.u16_pc c3 P) in
    forall (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4),
    forall (WF4 : vm_wf d4),
    forall (DK4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d3 d4),
    forall (PS4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d3 d4),
    forall (EP3 : eq (to_bytes (d_prog d3)) P),
    let l16 : Z := fst (A26D.u16D d4) in
    forall (EV5 : eq l16 (H_u16.u16_val c4 P)),
    let d5 : dstate bptr zt zobj := snd (A26D.u16D d4) in
    let c5 : vmc := set_pc c4 (H_u16.u16_pc c4 P) in
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (WF5 : vm_wf d5),
    forall (DK5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d4 d5),
    forall (PS5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d4 d5),
    forall (KP4 : eq (d_prog d4) (d_prog d3)),
    forall (EP4 : eq (to_bytes (d_prog d4)) P),
    let xb : Z := fst (A26D.u8D d5) in
    forall (EV6 : eq xb (U_u8.u8_val c5 P)),
    let d6 : dstate bptr zt zobj := snd (A26D.u8D d5) in
    let c6 : vmc := set_pc c5 (U_u8.u8_pc c5) in
    forall (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c6),
    forall (WF6 : vm_wf d6),
    forall (DK6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d5 d6),
    forall (KP5 : eq (d_prog d5) (d_prog d4)),
    forall (EP5 : eq (to_bytes (d_prog d5)) P),
    forall (PS6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d5 d6),
    forall (PRE3 : U_u8.u8_pre (Z.add (ac_sp F) SU_V_OFF) c3 P),
    forall (PRE4 : U_u8.u8_pre (Z.add (ac_sp F) SU_V_OFF) c4 P),
    forall (PRE5 : U_u8.u8_pre (Z.add (ac_sp F) SU_V_OFF) c5 P),
    forall (MP3 : eq (mv_prog c3) (ac_pay F)),
    forall (PL3 : Z.le (Z.add (mv_prog c3) (mv_prog_len c3)) (ac_lo F)),
    forall (MP4 : eq (mv_prog c4) (ac_pay F)),
    forall (PL4 : Z.le (Z.add (mv_prog c4) (mv_prog_len c4)) (ac_lo F)),
    forall (MP5 : eq (mv_prog c5) (ac_pay F)),
    forall (PL5 : Z.le (Z.add (mv_prog c5) (mv_prog_len c5)) (ac_lo F)),
    forall (PLN3 : eq (Z.of_nat (Datatypes.length P)) (mv_prog_len c3)),
    forall (PCF3 : Z.le (mv_pc c3) (mv_frame_end c3)),
    forall (PLN4 : eq (Z.of_nat (Datatypes.length P)) (mv_prog_len c4)),
    forall (PCF4 : Z.le (mv_pc c4) (mv_frame_end c4)),
    forall (UB4 : and (Z.le 0 (fst (H_u16.u16_fun (mv_frame_end c3) P (mv_pc c3)))) (Z.lt (fst (H_u16.u16_fun (mv_frame_end c3) P (mv_pc c3))) (Z.pow 2 16))),
    forall (UB5 : and (Z.le 0 (fst (H_u16.u16_fun (mv_frame_end c4) P (mv_pc c4)))) (Z.lt (fst (H_u16.u16_fun (mv_frame_end c4) P (mv_pc c4))) (Z.pow 2 16))),
    forall (O16R : and (Z.le 0 o16) (Z.lt o16 65536)),
    forall (L16R : and (Z.le 0 l16) (Z.lt l16 65536)),
    forall (XBR : and (Z.le 0 xb) (Z.lt xb 256)),
    forall (SNR : and (Z.lt 0 sn) (Z.lt sn (Z.pow 2 64))),
    forall (MP2 : eq (mv_prog c2) (ac_pay F)),
    forall (PB4' : u8ro psegsUS m4 (mv_prog c3) P),
    forall (q1 q11 q12 q13 q14 q15 : bv 64),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MU5 : munch (cons (pair (Z.add (Z.add (ac_sp F) SU_V_OFF) 16) (Z.add (Z.add (ac_sp F) SU_V_OFF) 24)) (cons (pair (Z.sub (Z.sub (ac_sp F) 352) 32) (Z.sub (ac_sp F) 352)) nil)) m4 m5),
    forall (WM5 : wmono psegsUS m4 m5),
    forall (MI5 : mem_inv psegsUS m5),
    forall (V5 : VAT psegsUS m5 (Z.add (ac_sp F) SU_V_OFF) (set_pc c3 (H_u16.u16_pc c3 P))),
    forall (PB5 : u8ro psegsUS m5 (mv_prog c3) P),
    forall (STlo5 : stk psegsUS m5 (ac_lo F) (Z.sub (ac_sp F) 352)),
    forall (OC5 : rw_cells psegsUS m5 (Z.add (Z.sub (ac_sp F) 352) 128) (cons (C8 (Z_to_bv 64 sn)) nil)),
    forall (PB5' : u8ro psegsUS m5 (mv_prog c4) P),
    forall (r1 r11 r12 r13 r14 r15 : bv 64),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU6 : munch (cons (pair (Z.add (Z.add (ac_sp F) SU_V_OFF) 16) (Z.add (Z.add (ac_sp F) SU_V_OFF) 24)) (cons (pair (Z.sub (Z.sub (ac_sp F) 352) 32) (Z.sub (ac_sp F) 352)) nil)) m5 m6),
    forall (WM6 : wmono psegsUS m5 m6),
    forall (MI6 : mem_inv psegsUS m6),
    forall (V6 : VAT psegsUS m6 (Z.add (ac_sp F) SU_V_OFF) (set_pc c4 (H_u16.u16_pc c4 P))),
    forall (PB6 : u8ro psegsUS m6 (mv_prog c4) P),
    forall (STlo6 : stk psegsUS m6 (ac_lo F) (Z.sub (ac_sp F) 352)),
    evt psegsUS (fun ms' : machine_state => implM psegsUS (bindD (dsl_dup raw_malloc Lz (zfirstn (if N.eqb (N.modulo (Z.to_N mb) 3) 1 then if Z.eqb (Z.modulo o16 sn) 0 then 1 else Z.modulo o16 sn else sn) bs) 0) (fun c0 : option (list Z) => match c0 with | Some copy => bindD (if N.eqb (N.modulo (Z.to_N mb) 3) 0 then ret (pair (set_nthN (Z.to_N (Z.modulo o16 sn)) copy (Z.lxor (nthN (Z.to_N (Z.modulo o16 sn)) copy 0) (Z.add (Z.modulo xb 255) 1))) 0) else if N.eqb (N.modulo (Z.to_N mb) 3) 2 then bindD (dsl_fill (Z.to_N (if Z.ltb (Z.sub (if N.eqb (N.modulo (Z.to_N mb) 3) 1 then if Z.eqb (Z.modulo o16 sn) 0 then 1 else Z.modulo o16 sn else sn) (Z.modulo o16 sn)) (Z.add 1 (Z.modulo l16 sn)) then Z.sub (if N.eqb (N.modulo (Z.to_N mb) 3) 1 then if Z.eqb (Z.modulo o16 sn) 0 then 1 else Z.modulo o16 sn else sn) (Z.modulo o16 sn) else Z.add 1 (Z.modulo l16 sn)))) (fun fb : list Z => ret (pair (app (firstn (Z.to_nat (Z.modulo o16 sn)) copy) (app fb (skipn (Z.to_nat (Z.add (Z.modulo o16 sn) (if Z.ltb (Z.sub (if N.eqb (N.modulo (Z.to_N mb) 3) 1 then if Z.eqb (Z.modulo o16 sn) 0 then 1 else Z.modulo o16 sn else sn) (Z.modulo o16 sn)) (Z.add 1 (Z.modulo l16 sn)) then Z.sub (if N.eqb (N.modulo (Z.to_N mb) 3) 1 then if Z.eqb (Z.modulo o16 sn) 0 then 1 else Z.modulo o16 sn else sn) (Z.modulo o16 sn) else Z.add 1 (Z.modulo l16 sn)))) copy))) (if Z.ltb (Z.sub (if N.eqb (N.modulo (Z.to_N mb) 3) 1 then if Z.eqb (Z.modulo o16 sn) 0 then 1 else Z.modulo o16 sn else sn) (Z.modulo o16 sn)) (Z.add 1 (Z.modulo l16 sn)) then Z.sub (if N.eqb (N.modulo (Z.to_N mb) 3) 1 then if Z.eqb (Z.modulo o16 sn) 0 then 1 else Z.modulo o16 sn else sn) (Z.modulo o16 sn) else Z.add 1 (Z.modulo l16 sn)))) else ret (pair copy (Z.add 1 (Z.modulo l16 sn)))) (fun '(pair copy' lenr) => bindD (znote ps_so set_so_ps (app (s "mutate kind=") (app (if kf then s "zbuf" else s "raw") (app (s " mode=") (app (udecN (N.modulo (Z.to_N mb) 3)) (app (s " src=") (app (udecZ sn) (app (s " off=") (app (udecZ (Z.modulo o16 sn)) (app (s " len=") (app (udecZ (if N.eqb (N.modulo (Z.to_N mb) 3) 2 then lenr else 0)) (app (s " mask=") (app (hex2 (Z.add (Z.modulo xb 255) 1)) nl))))))))))))) (fun _ : unit => bindD (zreport ps_so set_so_ps (s "  out") 0 copy') (fun _ : unit => bindD (dsl_hput Lz (z_killS zkill_def zkill_inf zkill_gz) (Z.add (Z.b2z kf) 1) (Some (obj_of_kind (Z.add (Z.b2z kf) 1) copy')) (if N.eqb (N.modulo (Z.to_N mb) 3) 1 then if Z.eqb (Z.modulo o16 sn) 0 then 1 else Z.modulo o16 sn else sn)) (fun _ : N => ret DSL_OK)))) | None => ret DSL_SKIP end) d6) st (arm_postSU librep hp F 27 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') (MS (mkR r1 (Z_to_bv 64 (Z.sub (ac_sp F) 352)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (Z.add (ac_sp F) SU_V_OFF)) (Z_to_bv 64 2) (Z_to_bv 64 l16) r11 r12 r13 r14 r15 a6 a7 (Z_to_bv 64 (Z.add (Z.b2z kf) 1)) (Z_to_bv 64 (Z.b2z kf)) (Z_to_bv 64 mb) (Z_to_bv 64 o16) s6 s7 (Z_to_bv 64 p) (Z_to_bv 64 sn) s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 SU27_RET_U16B) fc None m6 (seg_rom psegsUS)).
  Proof using GZS_LE HPUT KEEPFILE LR_ARENA LR_BYTES LR_FRAME LR_HP_NONE LR_HP_NZ LR_KINDS LR_VM MAL NOTE REP SLOTW TW ZS.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SVC LOC FC GZR XK A16 ALO ALS AAB AB47 INB PKC RM1 RM2 RM3 EVO SPD16 LA LBL V REL WF CH SCR HP CBK LR Hc27 SO P PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ WFC PRE PPOS PTOP E1 E2 E3 E4 E5 Erest EB ENB PB FOK STlo SThi kf FV d1 REL1 WF1 DK1 MF1 DI1 c1 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE mb EV2 d2 c2 REL2 WF2 DK2 slot e d3 EG c3 REL3 WF3 DK3 Ee SLT HKe p sn HRES o EO Hp Pr PW KP2 EP2 PS3 PS2 y1 y11 y12 y13 m1 MU1 WM1 MI1 V1 PB1 STlo1 ST1 DST1 MC1 la lc lf w72 w128 LL0 L720 LC0 L1280 LF0 SV1 LL1 L721 LC1 L1281 LF1 PRA1 LA1 LBL1 V1' REL1' WF1' CH1 SCR1 HP1 CBK1 LR1 AEF1 SO1 PAY1 CFG1 IB11 IB21 IB31 ERR1 UP1 UR1 SYS1 SB1 MEMI1 ST1' AUX1 GZ1 WFC1 PRE1 PTOP1 E11 E21 E31 E41 E51 PBc1 z11 z12 z13 m2 MU2 WM2 MI2 V2 PB2 MBR PRE2 SV2 L1282 STlo2 m3 C3 MU3 WM3 MI3 V3 F21 F22 PLEN2 PB3 STlo3 h1 h11 h12 h13 h14 h15 m4 MU4 WM4 MI4 V4 PB4 STlo4 OC4 W14 MU14 WM14 ST4 DK13 QP QC QFE QH QT QA QB QS QN PS13 MC4 SV4 LL4 L724 LC4 LF4 loc4 LOC4 PRA4 PC1 MF3 AF3 INe VH HNR PPOS' SNZ HG1 HKK bs pA A0 tA Ho Eb EN EA INA SZ BA PA0 FBS o16 EV4 d4 c4 REL4 WF4 DK4 PS4 EP3 l16 EV5 d5 c5 REL5 WF5 DK5 PS5 KP4 EP4 xb EV6 d6 c6 REL6 WF6 DK6 KP5 EP5 PS6 PRE3 PRE4 PRE5 MP3 PL3 MP4 PL4 MP5 PL5 PLN3 PCF3 PLN4 PCF4 UB4 UB5 O16R L16R XBR SNR MP2 PB4' q1 q11 q12 q13 q14 q15 m5 MU5 WM5 MI5 V5 PB5 STlo5 OC5 PB5' r1 r11 r12 r13 r14 r15 m6 MU6 WM6 MI6 V6 PB6 STlo6.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
     
    assert (OC6 : rw_cells psegsUS m6 (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 sn)]) by tr27 OC5 MU6 WM6.
    assert (L725 : rw_cells psegsUS m5 (ac_sp F - 352 + 72) [C8 w72]) by tr27 L724 MU5 WM5.
    assert (L726 : rw_cells psegsUS m6 (ac_sp F - 352 + 72) [C8 w72]) by tr27 L725 MU6 WM6.
    eapply (su27_s5 _ (ac_sp F - 352) sn mb o16 l16 w72 m6 FR fc); [lia| lia| lia| lia| exact MI6| exact OC6| exact L726|].
    intros m7 C72 MU7 WM7 MI7 w11 w12.
    change AddrUS.f_dsl_u8 with U_u8.U_DSL_U8.
    assert (V7 : VAT psegsUS m7 (ac_sp F + SU_V_OFF) c5)
      by (unfold VAT in *; eapply rw_cells_transport; [exact V6| exact MU7| exact WM7| rewrite vcells_size; cbn; unfold SU_V_OFF, VSIZE in *; lia]).
    assert (PB7 : u8ro psegsUS m7 (mv_prog c5) P).
    { pose proof PRE4 as (_ & _ & _ & _ & PLc & _). unfold u8ro in *. rewrite MP5, <- MP4.
      eapply bytes_at_transport; [exact PB6| exact MU7|]. cbn [disjoint_from]. split; [| exact I]. left. rewrite PLc. lia. }
    eapply evt_cut; [eapply U_u8.dsl_u8_spec; [exact V7| exact PB7| exact MI7| exact PRE5]|].
    cbv beta. intros ms8 (z21 & z22 & z23 & m8 & -> & MU8 & WM8 & MI8 & V8 & PB8).
    rewrite (ret_pc_even SU27_RET_U8B) by (unfold SU27_RET_U8B; cbn; lia).
    rewrite <- EV6.
     
    set (W48 := [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - 352 - 32, ac_sp F - 352);
                 (ac_sp F - 352 + 72, ac_sp F - 352 + 80)]).
    assert (MU48 : munch W48 m4 m8).
    { eapply munch_trans; [eapply munch_trans; [eapply munch_trans|]|].
      - eapply munch_weaken; [| exact MU5]. unfold W48. subfp27.
      - eapply munch_weaken; [| exact MU6]. unfold W48. subfp27.
      - eapply munch_weaken; [| exact MU7]. unfold W48. subfp27.
      - eapply munch_weaken; [| exact MU8]. unfold W48. subfp27. }
    assert (WM48 : wmono psegsUS m4 m8)
      by (eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [exact WM5| exact WM6]| exact WM7]| exact WM8]).
    assert (STlo8 : stk psegsUS m8 (ac_lo F) (ac_sp F - 352))
      by (eapply stk_transport_disjoint; [eapply stk_transport_disjoint; [exact STlo6| exact MU7| exact WM7| cbn; lia]| exact MU8| exact WM8
          | cbn; unfold SU_V_OFF in *; lia]).
    assert (ST8 : stk psegsUS m8 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsUS m4 (ac_sp F - 352) (ac_sp F - 352 + 72) (ac_sp F) ltac:(eapply stk_split; [exact ST4| lia]) ltac:(lia))
        as [SA8 SB8].
      destruct (stk_split psegsUS m4 (ac_sp F - 352 + 72) (ac_sp F - 352 + 80) (ac_sp F) SB8 ltac:(lia)) as [_ SC8].
      eapply stk_merge; [exact STlo8| | lia].
      eapply stk_merge; [eapply stk_transport_disjoint; [exact SA8| exact MU48| exact WM48| unfold W48; cbn; unfold SU_V_OFF in *; lia]| | lia].
      eapply stk_merge; [| eapply stk_transport_disjoint; [exact SC8| exact MU48| exact WM48| unfold W48; cbn; unfold SU_V_OFF in *; lia]| lia].
      replace (ac_sp F - 352 + 80) with (ac_sp F - 352 + 72 + Z.of_nat (cells_size [C8 (Z_to_bv 64 l16)])) by (cbn; lia).
      apply stk_of_rw_cells. eapply rw_cells_transport; [exact C72| exact MU8| exact WM8| cbn; unfold SU_V_OFF in *; lia]. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans _ _ _ DK4 DK5) DK6) as DK36.
    pose proof DK36 as (RP & RC & RFE & RH & RT & RA & RB & RS & RN & _).
    pose proof (prstep_trans27U _ _ _ (prstep_trans27U _ _ _ PS4 PS5) PS6) as PS36.
    assert (MC8 : MemInvSUc librep hp F d6 st m8 c6).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d3 d6 st m4 m8 W48 c3 c6 AOK MC4 MU48 WM48);
        try first [exact MI8| exact ST8| exact V8| exact REL6| exact WF6| exact RA| exact RH| exact RT| exact RB| exact RP| exact RC
                  | exact RS| exact RN| exact (prstep_steps27U _ _ PS36)| (apply Z.eq_le_incl; symmetry; exact (prstep_steps27U _ _ PS36))| reflexivity| (subst c6 c5 c4; vmcbn; reflexivity)].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow, W48.
      repeat (apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF in *; lia|]). apply Forall_nil. }
    assert (SV8 : rw_cells psegsUS m8 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)) by tr27s SV4 MU48 WM48.
    assert (LL8 : rw_cells psegsUS m8 (ac_sp F - 352) [CB 72 la]) by tr27 LL4 MU48 WM48.
    assert (LC8 : rw_cells psegsUS m8 (ac_sp F - 352 + 80) [CB 48 lc]) by tr27 LC4 MU48 WM48.
    assert (LF8 : rw_cells psegsUS m8 (ac_sp F - 352 + 136) [CB 112 lf]) by tr27 LF4 MU48 WM48.
    assert (OC8 : rw_cells psegsUS m8 (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 sn)]) by tr27 OC4 MU48 WM48.
    assert (C728 : rw_cells psegsUS m8 (ac_sp F - 352 + 72) [C8 (Z_to_bv 64 l16)]) by tr27 C72 MU8 WM8.
    destruct (loc_merge27U m8 (ac_sp F - 352) la lc lf _ _ LL8 C728 LC8 OC8 LF8) as [loc8 LOC8].
    destruct MC4 as (LA4 & LBL4 & MC4r). pose proof MC4r as (_ & _ & _ & _ & _ & HP4 & _).
    assert (PRA8 : presSU F (winArmSU F) m m8).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA4|].
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.presSU_arm F st LA4 LBL4 m4 m8 W48 []); [exact HP4| exact AOK| exact MU48| exact WM48| | intros iv []].
      unfold W48.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_nil. }
    assert (PC3 : d_pc d3 <= d_fe d3) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF3).
    assert (MF6 : mf 0 d d6) by (eapply mf_plus0_27U; [exact MF3| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS36 PC3)| lia]).
    assert (AF6 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
     
    pose proof (Z.mod_pos_bound o16 sn ltac:(lia)) as OFR.
    pose proof (Z.mod_pos_bound mb 3 ltac:(lia)) as MDR.
    eapply (su27_s6 _ (ac_sp F - 352) sn xb (mb mod 3) (o16 mod sn) m8 FR fc); [lia| lia| lia| lia| exact MI8| exact OC8|].
    rewrite (newn_eq27U mb (o16 mod sn) sn) by lia.
    pose proof (newn_range27U (mb mod 3) (o16 mod sn) sn ltac:(lia)) as NNR.
    set (nn := su27_newn (mb mod 3) (o16 mod sn) sn) in *.
    apply evt_done. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_sites.implMD_bind_cps. unfold DslPrimD.dsl_dup.
    rewrite (dup_len27U nn bs) by lia. change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. rewrite N.add_0_r.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su27_s6t _ (ac_sp F - 352) nn m8 FR fc); [lia| intros CAP| intros CAP].
    {  
      replace (65536 <? Z.to_N nn)%N with true by (symmetry; apply N.ltb_lt; lia). cbn [orb].
      apply evt_done. apply implMD_ret. apply evt_done. cbv beta iota delta [fst snd]. apply implMD_ret. apply evt_done. rewrite su27_exit_depi.
      eapply (exit27U F d d6 m m8 sv _ _ st 2 loc8); [exact FC| lia| exists c6; exact MC8| exact SV8| exact LOC8| exact PRA8| exact AF6]. }
    replace (65536 <? Z.to_N nn)%N with false by (symmetry; apply N.ltb_ge; lia). cbn [orb].
    change (65536 <? 0)%N with false. cbn [orb].
    apply evt_done. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_sites.implMD_bind_cps.
     
    change AddrUS.f_dsl_zalloc with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.U_DSL_ZALLOC.
    pose proof (ZS LR_FRAME LR_VM LR_ARENA MAL TW) as ZB.
    pose proof MC8 as (LA8 & LBL8 & V8' & REL8 & WF8 & CH8 & SCR8 & HP8 & CBK8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38
                       & ERR8 & UP8 & UR8 & SYS8 & SB8 & MEMI8 & ST8' & AUX8 & GZ8).
    lazymatch type of GZ8 with _ /\ _ => destruct GZ8 as [GZ8 ASTR8] | _ => idtac end.
     
    assert (HL2 : length (d_h d2) = 16%nat) by exact (vw_h_len _ WF2).
    assert (EH6 : d_h d6 = d_h d2) by (rewrite RH; exact (proj1 (proj2 (proj2 (proj2 DK3))))).
    assert (NTH6 : h_p (nthN slot (d_h d6) h_empty) = Some o) by (rewrite EH6, <- Ee; exact EO).
    destruct (LR_BYTES m8 d6 (pws c6) LA8 LBL8 slot o bs LR8 SLT NTH6 Ho) as (_ & BA8 & pS & AS & tS & INS & EAS & SZS).
    assert (PWS6 : nthN slot (pws c6) 0 = p).
    { pose proof REL2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR2 & _).
      pose proof (hs_rel_length hp _ _ HSR2) as HLC.
      rewrite PW. replace (pws c6) with (pws c2) by (subst c6 c5 c4 c3; reflexivity).
      apply PA_stageSU.pws_pword. lia. }
    rewrite PWS6 in BA8, EAS.
    eapply implMD_mono.
    { eapply (ZB F d6 st m8 c6 LA8 LBL8 (ac_sp F - 352) nn FR fc);
        first [ exact AOK| exact V8'| exact REL8| exact WF8| exact CH8| exact SCR8| exact HP8| exact CBK8| exact LR8| exact AEF8| exact SO8
              | exact PAY8| exact CFG8| exact IB18| exact IB28| exact IB38| exact ERR8| exact UP8| exact UR8| exact SYS8| exact SB8| exact MEMI8
              | exact AUX8| exact FC| exact STlo8 | idtac ].
      all: try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.ZALLOC_STACK, RMALLOC_STACK; bnd27).
      all: try bnd27.
      all: try (clear - A16; Z.div_mod_to_equations; lia).
      all: try lia.
      all: (match goal with |- ?G => idtac "UNSOLVED-ZALLOC" G end; fail 1). }
    cbv beta. intros [ok d7] st1 ms9 PO.
    destruct PO as (q0' & q1' & q2' & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3' & q4' & q5' & q6' & m9 & -> & ZC & CB9 & CASE).
    apply implMD_ret. apply evt_done. cbv beta iota delta [fst snd].
    rewrite (ret_pc_even SU27_RET_ZAL) by (unfold SU27_RET_ZAL; cbn; lia).
    pose proof ZC as (MI9 & ST9 & ERR9 & AUX9 & SOE9 & AEF9 & SO9 & PAY9 & CFG9 & UP9 & UR9 & SYS9 & SB9 & FRK9 & PR89 & ZP9).
    destruct (stk_split psegsUS m8 (ac_sp F - 352) (ac_sp F - 352) (ac_sp F) ltac:(eapply stk_split; [exact ST8| lia]) ltac:(lia)) as [_ SH8].
    assert (SH9 : stk psegsUS m9 (ac_sp F - 352) (ac_sp F)).
    { pose proof SH8 as (SQ0 & SQ1 & _). eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.stk_presSU; [exact SH8|].
      intros a Ha. apply ZP9; [lia| left; lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al, SU_V_OFF in *; lia]. }
    pose proof (stk_merge _ _ _ _ _ ST9 SH9 ltac:(lia)) as STF9.
    assert (SV9 : rw_cells psegsUS m9 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv))
      by (apply (FRK9 _ _ SV8); [bnd27| rewrite cs_mapC8_27U, LSV; cbn; bnd27]).
    assert (LOC9 : rw_cells psegsUS m9 (ac_sp F - 352) [CB 248 loc8]) by (apply (FRK9 _ _ LOC8); [bnd27| cbn; bnd27]).
    assert (C729 : rw_cells psegsUS m9 (ac_sp F - 352 + 72) [C8 (Z_to_bv 64 l16)]) by (apply (FRK9 _ _ C728); [bnd27| cbn; bnd27]).
    assert (PRA9 : presSU F (winArmSU F) m m9).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA8| eapply SU_A15_lib.presSU_mono; [| exact PR89]; intros a X; left; exact X]. }
    destruct ok.
    2:{  
      destruct CASE as (Ed7 & Ea0 & V9 & CH9 & SCR9 & HP9 & LR9). subst d7 ra0.
      cbv beta iota. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (su27_s7 _ (ac_sp F - 352) 0 nn sn p xb l16 m9 FR fc); [lia| lia| lia| lia| lia| exact MI9| exact C729| | intros X; exfalso; lia].
      intros _. apply evt_done. apply implMD_ret. apply evt_done. rewrite su27_exit_depi.
      assert (MC9 : MemInvSUc librep hp F d6 st1 m9 c6).
      { exists LA8, LBL8.
        split; [exact V9|]. split; [exact REL8|]. split; [exact WF8|]. split; [exact CH9|]. split; [exact SCR9|]. split; [exact HP9|].
        split; [exact CB9|]. split; [exact LR9|]. split; [exact AEF9|]. split; [exact SO9|]. split; [exact PAY9|]. split; [exact CFG9|].
        split; [exact IB18|]. split; [exact IB28|]. split; [exact IB38|]. split; [exact ERR9|]. split; [exact UP9|]. split; [exact UR9|].
        split; [exact SYS9|]. split; [exact SB9|]. split; [exact MI9|]. split; [exact STF9|]. split; [exact AUX9|].
         
        first [ exact GZ8
              | split; [ exact GZ8
                       | destruct ASTR8 as (sa27 & CK27 & AOK27); exists sa27; split; [| exact AOK27];
                         assert (ZA27 : Z.of_nat (cells_size [CB 40001 sa27]) = 40001) by (vm_compute; reflexivity);
                         assert (IA27 : SU_SC_ASTR + 40001 <= 2^40) by (clear - CK27; unfold SU_SC_ASTR; cbn; lia);
                         eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells; [exact ZP9| exact CK27| |];
                         rewrite ZA27;
                         [ clear - CK27; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range, SU_SC_ASTR, RLIBC, RCTX,
                             RERRNO, RSSP_GUARD, RGOT_SSP;
                           right; left; cbn; lia
                         | intros a27 Ha27 Xa27; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al in Xa27;
                           first [ clear - Ha27 Xa27 IA27 AL AH A16 ALO ALS EVO; try unfold SU_V_OFF in *; try unfold SU_DS_FRAME in *;
                                   try unfold ARM_STACK_SU in *; lia
                                 | try unfold SU_V_OFF in *; lia ] ] ] ]. }
      eapply (exit27U F d d6 m m9 sv _ _ st1 2 loc8); [exact FC| lia| exists c6; exact MC9| exact SV9| exact LOC9| exact PRA9| exact AF6]. }
     
    destruct CASE as (p9 & A9 & Ed7 & Ea0 & BR & LOK & V9 & REL9 & WF9 & CH9 & SCR9 & HP9 & LR9 & BP9). subst ra0 d7.
    unfold wz in *.
     
    try clear A0. try clear Hc27. try clear AEF1. try clear AEF8. try clear AEF9. try clear AF3. try clear AF6. try clear AUX.
    try clear AUX1. try clear AUX8. try clear AUX9. try clear BA. try clear C3. try clear C72. try clear C728. try clear CASE.
    try clear CBK. try clear CBK1. try clear CBK8. try clear CFG. try clear CFG1. try clear CFG8. try clear CFG9. try clear CH.
    try clear CH1. try clear DB. try clear DI. try clear DK1. try clear DK13. try clear DK2. try clear DK3. try clear DK36.
    try clear DK4. try clear DK5. try clear DK6. try clear DST1. try clear E1. try clear E11. try clear E2. try clear E21.
    try clear E3. try clear E31. try clear E4. try clear E41. try clear E5. try clear E51. try clear EA.
    try clear EB. try clear EG. try clear EH6. try clear ENB. try clear EO. try clear EP2. try clear EP3.
    try clear EP4. try clear EP5. try clear ERR. try clear ERR1. try clear ERR8. try clear ERR9. try clear EV2. try clear EV4.
    try clear EV5. try clear EV6. try clear Ea0. try clear Eb. try clear Ed7. try clear Ee. try clear Erest. try clear F21.
    try clear F22. try clear FOK. try clear FV. try clear GZ. try clear GZ1. try clear GZR. try clear HG1. try clear HGR.
    try clear HGS. try clear HKK. try clear HKe. try clear HL2. try clear HLC. try clear HNR. try clear HP1. try clear HP4.
    try clear HRES. try clear HSR2. try clear Ho. try clear Hp. try clear IB11. try clear IB21. try clear IB31. try clear INA.
    try clear INe. try clear INe0. try clear KA. try clear KB. try clear KDG. try clear KFE. try clear KH. try clear KN.
    try clear KOB. try clear KOW. try clear KP2. try clear KP4. try clear KP5. try clear KS. try clear KT. try clear KTE.
    try clear L1280. try clear L1281. try clear L1282. try clear L720. try clear L721. try clear L724. try clear L725.
    try clear L726. try clear LA. try clear LA1. try clear LA4. try clear LBL. try clear LBL1. try clear LBL4. try clear LC0.
    try clear LC1. try clear LC4. try clear LC8. try clear LF0. try clear LF1. try clear LF4. try clear LF8. try clear LL0.
    try clear LL1. try clear LL4. try clear LL8. try clear LOC. try clear LOC4. try clear LOC8. try clear LOK. try clear LR.
    try clear LR1. try clear LR8. try clear MC. try clear MC1. try clear MC4. try clear MC4r. try clear MC8. try clear MC9.
    try clear MEMI. try clear MEMI1. try clear MEMI8. try clear MF1. try clear MF3. try clear MI1. try clear MI2. try clear MI3.
    try clear MI4. try clear MI5. try clear MI6. try clear MI7. try clear MI8. try clear MU1. try clear MU14. try clear MU2.
    try clear MU3. try clear MU4. try clear MU48. try clear MU5. try clear MU6. try clear MU7. try clear MU8. try clear NB0.
    try clear NTH6. try clear OC4. try clear OC5. try clear OC6. try clear P0. try clear PAY. try clear PAY1.
    try clear PAY8. try clear PAY9. try clear PB. try clear PB1. try clear PB2. try clear PB3. try clear PB4. try clear PB4'.
    try clear PB5. try clear PB5'. try clear PB6. try clear PB7. try clear PB8. try clear PBc1. try clear PC3. try clear PKC.
    try clear PLEN2. try clear PO. try clear PR89. try clear PRA1. try clear PRA4. try clear PRA8. try clear PRE. try clear PRE1.
    try clear PRE2. try clear PRE3. try clear PRE4. try clear PRE5. try clear PS2. try clear PS3. try clear PS4. try clear PS5.
    try clear PS6. try clear PTOP1. try clear PW. try clear Pr. try clear Q1. try clear QA. try clear QB.
    try clear QFE. try clear QH. try clear QN. try clear QS. try clear QT. try clear RA. try clear RB. try clear REL.
    try clear REL1. try clear REL1'. try clear REL2. try clear REL3. try clear REL4. try clear REL5. try clear REL6.
    try clear REL8. try clear RFE. try clear RH. try clear RN. try clear RNB. try clear RS. try clear RT. try clear SA4.
    try clear SA8. try clear SB. try clear SB1. try clear SB4. try clear SB8. try clear SB9. try clear SC4. try clear SC8.
    try clear SCR. try clear SCR1. try clear SCR8. try clear SH8. try clear SH9. try clear SLT. try clear SN0. try clear SO.
    try clear SO1. try clear SO8. try clear SO9. try clear SOE9. try clear SQ0. try clear SQ1. try clear ST. try clear ST1.
    try clear ST1'. try clear ST4. try clear ST8. try clear ST8'. try clear ST9. try clear SThi. try clear STlo. try clear STlo1.
    try clear STlo2. try clear STlo3. try clear STlo4. try clear STlo5. try clear STlo6. try clear STlo8. try clear SV1.
    try clear SV2. try clear SV4. try clear SV8. try clear SVC. try clear SYS. try clear SYS1. try clear SYS8. try clear SYS9.
    try clear UP. try clear UP1. try clear UP8. try clear UP9. try clear UR. try clear UR1.
    try clear UR8. try clear UR9. try clear V. try clear V1. try clear V1'. try clear V2. try clear V3. try clear V4.
    try clear V5. try clear V6. try clear V7. try clear V8. try clear V8'. try clear VH. try clear WF. try clear WF1.
    try clear WF1'. try clear WF2. try clear WF3. try clear WF4. try clear WF5. try clear WF6. try clear WF8. try clear WFC.
    try clear WFC1. try clear WM1. try clear WM14. try clear WM2. try clear WM3. try clear WM4. try clear WM48. try clear WM5.
    try clear WM6. try clear WM7. try clear WM8. try clear ZB.
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    cbv beta iota.
    rewrite (dup_eq27U nn bs FBS).
    set (COPY := firstn (Z.to_nat nn) bs) in *.
    assert (LCOPY : length COPY = Z.to_nat nn) by (subst COPY; apply firstn_len27U; unfold zlength in *; lia).
    assert (FBC : Forall (fun b => 0 <= b < 256) COPY) by (subst COPY; apply bytes_ok_firstn; exact FBS).
     
    assert (INSL : In (pS, AS, tS) (ac_lb F ++ LA8 ++ LBL8)) by (apply in_or_app; right; apply in_or_app; left; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.In_lib_arena; exact INS).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 INSL) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G2, G3, G4, G5.
    assert (SRC9 : bytes_at psegsUS m9 p (to_bytes bs)).
    { eapply USpPres.rpres_bytes_at; [exact ZP9| exact BA8| |].
      - right. right. exists (pS, AS, tS). split; [exact INSL|]. cbn. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. unfold zlength in *. clear - EAS SZS G1 G2 G3 G4 G5; lia.
      - intros a Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al, SU_V_OFF in *. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length in Ha. unfold zlength in *. lia. }
    assert (SRCC : bytes_at psegsUS m9 p (to_bytes COPY)).
    { pose proof (firstn_skipn (Z.to_nat nn) (to_bytes bs)) as E. rewrite <- E in SRC9.
      apply (proj1 (bytes_at_app _ _ _ _ _)) in SRC9. destruct SRC9 as [X _].
      subst COPY. unfold to_bytes in X |- *. rewrite firstn_map in X. exact X. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.fresh_apartSU st1 (ac_lb F) LA8 LBL8 (p9, A9, 16 + nn) (pS, AS, tS) m9 HP9 INSL) as APS.
    cbn [blk_addr blk_size fst snd] in APS.
    assert (UL0 : bv_unsigned (Z_to_bv 64 (A9 + 16)) = A9 + 16) by (apply unsigned_lit; clear - BA1 BA4 NNR AH; lia).
    assert (UL2 : bv_unsigned (Z_to_bv 64 nn) = nn) by (apply unsigned_lit; clear - NNR SNR; lia).
    assert (UL1 : bv_unsigned (Z_to_bv 64 p) = p) by (apply unsigned_lit; clear - EAS G1 G3 G4 AH; lia).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su27_s7 _ (ac_sp F - 352) (A9 + 16) nn sn p xb l16 m9 FR fc);
      [clear - BA1 BA4 NNR AH; lia| clear - NNR SNR; lia| exact SNR| exact XBR| clear - L16R; lia| exact MI9| exact C729
      | intros X; exfalso; clear - X BA1; lia|].
    intros _.
    eapply evt_cut.
    { eapply F_memcpy.memcpy_spec with (src := to_bytes COPY) (junk := repeat (Z_to_bv 8 0) (Z.to_nat nn)).
      - rewrite ?UL0, ?UL1, ?UL2. exact SRCC.
      - rewrite ?UL0, ?UL1, ?UL2. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. exact LCOPY.
      - rewrite ?UL0, ?UL1, ?UL2. exact BP9.
      - rewrite ?UL0, ?UL1, ?UL2. clear - APS EAS SZS EN NNR; lia.
      - rewrite ?UL0, ?UL1, ?UL2. exact MI9. }
    cbv beta. intros ms10 (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & m10 & -> & MU10 & WM10 & MI10 & DST10 & SRC10).
    rewrite ?UL0, ?UL1, ?UL2 in MU10. rewrite ?UL0, ?UL1, ?UL2 in DST10.
    rewrite (ret_pc_even SU27_RET_CPY) by (unfold SU27_RET_CPY; cbn; lia).
    exact (SU_A27_M.mutate27_after_cpy zkill_def zkill_inf zkill_gz librep hp tail27 close27 F d st sv FR fc m LA LBL kf d1 d3 d6 c6 mb o16 l16 xb sn p nn loc8 LA8 LBL8 m8 m9 m10 st1 p9 A9 COPY u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 AOK ROOM LSV FC XK HP IB1 IB2 IB3 DI1 KP KC PC1 QP QC PS13 RP RC PS36 MF6 MBR O16R L16R XBR SNR OFR MDR eq_refl NNR CAP OC8 CH8 HP8 IB18 IB28 IB38 (conj GZ8 ASTR8) ZC CB9 BR V9 SCR9 CH9 WF9 REL9 HP9 LR9 FRK9 STF9 SV9 LOC9 PRA9 LCOPY FBC MU10 WM10 MI10 DST10).
  Qed.

   
   
   
  Theorem mutate_SU : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 27%N.
  Proof using GZS_LE HPUT KEEPFILE LR_ARENA LR_BYTES LR_FRAME LR_HP_NONE LR_HP_NZ LR_KINDS LR_VM MAL NOTE REP SLOTW TW ZS.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SVC LOC -> -> FC _ GZR XK.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    assert (SPD16 : (ac_sp F - 352) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS. cbn [N.eqb Pos.eqb]. unfold op_mutateS.
    rewrite <- su27_entry_arm. unfold wz in *.
     
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    lazymatch type of GZ with _ /\ _ => destruct GZ as [GZ ASTR0] | _ => idtac end.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
    set (P := to_bytes (d_prog d)) in *.
    assert (PB : u8ro psegsUS m (mv_prog c) P) by (rewrite E1; exact PAY).
    assert (FOK : dsl_flag_spec_r2.flag_ok c).
    { pose proof (vw_bits _ WF) as RB. pose proof (vw_nbits _ WF) as RNB. unfold dsl_flag_spec_r2.flag_ok. rewrite EB, ENB. lia. }
    destruct (stk_split _ _ _ (ac_sp F - 352) _ ST ltac:(lia)) as [STlo SThi].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (FV & REL1 & WF1 & DK1).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_mf d RM1) as MF1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_dinv d DI) as DI1.
     
    set (kf := fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d)) in *. set (d1 := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d)) in *.
    set (c1 := dsl_flag_spec_r2.flag_vmc c P) in *.
    pose proof DK1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d1 c1 REL1 WF1) as (EV2 & REL2 & WF2 & DK2).
    rewrite KP in EV2. fold P in EV2.
    set (mb := fst (A26D.u8D d1)) in *. set (d2 := snd (A26D.u8D d1)) in *.
    set (c2 := set_pc c1 (U_u8.u8_pc c1)) in *.
    pose proof (PA_stageSU.hget_sim hp (ac_pay F) (ac_cfg F) (Z.b2z kf + 1) d2 c2 REL2 WF2) as HGS.
    pose proof DK2 as (KP2 & _).
    assert (EP2 : to_bytes (d_prog d2) = P) by (rewrite KP2, KP; reflexivity).
    rewrite EP2 in HGS.
    pose proof (PA_stageSU.hgetD_prstep (Z.b2z kf + 1) d2) as PS3.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d1) as PS2. change (snd (A26D.u8D d1)) with d2 in PS2.
    destruct (A26D.hgetD (Z.b2z kf + 1) d2) as [g d3] eqn:EG. cbn [fst snd] in PS3.
    destruct HGS as (REL3 & WF3 & DK3 & HGR).
    eapply (run_bind27 _ kf d1); [intros st0; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dsl_flag_run; reflexivity|].
    eapply (run_bind27 _ (Z.to_N mb mod 3)%N d2); [intros st0; rewrite A26D.dsl_choice_run, (choice_u8_27U 3 d1) by discriminate; reflexivity|].
    cbv beta zeta. rewrite (kind_eq27U kf).
    eapply (run_bind27 _ g d3); [intros st0; rewrite A26D.dsl_hget_run, EG; reflexivity|].
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    apply su27_s0.
    eapply evt_cut.
    { eapply (dsl_flag_spec_r2_proof.dsl_flag_spec_r2 (ac_sp F - 352) (ac_sp F + SU_V_OFF) c P (ac_lo F) m FR fc);
        [exact V| exact PB| exact MEMI| exact PRE| exact FOK| exact STlo| lia| unfold SU_V_OFF; lia
        | clear - E1 E2 PTOP ALO; unfold zlength in *; lia]. }
    cbv beta. intros ms1 (y1 & y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & STlo1). fold c1 in V1.
    rewrite (ret_pc_even SU27_RET_FLAG) by (unfold SU27_RET_FLAG; cbn; lia).
    rewrite <- FV.
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F))
      by (eapply stk_merge; [exact STlo1| eapply stk_transport_disjoint; [exact SThi| exact MU1| exact WM1| cbn; unfold SU_V_OFF in *; lia]| lia]).
    assert (DST1 : d_steps d1 = d_steps d)
      by exact (af_steps _ _ (mf_arm_frame 0 d d1 MF1 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    assert (MC1 : MemInvSUc librep hp F d1 st m1 c1).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d1 st m m1 _ c c1 AOK MC MU1 WM1);
        try first [exact MI1| exact ST1| exact V1| exact REL1| exact WF1| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC
                  | exact KS| exact KN| exact DST1| (apply Z.eq_le_incl; symmetry; exact DST1)| (subst c1; unfold dsl_flag_spec_r2.flag_vmc; vmcbn; reflexivity)].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow.
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF in *; lia|].
      apply Forall_nil. }
     
    destruct (loc_split27U m (ac_sp F - 352) loc LOC) as (la & lc & lf & w72 & w128 & LL0 & L720 & LC0 & L1280 & LF0).
    assert (SV1 : rw_cells psegsUS m1 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)) by tr27s SVC MU1 WM1.
    assert (LL1 : rw_cells psegsUS m1 (ac_sp F - 352) [CB 72 la]) by tr27 LL0 MU1 WM1.
    assert (L721 : rw_cells psegsUS m1 (ac_sp F - 352 + 72) [C8 w72]) by tr27 L720 MU1 WM1.
    assert (LC1 : rw_cells psegsUS m1 (ac_sp F - 352 + 80) [CB 48 lc]) by tr27 LC0 MU1 WM1.
    assert (L1281 : rw_cells psegsUS m1 (ac_sp F - 352 + 128) [C8 w128]) by tr27 L1280 MU1 WM1.
    assert (LF1 : rw_cells psegsUS m1 (ac_sp F - 352 + 136) [CB 112 lf]) by tr27 LF0 MU1 WM1.
    assert (PRA1 : presSU F (winArmSU F) m m1).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.presSU_arm F st LA LBL m m1 _ []); [exact HP| exact AOK| exact MU1| exact WM1| | intros iv []].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_nil. }
     
    pose proof MC1 as (LA1 & LBL1 & V1' & REL1' & WF1' & CH1 & SCR1 & HP1 & CBK1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1' & AUX1 & GZ1).
    lazymatch type of GZ1 with _ /\ _ => destruct GZ1 as [GZ1 ASTR1] | _ => idtac end.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.u8_pre_ofA hp F d1 st m1 c1 LA1 LBL1 AOK V1' REL1' WF1' CH1 HP1 IB11 IB21 IB31) as (WFC1 & PRE1 & _ & PTOP1).
    rewrite KP in PRE1, PTOP1, PAY1. fold P in PRE1, PAY1.
    pose proof REL1' as (E11 & E21 & E31 & E41 & E51 & _).
    assert (PBc1 : u8ro psegsUS m1 (mv_prog c1) P) by (rewrite E11; unfold u8ro; exact PAY1).
    eapply (su27_s1 _ (ac_sp F - 352) (Z.b2z kf) m1 FR fc); [destruct kf; [right| left]; reflexivity|].
    change AddrUS.f_dsl_u8 with U_u8.U_DSL_U8.
    eapply evt_cut; [eapply U_u8.dsl_u8_spec; [exact V1| exact PBc1| exact MI1| exact PRE1]|].
    cbv beta. intros ms2 (z11 & z12 & z13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
    rewrite (ret_pc_even SU27_RET_U8A) by (unfold SU27_RET_U8A; cbn; lia).
     
    pose proof (U_u8.u8_val_range c1 P) as MBR. rewrite <- EV2 in MBR.
    rewrite <- EV2.
    pose proof (U_u8.u8_pre_next _ _ _ PRE1) as PRE2. fold c2 in PRE2, V2.
     
    assert (SV2 : rw_cells psegsUS m2 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)) by tr27s SV1 MU2 WM2.
    assert (L1282 : rw_cells psegsUS m2 (ac_sp F - 352 + 128) [C8 w128]) by tr27 L1281 MU2 WM2.
    assert (STlo2 : stk psegsUS m2 (ac_lo F) (ac_sp F - 352))
      by (eapply stk_transport_disjoint; [exact STlo1| exact MU2| exact WM2| cbn; unfold SU_V_OFF in *; lia]).
     
    eapply (su27_s2 _ (ac_sp F - 352) (Z_to_bv 64 mb) w128 m2 FR fc); [exact MI2| exact L1282|].
    intros m3 C3 MU3 WM3 MI3.
    change AddrUS.f_dsl_hget with tr_hget_SU.SU_DSL_HGET.
    assert (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c2)
      by (unfold VAT in *; eapply rw_cells_transport; [exact V2| exact MU3| exact WM3| rewrite vcells_size; cbn; unfold SU_V_OFF, VSIZE in *; lia]).
    pose proof REL2 as (F21 & F22 & _).
    assert (PLEN2 : mv_prog c2 + mv_prog_len c2 <= ac_lo F).
    { rewrite F21, F22. pose proof DK2 as (Q1 & _). rewrite Q1, KP. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length.
      clear - PTOP ALO. cbv delta [ZIface.zlength Prelim.zlength] in *.
      lia. }
    assert (PB3 : u8ro psegsUS m3 (mv_prog c2) P).
    { pose proof PRE2 as (_ & _ & _ & _ & PLc & _). unfold u8ro in *. eapply bytes_at_transport; [exact PB2| exact MU3|].
      cbn [disjoint_from]. split; [| exact I]. left. rewrite PLc. lia. }
    assert (STlo3 : stk psegsUS m3 (ac_lo F) (ac_sp F - 352))
      by (eapply stk_transport_disjoint; [exact STlo2| exact MU3| exact WM3| cbn; lia]).
    eapply evt_cut.
    { eapply (tr_hget_SU_proof.tr_hget_SU_proof (ac_sp F - 352) (ac_sp F + SU_V_OFF) (ac_sp F - 352 + 128) (Z_to_bv 64 0) c2 P
                (Z.b2z kf + 1) (ac_lo F) m3 FR fc);
        first [ exact V3 | exact PB3 | exact MI3 | exact PRE2 | exact C3 | exact STlo3
              | (destruct kf; cbn; lia) | (unfold SU_V_OFF in *; lia)
              | (clear - A16; Z.div_mod_to_equations; lia)
              | exact PLEN2
              | lia
              | (idtac "UNSOLVED-HGET"; match goal with |- ?G => idtac G end; fail 1) ]. }
    cbv beta. intros ms4 (h1 & h11 & h12 & h13 & h14 & h15 & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4 & STlo4 & OC4).
    rewrite (ret_pc_even SU27_RET_HGET) by (unfold SU27_RET_HGET; cbn; lia).
     
    set (c3 := set_pc c2 (U_u8.u8_pc c2)) in *.
     
    set (W14 := [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - 352 + 128, ac_sp F - 352 + 136);
                 (ac_sp F - 352 - 32, ac_sp F - 352)]).
    assert (MU14 : munch W14 m1 m4).
    { eapply munch_trans; [eapply munch_trans|].
      - eapply munch_weaken; [| exact MU2]. unfold W14. subfp27.
      - eapply munch_weaken; [| exact MU3]. unfold W14. subfp27.
      - eapply munch_weaken; [| exact MU4]. unfold W14. subfp27. }
    assert (WM14 : wmono psegsUS m1 m4) by (eapply wmono_trans; [eapply wmono_trans; [exact WM2| exact WM3]| exact WM4]).
    assert (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsUS m1 (ac_sp F - 352) (ac_sp F - 352 + 128) (ac_sp F) ltac:(eapply stk_split; [exact ST1| lia]) ltac:(lia))
        as [SA4 SB4].
      destruct (stk_split psegsUS m1 (ac_sp F - 352 + 128) (ac_sp F - 352 + 136) (ac_sp F) SB4 ltac:(lia)) as [_ SC4].
      eapply stk_merge; [exact STlo4| | lia].
      eapply stk_merge; [eapply stk_transport_disjoint; [exact SA4| exact MU14| exact WM14| unfold W14; cbn; unfold SU_V_OFF in *; lia]| | lia].
      eapply stk_merge; [| eapply stk_transport_disjoint; [exact SC4| exact MU14| exact WM14| unfold W14; cbn; unfold SU_V_OFF in *; lia]| lia].
      replace (ac_sp F - 352 + 136) with (ac_sp F - 352 + 128 + Z.of_nat (cells_size [C8 (H_hget.hget_n (H_hget.hget_res c2 P (Z.b2z kf + 1)) (Z_to_bv 64 0))])) by (cbn; lia).
      apply stk_of_rw_cells. exact OC4. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans _ _ _ DK2 DK3) as DK13.
    pose proof DK13 as (QP & QC & QFE & QH & QT & QA & QB & QS & QN & _).
    pose proof (prstep_trans27U _ _ _ PS2 PS3) as PS13.
    assert (MC4 : MemInvSUc librep hp F d3 st m4 c3).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 d3 st m1 m4 W14 c1 c3 AOK MC1 MU14 WM14);
        try first [exact MI4| exact ST4| exact V4| exact REL3| exact WF3| exact QA| exact QH| exact QT| exact QB| exact QP| exact QC
                  | exact QS| exact QN| exact (prstep_steps27U _ _ PS13)| (apply Z.eq_le_incl; symmetry; exact (prstep_steps27U _ _ PS13))| reflexivity| (subst c3 c2; vmcbn; reflexivity)].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow, W14.
      repeat (apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF in *; lia|]). apply Forall_nil. }
    assert (SV4 : rw_cells psegsUS m4 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)) by tr27s SV1 MU14 WM14.
    assert (LL4 : rw_cells psegsUS m4 (ac_sp F - 352) [CB 72 la]) by tr27 LL1 MU14 WM14.
    assert (L724 : rw_cells psegsUS m4 (ac_sp F - 352 + 72) [C8 w72]) by tr27 L721 MU14 WM14.
    assert (LC4 : rw_cells psegsUS m4 (ac_sp F - 352 + 80) [CB 48 lc]) by tr27 LC1 MU14 WM14.
    assert (LF4 : rw_cells psegsUS m4 (ac_sp F - 352 + 136) [CB 112 lf]) by tr27 LF1 MU14 WM14.
    destruct (loc_merge27U m4 (ac_sp F - 352) la lc lf w72 _ LL4 L724 LC4 OC4 LF4) as [loc4 LOC4].
    assert (PRA4 : presSU F (winArmSU F) m m4).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA1|].
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.presSU_arm F st LA1 LBL1 m1 m4 W14 []); [exact HP1| exact AOK| exact MU14| exact WM14| | intros iv []].
      unfold W14.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_nil. }
    assert (PC1 : d_pc d1 <= d_fe d1) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF1).
    assert (MF3 : mf 0 d d3) by (eapply mf_plus0_27U; [exact MF1| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS13 PC1)| lia]).
    assert (AF3 : arm_frame d d3) by (eapply mf_arm_frame; [exact MF3| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
     
    destruct g as [[slot e]|].
    2:{  
      rewrite HGR in OC4 |- *. change (H_hget.hget_p None) with 0. change (H_hget.hget_n None (Z_to_bv 64 0)) with (Z_to_bv 64 0) in OC4.
      eapply (su27_s3 _ (ac_sp F - 352) 0 0 m4 FR fc); [lia| lia| exact MI4| exact OC4| | intros X; exfalso; lia| intros X; exfalso; lia].
      intros _. apply evt_done. cbv beta iota. apply implMD_ret. apply evt_done. rewrite su27_exit_depi.
      eapply (exit27U F d d3 m m4 sv _ _ st 2 loc4); [exact FC| lia| exists c3; exact MC4| exact SV4| exact LOC4| exact PRA4| exact AF3]. }
    destruct HGR as (Ee & SLT & HKe & p & HRES & Hp & Pr & PW).
    rewrite HRES in OC4 |- *. change (H_hget.hget_p (Some (Z.b2z kf + 1, p, h_n e))) with p.
    change (H_hget.hget_n (Some (Z.b2z kf + 1, p, h_n e)) (Z_to_bv 64 0)) with (Z_to_bv 64 (h_n e)) in OC4.
    assert (INe : In e (d_h d2)).
    { rewrite Ee, nthN_nth. apply nth_In. rewrite (vw_h_len _ WF2). lia. }
    pose proof (vw_h _ WF2) as VH. rewrite Forall_forall in VH. pose proof (VH e INe) as (_ & HNR).
    destruct (h_p e) as [o|] eqn:EO.
    2:{  
      assert (P0 : p = 0) by exact (proj1 (LR_HP_NONE p) Hp). rewrite P0.
      eapply (su27_s3 _ (ac_sp F - 352) 0 (h_n e) m4 FR fc); [lia| lia| exact MI4| exact OC4| | intros X; exfalso; lia| intros X; exfalso; lia].
      intros _. apply evt_done. cbv beta iota. apply implMD_ret. apply evt_done. rewrite su27_exit_depi.
      eapply (exit27U F d d3 m m4 sv _ _ st 2 loc4); [exact FC| lia| exists c3; exact MC4| exact SV4| exact LOC4| exact PRA4| exact AF3]. }
    assert (PPOS' : 0 < p) by exact (LR_HP_NZ o p Hp).
    cbv beta iota.
    destruct (Z.eqb_spec (h_n e) 0) as [SN0|SNZ].
    {  
      eapply (su27_s3 _ (ac_sp F - 352) p (h_n e) m4 FR fc); [lia| lia| exact MI4| exact OC4| intros X; exfalso; lia| | intros _ X; exfalso; lia].
      intros _ _. apply evt_done. apply implMD_ret. apply evt_done. rewrite su27_exit_depi.
      eapply (exit27U F d d3 m m4 sv _ _ st 2 loc4); [exact FC| lia| exists c3; exact MC4| exact SV4| exact LOC4| exact PRA4| exact AF3]. }
    set (sn := h_n e) in *.
     
    assert (HG1 : fst (A26D.hgetD (Z.b2z kf + 1) (snd (A26D.choiceD 3 d1))) = Some (slot, e)).
    { rewrite (choice_u8_27U 3 d1) by discriminate. change (fst (A26D.hgetD (Z.b2z kf + 1) d2) = Some (slot, e)). rewrite EG. reflexivity. }
    assert (HKK : Z.b2z kf + 1 = K_RAW \/ Z.b2z kf + 1 = K_ZBUF) by (destruct kf; [right| left]; reflexivity).
    destruct (PA_stageSU.stage_hit librep hp LR_BYTES kinds_api27 m1 d1 c1 LA1 LBL1 (ac_pay F) (ac_cfg F) (Z.b2z kf + 1) HKK LR1 REL1 WF1
                slot e o HG1 EO) as (bs & pA & A0 & tA & Ho & Eb & EN & EA & INA & SZ & BA & _).
    assert (PA0 : p = A0 + 16) by (rewrite PW, <- EA; reflexivity).
    rewrite Eb. fold sn in EN.
    assert (FBS : Forall (fun b => 0 <= b < 256) bs).
    { pose proof (di_bytes _ DI) as DB. rewrite Forall_forall in DB.
      assert (INe0 : In e (d_h d)) by (rewrite <- KH, <- (proj1 (proj2 (proj2 (proj2 DK2)))); exact INe).
      apply (DB e INe0 bs). rewrite EO. destruct Ho as [-> | ->]; [left| right]; reflexivity. }
     
    pose proof (u16_sim27U hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (EV4 & REL4 & WF4 & DK4 & PS4).
    assert (EP3 : to_bytes (d_prog d3) = P) by (rewrite QP, KP; reflexivity). rewrite EP3 in EV4, REL4.
    set (o16 := fst (A26D.u16D d3)) in *. set (d4 := snd (A26D.u16D d3)) in *.
    set (c4 := set_pc c3 (H_u16.u16_pc c3 P)) in *.
    pose proof (u16_sim27U hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WF4) as (EV5 & REL5 & WF5 & DK5 & PS5).
    pose proof DK4 as (KP4 & _).
    assert (EP4 : to_bytes (d_prog d4) = P) by (rewrite KP4; exact EP3). rewrite EP4 in EV5, REL5.
    set (l16 := fst (A26D.u16D d4)) in *. set (d5 := snd (A26D.u16D d4)) in *.
    set (c5 := set_pc c4 (H_u16.u16_pc c4 P)) in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d5 c5 REL5 WF5) as (EV6 & REL6 & WF6 & DK6).
    pose proof DK5 as (KP5 & _).
    assert (EP5 : to_bytes (d_prog d5) = P) by (rewrite KP5; exact EP4). rewrite EP5 in EV6.
    set (xb := fst (A26D.u8D d5)) in *. set (d6 := snd (A26D.u8D d5)) in *.
    set (c6 := set_pc c5 (U_u8.u8_pc c5)) in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d5) as PS6. fold d6 in PS6.
     
    pose proof (U_u8.u8_pre_next _ _ _ PRE2) as PRE3. fold c3 in PRE3.
    pose proof (H_u16.u16_pre_next _ _ _ PRE3) as PRE4. fold c4 in PRE4.
    pose proof (H_u16.u16_pre_next _ _ _ PRE4) as PRE5. fold c5 in PRE5.
    destruct (plen27 F d d3 c3 REL3 ltac:(rewrite QP, KP; reflexivity) PTOP ALO) as (MP3 & PL3).
    destruct (plen27 F d d4 c4 REL4 ltac:(rewrite KP4, QP, KP; reflexivity) PTOP ALO) as (MP4 & PL4).
    destruct (plen27 F d d5 c5 REL5 ltac:(rewrite KP5, KP4, QP, KP; reflexivity) PTOP ALO) as (MP5 & PL5).
    pose proof PRE3 as (_ & _ & _ & _ & PLN3 & PCF3 & _).
    pose proof PRE4 as (_ & _ & _ & _ & PLN4 & PCF4 & _).
    pose proof (H_u16.u16_bounds (mv_frame_end c3) P (mv_pc c3) PCF3) as [UB4 _].
    pose proof (H_u16.u16_bounds (mv_frame_end c4) P (mv_pc c4) PCF4) as [UB5 _].
    assert (O16R : 0 <= o16 < 65536) by (rewrite EV4; exact UB4).
    assert (L16R : 0 <= l16 < 65536) by (rewrite EV5; exact UB5).
    pose proof (U_u8.u8_val_range c5 P) as XBR. rewrite <- EV6 in XBR.
    assert (SNR : 0 < sn < 2^64) by lia.
     
    eapply (su27_s3 _ (ac_sp F - 352) p sn m4 FR fc); [lia| lia| exact MI4| exact OC4| intros X; exfalso; lia| intros _ X; exfalso; lia| intros _ _].
    apply evt_done.
    eapply (run_bind27 _ o16 d4); [intros st0; rewrite A26D.dsl_u16_run, (surjective_pairing (A26D.u16D d3)); reflexivity|].
    eapply (run_bind27 _ l16 d5); [intros st0; rewrite A26D.dsl_u16_run, (surjective_pairing (A26D.u16D d4)); reflexivity|].
    eapply (run_bind27 _ (Z.to_N xb mod 255)%N d6);
      [intros st0; rewrite A26D.dsl_choice_run, (choice_u8_27U 255 d5) by discriminate; reflexivity|].
    cbv beta zeta. rewrite (mask_eq27U xb) by lia.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    change AddrUS.f_dsl_u16 with U_u16_SU.SU_DSL_U16.
    destruct (plen27 F d d2 c2 REL2 ltac:(rewrite KP2; exact KP) PTOP ALO) as (MP2 & _).
    assert (PB4' : u8ro psegsUS m4 (mv_prog c3) P) by (rewrite MP3, <- MP2; exact PB4).
     
    eapply evt_cut.
    { eapply (U_u16_SU_proof.U_dsl_u16_SU_proof (ac_sp F - 352) (ac_sp F + SU_V_OFF) c3 P (ac_lo F) m4 FR fc);
        [exact V4| exact PB4'| exact MI4| exact PRE3| exact STlo4| lia| unfold SU_V_OFF in *; lia| exact PL3]. }
    cbv beta. intros ms5 (q1 & q11 & q12 & q13 & q14 & q15 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5 & STlo5).
    rewrite (ret_pc_even SU27_RET_U16A) by (unfold SU27_RET_U16A; cbn; lia).
    rewrite <- EV4.
     
    assert (OC5 : rw_cells psegsUS m5 (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 sn)]) by tr27 OC4 MU5 WM5.
    eapply (su27_s4 _ (ac_sp F - 352) sn o16 m5 FR fc); [lia| lia| exact MI5| exact OC5|].
    change AddrUS.f_dsl_u16 with U_u16_SU.SU_DSL_U16.
    assert (PB5' : u8ro psegsUS m5 (mv_prog c4) P) by (rewrite MP4, <- MP3; exact PB5).
    eapply evt_cut.
    { eapply (U_u16_SU_proof.U_dsl_u16_SU_proof (ac_sp F - 352) (ac_sp F + SU_V_OFF) c4 P (ac_lo F) m5 FR fc);
        [exact V5| exact PB5'| exact MI5| exact PRE4| exact STlo5| lia| unfold SU_V_OFF in *; lia| exact PL4]. }
    cbv beta. intros ms6 (r1 & r11 & r12 & r13 & r14 & r15 & m6 & -> & MU6 & WM6 & MI6 & V6 & PB6 & STlo6).
    rewrite (ret_pc_even SU27_RET_U16B) by (unfold SU27_RET_U16B; cbn; lia).
    rewrite <- EV5.
    clear AL AH.
    exact (mutate27_from_mask F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SVC LOC FC GZR XK A16 ALO ALS AAB AB47 INB PKC RM1 RM2 RM3 EVO SPD16 LA LBL V REL WF CH SCR HP CBK LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ WFC PRE PPOS PTOP E1 E2 E3 E4 E5 Erest EB ENB PB FOK STlo SThi FV REL1 WF1 DK1 MF1 DI1 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE EV2 REL2 WF2 DK2 slot e d3 EG REL3 WF3 DK3 Ee SLT HKe p HRES o EO Hp Pr PW KP2 EP2 PS3 PS2 y1 y11 y12 y13 m1 MU1 WM1 MI1 V1 PB1 STlo1 ST1 DST1 MC1 la lc lf w72 w128 LL0 L720 LC0 L1280 LF0 SV1 LL1 L721 LC1 L1281 LF1 PRA1 LA1 LBL1 V1' REL1' WF1' CH1 SCR1 HP1 CBK1 LR1 AEF1 SO1 PAY1 CFG1 IB11 IB21 IB31 ERR1 UP1 UR1 SYS1 SB1 MEMI1 ST1' AUX1 GZ1 WFC1 PRE1 PTOP1 E11 E21 E31 E41 E51 PBc1 z11 z12 z13 m2 MU2 WM2 MI2 V2 PB2 MBR PRE2 SV2 L1282 STlo2 m3 C3 MU3 WM3 MI3 V3 F21 F22 PLEN2 PB3 STlo3 h1 h11 h12 h13 h14 h15 m4 MU4 WM4 MI4 V4 PB4 STlo4 OC4 MU14 WM14 ST4 DK13 QP QC QFE QH QT QA QB QS QN PS13 MC4 SV4 LL4 L724 LC4 LF4 loc4 LOC4 PRA4 PC1 MF3 AF3 INe VH HNR PPOS' SNZ HG1 HKK bs pA A0 tA Ho Eb EN EA INA SZ BA PA0 FBS EV4 REL4 WF4 DK4 PS4 EP3 EV5 REL5 WF5 DK5 PS5 KP4 EP4 EV6 REL6 WF6 DK6 KP5 EP5 PS6 PRE3 PRE4 PRE5 MP3 PL3 MP4 PL4 MP5 PL5 PLN3 PCF3 PLN4 PCF4 UB4 UB5 O16R L16R XBR SNR MP2 PB4' q1 q11 q12 q13 q14 q15 m5 MU5 WM5 MI5 V5 PB5 STlo5 OC5 PB5' r1 r11 r12 r13 r14 r15 m6 MU6 WM6 MI6 V6 PB6 STlo6).
  Qed.

   
  Theorem SU_A27_proof : SU_A27.SU_A27_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK27S BKK27S GZS_LE HPUT KEEPFILE LR_ARENA LR_BYTES LR_FRAME LR_HP_NONE LR_HP_NZ LR_KINDS LR_VM MAL NOTE REP SLOTW TW ZS.
    unfold SU_A27.SU_A27_stmt.
    exact (arm_stmtSUxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 27%N
             mutate_SU BK27S BKK27S).
  Qed.
End Arm27SU.
