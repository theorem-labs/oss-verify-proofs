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


Section Mut27I.
  Context {rc : runConstT}.

  Definition tail27_T
    (zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (librep    : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp        : option DslZlibS.zobj -> Z -> Prop) : Prop :=
     forall F (d : DS) (m0 : mem) (sv : list word) (dM : DS) stM (mM : mem) (cM : vmc) (locM : list byte)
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

  Definition close27_T
    (zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (librep    : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp        : option DslZlibS.zobj -> Z -> Prop) : Prop :=
     forall F (d6 dM : DS) st st1 (m8 m9 m11 : mem) W (c6 cM : vmc) LA8 LBL8 (p9 : bptr) (A9 nn : Z) (copy' : list Z),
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

  Definition br27_T
    (zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (librep    : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp        : option DslZlibS.zobj -> Z -> Prop)
    (K pc : Z) : Prop :=
  forall
    (F : actxSU) (d : DS) (st : PState) (sv : list word) (FR : bvmap 5 word) (fc : bv 32) (m : mem)
    (LA LBL : list block) (kf : bool) (d1 d3 d6 : DS) (c6 : vmc) (mb o16 l16 xb sn p nn : Z) (loc8 : list byte)
    (LA8 LBL8 : list block) (m8 m9 m10 : mem) (st1 : PState) (p9 : bptr) (A9 : Z) (COPY : list Z)
    (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 : word),
    let c9 := zalloc_siteA_r2.zgrow_c c6 A9 (16 + nn) in
    let dz := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d6 p9 (16 + nn) in
    let mode := mb mod 3 in let off := o16 mod sn in let l16m := l16 mod sn in let mask := xb mod 255 + 1 in
    suactx_ok F ->
    arm_room d ->
    length sv = 13%nat ->
    frm0 fc ->
    ExitKitUS.exit_kitSU m ->
    RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F ->
    ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    dinv d1 ->
    d_prog d1 = d_prog d ->
    d_cfg d1 = d_cfg d ->
    d_pc d1 <= d_fe d1 ->
    d_prog d3 = d_prog d1 ->
    d_cfg d3 = d_cfg d1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d1 d3 ->
    d_prog d6 = d_prog d3 ->
    d_cfg d6 = d_cfg d3 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d3 d6 ->
    mf 0 d d6 ->
    0 <= mb < 256 ->
    0 <= o16 < 65536 ->
    0 <= l16 < 65536 ->
    0 <= xb < 256 ->
    0 < sn < 2 ^ 64 ->
    0 <= off < sn ->
    0 <= mode < 3 ->
    nn = su27_newn (mode) (off) sn ->
    1 <= nn <= sn ->
    nn <= 2 ^ 16 ->
    rw_cells psegsUS m8 (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 sn)] ->
    arena_chain psegsUS m8 (mv_arena c6) (d_arena d6) LA8 ->
    RHEAP st (ac_lb F ++ LA8 ++ LBL8) m8 ->
    blk_addr (ac_buf F) <= ac_cfg F ->
    ac_cfg F + zlength (d_cfg d6) <= ac_pay F ->
    ac_pay F + zlength (d_prog d6) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ((forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d6) h_empty) = Some (ZO_gz g) ->
     GzBoundS.gz_runU (d_steps d6) g) /\ astr_okSU m8) ->
    zalloc_siteA_r2.zsite_common F st st1 d6 LA8 LBL8 (ac_sp F - 352) m8 m9 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d6))) ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st1)) <> Malloc.BrkUntried ->
    rblock_range A9 (16 + nn) ->
    VAT psegsUS m9 (ac_sp F + SU_V_OFF) (c9) ->
    scratch_ok m9 (dz) ((p9, A9, 16 + nn) :: LA8) ->
    arena_chain psegsUS m9 A9 (d_arena (dz)) ((p9, A9, 16 + nn) :: LA8) ->
    vm_wf (dz) ->
    vm_rel hp (ac_pay F) (ac_cfg F) (dz) (c9) ->
    RHEAP st1 (ac_lb F ++ ((p9, A9, 16 + nn) :: LA8) ++ LBL8) m9 ->
    librep m9 d6 (pws c6) LA8 LBL8 ->
    (forall (A0 : Z) (cs : list cell), rw_cells psegsUS m8 A0 cs -> ac_sp F - 352 <= A0 ->
     A0 + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF -> rw_cells psegsUS m9 A0 cs) ->
    stk psegsUS m9 (ac_lo F) (ac_sp F) ->
    rw_cells psegsUS m9 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsUS m9 (ac_sp F - 352) [CB 248 loc8] ->
    presSU F (winArmSU F) m m9 ->
    length COPY = Z.to_nat nn ->
    Forall (fun b : Z => 0 <= b < 256) COPY ->
    munch [(A9 + 16, A9 + 16 + nn)] m9 m10 ->
    wmono psegsUS m9 m10 ->
    mem_inv psegsUS m10 ->
    rw_cells psegsUS m10 (A9 + 16) [CB (Z.to_nat nn) (to_bytes COPY)] ->
    rw_cells psegsUS m9 (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 sn)] ->
    stk psegsUS m10 (ac_lo F) (ac_sp F) ->
    rw_cells psegsUS m10 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsUS m10 (ac_sp F - 352) [CB 248 loc8] ->
    rw_cells psegsUS m10 (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 sn)] ->
    VAT psegsUS m10 (ac_sp F + SU_V_OFF) c9 ->
    presSU F (winVSU F) m9 m10 ->
    presSU F (winArmSU F) m m10 ->
    d_pc d6 <= d_fe d6 ->
    dinv d6 ->
    dinv dz ->
    mf 0 d dz ->
    d_pc dz <= d_fe dz ->
    GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
    mv_arena c9 = A9 ->
    mv_h c9 = mv_h c6 ->
    0 <= xb mod 255 < 255 ->
    0 <= l16m < sn ->
    l16m <= l16 ->
  mode = K ->
  evt psegsUS
    (fun ms' : machine_state =>
       implM psegsUS
         (bindD
            (if (Z.to_N mode =? 0)%N
             then DslPrimD.ret (set_nthN (Z.to_N off) COPY (Z.lxor (nthN (Z.to_N off) COPY 0) mask), 0)
             else
              if (Z.to_N mode =? 2)%N
              then
               bindD (DslPrimD.dsl_fill (Z.to_N (if nn - off <? 1 + l16m then nn - off else 1 + l16m)))
                 (fun fb =>
                  DslPrimD.ret
                    (firstn (Z.to_nat off) COPY ++ fb ++ skipn (Z.to_nat (off + (if nn - off <? 1 + l16m then nn - off else 1 + l16m))) COPY,
                     if nn - off <? 1 + l16m then nn - off else 1 + l16m))
              else DslPrimD.ret (COPY, 1 + l16m))
            (fun r => let '(copy', lenr) := r in
             bindD
               (znote ps_so set_so_ps
                  (s"mutate kind=" ++ (if kf then s"zbuf" else s"raw") ++ s" mode=" ++ udecN (Z.to_N mode) ++ s" src=" ++
                   udecZ sn ++ s" off=" ++ udecZ off ++ s" len=" ++ udecZ (if (Z.to_N mode =? 2)%N then lenr else 0) ++
                   s" mask=" ++ hex2 mask ++ nl))
               (fun _ =>
                bindD (zreport ps_so set_so_ps (s"  out") 0 copy')
                  (fun _ =>
                   bindD (DslPrimD.dsl_hput DslZlib.Lz (z_killS zkill_def zkill_inf zkill_gz) (Z.b2z kf + 1)
                            (Some (DslZlibS.obj_of_kind (Z.b2z kf + 1) copy')) nn)
                     (fun _ => DslPrimD.ret DSL_OK))))
         dz)
         st1 (arm_postSU librep hp F 27 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
    (MS
       (mkR (Z_to_bv 64 SU27_RET_CPY) (Z_to_bv 64 (ac_sp F - 352)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) u0 u1 u2
          (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 mask) (Z_to_bv 64 2) u3 u4 u5 u6 u7 u8 u9
          (Z_to_bv 64 (Z.b2z kf + 1)) (Z_to_bv 64 (Z.b2z kf)) (Z_to_bv 64 nn) (Z_to_bv 64 off) (Z_to_bv 64 mode)
          (Z_to_bv 64 l16m) (Z_to_bv 64 (l16m + 1)) (Z_to_bv 64 (A9 + 16)) (Z_to_bv 64 xb) (Z_to_bv 64 sn) u10 u11 u12 u13)
       FR (Z_to_bv 64 pc) fc None m10 (seg_rom psegsUS)).
  Lemma run_bind27MM : forall {A B} (f : MD PState bptr DslZlibS.zt DslZlibS.zobj A) (a : A) (d' : DS)
      (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
    (forall st0, f d st0 = mret (a, d') st0) ->
    implM psegsUS (k a d') st Q ms -> implM psegsUS (bindD f k d) st Q ms.
  Proof using. intros A B f a d' k d st Q ms R H. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.implMD_run_bind f (fun _ => (a, d')) k d st Q ms R H). Qed.

  Lemma presSU_fill27MM : forall (F : actxSU) st (LB L2 : list block) (b : block) m m' (q n : Z),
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
End Mut27I.
