(*                        for           (U_A27 OPWALK segment C; split                                          ): the
   STATEMENT of segment C only (definitions, no lemma, no hypothesis), as         's U27_PBS is B's: mutC_rest = the [Some copy]
   arm of DslZlibD.op_mutateD (word for word as U27_PBS.mutB_rest l.61-72), mut_phC_stmt = segment C's statement: from
   target_run+0x2004 with dsl_dup's dsl_zalloc GRANTED (du zalloc_siteA_r2's post, case (true, _), at sp = SPF) through
            's tr_C1 and          's mut_DEU to AtJoin. The proof mut_phC : mut_phC_stmt ... is D17b.DU.Tr2.Pf.U27_PC.
   After the Section: mutC_rest zkill_def zkill_inf kfb kind mode sn off len mask newn copy;
   mut_phC_stmt {rc} zkill_def zkill_inf librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib P_fr_core P_fr_note P_fr_mut2 P_fr_mut4 PA_fr_lib PA_model P_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 u8_pre_ofA_r2
  note_siteG_r2 report_siteGP_r2 acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 H_fill.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U27_WA U27_WB U27_WC U27_G2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require U27_ML.   (* qualified only: DU PA_mut also has a mut_line *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import SpinePure ArmKitP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section U27PCS.
  Context {rc : runConstT}.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the [Some copy] arm of op_mutateD (DslZlibD l.127-141), word for word as         's U27_PBS.mutB_rest l.61-72 (the note
      line as U27_ML.mut_line = op_mutateD's znote argument): B's arm is [mutC_rest kfb kind mode sn off len mask newn copy]
      by beta, with B's let-bound off / len / mask / newn *)
  Definition mutC_rest (kfb : bool) (kind : Z) (mode : N) (sn off len mask newn : Z) (copy : list Z)
      : MD PState bptr DslZlib.zt DslZlib.zobj Z :=
    r <- (if (mode =? 0)%N then
            DslPrimD.ret (set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) mask), 0)
          else if (mode =? 2)%N then
            (let len' := if newn - off <? len then newn - off else len in
             fb <- DslPrimD.dsl_fill (Z.to_N len') ;;
             DslPrimD.ret (firstn (Z.to_nat off) copy ++ fb ++ skipn (Z.to_nat (off + len')) copy, len'))
          else DslPrimD.ret (copy, len)) ;;
    let '(copy', lenr) := r in
    znote ps_so set_so_ps (U27_ML.mut_line kfb mode sn off lenr mask) ;;;
    zreport ps_so set_so_ps (DslBytes.s "  out"%string) 0 copy' ;;;
    _ <- DslPrimD.dsl_hput DslZlib.Lz (z_killD zkill_def zkill_inf) kind (Some (DslZlib.obj_of_kind kind copy')) newn ;;
    DslPrimD.ret DSL_OK.

  (** the statement of segment C (the lemma [mut_phC] below proves it) *)
  Definition mut_phC_stmt : Prop :=
    forall F (d0 d4 : DS) (st4 st5 : PState) (m0 m4 m5 : mem) (v4 : vmc) (LA LBL : list block) (errv errv' : word)
      (pz : bptr) (A : Z) (slot : N) (o : DslZlib.zobj) (bs : list Z) (p : Z)
      (kfb : bool) (mode : N) (sn off len mask newn c2 c3 c4 kind : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> frm0 fc ->
    (* before the dsl_zalloc call: the opened invariant at the model state d4 that dsl_dup's zalloc runs from *)
    AINV librep hp F d4 st4 m4 v4 LA LBL errv -> dinv d4 -> mf 0 d0 d4 -> arm_room d0 ->
    d_n_ok d0 < d_budget d0 -> d_n_liberr d0 < d_budget d0 -> d_n_skip d0 < d_budget d0 ->
    presP F (winArmP F) m0 m4 ->
    (* the frame before the call: the op word, sn at SPF+88 (stored by segment B) and SPF+264, the rest of pscratch *)
    rw_cells psegs m4 (ac_sp F + 144) [C8 (wz 27)] -> rw_cells psegs m4 (ac_sp F + 88) [C8 (wz sn)] ->
    rw_cells psegs m4 (ac_sp F + 264) [C8 (wz sn)] ->
    (exists scr, rw_cells psegs m4 (ac_sp F) [CB 48 scr]) -> (exists sc2, rw_cells psegs m4 (ac_sp F + 64) [CB 24 sc2]) ->
    (exists hl, rw_cells psegs m4 (ac_sp F + 272) [CB 232 hl]) -> (exists lc, rw_cells psegs m4 (ac_sp F + 1152) [CB 56 lc]) ->
    (* the source slot (as at segment A's exit) *)
    (slot < 16)%N -> h_p (nthN slot (d_h d4) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
    h_n (nthN slot (d_h d4) h_empty) = sn -> sn = zlength bs -> 0 < sn <= 65536 -> nthN slot (pws v4) 0 = p ->
    bytes_at psegs m4 p (to_bytes bs) -> Forall (fun b => 0 <= b < 256) bs ->
    (exists pb Ab tb, In (pb, Ab, tb) (lib_arena LA) /\ p = Ab + 16 /\ 16 + sn <= tb) ->
    (* the op's values (model names; c2 / c3 / c4 the three bytes read, kf as Z.b2z kfb) *)
    kind = (if kfb then K_ZBUF else K_RAW) -> (mode < 3)%N -> 0 <= off < sn ->
    0 <= c2 < 256 -> 0 <= c3 < 256 -> 0 <= c4 < 256 ->
    len = (c2 + 256 * c3) mod sn + 1 -> mask = 1 + c4 mod 255 ->
    newn = (if (mode =? 1)%N then (if off =? 0 then 1 else off) else sn) ->
    (* du zalloc_siteA_r2's post, case (true, d') with d' = zgrant d4 pz (16 + newn), a0 = wz (A + 16), at sp = ac_sp F *)
    zsite_common F st4 st5 d4 LA LBL (ac_sp F) m4 m5 errv' ->
    rblock_range A (16 + newn) -> d_live d4 + (16 + newn) <= 4194304 ->
    VAT psegs m5 (ac_sp F + P_V_OFF) (zgrow_c v4 A (16 + newn)) ->
    vm_rel hp (ac_pay F) (ac_cfg F) (zgrant d4 pz (16 + newn)) (zgrow_c v4 A (16 + newn)) -> vm_wf (zgrant d4 pz (16 + newn)) ->
    arena_chain psegs m5 A (d_arena (zgrant d4 pz (16 + newn))) ((pz, A, 16 + newn) :: LA) ->
    scratch_ok m5 (zgrant d4 pz (16 + newn)) ((pz, A, 16 + newn) :: LA) ->
    RHEAP st5 (ac_lb F ++ ((pz, A, 16 + newn) :: LA) ++ LBL) m5 -> librep m5 d4 (pws v4) LA LBL ->
    rw_cells psegs m5 (A + 16) [CB (Z.to_nat newn) (repeat (Z_to_bv 8 0) (Z.to_nat newn))] ->
    implM psegs (mutC_rest kfb kind mode sn off len mask newn (U27_ML.mut_dup newn bs) (zgrant d4 pz (16 + newn))) st5
      (AtJoin librep hp F d0 m0)
      (MS (mkR (wz P27_RET_ZALLOC) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (wz newn) (wz off) (wz (A + 16))
               a1 a2 a3 a4 a5 a6 a7 (wz p) (wz c2) (wz (Z.b2z kfb)) (wz c4) (wz c3) (wz (Z.of_N mode)) (wz sn)
               (wz (ac_sp F + P_VH_END)) (wz 2) (wz kind) t3 t4 t5 t6)
          FR (wz P27_RET_ZALLOC) fc None m5 (seg_rom psegs)).
End U27PCS.
