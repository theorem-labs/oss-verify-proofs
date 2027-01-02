(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List NArith ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState FP Mem Step Cells PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS GzStateBlkA GzReadM GzPrintf_m ZHooksS
  GzipPrintfFormats GzipPrintfStrings.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzVprintfSAU
  LibRepFullA GzRepsCAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AciLocaleSAU F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP LblNoDupA GzRhinvCAU DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require GzipPrintfFixedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfDispatchAU GzipPrintfInvokePostAU
  GzArmCallSAU GzipPrintfShadowAU SAU_A53_state SAU_A44_write_pre SAU_A44_write_model
  GzipPrintfWrapperAU GzipPrintfMemoryAU GzipPrintfEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfRegisters.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeExec := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module C := GzCallInstSAU.
Module Format := GzipPrintfFormats.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module RepLaws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
Module Lbl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LblNoDupA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation wz := (Z_to_bv 64).

Section Native.
  Context {rc : runConstT}.

  Definition model resv g k n raw width :=
    ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
      (fun hk=>GzPrintf_m.gzprintf_x hk g (GzPrintfArmS.pf_fmt k)
        (GzPrintfArmS.pf_args k n (GzPutArmsS.cstr_before_nul raw) width)).
  Theorem invoke resv F FB R d s m c la lib err sv slot pv g k n width ptr raw
      t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
    GzipPrintfWrapperAU.fixed resv ->
    SAU_A53_state.ctx53 resv F FB sv -> fpA (arm_ctxA F FB) R ->
    M.MemInvAo LR HP AI (arm_ctxA F FB) R d s m c la lib err -> dinv d -> gz_roomSAU d ->
    d_alloc_n d + 42 < 2^31 -> frm0 fc -> DriverRuntimeKitA.kit m ->
    (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) -> nthN slot (pws c) 0 = pv ->
    0 < pv < 2^64 -> 0 <= k < 9 -> 0 <= n < 2^32 -> 0 <= width <= GzPrintfArmS.ASTR_MAX ->
    (0 < ptr < 2^47 /\ ptr=mv_arena c+16 /\ (exists id tail, d_arena d=(id,16+zlength raw)::tail) /\
     rw_cells psegsAUS m ptr [CB (length raw) (F_fmt_fp_lib.zb raw)] /\
     Forall (fun b=>0<=b<256) raw /\ In 0 raw /\ 1<=zlength raw<=256) ->
    GzipPrintfStrings.precision_memory psegsAUS m AddrAUS.d_sc_astr ->
    GzipPrintfRegisters.registers (Z.to_N k) n ptr AddrAUS.d_sc_astr width a2 a3 a4 ->
    let ra := wz (GzipPrintfDispatchAU.return_address (Z.to_N k)) in
    let sp := wz (ac_s1 F) in let gp := wz (ac_gp F) in let tp := wz RATP_A in
    NativeExec.implMDA R (model resv g (Z.to_N k) n raw width d) s
      (GzipPrintfInvokePostAU.post F FB R d m la lib pv g k n width ptr)
      (MS (arm_regsSAU F FB (wz k) ra gp tp t0 t1 t2 (wz pv) (wz (Format.AU.address (Z.to_N k)))
            a2 a3 a4 a5 a6 a7 (wz pv) (wz width) (wz (FB+128)) (wz n) (wz ptr) (wz (V_A F)) t3 t4 t5 t6)
          fr (wz AddrAUS.f_gzprintf) fc None m (seg_rom psegsAUS)).
  Proof.
    intros callee ctx fp mem inv gzip_room room frm kit sl hand slotptr bounds ki nr wr
      (ptr_range & -> & (id & tail & ledger) & data & valid & nul & size) precision regs ra sp gp tp.
    set (head:=mv_arena c) in *. set (str:=GzPutArmsS.cstr_before_nul raw).
    set (class:=Z.to_N k) in *. assert (kr : (class<9)%N) by (unfold class;lia).
    pose proof (GzipPrintfEntryAU.runtime_pin _ _ _ _ _ _ _ _ _ _ mem kit) as runtime_pin.
    pose proof mem as (_ & _ & wf & _ & _ & heap & lr & _).
    assert (mi : mem_inv psegsAUS m) by (unfold M.MemInvAo in mem; tauto).
    pose proof (Lbl.lbl_ptr_nodupA _ _ _ _ (H.AI_hb_ids AI _ _ _ _ _ heap)) as ids.
    pose proof (RepLaws.LR_GZ_REP_LAW_A_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA gd gi rh
      m d (pws c) la lib slot g lr sl (proj2 (di_ids _ inv)) ids hand) as handle. rewrite slotptr in handle.
    assert (want : gz_size g = 0 -> 2*gz_want g <= B.AREQMAX).
    { eapply SAU_A44_write_pre.write_want44; [|exact handle].
      intros mx lm p gr [reader _] _ _. destruct (GzReadM.gz_rhinv_want gr reader) as [[_ upper] _].
      unfold B.AREQMAX; lia. }
    destruct (GzipPrintfEntryAU.ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx fp mem inv room frm kr kit)
      as (pre & pin & rt & free & mapped_fake & fake_range & (canary & ssp) & spill).
    pose proof (GzipPrintfMemoryAU.call_arguments (arm_ctxA F FB) R d s m c la lib err slot pv g id tail head raw class n width sp a2 a3 a4 a5 a6 a7
      mem inv sl hand slotptr ledger eq_refl data valid nul precision kr nr wr regs) as vargs.
    unfold M.LBa in vargs. rewrite <- GzArmCallSAU.gz_blocks_armA in vargs.
    destruct (Format.AU.format_bytes m class kr mi) as (fmtbytes & positive & rom).
    destruct (Format.AU.literal class kr) as (_ & row & relro & fmtlow & fmthigh).
    assert (global : GzVprintfSAU.gzv_globA (Format.AU.address class) (zlength (Format.text class)+1)).
    { exists (Format.AU.address class),(zlength (Format.text class)+1). repeat first [assumption|split|lia]. }
    assert (apart : forall x, Format.AU.address class <= x < Format.AU.address class + zlength (Format.text class)+1 ->
                ~ GzStateBlkA.gzfpA (bmapA (d_blocks d) lib) pv g x).
    { intros x range seen. pose proof handle as ([rep _] & hie).
      destruct (GzipPrintfMemoryAU.footprint_in _ _ _ _ _ _ _ rep x seen) as ([[kid ka] kn] & listed & xr).
      pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap (GzipPrintfMemoryAU.from_lib _ _ _ _ listed)) as (bound & _).
      change (B.AIMG_HI <= ka) in bound. change (ka <= x < ka+kn) in xr.
      assert (AddrAUS.d__ZTVN11__sanitizer17SymbolizerProcessE+0x30 <= B.AIMG_HI) by (apply Z.leb_le; vm_compute; reflexivity).
      unfold zlength in range. lia. }
    destruct (GzipPrintfStrings.arena_bytes _ _ _ _ data valid nul) as (_ & strbytes & strsize). fold str in strbytes, strsize.
    destruct (Format.rendered class n str width kr nr strbytes ltac:(unfold zlength in strsize,size; lia) wr)
      as (ps & r & pieces & count & _ & pass & star & nofp).
    pose proof (proj2 gzip_room slot g sl hand) as prev.
    pose proof (SAU_A44_write_model.write_sum44 d g wf prev) as sum.
    assert (offset : gz_pos g + gz_skip g + gz_have g + r <= GzBoundS.GZ_OFF_MAX).
    { unfold GzBoundS.gz_sum, GzBoundS.GZ_OFF_MAX, GzPrintfArmS.ASTR_MAX in *. clear -count sum. lia. }
    pose proof (proj1 (Format.format_model class n str width kr (proj1 wr))) as fmt_nul.
    unfold model, GzPrintf_m.gzprintf_x. fold str. rewrite fmt_nul, pieces.
    assert (fixed : Format.format_result (Format.text class) (GzPrintfArmS.pf_args class n str width) (concat ps) r)
      by (eapply Format.driver_result;[exact kr|exact (proj1 wr)|now rewrite fmt_nul]).
    assert (aligned : bv_unsigned sp mod 32 = 0).
    { destruct ctx as (frame & height & _). pose proof (proj1 frame) as aligned_top.
      unfold sp. rewrite unsigned_lit_wrap, Z.mod_mod_divide by (exists (2^59); reflexivity).
      unfold SAU_DS_FRAME in height. clear -aligned_top height. Z.div_mod_to_equations. lia. }
    unfold GzipPrintfWrapperAU.fixed, GzipPrintfFixedAU.gzprintf_stmtSA in callee.
    eapply (callee (GzipPrintfShadowAU.gzv_shz_instA AI) ra sp gp tp t0 t1 t2 (wz (ac_sp F)) sp
      (wz pv) (wz (Format.AU.address class)) a2 a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz FB) (wz k)
      (wz pv) (wz width) (wz (FB+128)) (wz n) (wz (head+16)) (wz (V_A F)) t3 t4 t5 t6 fr fc m (ac_L F) R s d
      (ac_lb F ++ la) lib (ac_fk (arm_ctxA F FB)) pv g (ac_lo F) (ac_ab F) (Format.AU.address class)
      (Format.text class) (GzPrintfArmS.pf_args class n str width) ps r canary); first [eassumption | exact (proj1 bounds) | apply unsigned_lit; lia
      | reflexivity | exact I].
  Qed.
End Native.
