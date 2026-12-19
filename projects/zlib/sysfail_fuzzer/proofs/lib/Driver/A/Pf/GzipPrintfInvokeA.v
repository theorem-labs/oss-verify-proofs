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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA SASpFrame ArmStmtSA RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzWriteSA GzPrintfSwA GzVprintfSA
  GzStackDepthsSA LibRepFullA GzRepsCA ZtRepA RoLitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface AciLocaleSA F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA LibRepAP LblNoDupA GzRhinvCA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipPrintfFixedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A48_proof GzArmCallSA GzVprintfKitA GzVprintfTopLawsA
  SA_A44_write_pre SA_A44_write_model GzipPrintfArgumentsA GzipPrintfMemoryA GzipPrintfEntryA GzipRuntimePinA.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeExec := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.
Module C := GzCallInstSA.
Module D := GzStackDepthsSA.
Module Format := GzipPrintfFormats.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module RepLaws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.
Module Lbl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LblNoDupA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rh := GzRhinvCA.gz_rhinvCA.
Local Notation wz := (Z_to_bv 64).

Definition image_string a n := exists text, RoLitSA.ro_lit a text /\ n = zlength text+1.

Section Native.
  Context {rc : runConstT}.
  #[local] Abbreviation contract f resv := (f (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
    C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l => H.aresv_ok l resv) AciLocaleSA.LOCP_SA resv
    gd gi rh (C.gzc_aclientA AI) D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA D.TSWRITE_STACK_SA
    D.GZERROR_STACK_SA D.MEMSET_STACK_SA D.STRERR_STACK_SA D.ERRNO_STACK_SA image_string
    D.GZVACATE_STACK_SA D.AMEMMOVE_STACK_SA D.ICVSN_STACK_SA).

  Definition native resv := contract GzPrintfSwA.gzprintf_stmtSA resv.
  Definition fixed_native resv := contract GzipPrintfFixedA.gzprintf_stmtSA resv Format.format_result
    (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).

  Lemma restrict_native resv : native resv -> fixed_native resv.
  Proof. unfold native,fixed_native,GzPrintfSwA.gzprintf_stmtSA,GzipPrintfFixedA.gzprintf_stmtSA. intros full. intros. eapply full;eassumption. Qed.

   
  Theorem invoke_fixed resv F FB R d s m c la lib err sv slot pv g id tail head raw k n width s7 s8 s11
      t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
    fixed_native resv ->
    SA_A48_proof.ctx48 resv F FB sv -> fpA (arm_ctxA F FB) R ->
    M.MemInvAo LR HP AI (arm_ctxA F FB) R d s m c la lib err -> dinv d -> gz_roomSA d ->
    d_alloc_n d + 42 < 2^31 -> frm0 fc ->
    (exists m0, DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
    (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) -> nthN slot (pws c) 0 = pv ->
    0 < pv < 2^64 -> d_arena d = (id,16+zlength raw)::tail -> mv_arena c = head ->
    rw_cells psegsAS m (head+16) [CB (length raw) (F_fmt_fp_lib.zb raw)] ->
    Forall (fun x => 0 <= x < 256) raw -> In 0 raw -> zlength raw <= 256 ->
    rw_cells psegsAS m AddrAS.d_sc_astr [C1 (Z_to_bv 8 65)] ->
    (k < 9)%N -> 0 <= n < 2^32 -> 0 <= width <= GzPrintfArmS.ASTR_MAX ->
    SA_A48_proof.pf_regs48 k n (head+16) width a1 a2 a3 a4 ->
    let ra := wz (SA_A48_proof.pf_ret48 k) in
    let sp := wz (ac_s1 F) in
    let gp := wz (ac_gp F) in
    let tp := wz RATP_A in
    let str := GzPutArmsS.cstr_before_nul raw in
    NativeExec.implMDA R
      (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
        (fun hk => GzPrintf_m.gzprintf_x hk g (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k n str width)) d) s
      (GzVprintfSA.gzv_postA (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA
        C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA gd gi rh
        GzipPrintfEntryA.depth ra sp gp tp (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB))
        (wz (V_A F)) (wz (FB+128)) (wz pv) s7 s8 (wz n) (wz (head+16)) s11 (ac_L F) (ac_lb F ++ la) lib (ac_fk (arm_ctxA F FB)) (ac_lo F) (ac_ab F) pv m R g d)
      (MS (arm_regsSA F FB (wz (FB+128)) ra gp tp t0 t1 t2 (wz pv) a1 a2 a3 a4 a5 a6 a7
            (wz pv) s7 s8 (wz n) (wz (head+16)) s11 t3 t4 t5 t6)
          fr (wz AddrAS.f_gzprintf) fc None m (seg_rom psegsAS)).
  Proof.
    intros callee ctx fp mem inv gzip_room room frm kit sl hand ptr bounds ledger base data valid nul size first
      kr nr wr regs ra sp gp tp str.
    pose proof (GzipPrintfEntryA.runtime_pin _ _ _ _ _ _ _ _ _ _ mem kit) as runtime_pin.
    pose proof mem as (_ & _ & wf & _ & _ & heap & lr & _).
    assert (mi : mem_inv psegsAS m) by (unfold M.MemInvAo in mem; tauto).
    pose proof (Lbl.lbl_ptr_nodupA _ _ _ _ (H.AI_hb_ids AI _ _ _ _ _ heap)) as ids.
    pose proof (RepLaws.LR_GZ_REP_LAW_A_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA gd gi rh
      m d (pws c) la lib slot g lr sl (proj2 (di_ids _ inv)) ids hand) as handle. rewrite ptr in handle.
    assert (want : gz_size g = 0 -> 2*gz_want g <= B.AREQMAX).
    { eapply SA_A44_write_pre.write_want44; [|exact handle].
      intros mx lm p gr [reader _] _ _. destruct (GzReadM.gz_rhinv_want gr reader) as [[_ upper] _].
      unfold B.AREQMAX; lia. }
    destruct (GzipPrintfEntryA.ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx fp mem inv room frm kr kit)
      as (pre & pin & rt & free & mapped_fake & fake_range & (canary & ssp) & spill).
    pose proof (GzipPrintfMemoryA.call_arguments (arm_ctxA F FB) R d s m c la lib err slot pv g id tail head raw k n width sp a1 a2 a3 a4 a5 a6 a7
      mem inv sl hand ptr ledger base data valid nul first kr nr wr regs) as vargs.
    unfold M.LBa in vargs. rewrite <- GzArmCallSA.gz_blocks_armA in vargs.
    pose proof (GzipPrintfArgumentsA.dispatch _ _ _ _ _ _ _ _ kr regs) as (fmtreg & _).
    destruct (Format.A.format_bytes m k kr mi) as (fmtbytes & positive & rom).
    destruct (Format.A.literal k kr) as (_ & row & relro & fmtlow & fmthigh).
    assert (global : GzVprintfSA.gzv_globA (Format.A.address k) (zlength (Format.text k)+1)).
    { exists (Format.A.address k),(zlength (Format.text k)+1). repeat first [assumption|split|lia]. }
    assert (apart : forall x, Format.A.address k <= x < Format.A.address k + zlength (Format.text k)+1 ->
                ~ GzStateBlkA.gzfpA (bmapA (d_blocks d) lib) pv g x).
    { intros x range seen. pose proof handle as ([rep _] & hie).
      destruct (GzipPrintfMemoryA.footprint_in _ _ _ _ _ _ _ rep x seen) as ([[kid ka] kn] & listed & xr).
      pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap (GzipPrintfMemoryA.from_lib _ _ _ _ listed)) as (bound & _).
      change (B.AIMG_HI <= ka) in bound. change (ka <= x < ka+kn) in xr.
      assert (AddrAS.d__ZTVN11__sanitizer17SymbolizerProcessE+0x30 <= B.AIMG_HI) by (apply Z.leb_le; vm_compute; reflexivity).
      unfold zlength in range. lia. }
    destruct (GzipPrintfStrings.arena_bytes _ _ _ _ data valid nul) as (_ & strbytes & strsize). fold str in strbytes, strsize.
    destruct (Format.rendered k n str width kr nr strbytes ltac:(unfold zlength in strsize,size; lia) wr)
      as (ps & r & pieces & count & _ & pass & star & nofp).
    pose proof (proj2 gzip_room slot g sl hand) as prev.
    pose proof (SA_A44_write_model.write_sum44 d g wf prev) as sum.
    assert (offset : gz_pos g + gz_skip g + gz_have g + r <= GzBoundS.GZ_OFF_MAX).
    { unfold GzBoundS.gz_sum, GzBoundS.GZ_OFF_MAX, GzPrintfArmS.ASTR_MAX in *. clear -count sum. lia. }
    assert (stall : image_string GzVprintfSA.STALL_SA (zlength GzPrintf_m.STALL_MSG+1)).
    { exists GzPrintf_m.STALL_MSG. split; [exact GzVprintfKitA.gzv_stall_litA|reflexivity]. }
    pose proof (proj1 (Format.format_model k n str width kr (proj1 wr))) as fmt_nul.
    unfold GzPrintf_m.gzprintf_x. rewrite fmt_nul, pieces.
    assert (fixed : Format.format_result (Format.text k) (GzPrintfArmS.pf_args k n str width) (concat ps) r)
      by (eapply Format.driver_result;[exact kr|exact (proj1 wr)|now rewrite fmt_nul]).
    assert (aligned : bv_unsigned sp mod 32 = 0).
    { destruct ctx as (frame & height & _). pose proof (proj1 frame) as aligned_top.
      unfold sp. rewrite unsigned_lit_wrap, Z.mod_mod_divide by (exists (2^59); reflexivity).
      unfold SA_DS_FRAME in height. clear -aligned_top height. Z.div_mod_to_equations. lia. }
    unfold fixed_native, GzipPrintfFixedA.gzprintf_stmtSA in callee.
    eapply (callee (GzVprintfTopLawsA.gzv_shz_instA AI) ra sp gp tp t0 t1 t2 (wz (ac_sp F)) sp
      (wz pv) a1 a2 a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz (FB+128))
      (wz pv) s7 s8 (wz n) (wz (head+16)) s11 t3 t4 t5 t6 fr fc m (ac_L F) R s d
      (ac_lb F ++ la) lib (ac_fk (arm_ctxA F FB)) pv g (ac_lo F) (ac_ab F) (Format.A.address k)
      (Format.text k) (GzPrintfArmS.pf_args k n str width) ps r canary); first [eassumption | exact (proj1 bounds) | apply unsigned_lit; lia
      | reflexivity].
  Qed.
  Definition invoke resv F FB R d s m c la lib err sv slot pv g id tail head raw k n width s7 s8 s11
      t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc (callee:native resv) :=
    invoke_fixed resv F FB R d s m c la lib err sv slot pv g id tail head raw k n width s7 s8 s11
      t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc (restrict_native resv callee).
End Native.
