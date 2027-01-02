(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Step Cells Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg AddrAUS ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit TreesApiF6a DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CompressCallerAU GzDinitBrZcA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientStmtAU SysfailCompressAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Caller := CompressCallerAU.
Module Contract := CompressClientStmtAU.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segments := psegsAUS.



Section Branch.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA rc).
  Variable resv : list (Z * Z).
  Variable m : word -> option byte.
  Variable FR : bvmap 5 word.
  Variable fc : bv 32.
  Variables sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s10 s11 t3 t4 t5 t6 : word.
  Variables dlc src dst capacity : Z.
  Variable input : list Z.
  #[local] Abbreviation staged := (wz (ZIface.zlength input)).
  #[local] Abbreviation at_flag := (Caller.at_pc m FR fc sp gp tp t0 t1 t2 s0 s1 a5 a6 a7
    s2 s3 s4 staged s10 s11 t3 t4 t5 t6 dlc (addr! (AddrAUS.f_dsl_step + 0x3680))).
  Variable operand : Z.
  Variable prior_status : word.
  #[local] Abbreviation level := (operand mod 11 - 1).
  #[local] Abbreviation saved_status := (wz operand).
  #[local] Abbreviation entry_s8 := (wz (addr! (AddrAUS.d_sc_in - 1260))).
  Local Definition return_address (two : bool) := wz (if two then Caller.returned_level else Caller.returned_default).
  Local Definition s8_after (two : bool) : word := if two then wz level else entry_s8.
  Local Definition selected (two : bool) (hk : ZIface.zhooks zghost) :=
    if two then Deflate.compress2_m hk capacity input level else Deflate.compress_m hk capacity input.

  Local Definition returned two L R d s LB LBL FK errv lo :=
    fun r s' R' ms' => let '(result, d') := r in let '(rcv, out, written) := result in
        Contract.zc_postA_e AI (return_address two) sp gp tp s0 s1 s2 s3 s4 (wz dlc) staged saved_status
          (s8_after two) (wz Caller.output_base) s10 s11 L R d s LB LBL FK m errv
          (ZHooksS.has_deny (ZHooksSFacts.zlog req_zc G0 (selected two) d)) lo dst capacity dlc 0
          rcv out written 0 d' s' R' ms'.

  Lemma from_flag_raw two L R d s LB LBL FK errv lo junk ra a1 a2 a3 a4 :
    0 <= operand < 256 ->
    mem_inv segments m ->
    rw_cells segments m AddrAUS.d_sc_in [C8 (wz src)] ->
    rw_cells segments m AddrAUS.d_sc_out [C8 (wz dst)] ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    Contract.zc_preA_e AI resv L R d s LB LBL FK m errv (return_address two) sp tp fc lo
      Contract.ZC_DMALLOCS Contract.D2W_FREE_RAS_SAE Contract.ZC_VER_C ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.trees_tab_shz m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.dcfg_okA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 m ->
    Contract.zc_cbufsA AI R m LB FK sp dst dlc src capacity input junk ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (zliftD (amallocD resv) afreeD req_zc G0 (selected two) d) s
      (returned two L R d s LB LBL FK errv lo)
      (at_flag ra (wz (Z.b2z two)) a1 a2 a3 a4 saved_status entry_s8).
  Proof.
    intros side inv source target image pre trees cfg checks buffers.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    eapply Caller.from_flag with (src:=src) (dst:=dst); try eassumption.
    apply evtF_done. destruct two; unfold selected, return_address, s8_after in *.
    - eapply (SysfailCompressAU.compress2 resv); try eassumption.
      pose proof (Z.mod_pos_bound operand 11 ltac:(lia)). lia.
    - eapply (SysfailCompressAU.compress resv); eassumption.
  Qed.
  Lemma from_flag two L R d s LB LBL FK errv lo junk ra a1 a2 a3 a4 :
    0 <= operand < 256 ->
    mem_inv segments m ->
    rw_cells segments m AddrAUS.d_sc_in [C8 (wz src)] ->
    rw_cells segments m AddrAUS.d_sc_out [C8 (wz dst)] ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    Contract.zc_preA_e AI resv L R d s LB LBL FK m errv (return_address two) sp tp fc lo
      Contract.ZC_DMALLOCS Contract.D2W_FREE_RAS_SAE Contract.ZC_VER_C ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.trees_tab_shz m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.dcfg_okA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 m ->
    Contract.zc_cbufsA AI R m LB FK sp dst dlc src capacity input junk ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (ZHooksS.zliftZC (amallocD resv) afreeD req_zc G0 (selected two) d) s
      (fun r s' R' ms' => exists ticked,
        snd r = ZHooksSFacts.zc_errno_fix (ZHooksSFacts.zlog req_zc G0 (selected two) d) ticked /\
        returned two L R d s LB LBL FK errv lo (fst r, ticked) s' R' ms')
      (at_flag ra (wz (Z.b2z two)) a1 a2 a3 a4 saved_status entry_s8).
  Proof.
    intros side inv source target image pre trees cfg checks buffers.
    destruct (ZLogCompress.compress2_run (DState.d_alloc_n d) (DState.d_sched32 d)
      (DState.d_cfg d) capacity input (if two then level else ZIface.Z_DEFAULT_COMPRESSION))
      as (a & g & run & _).
    assert (evaluated : selected two (hooksD req_zc G0)
      (mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet (a, g)).
    { destruct two; exact run. }
    eapply GzDinitBrZcA.zliftZC_of_zliftD_anyA; [exact evaluated|].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    - apply (from_flag_raw two L R d s LB LBL FK errv lo junk); assumption.
    - intros [value ticked] st footprint state result. exists ticked. split; [|exact result].
      unfold ZHooksSFacts.zc_errno_fix, ZHooksSFacts.zlog. rewrite evaluated. reflexivity.
  Qed.
End Branch.
