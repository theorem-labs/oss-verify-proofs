(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShadowA GzCallAU GzWriteSAU GzOpenSAU GzDeflCvSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU GzStateKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPfAU GzCompPf3AU GzCompPf8AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrLitPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ErrorStringCallAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation gzc_any := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzCompPfAU.gzc_any.
#[local] Abbreviation munch := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch.
#[local] Abbreviation wmono := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono.
#[local] Abbreviation WDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.WRITE_DEPTH_A.
#[local] Abbreviation SEDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StrErrorStmtSAU.STRERROR_DEPTH_AU.
#[local] Abbreviation lsan_cnt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StrErrorStmtSAU.lsan_cnt.
#[local] Abbreviation PLAN_TABA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
#[local] Abbreviation SYS_ENDA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent).

#[local] Abbreviation mem := (word -> option byte).
Section Site.
  Definition gzca_scall_at (R : Z) : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32) (e : Z)
      (L c cnt : word) (lo sp : Z)
      (gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    tp = wz ABase.ATP -> L = wz AciLocaleSAU.LOCP_SAU -> cnt = wz 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= sp - 272 -> sp <= 2 ^ 47 ->
    - 2 ^ 31 <= e < 2 ^ 31 -> 48 <= bv_unsigned tp ->
    ro_cells psegsAUS m (bv_unsigned tp - 48) [C8 L] -> ro_cells psegsAUS m (bv_unsigned L + 40) [C8 c] ->
    c = Z_to_bv 64 0 ->
    mem_inv psegsAUS m ->
    stk psegsAUS m lo (sp - 272) -> lo <= sp - 272 - SEDA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH <= lo ->
    rw_cells psegsAUS m AddrAUS.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)] ->
    StrErrorStmtSAU.strerror_cellsSAU m tp cnt ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (sp - 272 - lo) ->
    rng RNG (lsan_cnt tp) 4 -> rng RNG (bv_unsigned tp - 48) 8 -> rng RNG (bv_unsigned L + 40) 8 ->
    (forall (u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
       AddrAUS.d_errmsgstr <= bv_unsigned b0 ->
       bv_unsigned b0 + Z.of_nat (length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.StrError.strerror_m e)) + 1
         <= AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr ->
       bytes_at psegsAUS m' (bv_unsigned b0)
         (map (Z_to_bv 8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.StrError.strerror_m e ++ [0])) ->
       munch [(sp - 272 - SEDA, sp - 272); (lsan_cnt tp, lsan_cnt tp + 4)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 272) ->
       rw_cells psegsAUS m' AddrAUS.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)] ->
       rw_cells psegsAUS m' (lsan_cnt tp) [C4 cnt] ->
       evtF psegsAUS RNG Q
         (gzc_any (wz R) sp gp tp u0 u1 u2 s0 s1 b0 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
            u3 u4 u5 u6 F R fc m')) ->
    evtF psegsAUS RNG Q
      (gzc_any (wz R) sp gp tp t0 t1 t2 s0 s1 (wz e) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t3 t4 t5 t6 F AddrAUS.f___interceptor_trampoline_strerror fc m).

  Lemma gzca_scallA : forall R : Z, 0 <= R < 2 ^ 64 -> R mod 2 = 0 -> gzca_scall_at R.
  Proof.
    intros R RR R2. unfold gzca_scall_at.
    intros RNG Q m F fc e L c cnt lo sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      TPE LE CN SPL SPH HE HT RL RC C0 MI ST LO KH RI SC RIMG RLO RCNT RTP RL40 K.
    subst tp L cnt c.
     
    assert (EU : bv_unsigned (Z_to_bv 64 (sp - 272)) = sp - 272).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in SPL.
      rewrite Z_to_bv_unsigned. apply bv_wrap_small.
      assert (M64 : bv_modulus 64 = 18446744073709551616) by reflexivity. rewrite M64. lia. }
    rewrite <- EU in ST, LO, RLO.
     
    pose proof (ErrorStringCallAU.call_native RNG (wz R) (wz (sp - 272)) gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
      s8 s9 s10 s11 t3 t4 t5 t6 F fc m e lo HE RL RC MI ST LO KH RI SC RIMG RLO RCNT RTP RL40)
      as HS.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzCompPfAU.gzc_any.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut; [exact HS |].
    intros ms' (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & E & B1 & B2 & BA & MU & WM & MI'
                & ST' & RI' & CN').
    subst ms'.
    rewrite EU in MU, ST'.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even R RR R2).
    exact (K u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' B1 B2 BA MU WM MI' ST' RI' CN').
  Qed.

End Site.
