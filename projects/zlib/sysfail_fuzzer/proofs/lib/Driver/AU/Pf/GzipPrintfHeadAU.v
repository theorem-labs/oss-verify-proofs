(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_bytes2.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzVprintfPfHeadU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzVprintfSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfPhasesAU GzipPrintfHeadClearAU GzipPrintfHeadInitAU GzipPrintfHeadZeroAU GzipPrintfHeadVacAU GzipPrintfHeadTestAU
  GzipPrintfHeadCompAU GzipPrintfHeadBytesAU GzipPrintfHeadEntryAU GzipPrintfHeadFrameAU GzipRuntimePinAU WriterBindingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfFormats GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PinnedGzipCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
Local Open Scope Z_scope.
Module E := GzipPrintfHeadFrameAU.
Module U := GzVprintfPfHeadU.
Module M := GzVprintfPhasesAU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Local Notation wz := (Z_to_bv 64).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation after_clear := (GzVprintfSAU.GZVPRINTF_TICKS_A-1).
Local Notation cut := (GzVprintfSAU.GZVACATE_TICKS_A + GzOpenS.GZERROR_TICKS).
Section Head.
Context {rc:runConstT}.
Theorem run resv (comp:PinnedGzipCloseAU.compress resv) (init:PinnedGzipCloseAU.initialize resv)
  ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn :
  E.pre resv GzipPrintfFormats.format_result ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
  let post := GzipPrintfHeadEntryAU.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
  (forall rax u0 u1 u2 c0 c1 c2 c3 c4 c7 w4 w11 u3 u4 u5 u6 F' fy my sy dy bys gy Ry,
    E.state resv (fun x=>gz_size x<>0) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA
      fmt slots args r cut my sy dy bys gy fy Ry -> M.gzv_saved_avail my sp p -> gz_err gy=0 \/ gz_again gy<>0 ->
    I.implMDA Ry (lift resv (fun hk=>M.gzv_bodyA hk gy (concat ps) r) dy) sy post
      (M.gzv_msA 0x2ec p rax sp gp tp u0 u1 u2 a0 c0 c1 c2 c3 c4 (wz(p+144)) w11 c7
        a2 a1 w4 (wz(p+136)) (wz(p+48)) (wz(shadow_of(p+136))) u3 u4 u5 u6 F' fy my)) ->
  I.implMDA R (lift resv (fun hk=>GzPrintf_m.gzvprintf_x hk g (concat ps) r) d) st post
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAUS.f_gzvprintf) fc None m (seg_rom psegsAUS)).
Proof.
  intros input pin post next. pose proof input as (_ & _ & _ & _ & _ & _ & want & _).
  pose proof (GzipPrintfHeadBytesAU.output _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ input) as bytes.
  assert (range : 0<=r<2^31).
  { pose proof input as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
       (k & v & str & wid & parts & _ & _ & _ & pieces & _ & _) & _).
    pose proof (Printf_bytes2.printf_pieces2_r_max _ _ _ _ pieces) as bound. change (0<=r<=2147483647) in bound. lia. }
  eapply GzipPrintfHeadClearAU.run;[exact input|exact pin|exact bytes|].
  intros di si Ri mi bi Fi fi ti0 ti1 ti2 i0 i1 i2 i3 i4 i5 i6 i7 ti3 ti4 ti5 ti6 state.
  eapply (GzipPrintfHeadInitAU.run resv _ init) with (T:=after_clear);[exact input|exact pin|exact bytes|exact want|apply Z.leb_le;reflexivity|exact state|].
  intros ri gi mi' si' di' bi' fi' Ri' rai i0' i1' i2' xi0 xi1 xi2 xi3 xi4 xi5 xi6 xi7 i3' i4' i5' i6' Fi' ri_ok after_init.
  eapply (GzipPrintfHeadZeroAU.run resv _ (WriterBindingAU.zero_from resv comp init)) with (T:=after_clear-7);[exact input|exact pin|exact bytes|lia|exact ri_ok
    |apply Z.leb_le;reflexivity|exact after_init|].
  intros rz gz mz sz dz bz fz Rz raz z0 z1 z2 xz0 xz1 xz2 xz3 xz4 xz5 xz6 xz7 z3 z4 z5 z6 Fz rz_ok after_zero.
  eapply GzipPrintfHeadVacAU.run;[exact input|exact after_zero|exact rz_ok| |].
  - intros ready v0 v1 v2 v3 v4 sized slot. eapply GzipPrintfHeadTestAU.run;[exact input|exact sized|apply Z.leb_le;reflexivity|].
    intros v0' v1' v2' at_cut valid. eapply next;[exact at_cut|exact slot|exact valid].
  - intros stored q e2 e3 e4 cursor full empty saved spills.
    eapply (GzipPrintfHeadCompAU.run resv _ comp) with (T:=after_clear-7-1);[exact input|exact pin|exact bytes|apply Z.leb_le;reflexivity|exact cursor|exact full|exact empty
      |exact saved|exact spills|].
    intros mf sf df bf gf ff Rf f0 f1 f2 xf0 xf1 xf2 xf3 xf4 xf6 xf7 f3 f4 f5 f6 Ff sized slot. eapply GzipPrintfHeadTestAU.run;[exact input|exact sized|apply Z.leb_le;reflexivity|].
    intros v0' v1' v2' at_cut valid. eapply next;[exact at_cut|exact slot|exact valid].
Qed.
End Head.
