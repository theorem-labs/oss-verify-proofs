(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintfLinkA.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Frame Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require PinnedGzipCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipPrintfFixedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipPrintfInvokeA GzipPrintfNestedA
  GzipPrintfNestedInputA GzipPrintfCalleeA GzipPrintfOuterPostA GzipPrintfRetireA GzVprintfKitA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation call_pc := (wz (AddrAS.f_gzprintf+0x114)).
Module C := GzCallInstSA.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.
Module Out := GzipPrintfOuterPostA.

Theorem native {rc : runConstT} resv (compress : PinnedGzipCloseA.compress resv)
    (initialize : PinnedGzipCloseA.initialize resv) : GzipPrintfInvokeA.fixed_native resv.
Proof.
  unfold GzipPrintfInvokeA.fixed_native,GzipPrintfFixedA.gzprintf_stmtSA.
  intros shz ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m L R st d lb lib fk p g lo bound A fmt args ps r canary
    handle_addr positive format_addr handle want locale pin0 aligned pre runtime_cells free fake arena
    bytes chars low high rom global fmt_sep spill values rendered pass pieces star nofp pos guard stall.
  set (top:=bv_unsigned sp). set (q:=top-128).
  pose proof pre as [_ [thread _]].
  apply GzVprintfKitA.gzv_implMDA_prefixA.
  eapply (GzipPrintfNestedA.enter resv L R m st d lb lib fk lo bound); try solve [eassumption|now rewrite <-thread].
  intros fb mm i0 i1 i2 x5 x6 x7 i3 i4 i5 i6 hist nested pin2 saved ptr hdr shadow flagptr va_ptr.
  assert (pinned : GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA mm tp) by now rewrite thread.
  fold top q in hist,nested,saved,va_ptr |- *. apply evtF_done.
  pose proof (GzipPrintfNestedInputA.prepare resv L R m mm st d lb lib fk ra sp tp a0 a1 a2 a3 a4 a5 a6 a7
    s4 s3 s2 s1 s0 fc p g lo bound fb A fmt args ps r canary shz handle_addr positive format_addr
    handle want aligned pre arena bytes chars low high rom global fmt_sep spill values rendered pos guard hist nested pinned saved) as input.
  eapply GzVprintfKitA.gzv_implMDA_thenA.
  - eapply (GzipPrintfLinkA.lower resv (GzipPrintfCalleeA.linked resv compress initialize)); [exact input|exact pinned].
  - intros [[result g'] d'] st' R' ms [post pin3].
    destruct post as (z0 & z1 & z2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & z3 & z4 & z5 & z6 & F' & fc' & m3 & lib' &
      -> & inner & kept & ids & handle').
    change (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m3 tp) in pin3.
    replace (ret_pc call_pc) with call_pc by (apply bv_eq;reflexivity).
    pose proof (Out.collect pre hist handle inner handle' (rest:=[C8 a2;C8 a3;C8 a4;C8 a5;C8 a6;C8 a7])
        fake saved hdr shadow flagptr) as ready.
    destruct ready as (live & fhi & f8 & fimg & flagimg & slo & shi & fg & flagsep & sf & fs & ss & mi &
      magic & lifetime & fl_ptr & active & rf & rs & rg & ri & frame & topbound & rr & stack).
    assert (shimg : AddrAS.img_hi<=shadow_of fb).
    { unfold shadow_of,SHB. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations;lia. }
    eapply GzipPrintfRetireA.run with (flag:=K.fflag L 0 fb) (ra:=ra) (s0:=s0) (s1:=s1) (s2:=s2) (s3:=s3) (s4:=s4)
      (b0:=Z_to_bv 8 241) (b1:=Z_to_bv 8 241) (b2:=Z_to_bv 8 241) (b3:=Z_to_bv 8 241)
      (b4:=Z_to_bv 8 0) (b5:=Z_to_bv 8 243) (b6:=Z_to_bv 8 243) (b7:=Z_to_bv 8 243); try eassumption.
    intros mf stores mono inv mapped outside cleared.
    assert (a16 : bv_unsigned sp mod 16 = 0) by (Z.div_mod_to_equations;lia).
    pose proof (Out.finish pre hist handle inner handle' a16 stack pin3 outside mapped cleared stores mono inv)
      as (outer & translated & pinned_end).
    apply evtF_done. replace (wz top) with sp by (unfold top;symmetry;apply Z_to_bv_bv_unsigned).
    exists z0,z1,z2,(wz (K.fflag L 0 fb)),y2,y3,y4,y5,y6,y7,z3,z4,z5,z6,F',fc',mf,lib'.
    exact (conj eq_refl (conj outer (conj kept (conj ids translated)))).
Qed.
