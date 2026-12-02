(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfPhasesAU GzVprintfKitAU GzipPrintfEntryWalkAU
  GzipPrintfHeadCallsAU GzipPrintfHeadExitAU GzipPrintfHeadEntryAU GzipPrintfHeadFrameAU.
Local Open Scope Z_scope.
Module E := GzipPrintfHeadFrameAU.
Module H := GzipPrintfHeadCallsAU.
Module M := GzVprintfPhasesAU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Local Notation wz := (Z_to_bv 64).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Section Branch.
Context {rc:runConstT}.
Theorem run resv FOK rule ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn T mx sx dx bx gx fx Rx (is_init:bool) model v
  rax u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 w4 w6 w7 w11 u3 u4 u5 u6 F :
  E.pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  E.state resv rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA
    fmt slots args r T mx sx dx bx gx fx Rx -> gz_s32 v ->
  (v = -1 -> model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 dx)=ZIface.sret (gz_err gx,gx) (ZHooksS.gs0 dx)) ->
  let post := GzipPrintfHeadEntryAU.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
  let physical := fun off first second=>M.gzv_msA off p rax sp gp tp u0 u1 u2 a0 first second c2 c3 c4 c5 c6 c7 a2 a1
    w4 w6 w7 w11 u3 u4 u5 u6 F fx mx in
  (v<> -1 -> forall w,I.implMDA Rx (lift resv model dx) sx post (physical (if is_init then 0xf8 else 0x124) (wz v) w)) ->
  I.implMDA Rx (lift resv model dx) sx post (physical (if is_init then 0xf0 else 0x11c) (wz v) c1).
Proof.
  intros input state signed failure post physical next.
  destruct (H.data input state) as (positive & low & high & _ & _ & _ & _ & fp & blk & inv & _).
  assert (address : bv_unsigned (wz (shadow_of (p+120))) = shadow_of (p+120)).
  { apply wa_unsigned. unfold shadow_of,SHB. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations;lia. }
  assert (stop : v= -1 -> forall x y,evtF psegsAUS Rx (fun ms=>I.implMDA Rx (lift resv model dx) sx post ms) (physical 0x2c8 x y)).
  { intros bad x y. apply evtF_done.
    eapply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0 _ (gz_err gx,gx) dx sx);[exact (failure bad)|].
    eapply (proj1 (GzipPrintfHeadExitAU.run (gp:=gp) rax u0 u1 u2 (wz(shadow_of(p+120))) a0 x y c2 c3 c4 c5 c6 c7 a2 a1
      w4 (wz(p+40)) w6 w7 (wz(p+120)) (wz SHB) (wz(shadow_of(p+40))) w11 u3 u4 u5 u6 F input state)).
    apply wa_unsigned;lia. }
  apply GzVprintfKitAU.gzv_implMDA_prefixA. unfold physical,M.gzv_msA. destruct is_init.
  all: first [eapply (GzipPrintfEntryWalkAU.gzv_after_init_walkA Rx _ rax (wz(bv_unsigned sp-128)) gp tp u0 u1 u2
        (wz(shadow_of(p+120))) a0 (wz v) c1 c2 c3 c4 c5 c6 c7 a2 a1 w4 (wz(p+40)) w6 w7 (wz(p+120)) (wz SHB)
        (wz(shadow_of(p+40))) w11 u3 u4 u5 u6 F fx mx p v)
    |eapply (GzipPrintfEntryWalkAU.gzv_after_zero_walkA Rx _ rax (wz(bv_unsigned sp-128)) gp tp u0 u1 u2
        (wz(shadow_of(p+120))) a0 (wz v) c1 c2 c3 c4 c5 c6 c7 a2 a1 w4 (wz(p+40)) w6 w7 (wz(p+120)) (wz SHB)
        (wz(shadow_of(p+40))) w11 u3 u4 u5 u6 F fx mx p v)].
  all: first [eassumption|apply unsigned_lit_wrap|exact stop|intros ok w;apply evtF_done;apply next;exact ok].
Qed.
End Branch.
Arguments run {rc resv FOK rule ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn T mx sx dx bx gx fx Rx} is_init model v.
