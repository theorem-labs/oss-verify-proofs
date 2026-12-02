(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Walk Arr Frame Mem ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenStoreAU GzipOpenFdStoreAU GzipOpenResetAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Store := GzipOpenFdStoreAU.
Module Reset := GzipOpenResetAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Definition regs link q gp tp p fd path n s0 s1 s9 s10 s11 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  mkR link (wz q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    (wz (p+24)) (wz fd) path (wz p) (wz (p+32)) (wz n) (wz SHB) s9 s10 s11 t3 t4 t5 t6.

Section DescriptorFd.
Context {rc : runConstT} (R : footprint) (Q : machine_state->Prop).
Lemma install m q gp tp p fd path n gm dest j0 j28 j48 j68 j104 j124 j136 (closed : bool)
    link s0 s1 s9 s10 s11 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc :
  0<p -> p+248<=2^47 -> 0<=fd<2^31 -> gz_blkA m p -> gz_fpA R p -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m p (GzipOpenStoreAU.fields gm dest j0 j28 j48 j68 j104 j124 j136) ->
  (forall mx, rw_cells psegsAUS mx p (Store.fields gm fd dest j0 j48 j68 j104 j124 j136) ->
    munch [(p+28,p+32)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
    evtF psegsAUS R Q (MS (Store.installed link q gp tp p fd path n s0 s1 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6)
      F (wz (AddrAUS.f_gz_open+0x548)) fc None mx (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (regs link q gp tp p fd path n s0 s1 s9 s10 s11 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
    F (wz (AddrAUS.f_gz_open+if closed then 0x4e0 else 0x454)) fc None m (seg_rom psegsAUS)).
Proof.
  intros pos top descriptor block fp inv state next.
  destruct (Reset.shadow m R p pos top block fp m 28 (munch_refl _ _) ltac:(lia)) as [b28 a28].
  pose proof (proj1 fp) as data. pose proof (munch_refl [(p+28,p+32)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  unfold regs,GzipOpenStoreAU.fields,Store.fields,Store.installed,shadow_of in *.
  destruct closed;do 6 zstep;try if_true.
  all: do 3 zstep;brF_f nonnegative;eapply next;eassumption.
Qed.
End DescriptorFd.
