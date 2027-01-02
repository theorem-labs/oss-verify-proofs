(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Walk Arr Frame Mem ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenFdStoreAU GzipOpenResetAU GzipModeStartAU.
Import ListNotations.
Local Open Scope Z_scope.
Module U := GzOpenWalkU.
Module Store := GzipOpenFdStoreAU.
Module Reset := GzipOpenResetAU.
Module Start := GzipModeStartAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Inductive side := reading | writing | appending.
Definition mode s := match s with reading=>GZ_READ | writing=>GZ_WRITE | appending=>GZ_APPEND end.
Definition whence s := match s with reading=>1 | _=>2 end.
Definition site s := AddrAUS.f_gz_open+match s with reading=>0x610 | writing=>0x63c | appending=>0x578 end.
Definition working s link q gp tp p fd n (path : word) (save0 : word) (save1 : word) save9 save10
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  mkR link (wz q) gp tp t0 t1 t2 (wz (shadow_of (p+24))) (match s with reading=>wz p | _=>save1 end)
    a0 a1 a2 a3 a4 a5 a6 a7 (wz (p+24)) (wz fd) path (wz p)
    (wz (p+32)) (wz n) (wz SHB) save9 save10 (wz 7247) t3 t4 t5 t6.

Section Select.
Context {rc : runConstT} (R : footprint) (Q : machine_state -> Prop).
Lemma select m q gp tp p fd (path : word) dest n gm s J l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    link save0 save1 save9 save10 save11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc :
  0<p -> p+248<=q -> q+176<=2^47 -> 0<=fd<2^31 -> gm_mode gm=mode s ->
  save0=wz (shadow_of (p+24)) -> save11=wz 7247 -> gz_blkA m p -> gz_fpA R p -> rng R q 176 -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m p (U.ocells gm fd dest J) ->
  rw_cells psegsAUS m q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  (forall a1 a2 a3 a4', match s with
   | writing=>evtF psegsAUS R Q (MS (working s link q gp tp p fd n path save0 save1 save9 save10
      t0 t1 t2 (wz p) a1 a2 a3 a4' a5 a6 a7 t3 t4 t5 t6) F (wz (site s)) fc None m (seg_rom psegsAUS))
   | _=>evtF psegsAUS R Q (MS (working s (wz (site s)) q gp tp p fd n path save0 save1 save9 save10
      t0 t1 t2 (wz fd) (wz 0) (wz (whence s)) a3 a4' a5 a6 a7 t3 t4 t5 t6) F (wz AddrAUS.f_tramp_sys_lseek) fc None m (seg_rom psegsAUS))
   end) ->
  evtF psegsAUS R Q (MS (Store.installed link q gp tp p fd path n save0 save1 save9 save10 save11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6)
    F (wz (AddrAUS.f_gz_open+0x548)) fc None m (seg_rom psegsAUS)).
Proof.
  intros pos upper top descriptor md shade shade11 block fp stack inv state frame next.
  pose proof (proj1 fp) as data.
  destruct (Reset.shadow m R p pos ltac:(lia) block fp m 24 (munch_refl _ _) ltac:(lia)) as [b24 a24].
  destruct (Reset.shadow m R p pos ltac:(lia) block fp m 28 (munch_refl _ _) ltac:(lia)) as [b28 a28].
  subst save0 save11. unfold Store.installed,U.ocells,Start.loopframe,working,site in *. rewrite md in state.
  unfold shadow_of in *. destruct s;cbn [mode whence] in state,next |- *.
  Local Ltac walk_target stop :=
    repeat lazymatch goal with |- evtF _ _ _ (MS _ _ (wz ?pc) _ _ _ _) =>
      let k:=eval vm_compute in (pc-AddrAUS.f_gz_open) in
      tryif constr_eq k stop then fail else (zstep;
        try lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?b then _ else _) _ _ _ _) =>
          let v:=eval vm_compute in b in replace b with v by (vm_compute;reflexivity);cbv iota end) end.
  - walk_target 0x60c. zstep. rewrite (AKit.sx32_lit fd ltac:(lia)). eapply (next (wz 0) (wz 0)).
  - walk_target 0x63c. eapply next.
  - walk_target 0x574. zstep. eapply (next (wz 0) (wz 0)).
Qed.
End Select.
