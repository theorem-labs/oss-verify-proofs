(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenCopiedAU GzipOpenStoreAU GzipOpenInitializeAU GzipModeTableAU.
Import ListNotations.
Local Open Scope Z_scope.
Module U := GzOpenWalkU.
Module Copy := GzipOpenCopiedAU.
Module Store := GzipOpenStoreAU.
Module Init := GzipOpenInitializeAU.
Module Table := GzipModeTableAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Section File.
Context {rc : runConstT} (R : footprint) (Q : machine_state->Prop).
Definition open_regs q gp tp p path gm n t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  mkR (wz (AddrAUS.f_gz_open+0x520)) (wz q) gp tp t0 t1 t2 (wz (shadow_of (p+24))) (wz (U.oflag_base gm))
    path (wz (gz_oflag gm)) (wz GZ_OPEN_PERM) a3 a4 a5 a6 a7 (wz (p+24)) (wz (-1)) path (wz p) (wz (p+32)) (wz n)
    (wz SHB) (wz (U.gm_flags gm)) (wz (shadow_of (p+32))) (wz 7247) t3 t4 t5 t6.

Lemma flags m q gp tp p path gm dest n j0 j28 j48 j68 j104 j124 j136
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc :
  0<p -> p+248<=2^47 -> gz_blkA m p -> gz_fpA R p -> mem_inv psegsAUS m ->
  gm_mode gm=GZ_WRITE \/ gm_mode gm=GZ_READ \/ gm_mode gm=GZ_APPEND ->
  rw_cells psegsAUS m p (Store.fields gm dest j0 j28 j48 j68 j104 j124 j136) ->
  (forall x, evtF psegsAUS R Q (MS (open_regs q gp tp p path gm n t0 t1 t2 x a4 a5 a6 a7 t3 t4 t5 t6)
    F (wz AddrAUS.f_tramp_sys_open) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (Copy.returned_regs q gp tp p (wz (-1)) path gm n t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
    F (wz (AddrAUS.f_gz_open+0x43c)) fc None m (seg_rom psegsAUS)).
Proof.
  intros positive top (aligned & zero & legal) (data & shadow) inv modes fields cont.
  pose proof (Init.shadow_byte m p 24 ltac:(lia) aligned ltac:(lia) zero) as read.
  assert (access : rng R (shadow_of (p+24)) 1).
  { rewrite nshz_248 in shadow by lia. eapply rng_sub;[exact shadow| |].
    all: unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;cbn;Z.div_mod_to_equations;lia. }
  unfold Copy.returned_regs,Store.fields,open_regs,shadow_of in *. zstep. zstep. if_true.
  zstep. zstep. if_false. do 3 zstep.
  destruct gm as [mode level strategy direct excl ce nb]. cbn [gm_mode] in modes.
  destruct modes as [->|[->| ->]].
  Local Ltac walk :=
    repeat lazymatch goal with |- evtF _ _ _ (MS _ _ (wz ?pc) _ _ _ _) =>
      let k := eval vm_compute in (pc-AddrAUS.f_gz_open) in
      lazymatch k with 0x51c => fail | _ => zstep;
        try lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?b then _ else _) _ _ _ _) =>
          let flag:=eval vm_compute in b in replace b with flag by (vm_compute;reflexivity); cbv iota end end end.
  all: cbn [gm_mode] in fields |- *;walk;zstep.
  all: destruct excl,ce,nb; apply cont.
Qed.
End File.
