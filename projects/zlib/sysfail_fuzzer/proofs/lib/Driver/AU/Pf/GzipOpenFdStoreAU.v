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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenStoreAU GzipOpenInitializeAU GzipModeTableAU.
Import ListNotations.
Local Open Scope Z_scope.
Module U := GzOpenWalkU.
Module Init := GzipOpenInitializeAU.
Module Store := GzipOpenStoreAU.
Module Table := GzipModeTableAU.
#[local] Abbreviation wz := (Z_to_bv 64).

Definition fields g fd path j0 j48 j68 j104 j124 j136 :=
  [CB 24 j0; C4 (wz (gm_mode g)); C4 (wz fd); C8 (wz path); C4 (wz 0); C4 (wz 8192);
   CB 16 j48; C4 (wz (gm_direct g)); CB 28 j68; C4 (wz (gm_level g)); C4 (wz (gm_strategy g));
   CB 16 j104; C4 (wz 0); CB 4 j124; C8 (wz 0); CB 112 j136].

Definition installed link q gp tp p fd path n s0 s1 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 :=
  mkR link (wz q) gp tp t0 t1 t2 s0 s1 (wz p) (wz (p+28)) (wz (shadow_of (p+28))) (wz (-1))
    a4 a5 a6 a7 (wz (p+24)) (wz fd) path (wz p) (wz (p+32)) (wz n) (wz SHB) s9 s10 s11 t3 t4 t5 t6.

Definition path_free q gp tp p dest r :=
  exists t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6,
    r=mkR (wz (AddrAUS.f_gz_open+0x5a8)) (wz q) gp tp t0 t1 t2 (wz p) s1 (wz dest)
      a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

Section FdStore.
Context {rc : runConstT} (R : footprint) (Q : machine_state->Prop).
Lemma from_open m q gp tp p path gm dest n fd j0 j28 j48 j68 j104 j124 j136
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc :
  0<p -> p+248<=2^47 -> (fd=(-1) \/ 0<=fd<2^31) ->
  gz_blkA m p -> gz_fpA R p -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m p (Store.fields gm dest j0 j28 j48 j68 j104 j124 j136) ->
  (forall mx r, fd=(-1) -> path_free q gp tp p dest r -> munch [(p+28,p+32)] m mx ->
    wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
    evtF psegsAUS R Q (MS r F (wz AddrAUS.f___wrap_free) fc None mx (seg_rom psegsAUS))) ->
  (forall mx, 0<=fd<2^31 -> rw_cells psegsAUS mx p (fields gm fd dest j0 j48 j68 j104 j124 j136) ->
    munch [(p+28,p+32)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
    evtF psegsAUS R Q (MS (installed (wz (AddrAUS.f_gz_open+0x520)) q gp tp p fd path n
      (wz (shadow_of (p+24))) (wz (U.oflag_base gm)) (wz (U.gm_flags gm)) (wz (shadow_of (p+32))) (wz 7247)
      t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6) F (wz (AddrAUS.f_gz_open+0x548)) fc None mx (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (mkR (wz (AddrAUS.f_gz_open+0x520)) (wz q) gp tp t0 t1 t2 (wz (shadow_of (p+24))) (wz (U.oflag_base gm))
    (wz fd) a1 a2 a3 a4 a5 a6 a7 (wz (p+24)) (wz (-1)) path (wz p) (wz (p+32)) (wz n)
    (wz SHB) (wz (U.gm_flags gm)) (wz (shadow_of (p+32))) (wz 7247) t3 t4 t5 t6)
    F (wz (AddrAUS.f_gz_open+0x520)) fc None m (seg_rom psegsAUS)).
Proof.
  intros pos top choice (alg & zero & legal) (data & shadow) inv state failed yes.
  assert (access : forall i, 0<=i<248 -> rng R (shadow_of (p+i)) 1).
  { intros i range. rewrite nshz_248 in shadow by lia. eapply rng_sub;[exact shadow| |].
    all: unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;cbn;Z.div_mod_to_equations;lia. }
  pose proof (Init.shadow_byte m p 28 ltac:(lia) alg ltac:(lia) zero) as b28.
  pose proof (access 28 ltac:(lia)) as a28. pose proof (access 32 ltac:(lia)) as a32.
  pose proof (munch_refl [(p+28,p+32)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  unfold Store.fields,fields,installed,shadow_of in *. do 7 zstep. if_false. zstep. zstep.
  destruct choice as [->|fd_ok].
  - zstep. if_true.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (zero' : shz0 psegsAUS mx p 248) by (refine (proj1 (proj2 (gz_blkA_munch [(p+28,p+32)] m mx p ltac:(lia) _ (conj alg (conj zero legal)) _)));
        [intros x band;cbn [outside];unfold amem_rng in legal;lia|eassumption]) end.
    pose proof (Init.shadow_byte _ p 32 ltac:(lia) alg ltac:(lia) zero') as b32. unfold shadow_of in b32.
    do 2 zstep. if_false. do 4 zstep. eapply failed; first [reflexivity|eassumption|unfold path_free;repeat eexists].
  - zstep. brF_f nozero. eapply yes;assumption.
Qed.
End FdStore.
