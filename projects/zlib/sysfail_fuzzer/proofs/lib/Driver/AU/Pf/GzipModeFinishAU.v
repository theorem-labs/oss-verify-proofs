(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Walk RunConst Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenInitializeAU GzipModeStepAU GzipModeTableAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Module U := GzOpenWalkU.
Module Init := GzipOpenInitializeAU.
Module Step := GzipModeStepAU.
Module Table := GzipModeTableAU.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation mem := (word -> option byte).

Definition final_regs sp gp tp p ptr fd path g a1 a2 scratch :=
  mkR (wz 3) (wz sp) gp tp (wz (Z.b2z (gm_excl g))) (wz 8192) (wz 1) (wz (shadow_of (p+24))) (wz (U.oflag_base g))
    (wz p) a1 a2 (wz (p+100)) (wz (ptr+1)) (wz (shadow_of (p+64))) (wz (shadow_of (p+96)))
    (wz (shadow_of (p+100))) (wz (p+24)) fd path (wz ptr) scratch (wz (p+64))
    (wz SHB) (wz (U.gm_flags g)) (wz Table.jt_base) (wz 7247) (wz 9) (wz (-1)) (wz 77) (wz 0).

Section Finish.
Context {rc : runConstT} (R : footprint) (Q : machine_state -> Prop).
Variables sp p ptr : Z.
Variables gp tp fd path : word.
Variables (F : bvmap 5 word) (fc : bv 32).
Local Abbreviation ev m off r := (evtF psegsAUS R Q (MS r F (wz (AddrAUS.f_gz_open+off)) fc None m (seg_rom psegsAUS))).

Lemma validate m g a1 scratch j0 j28 j48 j68 j104 j124 j136 :
  0<p -> p+248<=2^47 -> gz_blkA m p -> gz_fpA R p -> U.scan_ok g -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m p (Step.state_fields g j0 j28 j48 j68 j104 j124 j136) ->
  (forall g' m' x1 x2, U.gz_mode_fin g=Some g' ->
     rw_cells psegsAUS m' p (Step.state_fields g' j0 j28 j48 j68 j104 j124 j136) ->
     munch [(p,p+248)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ev m' 0x3f0 (final_regs sp gp tp p ptr fd path g' x1 x2 scratch)) ->
  (forall x1 x2, U.gz_mode_fin g=None -> ev m 0x5ac (final_regs sp gp tp p ptr fd path g x1 x2 scratch)) ->
  ev m 0x364 (Step.regs sp gp tp p ptr fd path g a1 scratch (wz 0)).
Proof.
  intros positive top (aligned & zero & legal) (data & shadow) good inv fields accepted rejected.
  assert (shaccess : forall i, 0<=i<248 -> rng R (shadow_of (p+i)) 1).
  { intros i hit. rewrite nshz_248 in shadow by lia. eapply rng_sub; [exact shadow| |].
    all: unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;cbn;Z.div_mod_to_equations;lia. }
  pose proof (Init.shadow_byte m p 24 ltac:(lia) aligned ltac:(lia) zero) as b24.
  pose proof (Init.shadow_byte m p 64 ltac:(lia) aligned ltac:(lia) zero) as b64.
  pose proof (shaccess 24 ltac:(lia)) as a24. pose proof (shaccess 64 ltac:(lia)) as a64.
  pose proof (munch_refl [(p,p+248)] m) as writes. pose proof (wmono_refl psegsAUS m) as mono.
  assert (head : forall a1', ev m 0x398 (final_regs sp gp tp p ptr fd path g a1' (wz 0) scratch)).
  { intros a1'. destruct g as [mode level strategy direct excl ce nb]. destruct good as (modes & directs & levels & strategies).
    cbn [gm_mode gm_direct] in modes,directs.
    unfold Step.state_fields,Init.fields in fields,accepted. unfold final_regs in *. unfold shadow_of in *.
    cbn [gm_mode gm_direct gm_level gm_strategy gm_excl gm_cloexec gm_nonblock] in *.
    destruct modes as [->|[->|[->| ->]]]; destruct directs as [->|[->| ->]].
    Local Ltac walk_validation :=
      repeat lazymatch goal with |- evtF _ _ _ (MS _ _ (wz ?pc) _ _ _ _) =>
        let k := eval vm_compute in (pc-AddrAUS.f_gz_open) in
        lazymatch k with 0x3f0 => fail | 0x5ac => fail | _ => zstep;
          try lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?b then _ else _) _ _ _ _) =>
            let flag:=eval vm_compute in b in
            replace b with flag by (vm_compute;reflexivity); cbv iota end end end.
    all: walk_validation.
    all: try (eapply rejected;reflexivity).
    all: lazymatch type of accepted with forall _ _ _ _, U.gz_mode_fin ?g0=_ -> _ =>
      let r := eval cbn [U.gz_mode_fin gm_mode gm_direct GZ_READ GZ_NONE Z.eqb Pos.eqb] in (U.gz_mode_fin g0) in
      lazymatch r with Some ?g1 => eapply accepted with (g':=g1);
        [reflexivity|eassumption|eassumption|eassumption|eassumption] end end. }
  unfold Step.regs,final_regs in *. unfold shadow_of in *.
  destruct (gm_excl g) eqn:exclusive; unfold U.oflag_base in head; rewrite exclusive in head.
  - zstep. zstep. if_false. do 3 zstep. if_true. apply head.
  - zstep. zstep. if_true. do 3 zstep. if_false. apply head.
Qed.
End Finish.
