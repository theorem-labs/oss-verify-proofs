(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Walk RunConst Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipOpenInitializeA GzipModeTableA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation mem := (word -> option byte).

Definition regs sp gp tp p ptr fd path g a1 scratch char :=
  mkR (wz (-1)) (wz sp) gp tp (wz (Z.b2z (gm_excl g))) (wz 31153) (wz 1) (wz (GzOpenWalkU.gm_flags g)) (wz 7247)
    (wz p) a1 (wz (p+96)) (wz (p+100)) (wz (ptr+1)) (wz (shadow_of (p+64))) (wz (shadow_of (p+96)))
    (wz (shadow_of (p+100))) (wz (p+24)) fd path (wz (ptr+1)) (wz (p+64)) (wz 4)
    (wz SHB) (wz 2048) (wz GzipModeTableA.jt_base) (wz (shadow_of (p+24))) (wz 9) (wz 77) char scratch.

Definition state_fields g j0 j28 j48 j68 j104 j124 j136 :=
  GzipOpenInitializeA.fields j0 j28 j48 j68 j104 j124 j136 (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g).
Definition constant_slot (m : mem) (sp : Z) := True.

Local Lemma delta_outside c lo hi :
  0<=c<256 -> (0<=lo<=hi /\ hi<256) -> ~lo<=c<=hi -> hi-lo < (c-lo) mod 2^64.
Proof.
  intros byte bounds outside. destruct (Z_lt_ge_dec c lo).
  - rewrite <- (Z.mod_add (c-lo) 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

Section Step.
Context {rc : runConstT} (R : footprint) (Q : machine_state -> Prop).
Variables sp p ptr : Z.
Variables gp tp fd path : word.
Variables (F : bvmap 5 word) (fc : bv 32).
Local Abbreviation ev m off g a1 scratch char :=
  (evtF psegsAS R Q (MS (regs sp gp tp p ptr fd path g a1 scratch char) F (wz (AddrAS.f_gz_open+off))
    fc None m (seg_rom psegsAS))).

Lemma handle m g c j0 j28 j48 j68 j104 j124 j136 a1 scratch :
  0<c<256 -> 0<p -> p+248<=sp -> sp+176<=2^47 -> gz_blkA m p -> gz_fpA R p ->
  rng R sp 176 -> rng R GzipModeTableA.jt_base 312 -> mem_inv psegsAS m -> constant_slot m sp ->
  rw_cells psegsAS m p (state_fields g j0 j28 j48 j68 j104 j124 j136) ->
  (forall g' m' a1' scratch' char',
    GzOpenWalkU.scan1 c g=Some g' -> rw_cells psegsAS m' p (state_fields g' j0 j28 j48 j68 j104 j124 j136) ->
    munch [(p,p+248)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    ev m' 0x1e4 g' a1' scratch' char') ->
  (forall a1' scratch' char', GzOpenWalkU.scan1 c g=None -> ev m 0x648 g a1' scratch' char') ->
  ev m 0x1c8 g a1 scratch (wz c).
Proof.
  intros byte positive below top (aligned & zero & legal) (data & shadow) stack table inv slot fields continue reject.
  pose proof (munch_refl [(p,p+248)] m) as writes. pose proof (wmono_refl psegsAS m) as mono.
  assert (shaccess : forall i, 0<=i<248 -> rng R (shadow_of (p+i)) 1).
  { intros i hit. rewrite nshz_248 in shadow by lia. eapply rng_sub; [exact shadow| |].
    all: unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;cbn;Z.div_mod_to_equations;lia. }
  assert (shread : forall i, 0<=i<248 ->
    ov_read_bytes psegsAS m (wa (shadow_of (p+i))) 1=Some [Z_to_bv 8 0]).
  { intros i hit. eapply GzipOpenInitializeA.shadow_byte; [lia|assumption|assumption|assumption]. }
  unfold regs in *. unfold state_fields,GzipOpenInitializeA.fields in fields,continue. unfold shadow_of in *.
  zstep. zstep. rewrite (GzOpenWalkU.bv_ltu_lit 9 (c + -48) ltac:(lia)).
  destruct ((48<=?c) && (c<=?57)) eqn:digit.
  - assert (range : 48<=c<=57) by (apply andb_true_iff in digit as [l r];apply Z.leb_le in l,r;lia).
    rewrite Z.mod_small by lia. rewrite (proj2 (Z.ltb_ge 9 (c + -48)) ltac:(lia)).
    pose proof (shread 96 ltac:(lia)) as read. pose proof (shaccess 96 ltac:(lia)) as access. zstep. zstep. if_false.
    zstep. replace (Z.land c 255) with c by (change 255 with (Z.ones 8);rewrite Z.land_ones by lia;rewrite Z.mod_small by lia;reflexivity).
    zstep. zstep. eapply continue with (g':=mkMode (gm_mode g) (c-48) (gm_strategy g) (gm_direct g)
      (gm_excl g) (gm_cloexec g) (gm_nonblock g)); [unfold GzOpenWalkU.scan1;rewrite digit;reflexivity|eassumption|eassumption|eassumption|eassumption].
  - assert (outside_digit : ~48<=c<=57) by (apply andb_false_iff in digit;destruct digit;apply Z.leb_gt in H;lia).
    rewrite (proj2 (Z.ltb_lt _ _) (delta_outside c 48 57 ltac:(lia) ltac:(lia) outside_digit)).
    zstep. zstep. rewrite (GzOpenWalkU.bv_ltu_lit 77 (c + -43) ltac:(lia)).
    destruct (Z_le_dec 43 c) as [lo|lo]; destruct (Z_le_dec c 120) as [hi|hi].
    2-4: rewrite (proj2 (Z.ltb_lt _ _) (delta_outside c 43 120 ltac:(lia) ltac:(lia) ltac:(lia)));
      eapply continue with (g':=g); first [eassumption|unfold GzOpenWalkU.scan1;rewrite digit;
        repeat match goal with |- context [?z =? ?n] => rewrite (proj2 (Z.eqb_neq z n) ltac:(lia)) end;reflexivity].
    rewrite Z.mod_small by lia. rewrite (proj2 (Z.ltb_ge 77 (c + -43)) ltac:(lia)).
    eapply (GzipModeTableA.dispatch R Q); [lia|exact inv|exact table|].
    Local Ltac to_handler n :=
      replace (GzipModeTableA.hoff n) with (ltac:(let h:=eval vm_compute in (GzipModeTableA.hoff n) in exact h)) by reflexivity.
    Local Ltac checked_store shread shaccess sh pre :=
      let rd:= fresh "rd" in let ac:=fresh "ac" in pose proof (shread sh ltac:(lia)) as rd;
      pose proof (shaccess sh ltac:(lia)) as ac; zstep; zstep; replace (negb (bv_eqb (sxb (Z_to_bv 8 0)) (wz 0))) with false by (vm_compute;reflexivity); cbv iota; lazymatch pre with 1 => zstep | 0 => idtac end; zstep; zstep.
    Local Ltac finished continue g n :=
      let res:=eval cbn [GzOpenWalkU.scan1 Z.eqb Z.leb andb Pos.eqb Pos.leb Z.compare Pos.compare Pos.compare_cont] in (GzOpenWalkU.scan1 n g) in
      lazymatch res with Some ?g1 => eapply continue with (g':=g1);
        [reflexivity|eassumption|eassumption|eassumption|eassumption] end.
    destruct (Z.eqb_spec c 43) as [->|n43]. { to_handler 43. apply reject. reflexivity. }
    destruct (Z.eqb_spec c 70) as [->|n70]. { to_handler 70. checked_store shread shaccess 100 0. finished continue g 70. }
    destruct (Z.eqb_spec c 71) as [->|n71]. { to_handler 71. checked_store shread shaccess 64 0. finished continue g 71. }
    destruct (Z.eqb_spec c 78) as [->|n78]. { to_handler 78. zstep. zstep. rewrite GzOpenWalkU.flags_or_N. finished continue g 78. }
    destruct (Z.eqb_spec c 82) as [->|n82]. { to_handler 82. checked_store shread shaccess 100 1. finished continue g 82. }
    destruct (Z.eqb_spec c 84) as [->|n84]. { to_handler 84. checked_store shread shaccess 64 0. finished continue g 84. }
    destruct (Z.eqb_spec c 97) as [->|n97]. { to_handler 97. checked_store shread shaccess 24 0. finished continue g 97. }
    destruct (Z.eqb_spec c 101) as [->|n101]. { to_handler 101. do 3 zstep. rewrite GzOpenWalkU.flags_or_e. finished continue g 101. }
    destruct (Z.eqb_spec c 102) as [->|n102]. { to_handler 102. checked_store shread shaccess 100 0. finished continue g 102. }
    destruct (Z.eqb_spec c 104) as [->|n104]. { to_handler 104. checked_store shread shaccess 100 1. finished continue g 104. }
    destruct (Z.eqb_spec c 114) as [->|n114]. { to_handler 114. checked_store shread shaccess 24 0. finished continue g 114. }
    destruct (Z.eqb_spec c 119) as [->|n119]. { to_handler 119. checked_store shread shaccess 24 0. finished continue g 119. }
    destruct (Z.eqb_spec c 120) as [->|n120]. { to_handler 120. zstep. zstep. finished continue g 120. }
    replace (GzipModeTableA.hoff c) with 0x1e4 by (unfold GzipModeTableA.hoff;repeat match goal with |- context [?z =? ?n] =>
      rewrite (proj2 (Z.eqb_neq z n) ltac:(assumption)) end;reflexivity).
    eapply continue with (g':=g); first [eassumption|unfold GzOpenWalkU.scan1;rewrite digit;
      repeat match goal with |- context [?z =? ?n] => rewrite (proj2 (Z.eqb_neq z n) ltac:(assumption)) end;reflexivity].
Qed.
End Step.
