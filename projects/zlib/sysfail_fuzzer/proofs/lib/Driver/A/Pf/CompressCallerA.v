(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg AddrAS ShadowA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A02_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require compressBound_siteSA_proof.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segments := psegsAS.
#[local] Abbreviation address := AddrAS.f_dsl_step.
Definition returned_default := (addr! (address + 0x42e4)).
Definition returned_level := (addr! (address + 0x40fc)).
Definition returned_note := (addr! (address + 0x4304)).
Definition returned_report := (addr! (address + 0x432c)).
Definition returned_keep := (addr! (address + 0x4340)).
Definition error_note := (addr! (address + 0x4344)).
Definition result_test := (addr! (address + 0x435c)).
Definition output_base := (addr! (AddrAS.d_sc_out + (940))).

Section Caller.
Context {rc : runConstT}.
Variable RNG : footprint.
Variable Q : machine_state -> Prop.
Variable m : word -> option byte.
Variable FR : bvmap 5 word.
Variable fc : bv 32.
Variables sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 n s10 s11 t3 t4 t5 t6 : word.
Variable dlc : Z.
#[local] Abbreviation vm_register := s4.

Local Definition at_pc (pc : Z) (ra a0 a1 a2 a3 a4 status level : word) :=
  MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
          s2 s3 s4 (wz dlc) n status level (wz output_base) s10 s11 t3 t4 t5 t6)
     FR (wz pc) fc None m (seg_rom segments).

Local Ltac normalize_level b byte_range :=
  lazymatch goal with
  | |- context [wz (Z.land ?e 255 + -1)] =>
    let fe := eval pattern b in (Z.land e 255 + -1) in
    lazymatch fe with ?f _ =>
      let same := fresh "same" in
      pose proof (zforallb_spec 256 0 (fun x => Z.eqb (f x) (x mod 11 - 1))
        ltac:(vm_compute; reflexivity) b byte_range) as same;
      cbv beta in same; apply Z.eqb_eq in same; rewrite same
    end
  end.

 
Lemma bound_capacity ra a1 a2 a3 a4 level bound :
  0 <= bound < 2^64 ->
  evtF segments RNG Q (at_pc (addr! (address + 0x4010)) ra (wz 16384) a1 a2 a3 a4
    (wz (Z.min bound 16384)) level) ->
  evtF segments RNG Q (at_pc (addr! (address + 0x1698)) ra (wz 1) a1 a2 a3 a4 (wz bound) level).
Proof.
  intros range next. unfold at_pc in *. zstep. try (brF_t nonzero). do 2 zstep.
  rewrite (SA_A02_walk.bv_ltu_lit2A bound 16384) by lia.
  destruct (Z.ltb_spec bound 16384) as [small|large]; cbn [negb].
  - rewrite Z.min_l in next by lia. zstep. exact next.
  - rewrite Z.min_r in next by lia. do 2 zstep. exact next.
Qed.

Lemma read_capacity ra a1 a2 a3 a4 bound level :
  evtF segments RNG Q (at_pc AddrAS.f_dsl_u16 (wz (addr! (address + 0x3fe4)))
    vm_register a1 a2 a3 a4 bound level) ->
  evtF segments RNG Q (at_pc (addr! (address + 0x1698)) ra (wz 0) a1 a2 a3 a4 bound level).
Proof. intro next. unfold at_pc in *. zstep. try (brF_f zero). do 3 zstep. exact next. Qed.

Lemma capacity_from_u16 u ra a1 a2 a3 a4 status level :
  0 <= u < 65536 ->
  (forall b0 b1 b2, evtF segments RNG Q (at_pc (addr! (address + 0x4010)) ra b0 b1 b2 a3 a4
    (wz (u mod 16385)) level)) ->
  evtF segments RNG Q (at_pc (addr! (address + 0x3fe4)) ra (wz u) a1 a2 a3 a4 status level).
Proof.
  intros within next. unfold at_pc in *. do 11 zstep.
  lazymatch goal with |- context [wz (Z.land ?e 65535)] =>
    let f := eval pattern u in (Z.land e 65535) in
    lazymatch f with ?g _ =>
      let same := fresh in
      pose proof (SA_A02_walk.chkA2_ok g (fun x => x mod 16385) (Z.to_nat 65536) 0
        ltac:(vm_compute; reflexivity) u ltac:(rewrite Z2Nat.id by lia; lia)) as same;
      rewrite same
    end
  end. apply next.
Qed.

 
Lemma level_from_byte b ra a1 a2 a3 a4 status level :
  0 <= b < 256 ->
  (forall b1 b2, evtF segments RNG Q
    (at_pc AddrAS.f_dsl_flag (wz (addr! (address + 0x40dc))) vm_register b1 b2 a3 a4
      status (wz (b mod 11 - 1)))) ->
  evtF segments RNG Q (at_pc (addr! (address + 0x4098)) ra (wz b) a1 a2 a3 a4 status level).
Proof.
  intros byte next. unfold at_pc in *. do 16 zstep. normalize_level b byte. apply next.
Qed.

Lemma default_level ra a0 a1 a2 a3 a4 status level :
  evtF segments RNG Q (at_pc AddrAS.f_dsl_flag (wz (addr! (address + 0x40dc)))
    vm_register a1 a2 a3 a4 status (wz (-1))) ->
  evtF segments RNG Q (at_pc (addr! (address + 0x40d0)) ra a0 a1 a2 a3 a4 status level).
Proof. intro next. unfold at_pc in *. do 3 zstep. exact next. Qed.

Lemma from_flag (two : bool) (src dst : Z) ra a1 a2 a3 a4 status level :
  s10 = wz (addr! (AddrAS.d_sc_in + 952)) -> mem_inv segments m ->
  rw_cells segments m AddrAS.d_sc_in [C8 (wz src)] ->
  rw_cells segments m AddrAS.d_sc_out [C8 (wz dst)] ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  evtF segments RNG Q (at_pc (if two then AddrAS.f_compress2 else AddrAS.f_compress)
    (wz (if two then returned_level else returned_default)) (wz dst) (wz dlc) (wz src) n
    (if two then level else a4) status level) ->
  evtF segments RNG Q (at_pc (addr! (address + 0x40dc)) ra (wz (Z.b2z two)) a1 a2 a3 a4 status level).
Proof.
  unfold at_pc, returned_level, returned_default, output_base. intros -> MI src_cell dst_cell image next.
  destruct two; do 3 zstep.
  - brF_f B. do 5 zstep. exact next.
  - brF_t B. do 4 zstep. exact next.
Qed.



Lemma note_after_compress (two : bool) ra ret a1 a2 a3 a4 status level :
  let chosen := if two then level else wz ZIface.Z_DEFAULT_COMPRESSION in
  evtF segments RNG Q (at_pc AddrAS.f_dsl_note (wz returned_note)
    vm_register (wz AddrAS.d___str__39) chosen n a4 ret chosen) ->
  evtF segments RNG Q (at_pc (if two then returned_level else returned_default)
    ra ret a1 a2 a3 a4 status level).
Proof.
  destruct two; cbv zeta; intro next; unfold at_pc, returned_default, returned_level, returned_note in *.
  - do 8 zstep. exact next.
  - do 8 zstep. exact next.
Qed.



Lemma report_or_error (ret len dst : Z) ra a0 a1 a2 a3 a4 level :
  -2^31 <= ret < 2^31 -> 0 <= len < 2^64 -> 0 <= dlc -> dlc + 8 <= 2^64 ->
  mem_inv segments m -> rw_cells segments m dlc [C8 (wz len)] -> rng RNG dlc 8 ->
  rw_cells segments m AddrAS.d_sc_out [C8 (wz dst)] -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  (forall b0 b4, ((ret =? ZIface.Z_OK) && (len <=? Z.of_N DslZlib.SC_OUT))%bool = false ->
    evtF segments RNG Q (at_pc error_note ra b0 a1 a2 a3 b4 (wz ret) level)) ->
  (((ret =? ZIface.Z_OK) && (len <=? Z.of_N DslZlib.SC_OUT))%bool = true ->
    evtF segments RNG Q (at_pc AddrAS.f_dsl_report (wz returned_report)
      vm_register (wz AddrAS.d___str__40) (wz 0) (wz dst) (wz len) (wz ret) level)) ->
  evtF segments RNG Q (at_pc returned_note ra a0 a1 a2 a3 a4 (wz ret) level).
Proof.
  intros R L D0 D1 MI cell access buf image failed reported.
  unfold at_pc, error_note, returned_note, returned_report, output_base in *.
  change ZIface.Z_OK with 0 in *. change (Z.of_N DslZlib.SC_OUT) with 16384 in *.
  zstep. destruct (Z.eq_dec ret 0) as [->|nz].
  - brF_f branch_rc. do 3 zstep.
    destruct (Z_le_gt_dec len 16384) as [fits|too_long].
    + brF_f branch_len. do 6 zstep. apply reported. cbn. apply Z.leb_le; exact fits.
    + brF_t B. apply failed. cbn. apply Z.leb_gt; lia.
  - pose proof (SA_A02_proof.mod64_zero02 ret R) as zero.
    brF_t_by B ltac:(change (Z.land ret (Z.ones 64) = 0) in B;
                     rewrite Z.land_ones in B by lia; exact (nz (zero B))).
    apply failed. rewrite (proj2 (Z.eqb_neq _ _) nz). reflexivity.
Qed.

Lemma keep_after_report len dst ra a0 a1 a2 a3 a4 status level :
  0 <= dlc -> dlc + 8 <= 2^64 -> mem_inv segments m ->
  rw_cells segments m dlc [C8 (wz len)] -> rng RNG dlc 8 ->
  rw_cells segments m AddrAS.d_sc_out [C8 (wz dst)] -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  evtF segments RNG Q (at_pc AddrAS.f_keep (wz returned_keep) vm_register (wz 2) (wz dst) (wz len) a4 status level) ->
  evtF segments RNG Q (at_pc returned_report ra a0 a1 a2 a3 a4 status level).
Proof.
  intros D0 D1 MI size access buf image next.
  unfold at_pc, returned_report, returned_keep, output_base in *. do 5 zstep. exact next.
Qed.

Lemma describe_error len ra a0 a1 a2 a3 a4 status level :
  0 <= dlc -> dlc + 8 <= 2^64 -> mem_inv segments m ->
  rw_cells segments m dlc [C8 (wz len)] -> rng RNG dlc 8 ->
  evtF segments RNG Q (at_pc AddrAS.f_dsl_note (wz result_test) vm_register (wz AddrAS.d___str__41)
    status (wz len) a4 status level) ->
  evtF segments RNG Q (at_pc error_note ra a0 a1 a2 a3 a4 status level).
Proof.
  intros D0 D1 MI size access next. unfold at_pc, error_note, result_test in *. do 6 zstep. exact next.
Qed.


Lemma finish (kept : bool) (ret shadow : Z) old ra a0 a1 a2 a3 a4 level :
  -2^31 <= ret < 2^31 -> s3 = wz shadow -> 0 <= shadow -> shadow + 64 <= 2^64 ->
  mem_inv segments m -> rw_cells segments m (shadow + 40) [C1 old] -> rng RNG (shadow + 40) 1 ->
  (forall m', munch [(shadow + 40, shadow + 41)] m m' ->
     wmono segments m m' -> mem_inv segments m' -> rw_cells segments m' (shadow + 40) [C1 (Z_to_bv 8 (-8))] ->
     evtF segments RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-8)) a1 a2 a3 a4 a5 a6 a7
       s2 s3 s4 (wz (ZArmsD.rc_okZ ret)) n (wz ret) level (wz output_base) s10 s11 t3 t4 t5 t6)
       FR (wz SA_DEPI) fc None m' (seg_rom segments))) ->
  evtF segments RNG Q (at_pc (if kept then returned_keep else result_test) ra a0 a1 a2 a3 a4 (wz ret) level).
Proof.
  unfold at_pc, returned_keep, result_test, SA_DEPI. intros R same S0 S1 MI C RG next. rewrite same in *.
  pose proof (munch_refl [(shadow + 40, shadow + 41)] m) as MU.
  pose proof (wmono_refl segments m) as WM.
  rewrite <- (SA_A02_proof.rc_exit02 ret R) in next.
  replace (wz (-8)) with (wz 18446744073709551608) in next by (apply bv_eq; reflexivity).
  replace (Z_to_bv 8 (-8)) with (Z_to_bv 8 18446744073709551608) in next by (apply bv_eq; reflexivity).
  destruct kept; [zstep|]; zstep; zstep;
    replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity);
    do 2 zstep; replace (Z.land ret 18446744073709551615) with (ret mod 2^64) by
      (symmetry; change (Z.land ret (Z.ones 64) = ret mod 2^64); apply Z.land_ones; lia);
    eapply next; eassumption.
Qed.
End Caller.

Section Entry.
Context {rc : runConstT}.
Variable R : footprint.
Variable FR : bvmap 5 word.
Variable fc : bv 32.
Variables sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s4 s6 s7 s8 s11 t3 t4 t5 t6 : word.
Variables fb sb : Z.
#[local] Abbreviation vm_register := s4.
Local Definition entry_state (m : word -> option byte) pc ra a0 a1 a2 a3 s5 staged bound input_register s9 :=
  MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      (wz fb) (wz sb) s4 s5 staged bound s8 s9 input_register s11 t3 t4 t5 t6)
      FR (wz pc) fc None m (seg_rom segments).
Definition after_stage := (addr! (address + 0x1684)).
Definition after_bound_flag := (addr! (address + 0x1698)).

Section Steps.
Variable Q : machine_state -> Prop.



Lemma stage_from_dispatch m src dst old ra a0 a1 a2 a3 s5 input_register s9 :
  0 <= fb < 2^47 -> 0 <= sb -> sb + 64 <= 2^64 ->
  0 < src < 2^64 -> 0 < dst < 2^64 ->
  mem_inv segments m -> rw_cells segments m (sb + 40) [C1 old] -> rng R (sb + 40) 1 ->
  rw_cells segments m AddrAS.d_sc_in [C8 (wz src)] ->
  rw_cells segments m AddrAS.d_sc_out [C8 (wz dst)] ->
  sb + 41 <= AddrAS.d_sc_in \/ AddrAS.d_sc_out + 8 <= sb + 40 ->
  rng R AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  (forall m', munch [(sb + 40, sb + 41)] m m' -> wmono segments m m' ->
    mem_inv segments m' -> rw_cells segments m' (sb + 40) [C1 (Z_to_bv 8 0)] ->
    evtF segments R Q (entry_state m' AddrAS.f_stage_bytes (wz after_stage)
        vm_register (wz src) (wz (Z.of_N DslZlib.SC_IN)) (wz DslZlib.K_RAW) (wz (fb + 320)) s6 s7
        (wz (addr! (AddrAS.d_sc_in + (952)))) (wz output_base))) ->
  evtF segments R Q (entry_state m (SA_ARM_ENTRY 1) ra a0 a1 a2 a3 s5 s6 s7 input_register s9).
Proof.
  intros FB S0 S1 I O MI old_cell shadow src_cell dst_cell apart image next.
  change (SA_ARM_ENTRY 1) with (addr! (address + 0x1648)).
  unfold entry_state, after_stage, output_base in *.
  pose proof (munch_refl [(sb + 40, sb + 41)] m) as agree.
  pose proof (wmono_refl segments m) as mono. zstep.
  do 4 zstep. brF_t B. do 3 zstep. brF_t B'. do 5 zstep. eapply next; eassumption.
Qed.
 
Lemma stage_return_to_flag m len ra a1 a2 a3 s5 input_register s9 :
  0 <= len <= Z.of_N DslZlib.SC_IN ->
  (forall b1 b2 b3, evtF segments R Q
    (entry_state m AddrAS.f_dsl_flag (wz after_bound_flag) vm_register b1 b2 b3
      s5 (wz len) (wz (Deflate.compressBound_m len)) input_register s9)) ->
  evtF segments R Q (entry_state m after_stage ra (wz len) a1 a2 a3 s5 s6 s7 input_register s9).
Proof.
  intros len_range next. unfold entry_state, after_stage, after_bound_flag in *.
  do 2 zstep. eapply compressBound_siteSA_proof.compressBound_siteSA.
  - change (Z.of_N DslZlib.SC_IN) with 8192 in len_range. lia.
  - intros b1 b2 b3.
    rewrite ret_pc_even by (vm_compute; intuition congruence).
    do 3 zstep. apply next.
Qed.


Lemma store_capacity m dlc old cap ra a0 a1 a2 a3 staged input_register s9 :
  0 <= dlc -> dlc + 8 <= 2^64 -> mem_inv segments m ->
  rw_cells segments m dlc [C8 old] -> rng R dlc 8 ->
  (forall m', munch [(dlc, dlc + 8)] m m' -> wmono segments m m' -> mem_inv segments m' ->
    rw_cells segments m' dlc [C8 cap] ->
    evtF segments R Q (entry_state m' (addr! (address + 0x4014)) ra a0 a1 a2 a3
       (wz dlc) staged cap input_register s9)) ->
  evtF segments R Q (entry_state m (addr! (address + 0x4010)) ra a0 a1 a2 a3
       (wz dlc) staged cap input_register s9).
Proof.
  intros D0 D1 MI size access next. unfold entry_state in *.
  pose proof (munch_refl [(dlc, dlc + 8)] m) as MU.
  pose proof (wmono_refl segments m) as WM.
  do 1 zstep. eapply next; eassumption.
Qed.
End Steps.
End Entry.
