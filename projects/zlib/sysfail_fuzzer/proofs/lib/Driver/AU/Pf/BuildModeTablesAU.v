(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Step Arr ZBridge Image PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
Import ListNotations.
Local Open Scope Z_scope.
Module Globals := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.
Local Abbreviation address extra := (if extra then AddrAUS.d_build_mode__extra else AddrAUS.d_build_mode__base).
Local Abbreviation entries extra := (if extra then ZArmsD.GZ_EXTRA else ZArmsD.GZ_BASE).
Local Abbreviation capacity extra := (if extra then 22 else 5).
Local Abbreviation segs := psegsAUS.
Local Abbreviation wz := (Z_to_bv 64).

Lemma bytes (extra:bool) : ro_bytes segs (address extra) (map (Z_to_bv 8) (entries extra)).
Proof. destruct extra;apply ro_bytes_b_sound;vm_compute;reflexivity. Qed.

Lemma lookup {rc:runConstT} F R m (extra:bool) j :
  0<=j<(if extra then 21 else 5) -> fpA F R -> glob_shzSAU m -> mem_inv segs m ->
  let x:=address extra+j in let c:=Prelim.znth (entries extra) j in
  0<=x<2^47 /\ 0<=c<256 /\ rng R x 1 /\ rng R (shadow_of x) 1 /\
  ov_read_bytes segs m (wz x) 1=Some [Z_to_bv 8 c] /\
  exists k,ov_read_bytes segs m (wz (shadow_of x)) 1=Some [Z_to_bv 8 k] /\ addr_ok x k.
Proof.
  intros ix (_ & _ & image & shade & _) (all & _) inv x c.
  pose proof (bytes extra) as ro. pose proof (ro_bytes_at segs m (address extra) (map (Z_to_bv 8) (entries extra)) inv) as B.
  assert (lo:0<=address extra) by (destruct extra;vm_compute;congruence).
  assert (cap:address extra+Z.of_nat (length (map (Z_to_bv 8) (entries extra)))<=2^64) by (destruct extra;vm_compute;congruence).
  specialize (B lo cap ro).
  assert (at_j:nth_error (map (Z_to_bv 8) (entries extra)) (Z.to_nat j)=Some (Z_to_bv 8 c)).
  { destruct extra;[apply build_mode_siteSU_proof.extra_nth|apply build_mode_siteSU_proof.base_nth];exact ix. }
  pose proof (u8ro_read segs m _ _ j _ (wa x) B at_j ltac:(lia) eq_refl) as read.
  assert (member:In (address extra,capacity extra) Globals.ASAN_GLOBALS_A) by (destruct extra;Globals.row_in).
  assert (ordinary:~Globals.relro_globA (address extra)) by (unfold Globals.relro_globA;destruct extra;cbn;lia).
  pose proof (proj1 (Globals.glob_okA m _ _ all member ordinary)) as table.
  assert (inside:AddrAUS.img_lo<=x<AddrAUS.img_hi /\ address extra<=x<address extra+capacity extra /\ address extra+capacity extra<=2^47)
    by (unfold x;destruct extra;cbn in *;lia).
  assert (valid:0<=c<256) by (unfold c;destruct extra;[pose proof (build_mode_siteSU_proof.extra_range j ix);lia|exact (build_mode_siteSU_proof.base_range j ix)]).
  split;[lia|]. split;[exact valid|]. split;[eapply rng_sub;[exact image|lia|lia]|].
  split.
  - eapply rng_sub;[exact shade| |];rewrite !shadow_of_div;unfold x;destruct extra;cbn in ix;Z.div_mod_to_equations;lia.
  - split;[exact read|]. destruct (shz_read segs m (address extra) (capacity extra) x lo ltac:(destruct extra;cbn;lia) ltac:(lia) table ltac:(lia))
      as (k & sh & ok). exists k;split;[rewrite ov_rdn,rdn_unfold,sh;reflexivity|exact ok].
Qed.
