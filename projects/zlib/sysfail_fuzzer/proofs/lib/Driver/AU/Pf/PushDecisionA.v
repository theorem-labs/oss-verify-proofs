(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushResultTableA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Pf Require AU_A20_walk1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require A_ncntWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Table:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushResultTableA.
Section Decision.
Context (F:actxA) (FB:Z) (m:mem) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Let sp:=ac_s1 F.
Definition start index := MS (arm_regsSAU F FB s5 ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 (wz SHB) index t3 t4 t5 t6)
 fr (wz (addr! (AddrAUS.f_dsl_step+0x20a0))) fc None m (seg_rom psegsAUS).
Definition exit index answer b0 b1 b2 := MS (arm_regsSAU F FB (wz answer) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 b0 b1 b2 a3 a4 a5 a6 a7 s6 s7 s8 s9 (wz SHB) index t3 t4 t5 t6)
 fr (wz SAU_DEPI) fc None m (seg_rom psegsAUS).
Theorem indexed R Q fl : (fl<7)%N -> Table.argument R m fl ->
 (forall b0 b1 b2,evtFA psegsAUS R Q (exit (wz (Z.of_N fl)) (Table.value fl) b0 b1 b2)) ->
 evtFA psegsAUS R Q (start (wz (Z.of_N fl))).
Proof.
 intros bound (constant & elem_range & sh_range & k & byte & allowed) next.
 set (elem:=Table.element fl) in *. set (shade:=shadow_of elem) in *.
 assert (positive:0<=elem /\ elem+4<2^47) by (unfold elem,Table.element,Table.table;lia).
 assert (read:ov_read_bytes psegsAUS m (wa shade) 1=Some [Z_to_bv 8 k]) by (rewrite ov_rdn,rdn_unfold,byte;reflexivity).
 assert (small:0<=Table.value fl<=1) by (unfold Table.value;destruct (_ <? _)%N;lia).
 unfold start,exit,arm_regsSAU,SAU_DEPI in *. do 4 zstep.
 replace (Z.shiftl (Z.of_N fl) 2) with (4*Z.of_N fl) by (rewrite Z.shiftl_mul_pow2 by lia;lia).
 change 148960 with Table.table. replace (4*Z.of_N fl+Table.table) with elem by (unfold elem,Table.element;lia). fold elem.
 do 2 zstep. change 18446744073709551615 with (Z.ones 64). rewrite ?Z.land_ones by lia;rewrite ?(Z.mod_small elem (2^64)) by lia.
 change (Z.shiftr elem 3+SHB) with shade.
 do 2 zstep. destruct allowed as [zero|[[lo hi] room]];
 [subst k;AU_A20_walk1.brF_t0 cond
 |rewrite ?(AU_A20_walk1.sxb_small k) by lia;brF_f cond;do 4 zstep;fold elem;change 18446744073709551615 with (Z.ones 64);rewrite ?Z.land_ones by lia;rewrite ?(Z.mod_small elem (2^64)) by lia;
  rewrite ?(AU_A20_walk1.lts_land7p3_20 elem k) by lia;cbn [negb];zstep].
 all: change (Table.table+4*Z.of_N fl) with elem.
 all: do 2 zstep;rewrite ?(A_ncntWA.ncA_sx32 (Table.value fl)) by lia;apply next.
Qed.
End Decision.
