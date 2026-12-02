(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PushDecisionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Pf Require AU_A10_walkE AU_A10_walkS10c.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module D:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushDecisionA.
Definition result code:Z:=if ((code=?0)||(code=?1))%bool then 0 else 1.
Definition index code:=wz (bv_swrap 32 (code mod 18446744073709551616+5)).
Lemma beyond_range x : -2^32<=x<0 \/ 6<x<2^32 -> bv_ltu (wz 6) (wz x)=true.
Proof.
 intros [neg|pos];unfold bv_ltu;apply Z.ltb_lt;rewrite (MState.unsigned_lit 6) by lia.
 - rewrite MState.unsigned_lit_wrap. replace (x mod 2^64) with (x+2^64) by (apply Z.mod_unique with (-1);lia). lia.
 - rewrite MState.unsigned_lit by lia;lia.
Qed.
Section Result.
Context (F:actxA) (FB:Z) (m:mem) (code:Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Definition start:=MS (arm_regsSA F FB s5 ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz 6) a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 (index code) (wz SHB) t3 t4 t5 t6)
 fr (wz (addr! (AddrAS.f_dsl_step+0x4d34))) fc None m (seg_rom psegsAS).
Definition done ix b0 b1 b2:=MS (arm_regsSA F FB (wz (result code)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 b0 b1 b2 a3 a4 a5 a6 a7 s6 s7 s8 s9 ix (wz SHB) t3 t4 t5 t6)
 fr (wz SA_DEPI) fc None m (seg_rom psegsAS).
Theorem run R Q : -2^31<=code<2^31 -> (forall fl,(fl<7)%N -> D.Table.argument R m fl) ->
 (forall ix b0 b1 b2,evtFA psegsAS R Q (done ix b0 b1 b2)) -> evtFA psegsAS R Q start.
Proof.
 intros signed tables next. unfold start,done,arm_regsSA,SA_DEPI,index in *.
 destruct (Z_lt_ge_dec code (-5)) as [below|low].
 2:destruct (Z_le_gt_dec code 1) as [inside|high].
 2:{ rewrite AU_A10_walkS10c.au10_addw5 by lia. zstep. brF_f valid.
    set (fl:=Z.to_N (code+5)). assert (word:Z.of_N fl=code+5) by (unfold fl;rewrite Z2N.id by lia;reflexivity).
    assert (small:(fl<7)%N) by lia.
    assert (value:D.Table.value fl=result code).
    { unfold D.Table.value,result. destruct (N.ltb_spec fl 5);destruct (Z.eqb_spec code 0), (Z.eqb_spec code 1);cbn;lia. }
    rewrite <-word. eapply (D.indexed F FB m ra t0 t1 t2 (wz 6) a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 t3 t4 t5 t6 fr fc R Q fl);[exact small|now apply tables|].
    intros b0 b1 b2. unfold D.exit,arm_regsSA,SA_DEPI;rewrite value;apply next. }
 all: assert (one:result code=1) by (unfold result;destruct (Z.eqb_spec code 0),(Z.eqb_spec code 1);cbn;lia).
 all: rewrite one in next.
 all: destruct (Z_lt_ge_dec code (2^31-5));[rewrite AU_A10_walkS10c.au10_addw5 by lia|rewrite AU_A10_walkE.au10_addw5w by lia].
 all: try lia. all: zstep.
 all: rewrite beyond_range by lia;cbn [negb];do 2 zstep;apply next.
Qed.
End Result.
