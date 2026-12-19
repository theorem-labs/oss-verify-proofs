(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_irep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 10 of its 220 lines of code are new or changed and 9 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg ZIface InflateState RefInflateSafeTY ZApiInst ZTaintI.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_irep () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState=is_window_blkI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5ZProg3blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Arr5u8arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Image5psegsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P6Z_irep5il_AwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Z_dview3av8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9is_windowK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic4True00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Z_dview8agree_onC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Z_dview;u8arr_agreeC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init9Datatypes6lengthI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Z_dview:av8_lengthK47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P6Z_irep4iwinI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3ivlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5wmonoC47Corelib4Init5Logic3notI47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame=disjoint_fromK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Arr;u8arr_boundI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3powC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P6Z_drepAagree_on_of_munchC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses9and_morphI47Corelib7Numbers7BinNums1Z00C46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega;ZifyClasses;rew_iff_revK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07I47Corelib4Init5Logic5False00C47Corelib4Init5Logic9False_ind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).




Definition Z_LENFIX : Z := 0x1267e.        
Definition Z_DISTFIX : Z := 0x12e7e.       
Definition Z_ORDER : Z := 0x1255c.         

Notation ZI_SIZE := 7176 (only parsing).
Notation ZI_WIN := 32768 (only parsing).


Definition Z_IMSGS : list Z :=
  [0x104f9; 0x1059c; 0x10491; 0x103dc; 0x10607; 0x10463; 0x10323; 0x1041a; 0x1061b; 0x102c7; 0x10510; 0x1038f; 0x10569;
   0x104dd; 0x1035e; 0x102e1; 0x105b7; 0x104a5;
     0x104dd; 0x1035e; 0x102e1].   
Definition imsg_ptr (k : Z) : Z := if k <? 10 then msg_ptr k else nth (Z.to_nat (k - 10)) Z_IMSGS 0.




Record ilay : Type := mkIL {
  il_S : Z;      
  il_As : Z;     
  il_Aw : Z;     
  il_NI : Z;     
  il_NO : Z      
}.


Definition cp_addr (L : ilay) (p : codeptr) : Z :=
  match p with CDyn ofs => il_As L + 1384 + 4 * ofs | CLenfix => Z_LENFIX | CDistfix => Z_DISTFIX end.

Definition win_addr (L : ilay) (wb : option ZProg.blk) : Z :=
  match wb with Some _ => il_Aw L | None => 0 end.


Definition ilay_ok (L : ilay) (s : inflate_state) : Prop :=
  blk_ok (il_As L) ZI_SIZE
  /\ (is_window_blk s <> None -> blk_ok (il_Aw L) ZI_WIN /\ apart (il_As L) ZI_SIZE (il_Aw L) ZI_WIN).



Section Groups.
Variables (m : mem) (L : ilay) (s : inflate_state).


Definition isA_cells : list cell :=
  [C8 (wz (il_S L));
   C4 (wz (is_mode s)); C4 (wz (is_last s)); C4 (wz (is_wrap s)); C4 (wz 5);
   C4 (wz (is_havedict s)); C4 (wz (is_flags s)); C4 (wz (is_dmax s)); C4 (wz 0);
   C8 (wz (is_check s)); C8 (wz (is_total s)); C8 (wz (is_head s));
   C4 (wz 15); C4 (wz (is_wbits s)); C4 (wz (is_wsize s)); C4 (wz (is_whave s)); C4 (wz (is_wnext s)); C4 (wz 0);
   C8 (wz (win_addr L (is_window_blk s)));
   C8 (wz (is_hold s)); C4 (wz (is_bits s)); C4 (wz (is_length s)); C4 (wz (is_offset s)); C4 (wz (is_extra s));
   C8 (wz (cp_addr L (is_lencode s))); C8 (wz (cp_addr L (is_distcode s)));
   C4 (wz (is_lenbits s)); C4 (wz (is_distbits s)); C4 (wz (is_ncode s)); C4 (wz (is_nlen s)); C4 (wz (is_ndist s)); C4 (wz (is_have s));
   C8 (wz (il_As L + 1384 + 4 * is_next s))].
Definition isA : Prop := rw_cells psegs m (il_As L) isA_cells.

Definition isT_cells (pad : list byte) : list cell :=
  [C4 (wz (is_sane s)); C4 (wz (is_back s)); C4 (wz (is_was s)); CB 4 pad].
Definition isT : Prop := exists pad, rw_cells psegs m (il_As L + 7160) (isT_cells pad).

Definition ilens : Prop := u16arr psegs m (il_As L + 168) (av16 (is_lens s) 320).
Definition iwork : Prop := u16arr psegs m (il_As L + 808) (av16 (is_work s) 288).
Definition icodes : Prop := u32arr psegs m (il_As L + 1384) (av32 (is_codes s) 1444).
Definition iwin : Prop :=
  match is_window_blk s with Some _ => u8arr psegs m (il_Aw L) (av8 (is_window s) ZI_WIN) | None => True end.
End Groups.


Definition iarrs (s : inflate_state) : Prop :=
  arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444
  /\ (is_window_blk s <> None -> arr_len (is_window s) = ZI_WIN).

Record IST (m : mem) (L : ilay) (s : inflate_state) : Prop := mkIST {
  ist_A : isA m L s;
  ist_T : isT m L s;
  ist_lens : ilens m L s;
  ist_work : iwork m L s;
  ist_codes : icodes m L s;
  ist_win : iwin m L s;
  ist_arrs : iarrs s;
  ist_lay : ilay_ok L s
}.





Definition izs_priv_cells (L : ilay) (msg adler : Z) (dt : word) (p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (imsg_ptr msg)); C8 (wz (il_As L)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
   C4 dt; CB 4 p3; C8 (wz adler); C8 resv].


Definition izs_call_cells (L : ilay) (c : icall) (p1 p2 : list byte) (dt : word) (p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (il_NI L + ic_next_in c)); C4 (wz (ic_avail_in c)); CB 4 p1; C8 (wz (ic_total_in c));
   C8 (wz (il_NO L + ic_next_out c)); C4 (wz (ic_avail_out c)); CB 4 p2; C8 (wz (ic_total_out c))]
  ++ izs_priv_cells L (ic_msg c) (ic_adler c) dt p3 resv.
Definition izs (m : mem) (L : ilay) (c : icall) : Prop :=
  exists p1 p2 dt p3 resv, rw_cells psegs m (il_S L) (izs_call_cells L c p1 p2 dt p3 resv).


Definition izq (m : mem) (L : ilay) (z : zstrm) : Prop :=
  exists dt p3 resv, rw_cells psegs m (il_S L + 48) (izs_priv_cells L (zs_msg z) (zs_adler z) dt p3 resv).

Definition IREP (m : mem) (L : ilay) (s : inflate_state) (c : icall) : Prop := izs m L c /\ IST m L s.
Definition IREPq (m : mem) (L : ilay) (s : inflate_state) (z : zstrm) : Prop := izq m L z /\ IST m L s.



Definition PATIq (s : inflate_state) : Prop :=
  is_wrap s = 5 /\ is_wbits s = 15 /\ is_head s = 0
  /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD)))
  /\ ~ (FLAGS <= is_mode s <= HCRC)
  
  /\ (is_last s = 0 \/ is_last s = 1) /\ (is_havedict s = 0 \/ is_havedict s = 1)
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256).



Section Frame.
Variables (m m' : mem) (L : ilay) (s : inflate_state).

Lemma isA_agree : isA m L s -> agree_on (il_As L) (il_As L + 168) m m' -> isA m' L s.
Proof. intros H AG. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma isT_agree : isT m L s -> agree_on (il_As L + 7160) (il_As L + 7160 + 16) m m' -> isT m' L s.
Proof. intros (pad & H) AG. exists pad. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma ilens_agree : ilens m L s -> agree_on (il_As L + 168) (il_As L + 168 + 640) m m' -> ilens m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite av16_length. exact AG. Qed.
Lemma iwork_agree : iwork m L s -> agree_on (il_As L + 808) (il_As L + 808 + 576) m m' -> iwork m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite av16_length. exact AG. Qed.
Lemma icodes_agree : icodes m L s -> agree_on (il_As L + 1384) (il_As L + 1384 + 5776) m m' -> icodes m' L s.
Proof. intros H AG. apply (u32arr_agree m); [exact H|]. rewrite av32_length. exact AG. Qed.
Lemma iwin_agree : iwin m L s -> agree_on (il_Aw L) (il_Aw L + ZI_WIN) m m' -> iwin m' L s.
Proof.
  ltac2:(KReplay.run1 (kr_t_Z_irep ()) [] "p%1p'2g0000p,1sO1g001RS10g0024S11O1Q10Q11Q10Q11p-0f0g003ES12g004XS13p,1mg005mS14p,1LO1g007Ag008TS15p,1sO1g00:2g00:PS16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16g00;5O1O1O1S17O1O1O1O1O1O1O1O1O1O1O1O1O1S18O2S19O4S1:g00;ZS1;i201xi211bn10112000021012100g00<6S1<Q14p,1LO1g00=NS1=Q14p,1LO1Q18O2p,1mp,2m'O4S1>Q10Q11p-0f2Q12Q13p,2m'Q14p,1LO1Q19O4Q1;n10112000021012100pB1000pB1000f0Q11Q1:Q1>g00=kp,1mp,2m'Q14p,1LO1Q19f1g00?Fg00?dS1?g00@CQ18O1Q1?Q1<Q14p,1LO1Q1=Q14p,1LO1g00@cf0O1O2p,1mp,2m'O4i221npB0122f0g00ACg00Acg00BFQ17O1O1Q19O2g00BdQ15p,1sO1Q18O2O6O6i232AGpB0123i241HpB0124pB0121f0O1Q1;Q1>g00D>pB0000pB0000i251on10112501021112100pB2125g00DZS1@p,1mp,1Lp,1sO3Q1>Q1@p,2m'p,1Lp,1sO3pB1000pB1000eo").
Qed.

Lemma isA_munch : forall W, isA m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (il_As L) 168 -> isA m' L s.
Proof.
  intros W H MU WM D. apply isA_agree; [exact H|]. pose proof (rw_cells_bound psegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.
Lemma isT_munch : forall W, isT m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (il_As L + 7160) 16 -> isT m' L s.
Proof.
  intros W H MU WM D. apply isT_agree; [exact H|]. destruct H as (pad & H). pose proof (rw_cells_bound psegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.
Lemma ilens_munch : forall W, ilens m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (il_As L + 168) 640 -> ilens m' L s.
Proof.
  intros W H MU WM D. apply ilens_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite av16_length in B.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.
Lemma iwork_munch : forall W, iwork m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (il_As L + 808) 576 -> iwork m' L s.
Proof.
  intros W H MU WM D. apply iwork_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite av16_length in B.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.
Lemma icodes_munch : forall W, icodes m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (il_As L + 1384) 5776 -> icodes m' L s.
Proof.
  intros W H MU WM D. apply icodes_agree; [exact H|]. pose proof (u32arr_bound psegs m _ _ H) as B. rewrite av32_length in B.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.
Lemma iwin_munch : forall W, iwin m L s -> munch W m m' -> wmono psegs m m' ->
  (is_window_blk s <> None -> disjoint_from W (il_Aw L) ZI_WIN) -> iwin m' L s.
Proof.
  ltac2:(KReplay.run1 (kr_t_Z_irep ()) [] "p%1p%2p'2g00EmS10g00FMO1g00DZS11p,1mp,1Lp,1sO3g00G`f1p,1mp,2m'O3g00I5g004XS12p,1mp,2m'O3g00JJS13g00JcS14g001RS15g0024S16O1g0000S17p,1sO1g00K=S18Q16O1O3S19O1g00K_S1:f4g005mS1;p,1LO1g00:2S1<g00:PS1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=g00;5S1>O1O1O1S1?O1O1O1S1@O1O1O1O1O1O1O1O1O1O1S1AO3pB1000Q17p,1sO1Q15Q16O1g00M<S1BQ15Q16O1f0O2Q14Q15Q16O1Q17p,1sO1f0O3S1CQ15Q16Q1CQ15Q16p-0f1g003ES1DQ12p,1mQ1;p,1LO1g007Ag008TS1Ep,1sO1Q1AO2S1FO4S1Gg00;ZS1Hi201xi211bn10112000021012100Q13Q14Q15Q16O1f2Q18Q16O1O3O1Q1:f:Q1;p,1LO1Q1AO3pB1000Q15Q16p-0f3Q1DQ12p,2m'Q1;p,1LO1Q1FO4Q1Hn10112000021012100i221DpB1122i231HpB1123i241EpB1124f1Q16Q14Q15Q16O1Q17p,1sO1g00MVS1IQ16f0O2O3Q1GQ13Q14Q15Q16O1Q1IQ16f2O2Q18Q16O1O3O1Q1:f;Q1;p,1LO1Q1AO3pB1000g00=kp,1mp,2m'Q1;p,1LO1Q1Ff1g00N8Q12p,1mQ1;p,1LO1Q1Ff1O5g00OQS1Jg00OlS1Kg00PHS1LQ1;p,1LO1O2S1MQ1Kg00=NS1NQ1;p,1LO1g00@cS1Og00ACg00Acg00BFS1PQ1?O1O1Q1FO2S1QO1O2g00PfQ1<Q1=Q1>O1O1S1RQ1<Q1@O1S1SO2S1TO2O2g00?Fg00?dS1Ug00@CS1VQ1AO1S1WQ1Ug00<6Q1;p,1LO1Q1NQ1;p,1LO1Q1Of0O1O2S1Xp,1mp,2m'O4i251npB0125g00QCS1YQ1UQ1QQ1UQ1JQ1MQ1KQ1XQ1TO2O2pB0125f0Q1Wg00BdQ1Ep,1sO1Q1AO2S1ZO6Q1JQ1MQ1KQ1NQ1;p,1LO1Q1OQ1WO1S1[O2S1\Q1TO2S1]O2S1^g00Q_f=p,1mp,2m'Q1;p,1LO1Q1[f;f:g00S?Q1^Q1JQ1MQ1KQ1NQ1;p,1LO1g00SfS1_Q1LQ1AO2S1`O2S1aQ1TO2S1bO2S1cg00TCQ1MQ1]Q1MQ1KQ1NQ1;p,1LO1g00TlS1df0pB0120Q1dQ1_Q1Lf0O2pB0120S1eQ1AO1S1fO1S1gO2S1hQ1TO2g00UJQ1MQ1MQ1Bp-0Q1MO2Q14p-0Q1MQ1MO3eO3g00V0S1iQ1dQ1dQ1KQ1df0pB0120Q1KQ1dQ1dg00VUQ1Kf1f0O2O1i261ypB0126pB0120S1jQ1\Q1hg00W3S1kQ1dQ1dQ1dQ1dQ1dQ1dQ1NQ1df0pB0120Q1df0pB0120Q1df0pB0120Q1NQ1dQ1dQ1BQ1dg00WYQ1dQ1dg00X<Q1Nf1f0O2O4O2i271mpB0127pB0125S1lQ1;p,1LO1Q1;p,1LO1Q1BQ1dQ1;p,1LO1O2S1mQ1[Q1gg00X`S1nQ1UQ1dQ1dQ1dQ1OQ1OQ1df0pB0120Q1df0pB0120Q1UQ1BQ1dQ1Of0O1O2pB0120S1oQ1WQ1fQ1nQ1dQ1UQ1dQ1dQ1VQ1df0pB0120Q1OQ1eg00YEQ1AQ1AQ1BQ1dQ1AO2O<S1pO<OBQ1TQ1TQ1BQ1dQ1TO2S1qQ14Q1dQ1TQ1TO3eO<O6f0O4S1rQ1cg00Z2Q1LQ1AO2S1sg00ZTQ1Jg00ZnS1tQ1LQ1AO2Q14Q1dQ1`Q1AO3O2Q1JQ1KQ1AQ1LO2Q14Q1dQ1`Q1LO3O2O2S1uQ1`Q1dg00[JQ1RQ1SO2S1vQ1tQ1LQ1RO2S1wQ1KQ1LQ1SO2Q1tQ1LQ1TO2pB1000S1xpB1000S1yQ1KQ1LQ1RO2S1zQ1Hg00\2Q1RQ1Sf1O3pB0000i282HapB0128S1{Q1zQ1HQ1KQ1LQ1TO2pB1000pB1128S1|f1Q1Bg00\Vg00]<Q1LQ1RO2O2Q1weO1S1}Q1xp-0Q1dg00]]S1~g00^=S20O1Q10Q20O1g00^iS21Q1df1O2g00_GS22Q1dO1g00_eS23g00`IS24Q1dO1g00a4S25g00aSS26Q26g00b3S27g00bSS28Q24Q1dO1Q25Q26Q26Q27g00c7S29Q24Q1dO1Q25Q26Q26Q27g00c[S2:Q1dg00dFS2;Q1dQ1LO2g00diS2<g00ePS2=Q1dQ1>O2S2>O4g00f3S2?O7S2@g00fSS2AQ24Q1dO1Q25Q26Q26Q27f3O6O7Q18Q26O1Q2@O8g00g7Q24Q1dO1Q27O2S2Bg00gYf0f2Q1Bg00hKS2Cg00hkS2DO2Q14Q2Cg00iKf0f2O2Q2DO3dg00j7Q1dQ1Lf1O3O4S2Ei294__ffpB2129i2:8__varmappB212:i2;5__witpB212;i2<4__x1pB012<i2=4__p1pB012=p-0Q1dQ1JQ1KQ1Lf0O2f1O2Q1KQ1Lf1O2pB1000pB112<pB112=f0Q1KQ1NQ1;p,1LO1f4O2Q1TO2Q1;p,1LO1f6O3i2>7__arithpB212>i2?6__sat2pB212?i2@6__sat1pB212@pB212?i2A2z0pB212Ai2B2H0pB212Bi2C2B0pB212Cg00jVQ1]Q1bQ1iQ1dQ1dQ1KQ1df0pB0120Q1KQ1jQ1\Q1aQ1kQ1dQ1dQ1dQ1dQ1dQ1dQ1NQ1df0pB0120Q1df0pB0120Q1df0pB0120Q1NQ1lQ1;p,1LO1Q1;p,1LO1Q1mQ1[Q1`Q1nQ1UQ1dQ1dQ1dQ1OQ1OQ1df0pB0120Q1df0pB0120Q1oQ1WQ1`Q1pO<OBQ1TQ1TQ1qO<Q1rQ1cQ1sQ1uQ1`Q1dQ1vQ1yQ1{Q1|Q1}Q1xp-0Q1dQ1dQ1~Q20O1Q10Q20O1g00kAQ1dQ21Q1df2O2f1g00k_Q1dO1O4Q22Q1dO1Q23Q24Q1dO1Q25Q26Q26Q27Q28Q24Q1dO1Q25Q26Q26Q27Q2AQ24Q1dO1Q25Q26Q26Q27f4O6Q29Q24Q1dO1Q25Q26Q26Q27Q2:Q1dg00l=Q1dQ2>Q2=Q1dQ1=Q1>O1O2O3Q2<g00l`Q1dQ2;Q1dQ1RO2Q1PQ1@O1O3O4Q2?O7S2FO7Q18Q26O1Q2FO8Q2BQ2EpB2129pB212:pB212;pB012<i2D4__x2pB012DpB012=p-0Q1dQ1dQ1Jf2Q1KQ1Nf0f1O2Q1TO2O2Q1KQ1Nf1f2O2Q1TO2pB1000pB112<pB112DpB112=f0Q1Mf4Q1;p,1LO1f6O4pB212>pB212?pB212@pB212?pB212ApB212BpB212CO4f2Q14Q15Q16O1Q1IQ16f5O2Q18Q16O1O3S2GQ1YQ15Q16O1Q1IQ16f6O2Q15Q16O1Q15Q16p-0f0Q1Hg00mCS2Hi2E1on10112E00021000000i2F1epB012Fg00D>S2IQ18Q16O1f0O6Q2Hg00m`Q2Hf0O2i2G2H1pB212GpB012BQ13Q2GO1eO1O:i2H1BpB212HQ1QQ1ZO6pB212HO6pB0122pB0123pB0124pB0121f0O1Q19Q1HQ13Q14Q15Q16O1Q18Q16O1Q18Q16O1O3O1Q1:f9Q1;p,1LO1Q1AO3pB1000Q2IpB0122pB0123pB0124n10112E01021112101f0f5f2O3pB2124pB212EQ11p,2m'p,1Lp,1sO3epB0122i2I2WMpB012Ii2J2MUpB012JpB0123i2K1WpB012Ko").
Qed.

Lemma izs_agree : forall c, izs m L c -> agree_on (il_S L) (il_S L + 112) m m' -> izs m' L c.
Proof. intros c (p1 & p2 & dt & p3 & resv & H) AG. exists p1, p2, dt, p3, resv. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma izq_agree : forall z, izq m L z -> agree_on (il_S L + 48) (il_S L + 48 + 64) m m' -> izq m' L z.
Proof. intros z (dt & p3 & resv & H) AG. exists dt, p3, resv. apply (rw_cells_agree m); [exact H| exact AG]. Qed.

Lemma izs_munch : forall W c, izs m L c -> munch W m m' -> wmono psegs m m' -> disjoint_from W (il_S L) 112 -> izs m' L c.
Proof.
  intros W c H MU WM D. apply izs_agree; [exact H|]. destruct H as (p1 & p2 & dt & p3 & resv & H). pose proof (rw_cells_bound psegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.


Definition iag_blocks : Prop :=
  agree_on (il_As L) (il_As L + ZI_SIZE) m m' /\ (is_window_blk s <> None -> agree_on (il_Aw L) (il_Aw L + ZI_WIN) m m').

Lemma IST_agree : IST m L s -> iag_blocks -> IST m' L s.
Proof.
  intros [HA HT Hl Hw Hc Hwin Harr Hlay] (A0 & A1).
  assert (G : forall lo hi, il_As L <= lo -> hi <= il_As L + 7176 -> agree_on lo hi m m') by (intros lo hi H1 H2; eapply agree_on_sub; [exact A0| lia| lia]).
  constructor.
  - apply isA_agree; [assumption| apply G; lia].
  - apply isT_agree; [assumption| apply G; lia].
  - apply ilens_agree; [assumption| apply G; lia].
  - apply iwork_agree; [assumption| apply G; lia].
  - apply icodes_agree; [assumption| apply G; lia].
  - unfold iwin in *. destruct (is_window_blk s) eqn:E; [|exact I].
    apply (u8arr_agree m); [exact Hwin|]. rewrite av8_length. apply A1. discriminate.
  - assumption.
  - assumption.
Qed.

Lemma IREPq_agree : forall z, IREPq m L s z -> iag_blocks -> agree_on (il_S L + 48) (il_S L + 112) m m' -> IREPq m' L s z.
Proof.
  intros z [Z D] AB AS. split; [eapply izq_agree; [exact Z|]| apply IST_agree; assumption].
  eapply agree_on_sub; [exact AS| lia| lia].
Qed.
Lemma IREP_agree : forall c, IREP m L s c -> iag_blocks -> agree_on (il_S L) (il_S L + 112) m m' -> IREP m' L s c.
Proof. intros c [Z D] AB AS. split; [eapply izs_agree; eauto| apply IST_agree; assumption]. Qed.
End Frame.


Lemma iag_blocks_munch : forall W m m' L s, ilay_ok L s -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (il_As L) ZI_SIZE -> (is_window_blk s <> None -> disjoint_from W (il_Aw L) ZI_WIN) -> iag_blocks m m' L s.
Proof.
  intros W m m' L s [(s1 & _ & s2 & _) HW] MU WM D0 D1. split.
  - apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D0].
  - intros NE. destruct (HW NE) as [(w1 & _ & w2 & _) _]. apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact (D1 NE)].
Qed.





Definition iblk_list (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) : list block :=
  match w with Some wp => [(wp, Aw, ZI_WIN)] | None => [] end ++ [(sp_, As, ZI_SIZE)].

Definition zr_i_def (m : mem) (S : Z) (LBz : list block) (x : istream) : Prop :=
  exists (s_a : inflate_state) (L : ilay) (w : option bptr) (sp_ : bptr),
    il_S L = S
    /\ LBz = iblk_list w (il_Aw L) sp_ (il_As L)
    /\ (w = None <-> is_window_blk s_a = None)
    /\ IREPq m L s_a (iz_z x)
    /\ IREL s_a x
    /\ ATY s_a
    /\ PATIq s_a.

Lemma zr_i_def_frame : forall m m' S LBz x, zr_i_def m S LBz x ->
  (forall a, 0 <= a < 2^64 -> (S + 48 <= a < S + 112 \/ in_block LBz a) ->
     m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) ->
  zr_i_def m' S LBz x.
Proof.
  intros m m' S LBz x (s_a & L & w & sp_ & ES & EL & HW & HR & HI & HRe & HP) AG.
  exists s_a, L, w, sp_. repeat (split; [assumption|]). split; [|repeat (split; [assumption|]); assumption].
  pose proof HR as [HZ HS]. pose proof (ist_lay _ _ _ HS) as [(s1 & _ & s2 & _) HLW].
  apply (IREPq_agree m); [exact HR| |].
  - split.
    + intros a Ha. apply AG; [lia|]. right. subst LBz. exists (sp_, il_As L, 7176). split.
      * unfold iblk_list. apply in_or_app. right. left. reflexivity.
      * unfold blk_addr, blk_size. cbn [fst snd]. lia.
    + intros NE. destruct (HLW NE) as [(w1 & _ & w2 & _) _]. destruct w as [wp|]; [|exfalso; apply NE; apply HW; reflexivity].
      intros a Ha. apply AG; [lia|]. right. subst LBz. exists (wp, il_Aw L, 32768). split.
      * unfold iblk_list. apply in_or_app. left. left. reflexivity.
      * unfold blk_addr, blk_size. cbn [fst snd]. lia.
  - destruct HZ as (dt & p3 & resv & HZ). pose proof (rw_cells_bound psegs m _ _ HZ) as B.
    match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
    intros a Ha. apply AG; [lia|]. left. lia.
Qed.

Lemma zr_i_def_stream : forall m S LBz x, zr_i_def m S LBz x -> exists j : list byte, rw_cells psegs m (S + 48) [CB 64 j].
Proof.
  intros m S LBz x (s_a & L & w & sp_ & ES & _ & _ & [(dt & p3 & resv & HZ) _] & _). subst S.
  destruct (rw_cells_forget psegs m _ _ HZ) as (j & Hj). exists j. exact Hj.
Qed.
