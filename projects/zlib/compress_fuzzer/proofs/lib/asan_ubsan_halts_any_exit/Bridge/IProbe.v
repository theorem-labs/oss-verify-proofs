(* SPDX-License-Identifier: MIT *)
(** * Bridge.IProbe — INTERFACE: non-vacuity of the state relations.

    A relation no real state satisfies would make every pair lemma vacuous.
    These probes compute both models' states at the harness's entry points
    and check the relations with the boolean checkers (whose soundness is
    proved in [IRelDefl] / [IRelInfl]):

    - deflate: S5's state just after [deflate_m] installs the call's stream
      (init by [HarnessCompress.dsC level], then [set_strm]) against RT's
      [defl_new level 8 15 8 0] with the same call installed, for every
      level 0..9 — [dst_rel] holds, with [pre_out = pre_in = []];
    - inflate: S5's [ZApiInst.is0] against RT's [inflateInit2 z_fresh
      state_fresh 15] — [is_rel] holds.

    Each probe also shows the checker REJECTS a perturbed state (planted
    positive), so a true answer is evidence and not a checker that always
    says yes. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ZIface DeflateState HarnessCompress ZApiInst.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Deflate Inflate Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl IRelInfl.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_IProbe () := "K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4list01I47Corelib4Init5Logic2eq00C47Corelib5Lists7ListDef3mapI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6IProbe8entry_okK47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01C47Corelib5Lists7ListDef6repeatK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C46Stdlib5Lists4List2InI47Corelib4Init5Logic2or00C47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6IProbe8rt_entryC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6IProbe:probe_dataI47Corelib4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD3DSt00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl8dst_relbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6IProbe8s5_entryK47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic2ex00I47Corelib4Init5Logic3and00K47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl7dst_relK47Corelib4Init5Logic2ex01K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl>dst_relb_soundK47Corelib4Init9Datatypes6option02I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS:set_windowC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_setC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS9ds_window".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Definition probe_data : list Z := [72; 101; 108; 108; 111; 44; 32; 122; 108; 105; 98; 33].

Definition s5_entry (level : Z) (data : list Z) : DS.deflate_state :=
  let cb := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.Deflate.compressBound_m (ZIface.zlength data) in
  DS.set_strm (HarnessCompress.dsC level)
              (DS.cstrm_of_call (ZIface.mkZCall data cb (HarnessCompress.dzC level))).

Definition rt_entry (level : Z) (data : list Z) : option RD.DSt :=
  let cb := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.Deflate.compressBound_m (ZIface.zlength data) in
  match RD.defl_new level 8 15 8 0 with
  | None => None
  | Some t0 => Some (RD.setD_strm (RD.setZ_availout cb (RD.setZ_in data (RD.d_strm t0))) t0)
  end.

Definition entry_ok (level : Z) : bool :=
  match rt_entry level probe_data with
  | Some t => dst_relb (s5_entry level probe_data) t [] []
  | None => false
  end.

(** Per-cluster answers, so a failure names its cluster. *)
Definition entry_clusters (level : Z) : list bool :=
  match rt_entry level probe_data with
  | Some t => let s := s5_entry level probe_data in
      [geom_relb s t; lz_relb s t; bw_relb s (RT.ts_bw (RD.d_ts t)); sym_relb s t;
       tree_relb s t; strm_relb s t [] []]
  | None => []
  end.

Example probe_deflate_entry_all_levels :
  map entry_ok [0; 1; 2; 3; 4; 5; 6; 7; 8; 9] = repeat true 10.
Proof. ltac2:(KReplay.run1 (kr_t_IProbe ()) [] "p%1g0000g000JS10g000jS11O1g001JS12Q11g001jS13Q12Q11Q13Q12Q11Q13Q12Q11Q13Q12Q11Q13Q12Q11Q13Q12Q11Q13Q12Q11Q13Q12Q11Q13Q12Q11Q13g002JS14Q11O1O3O3O3O3O3O3O3O3O3O3O2g002jQ10Q11O1g003Dg003`S15Q11g004>Q12Q15g005[Q12Q15g0069S16g006WS17O1Q12Q15Q16g007<S18Q17O1O1Q12Q15Q16g007aS19Q17O1O1Q12Q15Q16Q18Q18Q17O1O1S1:O1Q12Q15Q16Q19Q18Q17O1O1O1Q12Q15Q16Q18Q19Q17O1O1O1Q12Q15Q16Q19Q19Q17O1O1O1Q12Q15Q16Q18Q1:O1O1Q12Q15Q16Q19Q1:O1O1Q14Q15O1O3O3O3O3O3O3O3O3O3O3O4g008FQ11Q13g008eS1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;g009DO1O1O1O1O1O1O1O1O1O1O3O3do").
Qed.

Theorem deflate_entry_related : forall level, In level [0; 1; 2; 3; 4; 5; 6; 7; 8; 9] ->
  exists t, rt_entry level probe_data = Some t /\ dst_rel (s5_entry level probe_data) t [] [].
Proof.
  ltac2:(KReplay.run1 (kr_t_IProbe ()) [] "p%1p'2g003`S10g009cS11Q10f0g001JS12Q10g005[S13Q12Q10g0069S14g006WS15O1Q12Q10Q14g007<S16Q15O1O1S17Q12Q10Q14g007aS18Q15O1O1S19Q12Q10Q14Q16Q16Q15O1O1S1:O1S1;Q12Q10Q14Q18Q16Q15O1O1O1S1<Q12Q10Q14Q16Q18Q15O1O1O1S1=Q12Q10Q14Q18Q18Q15O1O1O1S1>Q12Q10Q14Q16Q1:O1O1S1?Q12Q10Q14Q18Q1:O1O1S1@g002JS1AQ10O1O3S1BO3S1CO3S1DO3S1EO3S1FO3S1GO3S1HO3S1IO3S1JO3O3g00::S1Kg002jS1LQ10Q13f1O3Q11Q10f1Q1JO3Q1Lg000jS1Mg004>S1Nf2O1g001jS1OO3f0Q1LQ10Q13f2O3g00:TS1PQ10Q13Q10Q1LQ1MQ1Nf0O1Q1OO3i205levelpB0120S1Qg0000S1RQ1MQ1OO2S1SQ1LQ1MQ1NQ13O1Q1OO3df3f0O6i211HpB0121f0O1Q11Q10f2Q1JO3Q1KQ1LQ10Q14Q15O1f3O3Q11Q10f3Q1IO3Q1LQ1MQ1Nf4O1Q1OO3f0Q1LQ10Q14Q15O1f4O3Q1PQ10Q14Q15O1Q1QQ1SQ1LQ1MQ1NQ14Q15O1O1Q1OO3df5f0O6pB0121f0O1Q11Q10f4Q1IO3Q1KQ1LQ10Q17f5O3Q11Q10f5Q1HO3Q1LQ1MQ1Nf6O1Q1OO3f0Q1LQ10Q17f6O3Q1PQ10Q17Q1QQ1SQ1LQ1MQ1NQ17O1Q1OO3df7f0O6pB0121f0O1Q11Q10f6Q1HO3Q1KQ1LQ10Q19f7O3Q11Q10f7Q1GO3Q1LQ1MQ1Nf8O1Q1OO3f0Q1LQ10Q19f8O3Q1PQ10Q19Q1QQ1SQ1LQ1MQ1NQ19O1Q1OO3df9f0O6pB0121f0O1Q11Q10f8Q1GO3Q1KQ1LQ10Q1;f9O3Q11Q10f9Q1FO3Q1LQ1MQ1Nf:O1Q1OO3f0Q1LQ10Q1;f:O3Q1PQ10Q1;Q1QQ1SQ1LQ1MQ1NQ1;O1Q1OO3df;f0O6pB0121f0O1Q11Q10f:Q1FO3Q1KQ1LQ10Q1<f;O3Q11Q10f;Q1EO3Q1LQ1MQ1Nf<O1Q1OO3f0Q1LQ10Q1<f<O3Q1PQ10Q1<Q1QQ1SQ1LQ1MQ1NQ1<O1Q1OO3df=f0O6pB0121f0O1Q11Q10f<Q1EO3Q1KQ1LQ10Q1=f=O3Q11Q10f=Q1DO3Q1LQ1MQ1Nf>O1Q1OO3f0Q1LQ10Q1=f>O3Q1PQ10Q1=Q1QQ1SQ1LQ1MQ1NQ1=O1Q1OO3df?f0O6pB0121f0O1Q11Q10f>Q1DO3Q1KQ1LQ10Q1>f?O3Q11Q10f?Q1CO3Q1LQ1MQ1Nf@O1Q1OO3f0Q1LQ10Q1>f@O3Q1PQ10Q1>Q1QQ1SQ1LQ1MQ1NQ1>O1Q1OO3dfAf0O6pB0121f0O1Q11Q10f@Q1CO3Q1KQ1LQ10Q1?fAO3Q11Q10fAQ1BO3Q1LQ1MQ1NfBO1Q1OO3f0Q1LQ10Q1?fBO3Q1PQ10Q1?Q1QQ1SQ1LQ1MQ1NQ1?O1Q1OO3dfCf0O6pB0121f0O1Q11Q10fBQ1BO3Q1KQ1LQ10Q1@fCO3Q11Q10fCQ1AQ10O1O3Q1LQ1MQ1NfDO1Q1OO3f0Q1LQ10Q1@fDO3Q1PQ10Q1@Q1QQ1SQ1LQ1MQ1NQ1@O1Q1OO3dfEf0O6pB0121f0O1Q11Q10fDQ1AQ10O1O3g00;0S1TQ1LQ1MQ1NfFO1Q1OO3f0n010000000i223HinpB0122f0O1n200100000021000010000pB0122f0O1n200100000021000011000pB0122f0O1n200100000021000011000pB0122f0O1n200100000021000011000pB0122f0O1n200100000021000011000pB0122f0O1n200100000021000011000pB0122f0O1n201100000021000011000pB0122f0O1n201100000021000011000pB0122f0O1n201100000021000011000pB0122f0O1n201100000021000011000Q1LQ1MQ1Nf1O1Q1OO3g00;MS1Uf2g00<jS1VO2g00>IS1Wg00>kS1XO1Q1RQ1WQ1XO1f0O2Q1LQ1WQ1XO1Q1Uf3Q1VO2f0O3Q1WQ1XQ1LQ1WQ1XO1Q1Uf5Q1VO2f0O3Q1LQ1MQ1WQ1XQ1Mf1g00@JS1Yg00AiS1Zf7Q1VO2S1[f0Q1AQ10O1Q1AQ10O1O4g00CFS1\i231xi241tn10112300021012400Q1OO3g00CfS1]Q1XQ1Xg00D@S1^Q1LQ1WQ1XO1f3g00D[S1_Q1Xf0O2S1`O3g00E=S1aQ1Zf8Q1VO2S1bf0Q1AQ10O1Q1AQ10O1O4S1cO2pB0124O2i253HokpB1125i261EpB1126f1Q1XQ1LQ1WQ1XO1Q1Uf6Q1VO2Q1`O3Q1LQ1MQ1YQ1[f1Q1AQ10O1Q1AQ10O1O4Q1OO3g00F[Q1XQ1XQ1^Q1LQ1WQ1XO1Q1_Q1Xf3O2Q1`O3Q1aQ1Zf9Q1VO2f0Q1AQ10O1Q1AQ10O1O4O2pB0124f2g00G5Q1LQ1WQ1XO1Q1_Q1Xf2O2S1dQ1dO3Q1aQ1bf2Q1AQ10O1Q1AQ10O1O4Q1RQ1WQ1XO1Q1dO2g00GPQ1bf2Q1AQ10O1Q1AQ10O1f0O5O4O4pB0125pB0126pB0124f0O1Q1LQ1WQ1XO1Q1Uf4Q1VO2g00I5S1eQ1XO1O3Q1LQ1MQ1\Q1OO3Q1PQ1MQ1\Q1MQ1Mp-0f0Q1Tg00IWi271bn0112700020000i281epB0128g00J3Q1Of0O6Q1Tg00JOQ1]Q1XQ1XQ1^Q1LQ1WQ1XO1Q1eQ1XO1Q1`O3Q1cO2pB0124O2f0O2pB2121pB0125pB0126i291oi2:1dn10112901021112:01f0f2O2pB2126pB2129pB2125pB0122pB0120o").
Qed.

(** Planted positive: a one-byte change to S5's window makes the checker say no. *)
Example probe_deflate_checker_rejects :
  match rt_entry 6 probe_data with
  | Some t => dst_relb (DS.set_window (s5_entry 6 probe_data)
                          (ZIface.arr_set (DS.ds_window (s5_entry 6 probe_data)) 100 7)) t [] []
  | None => true
  end = false.
Proof. ltac2:(KReplay.run1 (kr_t_IProbe ()) [] "p%1p'2g0000g000jS10g00CFS11O2g002jQ10g00>Ig00>kQ10g00;Mg0069S12g007<S13g007aS14g006WS15O1O1S16O1S17g00<jS18O2g00@Jg00Jng00AiQ17Q18O2S19g00LRg003`S1:g00MiQ19O1Q12Q13Q13Q14Q13Q16O1O1O1O1O1Q12Q14Q14Q15O1O1O1O4O2f0g002JS1;Q1:O1Q1;Q1:O1O4g001ji201xi211tn10112000021012100Q11O3do").
Qed.

(* ------------------------------------------------------------------------- *)

Definition rt_istate0 : option RI.IState :=
  match RI.inflateInit2 Codec.z_fresh Codec.state_fresh 15 with
  | Some (_, st) => Some st
  | None => None
  end.

Example probe_inflate_init :
  match rt_istate0 with Some st => is_relb ZApiInst.is0 st | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

Theorem inflate_init_related : exists st, rt_istate0 = Some st /\ is_rel ZApiInst.is0 st.
Proof.
  destruct rt_istate0 as [st|] eqn:E.
  - exists st. split; [reflexivity|]. apply is_relb_sound.
    pose proof probe_inflate_init as H. rewrite E in H. exact H.
  - pose proof probe_inflate_init as H. rewrite E in H. discriminate.
Qed.

Example probe_inflate_checker_rejects :
  match rt_istate0 with
  | Some st => is_relb (IS.iset_mode ZApiInst.is0 (IS.is_mode ZApiInst.is0 + 1)) st
  | None => true
  end = false.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions deflate_entry_related.
Print Assumptions inflate_init_related.
