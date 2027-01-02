(** * Bridge.IProbe — INTERFACE (part C lead): non-vacuity of the state relations.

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
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require ZIface DeflateState HarnessCompress ZApiInst.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Deflate Inflate Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require Import IRelArr IRelDefl IRelInfl.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_IProbe () := KReplay.lz_vm "##:5K47Corelib4Init5Logic2eq01I!s@19Datatypes4list00!sF=bool00K!sfA2K!sfA1!sfB!tn3!u0,0C!s@+5Lists7ListDef3map!s\,7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit6Bridge6IProbe8entry_okK!tD?1!sD@2!sD=8positive03!sKG!spH1!v[;6repeat!w\<3na!xC?!sE$1C46Std!t&+4List2In!x99or!x9/!s@-6eq_ind!s\85False!x8urt_!x;$!s~r:probe_data!|^<6option00I:!tJi8IRelDefl2RD3DSt!vLm!t$+8dst_relb!wNss5!wN%!#3DA2!~|:x!#4f3!s@%3and!#4a=!wI'1!vGt7!vG&!#7-9x!#5^3!t~-!t\u>!w}'_sound!v-D!w,94True!vl4!sB/1!~689!}r$_ind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Definition probe_data : list Z := [72; 101; 108; 108; 111; 44; 32; 122; 108; 105; 98; 33].

Definition s5_entry (level : Z) (data : list Z) : DS.deflate_state :=
  let cb := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.Deflate.compressBound_m (ZIface.zlength data) in
  DS.set_strm (HarnessCompress.dsC level)
              (DS.cstrm_of_call (ZIface.mkZCall data cb (HarnessCompress.dzC level))).

Definition rt_entry (level : Z) (data : list Z) : option RD.DSt :=
  let cb := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.Deflate.compressBound_m (ZIface.zlength data) in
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
Proof. ltac2:(KReplay.run1z (kr_t_IProbe ()) [] "##+yp%1g0000g000JS1!s-$jS11O1g001JS12Q1!s1$jS13Q!s4$Q!s/mg002JS14Q11O1O3!s$62g002jQ10Q!tb&3Dg003`S15!tg%4>!st$5g005V!s1+64S16g006RS17O1!s>%Q!s9$77S18Q17O1!s>2\S19!s>3Q18Q!sT+S1:!sA09!sA,!sY39!s>79!s>:8Q1:!sQ5!s9&4Q15!v::4g008A!vh+8`S1;Q!s%=g009?!tK%!s$23O3do").
Qed.

Theorem deflate_entry_related : forall level, In level [0; 1; 2; 3; 4; 5; 6; 7; 8; 9] ->
  exists t, rt_entry level probe_data = Some t /\ dst_rel (s5_entry level probe_data) t [] [].
Proof.
  ltac2:(KReplay.run1z (kr_t_IProbe ()) [] "##I%p%1p'2g003`S10g009^S11Q10f0g001JS12Q!s>$5VS13Q!s4'64S14g006RS15O1!s>%Q!s9$77S16Q15O1O1S17!sA0\S18!sA+9!sA+Q16Q!sZ-:O1S1;!sD-8!sD,O1S1<!s_18!sA-=!s\1!sA/>!s\1:!s<%?!sW1!s<&@g002JS1AQ10O1O3S1BO3S1CO3S1DO3S1EO3S1FO3S1GO3S1HO3S1IO3S1JO3O3g00:5S1Kg002jS1L!t/$3f1O3Q!vz%1Q1JO3Q1Lg000jS1Mg004>S1Nf2O1g001jS1OO3f0Q!sc+2!s}%OS1P!s8%!s+$LQ1MQ1Nf0O1Q1OO3i205levelpB0120S1Qg0000S1R!sO$OO2S1S!s]+Q13!s^&df3f0O6i211H!sa$1!sy%!t|$2!t|&K!t\'4!vu$f3!uF+3Q1I!uF$!t]&4!s}&!u7,!sY&4O3Q!u7&!s8%Q1QQ!t`0!s=%!te+5f0O6!t`44!t>&!t`+7f5!t[+5Q1H!t[/6!t[47f6!tV,7!tQ47!tL+7!tL86!t/&!tL+9f7!tL+7Q1G!tL/8!tL49f8!tL,9!tL49!tL+9!tL88!t/&!tL+;f9!tL+9Q1F!tL/:!tL4;f:!tL,;!tL4;!tL+;!tL8:!t/&!tL+<f;!tL+;Q1E!tL/<!tL4<f<!tL,<!tL4!sW'df=!tL8<!t/&!tL+=f=!tL+=Q1D!tL/>!tL4=f>!tL,=!tL4=!tL+?!tL8>!t/&!tL+>f?!tL+?Q1C!tL/@!tL4>f@!tL,>!tL4!t}'dfA!tL8@!t/&!tL+?fA!tL+AQ1B!tL/B!tL4?fB!tL,?!tL4?!tL+C!tL8B!t/&!tL+@fC!tL+CQ!#6$'!tQ,D!tQ4@fD!tQ,@!tQ4!vP'dfE!tQ8D!t4,g00:kS1T!t<,F!t<+n010!s#%i223Hin!so$2f0O1n20!sC'2!s-$!s'$!sF?1!sF~!sFX1!sF~!sF:!w',!#7=&g00;HS1Uf2g00<`S1VO2g00>:S1Wg00>\S1XO1Q1RQ1WQ1XO1f0O2!sm$!s5%Q1Uf3Q1VO2f0O3!s<%!sE25!sE-!tM%!sK%Mf1g00@6S1Yg00APS1Zf7!sR$S1[f0!y9'!yA+4g00BhS1\i231xi241tn101123!u[%12400!uK'CHS1]!t5$Xg00CbS1^!te-f3g00D=S1_Q1Xf0O2S1`!s]$D_S1aQ1Zf8!tW&b!tW7S1cO2!w2$4O2i253HokpB1125i261E!s1$6f1!v%56!s|$Q1`!v&,YQ1[f1!t25!u?'F8!u<%Q!u70Q!u0%3!ss+!u'$9!w0&!st5!t}'!xU$FR!sp52O2S1dQ1d!ss&bf2!tb7!xu+Q1d!y?$Fm!sR8f0O5O4O4!tD$5!s+$!~d%4!~d%!v404Q!z4&HMS1e!s=$!v>,\!v#$Q1P!s4'MQ1Mp-0f0Q1Tg00Hoi271bn0112700020000i281e!t>$8g00IKQ1Of0O6!sX%IgQ!y1'!vs3!tK%!vq&!xR-f0O2pB2121!uG/i291oi2:1d!zF%901021112:01f0f2!sZ&6!s+$9!s+$!s`%!s~%0o").
Qed.

(** Planted positive: a one-byte change to S5's window makes the checker say no. *)
Example probe_deflate_checker_rejects :
  match rt_entry 6 probe_data with
  | Some t => dst_relb (DS.set_window (s5_entry 6 probe_data)
                          (ZIface.arr_set (DS.ds_window (s5_entry 6 probe_data)) 100 7)) t [] []
  | None => true
  end = false.
Proof. vm_compute. reflexivity. Qed.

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
