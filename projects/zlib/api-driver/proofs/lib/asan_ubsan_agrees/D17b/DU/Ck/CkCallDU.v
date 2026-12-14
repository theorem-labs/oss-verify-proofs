(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]




 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec CatSim StoreOk Frame Hoare RefMemcpyLib FuzzMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import RegsFull BridgeKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg U2Kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require Import CkStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_CkCallDU () := KReplay.lz_vm "##@QI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3CkP9BridgeKit2OR8keeps_csC9!sy[Lib5Frame3mkR!u5,4Init5Logic3and01I!sA72eq00I!s[<0K!w;D1!vPG!sK>1Z!w;/!tO-4True01C!tP@4BvWfC46Stdlib5Lists4List2In!s|29Datatypes4list!tD4!sF31C8!wYZ8PropExec4getrC!uS76eq_ind!y_lP!t9%;!suZ4D17b2DU2Ck8CkCallDU3gr1!w_82or!yd;or!yd:5False!}X/!zC21!u2s2!u2<2!t9s3!sws4!sws8!sws9!swp4gr18!sxt!trt20!sxt1!sxt2!sxt3!sxt4!sxt5!sxt6!sxt7".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module OH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.
Module OFM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.

(* ====================================================================== *)
(** ** kit: the old framework's side conditions from the tree framework's facts *)
(* ====================================================================== *)
Lemma store_ok_of_block : forall (M : word -> option byte) A (n : Z) junk,
  rw_cells psegs M A [CB (Z.to_nat n) junk] -> 0 <= n -> store_ok psegs M (wa A) (Z.to_nat n) = true.
Proof.
  intros M A n junk BLK Hn.
  pose proof (wr_at_store_ok psegs M A n 0 (Z.to_nat n) (rw_cells_wr_at _ _ _ _ n BLK ltac:(cbn [cells_size csize]; lia)) ltac:(lia) ltac:(lia)) as X.
  rewrite Z.add_0_r in X. exact X.
Qed.

(** the payload bytes, one [rdn] fact per index (old framework's [rdn]) *)
Lemma payload_rdn : forall (M : word -> option byte) D (bs : list byte),
  bytes_at psegs M D bs ->
  forall i, 0 <= i < Z.of_nat (length bs) -> exists b, OP.rdn psegs M (Z_to_bv 64 (D + i)) 1 = Some [b].
Proof.
  intros M D bs BY i Hi. rewrite rdn_conv.
  pose proof (bytes_at_rdn psegs M D bs (Z.to_nat i) 1 BY) as RD.
  rewrite Z2Nat.id in RD by lia. unfold wa in RD. rewrite RD by lia.
  destruct (skipn (Z.to_nat i) bs) as [|b rest] eqn:E.
  - exfalso. apply (f_equal (@length _)) in E. rewrite length_skipn in E. cbn in E. lia.
  - exists b. reflexivity.
Qed.

(** the old framework's byte VALUES are the tree framework's bytes *)
Lemma fm_bytes_at : forall (M : word -> option byte) D (bs : list byte),
  bytes_at psegs M D bs -> OFM.bytes_at psegs M D (length bs) = map bv_unsigned bs.
Proof.
  intros M D bs BY.
  assert (G : forall k, (k <= length bs)%nat -> OFM.bytes_at psegs M (D + Z.of_nat (length bs - k)) k = map bv_unsigned (skipn (length bs - k) bs)).
  { induction k as [|k IH]; intros Hk.
    - cbn [OFM.bytes_at]. rewrite skipn_all2 by lia. reflexivity.
    - cbn [OFM.bytes_at]. unfold OFM.byte_at. rewrite rdn_conv.
      pose proof (bytes_at_rdn psegs M D bs (length bs - S k) 1 BY ltac:(lia)) as RD. unfold wa in RD. rewrite RD.
      destruct (skipn (length bs - S k) bs) as [|b rest] eqn:E.
      { exfalso. apply (f_equal (@length _)) in E. rewrite length_skipn in E. cbn in E. lia. }
      cbn [firstn map]. f_equal.
      replace (D + Z.of_nat (length bs - S k) + 1) with (D + Z.of_nat (length bs - k)) by lia.
      rewrite (IH ltac:(lia)). f_equal.
      replace (length bs - k)%nat with (1 + (length bs - S k))%nat by lia.
      rewrite <- skipn_skipn, E. reflexivity. }
  pose proof (G (length bs) ltac:(lia)) as X. rewrite Nat.sub_diag in X. cbn [skipn Z.of_nat] in X. rewrite Z.add_0_r in X. exact X.
Qed.

Lemma img_okDU_of_mem_inv : forall m, mem_inv psegs m -> img_okDU m.
Proof. intros m MI i Hi. unfold DU_RO_LO, DU_RO_HI in Hi. apply (pristine_of_mem_inv m MI). lia. Qed.

(** the 31 [getr] equations of an [mkR] tree, as rewrite rules *)
Section GR.
Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
Local Notation RR := (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
Lemma gr1 : OP.getr RR 1 = x1. Proof. reflexivity. Qed.    Lemma gr2 : OP.getr RR 2 = x2. Proof. reflexivity. Qed.
Lemma gr3 : OP.getr RR 3 = x3. Proof. reflexivity. Qed.    Lemma gr4 : OP.getr RR 4 = x4. Proof. reflexivity. Qed.
Lemma gr8 : OP.getr RR 8 = x8. Proof. reflexivity. Qed.    Lemma gr9 : OP.getr RR 9 = x9. Proof. reflexivity. Qed.
Lemma gr10 : OP.getr RR 10 = x10. Proof. reflexivity. Qed.
Lemma gr18 : OP.getr RR 18 = x18. Proof. reflexivity. Qed. Lemma gr19 : OP.getr RR 19 = x19. Proof. reflexivity. Qed.
Lemma gr20 : OP.getr RR 20 = x20. Proof. reflexivity. Qed. Lemma gr21 : OP.getr RR 21 = x21. Proof. reflexivity. Qed.
Lemma gr22 : OP.getr RR 22 = x22. Proof. reflexivity. Qed. Lemma gr23 : OP.getr RR 23 = x23. Proof. reflexivity. Qed.
Lemma gr24 : OP.getr RR 24 = x24. Proof. reflexivity. Qed. Lemma gr25 : OP.getr RR 25 = x25. Proof. reflexivity. Qed.
Lemma gr26 : OP.getr RR 26 = x26. Proof. reflexivity. Qed. Lemma gr27 : OP.getr RR 27 = x27. Proof. reflexivity. Qed.
End GR.
Ltac grw H := rewrite ?gr1, ?gr2, ?gr3, ?gr4, ?gr8, ?gr9, ?gr10, ?gr18, ?gr19, ?gr20, ?gr21, ?gr22, ?gr23, ?gr24, ?gr25, ?gr26, ?gr27 in H.

(** [keeps_cs] between two full trees: the callee-saved registers are equal *)
Lemma keeps_cs_mkR : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                            y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word,
  OR.keeps_cs (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) ->
  y1 = x1 /\ y2 = x2 /\ y3 = x3 /\ y4 = x4 /\ y8 = x8 /\ y9 = x9 /\ y18 = x18 /\ y19 = x19 /\ y20 = x20 /\ y21 = x21
  /\ y22 = x22 /\ y23 = x23 /\ y24 = x24 /\ y25 = x25 /\ y26 = x26 /\ y27 = x27.
Proof.
  ltac2:(KReplay.run1z (kr_t_CkCallDU ()) [] "#%4Up%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s$'S16Q!s%~!s%~g002;g003NS17fmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOOOQ17fNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OOO2g004US18g0050S19Q16fOfnO3S1:g005JS1;Q!s=%NfmO3S1<Q!s8+MflO3S1=!s8,LfkO3S1>!s8,HfgO3S1?!s8,GffO3S1@!s8,>f]O3S1A!s8,=f\O3S1B!s8,<f[O3S1C!s8,;fZO3S1D!s8,:fYO3S1E!s8,9fXO3S1F!s8,8fWO3S1G!s8,7fVO3S1H!s8,6fUO3S1I!s5&5fTO3S1JO2S1KO2S1LO2S1MO2S1NO2S1OO2S1PO2S1QO2S1RO2S1SO2S1TO2S1UO2S1VO2S1WO2f0g005eS1XQ!{c$6HS1Y!{Z$!{R&ZO1S1[g006mS1\!s=$g007KS1]g007gS1^Q1[Q!sA&O2dO3S1_!sK$8JS1`Q10Q1[O1S1aQ1_g008aS1bQ1aQ1X!s_-Q1!w8$cQ!sB3!tX,d!sJ&e!sJ4Y!sJ+f!sJ&g!sJ4!}j$h!sE&i!sE45O1S1j!sE&k!t07!sg$lO1S1m!sM&n!t{7l!tW%o!sJ&p!sq7!sJ&q!sJ&r!sn72Q!wA%s!sR%t!sR&u!sv7!sJ&v!sJ&w!sv7Y!sv&x!sR%y!sR&z!sv7!sJ&{!sJ&|!tn:2!w@/}O1S1~!s2$20!s_%21!t'7!sJ&2!sJ&3!t{:}O1S24!sR%5!sR&6!sv6!sJ'7!sJ&8g009AQ1aO1O3!s$AS29O3!|a%g009aS2:Q17fPfO!#4u\OOS2;Q1_O2Q!st%ofn!#6V\OOS2<!st$O3pB1000g00:hS2=!u&%;DS2>Q2;Q1cO2Q16Q1`!v>$cQ29O3S2?!#37%1!t[&qfp!t_]OOS2@!t8$!t['i201bpB0120f0fPg00<SS2A!v`cO6Q!u0+Q!u0&!u-^fROOS2B!u00Q!v`$Q2>Q!s?&!s4$!tC'Sf1!sO'!uT+pQ2A!tTc!uO/Rfq!t2'f0g00=dS2C!sB$!x-$1cO3g00>>S2D!s<'e!s<$Q!s7,g!s73i!s73k!s73n!s73p!s73r!s73u!s73w!s73z!s73|!s7221!s733!s736!s738!uz+XS2EO2!s$?g00?5S2F!v[%O2O3Q2?eO1i211HpB2121!s+/Q18Q1<Q1Wf0!#3R&dQ1]Q!#:i%d!#:d$2GO1!|_&2GQ!#32+Q2:Q2;Q2G!~B%2<!s1$!yp6;Q1e!}M0e!}M&H!so%!}M%2@!sM$!z/4Og00?OS2I!|]g!t@'P!t@$B!t@0!{r1!u$&!sX+R!{r6oQ2I!{rg!t2'Qfp!{r0@`S2J!yb'cQ1e!ys0e!s7$S2K!{p1e!{p3e!{p3e!{p3e!{p3e!{p3e!{p3e!{p3e!{p3e!{p3e!{p3e!{p3e!{p3e!{p3!s7$!{k@S2LO2Q2CQ2KQ2LQ!{r&!xU$O3Q2HeO1!{o:=Q1V!{o,f!{o-f!{o&M!{o,M!{o6M!{o,M!{o;g!{o0g!{o&N!so%!{o,g!{o6Ng00A:S2O!{og!t@'O!{o'g!{o;!u$&!sX+Q!{o6nQ2O!{og!t2'Pfo!{o,Q!{j0g!{j3gO3S2P!{j1!s:$Q!{m1g!{m3g!{m3g!{m3g!{m3g!{m3g!{m3g!{m3g!{m3g!{m3g!{m3g!{m3g!{m3g!{mBS2RO2S2SO2Q2JQ2PQ2S!{y$QQ2R!{y'!x_$!{{%N!{{=>Q1U!{{,h!{{-h!{{&T!{{,T!{{6T!{{,T!{{;i!{{0i!{{&U!so%!{{,i!{{6Mg00BKS2V!{{g!t@'N!{{'i!{{;!u$&!sX+P!{{6mQ2V!{{gUQ1:!{r9i!{r3iO3S2W!{r1!s:$X!{r1!s:$Y!{u1i!{u3i!{u3i!{u3i!{u3i!{u3i!{u3i!{u3i!{u3i!{u3i!{u3i!{u3i!{u@S2ZO2S2[O2S2\!{x&WQ2\!s/$XQ2[!|%$YQ2Z!|%'i!|%'O3Q2U!|'=?Q1T!|',j!|'-j!|'&]!|',]!|'6]!|',]!|';k!|'0k!|'&^!so%!|',k!|'6Ig00C\S2_!|'g!t@'J!|''k!|';!u$&!sX+L!|'6iQ2_!|'g!t2'Kfj!#9$:k!|43kO3S2`!|41!s:$a!|41!s:$b!|41!s:$c!|71k!|73k!|73k!|73k!|73k!|73k!|73k!|73k!|73k!|73k!|73k!|7>S2dO2S2eO2S2fO2S2g!|:&`Q2g!s/$aQ2f!s/$bQ2e!|C$cQ2d!|C'k!|C,O3Q2^!|E=@Q1S!|E,m!|E-m!|E&h!|E,h!|E6h!|E,h!|E;n!|E0n!|E&i!so%!|E,n!|E6Hg00DmS2j!|Eg!t@'I!|E'n!|E;!u$&!sX+K!|E6hQ2j!|Eg!t2'Jfi!|E;n!|E3nO3S2k!|E1!s:$l!|E1!s:$m!|E1!s:$n!|E1!s:$o!|H1n!|H3n!|H3n!|H3n!|H3n!|H3n!|H3n!|H3n!|H3n!|H3n!|H<S2pO2S2qO2S2rO2S2sO2S2t!|K&kQ2t!s/$lQ2s!s/$mQ2r!s/$nQ2q!|T$oQ2p!|T'n!|T/O3Q2i!|V=AQ1R!|V,o!|V-o!|V&u!|V,u!|V6u!|V,u!|V;p!|V0p!|V&v!so%!|V,p!|V6?g00F>S2w!|Vg!t@'@!|V'p!|V;!u$&!sX+B!|V6_Q2w!|Vg!t2'Af`!|V;p!|V3pO3S2x!|V1!s:$y!|V1!s:$z!|V1!s:${!|V1!s:$|!|V1!s:$}!|Y1p!|Y3p!|Y3p!|Y3p!|Y3p!|Y3p!|Y3p!|Y3p!|Y3p!|Y:S2~O2S30O2S31O2S32O2S33O2S34!|\&xQ34!s/$yQ33!s/$zQ3!sA%{Q31!s/$|Q30!|e$}Q2~!|e'p!|e1O3Q2v!|g=BQ1Q!|g,q!|g-q!|g%35!|g+35!|g535!|g+35!|g;r!|g0r!|g%36!so%!|g,r!|g6>g00GPS37!|gf!t@+?!|g'r!|g;!u$&!sX+A!|g6^Q37!|gf!t2+@f_!|g;r!|g3rO3S38!|g1!s:$9!|g1!s:$:!|g1!s:$;!|g1!s:$<!|g1!s:$=!|g1!s:$>!|j1r!|j3r!|j3r!|j3r!|j3r!|j3r!|j3r!|j3r!|j8S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3E!|m%38Q3E!s/$9Q3D!s/$:Q3C!s/$;Q3B!s/$<Q3A!s/$=Q3@Q2CQ3>Q3?!|v'r!|v3O3Q36!|x=CQ1P!|x,t!|x-t!|x&F!|x,F!|x6F!|x,F!|x;u!|x0!#;O$S3G!so%!|x,u!|x6=g00HbS3H!|xg!t@'>!|x'u!|x;!u$&!sX+@!|x6]Q3H!|xg!t2'?f^!|x;u!|x3uO3S3I!|x1!s:$J!|x1!s:$K!|x1!s:$L!|x1!s:$M!|x1!s:$N!|x1!s:$O!|x1!s:$P!|{1u!|{3u!|{3u!|{3u!|{3u!|{3u!|{3u!|{6S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3X!|~&IQ3X!s/$JQ3W!s/$KQ3V!s/$LQ3U!s/$MQ3T!s/$NQ3S!s/$OQ3R!}/$PQ3Q!}/'u!}/5O3Q3G!}1=DQ1O!}1,v!}1-v!}1&Y!}1,Y!}16Y!}1,Y!}1;w!}10w!}1&Z!so%!}1,w!}16<g00J4S3[!}1g!t@'=!}1'w!}1;!u$&!sX+?!}16\Q3[!}1gZQ1A!}$9w!}$3wO3S3\!}$1!s:$]!}$1!s:$^!}$1!s:$_!}$1!s:$`!}$1!s:$a!}$1!s:$b!}$1!s:$c!}$1!s:$d!}'1w!}'3w!}'3w!}'3w!}'3w!}'3w!}'4S3eO2S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3m!}-&\Q3m!s/$]Q3l!s/$^Q3k!s/$_Q3j!s/$`Q3i!s/$aQ3h!s/$bQ3g!s/$cQ3f!}7$dQ3e!}7'w!}77O3Q3Z!}9=EQ1N!}9,y!}9-y!}9&n!}9,n!}96n!}9,n!}9;z!}90z!}9&o!so%!}9,z!}96;g00KFS3p!}9g!t@'<!}9'z!}9;!u$&!sX+>!}96[Q3p!}9goQ1B!}99z!}93zO3S3q!}91!s:$r!}91!s:$s!}91!s:$t!}91!s:$u!}91!s:$v!}91!s:$w!}91!s:$x!}91!s:$y!}91!s:$z!}<1z!}<3z!}<3z!}<3z!}<3z!}<2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45!}?&qQ45!s/$rQ44!s/$sQ43!s/$tQ4!sJ%uQ41!s/$vQ4!wi$3wQ3~!s/$xQ3}!s/$yQ3|!}H$zQ3{!}H'z!}H9O3Q3o!}J=FQ1M!}J,{!}J-{!}J%46!}J+46!}J546!}J+46!}J;|!}J0|!}J%47!so%!}J,|!}J6:g00LXS48!}Jf!t@+;!}J'|!}J;!u$&!sX+=!}J6ZQ48!}Jf47Q1C!}J9|!}J3|O3S49!}J1!s:$:!}J1!s:$;!}J1!s:$<!}J1!s:$=!}J1!s:$>!}J1!s:$?!}J1!s:$@!}J1!s:$A!}J1!s:$B!}J1!s:$C!}M1|!}M3|!}M3|!}M3|!}M0S4DO2S4EO2S4FO2S4GO2S4HO2S4IO2S4JO2S4KO2S4LO2S4MO2S4N!}P%49Q4N!s/$:Q4M!s/$;Q4L!s/$<Q4K!s/$=Q4J!s/$>Q4I!s/$?Q4H!s/$@Q4G!s/$AQ4F!s/$BQ4EQ2CQ4CQ4D!}Y'|!}Y;O3Q47!}[=GQ1L!}[+20!}[,20!}[&O!}[,O!}[6O!}[,O!}[:21!}[/21!}[&P!so%!}[+21!}[69g00MjS4Q!}[g!t@':!}[&!t@/!}[0!u$'!sX+<!}[6YQ4Q!}[gPQ1D!}[821!}[221O3S4R!}[0!s:%S!}[0!s:%T!}[0!s:%U!}[0!s:%V!}[0!s:%!$%0-r!s:&!$%0-u!s:&!$%0-w!s:&Z!}[0!s:%[!}[0!s:%\!}[0!s:%]!}^0!uw126!s738!s7&!}^&S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4hO2S4i!}a&RQ4i!s/$SQ4h!s/$TQ4g!s/$UQ4f!s/$VQ4e!s/$WQ4d!s/$XQ4c!s/$YQ4b!s/$ZQ4a!s/$[Q4`!s/$\Q4_!}j$]Q4^!}j&!z<%!}l=P!}l=HQ1K!}l,2!}l-2!}l&j!}l,j!}l6j!}l,j!}l;3!}l03!}l&k!so%!}l,3!}l68g00O<S4l!}lg!t@'9!}l'3!}l;!u$&!sX+;!}l6XQ4l!}lgkQ1E!}l93!}l33O3S4m!}l1!s:$n!}l1!s:$o!}l1!s:$p!}l1!s:$q!}l1!s:$r!}l1!s:$s!}l1!s:$t!}l1!s:$u!}l1!s:$v!}l1!s:$w!}l1!s:$x!}l1!s:$y!}o13!}o33!}o+S4zO2S4{O2S4|O2S4}O2S4~O2S50O2S51O2S52O2S53O2S54O2S55O2S56O2S57!}r&mQ57!s/$nQ56!s/$oQ55!s/$pQ54!s/$qQ53!s/$rQ5!s\%sQ51!s/$tQ5!x5$4uQ4~!s/$vQ4}!s/$wQ4|!s/$xQ4{!}{$yQ4z!}{'3!}{?O3Q4k!}}=IQ1J!}},5!}}-5!}}%58!}}+58!}}558!}}+58!}};6!}}0!#H6$S59!so%!}},6!}}67g00PNS5:!}}f!t@+8!}}'6!}};!u$&!sX+:!}}6WQ5:!}}f59Q1F!}}96!}}36O3S5;!}}1!s:$<!}}1!s:$=!}}1!s:$>!}}1!s:$?!}}1!s:$@!}}1!s:$A!}}1!s:$B!}}1!s:$C!}}1!s:$D!}}1!s:$E!}}1!s:$F!}}1!s:$G!}}1!s:$H!~$16!~$&S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5TO2S5UO2S5V!~'%5;Q5V!s/$<Q5U!s/$=Q5T!s/$>Q5S!s/$?Q5R!s/$@Q5Q!s/$AQ5P!s/$BQ5O!s/$CQ5N!s/$DQ5M!s/$EQ5L!s/$FQ5K!s/$GQ5JQ2CQ5HQ5I!~4'6!~4AO3Q59!~68!~,,7!~,-7!~,&W!~,,W!~,6W!~,,W!~,;8!~,0!~s%S5X!so%!~,,8!~,66g00Q`S5Y!~,g!t@'7!~,'8!~,;!u$&!sX+9!~,6VQ5Y!~,gXQ1G!~,98!~,38O3S5Z!~,1!s:$[!~,1!s:$\!~,1!s:$]!~,1!s:$^!~,1!s:$_!~,1!s:$`!~,1!s:$a!~,1!s:$b!~,1!s:$c!~,1!s:$d!~,1!s:$e!~,1!s:$f!~,1!s:$g!~,1!s:$h!~0&iO2S5jO2S5kO2S5lO2S5mO2S5nO2S5oO2S5pO2S5qO2S5rO2S5sO2S5tO2S5uO2S5v!~0&ZQ5v!s/$[Q5u!s/$\Q5t!s/$]Q5s!s/$^Q5r!s/$_Q5q!s/$`Q5p!s/$aQ5o!s/$bQ5n!s/$cQ5m!s/$dQ5l!s/$eQ5k!s/$fQ5j!s/$gQ5i!~9$hQ2E!~9'8!~9CO3Q5X!~;8O4!s$?pB0000i223y31!{@$2i233y3!{M%3i243y29!s3$4i253y28!s3$5i263y27!s3$6i273y26!s3$7i283y25!s3$8i293y24!s3$9i2:3y23!s3$:i2;3y22!s3$;i2<3y2!tP%<i2=3y2!tP%=i2>3y1!tP%>i2?3y1!tP%?i2@3y1!tP%@i2A3y1!tP%Ai2B3y1!tP%Bi2C3y1!tP%Ci2D3y1!tP%Di2E3y1!tP%Ei2F3y1!tP%Fi2G3y1!tP%Gi2H2y!tO%Hi2I2y!tN%Ii2J2y!tM%Ji2K2y!tL%Ki2L2y!tK%Li2M2y!tJ%Mi2N2y!tI%Ni2O2y!tH%Oi2P2y!tG%Pi2Q3x!wP&Qi2R3x!wP&Ri2S3x!wP&Si2T3x!wP&Ti2U3x!wP&Ui2V3x!wP&Vi2W3x!wP&Wi2X3x!wP&Xi2Y3x!wP&Yi2Z3x!wP&Zi2[3x!wP&[i2\3x!wP&\i2]3x!wP&]i2^3x!wP&^i2_3x!wP&_i2`3x!wP&`i2a3x!wP&ai2b3x!wP&bi2c3x!wP&ci2d3x!wP&di2e3x!wP&ei2f3x!wP&fi2g2x!tO%gi2h2x!tN%hi2i2x!tM%ii2j2x!tL%ji2k2x!tK%ki2l2x!tJ%li2m2x!tI%mi2n2x!tH%ni2o2x!tG%oo").
Qed.

(** the common post of a checksum call: a0 = the model value, the callee's frame [usp - fr, usp) munched, all else kept *)
Definition ck_post (ra : word) (usp lo : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (res fr : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F ra fc None m' (seg_rom psegs)
    /\ munch [(usp - fr, usp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo usp.

(* ====================================================================== *)
(** ** adler32_z / adler32 *)
(* ====================================================================== *)
Lemma adler32_z_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp a adr len lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= a < 2^64 ->
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 128 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 128) ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_model a (map bv_unsigned bs)) 128 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_ADLER32_Z) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp a adr len lo bs m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros BY LEN ADR1 AB RA ST GT LO U64 BELOW MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_adler32_z CK R0 m (seg_rom psegs) ra usp a adr len
                eq_refl RET eq_refl eq_refl eq_refl eq_refl RA ADR1 ltac:(lia) AB ltac:(lia)) as Y.
  specialize (Y ltac:(apply (store_ok_of_stk m lo usp (usp - 128) 128%nat ST); lia) BELOW (img_okDU_of_mem_inv m MI)).
  specialize (Y ltac:(intros i Hi; apply (payload_rdn m adr bs BY); lia)).
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_ADLER32_Z = (((waddr! AddrU.f_adler32_z))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  rewrite <- LEN, Nat2Z.id, (fm_bytes_at m adr bs BY).
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU.
  rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 128 + 128) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.



Lemma adler32_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp a adr len v lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= a < 2^64 ->
  0 <= v < 2^64 -> v mod 2^32 = len ->
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 128 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 128) ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_model a (map bv_unsigned bs)) 128 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_ADLER32) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp a adr len v lo bs m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros BY LEN ADR1 AB XA V64 VMOD ST GT LO U64 BELOW MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_adler32 CK R0 m (seg_rom psegs) ra usp a adr v len
                eq_refl RET eq_refl eq_refl eq_refl eq_refl V64 VMOD XA ADR1 AB ltac:(lia)) as Y.
  specialize (Y ltac:(apply (store_ok_of_stk m lo usp (usp - 128) 128%nat ST); lia) BELOW (img_okDU_of_mem_inv m MI)).
  specialize (Y ltac:(intros i Hi; apply (payload_rdn m adr bs BY); lia)).
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_ADLER32 = (((waddr! AddrU.f_adler32))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  rewrite <- LEN, Nat2Z.id, (fm_bytes_at m adr bs BY).
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU. rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 128 + 128) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.

Lemma crc32_z_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp c adr len lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= c < 2^64 ->
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 112 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 112) ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_z_model adr c (map bv_unsigned bs)) 112 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_CRC32_Z) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp c adr len lo bs m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros BY LEN ADR1 AB XA ST GT LO U64 BELOW MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_crc32_z CK R0 m (seg_rom psegs) ra usp c adr len
                eq_refl RET eq_refl eq_refl eq_refl eq_refl XA ADR1 ltac:(lia) AB ltac:(lia)) as Y.
  specialize (Y ltac:(apply (store_ok_of_stk m lo usp (usp - 112) 112%nat ST); lia) (fun Hl => or_introl (BELOW Hl)) (img_okDU_of_mem_inv m MI)).
  specialize (Y ltac:(intros i Hi; apply (payload_rdn m adr bs BY); lia)).
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_CRC32_Z = (((waddr! AddrU.f_crc32_z))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  rewrite <- LEN, Nat2Z.id, (fm_bytes_at m adr bs BY).
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU. rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 112 + 112) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.

Lemma crc32_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp c adr len v lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= c < 2^64 ->
  0 <= v < 2^64 -> v mod 2^32 = len ->
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 112 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 112) ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_z_model adr c (map bv_unsigned bs)) 112 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_CRC32) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp c adr len v lo bs m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros BY LEN ADR1 AB XA V64 VMOD ST GT LO U64 BELOW MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_crc32 CK R0 m (seg_rom psegs) ra usp c adr v len
                eq_refl RET eq_refl eq_refl eq_refl eq_refl V64 VMOD XA ADR1 AB ltac:(lia)) as Y.
  specialize (Y ltac:(apply (store_ok_of_stk m lo usp (usp - 112) 112%nat ST); lia) (fun Hl => or_introl (BELOW Hl)) (img_okDU_of_mem_inv m MI)).
  specialize (Y ltac:(intros i Hi; apply (payload_rdn m adr bs BY); lia)).
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_CRC32 = (((waddr! AddrU.f_crc32))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  rewrite <- LEN, Nat2Z.id, (fm_bytes_at m adr bs BY).
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU. rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 112 + 112) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.

Lemma adler32_z_null_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 128 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 128 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_ADLER32_Z) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp lo m gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros ST GT LO U64 MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_adler32_z_null CK R0 m (seg_rom psegs) ra usp eq_refl RET eq_refl eq_refl eq_refl ltac:(lia)
                ltac:(apply (store_ok_of_stk m lo usp (usp - 128) 128%nat ST); lia)) as Y.
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_ADLER32_Z = (((waddr! AddrU.f_adler32_z))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU. rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 128 + 128) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.

Lemma adler32_null_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 128 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 128 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_ADLER32) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp lo m gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros ST GT LO U64 MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_adler32_null CK R0 m (seg_rom psegs) ra usp eq_refl RET eq_refl eq_refl eq_refl ltac:(lia)
                ltac:(apply (store_ok_of_stk m lo usp (usp - 128) 128%nat ST); lia)) as Y.
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_ADLER32 = (((waddr! AddrU.f_adler32))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU. rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 128 + 128) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.

Lemma crc32_z_null_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 112 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 112 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_CRC32_Z) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp lo m gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros ST GT LO U64 MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_crc32_z_null CK R0 m (seg_rom psegs) ra usp eq_refl RET eq_refl eq_refl ltac:(lia)
                ltac:(apply (store_ok_of_stk m lo usp (usp - 112) 112%nat ST); lia)) as Y.
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_CRC32_Z = (((waddr! AddrU.f_crc32_z))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU. rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 112 + 112) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.

Lemma crc32_null_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 112 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 112 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_CRC32) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp lo m gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros ST GT LO U64 MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_crc32_null CK R0 m (seg_rom psegs) ra usp eq_refl RET eq_refl eq_refl ltac:(lia)
                ltac:(apply (store_ok_of_stk m lo usp (usp - 112) 112%nat ST); lia)) as Y.
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_CRC32 = (((waddr! AddrU.f_crc32))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU. rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 112 + 112) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.

Lemma crc32_combine_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp crc1 crc2 len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
  mem_inv psegs m -> OH.ret_ok ra -> usp < 2^64 -> stk psegs m lo usp -> AddrU.img_hi <= lo -> lo <= usp ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_combine crc1 crc2 len2) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_CRC32_COMBINE) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp crc1 crc2 len2 lo m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros H0 H1 H2 MI RET U64 ST GT LOU.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_crc32_combine CK R0 m (seg_rom psegs) ra crc1 crc2 len2 eq_refl RET eq_refl eq_refl eq_refl H0 H1 H2 (img_okDU_of_mem_inv m MI)) as Y.
  destruct Y as (R' & RUN & G10 & KCS).
  assert (EPC : Z_to_bv 64 DU_CRC32_COMBINE = (((waddr! AddrU.f_crc32_combine))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI| exact ST].
Qed.

Lemma crc32_combine_gen_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= len2 < 2 ^ 63 ->
  mem_inv psegs m -> OH.ret_ok ra -> usp < 2^64 -> stk psegs m lo usp -> AddrU.img_hi <= lo -> lo <= usp ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_combine_gen len2) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 len2) a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_CRC32_COMBINE_GEN) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp len2 lo m gp tp t0 t1 t2 s0 s1 a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros H0 MI RET U64 ST GT LOU.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 len2) a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_crc32_combine_gen CK R0 m (seg_rom psegs) ra len2 eq_refl RET eq_refl H0 (img_okDU_of_mem_inv m MI)) as Y.
  destruct Y as (R' & RUN & G10 & KCS).
  assert (EPC : Z_to_bv 64 DU_CRC32_COMBINE_GEN = (((waddr! AddrU.f_crc32_combine_gen))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI| exact ST].
Qed.

Lemma crc32_combine_op_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp crc1 crc2 op lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= op < 2 ^ 64 -> op mod 2 ^ 32 <> 0 ->
  mem_inv psegs m -> OH.ret_ok ra -> usp < 2^64 -> stk psegs m lo usp -> AddrU.img_hi <= lo -> lo <= usp ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_combine_op crc1 crc2 op) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 op) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_CRC32_COMBINE_OP) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp crc1 crc2 op lo m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros H0 H1 H2 H3 MI RET U64 ST GT LOU.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 op) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_crc32_combine_op CK R0 m (seg_rom psegs) ra crc1 crc2 op eq_refl RET eq_refl eq_refl eq_refl H0 H1 H2 H3) as Y.
  destruct Y as (R' & RUN & G10 & KCS).
  assert (EPC : Z_to_bv 64 DU_CRC32_COMBINE_OP = (((waddr! AddrU.f_crc32_combine_op))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI| exact ST].
Qed.

Lemma adler32_combine_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp a1 a2 len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= a1 < 2 ^ 64 -> 0 <= a2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
  mem_inv psegs m -> OH.ret_ok ra -> usp < 2^64 -> stk psegs m lo usp -> AddrU.img_hi <= lo -> lo <= usp ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_combine_model a1 a2 len2) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a1) (Z_to_bv 64 a2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_ADLER32_COMBINE) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp a1 a2 len2 lo m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros H0 H1 H2 MI RET U64 ST GT LOU.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a1) (Z_to_bv 64 a2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_adler32_combine CK R0 m (seg_rom psegs) ra a1 a2 len2 eq_refl RET eq_refl eq_refl eq_refl H0 H1 H2 (img_okDU_of_mem_inv m MI)) as Y.
  destruct Y as (R' & RUN & G10 & KCS).
  assert (EPC : Z_to_bv 64 DU_ADLER32_COMBINE = (((waddr! AddrU.f_adler32_combine))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI| exact ST].
Qed.

