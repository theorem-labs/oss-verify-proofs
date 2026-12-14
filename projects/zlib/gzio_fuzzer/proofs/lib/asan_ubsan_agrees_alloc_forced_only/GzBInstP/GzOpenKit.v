(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Image SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require D_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzEnvB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import TrapK TrapKR MuslOpenGB.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzOpenKit () := KReplay.lz_vm "##1{I47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4bool!sF45Logic2or!s@;eq00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2Gz6GzDefs7GZ_READ!t+y8GZ_WRITE!t,y9GZ_APPENDC46Stdlib5Lists4List2In!tEr5GzLib8gz_oflag!t+o4GzBH:MuslOpenGB=GZ_OPEN_WORDSC!y+78eq_ind_rK!z+A1K!z+;2K!{+?!sD>8positive!sKI3!sKG1!{a85False00!u:<!uT:eq!s@4!v632".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation open_ignored_flags := LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Open.open_ignored_flags.

(* ------------------------------------------------------------------------- *)
(* Flag words, bytes, answers                                                *)
(* ------------------------------------------------------------------------- *)

Lemma gz_oflag_words : forall md cl ex nb, md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND ->
  In (gz_oflag md cl ex nb) GZ_OPEN_WORDS.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzOpenKit ()) [] "#$u#p%1p%2p%3p%4p%5p%6p'2g0000S10g000NS11Q!s%$g000nS12g001HS13Q10f3g001bS14O3Q12Q!s;,3@S15O3!s8-4_S16O3O2O2!sQ,4Q!sa14Q!s\-4Q!sW%g006?S17Q!t`$6VS18f5f4f3f2O4g0084S19O3f0!s^&5!s{$g009^S1:Q10Q14!s+$7!s+$8f0f6f5f4O4Q19O3i202mdpB0120!u`$!sM&Q14f0!sN-f5!sD2g00:<S1;f0!sJ,4!sJ2Q1;Q1;f0!sF'3g00:\S1<!tz%g00;6S1=g00;TS1>Q!s%Lg00<9O1O1O1S1?O1S1@O1S1A!s9%!s$3S1BQ1=!s{H^S1C!s:-CQ!t+%DO1S1E!sr%FO1S1GO1S1H!t=;I!xD-!tHG!s%$!s~$JO1S1K!st1L!s3/MQ1IO3S1N!t/1LO1S1O!sB&P!sB-I!s:&Q!sV1C!tM4C!s/-!vf$S1RO!uR6SQ!uU5!st8CQ!sg9T!sgK!s/+!v-$S1U!st7V!t]N!sg8W!t]Q!s2%@!sd'X!sy7Y!tbN!sg8Z!tbWJ!sd'[!sy7\!tbN!sg8]!w}T!|>&^!st7_!t]N!sg8`!t]T!}d$S1a!st7b!t]N!sg8c!wxWD!sd'd!sy7e!tbN!sg8f!tbWG!sd'g!sy7h!tbN!sg8i!sg$g00=CS1jO2!s$AS1kO2S1lO2S1mO2Q1<Q1NQ1m!s/$PQ1lg00=`S1nQ1QQ1kg00>:S1o!th$IO2O3!s$%S1p!#:44Q1;!#:5%dQ!#:/&Q1BQ1M!uW0M!s7$S1q!s:-O!sK3I!s73S!s73T!s73V!s73W!s73Y!s73Z!s73\!s73]!s73_!s73`!s73b!s73c!s73e!s73f!s73h!s73i!s7&!xODO!xS$rO2Q1nQ1qQ1rQ!x,&M!x,%S1s!x%5g00>TS1t!x-'i211bn0112100020101!#?o6t!#?o,Q!y%6t!y%0s!sF7!tA+!t<1!tJBt!#AZ@t!#AZ0!zL1O!vw0M!s7$S1u!s:-O!s:&v!s:-I!s_3S!s73T!s73V!s73W!s73Y!s73Z!s73\!s73]!s73_!s73`!s73b!s73c!s73e!s73f!s73h!s73i!s7&!zOFS1wO2S1x!#3u%uQ1x!z[$vQ1w!z['O!#3b&S1y!x:5!y]0n!tQ'BQ1B!tb0M!s73O!s73I!s73S!s73T!s73V!s73W!s73Y!s73Z!s73\!s73]!s73_!s73`!s73b!s73c!s73e!s73f!s73h!s73i!s7&!#3]GO2!wt'BO2O3S1z!wp7!~/:!}Z7!#3E0!xf5!#3E0z!sF7!#3EG!s41f6f0O6i221HpB0122f0O1!v2+f5!#PA-5!#PA%!sE,6!sE/6!sE$!#Oo+7!#Oo/!#PO'7!sZ&!#PJ$5!s+$!sY'0f!s]$!sY&!#PD$S1{!vM15f0!sK-f7!sD2Q1;f0!sE,6!sE5!#5f/5!#5f0c!y$0M!s7$S1|!s:-O!s:&}!s:-I!s:&~!s:-S!s:%20!s:-T!s:&!w$,!|a$!s:$!vu,!|d$!s:$!|g2!s:$4!s:-Z!s:&5!s:-\!s:&6!s:-]!s:&7!s:-_!s:&8!s:-`!s:&9!s:-b!s:&:!s:-c!s:&;!s:-e!v[3f!s73h!s73i!s7&!}#+S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2J!#6\%|Q2J!s/$}Q2I!s/$~Q2HQ1<Q20Q2G!s/$1Q2F!s/$2Q2E!s/$3Q2D!s/$4Q2C!s/$5Q2B!s/$6Q2A!s/$7Q2@!s/$8Q2?!s/$9Q2>!s/$:Q2=Q1nQ2;Q2<!#3'&c!#D]+!s$;!zd5!#Dr;W!zd3WO3S2K!s:-O!s:&L!s:-I!s:&M!s:-S!s:&!#UF-T!s:&O!s:-V!s:&!#UR-W!s:&!#UR-Y!tk3Z!s73\!s73]!s73_!s73`!s73b!s73c!s73e!s73f!s73h!s73i!s7&!#8M;S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2X!z4%2KQ2X!s/$LQ2W!s/$MQ2V!s/$NQ2U!s/$OQ2T!s/$PQ2S!yD$QQ2R!yD'W!yD5!y47!#9TG5!#Es2!#5H1b!yb3bO3S2Y!s:-O!s:&Z!s:-I!s:&[!s:-S!s:&\!s:-T!s:&]!s:-V!s:&^!s:-W!s:&_!s:-Y!s:&`!s:-Z!s:&a!s:-\!s:&b!s:-]!s:&c!s:-_!s:&d!s:-`!s:&e!s:-b!s:&f!s:-c!vG3e!s73f!s73h!s73i!s7&!yw-S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2t!z4&YQ2t!s/$ZQ2s!s/$[Q2r!s/$\Q2q!s/$]Q2p!s/$^Q2o!s/$_Q2n!s/$`Q2m!s/$aQ2l!s/$bQ2k!s/$cQ2j!s/$dQ2i!s/$eQ2h!zs$fQ2g!zs'b!#59B!zS5!#57;V!zS3VO3S2!#K]1!s:$!#K]1!s:$w!s:-S!s:&x!s:-T!s:&y!s:-V!s:&z!s:-W!tW3Y!s73Z!s73\!s73]!s73_!s73`!s73b!s73c!s73e!s73f!s73h!s73i!s7&!#F[=S2{O2S2|O2S2}O2S2~O2S30O2S31!y{&uQ31!s/$vQ30!s/$wQ2~!s/$xQ2}!s/$yQ2|!y3$zQ2{!y3'V!y33!x{7!#R]U5!#R]$!#Cu=t!#Cu>`!y~3`O3S3!#Bi-O!s:&!sN/I!s:&!#Bi-S!s:&!#Bi-T!s:&!#Bi-V!s:&!#Bi-W!s:&!#Bi-Y!s:&!#Bi-Z!s:&!#Bi-\!s:&!#Bi-]!s:&<!s:-_!s:&=!s:-`!s:&>!s:-b!v33c!s73e!s73f!s73h!s73i!s7&!z;0S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3K!zP%32Q3K!s/$3Q3J!s/$4Q3I!s/$5Q3H!s/$6Q3G!s/$7Q3F!s/$8Q3E!s/$9Q3D!s/$:Q3C!s/$;Q3B!s/$<Q3A!s/$=Q3@Q1nQ3>Q3?!{7'`!#5D@!zB5!#5B;T!zB3TO3S3!#C?-O!s:&!#C?-I!s:&!#C?-S!s:&!#C?-T!s:&!#C?-V!tC3W!s73Y!s73Z!s73\!s73]!s73_!s73`!s73b!s73c!s73e!s73f!s73h!s73i!s7&!#Tt?S3QO2S3RO2S3SO2S3TO2S3U!yj&LQ3U!s/$MQ3T!s/$NQ3S!s/$OQ3R!xz$PQ3Q!xz'T!xz1!xj7!#C1Jt!#C1>_!y@3_O3S3V!s:-O!s:&W!s:-I!s:&X!s:-S!s:&!#Cm-T!s:&!#Cm-V!s:&!#Cm-W!s:&!#Cm-Y!s:&!#Cm-Z!s:&!#Cm-\!s:&!#Cm-]!s:&!#Cm-_!s:&!#Cm-`!uw3b!s73c!s73e!s73f!s73h!s73i!s7&!yU2S3bO2S3cO2S3dO2S3eO2S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3!#mn%3VQ3m!s/$WQ3l!s/$XQ3k!s/$YQ3j!s/$ZQ3i!s/$[Q3h!s/$\Q3g!s/$]Q3f!s/$^Q3e!s/$_Q!#3O$3`Q3c!zQ$aQ3b!zQ'_!#4M>!z15!#4K;S!z13SO3S3n!s:-O!s:&o!s:-I!s:&p!s:-S!s:&!#oP-T!t/3V!s73W!s73Y!s73Z!s73\!s73]!s73_!s73`!s73b!s73c!s73e!s73f!s73h!s73i!s7&!#b>AS3rO2S3sO2S3tO2S3u!yY&nQ3u!s/$oQ3t!s/$pQ3s!xi$qQ3!#oA'S!xi/!xY7!#a]V8f0O6!#aX-3!#`Z%6O!#`Z'6Q!#`926!#`9?6!#`9@6!#`9AiO!zY2iO3S3!#J--O!s:&!#J--I!s:&!#J--S!s:&!#J--T!s:&!#J--V!s:&{!s:-W!s:&!#aY-Y!s:&!#aY-Z!s:&!#aY-\!s:%4!#aY-]!s:&!#aY-_!s:&!#En-`!s:&!zt2!s:$!#En-c!s:&!#En-e!s:&!#En-f!s:&!#En-h!s:&!#En-i!s:&9!{-$S4:O2S4;O2S4<O2S4=O2S4>O2S4?O2S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4FO2S4GO2S4HO2S4IO2S4JO2S4!#Cc&vQ4!#Cc$wQ4!#Cc$xQ4!#Cc$yQ4!#Cc$zQ4!#Cc${Q4!#Cc$|Q4!#Cc$}Q4!#Cc$~Q4CQ1<Q40Q4B!s/$1Q4A!s/$2Q4@!s/$3Q4?!s/$4Q4>!s/$5Q4=!s/$6Q4<!s/$7Q4;!s/$8Q4:Q1nQ!u}$!}/'i!#`rD!s$'!{M5!#7$;]!{M3]O3S4!#DM1!s:$!#DM1!s:$!#DM1!s:$!#DM1!s:$!#DM1!s:$!#`f-W!s:&R!s:-Y!s:&S!s:-Z!s:&T!s:-\!s:&U!s:-]!s:&!#@K-_!uc3`!s73b!s73c!s73e!s73f!s73h!s73i!s7&!#7=3S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4a!zx%4LQ4a!s/$MQ4`!s/$NQ4_!s/$OQ4^!s/$PQ4]!s/$QQ4\!s/$RQ4[!s/$SQ4Z!s/$TQ4Y!s/$UQ4X!z0$VQ4W!z0']!z0=!yx7!#E[G6!#afAh!zN3hO3S4!#_b-O!s:&!#_b-I!s:&!#_b-S!s:&!#_b-T!s:&!#_b-V!s:&g!s:-W!s:&h!s:-Y!s:&i!s:-Z!s:&j!s:-\!s:&k!s:-]!s:&l!s:-_!s:&m!s:-`!s:&!#A8-b!s:&!#A8-c!s:&!#A8-e!s:&!#A8-f!s:&r!s:-h!s:&s!s:-i!s:$!#6r%tO2S4uO2S4vO2S4wO2S4xO2S4yO2S4zO2S4{O2S4|O2S4}O2S4~O2S50O2S51O2S52O2S53O2S54O2S55O2S56!zx&bQ56!s/$cQ5!xi$4dQ54!s/$eQ53!s/$fQ5!sS%gQ51!s/$hQ50!s/$iQ4~!s/$jQ4}!s/$kQ4|!s/$lQ4{!s/$mQ4z!s/$nQ4y!s/$oQ4x!s/$pQ4w!s/$qQ4v!s/$rQ4u!{_$sQ4t!{_'h!#6iJ!{?5!#6g;\!{?3\O3S5!#;V-O!s:&!#;V-I!s:&!#ZF-S!s:&!#ZF-T!s:&!#ZF-V!s:&!#ZF-W!s:&!#ZF-Y!s:&!#ZF-Z!s:&?!s:-\!s:&@!s:-]!uO3_!s73`!s73b!s73c!s73e!s73f!s73h!s73i!s7&!#F{5S5AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5GO2S5HO2S5IO2S5!#x'%57Q5J!s/$8Q5I!s/$9Q5H!s/$:Q5G!s/$;Q5F!s/$<Q5E!s/$=Q5D!s/$>Q5C!s/$?Q5BQ1nQ5@Q5A!yw'\!yw;!yg7!#c>U6!#c>@6!#c>Af!zj3fO3S5!#xO1!s:$!#xO1!s:$!#xO1!s:$!#xO1!s:$!#xO1!s:$!#xO1!s:$!#xO1!s:$!#>g-Z!s:&!#>g-\!s:&!#>g-]!s:&!#>g-_!s:&!#>g-`!s:&!#X4-b!s:&!#X4-c!s:&!#X4-e!s:&!#X4-f!s:&!#X4-h!s:$!s7-i!s7&!{#$S5\O2S5]O2S5^O2S5_O2S5`O2S5aO2S5bO2S5cO2S5dO2S5eO2S5fO2S5gO2S5hO2S5iO2S5jO2S5kO2S5l!{<&KQ5l!s/$LQ5k!s/$MQ5j!s/$NQ5i!s/$OQ5h!s/$PQ5g!s/$QQ5f!s/$RQ5e!s/$SQ5d!s/$TQ5c!s/$UQ5b!s/$VQ5a!s/$WQ5`!s/$XQ5_!s/$YQ5^!s/$ZQ5]!{{$[Q5\!{{'f!#6tH!{-5!#6r;Z!{-3ZO3S5!#<_-O!s:&!#<_-I!s:&!#<_-S!s:&!#<_-T!s:&!#<_-V!s:&!#<_-W!s:&!#<_-Y!s:&t!s:-Z!s:&!#t6-\!u;3]!s73_!s73`!s73b!s73c!s73e!s73f!s73h!s73i!s7&!#Vl7S5vO2S5wO2S5xO2S5yO2S5zO2S5{O2S5|O2S5}O2S5~!zV&mQ5~!s/$nQ5}!s/$oQ5|!s/$pQ5{!s/$qQ5z!s/$rQ5y!s/$sQ5x!s/$tQ5w!yf$uQ5v!yf'Z!yf9!yV7!#F9J!#dn?e!z+3eO3S6!#T+-O!s:&!#T+-I!s:&!#T+-S!s:&!sv/T!s:&!#T+-V!s:&!#T+-W!s:&!#T+-Y!s:&!#?T-Z!s:&!#?T-\!s:&!#?T-]!s:&!#?T-_!s:&!#?T-`!s:&!#?T-b!s:&!#?T-c!s:&!#?T-e!s:&!#?T-f!s:$!s7-h!s73i!s7&!zA&S6@O2S6AO2S6BO2S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NO2S6O!zV%60Q6O!s/$1Q6N!s/$2Q6M!s/$3Q6L!s/$4Q6K!s/$5Q6J!s/$6Q6I!s/$7Q6H!s/$8Q6G!s/$9Q6F!s/$:Q6E!s/$;Q6D!s/$<Q6C!s/$=Q6B!s/$>Q6AQ1nQ6?Q6@!{='e!#5}F!zu5!#5{;Y!zu3YO3S6!#<w-O!s:&!#<w-I!s:&!#<w-S!s:&!#<w-T!s:&!#<w-V!s:&!#<w-W!s:&!#<w-Y!s:&!#<w-Z!u#3\!s73]!s73_!s73`!s73b!s73c!s73e!s73f!s73h!s73i!s7&!#ef9S6XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_!zE&PQ6_!s/$QQ6^!s/$RQ6]!s/$SQ6\!s/$TQ6[!s/$UQ6Z!s/$VQ6Y!yU$WQ6X!yU'Y!yU7!yE7!#fFen20010!s#$211000!s'$!sFCi233H!$qL%3i242nb!s2$4i252ex!s2$5i262cl!s2$!t?%0o").
Qed.

Lemma gz_words_range : forall fl, In fl GZ_OPEN_WORDS -> 0 <= fl < 2 ^ 32.
Proof. intros fl H. cbn [GZ_OPEN_WORDS In] in H. repeat destruct H as [<- | H]; [ .. | contradiction ]; lia. Qed.

Lemma gz_words_lf : forall fl, In fl GZ_OPEN_WORDS -> Z.lor fl O_LARGEFILE = fl.
Proof. intros fl H. cbn [GZ_OPEN_WORDS In] in H. repeat destruct H as [<- | H]; [ .. | contradiction ]; reflexivity. Qed.

Lemma gz_bytes_bytes_of : forall path, gz_bytes (path ++ [0]) = bytes_of path ++ [Z_to_bv 8 0].
Proof. intros path. unfold gz_bytes, bytes_of. rewrite map_app. reflexivity. Qed.

Lemma bytes_of_nz : forall path, Forall (fun c => 0 < c < 256) path -> ~ In (Z_to_bv 8 0) (bytes_of path).
Proof.
  intros path F H. unfold bytes_of in H. apply in_map_iff in H as (c & Ec & Hc).
  rewrite Forall_forall in F. specialize (F c Hc).
  apply (f_equal bv_unsigned) in Ec. rewrite !Z_to_bv_unsigned in Ec. unfold bv_wrap, bv_modulus in Ec.
  change (2 ^ Z.of_N 8) with 256 in Ec. rewrite Z.mod_small in Ec by lia. rewrite Z.mod_0_l in Ec by lia. lia.
Qed.

(** An open node's step: a plain return with no event. *)
Lemma open_node_shape : forall p fl mo rsp mo1, nstep (open_node p fl) mo rsp mo1 [] -> exists r, rsp = mkEffect r [] [].
Proof.
  intros p fl mo rsp mo1 H. unfold open_node in H. destruct (Z.ldiff fl open_ignored_flags =? 0).
  - destruct (open_nstep_shape _ _ _ _ H) as (E & _). exact E.
  - cbn [nstep] in H. destruct (wcreate_res_ok_shape _ _ _ _ _ _ H) as (_ & E & _). exact E.
Qed.

(** An fd from openat: below 2^31, and in the fd range c_open's fcntl needs. *)
Lemma fd_ok_range : forall v, 3 <= v <= 4096 -> fd_rangeb v = true.
Proof. intros v Hv. unfold fd_rangeb. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. Qed.

(** A byte inside the owned blocks' footprint is in one of them (the ASan tree's GzWriteB has the same lemma, [outside_fp_in_w]). *)
Lemma outside_fp_in_o : forall (O : list (gptr * Z)) a, ~ outside (fp_of gaddr O) a ->
  exists pn, In pn O /\ gaddr (fst pn) <= a < gaddr (fst pn) + snd pn.
Proof.
  induction O as [|[q k] O IH]; intros a H; cbn [fp_of map fst snd outside] in H.
  - exfalso. exact (H I).
  - destruct (Z_le_dec (gaddr q) a) as [H1|H1]; [destruct (Z_lt_dec a (gaddr q + k)) as [H2|H2]|].
    + exists (q, k). split; [left; reflexivity | cbn; lia].
    + destruct (IH a) as (pn & Hin & Hp); [intros Ho; apply H; split; [lia | exact Ho]|].
      exists pn. split; [right; exact Hin | exact Hp].
    + destruct (IH a) as (pn & Hin & Hp); [intros Ho; apply H; split; [lia | exact Ho]|].
      exists pn. split; [right; exact Hin | exact Hp].
Qed.

(** open's machine state at its openat trap ([openG_walkA]'s end). *)
Definition og_svc (fl usp P : Z) (gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m5 : mem) : machine_state :=
  MSsvc (mkR (wz 0xb8568) (wz (usp + -96)) gp tp (wz P) t1 t2 (wz fl) (wz D_iface.SSP_GUARD)
             (wz (-100)) (wz P) (wz fl) (wz (omode fl)) (wz 0) (wz 0) (wz 0) (wz 56)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0xc272c) (wz 56) fc None m5 (seg_rom bsegs).

Lemma og_svc_regs : forall fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5,
  let ms := og_svc fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5 in
  ms_svc_pending ms = Some (wz 56) /\ areg ms 10 = wz (-100) /\ areg ms 11 = wz P /\ areg ms 12 = wz fl
  /\ ms_rom ms = seg_rom bsegs /\ ms_mem ms = m5.
Proof. intros. repeat split; reflexivity. Qed.

(** The trap's node at a gz word, from the path's bytes. *)
Lemma og_at_node : forall fl usp P path gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5,
  In fl GZ_OPEN_WORDS -> 0 <= P < 2 ^ 64 ->
  (* the name's end below TASK_SIZE: the conjunct Lib/Nodes' at_node appends to its NOpen / NOpenF arms
     (the linux-process-semantics model); the users supply it from their own stack facts *)
  P + Z.of_nat (length path) < 0x800000000000 -> cstr bsegs m5 P path ->
  at_node bsegs (open_node (bytes_of path) fl)
    (og_svc fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5).
Proof.
  intros until m5. intros Hfl HP HN [BA FA].
  destruct (og_svc_regs fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5)
    as (Hsvc & Ha0 & Ha1 & Ha2 & Hrom & Hmem).
  pose proof (gz_words_range fl Hfl) as Rfl.
  assert (Hb : bytes_at bsegs (ms_mem (og_svc fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5))
                 (bv_unsigned (areg (og_svc fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5) 11))
                 (bytes_of path ++ [Z_to_bv 8 0])).
  { rewrite Hmem, Ha1, unsigned_lit by lia. rewrite <- gz_bytes_bytes_of. exact BA. }
  assert (Hn : bv_unsigned (areg (og_svc fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5) 11)
                 + Z.of_nat (length (bytes_of path)) < 0x800000000000).
  { rewrite Ha1, unsigned_lit by lia. unfold bytes_of. rewrite length_map. exact HN. }
  unfold open_node. destruct (Z.ldiff fl open_ignored_flags =? 0) eqn:Hrd.
  - split; [exact Hsvc|]. split; [exact Ha0|].
    split; [rewrite Ha2, unsigned_lit by lia; apply Z.eqb_eq; exact Hrd|].
    split; [exact (bytes_of_nz path FA)|]. split; [exact Hrom|]. split; [exact Hb | exact Hn].
  - split; [exact Hsvc|]. split; [exact Ha0|]. split; [exact Ha2|].
    split; [exact (bytes_of_nz path FA)|]. split; [exact Hrom|]. split; [exact Hb | exact Hn].
Qed.

Lemma pc_b3d58 : (Z_to_bv 64 0xb8598 + Z_to_bv 64 4)%bv = Z_to_bv 64 0xb859c.
Proof. apply lit_add_lit. Qed.

(** fcntl(fd, F_SETFD, _)'s answers: a plain return with no event. *)
Lemma fcntl_node_shape : forall fd mo rsp mo1, nstep (NFcntl fd) mo rsp mo1 [] -> exists r, rsp = mkEffect r [] [].
Proof.
  intros fd mo rsp mo1 H. cbn [nstep] in H. destruct H as (_ & _ & ->).
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)); eexists; reflexivity.
Qed.
