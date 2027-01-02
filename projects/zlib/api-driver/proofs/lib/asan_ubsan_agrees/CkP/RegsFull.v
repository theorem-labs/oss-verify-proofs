(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Frame Exec RegsEquiv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_RegsFull () := KReplay.lz_vm "#$#uC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I!ut@5Instr5instr00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3CkP8RegsFull5rfullI!srh8eff_full00!x5A3Sem4execK!sMEcore01K!tor1!toFrset!zMI4sextC!xo@9bv_conca!sNB7Z_to_bv!{B>Z01!sjA6bv_add!y7i>core!vS$_!v/$!s{h<!s{,mkK!{[M1!sRN2!sRN3!voFnd!}v<4boo!{[H5is_x!sNF2w!sKF7reg_get!u2Enot!tBG!v|O4!#4YF;branch_cond!v=G<!sV&taken!t[N5!#66Gmsize!#6bB3Sem3eff00K!sNI7!sNJ1!#3QIzext!#5Dr7!vjN6!uFJ8!z5A:bv_extract!#==?!#7/E:inval_resv!|pFlow32!v_s8!#5MhD!#5M+!uJ,!wbN7!{NHaluop!#4<Galu64!tNN8!sRN9!sRN:!tzI3!#7yH!uv%!#4{N;!sRN<!sRN=!sRN>!sRN?!{Fs!xsO@!tKs5!tKNA!#88Hul!{hI7mul_di!}:OB!sRNC!t|G6awidth00C!#?E;negb!uCE;amo_aligned!#7kI6!s|E9with!#4W%!#L,A!#Hts6!w2NDC56Stdlib6ZArith6BinInt1Z3eqb!#:K@;bv_uns!vX&!#Ck?2!u|D2!#8zhC!#8z+!wH-!v,LE!#8yHmo!|7Jamo_val!tPNF!tPHcsr!tPIAcsr_write_illegal!wpB1!{jJ3!#IM<prod!#Te-!#NI5!u0F9csr_slice!sRF!sN$_get!#E}D!#Ry$0!}yKfcsr!tOLs!#JuB5bv_or!w%J!#Bns3!#Q=sif!}myfcsr!uts!#R8NG!sRNH!}hG4ffmt!#[#Gf!#Y6C3Sem7nan_box!#WTsfset!usNI!sRNJ!#51Gfma!#51EFpu>rmode_of_field!#:g;4lan!sD=6shiftr!#\#?2I!t[D5!t[$00K!#5l@!#NvE7unbox_s!uwE6fp_neg!#4LEfp_format!u?E6fflags!wGG6fp_fma!tNE6fwrit!#7nE6accrue!{;i@!{;-!tN%!#@y;lo!#82E6c!#8[FFpu;!va%_bits!|,NK!#FuGfari!|-I6fp_add!sOIsub!sOImul!sOI!#J>PL!s{E7fp_sqr!#4LNM!vqIsgn!#B+H8sgnj_val!z`i9!z`+!uJNN!uJG9fminmax!y@I9fp_!sV%!tVNO!vzIcmp!tSI5fp_eq!sNIlt!sNJe!uGNP!uGG7fcvt_ty!#coB!#>4-1!sQM2!uNE:fp_convert!xHIof_in!sRJto!sRMencode!#T,;3fst!#Iz+6Floats9Spec!s1$:spec_float!y4G<round_scaled!#UI<andb!#85;7testbi!uUF8int_wrap!#9%<sub!#?:Al!v9=snd!zWNQ!|xImvdir!zVI!t#&R!v$Ffp_clas!#:gNS".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition rfull (R : bvmap 5 word) : Prop :=
  exists x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
    R = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.

Lemma rfull_mkR : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
  rfull (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
Proof. intros. unfold rfull. do 31 eexists. reflexivity. Qed.

(* [comment removed for export] *)
Lemma rfull_set : forall R (k : reg) v, rfull R -> is_x0 k = false -> rfull (bvmap_set k v R).
Proof.
  intros R k v (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20
                & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & ->) Hk.
  destruct (reg_of_nat k) as (n & -> & Hn).
  do 32 (destruct n as [|n];
         [ first [ discriminate Hk
                 | unfold rfull; do 31 eexists;
                   lazymatch goal with |- ?L = _ => let L' := eval vm_compute in L in change L with L' end;
                   unfold mkR; reflexivity ] | ]).
  lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition core_full (c : core) : Prop := rfull (c_regs c).

(* [comment removed for export] *)
Inductive eff_full : eff -> Prop :=
| FullDone : forall c, core_full c -> eff_full (EDone c)
| FullIllegal : forall c, eff_full (EIllegal c)
| FullDefIllegal : forall c, eff_full (EDefinedIllegal c)
| FullEcall : forall c, eff_full (EEcall c)
| FullEbreak : forall c, eff_full (EEbreak c)
| FullFault : forall c, eff_full (EFault c)
| FullLoad : forall n a k, (forall v, eff_full (k v)) -> eff_full (ELoad n a k)
| FullStore : forall n a v k, eff_full k -> eff_full (EStore n a v k).

Local Ltac core_tac :=
  unfold core_full, rset, fset, with_regs, with_fregs, with_pc, with_fcsr, with_resv,
         accrue, fwrite, inval_resv in *; simpl in *.

Lemma core_full_rset : forall r v c, core_full c -> core_full (rset r v c).
Proof.
  intros r v [R F p f s] H. core_tac. destruct (is_x0 r) eqn:E; simpl; [exact H| apply rfull_set; assumption].
Qed.
Lemma core_full_fset : forall r v c, core_full c -> core_full (fset r v c).
Proof. intros r v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_with_pc : forall v c, core_full c -> core_full (with_pc v c).
Proof. intros v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_with_fcsr : forall v c, core_full c -> core_full (with_fcsr v c).
Proof. intros v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_with_resv : forall v c, core_full c -> core_full (with_resv v c).
Proof. intros v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_accrue : forall fl c, core_full c -> core_full (accrue fl c).
Proof. intros fl [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_fwrite : forall fmt r v c, core_full c -> core_full (fwrite fmt r v c).
Proof. intros fmt r v c H. destruct fmt; apply core_full_fset; exact H. Qed.
Lemma core_full_inval_resv : forall a c, core_full c -> core_full (inval_resv a c).
Proof.
  intros a [R F p f s] H. core_tac. destruct s as [r|]; [destruct (Z.eqb _ _)|]; simpl; exact H.
Qed.
Lemma core_full_if : forall (b : bool) c1 c2, core_full c1 -> core_full c2 -> core_full (if b then c1 else c2).
Proof. intros [] c1 c2 H1 H2; assumption. Qed.
Lemma core_full_mk : forall R F pc fc rv, rfull R -> core_full (Core R F pc fc rv).
Proof. intros. exact H. Qed.

Local Ltac solve_core HR :=
  repeat first [ apply core_full_rset | apply core_full_fset | apply core_full_with_pc
               | apply core_full_with_fcsr | apply core_full_with_resv | apply core_full_accrue
               | apply core_full_fwrite | apply core_full_inval_resv | apply core_full_if
               | match goal with |- core_full (match ?X with _ => _ end) => destruct X end ];
  apply (core_full_mk _ _ _ _ _ HR).

Local Ltac full_struct HR :=
  repeat first
    [ apply FullDone; solve_core HR
    | apply FullIllegal | apply FullDefIllegal | apply FullEcall | apply FullEbreak | apply FullFault
    | apply FullLoad; intros ?
    | apply FullStore
    | match goal with |- eff_full (match ?X with _ => _ end) => destruct X end
    | match goal with |- eff_full (match ?X with _ => _ end _) => destruct X end ].

(* [comment removed for export] *)
Local Ltac unfold_exec :=
  cbv beta iota zeta delta [exec rget fget fread c_regs c_fregs c_pc c_fcsr c_resv
                            with_pc load_val store_val exec_csr resolve_rm frm_of].

(* [comment removed for export] *)
Lemma exec_full_core : forall R F pc fc rv sz i, rfull R -> eff_full (exec sz i (Core R F pc fc rv)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RegsFull ()) [] "#%rzp%1p%2p%3p%4p%5p%6p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=Q!sq&!sI$?O1S1@g003LS1AQ1=O1Q1=g003nS1Bg004Zf6O1Q!s2$5fS1Cg0077S1Df3f0g007^S1Ef8f7f6f5f4O5O3O1f1!t3$5O1S1FQ!u10!uJ$G!u&%HO1S1Ig008GS1Jg009XS1Kf1g00:?S1LQ1?Q1<g00:j!s1$H!sn-1!up+M!s,%N!t]$;RS1OQ1Ng00<8S1PO2O5O3S1QQ1Ef;f:g00<VS1RQ1<f9f6O3S1Sf8f7O5S1TO3g00=;S1Uf1Q1QQ1Tg00>PS1Vf;f:Q!sP%f4O6S1WO4O2Q1CQ1Df6g00?cf1f0O2!t5&f9!s{'XO3O1ei203immpB0120i212rd!s2$1!s\'FQ1IQ1JQ1Kf1Q!tm&Q1QO3S1YQ1TO3Q!tc%YQ1TQ!tL4@O!sn'!t=%!t6%!t04!wN%1Q!wF'ZO1!tB,S!u1&!tL,LQ1ZQ1<f0O3O3S1[!uI'\!t\+SQ1\Q!v<'[!v<'!tk2A;!tkH!tn%NO1S1]!td&2!tZ&;f8O3S1^Q1Ef=f<g00AgS1_Q1<!sG%g00BLS1`!zx%BlS1af1O1g00CTS1bg00D9S1cf=f1O2n010!s#$20000S1d!u_$N!u_&S1e!xt$DcS1f!t%%EHS1gO2O3S1hf:f9O5S1i!uy%2Q1^Q1iQ1Vf=f<Q!sF%f6!uy08g00Emf2!ua$3!u9&!y:%O5S1j!v2-i223rs1!s3$2!v?&!s^&g00FY!vF-!x6%!{a&k!x6&Ef?f>Q!u~'GKf3!s3%Q1af2O1Q1bQ1cf?f2O2S1l!v#3m!sS,1!sS-1O2S1n!sS3oO3!wc&=!v^$k!y?+!s='f:O3S1p!s_3qf<f;O5Q1V!t{%!s6$f8O6!vO+:g00H:f3!uq&4!uN&!vU%O5S1r!vQ033rs!vK%3!vW%i241c!s1$4!sk,g00HfS1s!uZ$!vd%]Q1s!tA$sg00IRS1tf0g00J:S1u!w#$8O1S1v!uF%!vg7Bf2!ye3!yb,1O3S1wO3S1x!ww$vO1S1yg00JbS1zQ1Kf4!sz%f5!s[$v!z?+{g00KJS1|!s;/}i253sgnn01125!t=,EfCfB!w9&Af>O3S1~f@f?O5S20O3O1i261v!v+$6O3Q!uP&9O1S21Q!ti%21O1S22Q!td621!tO'23Q1|!s6/4!tX2!t<%!t70?!t/$@!t#71?!so+5Q1|!s6/6!t#E<!t#$=!t#'f!sK3i272sz!sn$7000401!s$%O1f4g00L5S27Q!xH5!{\,A!{\$28!xK3eO3S29Q1y!tI&!|n&f4Q1{Q1}!u01S2:Q1EfBfA!wf&@f=O3S2;f?f>O5S2<O3S2=!u,'!s|$JQ2=Q1Uf3Q2:Q2<Q1V!sf$!sZ%f;O6S2>O4O!{V%6O4Q27Q21Q29Q!x/+!tb,23Q!wm3S2?Q!tF%@!tF+22!tF$@!tF&?Q2<Q!t451?Q29!x<,!t4-5Q!wz3S2A!t4&B!uT,@!t4$B!t4&A!t4:<!t4$!xI'3f0!so&C!so,=!so$C!so$!sF$!sn2i281m!t_$801!xk,!#3d%<g00MFf!~y,5Q1EfAf@!#3j$O5S2D!#:E2!#72%i296signe!#=R$9i2:3sz!sI%:!sx1s!#3k4Q!#3f%N2S2E!z<63!z<+@f3!#3^4wO3S2Fg00NZS2G!#:8$OCS2H!sq$!#4K4@!#4K4S2IO4Q1zg00OaS2JQ2FQ1Ef@f?!z_&>f;O3S2Kf=f<O5S2LO2O1S2MO4Q2E!y~$FQ!tJ$Q2H!s5$IO4Q!sE'1?Q!tn$PNS2NQ2IO1!sA,<!s`$I!s7$!}M83g00Q6S2O!v7-m!|~&P!tB,1vQ1o!u:$Q2JQ2P!#;9'p!#8j%2QO2S2RO1S2S!y=$Rg00RGS2TQ2PQ2Q!#9m'p!#9m&S2UO3O2S2VO5Q2O!uM$P!u\0!t@$2SQ!sH'1?!sH$NQ1oO1S2W!sB0<!td$o!s:'!zE<:g00Sb!#;'-r!z433!z:-:!#:h/TNS2X!yx-!#Ac$g00U:S2Yf3Q1o!vZ&ZQ2Q!#@9&!s3$Q2U!#@&,:g00U!tTA!{b+;2op!s2$;!sV-!tU,!#?z$MO1S2[!#E,'2Q!t]+|Q2[!#D{+2\!tg/\!tg8VN!tg5i2<5shamt!tX$<!tp/!tj>F!t]5!|?'0!#@x,0!|?5]O3S2^!tz/^!tz8W:!vc:3!tq@!x13Q!#Lb,WfS2_g00XN!z&$dO1!#?C&?!vc%O3S2`!#D~%Q1^!#E#%2a!ty+`Q2a!#Eq'^!#Eq&S2b!#Et1Y:!#Et+j!xn:!sH+!vt7!u+'Q2_f3Q2WQ1|Q15!tw0c!vb/c!vb8Yf!vb:!xUU!t_42NQ2]O1S2d!t]%e!t]/e!t]8ZR!xAY!{o%7O1O1S2fQ!s%%!tm,EfAf@!#6n%?f<O3S2g!#9o&hQ1V!sE$!s9%f:O6S2i!td+<g00[>!#9_/!#:J-!}`+=4suc!#G$$=i2>4pr!#:P%>i2?2f!#Q<$?!#:O0!zG-2aQ2b!y70[j!y7Mg00\VQ1Ef7f6!u]&5f2O3f4f3O5S2jO!#5Y&2g00]g!sQ&f5!sG'k!t/$g00^SQ!sT2_dQ!sE,`PS2l!xi4g00a<S2mQ1<!~H%2]O4S2n!x^/n!x^8af!x^X!tR6!z=-mQ1?!z@&dO4O3S2o!tX/o!tX8b!z8Xg00c>S2pQ1`!#LS'g00ckS2qg00dIS2r!#HS&!#5P0A!#5P4O2O1!so'C!s+$!#@K$e7S2s!#K<%!#Ak$O5S2tO1Q2pQ1tf6!#Io&!#?w4C!#?w6u!#E$$g00e_S2vg00fKS2w!sc$!#AO4D!#AO4O2S2x!#J}$25Q1EfDfC!z5&Bf?O3fAf@O5S2yO3O2!#J@+S2z!#Jh%2u!#EE%2vQ!sp&f0Q!sV5{i2@2wdn0112@!tL$101!tZ01O1!vB$fmS2|!#Ip%!#E,$O5!v?&C!vE&0Q2zQ2{!ss1O1f5!#H8%!#KY5B!#Wb52}!#H_%2vQ!vS%2uO2S2~!#Hp$25!#M-$2S30!#HV130!#HV%5Q20Q1V!#PT$~!t}$<O6S31!#Hh6}!vI-~!#Hn'!t1&2!#Hp132!#Hp'0Q!sv1i2A1a!us$A01!us%i2B1b!s9$B!s9$001pB212B!#5R,h!#5REC2rl!s2$Ci2D2aq!s2$Di2E1w!s1$E!si1!|<0Q1FQ2qQ2rf5!wH7C!wH5!|58Q!|0%!zI$fBfAO5S33!sN&tQ1A!{C%fAg00hjS34g00iGS35!#AT$2S36Q!s3$!tR,4!tR+Ff4!xt437O2O2g00j1S38i2F1xi2G1rn10112F00021112G00!z<%Q1ti2H1kpB112Hf7!#I3%!|~6E!|~5S39Q2N!~>7E!~>63:O1S3;O3!#I|%39Q3:O3!{^1!#Uv+bQ!~a$jQS3<Q1=O1S3=!vi&!~2&Cf@O3S3>!vv'?O2S3!s9$AO1S3B!#47'7!#47%39Q1@!uX&37f0!t;&5Q1gQ2vQ!t-%FfE!t-&DfAO3S3CfCfBO5S3DO2S3EO3S3FO1S3GO4!{&%S3H!#W2'39!}0$!uW%7f0Q!sM/I!ud3i2I2ok!s:$I!#3M<Q!#3H$!yX&f@O5O1!yQ,@Q34Q!y=+39O2O2Q38!x_6!zZ5!xp&!xk&8!v9+!xD0!xq,F!xq7JO1O3S3K!uk+Q3JO3S3L!xG85Q1bQ3EO3O1S3M!wh+8!wh'7!wh,!tO+5!tO+Gf5!tO5N!x7+6!x70GfF!x7&EfBO3S3OfDfCO5S3PO2!tO%Q!wb'O3S3R!x1'7!x1-Nf0Q!sM1S!#8D3!x'-!wu%!#8'+!v{,0Q3KQ!v343MO1O1f7!#PY%39Q3;Q3BQ1JQ3AQ1U!{o%3@g00k3S3TQ3=Q3?Q1V!{m$!{a%f>O6O3O4O2S3U!#Q0'!|l$Q3BQ3U!#Q0%!#6]'!#9t13RQ!uK3!ta%7!ta'H!w[$O!|E+3G!to$FQ1U!|K%3EQ!tj&DQ1V!|Q$!|E%f?O6S3V!tm'WO5!#9=139Q3I!w6$O!|A-Q!sP/!u31!#8e,1!#8e&!#8y=>g00lM!#E#$!#88%6Q2t!#A}>C!#8u$!#8p%!s`0g00m9!#8wPE!#8wPGfF!#8{$!#>e'!#4m+!}H6G!}H7X!|R6!#9++H!#9+6Yg00meS3ZQ1?f9f0!~_:H!t=7[O1!#Y|$!~=$25Q2JQ3YQ1EfHfG!}8&FfCO3fEfDO5S3\O2S3]O3O1O4i2J3ol!#KX$JO3S3^!}<'X!}<-YQ3ZQ1<!th$3[!t<,f0Q!so'!sh,_!#BuB!#6N%!w/&fB!#Bp53^Q!sn3O1f6!#Bp2!#;7+F!#;76`!#9e,X!u9$?f8!v{2!si,G!si7aO1O4S3b!#;^'!v~&XQ3PO2S3cO3S3dO1S3e!uz'!}c-XQ3bQ3e!}d$d!#3U$25Q3cQ2T!si%Q1VfGfFQ!#5r$f@O6S3fO3S3gO4O2!}d5`!w[-!uH%<!uH$3aO4S3h!#kK,!th%iO1S3j!th,!~F+XQ3hQ3j!th$i!th$!sZ$Q!tG3!~[<!~G3@g00nO!#PJ&!}g&7Q33!~IL!s+$;!sh3g00o;S3k!#Rt'g00ogS3lQ3kQ1`f3g010[S3mQ2q!~X&O1S3nQ3!#qU$;0003!xA%!#z|$!#M^311;Q2DO1S3oQ1Ag011cS3pg012CS3qQ3qO2S3rQ1tg012aS3s!yJ$3pQ!sC$!zn%!w>%7g013MS3tfA!#T-$S3uQ1`g0149S3v!u$&8Q!t{+6!t{%wQ3w!t{3g014bS3xg015NS3y!sy%!si$=f8!z~,6!z~+Df6!z~5zg016:S3{!xd$uQ3zO3Q!#}D$3uQ1f!s/$zO2!#AP%!tO,1O4Q2yO2Q2yi2K6writes!sJ$K!}H&!#u$%L1pi2M2loi2N3lenn200112L00012112M12Ng016^S3|Q2hO1S3}!#AS1L00!#3+4g017!#j1&!#yg$O5O1S3~Q3s!#8-$AQ3rO1S40!s1%!xC$!s/%tf0!wg88Q3tfB!wb&41Q1`Q!w]+9!w],!#[v$42Q42!w]3Q3xQ3y!sj%!wS&9!wS,7!#9m,7!wS443Q!wN%41Q43!wN+41!wN&43!wN:3?O2Q3?!wD5!w27Q3|Q2<O1S44!w,5O!u,$r!v;-C!vG89Q3tfC!vG'5!vG0:!vG,8!vG%6Q46!vG:C!vG-:!vG,8!#7_,8!vG57!vG'5Q47!vG,5!vG'7!vG;DO2Q3D!vGI!v&%!up%JQ1Kf:Q3tfD!uk'8!uk0;!uk,9!uk%9Q49!uk3S4:!un&D!un-;!un,9!#9d,9!un5;!un'8Q4;!un,8!un';!un9S4<!#:,$4=Q3P!ut1S4>!#]x$:!s|$>g018WS4?Q4:Q!sU$g019jS4@Q!sk$Q3fO3Q3fO5O4O2i2O2!#vR%Oi2P1z!s1$P!vA$2!vr+1!vr%P12P!sF$Lf0O1g01;DS4A!~Q%4Bi2Q1o!zO%Q01!zO+pB212Q!#9N=:g01<U!#_j4i2R3csr!t?$R!#9O3!#aK-!#92,Q!#9,+!x>&34Q35Q15f1O2Q1PO2O1S4CQ4C!#93GQ3o!#3y'Q!#8g>Q3u!ye08!tM36!tM-DQ4D!|]:!#8S1!#lH$<f6O3S4EQ!#84'4E!#8444E!#84@!#3dJ!#7cGQ!#7M+!#7EO!#7:9!vE+7!vE-FQ4F!#7EH!vE'7O3S4G!#7',G!#7'5G!#7'g!#6{`!#6p9!u}+8!u}-HQ4H!#6{H!u}'8O3S4I!#6a,I!#6a5I!#6ay!#6V9!uQ+9!uQ-JQ4J!#6a4K!#6a8!uT'9O3S4L!#6G,L!#6G5L!#6G:M!#6G%N!#6G5O!#6G-OQ4?Q4KQ!sP$Q4@Q!sa$!#6=0!#67$!#62LQ4B!#5xY=A!#nd9Ri2S4u!$F+&S!#5y8g01=mS4P!#5~+4PQ1C!s+$!zU$!#R]$RQ1<Q2I!$-}$4Q!#mD&1>XS4Rf4g01??S4S!u@$2hO!$8744QQ1=Q1zQ4R!#lG$!sK0i2T3fmt!u`$T!w<&1O1f3!#O\&!$,`$!$&+%4T!#k5%4Rf3Q!tD'LO3S4U!#j~14Ug01?iS4V!sP/Q1Vf@f?Q!$00$f9O6S4W!#k/54T!u',3f0!t2&X!#k#14XQ4V!sF&Q!sn1i2U1f!uL$U!#[H'!x$,A>!x$:!#ww/!s+$T!sP-!ws:!#^--!$1}&Q2NQ1lO1!#fw'2FQ1l!{e&!w/+Q2!#^I$3!$/|0cf>f1O2S4YO1!$0&44Y!$0&/!uV8j!uV@!#Oz-T!zP0BVS4Z!u^-!s%%!$GT'!$P>$4[O1S4\g01CBS4]Q35Q4[f0O2S4^g01D3S4_g01DQS4`Q35Q1?fBO2g01E1S4a!$Qw$4bO2Q4a!s|$!t#'O1S4cO2O2!#Ox$EOS4d!#K9$4d!#:g%4d!#:g3Q4ZQ3rf9g01F9S4e!s?&4PQ3qf8!tN%g01FYS4f!#D2$6O2S4gO1O2!#gf%4gO2!w_-000S4h!sh1Q!sc'4O2S4i!sc/i!sc5jO4Q!tX,hg01GCS4kg01GlS4lf8O1Q4jO2S4m!sP0kQ!sC'hO2S4nQ!sp2nQ4m!#Uu%;!$8N-S4o!v1%g01HXS4p!#S?$ICS4qQ4lf:O1f2f1!uI&:!uI0If7O2S4r!uI/r!uI3!$%Y$zg01IlS4sf<f;f1g01JUS4tf0Q1EfLfK!#^6%JfGO3fIfHO5O2S4uO4O1i2V2fl!#70%F00012012612Vi2W2a'i2X2z'!sF0112W12XQ3|Q3PO1S4vi2Y2md!#=z1Y!#=z%4dQ4o!#>$@!s4%!v<$Q!v7%<O1f4!v7+<!v70Kf9O2S4w!v7/w!v7:Q4sf>f=f1Q!v,'NfM!v,&LfIO3fKfJ!v,%xO4!#=N'!v#0!us7!#=b,!u#%=O1f5!u#+=!u#0Lf:O2S4y!u#/y!u#8!v#'O2S4z!v5-C!vA/!#AQ$4sfAf@!uO-QfP!uO&OfLO3fNfMO5O2!uL;!u8'4pQ1JQ4sfBfA!st-RfQ!st&PfMO3S4{fOfNO5S4|O2S4}O4g01K>S4~!s_'}Q4@Q1O!~4%LUS50!~B+M2S51Q4|O1O2g01M[S52f0O1O2O2Q4|Q1V!t>$!t2%fKO6O3O5!#9&%Ui2Z2z!#8B$Z!#>v10!#>v'UpB212L!sL$!#?JE!sR+G!#?P$AQ3DO1S53!#?X1G!#?X&!#`f+1NI!#`f:i2[2r!#?B$[i2\3rs!#7w$\!#8'3!#:a%!s+$!#`s51O5S5!#:u-FQ4\Q4]Q4^Q4_Q!#7d'@O2Q!#7W$!#7E&Q!#7@A!|r%54Q4zf8g01ObQ4lf7!}_%!zy$7!zy0Ef5O2S55!zy-55!#6V356!sc:4O2S57!sc/7!sc58!yb$PK!tX,56Q!s<&Q4!s<8]!s<4!#6z559!|6&9f8!{@'3\O2S5:!{{;Q3|Q3?O1S5;!#4|<59Q!}SF;f:!|]-JfI!|]&HfEO3fGfFO5S5<O2S5=!}YL<f;!sz-KfJ!sz&IfFO3S5>fHfGO5S5?O2S5@O4Q4~!sZ&5@!}T+Q!}O'Q51Q5?!wc$!}E-5?Q1V!t&$!sv%fD!}E1!|k8!}?9!|k+2yO1!|hB>g01RF!#uq=[!|SB!s`1!|I+!|F8<!|FYg01S2Q4lf6!|>-6!{Y0A!{Y%A!{Y/A!{Y3O3S5B!y=&8f7!xA'2y!#7T<!#Vh4!zO/B!zOG:f9!{l+DO2S5C!z6L!{2-3PO2S5D!yr%!s>%5D!yr93P!yr3!#Oy%!ycbL!ycD:g01S\!#H99[!yY5!#H9/TH!#H60J!xW$vf3Q4Rf2Q4Sg01U5S5EQ1?f4!xf&@f1O2S5FO1S5G!s:+0O2S5HO1S5IO4O1S5JQ2hO!so&5EQ1<f4Q5FQ5HO4S5K!sC$!yA1Q4Pg01U`S5L!tU&0!#OJ&!sg$?f5!z8+2O2S5MO1Q4fQ28O1O4O1Q2<!t>%3!t>&5Q5MQ28O4!s@$!zV21f3Q4Vf2Q!tw$Q2iO4!s6&K!s6'!#LI0!$I7-1W0!$:c;!}m=!sX-g01W\S5N!wE/g01XLQ4lf3O1Q5NQ1`f4Q38Q3m!#8?'!vF'Q3qf3!z<'G!}5,F!#9h4O!sU3I!sU,H!sU5PO4!|oG7f6!|4+?O2S5Q!|oL!~d%5C!|e%!s4'!|e:D!|e4DQ3VO3S5R!|hS!x+-Y8!x+dYdS5S!|K05SQ3pQ1`!#FQ$5Tf4g01ZQ!x?+OQ5PO3g01[9!s:6a!s:2!xa+3!#=x$Q5T!t,+!w[&!s2&tf!$6D,`Q1=f1Q1gQ!$Bf%6!xI,UQ5Q!#`>,!wl5!sw&J!#i/$5UQ5C!#^7$!s3&Q5R!#X,'!w;%B!w;9B!w;7\I!w;d]5S5VQ5V!#;6>>!#;6M1A!x0$t!sy$AQ4PO1f7Q3<!s0$!s-<2w!#4X$]cO2S5W!s6+^NO2S5Xi2]1!#]b$]00060!s#-S5Y!tB-Y!#<^1_9S5ZQ4l!#8K$lf1O1f2!}t&0!#EC16O2S5[!#<h-[!#<h34!}b&3f9f1Q!#D7=1A!ye&3qO2S5\!v0,5\O1S5]f7Q2wQ5\Q4e!sM%Q3mQ4a!%,S$5^O4O2S5_!sJ48Q!sB'`!sf:;O1S5a!sJ%b!sf7!sB&cQ3<!t[&dQ5d!v|9!u;+!#@[6_fS5e!|r&f4f1!vp&!$Hm,!#z8+H!#z84O2!#Si'5!#E;$!#FH;i2^4bits!{{3512^Q!#H:3L00i2_2sf!s>2_01!z]86!z]D5WQ5X!v@:!xA$!sx&5]f8Q5_Q5`Q5bQ5cQ!vy[`RS5f!vy1!#9i0!#]M&8O2S5gO1O2S5h!zv'gO2S5i!zy25!#5$%!#|/&34f2Q5^O!$Z3,1OQ1?f1O2O3S5j!s5$<!#@#$k!#|K15lQ5=!#5O31!#X?/!wlEQ3|!#IR,!wn-0i2`2d!x-3`01!sX$0!sX4!#FK-!~m&O!xZ+C!xc+!#4M99!xn_S5m!x&/Q!#3u34!#3u'5hQ!w\4!#3W+!{hA!y}39!y}eQ!}s,6!}s7:!}s+Jf:!}s@=f1Q!#aE$S5n!u47!y$84v!#{C5!}hI8!}ho:!viKS5o!vl?f!vl1!}f7If:O2S5p!}f%q!}f'pO2S5r!}f:=Q5lQ4u!|{P!vy7Q3|Q3D!|{7!|u5!#QV&5m!|[@!{^<!u|$!{^,qQ!uT44S5sQ!yC9!wf3;!wfMt!{TD5O1f8!{T7<!{T+Lf<!{T>7f?f1Q!#fl$S5u!{TL3|Q1EfIfH!#Yj%GfDO3fFfEO5S5v!w]4!{r8!w]+s!#Jn@!te9!#JT5!#f~-OfN!ti&MfJO3S5wfLfKO5S5xO2S5yO4S5z!#J}$@f1Q5y!#[X9x!{C%{!#[[/xQ1V!t0$!s|%fHO6S5|!#Ty$i2a2f!#Ey$a!#K=Hi2b2f!#uI$b!z1$5oQ5]!yN'C!yW+f!#5TD6O1f9!x~7=!x~+Mf=!x~;5z!#la?!xp45<O1S5!$1k5!#bi$\!t}-C!u1D7O1f:!u17>!u1+Nf>!{1>9!#kx/PfO!xn&NfKO3fMfLO5O2S5~!#o?A!u\0!#Lc&!$,{$!y{%g01a>Q!#uX$g01ajg01bGS60Q4pg01bo!sB&f;Q38!#ul+!sl$g01c^f1g01d<g01d]!ue5?!ue+Of?!ue62S61g01eHS62f0Q4a!#z5$2!zX$62Q!sD%e!s?'f!sZ$Q6!$S200Q1PO4O4S63O3O2S64Q4tg01fEQ!u>$Q63O3S65Q!|<$66!#T8&@Q64Q66!|:0!|&$Q65!|',!{q'!{e%!#Om71!#Om'!$-b/AQ5vO1S67!#]i1!$-j+!s>1U!$-n%Q!#Q$$!|L%!#AiC!#75%t!#;EG7!#;E;Jf;O2S68!#Mz,68!#Mz3!#;?&>Q5l!z\+MfL!z\&KfHO3fJfIO5!$c@$!#;\K3|Q3\!#6h6!#;v4_!#E#&PQ5t!#3bUf!#9b&9!v'-5!v'0Lf=O2S69!v'/9!v'<@Q5lQ5y!#HAP!#3odf!#5z&:!u>-!#i%0Mf>O2S6:!u>/:!u><A!u>$~!u>O!#3Y,!t^%7O1f;!t^-!#s<0Nf?O2S6;!t^/;!t^6!#_xB1KfDQ!#MA'4!#MA$5jQ!#Lz2!za+SfR!za&QfNO3fPfO!za?!#<}01KfE!t<,5!t<<S6<!t?+TfS!t?&RfOO3S6=fQfPO5S6!wX$?!#\W$EQ6<Q6?!#=D86>!#aC26>Q1V!t%$!su%fM!$jo&!#<^$!s+$O!#4K8!#k91!#4wN!#4o<!#4W-!#|N2U!#5<G!#li+<!#liC<g01fb!#_<;!#lk/i2c3sr!%2m$ci2d3ds!%<+$d!#_J1gNS6@Q!#c_+JQ6@!#m%%PQ3vf2Q!%[o$!%/C'!$8:%0O2S6AO1O3S6B!%/D%Kf1Q6A!s3$!{9-1!#i9%vf2Q4Rf1Q4SQ2dO1S6C!s^%!s;$2]!s^3000i2e3di!#Hn$e!ss&1Q6@Q5L!tu&!t%'!tL$2!tu1n!$:i$LO3S6D!sF&n!s6&E!to8!#on'!$fx/!$m:%5F!{U3FO1!$?2&6G!sa%6F!s6&H!u@1!u91!#nL$PQ!#o`,6DQ!tc3O1f2Q1Uf1Q!w$$Q2UO4!s6&A!s6'!sX$!#nr&0!sz3GQ!tV3!#bB$Vf1Q!wD$!sz%!s6$!wG$!sz51!s41!%4a-1h;!#t69!#fY4e!sP-!z'/!ys%OQ1<g01hgQ4lf2O!$31&2!#6;/!%&F$6I!#6;-I!#6;32O2S6JQ!%AG&1Q6!%:z&!%A5/1iR!t^&!%:|0!#v:0!sH&i2f1!#Xk$f000S21121120!s-33!s-%212041124!s1$312051127129!sE07!sE+4112;!sB0!s4+<!s403!t02!sM;5112?12>12=!s:%!s^-000!sb13!sb5E12D12C!s:%6!s731237!sY%!s=3!sp0R!s4,S!s4&T!u40T!uw+!su&!sE+312\12[6!s=5[!sm0[5!sH3!s7Id12c!sj+4112e!sH+3!t-,i2g2H!$[x$g!s+$f!s+$7i2h2r!%_C$hi2i2f!#6d$ii2j2p!s2%ji2k1F!s1$ki2l1!sl%lo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section WithSegs.
Variable segs : list Segment.

Lemma interp_eff_accesses_full : forall t, eff_full t -> forall m,
  match interp_eff_accesses segs t m with
  | MachineOk r => core_full (fst (access_value _ r))
  | _ => True
  end.
Proof.
  intros t H. induction H; intros m; cbn [interp_eff_accesses access_value fst]; auto.
  - (*                port727: a declined load is MachineUnmodeled on the vvar range at 727298f3, as in Lib/RegsEquiv *)
    destruct (ov_read_bytes segs m a (width_bytes n)) as [bs|]; [|destruct (range_meets_vvar segs a (width_bytes n)); exact I].
    specialize (H0 (bv_extract 0 n (le_bytes_to_word bs)) m).
    destruct (interp_eff_accesses segs (k _) m) as [r| |]; cbn [access_value] in *; auto.
  - destruct (store_ok segs m a (width_bytes n)); [|exact I].
    specialize (IHeff_full (write_to_mem m a (Z_to_le_bytes (width_bytes n) (bv_unsigned v)))).
    destruct (interp_eff_accesses segs k _) as [r| |]; cbn [access_value] in *; auto.
Qed.

Lemma decode_exec_accesses_full : forall ms w, rfull (ms_regs ms) ->
  match decode_exec_accesses segs ms w with
  | MachineOk r => rfull (ms_regs (access_value _ r))
  | _ => True
  end.
Proof.
  intros [R F pc svc rv fc m ro] w HR. cbn [ms_regs] in HR.
  unfold decode_exec_accesses. destruct (is_ecall w).
  - cbn. exact HR.
  - destruct (decode_any w) as [[i isz]|]; [| destruct (is_defined_illegal w); exact I]. cbn [ms_regs ms_fregs ms_pc_val ms_fcsr ms_resv ms_mem ms_rom].
    pose proof (interp_eff_accesses_full _ (exec_full_core R F pc fc rv (Z_to_bv 64 isz) i HR) m) as K.
    destruct (interp_eff_accesses segs (exec _ i (Core R F pc fc rv)) m) as [[[c m1] acc]| |]; cbn in *; auto.
Qed.

Lemma step_accesses_full : forall ms, rfull (ms_regs ms) ->
  match RiscvSemantics.step_accesses segs ms with
  | MachineOk r => rfull (ms_regs (access_value _ r))
  | _ => True
  end.
Proof.
  intros ms HR. unfold RiscvSemantics.step_accesses.
  destruct (fetch_word segs (ms_pc ms)); [apply decode_exec_accesses_full; exact HR|].
  destruct (fetch_word_ov segs (ms_mem ms) (ms_pc ms)); [apply decode_exec_accesses_full; exact HR|].
  destruct (fetch_tail_any segs (ms_mem ms) (ms_pc ms)); [apply decode_exec_accesses_full; exact HR|].
  unfold fetch_failure.
  (*                port727: a pc in the vDSO text is MachineUnmodeled at 727298f3 (08b1429); split every test, as in
     Lib/RegsEquiv *)
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; exact I.
Qed.

Theorem step_rfull : forall ms ms', RiscvSemantics.step segs ms = MachineOk ms' -> rfull (ms_regs ms) -> rfull (ms_regs ms').
Proof.
  intros ms ms' HS HR. pose proof (step_accesses_full ms HR) as K.
  unfold RiscvSemantics.step in HS. destruct (RiscvSemantics.step_accesses segs ms) as [r| |]; cbn in HS; try discriminate.
  injection HS as <-. exact K.
Qed.

Theorem msteps_rfull : forall ms ms', msteps segs ms ms' -> rfull (ms_regs ms) -> rfull (ms_regs ms').
Proof.
  intros ms ms' H. induction H as [ms|ms ms1 ms2 [_ HS] _ IH]; intros HR; [exact HR|].
  apply IH. exact (step_rfull _ _ HS HR).
Qed.

End WithSegs.
