(** * ZReproQ6W — Q6: the shared body walk (plumbing layer).

    OWNER: model-rt lane (zlib z-repro campaign, 2026-08-20).  The
    wrap-agnostic block-loop walk both face assemblies consume,
    HYPOTHESIZED on the residue Props (Q6HuffResidue) per the settled
    factoring: provable now from the landed legs; stage 4 discharges the
    residues later, making every consumer unconditional with no rework.

    This file builds bottom-up: iterate/loop composition, the step
    reduction at M_TYPE, the TOTAL case analysis of a TYPEDO trip
    (extending the landed zr_typedo_sound with the starvation-leave
    shape), the copy-loop sub-induction, then the walk with its two
    committed entries (M_TYPE primary; wrap-0 M_HEAD for the raw lane).

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn InflateFast Inflate DeflateSpec
  StoredRt.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import
  ZReproQ6A ZReproQ6B ZReproQ6C ZReproQ6D ZReproQ6E ZReproL0E ZReproQ6I.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import Q6HuffResidue.
(* amendment #10, q7-decode as TL-confirmed carrier, 2026-08-20; owner
   (model-rt) review trails; spec = a working note, not in this delivery :
   zr_body_entry gains the reader premises (haligned + compositional
   budget, appended last), zr_body_exit's agreement arm gains the flags
   clause (after h_wrap) and returns haligned + budget (appended last);
   the trips thread via GtBrAlign + the residue/fast-leg returns. *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import GtBrAlign.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require W2Stream.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require InflateThy.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ZReproQ6W () := KReplay.lz_vm "#$6aI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Inflate6InfCtx00!t-z5InfSt00!uu25Peano2le00C56Stdlib6ZArith6BinInt1Z6to_natC!tgy8u_length!t-z5s_cur!t'z4q_stC8!t&b9ZReproQ6W=zr_copy_entry!t#n<!t#+xitK!{i@1!y93Logic3and00!vesZBitsIn5br_wf!wj}br!{C<2le!v,,7Numbers7BinNums1Z01!zU{o_put!ui}ob!t&z6o_left!vo>t!vo@2!sD=8positive!sKI3!zg82eq!#6C{4Mode!{lu!vx'h_mode!#5^|hdrK!v7~0@!#4_lD!#4_'step!xW9or!#:m-!z%6!xu{7InfStep!xx|8inf_COPYK!u7~tep!#54|qmode!z'~e0<!v:~!v:$2!#3e9x!#;M{7br_have!#6Z;3sub!tJ~hold!t,~bits!#HL;4list!vx|8br_bytes!#IU;3app!sC,5Lists7ListDef3map!#A0}in!x_=ad!wX~_nex!#=_<6of_nat!v3<seq!#5Uzob_sliceK!#8F:1!y^<6option!#7A~f_iterK!tPC1!#>e|las!#Diz5q_re!#En}in!u/}o!#Gw{6h_wr!~cu!#9i&w_wsiz!#D$}w!w=|7w_whav!u2{6t_san!v8~ta!#M?z7h_flags!t,}check!t,}total!#6E~loo!#IQ85False!#]C4!sC$4True00K!#B|:1!#X,@2C!s_78eq_ind_r!s}83and!s~>!#@J$1!#LllI<!#9\&_o!{c|!wI$step!u-n?zr!sy$_at_copy!u1{set_mod!#>_9eq!ws/!#V?<1!#A2<shiftlC4!sF&9micromega;ZifyClasses7rew_iff!#CE<max!sjB5mkrel!sh34Znat5Nat2Z6inj_le!smEapp!sK68ZifyInst@!#CU$_!#fK$_eq!u+<8max_specI!su5:ZM!tM,!s]$!xD$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#KI<uni!t\?4ki!~e%!t|D5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!#GCC2!wk<8B!sl&C!z<@CZ!sT$Checker_sou!xH?bool!#9%3!sF31!t@A=!t@0C!{8<4find!{u@3!sD@!x9J5!tP+!#NV$4List9app_nil_r!skI!ypF3!#Y^y!#t?%!#M<z3q_z!#PM;2!#;9mA!#@X&_one!sB$K!#@D<1!#?c79False_ind!#8V8Z2Nat2id!#8RA;!#:,%_rev!t687iff_sym!#9d=7inj_iff!#A[8!t'%fl!#A@A2K!|W@!#9//2!zgD5Psatz06!sOK4!{:>3Pol!#>Z>1Z!}S8!t68!u\O!#63F6!w:86!#Eo$!wy>8inj_succ!sJ>9is_nonneg!#zKvframe!#3PD4!#4`;assoc!uu23Nat3add!#`@;6!#~u%!{{A6mkapp2!v:+5!v9$8PeanoNa!t4,!{yBadd!vXrmapseq_len!v57:!uS%_ap!#bXz?!#dA&!$&]&!#qrl>z!t%'spli!$%Vn:zr_app_inj!#N+w!xUpIC!#8i'after!#am$!#T]y!#nt&3!t/~!t/$4!t/~!t/$5".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   2.  The step reduction at M_TYPE and the TOTAL TYPEDO trip.
   ========================================================================== *)

(** The starvation-leave shape of a TYPEDO trip: ret rides untouched.
    Complements the landed [zr_typedo_sound] (which is conditional on
    [InfCont]) into a total case analysis; TYPEDO produces no other
    constructor. *)
Lemma zr_typedo_cases : forall c q,
  n_flush c <> Z_TREES ->
  h_last (s_hdr (q_st q)) = 0 ->
  (exists q', inf_TYPEDO c q = InfCont q')
  \/ (exists q2, inf_TYPEDO c q = InfLeave q2 /\ q_ret q2 = q_ret q).
Proof.
  intros c q HF Hlast.
  unfold inf_TYPEDO. cbv zeta.
  rewrite Hlast. change (negb (0 =? 0)) with false.
  destruct (inf_nb 3 (q_br q)) as [b|b] eqn:EN; cbv beta iota.
  - (* NBOk: every arm below is an InfCont except the TREES leave,
       dead at our flushes *)
    destruct (Z.eqb_spec (br_bits_of 2 (br_dropbits 1 b)) 0) as [E0|N0].
    { left. eexists. reflexivity. }
    destruct (Z.eqb_spec (br_bits_of 2 (br_dropbits 1 b)) 1) as [E1|N1].
    { rewrite (proj2 (Z.eqb_neq (n_flush c) Z_TREES) HF).
      cbv beta iota. left. eexists. reflexivity. }
    destruct (Z.eqb_spec (br_bits_of 2 (br_dropbits 1 b)) 2) as [E2|N2].
    { left. eexists. reflexivity. }
    left. eexists. reflexivity.
  - (* NBLeave: qset_br preserves ret *)
    right. eexists. split; [reflexivity|].
    unfold qset_br. reflexivity.
Qed.

(* ==========================================================================
   3.  The copy loop: from a COPY-mode state with [length] pinned, the
       model transfers exactly [length] bytes (or starves/fills — the
       absorbed arms), byte-for-byte the reader's next bytes, and lands
       at M_TYPE.
   ========================================================================== *)

Definition zr_copy_entry (q : InfSt) : Prop :=
  br_wf (q_br q)
  /\ 0 <= o_put (q_ob q)
  /\ 0 <= o_left (q_ob q)
  /\ 0 <= u_length (s_cur (q_st q)) < 65536
  /\ h_mode (s_hdr (q_st q)) = M_COPY.

(** The copy loop's exit shape, mirroring the residue style: either the
    whole pending length is transferred (the reader advances exactly
    those bytes, the output slice extends by exactly them, exit at
    M_TYPE), or an absorbed arm. *)
Definition zr_copy_exit (c : InfCtx) (q : InfSt) : Prop :=
  (exists k q',
     inf_iter k c q = Some q'
     /\ br_bytes (q_br q)
        = (map (fun m => br_in (q_br q) (br_next (q_br q) + Z.of_nat m))
               (seq 0 (Z.to_nat (u_length (s_cur (q_st q))))))
          ++ br_bytes (q_br q')
     /\ br_hold (q_br q') = br_hold (q_br q)
     /\ br_bits (q_br q') = br_bits (q_br q)
     /\ br_wf (q_br q')
     /\ ob_slice (q_ob q') 0 (o_put (q_ob q'))
        = ob_slice (q_ob q) 0 (o_put (q_ob q))
          ++ map (fun m => br_in (q_br q) (br_next (q_br q) + Z.of_nat m))
                 (seq 0 (Z.to_nat (u_length (s_cur (q_st q)))))
     /\ o_put (q_ob q') = o_put (q_ob q) + u_length (s_cur (q_st q))
     /\ o_put (q_ob q') + o_left (q_ob q')
        = o_put (q_ob q) + o_left (q_ob q)
     /\ 0 <= o_left (q_ob q')
     /\ h_mode (s_hdr (q_st q')) = M_TYPE
     /\ h_last (s_hdr (q_st q')) = h_last (s_hdr (q_st q))
     /\ q_ret q' = q_ret q
     /\ q_in q' = q_in q /\ q_out q' = q_out q
     /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
     /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
     /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
     /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
     /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
     (* amendment #11: h_check/h_total frame conjuncts — carrier
        q7-decode; g1 census; q6 pre-ruling;
        #10 shape *)
     /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
     /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q)))
  \/ (exists n s, inf_loop n c q = Some s
        /\ match s with
           | InfLeave q2 => q_ret q2 = q_ret q
           | InfFuel => True
           | _ => False
           end).

(** Frame supplement to the landed [zr_copy_step]: a COPY trip touches
    cursor/reader/output only — the header scalars, return code, entry
    snapshots, window size all ride.  Stated over BOTH result arms so the
    loop's absorbed branch inherits ret-preservation too. *)
Lemma zr_copy_frame : forall q,
  (forall q', inf_COPY q = InfCont q' ->
     q_ret q' = q_ret q /\ q_in q' = q_in q /\ q_out q' = q_out q
     /\ h_last (s_hdr (q_st q')) = h_last (s_hdr (q_st q))
     /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
     /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
     /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
     /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
     /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
     (* amendment #11: h_check/h_total frame conjuncts — carrier
        q7-decode; g1 census; q6 pre-ruling;
        #10 shape *)
     /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
     /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q)))
  /\ (forall q2, inf_COPY q = InfLeave q2 -> q_ret q2 = q_ret q).
Proof.
  intro q.
  unfold inf_COPY. cbv zeta.
  destruct (Z.eqb (u_length (s_cur (q_st q))) 0).
  { split.
    - intros q' H. injection H as <-.
      unfold qmode. repeat split; reflexivity.
    - intros q2 H. discriminate. }
  destruct (Z.eqb _ 0).
  { split.
    - intros q' H. discriminate.
    - intros q2 H. injection H as <-. repeat split; reflexivity. }
  split.
  - intros q' H. injection H as <-.
    unfold qset_ob, qset_br, qset_st.
    repeat split; reflexivity.
  - intros q2 H. discriminate.
Qed.

(** Prefix identification: equal-length prefixes of one list are equal. *)
Lemma zr_app_inj : forall (l1 l2 r1 r2 : list Z),
  length l1 = length l2 -> l1 ++ r1 = l2 ++ r2 ->
  l1 = l2 /\ r1 = r2.
Proof.
  induction l1 as [|a l1 IH]; intros [|b l2] r1 r2 HL HE;
    try discriminate HL.
  - split; [reflexivity | exact HE].
  - cbn in HL, HE. injection HE as <- HE.
    destruct (IH l2 r1 r2 ltac:(lia) HE) as [-> ->].
    split; reflexivity.
Qed.

Lemma zr_mapseq_len : forall (f : nat -> Z) n,
  length (map f (seq 0 n)) = n.
Proof. intros f n. now rewrite length_map, length_seq. Qed.

(** THE COPY LOOP: the whole pending stored length transfers (with the
    reader/output accounting of [zr_copy_exit]), or the run exits into
    an absorbed arm. *)
Lemma zr_copy_loop : forall n c q,
  (Z.to_nat (u_length (s_cur (q_st q))) <= n)%nat ->
  zr_copy_entry q ->
  zr_copy_exit c q.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZReproQ6W ()) [] "#62>p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3g0000S10g000OQ!s-$10S11g002PS12g003oS13g004IS14g004iS15g006IS16g007fS17f0O1O1O1S18O1S19f2O2g009BS1:f1O1g00:[S1;f3f2O2pB1000!s+%i201qpB1120i211c!s1$1S1<i221npB0122Q11Q12Q13Q19g00<3S1=O2Q!t%%f0Q1:f2!t2$<RS1>g00<mS1?g00>JS1@f3!th%AQ!sB$?fS1Bg00@BS1Cg00@`S1Dg00B=S1E!sR%O2Q1>Q1BQ!sG$CYS1FQ!sB2!sE&Q15Q16Q17!sC&1S1G!up$E7S1HQ1Gg00ESS1Ig00F1S1JQ!s%Og00FVS1K!t#%L!t0%!t6'M!s5/!s;'NO!w?%G;S1Og00GUS1Pg00I3S1Qg00JQS1R!t}-g00KnS1SO3O2O2O2S1TQ1;f5f4O2S1Uf0Q1?Q1@f5!t,%V!uo-DQ1Ef6O!vM1Q!vH%!s=/!vH46!t{'WO2Q1HQ1WQ!u-%Q1OQ1PQ1QQ!tr%!sO&Q!tm/X!tP37!t9%S1Y!tS37!tS?7!tS'Z!tS&Z!tS:7!tS2S1[Q1;f9f8O2S1\f0!t\09!s{%]O2S1^!t_3:!t_?:!t_'_!t_&_!t_::!t_4`!t73;!v2'a!t:9;!t:'b!t:&b!t::;!t:0S1cQ1;f=f<O2S1d!uq,!tC$=!sy%eO2S1f!tF9>!tF'g!tF&g!tF:>!tF2h!sv9?!sv'i!sv&i!sv&S1j!sy3?!sy-S1kQ1;fAf@O2S1lf0!t&6A!t&'m!t&&m!t&+n!t&3B!t&0og00MLfCf=f5f9f1O5S1pg00NdS1q!t8$Og00O>S1r!t=,C!t='sQ1CO3!sJ&\S1tg00Q=S1ufC!}e$R]S1vg00T>S1wfCg00U[S1xO2O1O3O2Q1q!tl$tQ!sX+W9S1y!t/$3g00XZS1zQ1r!s%$zQ12!s%$!v|%HQ1Cf!yO${Q1Bf1!tm,E!tm'|!wu%>!sF$g00Y4S1}Q1@!sH&!sA+!y'&!s<$S1~!s?&!tg'EO1Q1vf0O1O3!s?'rQ18g00ZSS20Q1|f1O2!sC,!w3-0!sy$2!s'$2!s=,!t8%23O1S24!s|-g00[0S25Q1@!sa'6Q!s5%!sY&7!sT1\OS28!sT-9Q!s5%!sT&:!sT'g00]nS2;Q1r!w,$^NS2<!sO-=g00_nS2>!s}%`KS2?Q10!u_$0g00`gS2@Q1@fF!se$bDS2Ag00baS2B!s=&!s?$d@S2C!t[$2O2i231mpB0123g00d`S2DQ1=Q14f!~P%2EO4S2FQ!tX%!u8&GO3!u'&?!s<-H!w?-DQ1E!s>'IQ2A!s8&!u@&J!wR1r!xJ&!sV&KQ20Q1~!sJ'OQ!v1,e<S2L!sQ&Q1CQ2IO3S2MQ!v2$Q!sA%E!sA&JO3S2NQ2FO3!#8<&!s$5i242q'!uv$4O2i252c2!s4$5!sF%S2OQ!|r'Q!|m/DO!}X&!|j%!zE&D!zE$Q1wfDQ!|Q,S2P!|T0!sL$y!si$3Q!|J<!|@3!x,$O1S2Q!|@/Q!|;%!sC%!|;3!s<$S2R!|;2F!|;:Q20Q2Q!|63!{z/!tR&!s]/!{c+F!s@4!{O'!s@1!x<&!yh&!sB$!x-'!{5,Q!{0%GO1Q2AQ!z~%G!sQ%!zy+!zt%Q!z`%SQ!zT,!zH/!z</!v,&T!z<3!z0%2R!z04Q!yq2F!yq&TO3Q2S!yn?!yh'!yb,S2UQ1;fFfEO2S2V!#8q%!w@%|!y]2E!y]+E!y]0W!u&-Q!sZ$S2X!xF3Q1wfF!s]+S2YQ1;fHfGO2S2Zf0!{/3H!ym'[!sw&\!sw,I!sw+I!sw-]g00f\S2^!zq$0!s%$!zz/Og00g6S2_Q1!#Gk$gXS2`f1fMfLO3g00i8S2aQ12f0O2S2b!y0:L!te%c!y3<M!y3/M!y38S2dQ!#5#&!ui,!#Fv%S2e!sR$4S2f!yT-!{=2!sS%3S2g!{@6!tr&hO3S2i!z90!yX:L!yX%!zN%!sd&jO3S2kQ2f!tP2!zx$2jQ2e!zm2A!sB$KO2S2l!sJ&!~N%!sw&mO2S2n!sY&B!zp$!sS$oQ!~30xO3S2p!s~+g00iZS2qQ!#;P$rQ2q!~T&!s}&sO1S2tO!#:z/k8S2uf0O1Q2u!sN$!sD0lUS2v!sD%v!sD5n1S2w!sD%w!sD5oNS2x!tZ&yQ2xQ!tN%z!sL010lS2{g012KS2|!#=c,}O1S2~Q2{Q!s=%!u9%30O1S3!t7113hS32Q!sX$33Q32Q!sL%!#>1015GS35g016eS36Q!#QV,37Q35Q3!yo038!sc18BS39!uB%3:Q39!uB%3;!sL19aS3<!sL&=Q3<!sL&>!~x&rg01;@S3?!sI&@Q3?!sI&A!#47<!s$3!#;1+61k!s3$6S3BO2S3C!~,1t!s%$!{2%_Q1tO1g01<_S3D!~$'Q2aQ1t!}{$3EO3Q1tp-0f0g01>?S3F!zl'!y5+M!xQ$3FQ3Fg01>\S3Gi271si282q0i292q2i2:1rn01127000510128101292!s0$2:1012300!u?&7!s-&2O2S3Hg01?8S3IQ10Q3Bg01?RS3JQ1=O1Q3I!#4P-Q!#4K%Q2`Q!sH&fLfKO3S3KQ!#4@;!#S=$3L!#4@;L!#4@-L!#4@83M!#4@5K!yO'N!#4@%3O!#4@<!tU&P!sC0!#4@&!sC&Q!sC%!#4=BK!#4=-!sa&RO3S3SQ3O!#4=63RQ3N!#4=1l!s?&!#42$!uA%2S3T!tQ&o!s+$!#3n+Q!#3a-!tB&UO1S3V!s|0!yM+KO1O3S3!#;B-!#3Z'K!#?X1!#3U'!s?3yQ2xQ!t5%X!s?0!#3&,!tZ&YO1S3Z!sK/!~u&!s?$[!s?0!~Z-!x1+\!sH0!~M$!tG%]!s?0!~@$!s?%^O!~@&Q!~3%!s<%_!~3SS3`Q1wfJQ1xO2S3ag01@1S3bQ1r!xS$r!xz'!{b&3K!}x$2Q1wfK!s[&c!xJ-!yJ'!{W5!{&-!{D&4S3d!|4%Q3cO1S3eO1!yV25Q3eO1Q!zv28!s<&!zo&1?!s6%!tP1!zk$!t#&f!zo&3fO1S3gO3!tk&3SQ3d!tA13g!zX%f0!#</33gQ1F!sj&hO2Q!zl'!#;u$!s9$!sU&!#P7+!tO&iO1S3jO1Q1x!s{0qQ!s<$!{,3!s\$!{-+!s@-v!s@&!{+6!s@&!{,5x!t2&!{&1!{#$!tf%kO1Q!z{22Q!s<%!zx1!zu$3iO1O1Q!zq29!t3&!zn1<!s<&!zk-?!s9&!zhNi2;1z!zm$;S3lg01@OS3mQ!#788KfJ!#9\%2Q3aO2O3S3n!y13<Q1@fJ!}1%o!xz%g01@jS3p!sH-Q3aO1S3qO1S3r!zW5qO1!#6[%!sp&sO3S3t!sK-8!sK&8!sK-uO3S3v!sK$?!sE$S3w!tm3!zx%!tK$x!zx'xO1S3yO3S3z!#74/J!#74-!t2&{O3S3|Q!uC&O3S3}!w]0y!{4${Q1CO2S3~!{M3y!{M$xO1S40O2!sR'F!t/,41O2S42!{d/!sP$!sl&!{d/aO1S43O1S44!{d7!s<$!#8#'!t+&5O1S46!{x3a!{x%J!{x5!s@$v!s@4w!s@&w!s@4x!tF&xQ!t:%7!|$5!u&%8O1!#89+!tl&9O1S4:!|<2!sP$32Q!sD%;!|D543!|D%!#8H&J!#8H%4<!|U2!th$39!th&=!|]2!sD%<!sD&>!|e/!sA%?!sA&?!|mAS4@!s3/Ag01AJS4BfKfJQ3aQ3b!#O4%!yu$t!t4$tf0Q1!#4/$O3i2<1i!}J$<f0g01BbS4C!}3$2g01DBS4DfKfJf7O3O6O4S4EQ!}i&!#8o&!}-&!zd'Q3oO3S4FO3S4G!uj-sQ!|f$4!#TM,3uQ!|U$4I!s:$?!|l,4J!sL&!t4+|Q3}O3S4K!se-{Q3~O3S4L!s:,42Q42O3S4M!s:$!{9%!{L$N!sK'!{<&g01E]!x0&!#;F$4OO1S4P!{E&S4Q!yb-qQ!s?$46O3S4R!s?-!vx%!{6'S4S!sB-!{1$!{8+S4T!sB-!{3$!{:+S4U!sB-x!t;&7O3S4V!s?-!{8%!tu$WO1Q4:O3S4X!v0-2Q!s?%;O3S4Y!s?-!zz%O!zz$4<O3S4Z!sD-9!t?&=O3S4[!s?-<!s?&>O3S4\!s<'?!s<&?O3S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4hO2S4iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4og01G=S4p!xt+4FO2S4qQ3mQ4HQ4nQ4p!yr%O2S4r!s=$IQ4m!s='uO2S4s!s=$JQ4l!zw$!#=|'!sC$tQ1BQ3uQ1Ig01GWS4uQ!s%%1LO1S4v!~;'wO2S4!y:$y!si$!sl+!tH$zQ1HQ3sg01H<S4{Q1IQ1KO1!t2$O2S4|O2S4}!s\,!#`D$!{P&~O2S5!#Jh$!#T_'@!#IC%f0O2S51O2S52Q1HQ51!t&$MO1S53O2S54O2pB112<S55O2S56O2S57!uh$tQ4xQ1>Q4yQ57!t}'QO2S58fD!t:-hO2Q1BQ2hQ4w!t}$59!uY0!#;`$M!t{$5:!#n|$5:Q!u]-!#;]$!sH&;!#49$!uc3!sD&<O2!u`6N!u`'=!t,&=Q53O2!uR'!td%>!td6N!s|%?!s]&?!td5!sH$!#5t%5@!td3!sD&!ta6O!ta'A!t&&A!ta2S5B!sW'8!sW&O1S5CO2S5D!#ra-!tx%P!sE%E!st&E!tx5!sH&F!t{'G!t{3Q!t{<R!t{'H!t,&H!t{4I!st3R!st%S5J!sw6S!sw'K!sw&K!sw0S5L!ur0S!u1%MO2S5N!#wn+!t6$T!sB%OO2S5P!t96V!t9'Q!t9&Q!t92Rg01H\S5SQ13!#S=/V!}S&5TO1S5UQ!$'K$Bg01ICS5VQ1CQ5TO2S5W!#AV$5Xg01I`S5Y!#Th&3Q2C!sX%JES5ZQ5UQ1rQ!sa$f0O2i2=1xpB012=S5[Q!t6%\g01JgS5]!sh$!sn%r!tf$rf0!sS%Q2CQ5[g01KLS5^Q5TQ5T!#4A%5TO2O<S5_Q1=Q1C!s<&!tm%`O<fUO4S5aQ!ty$L9S5bQ!#y;-W!uh'cO2S5d!#nZ&H!ua$cO!#{>$!u7&!s7$S5eQ5c!#wo$!w=$5c!t;$!sO'eQ1C!#~5%5f!s^&!t<+X!t<'gO2S5h!x&0!sK+Y!sK'iO2S5j!x0$!#{}$S5k!y;0Z!sN%lO2fG!sl3[!sl'mO2S5n!uI$!sB'\!sB'o!s}&p!|j3]!sF%qO2S5r!tP$q!|m5!sK$!u`%s!tf0^!sd%tO2f<!s}0_!s?%uO2S5vQ1H!s=&`!s=%w!t15!s@&x!t4%yp-!#S5$pg01L[S5zO1Q2;Q5zO1g01MGS5{Q1rf!};$|g01MeS5}Q1r!sE$NCS5~g01NgS60!s;'ORS61g01P1S62Q62g01PQS63g01Q1S64Q!sQ&Q61Q!sG$Q!sB%US65!sB:R9S66!#ML$RdS67!zM+68g01SGS69g01SnS6:!sA$KO2S6;O4g01TQS6<O7S6=g01U1S6>!t27f3O6S6?O7g01UUS6@Q62O1Q6=O8g01V7!sZ,3O2S6Ag01VYf0f2Q4pg01WKS6Bg01WkS6!zw&!s6$XKf0f2O2Q6CO3dg01Y!u1&f1O3O4S6Di2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!}y$Ai2B4__p!s4%BS6E!x;&!z8'f0O2S6Ff1O2!s7&1O2S6G!$9A'12A!s+$BS6H!#5h$!y:%b!y:$6IQ4wO2Q6IfEO3i2C7__arith!tZ$Ci2D2H!#Zv$Di2E2H!tV%Ef1f0O2n20010!s#$12!s/&i2F2H!#4,$Fi2G1H!s1$G!sW?H2z5!t=$Hi2I2H!s2%Ii2J3Hn0!s3$Ji2K3Hw4!sr$Ki2L3Hw3!s3$L!t#=!tG%i2M3Hw!u9%M!sSEN3Hw!uZ%N!sS+1!sS3Q!#@[-3Q!v`$S6JfDQ59Q!#>]$5@Q!#=,$5C!sE&Kf0Q5GQ!#;F$5JQ!#:X$5M!sE&Lf0Q5PQ5RQ5aQ5XQ5dQ5fQ!#5C'5jQ!#4t$5l!sW$fGQ5nQ!#40$5rQ!#3P$5t!sB%<Q5vQ!~U-Q!~P/Q5|Q!~<&Q5~!|77Q!}v9Q6?Q!}t9Q!}o$Q6;Q69Q!}p%4wO2O4Q!}M%MO7Q!|}+MO8Q6AQ6D!{u%!{i%!{`%!{X%!{P'N!{P+f1Q1Bf0!#DE%!$#@$4w!$Ae,!{J-O!#>4'6I!{>+!{3%!{,%!{#C!zy%!ztC!zn%!zh%!za%!zZ%!zSI!zLI!zECO4Q3mQ4}Q56!s/$zQ4|Q!#H62PO2S6P!zY8!#9V'!#D`$6QO2S6R!ze8!sQ+!#B?$6SO2S6T!zqJ!sc+!#<g$6U!z}:!sN+!#;O$6VO2S6W!{4'!{1Z=Q!#87-!z8AS6X!{-$FQ!#6>0S6Yf0!tj&!#65%Z!$H}$!ym~!ym~!ymA!yY-HQ3P!#?D-3QO2O2S6[!yf6HQ6Q!sR/5C!sR%\!yg6HQ6S!sR0M!sR%]!yhHHQ6U!sd0lO2!yi8HQ6V!sO0t!t5%^!yj/!ym5g01YVS6_Q1rQ!#AP$!s\$`f1g01Z4S6a!y~$O4S6b!z>D!#6/@g01ZRS6cQ!#@c%J!tw$O2S6d!#6<'e!{$,e!{$Ci2O4__x!#;5$OS6f!uX&1Hf0!#>a$Hf1!$Px/!#69&OS6gf0!vL/!#6>$Zf1!#6>~!#6>~!#6>H50Q55!#652!#P@$!#y:&6h!#6>:!sN%!#6>%iO2S6j!#6>:!sQ%!#6>%kO2S6l!#6>L!sc%Z!t^%!#6;:!sK%^!sK&!{I'6XQ6Yf0!sD&bO1O1f=!#4j~!#4j~!#4jDr!xB$2Q54Q!#ZD$58Q6JO2S6!#_Y$>Q6PQ6[!#Q>$6!#PZ0!$%t'f0O2S6n!#U^$6n!#[J46o!sY4!y?$pO2S6qfE!sz,5;!#Hg$5;!#]l&6r!y\+O2S6s!te'RQ6\O2S6t!s4$j!th6P!th'u!th&u!#YT26v!sW45O2S6wO2S6x!#[S4Q!zM%y!sv&y!#PY4!#[2%!u0%z!{;+O2S6{!tw$l!tw6T!tw'|!t#&|!#YA06}!sU49O2S6~O2S70!#ZV1U!}<&71!t86W!t8&72!t8%72!t8173f0f<!#}`%!s^2<O2S74!s^&4!s^&S75Q!#[$'5gO1S76!#Zo&!}R$CO2S77Q!#ZZ3Q5ZQ76Q5[!s\&8Q!#Z8DQ5^Q5gQ5g!#Z3&gO2O<S79!#Z3%5`O<fWO4S7:Q77Q!#Y{$5iO2S7;!#Yj0i!#Yj2!sK$<Q5i!#Yj-i!#Yj-7<!#Yj+7=!#Yj2!#3r$1S7>O2S7?!#4B&nQ1HQ5!$UI$S7@!vr0\O1fAO2S7AO2fI!x2'!sw']!sw'BO2S7C!#YP/^!sB'D!t#&E!wv3_O1fDO2S7FO2S7G!wy$F!wy$S7H!sP0`O1fEO2S7IO2S7Jf7!sD0aO1f!si$KO2S7LQ1H!s?&bO1fGO2S7M!s|&N!|:3c!tq%OO2S7P!tO$O!|=5!sK&QO2S7RO2S7S!tM0dO1f!tf$TO2fA!t,0e!{M'UQ!#[$'f!st%V!t65f!}M'S7W!#81'!t2%hO1fMO2S7Xf6!#86&i2P2H!#SE$Pi2Q2H!#SD$Q!#6nA!#8h}2!#8h&!#FZ~!#FZ76mQ6oQ1HQ6p!xY&YfEQ6rQ!#71$6tQ6v!sE$w!sE&Zf0Q6zQ!#5F'6}!sE$~!sE&[f0Q71Q!#3p'75Q!}e%7;Q7=Q!|J/7@!yN$!#l0$fIQ7CQ!{Q%7GQ7H!sB$I!s|&\f7Q7LQ!zE%7PQ7S!sE$T!sa%AQ7UQ7WQ!#M&X!#TsBc!#Ts%53!#Ts+7]!#E]'7]!#M_C7^Q!#EL%!sk$Q1Hf1!s0$!#Mm/7_f0Q7Xf5!#?u/P!zY~!zY~!zYcO!}U%<O4O4!#U0%KQ4kQ3b!$#a-!s1'!$#w-Sf0O3i2R1l!sh$RQ!#zF,3|O2Q3}g01[9!yD$|O2O6S7`!t/$LQ4jQ!#o64!$+x&7aO1S7b!#;E+VQ1CQ7aO2S7!#l,$S7d!#;P9bQ5[Q!sg%e!#;PI7aQ7a!#;P%7a!#;P$f!#;P-IO4S7gQ7d!#;P%3NO2S7h!#;P/3N!#;P1!sK%iQ3N!#;P,3N!#;P/i!#;P,j!s^&2eO2S7kQ1!#n'6!$sj%S7lO2S7m!}Q$l!#:Z%!$i|$!$as&!#xg$7oQ2AQ7o!tD$O3f;!sw3O!sw'pO2S7q!#;d/P!sB'r!t0&s!~VB!#Q'D[WS7tg01\>S7u!~U'8O3!~L&!~<Cv!uV$O!x4$Q2Af0!uN&!~6'wf0!uu&!#x'$1!~=-!}IDi2S2z!sX%S!s+$E!}O%!zp$MQ4i!y9&4!wu$x!s=$NQ4hQ!y1%7hQ7jQ!x#+7mQ7n!w4'F!wX+O2f;Q7qQ7s!#M7+F!u#+fD!#4@/!#3LH!t{5QQ4!#C`$PQ1xO2!s:$RQ4f!u7'6!s:&SQ4e!s:&!$15%!s>%TQ4d!s>'v!s>-UQ4c!s>'w!s>-VQ4b!t&'7!s:&XQ4!|b'4:!s:&YQ4`!s:';!s:&ZQ4_!s:'<!s:&[Q4^!s:'=!s:&\Q4]!s:'>O2!s1'?O2!#4g$!s$3S7y!s93!|^$!$6u=2<Q1@g01\aQ4Og01^@!$50$!s,&E!$4:,!$4+'!vU%7S7zO1S7{!$I+57{O1Q3s!s<08!s<&u!s<&?!s6%!tn1!$A2$!t#%|!y]$DQ7|O1S7}O3Q!$@V07}Q!$@K37}Q1F!sX&~O!$7|$!#3Y+7!$ra,!$@4,!t=$80O1S81!$@46!s<$!$?x37zO!$?x9!s@%!$?x6!s@%!$?x6!t2%!$?p5!tf%2!$7^%!sD,32Q!s<%!$?T580O!$7X&!sA-9!t3&!$?;2!s<%!$?3/!s9%?!$HrJS83eQ4Ae!z,%!$H>3!z3+!$XL4KO!$XL,KO!$XL784!$PH&=O2O4S85Q!$H^+!$H?$!$Gx$!$Gp3!$GR'3|Q85!sY$!$A/-O2S86eQ7af1O6!|=$3i2T2E!#47$Ti2U2E!#<#$U!#?WB!$sc$!$qf,EO1Q1yfE!xW%!$qfJG!#9t%87O!$qf4!sC%!$qf2!s<$S88O!$qf0GO!$qf<87!$qf>!tR+9!zK0!$\8&!sE%!s@/!$\5&!s@1!$N'0!$q>%!xt:H!xt/HO!$qi<8:!$qiE!v0&;!$qi888!$qiC!vZ$CQ8;O3S8<Q8:!$qlQ8=!xy0F!xy%FO1O3S8>!x|D2[!xk6H!xk8!s<$S8?!xk2H!xk>2[!xk?!sw&@O1S8A!xn8!sH&B!xq8!sC&C!xt:!sE&D!xw<I!xw/I!xw?E!xwF!t=&F!xw:?!xwDH!xw&FO3S8GQ8E!xwOS8HQ!$v;'!}J,y!z^$3g01_[S8I!$uf:!$X&,f!$W|'!$h34!#6Y4!#6+'7b!#6+$J!$g<63sO3S8K!x103uO3S8LQ!$g&?3|Q8J!$fd7{!#Jf$!s?/l!#<n'!$fP7!#<A2!$f<&!$LJ$8M!sB-!$f<'!#<B3!$f<&!s?3y!#<<2~!#</23!#<&27!#;x2:!#;s2=!#;n/@!#;iM!y626O2!$pIBQ3D!xh+!$p:-Q3FQ3W!$oz$Q3G!$o_US8NO2Q!$oZ$8NQ!$oU-!tU8!$_C'JfI!t[68M!t[WQ1y!|n$!$`X+!t;2IfH!$s6&!sR&!}d'!yC%H!yC%H!|\&`5fIfH!s|+b!#5a-!$Wg,yfIO1O!#_x$<f0Q4C!t7$2Q4DfIfHf5O3O6g01aRO5!#JE+!tK%4!#>b&V2EL!sh$Vf0O1S8O!#=xLI!#<L&PO!#834I!#837!s<$S8Q!#831I!#=x>P!#83>!sw&RO1S8S!|20!#83&!sH&T!sC0!#83&!sC&U!sC+!#830!sE&V!#83;J!#83-J!#83>W!#83E!t=&X!#839Q!#83CI!#83%XO3S8YQ8W!#83PZ!xjD7a!xY04~!s3/1!xD2J!xD>7a!xD945!sT'!#7x$8L!w_2!#8t8!w%$[!w%@3{!vu941!vu>3|Q8[!vcMS8\Q1;fJfIO2S8]f0!vi>2eO!|D5L!|D22m!vr2L!#AE>e!vr92sO1S8^!v7&g!s+$i!vu2!%3-42d!vu&_!vu@2j!vu92m!zl?kQ8_!vuGS8`!v^4HQ1Cf2O2S8aQ1Bf2Q7l!vh-2Q!$YY$!s3&!#3}$!$Yr$8b!vk2M!z_?lf2!#3}<!sw&cO1S8d!us06Q5!#=1/29Q5!#=1+!#3e0!sl&e!#3e;N!#3e-N!#3e9!$z$&2O1O2S8fO4S8g!#3tE!tL&h!u^1!#3t'b!s>'!#3t;M!#3t%hO3S8iQ8g!x@ES8jQ1;fNfMO2S8kf0!xF3!xb$lQ1Bf4Q7p!xF-4Q6i!s3-!xF%!$/g$8!|33O!xF?pf4!xF=!#d}%!x@26Q!x@3!#J4:!$h,$!x=;P!x=/P!x=B4!#=>$S8n!x:F!v#&o!uR1!x:+m!s>'!x:<O!x:&oO3Q8n!x7?S8p!wx05O2S8qQ1Bf5Q7r!sH%!#iq%f5!#5,%P!#5,/5!x+&!$`~$8s!x+2P!x+%!wM2!#?\'!wg%1!x:$rf5!x:1!x7+!#@$%tO1S8u!s=,!tA&vO1S8w!vG05Q1@!s\'xQ5E!sC08!sC-yQ5F!xl:!t+&z!xo<Q!xo/Q!xoB5!xo'{!t,&!tO&|!#Ky'?!s<-}!vI-!y%$!s>&~!y;,!tm%90!vS1!%PL&!sV%9!vw$8s!sJ'!uY-L!sL&!y>$~O3S92!yY0!w~$CQ90O3S93Q8{!y\=S94Q1;fRfQO2S95!$2~%!ye$7O2S96Q1Bf7!xb,!#l|%!sa%7!y]&8Q6k!yj+8!u<&!$;-$9!#\12S!yj%4!yj:4!yj,!s:+!sp$O1f8!yx:!sZ$S99O1S9:!s=,!s]&!yr5!sV&;Q6S!yr5!sC&<Q5M!yr:!uO&=!yr<T!yr/TO!yrA8!yr&9>!t,&!tO&?!yr1!s<&@!yr3!s>&A!yr,!tm&B!vM1!yr'!sV&CQ20Q98!sJ'!yr34!yW&AO3S9D!yr0S!sA&BO3Q9>!yo?!$1x%f9Q5OO2S9F!s6+!tY%!$kT$9G!y72T!y7%5!y7:5O!y75!sp$!$98$!y78!%ki$9HO1S9I!s=,!tO&JO1S9K!y=5!s\&L!s5&!t3%!yF4!sL&M!s5&!sL1!yO1!xy&!yL:U!yL/UO!yLA9!yL'N!t&&!tU&!%@y+V!y@3!sH&P!y@,!uv&Q!vV1!y@'!sV&R!y@$G!sJ'!y@35!x}&PO3S9S!y@0T!sA&QO3S9TQ9N!yC;S9UQ1;fVfUO2S9Vf0Q1Bf;!#:O%!$ph$2S9!%Am$Bf<!tn&W!tn%X!yU2W!yU%8!yU:8O!yU+5cf<!yG:!sL$S9YO1S9Z!s=,!$oZ&9[!yD5!sY&\!s5&WO!yD8!sL&]!s5&!sL1!yD1!sB$!yD<X!yD/XO!yDA<!yD'^!t&&!u|%!#3g/!th&_!yM3!s>&`!yM,!w?&a!v\1!yM'!sV&b!yM$X!sJ'!yM38!y2&`O3S9c!yM0W!sA&aO3Q9^!yJ=d!x~&=!tG&!u{$S9eO2S9f!y%0X!y%%9!y%:9O!y%,gf=!y%:!%tm$9gO1S9h!s=,!tD&i!#9^6!sY&j!s5&X!y%9!sL&k!s5&X!y%>X!y%@Y!y%/Y!y%B=!y%'l!t&&9!y%5!th&m!vR-]!xu,!up&n!vP1!xu'!sb&o!xu$e!sJ'!xu39!xZ%1]O3S9p!xu0X!xu&nO3S9qQ9l!xx9S9rQ1;fZfYO2S9s!#3B$?!tS&!$S4%S9t!x~0[!x~%<!x~:<!x~-mf@!x~:!sL$S9uO1S9v!s=,[!s=%w!x~7!sY$!s2&!sN&x!x~5!t#&y!s5&!sO&z!y%:[!y%@\!y%/\!y%B@!y%'!#Fd&<!y%5!tk&|!vU-!x{$!s>&}!y5,!u-&~!v_1!y5'!sV%:0Q2!$1+&!sV$!sS'!y>3<!x{&}O3S:1!y>0[!sA&~O3Q9!#Fg9S:!#8r0\!xo%=O1O3S:!xr7=!xr-ofA!xr:!%}n$:4O1S:5!s=,!w/$S:6!xr7=!xr-!%#4$!xo4!s|&7!s5&!sL1!xl1\!xl@]!xl/]!xlBA!xl&:8!t&&=!xl5!th&9!xl3!s>&:!xl,!uy&;!vY1rQ1e!x`,!sJ&<!sJ'!xc3=!xH%::O3S:=!xc0\!sA&;O3S:>Q:8!xf7S:?Q1;f^f]O2S:@!#v2-^!xo%?!xo%A!xo6@!xo,!s:+_!s:%S:BfD!y$:!s]$S:CO1S:D!s=,!s`&!x}5!sV$Q5u!xt5!s@%!s2%!%++$:E!xt:!sE$!xt<`!xt/`O!xtAD!xt'!%{n&!u~%!xt0!uZ&G!xt3!s>&H!xt,!u-&I!vM1!~b'!sV&J!y$,!sV&K!sV'!y$3@!xe&HO3S:L!y$0_!sA&IO3Q:!%{o7S:!#xI,1m!xH0!v5$!$V4$O3S:N!xH6A!tj%OO1S:!s=-!%06$:Q!xK7!sY$Q5w!xK5!s@&x!x?:`!x?@a!x?/a!x?BE!x?'R!t&&A!x?5!uQ&S!x?3!s>&T!x?,!ud&U!vG%!x?3!sV&V!x?,`!vt,!x<5A!wy&TO3S:W!x<0`!sA&UO3S:XQ:R!x?5S:YQ1;fbfaO2S:!%x],s!xH0b!xH&G!xH%[!xH6D!u,%\O1S:]!s=,cO!}j:!sV$Q7O!xE5!s@&Q!xE:c!xE@d!xE/d!xEB!#y1%S:!#IH&D!xE5!t\%!xB2!uc&_!xB,!$]F$:`fH!xB7!sV&a!xB,!sV$!sS'!xB3D!x#&_O3S:b!xB0c!sA&`O3Q:!#IN5S:c!wc,24!wO,!v&$S:d!#7S$e!w;-7!wX&!sH&f!wX0:!w[&!sC&g!w[:d!w[@e!w[/e!w[BI!w['hQ2=!wR1E!wR12J!wF,!tn&ifI!wF2~!w:,!sJ$!sG'!u8-N!w$0d!w$&iO3Q:h!w$3S:jQ1;fffeO2S:k!|?&PQ89!w1,!$bL$:l!w1%!#Io,8B!w1&g!sH%n!tx/8!%?e&!sC&o!w1:g!w1@h!w1/h!w1BL!w1'pQ8D!w11H!w118F!w1,!tn&qfL!w118?!w1,!sJ$!sG'!u8,8G!w10g!w1&qO3Q:p!w15r!t'-T!vY&!uJ$O3S:s!sC-U!vY&!sC&!vV8h!vV@i!vV/i!vVBM!vV'tQ8V!vV1I!vV2X!vV,!tO$S:ufM!vV2Q!vV,!sJ$!sG'!vV-Y!vV0h!vV&uO3Q:t!vV1S:vQ1;fjfiO2S:w!#7x'3P!v_&j!v_'x!|X-h!v_&k!v_>k!v_@l!v_/l!v_BP!v_'yQ2c!v_1L!v_12j!v_,!tO$S:zfP!v_12m!v_,!sJ$!sG'!u8-k!v_0k!v_&zO3Q:y!v_3{!t%,5;!v7&l!vT'|!v:8l!v:@m!v:/m!v:BQ!v:'}Q8e!v:1M!ys2h!v:,!tO$S:~fQ!ys2b!v:,!sJ$!sG'!ys-i!v:0l!v:&~O3Q:}!v:/S;0Q1;fnfmO2S;1!yq+5!#4h&n!vC&;2!vC8o!vC@p!vC/p!vCBT!vC&;3Q8z!vC1P!vC190!vC,!tO$S;4fT!vC2s!vC,!sJ$!sG'!u8,93!vC0o!vC%;4O3Q;3!vC15!us8p!us@q!us/q!usBU!us'6!t&&!%#B$3O3S;7!v#,Q!v#1!uy%!%$7$;8!v3,!tg$S;9fU!#@H6!sV&:!v?,!sV$!sS'!#@H2Q!v6&8O!vN1p!s>&9O3Q;6!vN,S;;Q1;frfqO2S;<!yi%!vW1r!vW@s!vW/s!vWBW!vW%Q9=!vK%=!vK,T!yL2Q!v?,!s|$S;>fX!v?19G!v3,!sJ$!sG'!yL-T!u|0s!u|&>O3!uA6t!uA/t!uABX!uA%!vh/?!uD,U!u%%!#u>3!s>&!#u>,!t6$S;BfY!xl7!#pO%!u\'!sS$!sP'!xi3U!uS&A!xi2t!s>&B!uk8u!uk/u!ukBY!uk1S;CQ1;fvfuO2S;Df!&aB&!#jy$;E!wq-n!uh,w!sD%Ff\!x=2!#YK,!sJ$!sG'!x=-q!uP0w!uP&F!uP8x!uP/x!uPB\!uP3!#Un3Y!u,%!#Un,!sz$S;If]O2O3S;J!x+3Y!x+1!sV$!sS%!x+5Y!uB&H!x+2x!s>&I!uZ8y!uZ/y!uZB]!uZ/S;KQ1;fzfyO2S;L!#9B'9!$'f,z!u#$_!uT%!#Vu,:<!uK,{!sJ$`!uK3:>!u<0{!u<%!s}%!sY$!uE8|!uE/|!uEB`!uE1N!wD3]!wD1!su$f!&-4$;O!wG5]!tq/]!tq'!u:-|!sG/|!u:<}!u:/}!u:Ba!u:,S;PQ1;f~f}O2S;Q!wW+:K!u:,~!u:$c!u:%R!w60X!tz/p+01@!t}-!s6&!u$9p+01A!u'-!s6&!u-@d!u-/Sg01anQ1;p+01B!se%2g01bM!#Wg'!sz+O1S;T!$}@+;TO1S;U!$}/1;TO2!$}+$;V!$}+8;UQ5[!sd$!$}%I;TQ;!%l`&;TO2O<!u@$!$|~$!v=%4Q;VQ!%lM0!uG$!u,'WO2!$}7/!s7%!wj$!u,&WO2S;XQ;WO3S;Y!$2i&Q;W!$}:-;XQ1CO3S;ZO2O2!%9d1p+01!&fg&;[O2S;\!uK$>!$|U1p+01!&]H%S;]O2Q1HQ;]Q1N!ve%!sP2!&er&;^O2fq!sG6!&\y&;_O2S;`!$}K-p+01!$i+&;a!t0%!$y_'!sJ-!$T&&;b!%Ug1!${mEW2z!%Mp$W!s+$Q!$yp$!vP+2CQ;UO1Q;TO3g01bkS;c!sA$0!yY$WO1S;dQ1=O3S;eQ;Z!yI-OQ10!{/$!sq%O1!s?$0g01cV!t++f!{R-3!sZ%!t|$3g01d3!u/%O3i2X1y!uB$X!ys%S;fQ;dQ;X!zAKWQ;W!zA'!yA$gO<S;h!zG-!|#$!uj+dO1S;i!ye$Q;Y!uL$r!uL'!uA$!t3,!s9,!%mO$d!uT&!u>%O1!u-1jQ;i!sd/5[!vd&k!|^&!u@+!tW$2C!t90!s1-0!$Zd&!#3/%!t/'l!v7$kQ;hO<!un&;gO<f0O4!u@$!~]+[O1S;m!~]+;\!~U&n!~U:m!tz$[!~UM[Q;[!w:'[!~U6BO4Q;n!~U&!|X%!~A/]!~A3]O2S;oQ;]O!%0R+;]!~>0o!~>&p!~>-;^O!%~d&!|m%;!&wc$!wl'!sY&qfs!}T6!&``&;r!~G&!&w3$S;s!%g?&rg01e4S;tQ5zg01eTS;ug01f@S;v!sD%fiS;w!s1%gR!s-%h3!%YZ&;xg01hQS;!%b:$J!$a]&O1S;zO2S;{O3S;|Q!sF%1=O2S;}O3S;~g01i:S<0O2Q!tK$Q;uQ!tA$Q!sr+;zO1S<1O2S<2Q;~O3Q!sU$!%1l%O3O3Q!%1p&!%\X$!s+&`f2Q!%\O+<3f1!s5,!%=oAg01ifS<4!%lBO!%31?8Q!%]1+LO2S<5!%>M&<6!%?,C7tQ!sV+O7!tO<!%wR84O6S<7!t2G68!tb+8!t7%!%@5%!%A4Z9!sy/9!su+<8O8!%nyGO!s+$B!zc+!|i'{!{\&0f!&z/%>f!{o'0!%9v'Q!$\s$!|f+f2!sA$!'27-!%`C-!%o\$f!%S7$!|J-!&Tt&<:!sr%<:f5f6f7O5!%5,S!#:;/i2Y4HID!s@%YO4Q;eg01jJS<;Q10Q;mQ10!#9W+0O1Q;]!$j8%2f1Q1=f0O6!#8:+1=O1Q;[O3!#8P&!#:y$]O1S<<Q1=O3Q;p!#:v?;fQ<<Q5[!s[$!#5tJ]Q;!%4r&;]!#5t1f1O4!tC$S!tu3!&P@+!#50$3S<=!#:<G;j!sk+!sD/C!#9lP;l!#;x-;^Q;!%7B&;^O2!u/&<=!#9\,_O1S<>!#E;2_O!#E;%<?!#9d8<>!vn$_!vnM_Q;!%92&;_!#9d5EO4Q<?!#9d&a!#9d2a!#9d2aO2S<@Q;a!#9d-a!#9d-<@!|@,!s[&rO!&9G0;bO2Q;sQ3Ff!%^S&<!&>3%!|8/!&ib%Q1NO2!}i,!#7|2|!#8,21=O1O2S<AQ;}O3S<B!#8/3!#8,1<3f2Q5|!#7kC!#78C7t!#78%4u!#:g&<C!%C>'!#5RA!#7&8!#7sB<5Q69Q!t4+!t6-<7!#5k[!|X&f0!#X[$!$gk%f1O2O2f4!#5GC3Ffr!x70!%C]$1f8fj!#5<b!#54$i2Z3HZ!sE%Zi2[3HI!uZ%[i2\2HZ!s2$\!s8%O2i2]6HSlice!t>$]i2^6HLeft!'&t$^!%7TBi2_5HPu!sU&_!%P6<!sU'`4HWf!sT%`!sTEa6HBytes!s6$a!sVEb5HBit!sU%b!sUEc5HHold!s5$c!sUEd5HMod!vH%d!sUEe5HLen!ub%e!sUC!s+$T!s{Ef4Hc2o!s4$f!sTEg4Hc2h!s4$g!sTEh3H!'0N%h!t}H4!sL712=!sL15!sLCf0O1!sD-2!s/$!s'$!sFCi2i1o!{1$ii2j2H!'5a$ji2k4Hle!'JL$k!{%El5Hleft!s5$l!vEEm4Hpu!sT%m!sTEn3Hwf!s3$n!sS?2!sS$o6Hentr!#Qp$oi2p2H!u<%p!s+$!s{%!#Ru$<!'Lt-Q3Jf3O1O!'Ls3Q1>Q1AQ1TQ!'I4$VQ!'GY%YQ1[Q!'F-$^Q!'Da%aQ1cQ!'CO$fQ!'BC%jQ1kQ!'AJ$nQ1oQ1pQ!'6S$2PQ2UQ2Vf0Q!'/@$2XQ2Y!%7N$2\Q2]Q2^Q3CQ3H!%0-%3B!%0-/2Q3`!&^_&rQ1CQ3lQ3mQ3nQ4AQ!&]{$4GQ4oQ!&Vm/!&Vb-!&VW0!%{N$3!&T#358!%{L45D!%{545N!%zv+SQ13Q5UQ3J!#jc$Q1BQ5WQ2AQ2C!#fz$!%iL$O2O2S<D!#?w85UQ5\Q5_!sl&Q1r!%Vr%!sb'!x;$=S<E!s|&!#B7+!#9d&3J!#B:%<Eg01jfS<FfY!tR'!#T{'!#lV$<!&L+%<GQ<Dg01kJS<HfZO1!#?+%2CfZ!#<e$I!%qH&gO2S<J!%qH0g!#@d+hQ5g!#@Y,5g!#@Y-!%sZ$!#kE$<KQ7<Q!#@T-7>O2S<LQ1HQ7>!#R^$<M!sB&9zO2f!%oc&5oO2S<N!sO$B!sO&OQ1>Q6WQ6^!sK&:EO2f=!sX'wO2S<PQ!%n+'!$?4$!%n%3!s=$!tm%QQ6EQ!&D5&7!&@G$Q7QfF!&+Q~!&CS$q4cstr!s4$q!#=<&!&50~!&50@!&C36!&C$6!&Bu,!ye$Q!y`&<IQ<JQ!x]/<LQ!xG%9z!&Bc$HQ<NQ!x12:E!sB%=Q<PQ<QQ6NQ!&@?,7Q!wT~!wT/!wL~!wLF!&@E@!&@:6!&?{6!&?d,!w`K1CQ9x!w`75v!wX,!#gJ%7O!&=w~!&=w,!{s~!{sL!&=e5!&=M6!&=5,!w9IHQ9x!#4>-9zO2!|$8HQ5u!sO/:E!sO$!w[+fQ6gf0Q7RQ7O!&:-~!&:-,!|,~!|,G!&:41!&9x6!&9a6!&9J,!{|N!$qb$!&^9$!#4g8!sK+!$XZ$2!|>4!sD%!$J|$>!|G~!|G~!|GM!&9Z0!&#v$6q!&#k46x!&#`470!&#U4!#BE$76Q3J!wL$!&3r&!#BE$[!#BE2R!&4';78Q79!sl&Q!#B,$[!#B,AQ<Ff[!t5'!#B$'[!#B$'WO4S<SQ<RQ<H!$`H$!#A{&\!#A{$T!#A{%!#@x$U!#A{/7>!#A]'7?Q7>!#A{,7>!#A{-7?!#A{,V!&4r&mO2S<W!zo'NQ5p!tL'@Q!$dC$fBO2S<XO2fJ!#<3&DO2S<YQ1HQ:!#A~&ZQ1>Q7JQ7\Q7Lf8!sP'MO2S<[Q!&2a'c!$Rx$!&'G$<\Q!#CK':fO2S<]!sz$f!#4V/g!u$%^!tf0eO1fJO2S<_O2f!&DX&7VO2S<`!sj$n!sj0o!sj%a!&1}1iO1f!u4$b!&1}+!zY$!&&>~!&&>D!},+!&1w~!&1wF!&1l6!&1a6!&1V6!{70<TQ<UQ<VQ!z%3HQ<X!&0}$JQ<YQ!y]/1HQ7!&t8$f8Q<[Q!yD%<]Q<^!s^$_!sB%BQ<`Q<aQ7^Q7_f0Q<b!&/R~!&/RS!x:~!x:G!&/X:!&-[47bQ3J!$R]$Q1BQ7c!#5q%M!#5q2c!&-L;7eQ7f!sl&!#5q%M!#5qEM!t5'!#5q'M!#5q'IO4S<dQ<cQ<HfN!#5q-N!#5q$e!#5q%2eO2S<f!#5q/2e!#5S+kQ2e!#5q,2e!#5q/k!#5q,g!&1:&lO2S<!&u`9!#dx%S<iO2S<j!zO$!&u`%<k!s|&8oQ2AQ8!&-O'!&sw&7rO2S<lQ!&->-Q!#k%,S<mQ7vQ7wf0Q9B!&+GP!sR$!&&D-!z>&!x\$MQ4iQ!&+<-!vx0<eQ<fQ<gQ!uj+<jQ<!&R|&8mO2f<Q<lQ<m!#6D'98fEO2!tnh!&%95!%z<+!%x=2!t4$T!s+$!%x1H!%r9$8>Q!%lK&8OQ!%[I'8\Q!%Wf&!%T1'8jQ!%Nq&!%Iz$8rQ94Q95f0Q97Q!%<i$9FQ9UQ9Vf0Q9WQ!%0>$9fQ9rQ9sf0Q9tQ!$|E$:3Q:?Q:@f0Q:AQ!$pt$:NQ:YQ:Zf0Q:[Q!$fX$:eQ:jQ:kf0Q:mQ!$^a$:sQ:vQ:wf0Q:xQ!$Wf$:|Q;0Q;1f0Q;2Q!$QK$;7Q;;Q;<f0Q;=Q!$JO$;@Q;CQ;Df0Q;EQ!$EN$;JQ;KQ;Lf0Q;MQ!$@i$;OQ;PQ;Qf0Q;RQ;Sg01ko!$<F%!{b$!|6%tQ1u!$:U%!%Q%52u!$5C$u!$9_&3S<n!sE-v!sE%v!sE+!sB-w!sB%w!sB7qQ8tO1S<o!'D_'!sL'1S<p!sS2x!sS&qQ2xQ!sD4!'CY&!}q&rO1S<s!s=+!s}-t!s_132Q!sS%u!s1$!sD3!'Cc&1!~r'v!s:+p!$<c,<!$u=/39!ty&xQ39!ty$S<y!sG0<!sG&zQ3<!sG&{!#|M'3?!sD&|Q3?!sD&}O!$mG1!s$%!#s#,4!x98y!x9&<n!sQ-9!#6%%!sV1C!xiED!xi%~!xi:D!xi>!sB2!xa2!$pw$=!tJ2!xY%!s<4!xE1!sa&1!sK2!x=$!s<4!x+1!$AA&=!$P_/!w|%=0O1S=3!s?0!wt$!s?%4!wt+!wl%!s<%5!wlUC!wl0~!wl/!$GA%D!sM%2!#4`$!sb/E!wxEF!sB2!wu/F!wu>F!wu@!'v@$=6O1S=7!wx6!s?$8!w{>!sg&9O1S=:!w~6!s?$;!x%>!$EQ&=<!x%6!tM$=!x%6!s?$>!x%3!s<$?!x%UF!x%/!wB6GO1!$4$,129f1fffVO2!wr0f!wr>f!wr>f!wr;2qQ:lO1Q!w`12x!s<&!w]0!#65'!$uR$=@O1Q=!&:22!s<%!&:25!s^'O1Q=!&:62!t;%!&:62!s<%!&:6/!s9%!wE:!vH0g!vx1!vH0g!vH+!sB3w!sB%w!sB7!'WL&!$uq$=AO1!{M0!&3|$=B!s\2xQ!sP%xQ!sA4!vm'!sw&CO1!{]0!sw&!#5b132Q!sP$32Q!sA4!w-'g!w-&!{j/!$Mv%!w?2!tj$39!tj$S=E!wG2!sD%<!sD&F!wO/!sA%?!sA&G!wW7!#4@%Ip+01H!#4@$!wc'i!wc+I!wc4j!wc+!&+Y4j!wc+J!wc:j!vS%H!wc2!'MK$=I!wc5H!wc&I!wc:!sw&J!wc2!sw&K!wc5J!wc&K!wc:j!wc6J!wc9H!wc&IO1S=L!wc3H!wc&!u0&!w`+H!w`&!s>$!|4@vfk!w3+!'gv3!sB%w!sB7!w3'!$wR$=M!w32K!s=%NO1S=O!w63MO1S=P!s1$!sG$Q!w<8!t$&R!w<2!t$&SO1S=T!w?3R!w?&!sD$U!wB8k!wB6!$CD&=V!wE3M!wE&!tv$W!wE3M!wE&!sD$X!wH0M!wH&!sA$Y!wK5!|$&Mp+01L!|$/v!$y<$!wW$M!wW4n!wW+N!wW:n!u@%Z!wW2!&Xe$=[!{d5Z!{d&[!{d:!sw&\!wN2!sw&]!{d5\!wK&]!{d:n!wH6N!{d9Z!wE&!tj23<!sA&<!sA$S=!'ms/!sA%?!s\&!{b>wfo!vm+O!vm:!$yA$=_!vm2!%s~$=`!vm5_!vm&`!vm:!sw&aO1S=b!vp0!sz&c!vp5a!vp&c!vp:o!vp6O!vp9_!vp&`!vp5_!vp&!sA&!vm+_!vm&`O1S=d!vp3!{/&Qp+01P!{//w!${3$!v|$Q!v|:r!ui%e!v|2R!s=%f!v|5e!v|&f!v|:!sw&g!zk2!sw&h!vy5g!vy&h!vy:r!vy6R!vy9e!vy&f!vy5e!vy&f!vy2e!vy&!s>$!zf<!vL'!$z?$=i!vL2!%nA$=j!vL5i!vL&j!vL:!sw&k!vL2!sw&l!vL5kO1S=m!s1$l!vO:s!vO6S!vO9i!vO&j!vO5i!vO&j!vO2i!vO&j!vO3!zE&Up+01T!zE/!v['u!uK%n!v[2!${p$=oO1S=p!v^2!s_%v!sH%!{3$x!s_,V!s=%rO1S=s!v|8!s_&t!v|2!s_&uO1S=v!w#3t!zM&!sD$w!w#8v!w#6!']g&=x!w&3q!w&&!tv$!#VR2!sD%<!sD&z!w00q!w0&!sA${!w33!vD4!$|\$=|!vD2!$}9$=}O1S=~!vD8!s_%>0!vD2!s_%>!s'$2!vD2!sS$32Q!sD%3!vD8w!v0&>4!vG0!%mj&>5!vG3|!vG&}O1S>6!vG3|!vG&!sD$7!vG0|!vG&!sA$8!vG/!zR&Yp+01X!zR/!vS'y!tZ%9!vS2!$~A$>:O1S>;!vS8z!sH%<!vS2!'H~$>=O1S>>!vS3<!vS&!sD$?!vS8z!yq6!',n&>@!vP2!u9%!tX&!#Jb%!u9+!tX&BO1S>C!vk2!sS%<Q!sD%D!vk/!sA%?!sA&E!vk1!u|4{!t3%F!u|2!%d:$>G!#4m3!sP$32Q!sA4!uv'{!uv6!'b?%!us8!tO&HO1S>I!uv0!tR&J!#503>!#I%%!sA'!up+!#I%%!s>%!yX2]p+01\!yX/!uy'}!u$&!uv/!'c[$>KO1S>!#JP02!s\&~!u^'2!s\,^!u^6!v6'~!v66^!v6>!sV$S>M!y'2!'P5$>N!v35!#Go%!sA'!v3+!#Gl%!s>%!xx5!u6/@!uJ6_!uJ=!sY0!s:-_!uM=!sY+S>O!uP2!%_1$>P!uP5OO1S>Q!s1$P!uS2O!uS&P!uS,!x^&ap+01`!x^-!uK/B!u_6a!tN%RO1S>!&04/<w!uT0b!uT5<y!u@0!'S5$>T!sK2{!u8$T!u8-<}!u3$T!u3/!sU'=2!tD0!%Zz5=3!tD0!%Xd$>U!sK24!tD$U!tD-=5!tD$U!tD'!vO&ep+01d!vO-=<!tP0!'7R$1S>!#OG/=E!tS0!#]i$>W!tS2F!tS$W!tS/G!tS$W!tS,!yA7!&bX$>X!yA2!#[0$>Y!yA5X!{k&Y!y>2X!y>&!s>$!ui+ip+01h!ui/L!t60i!t6%ZO1S>!&%w/=XQ3<!sN,!#X'$>\!uV/Y!t>$\!t>'!ts-!s]+!+R7$>]!u&%!s=+!#Tc$>^!u92]!u9&!s>&!u7$mp+01l!u7/^!sq0m!sq%_O1S>`!tj,dQ3?!sK,n!yq+3m!%=l$p+01!%IQ+!#}?$!%3b&!&=_$>aO2S>b!sF-F!sF1cO2S>!&%#$!%/76!'+M&>eO2Q1HQ>eQ1!+p_$>f!tt$!%ct+!sU0g!+pe$>hO2S>iO2S>jO2fgQ3mQ>bQ>j!$VO%!%:u&p+01oO1O1p!#FQ$Q1rQ6!#|B$;S>k!'2e4!sW+O1S>lO1S>mQ3Jp+022!$:B'VQ1CQ>l!+=%$2C!sC&!$'Z/>!%%K9>mQ5[Q>l!$neK>lQ>l!$'N%>lO2O<!t],!$+@$!tj'!$+CA!sM$!t|-!$+I&!uQ+O<!$o^$nO4S>oQ>nQ<Hp+023!$+R,!s6&O2S>p!%6=421!vW'qO2S>r!$+i/>qO!$p?0!sK%sQ>q!|/+BQ>q!$+t->s!$+t+>t!%6=4!un%O1S>uO2S>!'1W$!z+62!,&m&>wO2S>x!z/$w!$+I$>y!uT'!yI,2!&>q$>zp+01YO2O2p+01a!t#6!&=1%S>{O2S>|Q!$q^02!,$k&>}!t;&~!$qd<{Q<BO3S?0!$qI;b!'o%Z!%%eE!'_`'?1Q<!%#wF!'h1,!t,C9Q!'6m+dO3S?!'B>&!$q=[>Q1{!'yu$!+$Z&2Af2f!y@$!%#\Ep+01]!wo0!&;j%S?3!xZ%]!xz,!&8+$?4p!#Rx&n!$q`a!$0o&>afcO6Q3mQ>dQ>i!#4h&0!#6I+!#4h/>kQ!}M3>pQ>rQ>tQ!{a+>xQ!{7,!sp,!{7&?5!{72>|Q>~!#35&!'<I1!'febdQ69Q6;!yn+6!yGNg01mHS?7!yL0!%-^'?9!yMI!yD'B!wc%S?:!v8+!'g6$O!'g85f0!xn&F!xn1!#h8$!$T4/!xi^cf_!xi&fQ>h!xi,>l!#:G,1>Q6F!'Jn$!#;b$!#:V$!xuM>!xx-!{S-!&Q#%S?<!x}&S?!+=P%?=!t8'!y54!#4]1<2Q!$~}?!#4ZZ?1Q?6!%4~e!'O4&1NO2S?>!%#Q2!tL;9!t$A?8Q6cQ!su+!#4pLQ!#4g,Q?!%'X$f!$?C$!wm/!#4r$S?!+AH%??!xg+!#5&8!zk'?3p+01Uf1O4!z^ief{O6!zU$!#Bf0!#jC&1P!#C'$f0Q1S!$>=%!tR$\Q>gfw!$>U%4O4Q1:p!#CF$e!s1,!#5A,!zU-0!zU'@!uC$O2S?A!vS$3Q!+c1$!zz%!{l';c!#CA%?AO1S?B!{t%!#C$,?AO2S?!#@E/!#Bs8?BQ?C!#BnI?AQ?A!#As%?AO2O<!t'$!t3,!#B7/!#Ab$?D!%Id%!t}%@O1S?E!#CM%3!#E+0?@!#E+-3!#E+1?F!u7:EQ5[!t#$!u<K@Q?@!u<'@!#E+,3!#E+-!+Xy$!#E+C!us/?D!#Du&oO4Q?F!#4T%4!#Dr14!wS%!$JF$0Q>up+01WO2S?GO!%5~0!s7%!#De,?GO2S?HQ?G!#De,?G!#De-?H!%5~220Q>wp!#ax$!#6Z$!tJ%?<!t=3<!t=3<O2S?IQ?<!t=/<!t=0I!t=3>{O!%7=0>}O2Q>~Q1Bf!vL':O1!#6e$d!sJ&?!'[y$!{y0!&Nf&!%7N%!s%+!xL'!s%'!%H^:<!|^$JO2S?K!#7_+;}O3!#7a%S?L!sc<3JQ?JO1S?MO1S?NO2S?O!sJ0?MO2S?PQ<A!sv+!ss4w!s+$xQ?OO3S?Q!s=&?KQ?0!s[3?L!%JG-!%JK<!%J7$f2!+$5%4O2S?RO4S?Sf!sP93!s<0!s\%5O2S?Tf5!%K-+!s2/!s43!#:kB!%KEQ!%It87O!%J}B!%;H'JQ!+X&%2S?U!%;c0!+&'%!sA$V!%KOD!#;4?V!%J6/!u-;8O6!%KIF!%Nas!#DM$?V!++u+!%>[&1S?WO2S?XO3S?Y!u5+!%MmD!sS+!%NyS9O6S?ZQ!%NLf8!w<$d!%@lJ!x0@U!#N<,d!#AI&!#9H'3!%Ax`!wjGX!#I''[!vY;:O6S?\O7S?]!#JAI;!v@0S?^O8!s$'!#BkFi2r4__x!#@D$ri2s4__x!$_}$si2t4__x5!s4$!%7L$Bi2u4__p!#?_$ui2v4__p!sd%vi2w4__p!sd%w!#7J>1qQ1>f5!#9'$f4f2!#9G+!%RN$2S?_f6!#:?$!$^r-0f3!#5;$`!#9i&f1Q?`!se&f8Q;q!s[%BQ1Cf!#A9$f7Q2Af4!#>|-Q1>Q96f<!sF%5!$j~$!#E,/!s+5!#SC0r!s+$s!s+$t!#SU$!s+$u!s+$v!s+$w!#Sg'`!#:h/!,U{&?a!tx%20Q?!#kh&!#<;,f5Q1CO3S?b!#=#&aO2f5!sv%?a!#<&%>O1f7f6f8f9f:!#=m$>!#FvNi2x2z!#GP$x!s+$P!#G0:O!#aP0!$aK%S?cf|O6!#CW&c!#Eq$!#V9$23p+022p+01Rf0f1O4!x<$!'J{Ep+024p+01TO3!,46;!sF%1O!&'';!#Gb$!%r@0!&piA!uY0!&s_%S?!%rU%S?e!,4<;!sV,!sC/!'@,%!sC2!,4<A!sT&Q!#h8-!&qc$?fO3Q?e!tP2IQ2AQ?fQ?d!&#?0!,4?$?f!#Y;+!tR%!sK&!,4??!tB-g!uJ2!'M%&!sI'!sB/!'M%&!sB7!'M+&!sB7yQ2xQ!t84~!#y}/!t]&!$5o23Q32Q!s<47!#qe/!x7&!sH0:Q39!tA4!,4<$!s<'!s9%@Q3?!s9&O2!s$I!yk$!'MmR!{Z0!'L>2!wB6UO1O3S?i!'N4^O!#6`&!}JJ5!tG%!}JAU!}JCV!}J2V!}JNU!}J'j!}J'k!}J@U!}J?U!}JPU!}J2!$7Q$?lO3Q?k!}J8lQ?j!}J8l!}J,U!}JD!$8V&?i!s=-!|x/U!|x>U!|x7=o!|x@!uO&m!|x8m!|x@U!|x;!tA3!|x%!s<'!|x-!s9%O2!s$I!|x\!{0+!|xFV!|x%n!|xa!#zE$!~A$23!#zE$!}+J6!tS%!}+AV!}+CW!}+2W!}+N!$=f&?o!}+'p!}+@V!}+?V!}+PV!}+2!$@=$?qO3Q?p!}+8qQ?o!}+8q!}+,VO!#;PE=r!tv'?!$s30!}1,V!}1>!sB3yQ!$Bw1~Q!$BO13Q!$BB17Q!$Ax1:Q!$Ak1=Q!$A^-@Q!$AQ2!s$?!|K4!,]a<!zR4!#wz%!zR@!#xB$!zR>27!zR127!zRB>}!z>'r!z>?!#yc%!z>9!sC/!z>E26!z>1!sd%S?sO3Q?r!z>8sQ>}!z>8s!#pX+6O!#BhM!tB'!$x&1!#4R-2!&ye2!zc-!sB4!zc-!sB4!#Bh$!t83!#8n/!t]'u!#7x1!#8n$!s<3!#8n/!#~D&!sH0!#Bh$!$zW2!#Bh$!s<&!{D'3?!s9&O2!s$I!{I3S?v!#8qK!{I+!#8qD!zw$3S?w!#8q`S?x!}7P1W!#8cAW!}7B1X!}711!'8ZA!#8c/!$L&&?y!}K'z!#8c?W!}K>!sC/!#8cEW!#8c1!$N\$?{O3Q?z!}K8{Q?y!}K8{!#8c+W!}KG=}!}<=!sh$3S?!'/G,!#8|/W!}?=!sB4yQ!$QW1~Q!$Q/13Q!$Pz17Q!$PU1:Q!$PH1=Q!$P;-@Q!$P-0!s$A!|Y1!zfL8!|,%!#8w@7!zfB28!zf1!$#p$!zfI2!-3X&?!#93'~!#93?7!zf>!sC/!#93E7!#931!sd$S@0O3Q?~!zf7@0Q?}O2S@1!zi5@!$-C,7O!#96N!tE&2!u0'?wQ!z_8!#4u$Q!z_8!sB4yQ2xQ!sz,!zd+!#8x-!tG&3!#8&13Q32Q!s<4!#8x0!w|&!{6239!tA4!#8x$!s<'!{@'3?!s9&O2!s$I!#8x2f!{CG9p+01Y!#7'AY!{CB1Z!{C1!$WS$!#7'I!,9l&@!'bE&@5!#7'?Y!{C>!sC/!#7'EY!#7'1!$[m$@6O3Q@5!{C86Q@4!#7'6@6!#7'+Y!{@G>:!u;2!#7'-!$L91!#7$/Y!{G=!sB4yQ!$^+1!#S+0!ue&7!{B87!{B?!w{'O!{B4!uN3!{B%!s<'!{B-!s9%O2!s$I!{B'!{5>2p+02:!z<%!{5AZ!{5C[!{52[!{5N!$`l&@!']o&@9!{5@Z!{5?Z!{5PZ!{52!$ai$@:O3Q@9!{58:Q@8!{58:!{5,Z!{5HB!{5>ZO1O3S@;!sE-!{8/Z!{8>!sB3yQ2x!t;5~Q!$es13Q!$ef17Q!$eD1:Q!$dt1=Q!$dg-@Q!$dZ0!s$A!z\%!#?7K<p+02;!#?7A;!zcB2<!zc12<!zcB?!&bQ%S@<!#>{?;!zO>!sC/!#>{E;!#>{1!sd$S@=O3Q@<!zO8=Q?a!zO8=!#>x+!-KI&@>!zRA!#>{'!tE&?!za=!sI$!sB/!#?9-;!z^=!sB4!#?9$!t83!#?90!t]&@!sK1!#6u%!s<3!#?90!#vw%!sH0!#?9$!tA2!#?9%!s<&!{:'3?!s9&O2!s$I!#?96!{<64!{<'1\!#6yA\!{<B1]!{<11!'NuA!#6y/!,Pl&@!'O2&@B!#6y?\!{P>!sC/!#6yE\!#6y1!'OB$@CO3Q@B!{P8CQ@A!{P8!$^|,!tR%!#GJI!tB'D!{M=1\!{M=!sB4!#7,-\!{M8D!{M?!t]'E!{M8E!{M?!x7'O!{M5D!{M8D!{M5D!{MO!xM'!{8,5p+02=!z?%!,zW%!+2{/!{?4]!{?C^!{?2^!{?N!+~w&@F!{?'GQ!'|k,!un$8x!{?,]!v\38y!{?,!sC-!'}A'!uE'!'|60!sT&!{?0!$ua$@HO3Q@!|i2!'}w$@HQ@F!{?2AQ8~Q91!$FL$@H!{G,]!{G/!$A0$9!+<j,PQ8u!+a/1!%Q}1!t]&!%DV2!%O&-]!{Z41!{Z+!sB3!%SF-!sB2!%Rv$!t83<sQ!$x`0!%R\$>!%B{1!%RY1]!{F5!%RV$!t,4z!{F$!%D{-!%RP$@I!{FM!#?~K@p+02?!#?~A?!{OB2@!{O12@!{OM2!-_\&@J!{O'K!#@:??O!#7h<!sC/!#@:E?!#@:1!sd$S@LO3Q@K!#7h7LQ@J!#7h7L!#@:+?O!#7hM!tB'!%E;2!#@7-!#?A2!#@7-!sB3!#@7-!sB3!#7h$!t83!#@70!t]&!%#D2!#7h$!s<3!#@70?O!#7h:!tA2!#7h%M!{H-!#7h%MO!#@7a!{G0!td%p+01_!#7w'3!#7w>`!{NB1a!{N11a!{NM!t'%O1S@O!{N'PQ!+-p,!u}$9;!#7w+`!vk39<!#7w+!sC-!+/F'!#7w'D!#7w2`!#7w1!']i$@QO3Q@P!tP2A!{5$QQ@O!#7w39AQ9C!#7w%Q!#7w+`O!#7w4C!#7w-9:!+r$499O!%>A0!tb&R!{n44!{n'1!%IC2v!sB%v!sB7w!sB%w!sB7x!tL&xQ!t=4!%20&!$jM$@SO!%230!ts&!$7o132Q!sP$32Q!sA4!%1s&!+7J&!#8a-`!|?69!tj%39!tj43<!sA&<!sA+!s>%?!s>&?!s>&O!|JF!#A6+!{j3!%/'$@U!{m?b!{m2b!{mNa!{m'V!{m'WQ9!-K41!+3F&!sV,!sC/M!{m,!sC/V!uH2!+0h0!sT&!{m0!ua&XO3Q@W!tP2P!{L$XQ@V!{m5PQ9R!{m&X!{m,a!{m6R!{m0I!{m6!%^^2!tb&!#`d2uf5!{m+a!{m45!{m+!sB3w!sB%w!sB7x!tL&xQ!t=4!{m'!+4~$@Z!{m%>R!{^5ZO1Q!%5C0!{Y+5!{Y6a!{Y9!%_F%@!%1F4!sA%<!sA+!{Y+!%=@%!s>%O!{WH!#AIIDp+02C!#AIACO!#AIAD!|212D!|2M2!%z>&@[!|2'\!#AI?C!vr3!#AI-!sC-!#AIEC!#AI1!%|m$@]O3Q@\!#AI7]Q@[!#AI7!$vA,C!|&/!#AIC!tB&^!{j4!#AI+!&$\$@!+6x,!#AL/!&$\4!#AL+!sB3!#AL$!t;3!#AL0!t`&!%ZM2!#AL$!s<3!#AL0C!{X6!#AL$!tA2!#AL%!%7[/!#AL$^O!#ALd!#852c!z~B1d!z~11d!z~M!%?Q'!z{$!tB%!/-w%!#6c0\!#85+d!vC3!+>-&!sC2!+<['!#85'c!#852d!#851!'n'$@aO!'FM9e!u`2e!u`N!th%1S@b!uc%!uW2`!{o$aQ@b!#9<4`Q9b!#9<%a!#9<+!sw%!#9<0b!#9</Z!#9<5YO!#9<0!ui&c!|P48!|P'!sI$!sB/v!sB%v!sB7w!sB%w!sB7x!tL&xQ!t=4!#9<&!%%w$@!yh$!#B',!ts&e!{m22Q!sP$32Q!sA4!#9P&!+Eg&!#9P-!wP&!sV09!tj%39!tj43<!sA&<!sA+!s>%?!s>&?!s>&O!}%F!x_-j!{8,e!{84k!{8,!sC-!+>j'!{8+p!{83e!{82!sd$S@f!{8;f!{82f!{8N!%Hs&@g!{87!+@[$@fQ@g!{841]Q9o!{8&!$Yu,e!{86o!{80h!{86g!{82!ui&h!{849!{8+e!{849!{8+!sB3w!sB%w!sB7x!tL&xQ!t=4!{8'!+C0$@i!{82!ts&j!{85i!{8&j!{8:!$x6&>!%uR2!tY$39!tY43<!sA&<!sA+!{#+g!{#&h!{#I!#AOKHp+02G!#AOA!,8n?!sl$!z[12H!z[M2!'Pj&@k!#AO&l!#AO?G!}:3!#AO-!sC-!#AOEG!#AO1!&+C$@mO3Q@l!#AO7mQ@k!#AO7m!#AO+G!|'/!#AOC!tB&nO1S@o!t#0!#AR-!&054!#AO+!&054!#AO+!sB3!#AO$n!s<2!#AO0!t`&!&Bu1!#AO%!s<3!#AO0!&/-6!#AO$!tA2!#AO%n!{L/!#AO$nO!#AOc1!+4P&!#|j%!#7d&g!tj39!#jm,!+$G,9!'yX2!+H90!sT&!#7d/!+#@$@q!#7d:i!|/11i!|/M!th&1S@r!#?v7}!z>$qQ@r!#?v4}Q:!-gK%@!$V1,hO!#7d3:!-gH/9v!#7d5uO!#7d0!ui&s!yb2uf<!zt'1!#6i2v!sB%v!sB7w!sB%w!sB7x!tL&xQ!t=4!#7d&!+M_$@!%rq2!ts&!$O122Q@!%rn%!sA4!#7d&!+R\&!#?v-h!{E69!tj%39!tj43<!sA&<!sA+!s>%?!s>&?!s>&!{LC!#?t-!+L}&!y[+!t@%!+KR'!zq+=!zq3i!zq2!%]]$@v!zq;j!zq2j!zqNi!zq'w!zq7!+M7$@vQ@w!zq4::Q1e!zq&v!zq,i!zq0!+]m'PQ:5!zi5:!-nv%>!$3<2uf=!zZ+!+]@2v!sB%v!sB7w!sB%w!sB7x!t=&x!t=5!zZ'!'Y?$@x!zZ2!wG&y!zZ5x!zZ&y!zZ:=!zZ6i!zZ8!tj$!%c+03<!s<%3<!u$+!zU'!s>%?!s>&!zSE!#?JILp+02K!#?JAKO!#?JAL!zN12L!zNM2!&9=&@z!#?J&{!#?J?K!vi3!#?J-!sC-!#?JEK!#?J1!%49$@|O3Q@{!#?J7|Q@z!#?J7|!#?J+K!{v/!#?JC!tB&!$UF=2K!{u4!#?G+!sB3!#?G-!sB3!#?G$!t83!#?G0!t]&~!zl2!#?G$!s<3!#?G0K!{L6!#?G$!tA2!#?G%}!{G/!#?G$}O!#?Gg8Q1@!/[8$!#77+!+<j,!+Um'!#77'L!#772l!#771!+8O$A0!#77:m!{g11m!{gM!t&%O1SA1!#777HQ2AQA0QA1!#774HQ:J!#77$A!%\t,l!z?/!#?&%J!#?&-:D!#7?5CO!#?&0!ui&!$T%2uf@!zW'1l!zW4@!zW'!sB4w!sB%w!sB7x!tL&xQ!t=4!#7N&!%yy$A3O!#7N0!ts&!,'0132Q!sP$32Q!sA4!#7N&!%{M6lO!#7N7C!#?&$!tj33<!sA&<!sA+!s>%?!s>&?!s>&!{/C!zR$S!zR3W!zR3m!zR2!%s1$A5!zR;n!zR2n!zRNm!zR'6!zR8T!z1$5QA6!zR5TQ:V!zR&5!zR,m!zR6V!zR0P!zR6O!zR%>_!zC4A!zC+m!zC4A!zC+!sB3w!sB%w!sB7x!t=&x!t=5!zC'!+\'$A7!zC2!wO&8!zC57!zC&8!zC:A!zC6m!zC9!&&[%!tj33<!sA%!%x{,3?!sT&?!sT&!z<C!#>iIPp+02O!#>iA!,?y?!sl$!zT12P!zTM2!-#e&A!,,1&A:!#>i?O!vg3!#>i-!sC-!#>iEO!#>i1!&K=$A;O3QA:!#>i6A;QA9!#>i6A;!#>i+O!{|/!#>iC!tB&<!{s4!#>i+!&NO2!#>i-!sB3!#>i-!sB3yQ2xQ!t84!#>i0!t]&=!zO23!{X$!s<3!#>i0!&M}6:Q39!tA4!#>i$!s<'!s9%@Q3?!s9&!{@A!s$,!#>i6?Q1@!/q-$!xk2!+aJ0p!%co$!xk00!up%>!#6x921!{J21!{J??E!#6_5_!y@$>!%`z$!wI/AQ:_Q:a!#6_%>!ya,0O!#6_4a!#6_/]!#6_5\O!#>3/!uP'!$:$2!/i|$!yy%0!yy4D!yy+!sB3w!sB%w!sB7x!tL&xQ!t=4!#6n&!&s{$A@O!#6n/!ts'A!yA22Q!sP$32Q!sA4!#6n&!&t9%!zJ00O!#6n7\!#>3%!tj23<!sA&<!sA+!s>%?!s>&?!s>&!zOA!z12!+dS0!yY'!z1/!#5O%B!z1;2!z122O!#6U@>q!#=o6!+fr$ABQ>q!z642JQ1~!z6&B!z6,1!z65!/x>-!+jE$!z6323!z62!uU&!#~j2!,~L$!z6%!#7q2v!sB%v!sB7w!sB%w!sB7x!tL&xQ!t=4!z6'!/uO$AD!z62!ts&E!z65D!z6&E!z6:E!z661!z68!tj$39!tj43<!sA&<!sA+!z6'!s>%?!s>&!z4A!#>%ITp+02S!#>%ASO!#>%AT!zR2TO!#>%L!&XK%SA!$SU&AG!#>%?S!vj3!#>%-!sC-!#>%ES!}12!&Zw$AHO3QAG!#>%7HQAF!#>%7!$SM+!tR&!#>%J!tB&!$S:4!#>%+S!{v4!#>%+!sB3!#>%-!sB3!#>%$!t83!#>%0!t]&!&NW2!#>%$!s<3!#>%0!&]\6!#>%$!tA2!#>%%!&qK/!#>%$!$SNM!#Ul:!x\'8<!x\33!x\2!&90$!#6d94!{824!{8B>!#e:7!+rM$>zQ?<!#6d38FQ8?!#6d$>zQ?5!#6X0!----PQ8A!-;x5@O!#6X0!$G@$A!#[R2!,xT&!sI'!y`1H!y`+!sB3w!sB%w!sB7x!tL&xQ!t=4!#6X&!&IU$ALO!#6X0!ts&!$Q-22Q!sP$32Q!sA4!#6X&!+Au%!z104!z169!tj%39!tj43<!sA&<!sA+!s>%?!s>&?!s>&!z4?!xK-!+tB+p!&>n&SANQ>{!xZ5XQ8Q!#<@%N!#30+5!#30-!xf&Q!xf0S!xf6R!xf2!tG&!#IO2!,{D$!xf%5!xf4I!xf+!sB3w!sB%w!sB7x!tL&xQ!t=4!xf'I!t\%P!xf2!ts&Q!xf5P!xf&Q!xf:I!xf65!xf9R!xf&O!xf5R!xf&O!xf2R!xf&O!xfA!#<>KXp+02!%A=A2!%A=B2!%A=12!%A=M2!%A=&AR!#<>&S!#<>?!%A=>2!%A=O2!%A=1!sd%SATO3QAS!#<>7TQAR!#<>7T!|4,!%A=G!{t+!tB&!%\V2!#<>-!%@i2!#<>-!%AI=!sB4!#<>$UO1SA!/ms0!#<A0!t`&!sd2!#<A%!s<3!#<A0WO!#<A:!uV2!#<A%!&[Q-!#<A%UO!#k/f3RQ!%>A1nQ2AQ?4Q?;!#4o0!-#@-PQ8^!#4o2t!wt0!$?g$AX!wt4L!wt+8!wt4L!wt+!sB3w!sB%w!sB7z!wt$!t823!#4T0!t]&!$RK24!wq$!s<38!wq08!wq6;!wq$!tA3>!wq$X!wq/A!wq$X!wqA!uB-AQ8hQ8!$E{%!|}+9O1O1!|F,9O!#9T4!$F//8d!#9T5cO!#9T0!$<?$A!#}[4M!wh+9!wh4M!wh+!sB3w!sB%w!sB7x!tL&xQA!#}[:!-#B$A[O!w~1!ts&!${_132Q!sP$32Q!sA4!#9T&!sw$!#9T19O!#9T7c!#9T%!tj23<!sA&<!sA+!s>%?!s>&?!s>&!xF=!#9RI\p+02[!#9RA!,Y9?!sl$O!#9R0!%+3%!#9RG!&rK%SA]!#9R&^!#9R?[O!#9R=!sC-!#9RE[!#9R1!&sH$A_O3QA^!#9R7_QA]!#9R7_!|2,[O!#9RN!tB&!$i+2!#9R-!'842!#9R-!sB3!#9R-!sB3!#9R$!t83!#9O0!t]&aO1SAb!zQ0!#9R$!$b51!#9R1!&w_6!#9R$!$Y,2!#9R$`!{B/!#9R$`O!#}[gAQ8oQ8mO2Q!%8S&!#4\%s!#4\/w!#4\5v!#4\1!$97$A!$Se4P!wh+!#ia2v!sB%v!sB7w!sB%w!sB7x!tL&xQA!$Se:!&jN$A!$Se1!ts'!$Se4A!$Se%A!$Se:!&jJ%!x60<O!#4\7v!#4\%!$Se4!sA%<!sA+!s>%?!s>&?!s>&!x5;!we,;:!we/!,HD'!,4X$AfO!-fd5!s<$!wv/!$6S$A!&'Z4Q!wv+=!wv4Q!wv+!sB3w!sB%w!sB7x!tL&xQ!t=4!wv'!u1&h!wv2!ts&i!wv5h!wv&i!wv:Q!wv6=!wv8!tj$39!tj43<!sA&<!sA+!wv'!s>%?!s>&!wt;!#9RI`p+02_!#9RA!,`%?!sl$O!#9R0`O!#9RL!,bn&A!&&$&A!&&$?!sV&!sC/!#9R,!sC-!#9RE_!#9R1!'$=$AlO3QA!&&$7AlQA!&&$7A!&&$+!tR&!#9RJ!tB&!$$:2!#9R-!$$;2!#9R-!sB3!#9R-!sB3!#9R$!t83!#9R0!t]&!$OW2!#9O$nO1SA!$RE/!#9R1_O!#9R:!&'52!#9R$m!{@/!#9R$mO!#9Ra!$]f$!-6o,PQ9K!$M$5J!#4A1!$3F%!'o62!-1A$!wO%@!wO4T!wO+!sB3w!sB%w!sB7x!tL&xQA!'pM:!&8t$Aq!#4A1!ts&r!vl22Q!sP$32Q!sA4!#4A&!&92%!wu0@!wu69!tj%39!tj43<!sA&<!sA+!s>%?!s>&?!s>&!wr9!wU,!#9%'!&1W$As!#9%7s!wf2!$0i%!%ys4U!wf+A!wf4U!wf+!sB3w!sB%w!sB7x!tL&xQ!t=4!wf'!u1&u!wf2!ts&v!wf5u!wf&v!wf:U!wf6A!wf8!tj$39!tj43<!sA&<!sA+!wf'!s>%?!s>&!wd9!#9#Idp+02c!#9#A!$tzB2!$tz12!$tzM!t'%O1SA!#kA%SAx!#9#?cO!#9#=!sC-!#9#Ec!#9#1!sd$SAyO3QAx!#9#7yQAw!#9#7y!#9#+!tR%!#9#J!tB&z!{n4!#9#+!#En2!#9#-!sB3!#9#-!sB3!#9#$!t83!#9#0!t]&{!zJ2!#9#$!s<3!#8|0!x7+|!sK0!#9#$!tD2!#9#%z!{>/!#9#$zO!#KSdPQ9[!#8q5!'Uh1!%+`$SA!$NH4X!wA+!%ST2v!sB%v!sB7w!sB%w!sB7x!tL&xQ!t=4!#41&!-4%$A~!#411!ts%B!$0[132Q!sP$32Q!sA4!#41&!-6s$!#410!$/v%!sV09!tj%39!tj43<!sA&<!sA+!s>%?!s>&?!s>&!wb7!wB0!#8o$!%oB$B1!wN2!$'D$B!$K?4Y!wN+E!wN4Y!wN+!sB3w!sB%w!sB7xQ!tL%xQB!$K?:!ts&!$K?1!ts'!$K?4B!$K?%B!$K?:Y!wN6E!wN8!tj$39!tj43<!sA&<!sA+!wN'!s>%?!s>&!wL7!#8WIhp+02g!#8WAgO!#8WA!,p>-!s6&O!#8WJ!'w2%SB5!#8W%B6!#8W?!$mX3!#8W-!sC-!#8WEg!#8W1!sd$SB7O3QB6!#8W6B7QB5!#8W6B7!#8W+!tR%!#8WJ!tB&!#if2!#8W-!#RO2!#8W-!sB3!#8W-!sB3y!{g$!t83!#8W0!t]&!#f[1!#8W$!s<4!#8W0g!{C6:!{>$8O1SB!+%>0=!{<$8!{</@!{7$8O!#]+gqQ9wO1Q!$wu3\!vt+H!vt4\!vt+!sB3w!sB%w!sB7xQ:6!#3b$!xB+!$%t$B!%nO2!#3q&!%ed$B!']61!s\'!$Gx22QB!']3%!sA4!#3q&!%ez%!wT0H!wT69!ty%39Q!tj33<!sA&<!sA+!s>%?!s>&?!s>&!wJ5!v}0]!v}+!$3o2v!sB%v!sB7w!sB%w!sB7!'aD&!%b<$B>!w12!$$?$B!$E0:!s\&!$E02!s\&!$E04B!$E0%B!$E0:]!w16I!w18!ty$39QB!$E04!sA%<!sA+!w1'!s>%?!s>&!w/5!#7zIlp+02k!#7zA!,y~?!sl$O!#7z0!,z+A!#7z/!+#,%SBB!#7z&C!#7z?kO!#7z=!sC-!#7zEk!#7z1!'Sz$BDO3QBC!#7z7DQBB!#7z7D!#7z+!tR%!#7zJ!tB&!#?l2!#7z-k!|,4!#7z+!sB3!#7z-!sB3!#7z$!t83!#7z0!t]&!+:71!#7z%!s<3!#7z0kO!#7z:!$G%2!#7w$EO1SBGO!#7z1EO!#7zguf_!v^+!$p:4`!v^+L!v^4`!v^+!sB3xQ:Q!#3Y1!'Z[$B!#862!#3Y&!%\Z$BI!#3Y1!s\&!$A[22Q!sP$32Q!sA4!#3Y&!%\]%!w>0LO!#7d7Q!#3Y%!tj23<!sA&<!sA+!s>%?!s>&?!s>&!w23!v_0a!v_+!+0$4a!v_+!sB3!#7F&!%Xo$BK!vk2!#~1$BL!vk:!s\&M!vk2!s\&N!vk5M!vk&N!vk:a!vk6M!vk8!ty$39Q!tj33<!sA&<!sA+!vk'!s>%?!s>&!vi3!#7DH30p+02o!#7DA!-'k?!sl$O!#7D/30O!#7DL!'^E&BO!#7D&P!#7D?oO!#7D=!sC-!#7DEo!#7D1!+1f$BQO3QBP!#7D7QQBO!#7D7!%i`+!tR&!#7DJ!tB&!%iH4!#7D+!&nP2!#7D-!sB3!#7D-!sB3!#7D$!t83!#7D0!t]&!$Nm1!#7D%!s<3!#7D0oO!#7D:!%aH2!#7D$!%hm/!#7A$!%hhM!#7A>vfc!v?+!$hN4d!v?+!'rb12xQ:d!#381!#|e$B!&}'2!#38&!%QT$BU!#381!s\&!&i\132Q!sP$32Q!sA4!#38&!%QW%!vw0PO!#6}7d!#38%!%mc2<!sA&<!sA+!s>%?!s>&?!s>&!vl1!vA0e!vA+!+7t2!#6_&!%L3$BW!vM2!#{<$BX!vM:!s\&Y!vM2!s\&Z!vM5Y!vM&Z!vM:e!vM6Q!vM8!ty$39Q!tj33<!sA&<!sA+!vM'!s>%?!s>&!vK1!#6]I4p+033!#6]@3!'Lo$!#6]=!$UW13!$UWB!#6],3!'hb&B[O1SB\!#6`$]!#6`>!sY&!sC/!#6`+!sC/!#6`D3!$X61!sd%SB^O3QB]!#6`7^QB!%gO7B^!#6`'!tR&!#6`I!tB'!$}d4!#6`'3!&Ye1!#6`-!sB4!#6`,!sB4!#6`$!t83!#6`/!t]'!%gL7B!%gL?!x:'!sH0!#6`$!$}62!#6`$_!{6/!#6`$_O!#6`g!+Y/,!$`i3!#3%&!%GP$Ba!#3%1!#y|$Bb!s\2!#3%&!s\&c!#3%1!s\&!%b6132Q!sP$32Q!sA4!#3%&!%H1%!#3%/!'4c69Q!ty$39Q!tj33<!sA&<!sA+!s>%?!s>&?!s>&!vZ/!v/6!%B}$Be!v/2!#xE$B!+Fe:!s\&!+Fe1!s\'h!v/5!+Fe%!sA4!v/'i!v/6U!v/9!+Fe%B!+Fe4!sA%<!sA+!v/+!+Fe%B!+Fe1!#60K8p+03!&j2A3!&j2B3!&j213!&j2M3!&j2&Bi!#Eg&j!#6,?!&j2>3!&j2O3!&j21!sd%SBkO3QBj!#6,7kQBi!#6,7k!#6,+!sl&l!#60K!sW&!$2^=3!&ih2!#60-!&jH=3!&jH7B!$2^?!t]'!$2^7!s<4!#600!&jH;B!$2[7B!$2[4B!$2[c!ss$=PQ!$Z71!~>'!%>K$Bo!~>2!#w0$B!$/V22Q!sP$32Q!sA4!~>'!%>N%!~>0X!u~6!+=X&!tO&!+J\%!#4E'!tO&!$1r2<Q!sP%<Q!sA'!s>%?!s>&?!s>&!v2,!uj6!%9r$Bs!uj2!#uL%!+|t4!sP$32QB!+|q:m!uj6Y!uj>!tO&u!uj2!tO&v!uj5!%Ym%!sA'!uj+!%Ym%!s>%!uh,!#5CI<p+03!&`>A3!&`>B3!&`>13!&`>B!#5C-!&[>%SBwO1SBx!#5F$y!#5F?;O!#5F=!sC-!#5FE!&`U1!sd%SBzO3QBy!#5F7zQB!$-z7Bz!#5F+!tR%!#5CJ!tB&!$,,1!#5C/!#pI2!#5C-!sB3!#5C-!sB3!#5C$!t83!#5C0!t]&|!zA2!#5C$!s<3!#5C0;O!#5C:!$/Z2!#5C${!{2/!#5C${O!#5CgbQ!$U[1!+KT&p!tq%Q!+FO,2!&Z26!~6'!sV+!~6-!sV7!~6'!-]O$B}!~62!#u:%!%U`2<Q!sP%<Q!sA'!s>%?!s>&?!s>&!ug'!uG6q!uG6]!uG>q!uG6]!uG>!sV$SC0!uG2!#sP$C!s\3<Q!sP%<Q!sA'!uG'!s>%?!s>&!uE'!#4UI!~8$!&TmA3!%W`%!#4U<!&Tm13!&TmM!t'%O1SC2!#Br%C3!#4R??!vo3!#4R-!sC-!#4RE!&Tm1!sd%SC4O3QC3!#4R6C4QC2!#4R6C4!#4R+!tR%!#4RJ!tB&!${I2!#4R-!#yj2!#4R-!sB3!#4R-!sB3yQ2xQ!t84!#4R0!t]&!'@n1!#4R$!s<4!#4R0?!{R6:Q39!tA4!#4R$!s<'!s9%@!{$$5O!#4RgmQ!$PE1!}Y'tO!}Y5!&M[8!}Y%!sV$SC7!}Y2!#qP$C!%SK2<Q!sP%<QC!$,F/?!s>&?!s>&!u5%!tm6u!tm6!&Fo8=n!ta2!#oF$C!$/_2<!sP&<Q!sA'!ta'!s>%?!s>&O!#3:NDp+03!&F^A3!%L7$!#3:=!&F^13!&F^M!t'%O1SC:!#3:&;!#3:?CO!#3:=!sC-!#3:E!&F^1!sd%SC<O3QC;!#3:7<QC:!#3:7<!#3:+!tR%!#3:J!tB&!$bY2!#3:-!%Dx2!#3:-!sB3!#3:-!sB3!#3:$!t83!#3:0!t]&>!z:2!#3:$!s<3!#3:0CO!#3::!$3I2!#3:$=!{'/!#3:$=O!#3:f>4Q!$J61!~b'!-k>$C?!}#2!#m5$C!&|i2<Q!sP%<Q!sA'!s>%?!s>&?!s>&O!~`19Q>9!t/2!#jo$C!$2>2<!sP&<Q!sA'!t/'!s>%?!s>&!~-NHp+03!&7=A3!&7=B3!&7=13!&7=M3!&7=&C!$1=&C!$1=?3!&7=>3!&7=O3!&7=1!sd%SCDO3QC!$1=7CDQC!$1=7C!$1=+3!&7=O!tB'!$1==3!&7:=3!&7:=3!&7:7C!$1=?!t]'!$1=7C!$1=?3!&7:;C!$1=7!s<'!s9%!~-%!$1:h>IQ!$CO1!+br%!-pZ$SCG!|S%!|}+!#hk$C!$-T1!sM%?Q!s>%!}i0!sv'}!s_%I!sv2!#fZ$C!+r~1!sM%?Q!s>'!}XJLp+03!&%KA3K!}XC!&%K13!&%KM!t'%O1SCK!}X'L!}X@K!}X?K!}XP!&%K1!sd%SCMO3QCL!}X8MQCK!}X8M!}X,K!}XP!tB&!,<\2!}X/!$874!}X,!sB3!}X/!sB3!}X%!t83!}X1!t]&!%Do2!}X%!s<3!}X1K!}X<!$4X2!}X%!+wr/!}X%!+wm/!s$C!}X=QQ!$<o-!+l|,!%t3'!s:,2!%{P,!zT-!$9t%SCPQ!{[;N!{[2NO!{[@p+03!#Q?%!zQ+BP!z\,!t17!%sH13!%sH98f!sz-!0yU,!{U$f2!~#,!uJ&QO3!sJ+!|/,f0!|-'!s]$3f2O3SCR!sd+!,OE%3SC!+Rt&RSCT!t>5!#3?+!,YL%CUO3SCV!tA6!t9+0O3Q!s},!sz4!u@'f1O3Q!su%WQCTQ!0{^,CWO2!ug+CVO3g01mkSCX!s_&QCUO4O6QCQf}O6!v1,!$0D$CYp+02M!-cQ$!sy+YQCWO3Q3b!-vi$nISCZg01n`SC[!u-$O2Q!s0%!zO$SC\!x2$OQ10f0Q!030%!-d[%!sl%!xv&6O1!sP+QCZf0!sm%QB]O2O2!s`;!z_02!z_']O1SC^!su/!t3&7!1;P$!st7rQ20f!tX&2SC_!z6$!sd4!+WA%!si3;!+Sc%!t\/!+93&C!+=^+4QC`O3SCaeQCaQ!-{0'!t/2!+Xw13!,A1%SCb!sJ%2SCcO1SCdO2SCeQ14QCbO1SCf!~>+2A!+QP$!sV+!,vQ&CcO2SChO2SCi!s9'bO2SCjO3!-hQBCeQCig01o@SCkQ!#<8%!sV%r!-s|$ofSCl!+V,%2CQ2Ag020FSCm!uU-Cg!+WZH!sV$!s'$!vy%!uA&O<QCdQCh!+XGICcQC!0y<&CcO2O<OBQCfQCj!sgKbQC!0ye&Cb!+v4$!+Zz%B\p+03UO!+Zm,B[O!+vr%3UO1O2SC!+xf9B\Q5[QB!-{3LB[QB!-{3&B[!+\v%3U!t;,!+\v-!tK%!+Z6$RO4QCn!+\}'f6O1!+[B$3VO!+\y-f6O!+\x+3VO!+\x0Co!u>9!sw&5[!s,%!uAGf6f6!t{%f6!+\x+!t@$!+\x&!ti$!+\xD3V!t|-!uu/!'$:$!+]/$3!uw$o!+]/$3WO!+]//3WO!+]/+!}%/!$'M%SCpO!+Hl0!s7%!|s$!|M&pO2SCqQCp!#F0'BQCp!+[w-Cq!+[w2!t9/!+-5&CrO2SCsQ!+]C'!~d2!%Za&Ctp+03<O2SCu!tk3u!tk3uO2SCvQCu!tk/u!tk0v!+^{5!tF/!#{8%p+03=!#70$!to&p+03>!tP1!s9+!tR,!s9&SCw!s0%!tV+!s5$!tX0w!tX2p+03?!t?-f!sn$x!t?/f!t<2!sI%yf!t6-f!t31y!,#I+Cz!s[&?O2SC{!w@,!uu/!2yl&C|O2SC}!w61|!w63!sK$~QC|!w6/|!tO0~!tO,D0!s^'!s4$!1Ny/fBO2SD2Q1Hf!-=8%D!#8++f5f7O2f9O3p+03!-Ex%fDO2SD4Q1HfE!sX&5!+QW-!+QZ6!s%$!+aG=!s%/?NO1SD6O1SD7O1SD!%Xf$D9O1O2SD:!sd0D7O2SD;!+aL3KO3SD<!s7,<2O3SD=O!#ln$<0O2SD>!t_&!s/>!tz2D9O2SD?!+bK&OQD<!sv-@!sd'@!,&b5!to2!sv&8O2SDAO3SDB!sH:6O2SDCO3SDD!tE'P!+e?%SDEO3SDF!tO+G!tF3!ty+;{!+d{-SDH!sP<?O!v[$!sP+I!uK'!t'5!wP'!u2+!tq0!s8%<!s/'=!u'&!s$'!+fT7DA!s/'C!v,3?PO3SDJ!t/'KQ<B!sq0SDK!x=E!s/,I!wi<!uD,;QDE!t00!+iI,DF!u7JDJ!uo+!sX/!t|+!vm6;!u[-2!sa6G!u;3!x=+!sA,@!s/FL!se,!+j>1!s$[Q!+jv0!+jW3!+jA$!{9$Mf7!+jr77!sK&7O2O4f7!/6|,DNO4f3Q?T!+jWu!,47E!+j#$vO2SDO!+ce&?Z!+ixYDO!+ix0?\!+i`t!+dG<;O6SDP!+l'ZX!/7;0DQ!t5;<O6SDR!+l1~!+l1;!+nu'!+l$'O2SDS!u&+T!+k{F!sV+!xS[S!+oMG=O6SDU!+oP~!+oPA!+r]/uQ?!%s9$DV!vS%WQDSO3SDX!+oUHd!vX$X!vXb!yz1!tAG!sS+!vg~!vg=DW!tyH<C!v<$W!v<bW!v<N!tA%!v<P!~]C!u9/!sr`DOQ7t!+vm&X!y~$!s}K!vU9!~6C!}H%?!z\/!+rvF?2Q7t!/6p,8!s$1!,DXKr!s+$!/1}$ti2y4__x6!s4$yi2z4__x7!s4$!2iB$B!s+$u!s+$v!s+$wi2{4__p!+sK${!#HBG!#Je$8qf7!#Kn'5Q1CO2f8!#M{$!sF%lf!%d~&Bf4!+s;$DYf;!sI-!#Lu$6!#J~&f2f6!#Lj,6!sz%=!sW3Q20f9f7O2SDZ!sa+4QDZ!#K~,DZ!+q_-!tL$3SD[!tJ4:!sJ+6f:!tJ-:!se/6!#OB+!s7%8f;!#]E&f;!t]%!$'>+!s~$!1xb$f;!s>$2!#Lj+8f9O2f:!/If3!s+G!+u7By!s+$z!+uC:!s+${!#js&f9!v2&!2^h%f7!s6&]!s6'fGO3Q?b!s5&5!#Pg/!%C;%SD^!#k,1!'E;&D_QD^p+03IfGf=f;f9f6f8f:f<f>fBp+031p+03AOD!+ubP|2z7!sX$|i2}2H!s2%}i2~2z6!s2$~i302H!s2$3!-^N4!+v@Ai314Hn'!s^$31O4i328heq_len!sH$3!x8%!#c{,6!#c{$C_!#e,&4O1O3eQC]p+02^O6!#g/%!#l|73!#l|1!$l1%!#l|1SD`!#n2%C^O2O4O2g020iSDaQD`!s:%!t4@R!t42R!t4:b!#o@/!&is&2QDaQDb!s<06!u|'\!uh/!tP$CRO2SDcg022BSDdQ!#n6&!sZ+Dc!sZ+g022a!tc0!s}&!uB%<!sA/!v{$!-t2$!s:+SD!%s\$!#ms95f4O3SDf!#n|+!%;%$Dg!#p<0!t@'f0O2QCZ!tM'!sj$6f5O3SDhO2SDi!tg2!-<}%Dj!#X]$k!#oS'!um$QDfQ!t8%!u>'!&Jg$Dlf!v_-!sw$Dl!tG/Df!#nC&QDgO2O2O3Q!/T&$!v62!$iC$DmO2Q1!#nc+!u727f6O3SDnO2SDo!u73!#xj$DpO2SDqO2!/Tu'0!w20!t6&rO1SDsf1!x8,sQDk!tk+Do!tT+!sd0!+g4$DtO1!#o~-!tQ+!%3%$Du!u_%!tN-f8O1f!yM,!sy/!$i'$Dv!sy$!sQ&Q!u7%!#ic&rO2SDw!#5@'CrO3SDxeQDx!/W-/!sy+!#Eu%yO1SDz!s|%QCtO1SD{!u$3!%0H$2SD|O2SD}!#nu'!#^K$Dy!#hX$!#^Y%tO2Q2CQD|O1SD~O2O3SE0!#njBDzQ5[QDy!#j~KDyQDy!uq&DyO2O<QD}!tT$[!u<%E1QD~O2Q!#oa6Q!#o\0QCmQD{QE!tJKCtQCt!w='t!tJ%|QD~!t]'~O2OB!/Wb%E0!wD,!{32!#f#$2SE!~F1!$au$E3O1SE!-Ww+2CQE2O1SE5!w-&E3!vy%6!vyCE2QE!1H0&E5O2QE4Q5[QE3!w2LE3QE!y}'!tE$<O<f5O4QE6!uS4!}8$;!#?>$SE7Q!#x@1!$b9%SE8O1SE9!uU07O1SE:!uU'8O2SE;O3SE<!uXD7QE:!tn':O2QE9!uX$8!uXM8QE8!sh'8!uX&7O4QE!#sC'xp+03]O!#sC-w!#sC']!x7%=!#sC9xQ5[QBw!#sCLwQBw!#sC&w!#sC&]!t;,!#pL/!&7,$<p+01ZO4QE=!,o\73!&7]&E>O1SE?!#q}%^O!,QV/E>!#s\-^!#s\1E@!uW9E?!w6$>!w6M>QE>!w6'>!#s\,^!#s\-!+6N$!#s\C^!t|-!v6/!uQ$!#s\&!v8$@Q<H!#522!#<Y%SEA!#sq,QEA!v6$!#t3$`!#t31`!sB&!~/3!2E;%SEB!sq0B!sU2!|1$Af@!|1%C!sR0CO!#u68!$SM%SED!#J61!s7%!#74,EDO2SEEQED!#J9,ED!#o9-EEQ!#u6=!$Rq&!,SM,C:!tD2C:!tD2C:O2SEFQC!#Jo,QC!#Jp-QEF!tD?D!tD5!#5h'!$J'$E!,V92E!,V92EGO2SEHQEG!uq/!,V9/E!,V93!t4+e!tN,!#r2&!tp0!-_;%SEIO2Q1HQEI!,`m%!/nc/3!%^=%!s~,!%a>%p+03T!s}6h!uo,!,Ur/3!%#T&!,Ur2!#ruJ?OQ?0!#k:&EJ!#k%D!,Tl+P!#qG%O!#kz'E!#k-&!s/,J!s/3!t%5!sx/!sA&<!#n~,!t%&!#j^&!s/,J!#jg:Q!,V/7!#io1!s<9DM!#i~0O4f2Q?RO4!,VS;DN!sX%!t9>?T!s{1!t/1!#j}r?!,MNB!#f+-J!#b_%!#4@$MQ7t!,Mh+!#^o<?Z!t1A!so&!#a[e?]!#\l;QQDP!#ie~!#ie<;!#dXH!,W6&!#fZ%EN!v3$;!v|D<9Q!#l7H!tzD9!#aqi!x>%!,V?$ENQDW!#aqL!#cdD!,x-'?V!s}jV!,Y1P!#l?\!,_@&QDU!t6-!,W/-!#c:^!s+$!/fD$!#c&;!s+$!#bzN!0&i'4!0&i+7Q!#a6/8lf!/#L%DY!#`4&!s?%a!sb&7!,W]+?_f<!sI%BQ1C!s_%!sJ$8Q2A!#a4+!s9'0!$-b$O3Q1Bf8!#dU'H!sb&fB!sp$!#aC$!#a?~!#a?BBp+03P!#<X/!%hu&EOO2QD\Q!#aF+QCP!uG$!#=d+!%ds$EP!#?;$2C!#C[%@UO2O1f9f5QCP!t0%EPQEO!#a8%>fCp!%<Q&Dp+03H!#a;P!#`cFi335cstr2pB2133i34!s5$1!s5$4i35!s5$!#`v$!--_$!/@x,31i367HlenAB!sI%6i377HhaveN!s7%7i384HLL!s4%8p!#aR%Bf9QDtO2ei393HLL!s>$9!s+/i3:6!so%!s6$:!#jZ$DeO2g024H!#`D+S!#Ao0!#\'$EQ!#`U+!s8$!$?4&!x10!'#]%SER!ze+6QERO3SESeQES!#Q^+Di!#M/2!%Ej%SETO1SEU!#QJ-DiO1SE!/N9&ET!#Sy$W!#WtCiQEV!#LM&VO2QEUQ5[QE!0KiLETQE!0Ki&!tE$<O<f2O4QEW!#OD8!,9z%SEXO1SEYp+03XO!#O?-X!#Qc'X!#:S$Z!#O29Y!ty$X!tyMXQEX!ty'X!#Qc&X!t;,!#NS/!tK$!#Qc$UO4QEZ!uE,CrO1SE[!#Op%Y!#G:$BQCs!#QG+!/pk2E\!u;:[Q5[!sw$!#ZqJrQCrQDw!#Q?'Y!#Q?-YO!#Q?GY!tt-!uj/!uA$!#Q?&!ul$\!#Ph%Z!#Ph1Z!#P96:f9!#P9$]!#P9/]!#P9,E8O!#M218!{n'QE;QE8!#M#-8!#M#/;!#NT>ZO!#NT4!sE-!&\d%SE^!tM3^O!#NY1^O2SE_QE^!tX/^!tX0_!tX?=!tX/!#N^7!%2'%SE`O!#N^$`!-0M1!sS/!2e2&E!,h}%Ea!#3~+!#Tu%!#Nq$K!sc6_!tZ,HQE!2et$!y''!-;kS?^!#@UC!-B%,!#@`9=Q?^!-3sTB!2{E%6!3KR+f!#>/$!-AbBf0!vM,!+P+$!v>/!13g&?f2!-3vU!#t^9!#:R6!s+$!#uN$!xV,!#|J$Bf6QEQO2O2eO5Q!$_T-!#s66!'?a1!#ln%Eb!#s926!$l,+EQ!s>$4!$`M&!t#AAQEbf7O2!$l~=20QEQf6O!$dN%O3SEcO3e!u2/DlQEcO3SEdeQEdg025bQDhf4QDj!tM9!,m?&!uQ-!#m`$Eef8!t\CD!$><$!t\$SEf!$_i'f7O!$`H+!#oE&!1kY$!sl$2!sP9!#oG&0!sM+4p!sM,!#r_'!u>?Ee!#wj4Eg!u'+!sn%!#wg&Eg!s9,!#pa+!ta$!u$%4O2O3eQDif2O6Q<;!w,,m!$g@=f5!tq9V!w15V!{l$9!w-Dvf8!w-,hO3!#vT&!$h['DhQDjO3f3O6O6!{O$!y&-hf!yB$i!s;0jQEf!#6h'!s>-nf5!#@n$!s8+pQEh!s91!u]%8f7O3SEjf6O3!$%w$!sF19f8O3f7!sa2!#e+&!$lv%!vG7Y!vG5Y!vG$<!|,D3f;!|,,f1i3;2_HpB013;i3<2H!s2%<!$&'=3=1apB213=QEi!03@%1!$xoCXp+03!'76A!#vN$!#yy&!$wd?!#Z6$!sC/!$wd,!sC-!$wdE!'6'1!#w{%Ek!wa%!t20I!|P$kf!%5D7E!%]L,!tP%!$wbJ!t@&!'qZ2!$wb-!'5I2!$wb-!sB3!$wb-!sB3yQ2xQ!t84!$wb0!t]&!%\S23Q32Q!s<4!$wb0!'5~;!tA3!$wb$!s<'!s9%@Q3?!s9&O2!s$I!{H$!$wb'QCZQ!0:_%p+01OO2SEn!44H=!sU1P!#@<$Wp+03!,jsA!$eC%!$'s%!zg@!$$W$E!&F{0!zj-!sF&!,r%%!zmF!,in1!sg'qO3SErf6O3SE!,gt0!zs%qf9O2SE!4?E-!zv'!+:j+!$e/%2SE!1V9%!zyD!tL&vO1SE!1QH0!z|/V!z|>V!z|>V!z|8!t;$!&\J0!{#1!tc&yO1SE!4@^-!{&'!s?${O!{,=!$h-&E!&_/5!tM%!4#K0!{3%!s?$~O!{62vO1SF0!{9Sp+01KQ!4+$3En!tm$p+03UO3SF1!+wZ$!$0d$!#4B+!zn4!#@@$F!$zx&5QDpO3SF3O3SF4!vf-!zt&!$1Y%F5!{-,!sh&6O3SF7!sX-8!sX18!{@,!sX&9O3SF:!sX$?!sR1;!t|3!{I&1!%/v1!sV'<O3SF!+<w23!,|l1!tE'>O3SF?f5O3SF@O3SF!1_u,F<Q2AQF>f8O2SFBO3SFC!uI-AQF!%F7+!tK'DO2SFE!s^%!|>,!t;&FO2O3SF!3nN,!sV%!~+'!&qZ$=NO!3{~%FI!t=,=O!|_0!sx&JO1SFKO3SF!3}P,!|[$!v<$!|e%UO1O3SF!2V:/!sH+v!sH-!1'R,!|g$!sH%w!sH-O!t_-QQ2xQ!tP%PO3SF!3}{,=T!|w0!t{&RO1SFSO3SF!3}U,=UQ32Q!sB%!zj$!1~y,=V!|}0!$s@&FWO3SF!3}C,=WQ39!tY&YO3SF!3}$,!-xm$!sB%[O3SF!3|j&!-xd$!s?%]O3SF^O2SF_O2SF`O2SFaO2SFbO2SFcO2SFdO2SFeO2SFfO2SFgO2SFhO2SFiO2SFjO2SFkO2SFlO2SFmO2SFnO2SFoO2SFpO2Q3b!}W-p+01O!}Y+6O3!sB+!}~,f0!}k,L!#Ih'ip+01GQF1g0278!#:e/!~Q,!s{$Q4B!s83!2UX&!vk&!s3$O!4-D&p!%th&!t6$<p+02fQ4C!sj,O2Q4D!sy1B!4-I$O6!-dp$F4QFp!$A#4DnQDp!%1z?f6QDuO3SFq!%0b5f5!s`6!s^&0!s^$Q!s^-!%0r,F3O2QDnf0O6QF2f4!ts&7QFo!%,m&!#4e&!,tA$F!#T[$O!t$%Eo!%,X&SFs!sW&F6QFs!#\`%F6O2QFrp+02ZO6QF5f~!t0&:QFn!t0'8!t01t!t00p!t0,u!t0'9QFu!t0'9O2QFtp+02VO6QF8fz!t0&;QFmfv!s1$AQFl!$E;5!#5N&!,yv1!tV'vO3SFwf6!w];Es!vp'SFx!t,5F?f7O3SFy!wa>f7O3!sn-!#O]-!sk'QDnO3Q!t/0!x\>QErf0!sz1!x\/@!x\,!t-&y!uV$CX!u$'f!zj$QFwp+02EO6QF=fr!vp&CQFk!wz'AQFv!#fE$!ws/t!ws'!sM->p+03:O2SFz!sR+!0Us$BiO2!sZ60f8!sY+{!sY/!#BA$p+03;O!4_x$F|!sf/!y$%!%%Z+f8QCpO3SF}eSF~QF}!$=v2EjO2SG0Q!26n%!#k1,G0O1SG1!#a1$!25q$SG2!#k0BG0QG!#eC&G1O2!t#&Q5[!s,%!%,wG9f9!si%!tE$<O<f4O4SG3QG2!#k38!'TU%SG4O1SG5p+03ZO!#k3,G4!#k3'ZO1O2SG6!#hv8G5Q5[QG4!#hvKG4QG4!uf'4!#k3&Z!t;,!#hG/!tK$!#k3$WO4SG7QG6!%28+;!%28'[O1!u5-f;!$=Z-!0A_2G8!%28;;!w?%;!w?L;f!yY&f;!$=Z,[!#kA-!'Q@$!#kAC[!t|-!ux/!,&@$!#kA%!uz$9QG8Q<H!$D]$G!-x@&E:O2SG;!#k]%!#k/-p!$B}'G<QCxQCzQ!%+i$C}QD0Q!%'K'D2Q!%'7,Q!'YI,!$<k$SG=p+03EO2SG>Q20QED!s6&!w4%G=QEDO2!%'h&D4QD5!v\'!#g~5!$3O$`f1!$wN%3O2!$35,!$$q?!$'t$?2!$&~%<CQ6!4Rz$!$+8'6;Q<C!3:VI!s+$!$$r%SG?!u%,!v%-!#h6%20!0ty&!s:%2O!3:|'!#}r-SG@f0QD_p+03I!vd,!$=\$GAO3!#gy~!#gy0!u9'FzQF{O2QFBO3eQEXp+02bO6QFvp+02JO6QF<fn!#7[%GQFj!#7[/!#H@'!#;,$GB!#7j1u!#761!#7]4lO2!sM520QF!{c$:!sv-QF|!sP/!#7'$!#4y$!~]%!{g%G:Q!{T0!{BP!z~%!uL+!{E&C!{53GC!{53G?Q!xJ$!sa+!xB$!xV%!xG~!xG5GBp+02F!x01Efj!x0&HQFiff!s1$IQFhfb!s1$LQFg!wA'!#Lc,!xC&DO1SGE!xF0w!#B#'GF!xI'KQGF!#B#&KO2QGEp+020O6Q=Of^!tN&MQFf!t8'u!t2&!t$/!#W?,!t/'G!sV0UO1QGG!#5`&!#N-'2!su,p+02<O6!#NU+fZ!tK&NQFe!ss'v!tK7v!tK4H!sV0!tK$H!tK'v!tK-v!tK-8O6!#OX+fV!tK&OQFd!ss'w!tK7w!tK4I!sV0!tK$I!tK'w!tK-w!tK-4O6!#P[+fR!tK&QQFc!ss'xQ!x@%J!x@0x!tE,K!x@'PQGK!x@'PO2QGJp+01lO6Q=QfN!t%&TQFb!t%'!#Q:,!yR&LO1SGM!t80z!t8,N!t8'SQGN!t8'SO2QGMp+01hO6Q=TfJ!t8&VQF!0uL&32Q!t%%O!t%0{!t%,P!t%'UQGP!t%'UO2QGOp+01dO6Q=UfF!t%&XQF`!t%'!#R`,!$,Q&GQ!t50|!t5,R!t5'WQGR!t5'WO2QGQp+01`O6Q=VfB!t5&ZQF_!t5'9!wM&S!t%0}!t%,T!t%'YQG!$/W&FYO2QGSp+01\O6Q=Wf>!t%&\QF^!t%'<!t%&U!t%0~!t%,V!t%'[QG!$1D&F[O2QGUp+01XO6Q=Xf:O6!sx'?!sx&W!sx/F0!sx,X!sx']QG!$/Y&F]O2QGW!#C&$6Q=Yf9!//D+!s$Gi3>4HABPpB213>i3?2H!s2%?i3@8Hlenhave!s8$@i3A6!$7K$!s6$Ai3B3H!s3&Bi3C1!s`%Ci3D1!s<%Di3E1A!s1$Ei3F4!$r5'Fi3G4HTo2pB013Gi3H4HCk!s4%H!#7]11!0Hq2i3I4HFl!sT%I!sTEJ4HSn!sT%J!sTEK4HWh!sT%K!sT+1!sT;L4HWs!sT%L!sTEM4HWr!sT%M!sTEN5HOut!sU%N!sUEO4HI!u]&O!sTEP3HR!sS%P!sSEQ3HL!sS%Q!sSER3HM!sS%R!sSES4HO!x8&S!sTET5HSum!sU%T!sUEU3HP!sS%U!sSEV3HS!sS%V!sSEW3HW!sS%W!sSEX3HB!sS%X!sSEY3H!4B|$3Y!sSEZ4HB!y7&Z!sTE[2HI!sR$[!sRE\3q''!sS$\!sS7!15_36!sL=O3i3]2A!sN$3]f0O1!%ur0!-P>=!-`5'!-P>2?|!-apa8IQ?vQ!-P'2!-QqA1W!-cdH!&mg$!to^!tdL!-J%'!-SWE8!tdc!%r?$!tbD!-CH'!tb3@;!tLY!t?>!-<R0!waF[!u{[!wYL!-6K'!wYF<!wYi!tY6!-/h0!v7F]!tYU!tD5!-$t4t!-$t&!tK$1!tK:^!tKS!wTL@p!,yy%!wTF@!wTi!tS07p!,s,2t!,s,&!tZ$4!v0:a!v0T!$3U/!v0>Cp+02B!}U7_!ur_!$,%,f9O2SGY!3JH=!sR-:!/-V$Bp+02A!wnIB!wn[f5Q!3Jf3GY!tH$!xn%!wh'5!wh-5!tT:A!tTSg028P!#u5,!tC&!x\$f9f5!#u4$!s</Q3!#u4+2@!#u451b!#u4/1Q!#u4$!uE'!#u4%!sy-m!#u4$f1O8!ss&!y5-:!wO'1b!wO1!}m;d!}mU!sv$2!vq:D!svSi3^6HMatchpB113^i3_3HLp!s3$_f5Q12!uY2;p!{h&1cO3SGZ!3PG&vf!$>7$3Q3F!#h8$3^!s+$_i3`2qx!s2$`!#@J$!sz0!si,y!si+!uP+1!vH3!#Tq$!s8$e!#Z35!'a%$!x=$;fjQ2uf2O1f0O6!t_/!tY2r!uX2=!sn$!t0%!{5&g029o!#B~$!uY8!t?$:!s~&!sM$Q!/Y8$!u[3g02;P!vH>a2m!s8%a!tm%!tg09!zH'1a!tg-=!sr&G!sr1!xj$<!xj'0!s'$2!s0$!xj+!uG&4O4!0zS$!sa'!#E_'!0r?9i3b2s!x?%b!sR7!#FY33!sL=O3i3c2EX!st$cf0O1n21!sL'!1UB/212;i3d3Hn'pB213di3e7!1Rn$!s7%ei3f3HTo!sq$fi3g3HCk!s3$g!uHEh3HFl!sS$h!sSEi3HSn!sS$i!sSEj3HWh!sS$j!#IX1!sS6k4HWsz!sT$k!sTEl5HWrap!sU$!1W@D3m5HLast!sU$!1WAD3n4HO!1Wo$3n!sTEo3HI!v2%o!sSEp4HRe!t%%p!sT?213=!sL$;i3q2HF!s2$q!sX'10!sX=2]!s+$!1c$C!s+$!1bwC!s+$`!sLHa!sLHb!sLHc!sLHd!sLH!1bAi!s+$f!sLHg!sLH!1b&~!1b&mpB212!5<7$j!s+$k!ypHl!uTHm!sLH!1aWC!sL$!1f{$!1aG/i3r2I!$Sb$!$ze$2f!13m&2o").
Qed.

(* ==========================================================================
   4.  Frame/dispatch plumbing for the walk: TYPEDO preserves [h_wrap]
       (the ONLY writer of [h_wrap] is [set_wrap], whose lone call site is
       [inflateReset2] -- initialisation, not the step loop; so every arm
       is a reflexivity leaf), the M_STORED dispatch, and first-step
       aliasing (two states whose next step is THE SAME step function
       value share every iterate/loop of positive index).
   ========================================================================== *)

Lemma zr_typedo_ride : forall c q q',
  inf_TYPEDO c q = InfCont q' ->
  h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
  /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
  /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
  /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
  (* amendment #11: h_check/h_total frame conjuncts — carrier q7-decode;
     g1 census; q6 pre-ruling; #10 shape *)
  /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
  /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q)).
Proof.
  intros c q q' H.
  unfold inf_TYPEDO in H. cbv zeta in H.
  destruct (negb (h_last (s_hdr (q_st q)) =? 0)); cbv beta iota in H.
  { injection H as <-. repeat split; reflexivity. }
  destruct (inf_nb 3 (q_br q)) as [b|b]; cbv beta iota in H;
    [| discriminate].
  destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 0); cbv beta iota in H.
  { injection H as <-. repeat split; reflexivity. }
  destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 1); cbv beta iota in H.
  { destruct (Z.eqb (n_flush c) Z_TREES); cbv beta iota in H;
      [discriminate | injection H as <-; repeat split; reflexivity]. }
  destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 2); cbv beta iota in H;
    injection H as <-; repeat split; reflexivity.
Qed.

(** Reader-side companions (amendment #10): [br_haligned] vacuity at a
    drained hold, and its preservation through the TYPEDO reads on the
    walk's [h_last = 0] path. *)
Lemma zr_haligned0 : forall b, br_bits b = 0 -> W2Stream.br_haligned b.
Proof.
  intros b E j Hj. exfalso. rewrite E in Hj. cbn in Hj. lia.
Qed.

Lemma zr_typedo_reader : forall c q q',
  h_last (s_hdr (q_st q)) = 0 ->
  br_wf (q_br q) ->
  inf_TYPEDO c q = InfCont q' ->
  W2Stream.br_haligned (q_br q) -> W2Stream.br_haligned (q_br q').
Proof.
  intros c q q' Hlast Hwf H Hal.
  unfold inf_TYPEDO in H. cbv zeta in H.
  rewrite Hlast in H. change (negb (0 =? 0)) with false in H.
  cbv beta iota in H.
  destruct (inf_nb 3 (q_br q)) as [b|b] eqn:EN; cbv beta iota in H;
    [| discriminate].
  pose proof (inf_nb_align 3 (q_br q) b Hwf ltac:(lia) EN Hal) as Hab.
  pose proof (InflateThy.inf_nb_ok 3 (q_br q) b EN) as H3.
  assert (Hb1 : br_bits (br_dropbits 1 b) = br_bits b - 1)
    by (unfold br_dropbits; reflexivity).
  assert (Hgoal : W2Stream.br_haligned (br_dropbits 2 (br_dropbits 1 b))).
  { apply br_haligned_dropbits; [rewrite Hb1; lia|].
    apply br_haligned_dropbits; [lia | exact Hab]. }
  destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 0);
    cbv beta iota in H.
  { injection H as <-. exact Hgoal. }
  destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 1);
    cbv beta iota in H.
  { destruct (Z.eqb (n_flush c) Z_TREES); cbv beta iota in H;
      [discriminate | injection H as <-; exact Hgoal]. }
  destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 2);
    cbv beta iota in H;
    injection H as <-; exact Hgoal.
Qed.

(* ==========================================================================
   5.  The stored BLOCK TRIP: from the post-TYPEDO [M_STORED] dispatch
       state, the machine trip IS [decode_stored] on the same stream (the
       header via [zr_stored_sound], the payload via [zr_copy_loop] and
       the [read_bytes]/[bytes_bits] bridge), or an absorbed arm.  Exit
       arms mirror [zr_huff_exit] so the walk composes all three block
       kinds uniformly.
   ========================================================================== *)

Lemma zr_stored_trip : forall c q,
  zr_cflush_ok c ->
  br_wf (q_br q) ->
  0 <= o_put (q_ob q) ->
  0 <= o_left (q_ob q) ->
  h_mode (s_hdr (q_st q)) = M_STORED ->
  (exists k q' payload,
     inf_iter k c q = Some q'
     /\ decode_stored (br_stream (q_br q))
        = Some (payload, br_stream (q_br q'))
     /\ br_wf (q_br q')
     /\ ob_slice (q_ob q') 0 (o_put (q_ob q'))
        = ob_slice (q_ob q) 0 (o_put (q_ob q)) ++ payload
     /\ o_put (q_ob q') + o_left (q_ob q')
        = o_put (q_ob q) + o_left (q_ob q)
     /\ 0 <= o_put (q_ob q')
     /\ 0 <= o_left (q_ob q')
     /\ h_mode (s_hdr (q_st q')) = M_TYPE
     /\ h_last (s_hdr (q_st q')) = h_last (s_hdr (q_st q))
     /\ q_ret q' = q_ret q /\ q_in q' = q_in q /\ q_out q' = q_out q
     /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
     /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
     /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
     /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
     /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
     (* amendment #11: h_check/h_total frame conjuncts — carrier
        q7-decode; g1 census; q6 pre-ruling;
        #10 shape *)
     /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
     /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q))
     /\ W2Stream.br_haligned (q_br q'))
  \/ (exists k q',
       inf_iter k c q = Some q' /\ h_mode (s_hdr (q_st q')) = M_BAD)
  \/ (exists n s,
       inf_loop n c q = Some s
       /\ match s with
          | InfLeave q2 => q_ret q2 = q_ret q
          | InfCont _ => False | InfRet _ _ => False | InfDead _ => False
          | InfFuel => True
          end).
Proof.
  intros c q Hc Hwf Hput Hleft Hm.
  assert (HF : n_flush c <> Z_TREES) by (destruct Hc as [_ HT]; exact HT).
  destruct (zr_stored_sound c q HF Hwf)
    as [ (b & ES)
       | [ (b & ES)
         | (b & len & r1 & R1 & R2 & Hlen & Hwfb & Hb0 & EARM) ] ].
  - (* starved leave: ret untouched *)
    right; right. exists 1%nat, (InfLeave (qset_br q b)).
    split.
    { apply inf_loop_one_exit;
        [ rewrite (zr_step_at_stored c q Hm); exact ES | exact I ]. }
    reflexivity.
  - (* failed complement check: one continuing step into M_BAD *)
    right; left. exists 1%nat, (qbad (qset_br q b) MSG_STORED_LEN).
    split.
    { apply inf_iter_one. rewrite (zr_step_at_stored c q Hm). exact ES. }
    reflexivity.
  - (* the transfer: header agreed, payload via the copy loop *)
    set (q1 := qmode (qset_br (qset_st q (set_length (q_st q) len))
                        (br_initbits b)) M_COPY_) in *.
    set (q2 := qmode q1 M_COPY).
    assert (Hm2 : h_mode (s_hdr (q_st q2)) = M_COPY) by reflexivity.
    assert (HSTEP : inf_step c q = inf_step c q2).
    { rewrite (zr_step_at_stored c q Hm), EARM,
        (zr_step_at_copy c q2 Hm2).
      unfold inf_COPY_. reflexivity. }
    assert (Hentry2 : zr_copy_entry q2).
    { unfold zr_copy_entry.
      split; [exact Hwfb|].
      split; [exact Hput|].
      split; [exact Hleft|].
      split; [exact Hlen|].
      exact Hm2. }
    destruct (zr_copy_loop (Z.to_nat (u_length (s_cur (q_st q2)))) c q2
                (Nat.le_refl _) Hentry2) as [AG | EX].
    + (* agreement: identify the trip with decode_stored *)
      destruct AG as (k & q3 & HI & HBytes & HHold & HBits & HWf3 & HSlice
                      & HPut3 & HSum3 & HOl3 & HM3 & HL3 & HR3 & HIn3
                      & HOut3 & HWr3 & HWs3 & HWh3 & HSn3 & HFl3c
                      & HCk3c & HTo3c).
      destruct k as [|k'].
      { exfalso. cbn [inf_iter] in HI. injection HI as <-.
        rewrite Hm2 in HM3. discriminate. }
      left. exists (S k'), q3.
      exists (map (fun m => br_in (q_br q2) (br_next (q_br q2) + Z.of_nat m))
                  (seq 0 (Z.to_nat (u_length (s_cur (q_st q2)))))).
      split. { exact (inf_iter_alias_S c q q2 k' q3 HSTEP HI). }
      split.
      { unfold decode_stored.
        rewrite R1. cbv beta iota.
        rewrite R2. cbv beta iota.
        rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l, Z.eqb_refl.
        cbv beta iota.
        assert (HS1 : br_stream (br_initbits b)
                      = bytes_bits (br_bytes (q_br q2))).
        { unfold br_stream. rewrite Hb0, zwrite_0. reflexivity. }
        assert (HB3 : br_bits (q_br q3) = 0)
          by (rewrite HBits; exact Hb0).
        assert (HS3 : br_stream (q_br q3)
                      = bytes_bits (br_bytes (q_br q3))).
        { unfold br_stream. rewrite HB3, zwrite_0. reflexivity. }
        rewrite HS1, HS3, HBytes, bytes_bits_app.
        set (MAP := map (fun m => br_in (q_br q2)
                           (br_next (q_br q2) + Z.of_nat m))
                        (seq 0 (Z.to_nat (u_length (s_cur (q_st q2)))))).
        replace (Z.to_nat len) with (length MAP)
          by (unfold MAP; rewrite zr_mapseq_len; reflexivity).
        rewrite read_bytes_bytes_bits.
        rewrite stored_map_u8_id; [reflexivity|].
        apply Forall_forall. intros y Hy.
        apply in_map_iff in Hy. destruct Hy as (m & Hme & _).
        rewrite <- Hme.
        destruct Hwfb as (_ & _ & _ & Hr4). exact (Hr4 _). }
      split. { exact HWf3. }
      split. { exact HSlice. }
      split. { exact HSum3. }
      split.
      { rewrite HPut3.
        change (o_put (q_ob q2)) with (o_put (q_ob q)).
        change (u_length (s_cur (q_st q2))) with len.
        lia. }
      split. { exact HOl3. }
      split. { exact HM3. }
      split. { exact HL3. }
      split. { exact HR3. }
      split. { exact HIn3. }
      split. { exact HOut3. }
      split. { exact HWr3. }
      split. { exact HWs3. }
      split. { exact HWh3. }
      split. { exact HSn3. }
      split. { rewrite HFl3c. reflexivity. }
      split. { rewrite HCk3c. reflexivity. }
      split. { rewrite HTo3c. reflexivity. }
      apply zr_haligned0. rewrite HBits. exact Hb0.
    + (* absorbed exit transfers through the shared first step *)
      right; right.
      destruct EX as (n & s & HL & HMatch).
      destruct n as [|n']; [cbn [inf_loop] in HL; discriminate|].
      exists (S n'), s.
      split. { exact (inf_loop_alias_S c q q2 n' s HSTEP HL). }
      destruct s as [qx|qx|qx r| |]; exact HMatch.
Qed.

(* ==========================================================================
   6.  THE BODY WALK.  Wrap-agnostic; hypothesized on the two huffman
       residues; two entries (M_TYPE; wrap-0 M_HEAD via the delegated
       TYPEDO).  The agreement arm IS [dec_stream_from] on the entry
       stream at the entry output slice (general-acc form; at the face
       assemblies' entry states [o_put = 0] gives [dec_stream_rem]).
   ========================================================================== *)

Definition zr_body_entry (q : InfSt) : Prop :=
  br_wf (q_br q)
  /\ 0 <= o_put (q_ob q)
  /\ 0 <= o_left (q_ob q)
  /\ q_out q = o_put (q_ob q) + o_left (q_ob q)
  /\ q_out q <= 4294967295
  /\ w_whave (s_win (q_st q)) = 0
  /\ t_sane (s_tab (q_st q)) <> 0
  /\ q_ret q = 0
  /\ h_last (s_hdr (q_st q)) = 0
  /\ W2Stream.br_haligned (q_br q)
  /\ br_have (q_br q) + br_bits (q_br q) / 8 <= 4294967290.

Definition zr_body_exit (c : InfCtx) (q : InfSt) : Prop :=
  (exists k q' out,
     inf_iter k c q = Some q'
     /\ dec_stream_from (br_stream (q_br q))
          (ob_slice (q_ob q) 0 (o_put (q_ob q)))
        = Some (out, br_stream (q_br q'))
     /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = out
     /\ br_wf (q_br q')
     /\ 0 <= o_put (q_ob q')
     /\ 0 <= o_left (q_ob q')
     /\ o_put (q_ob q') + o_left (q_ob q')
        = o_put (q_ob q) + o_left (q_ob q)
     /\ h_mode (s_hdr (q_st q')) = M_TYPE
     /\ h_last (s_hdr (q_st q')) <> 0
     /\ q_ret q' = q_ret q /\ q_in q' = q_in q /\ q_out q' = q_out q
     /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
     /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
     (* amendment #11: h_check/h_total frame conjuncts — carrier
        q7-decode; g1 census; q6 pre-ruling;
        #10 shape *)
     /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
     /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q))
     /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
     /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
     /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
     /\ W2Stream.br_haligned (q_br q')
     /\ br_have (q_br q') + br_bits (q_br q') / 8 <= 4294967290)
  \/ (exists k q',
      inf_iter k c q = Some q' /\ h_mode (s_hdr (q_st q')) = M_BAD)
  \/ (exists n s,
      inf_loop n c q = Some s
      /\ match s with
         | InfLeave q2 => q_ret q2 = q_ret q
         | InfCont _ => False | InfRet _ _ => False | InfDead _ => False
         | InfFuel => True
         end).

(** One block landed at [q3] with its [dec_blk] equation assembled:
    close the walk — exit if the block was final, recurse otherwise. *)
Lemma zr_body_tail : forall n' c q k13 lastb q3,
  (forall q0,
      (length (br_stream (q_br q0)) < n')%nat ->
      zr_body_entry q0 ->
      h_mode (s_hdr (q_st q0)) = M_TYPE ->
      zr_body_exit c q0) ->
  (length (br_stream (q_br q)) <= n')%nat ->
  0 <= lastb < 2 ->
  br_wf (q_br q) ->
  q_out q = o_put (q_ob q) + o_left (q_ob q) ->
  q_out q <= 4294967295 ->
  w_whave (s_win (q_st q)) = 0 ->
  t_sane (s_tab (q_st q)) <> 0 ->
  q_ret q = 0 ->
  br_have (q_br q) + br_bits (q_br q) / 8 <= 4294967290 ->
  inf_iter k13 c q = Some q3 ->
  dec_blk (br_stream (q_br q)) (ob_slice (q_ob q) 0 (o_put (q_ob q)))
    = Some (Z.eqb lastb 1,
            ob_slice (q_ob q3) 0 (o_put (q_ob q3)),
            br_stream (q_br q3)) ->
  br_wf (q_br q3) ->
  0 <= o_put (q_ob q3) ->
  0 <= o_left (q_ob q3) ->
  o_put (q_ob q3) + o_left (q_ob q3) = o_put (q_ob q) + o_left (q_ob q) ->
  h_mode (s_hdr (q_st q3)) = M_TYPE ->
  h_last (s_hdr (q_st q3)) = lastb ->
  q_ret q3 = q_ret q -> q_in q3 = q_in q -> q_out q3 = q_out q ->
  h_wrap (s_hdr (q_st q3)) = h_wrap (s_hdr (q_st q)) ->
  w_wsize (s_win (q_st q3)) = w_wsize (s_win (q_st q)) ->
  w_whave (s_win (q_st q3)) = w_whave (s_win (q_st q)) ->
  t_sane (s_tab (q_st q3)) = t_sane (s_tab (q_st q)) ->
  h_flags (s_hdr (q_st q3)) = h_flags (s_hdr (q_st q)) ->
  (* amendment #11: h_check/h_total frame conjuncts — carrier q7-decode;
     g1 census; q6 pre-ruling; #10 shape *)
  h_check (s_hdr (q_st q3)) = h_check (s_hdr (q_st q)) ->
  h_total (s_hdr (q_st q3)) = h_total (s_hdr (q_st q)) ->
  W2Stream.br_haligned (q_br q3) ->
  zr_body_exit c q.
Proof.
  intros n' c q k13 lastb q3 IH Hn Hlb Hwf0 Htie Hcap Hwh0 Hsn0 Hrt0
         Hbud0 HI13 Hdec Hwf3 Hput3 Hleft3 Hsum3 Hm3 Hl3 Hret3 Hin3 Hout3
         Hwr3 Hws3 Hwh3 Hsn3 Hfl3 Hck3 Hto3 Hha3.
  pose proof (dec_blk_shorter _ _ _ _ _ Hdec) as Hshort.
  assert (Hbud3d : br_have (q_br q3) + br_bits (q_br q3) / 8
                   <= 4294967290).
  { pose proof (br_budget_mono (q_br q) (q_br q3) Hwf0 Hwf3
                  ltac:(lia)) as HBM. lia. }
  destruct (Z.eqb_spec lastb 1) as [E|N].
  - (* final block: the walk exits here *)
    left. exists k13, q3, (ob_slice (q_ob q3) 0 (o_put (q_ob q3))).
    split. { exact HI13. }
    split.
    { rewrite dec_stream_from_unfold, Hdec. cbv beta iota. reflexivity. }
    split. { reflexivity. }
    split. { exact Hwf3. }
    split. { exact Hput3. }
    split. { exact Hleft3. }
    split. { exact Hsum3. }
    split. { exact Hm3. }
    split. { rewrite Hl3, E. discriminate. }
    split. { exact Hret3. }
    split. { exact Hin3. }
    split. { exact Hout3. }
    split. { exact Hwr3. }
    split. { exact Hfl3. }
    split. { exact Hck3. }
    split. { exact Hto3. }
    split. { exact Hws3. }
    split. { exact Hwh3. }
    split. { exact Hsn3. }
    split. { exact Hha3. }
    exact Hbud3d.
  - (* non-final: recurse at q3 *)
    assert (E0 : lastb = 0) by lia.
    assert (Hentry3 : zr_body_entry q3).
    { split; [exact Hwf3|]. split; [exact Hput3|]. split; [exact Hleft3|].
      split; [rewrite Hout3, Hsum3; exact Htie|].
      split; [rewrite Hout3; exact Hcap|].
      split; [rewrite Hwh3; exact Hwh0|].
      split; [rewrite Hsn3; exact Hsn0|].
      split; [rewrite Hret3; exact Hrt0|].
      split; [rewrite Hl3; exact E0|].
      split; [exact Hha3|].
      exact Hbud3d. }
    destruct (IH q3 ltac:(lia) Hentry3 Hm3) as [AG | [BAD | EX]].
    + left.
      destruct AG as (k2 & q4 & out2 & HI2 & HD2 & HS4 & Hwf4 & Hput4
                      & Hleft4 & Hsum4 & Hm4 & Hl4 & Hret4 & Hin4 & Hout4
                      & Hwr4 & Hfl4 & Hck4 & Hto4 & Hws4 & Hwh4 & Hsn4
                      & Hha4 & Hbud4).
      exists (k13 + k2)%nat, q4, out2.
      split.
      { rewrite (inf_iter_add k13 k2 c q q3 HI13). exact HI2. }
      split.
      { rewrite dec_stream_from_unfold, Hdec. cbv beta iota. exact HD2. }
      split. { exact HS4. }
      split. { exact Hwf4. }
      split. { exact Hput4. }
      split. { exact Hleft4. }
      split. { rewrite Hsum4. exact Hsum3. }
      split. { exact Hm4. }
      split. { exact Hl4. }
      split. { rewrite Hret4. exact Hret3. }
      split. { rewrite Hin4. exact Hin3. }
      split. { rewrite Hout4. exact Hout3. }
      split. { rewrite Hwr4. exact Hwr3. }
      split. { rewrite Hfl4. exact Hfl3. }
      split. { rewrite Hck4. exact Hck3. }
      split. { rewrite Hto4. exact Hto3. }
      split. { rewrite Hws4. exact Hws3. }
      split. { rewrite Hwh4. exact Hwh3. }
      split. { rewrite Hsn4. exact Hsn3. }
      split. { exact Hha4. }
      exact Hbud4.
    + right; left.
      destruct BAD as (k2 & q4 & HI2 & HM4).
      exists (k13 + k2)%nat, q4.
      split; [ rewrite (inf_iter_add k13 k2 c q q3 HI13); exact HI2
             | exact HM4 ].
    + right; right.
      destruct EX as (n2 & s & HL2 & HMt).
      exists (k13 + n2)%nat, s.
      split; [ exact (inf_loop_after_iter k13 c q q3 n2 s HI13 HL2) |].
      destruct s as [qx|qx|qx r| |]; try exact HMt.
      rewrite HMt. exact Hret3.
Qed.

(** One S-case of the walk, parameterised by the TYPEDO source [qsrc] so
    the two entries share it: [qsrc = q] at M_TYPE, [qmode q M_TYPEDO]
    at wrap-0 M_HEAD (the equation premises are reflexivity at both). *)
Lemma zr_body_blocks : forall n' c q qsrc,
  ZrHuffFixedLeg -> ZrHuffDynLeg -> zr_cflush_ok c ->
  (forall q0,
      (length (br_stream (q_br q0)) < n')%nat ->
      zr_body_entry q0 ->
      h_mode (s_hdr (q_st q0)) = M_TYPE ->
      zr_body_exit c q0) ->
  (length (br_stream (q_br q)) <= n')%nat ->
  br_wf (q_br q) ->
  0 <= o_put (q_ob q) ->
  0 <= o_left (q_ob q) ->
  q_out q = o_put (q_ob q) + o_left (q_ob q) ->
  q_out q <= 4294967295 ->
  w_whave (s_win (q_st q)) = 0 ->
  t_sane (s_tab (q_st q)) <> 0 ->
  q_ret q = 0 ->
  W2Stream.br_haligned (q_br q) ->
  br_have (q_br q) + br_bits (q_br q) / 8 <= 4294967290 ->
  inf_step c q = inf_TYPEDO c qsrc ->
  q_br qsrc = q_br q ->
  q_ob qsrc = q_ob q ->
  q_ret qsrc = q_ret q ->
  q_in qsrc = q_in q ->
  q_out qsrc = q_out q ->
  h_last (s_hdr (q_st qsrc)) = 0 ->
  h_wrap (s_hdr (q_st qsrc)) = h_wrap (s_hdr (q_st q)) ->
  w_wsize (s_win (q_st qsrc)) = w_wsize (s_win (q_st q)) ->
  w_whave (s_win (q_st qsrc)) = w_whave (s_win (q_st q)) ->
  t_sane (s_tab (q_st qsrc)) = t_sane (s_tab (q_st q)) ->
  h_flags (s_hdr (q_st qsrc)) = h_flags (s_hdr (q_st q)) ->
  (* amendment #11: h_check/h_total frame conjuncts — carrier q7-decode;
     g1 census; q6 pre-ruling; #10 shape *)
  h_check (s_hdr (q_st qsrc)) = h_check (s_hdr (q_st q)) ->
  h_total (s_hdr (q_st qsrc)) = h_total (s_hdr (q_st q)) ->
  zr_body_exit c q.
Proof.
  intros n' c q qsrc HFix HDyn Hc IH Hn Hwf Hput Hleft Htie Hcap Hwh Hsn
         Hrt0 Hha Hbud HSTEP Hbr Hob Hrt Hin Hout Hl0 Hwr Hws Hwhs Hsns
         Hfls Hcks Htos.
  assert (HFl : n_flush c <> Z_TREES) by (destruct Hc as [_ HT]; exact HT).
  assert (Hwfs : br_wf (q_br qsrc)) by (rewrite Hbr; exact Hwf).
  destruct (zr_typedo_cases c qsrc HFl Hl0)
    as [(q1 & ET) | (q2 & ET & ERet)].
  2:{ (* header starvation leave *)
    right; right. exists 1%nat, (InfLeave q2).
    split.
    { apply inf_loop_one_exit; [ rewrite HSTEP; exact ET | exact I ]. }
    rewrite ERet. exact Hrt. }
  assert (HI1 : inf_iter 1 c q = Some q1)
    by (apply inf_iter_one; rewrite HSTEP; exact ET).
  destruct (zr_typedo_sound c qsrc q1 HFl Hl0 Hwfs ET)
    as [HBad | (lastb & ty & r1 & R1 & R2 & HLast1 & Hwf1 & HFrame1 & HArm)].
  { (* reserved block type: M_BAD *)
    right; left. exists 1%nat, q1. split; [exact HI1 | exact HBad]. }
  rewrite Hbr in R1.
  destruct HFrame1 as (HOb1 & HIn1 & HOut1 & HRet1 & HWs1).
  rewrite Hob in HOb1. rewrite Hin in HIn1. rewrite Hout in HOut1.
  rewrite Hrt in HRet1. rewrite Hws in HWs1.
  destruct (zr_typedo_ride c qsrc q1 ET)
    as (HWr1 & HWh1 & HSn1 & HFl1 & HCk1 & HTo1).
  rewrite Hwr in HWr1. rewrite Hwhs in HWh1. rewrite Hsns in HSn1.
  rewrite Hfls in HFl1. rewrite Hcks in HCk1. rewrite Htos in HTo1.
  assert (Hhas : W2Stream.br_haligned (q_br qsrc))
    by (rewrite Hbr; exact Hha).
  assert (Hha1 : W2Stream.br_haligned (q_br q1))
    by (exact (zr_typedo_reader c qsrc q1 Hl0 Hwfs ET Hhas)).
  assert (HlenT : (length (br_stream (q_br q1))
                   <= length (br_stream (q_br q)))%nat).
  { eapply Nat.le_trans;
      [ exact (read_bits_le _ _ _ _ R2)
      | exact (read_bits_le _ _ _ _ R1) ]. }
  assert (Hbud1 : br_have (q_br q1) + br_bits (q_br q1) / 8
                  <= 4294967290).
  { pose proof (br_budget_mono (q_br q) (q_br q1) Hwf Hwf1 HlenT) as HBM.
    lia. }
  pose proof (read_bits_bound _ _ _ _ R1) as Hlb.
  change (2 ^ Z.of_nat 1) with 2 in Hlb.
  assert (Hput1 : 0 <= o_put (q_ob q1)) by (rewrite HOb1; exact Hput).
  assert (Hleft1 : 0 <= o_left (q_ob q1)) by (rewrite HOb1; exact Hleft).
  assert (Htie1 : q_out q1 = o_put (q_ob q1) + o_left (q_ob q1))
    by (rewrite HOut1, HOb1; exact Htie).
  assert (Hcap1 : q_out q1 <= 4294967295) by (rewrite HOut1; exact Hcap).
  assert (Hwh1 : w_whave (s_win (q_st q1)) = 0)
    by (rewrite HWh1; exact Hwh).
  assert (Hsn1 : t_sane (s_tab (q_st q1)) <> 0)
    by (rewrite HSn1; exact Hsn).
  assert (Hrt1 : q_ret q1 = 0) by (rewrite HRet1; exact Hrt0).
  destruct HArm as [ (Hty & Hm1)
                   | [ (Hty & Hm1 & HtL & HtLb & HtD & HtDb)
                     | (Hty & Hm1) ] ]; subst ty.
  - (* ---- stored block ---- *)
    destruct (zr_stored_trip c q1 Hc Hwf1 Hput1 Hleft1 Hm1)
      as [ (k1 & q3 & payload & HI3 & HDs & Hwf3 & HS3 & Hsum3 & Hput3
            & Hleft3 & Hm3 & Hl3 & Hret3 & Hin3 & Hout3 & Hwr3 & Hws3
            & Hwh3 & Hsn3 & Hfl3s & Hck3s & Hto3s & Hha3s)
         | [ (k1 & q3 & HI3 & HM3) | (n1 & s & HL1 & HMt) ] ].
    + apply (zr_body_tail n' c q (1 + k1)%nat lastb q3 IH Hn Hlb Hwf
               Htie Hcap Hwh Hsn Hrt0 Hbud).
      * rewrite (inf_iter_add 1 k1 c q q1 HI1). exact HI3.
      * unfold dec_blk.
        rewrite R1. cbv beta iota.
        rewrite R2. cbv beta iota zeta.
        change (0 =? 0) with true. cbv beta iota.
        rewrite HDs. cbv beta iota.
        rewrite HS3, HOb1. reflexivity.
      * exact Hwf3.
      * exact Hput3.
      * exact Hleft3.
      * rewrite Hsum3, HOb1. reflexivity.
      * exact Hm3.
      * rewrite Hl3. exact HLast1.
      * rewrite Hret3. exact HRet1.
      * rewrite Hin3. exact HIn1.
      * rewrite Hout3. exact HOut1.
      * rewrite Hwr3. exact HWr1.
      * rewrite Hws3. exact HWs1.
      * rewrite Hwh3. exact HWh1.
      * rewrite Hsn3. exact HSn1.
      * rewrite Hfl3s. exact HFl1.
      * rewrite Hck3s. exact HCk1.
      * rewrite Hto3s. exact HTo1.
      * exact Hha3s.
    + right; left. exists (1 + k1)%nat, q3.
      split; [ rewrite (inf_iter_add 1 k1 c q q1 HI1); exact HI3
             | exact HM3 ].
    + right; right. exists (1 + n1)%nat, s.
      split; [ exact (inf_loop_after_iter 1 c q q1 n1 s HI1 HL1) |].
      destruct s as [qx|qx|qx r| |]; try exact HMt.
      rewrite HMt. exact HRet1.
  - (* ---- fixed huffman block ---- *)
    destruct (HFix c q1 Hc Hwf1 Hha1 Hbud1 Hput1 Hleft1 Htie1 Hcap1
                Hwh1 Hsn1 Hm1 HtL HtLb HtD HtDb)
      as [ (k1 & q3 & syms & r3 & HI3 & HDsym & HSt3 & Hwf3 & HRz & Hsum3
            & Hput3 & Hleft3 & Hm3 & Hl3 & HFr3 & Hha3r & Hbud3r)
         | [ (k1 & q3 & HI3 & HM3) | (n1 & s & HL1 & HMt) ] ].
    + destruct HFr3
        as (Hin3 & Hout3 & Hret3 & Hws3 & Hwr3 & Hfl3h & Hck3h & Hto3h
            & Hwh3 & Hsn3).
      apply (zr_body_tail n' c q (1 + k1)%nat lastb q3 IH Hn Hlb Hwf
               Htie Hcap Hwh Hsn Hrt0 Hbud).
      * rewrite (inf_iter_add 1 k1 c q q1 HI1). exact HI3.
      * unfold dec_blk.
        rewrite R1. cbv beta iota.
        rewrite R2. cbv beta iota zeta.
        change (1 =? 0) with false. change (1 =? 1) with true.
        cbv beta iota.
        rewrite HDsym. cbv beta iota.
        rewrite HOb1 in HRz. rewrite HRz. cbv beta iota.
        rewrite HSt3. reflexivity.
      * exact Hwf3.
      * exact Hput3.
      * exact Hleft3.
      * rewrite Hsum3, HOb1. reflexivity.
      * exact Hm3.
      * rewrite Hl3. exact HLast1.
      * rewrite Hret3. exact HRet1.
      * rewrite Hin3. exact HIn1.
      * rewrite Hout3. exact HOut1.
      * rewrite Hwr3. exact HWr1.
      * rewrite Hws3. exact HWs1.
      * rewrite Hwh3. exact HWh1.
      * rewrite Hsn3. exact HSn1.
      * rewrite Hfl3h, HFl1. reflexivity.
      * rewrite Hck3h, HCk1. reflexivity.
      * rewrite Hto3h, HTo1. reflexivity.
      * exact Hha3r.
    + right; left. exists (1 + k1)%nat, q3.
      split; [ rewrite (inf_iter_add 1 k1 c q q1 HI1); exact HI3
             | exact HM3 ].
    + right; right. exists (1 + n1)%nat, s.
      split; [ exact (inf_loop_after_iter 1 c q q1 n1 s HI1 HL1) |].
      destruct s as [qx|qx|qx r| |]; try exact HMt.
      rewrite HMt. exact HRet1.
  - (* ---- dynamic huffman block ---- *)
    destruct (HDyn c q1 Hc Hwf1 Hha1 Hbud1 Hput1 Hleft1 Htie1 Hcap1
                Hwh1 Hsn1 Hrt1 Hm1)
      as [ (lit & dst & r3 & HDD & HEx)
         | [ (k1 & q3 & HI3 & HM3) | (n1 & s & HL1 & HMt) ] ].
    + destruct HEx
        as [ (k1 & q3 & syms & r4 & HI3 & HDsym & HSt3 & Hwf3 & HRz & Hsum3
              & Hput3 & Hleft3 & Hm3 & Hl3 & HFr3 & Hha3r & Hbud3r)
           | [ (k1 & q3 & HI3 & HM3) | (n1 & s & HL1 & HMt) ] ].
      * destruct HFr3
          as (Hin3 & Hout3 & Hret3 & Hws3 & Hwr3 & Hfl3h & Hck3h & Hto3h
              & Hwh3 & Hsn3).
        apply (zr_body_tail n' c q (1 + k1)%nat lastb q3 IH Hn Hlb Hwf
                 Htie Hcap Hwh Hsn Hrt0 Hbud).
        -- rewrite (inf_iter_add 1 k1 c q q1 HI1). exact HI3.
        -- unfold dec_blk.
           rewrite R1. cbv beta iota.
           rewrite R2. cbv beta iota zeta.
           change (2 =? 0) with false. change (2 =? 1) with false.
           change (2 =? 2) with true. cbv beta iota.
           rewrite HDD. cbv beta iota.
           rewrite HDsym. cbv beta iota.
           rewrite HOb1 in HRz. rewrite HRz. cbv beta iota.
           rewrite HSt3. reflexivity.
        -- exact Hwf3.
        -- exact Hput3.
        -- exact Hleft3.
        -- rewrite Hsum3, HOb1. reflexivity.
        -- exact Hm3.
        -- rewrite Hl3. exact HLast1.
        -- rewrite Hret3. exact HRet1.
        -- rewrite Hin3. exact HIn1.
        -- rewrite Hout3. exact HOut1.
        -- rewrite Hwr3. exact HWr1.
        -- rewrite Hws3. exact HWs1.
        -- rewrite Hwh3. exact HWh1.
        -- rewrite Hsn3. exact HSn1.
        -- rewrite Hfl3h, HFl1. reflexivity.
        -- rewrite Hck3h, HCk1. reflexivity.
        -- rewrite Hto3h, HTo1. reflexivity.
        -- exact Hha3r.
      * right; left. exists (1 + k1)%nat, q3.
        split; [ rewrite (inf_iter_add 1 k1 c q q1 HI1); exact HI3
               | exact HM3 ].
      * right; right. exists (1 + n1)%nat, s.
        split; [ exact (inf_loop_after_iter 1 c q q1 n1 s HI1 HL1) |].
        destruct s as [qx|qx|qx r| |]; try exact HMt.
        rewrite HMt. exact HRet1.
    + right; left. exists (1 + k1)%nat, q3.
      split; [ rewrite (inf_iter_add 1 k1 c q q1 HI1); exact HI3
             | exact HM3 ].
    + right; right. exists (1 + n1)%nat, s.
      split; [ exact (inf_loop_after_iter 1 c q q1 n1 s HI1 HL1) |].
      destruct s as [qx|qx|qx r| |]; try exact HMt.
      rewrite HMt. exact HRet1.
Qed.

Lemma zr_body_walk_fuel : forall n c q,
  ZrHuffFixedLeg -> ZrHuffDynLeg -> zr_cflush_ok c ->
  (length (br_stream (q_br q)) < n)%nat ->
  zr_body_entry q ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  zr_body_exit c q.
Proof.
  induction n as [|n' IHn]; intros c q HFix HDyn Hc Hn Hentry Hm;
    [lia|].
  destruct Hentry
    as (Hwf & Hput & Hleft & Htie & Hcap & Hwh & Hsn & Hrt0 & Hlast
        & Hha & Hbud).
  apply (zr_body_blocks n' c q q HFix HDyn Hc).
  - intros q0 Hf He0 Hm0. exact (IHn c q0 HFix HDyn Hc Hf He0 Hm0).
  - lia.
  - exact Hwf.
  - exact Hput.
  - exact Hleft.
  - exact Htie.
  - exact Hcap.
  - exact Hwh.
  - exact Hsn.
  - exact Hrt0.
  - exact Hha.
  - exact Hbud.
  - exact (zr_step_at_type c q Hc Hm).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact Hlast.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** THE WALK, entry 1: at a block boundary ([M_TYPE], not after the
    final block). *)
Theorem zr_body_walk : forall c q,
  ZrHuffFixedLeg -> ZrHuffDynLeg -> zr_cflush_ok c ->
  zr_body_entry q ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  zr_body_exit c q.
Proof.
  intros c q HFix HDyn Hc He Hm.
  exact (zr_body_walk_fuel (S (length (br_stream (q_br q)))) c q
           HFix HDyn Hc ltac:(lia) He Hm).
Qed.

(** THE WALK, entry 2: the raw lane's fresh state ([M_HEAD] at wrap 0,
    where HEAD delegates straight to TYPEDO). *)
Theorem zr_body_walk_head0 : forall c q,
  ZrHuffFixedLeg -> ZrHuffDynLeg -> zr_cflush_ok c ->
  zr_body_entry q ->
  h_mode (s_hdr (q_st q)) = M_HEAD ->
  h_wrap (s_hdr (q_st q)) = 0 ->
  zr_body_exit c q.
Proof.
  intros c q HFix HDyn Hc Hentry Hm Hw.
  destruct Hentry
    as (Hwf & Hput & Hleft & Htie & Hcap & Hwh & Hsn & Hrt0 & Hlast
        & Hha & Hbud).
  apply (zr_body_blocks (length (br_stream (q_br q))) c q
           (qmode q M_TYPEDO) HFix HDyn Hc).
  - intros q0 Hf He0 Hm0. exact (zr_body_walk c q0 HFix HDyn Hc He0 Hm0).
  - exact (Nat.le_refl _).
  - exact Hwf.
  - exact Hput.
  - exact Hleft.
  - exact Htie.
  - exact Hcap.
  - exact Hwh.
  - exact Hsn.
  - exact Hrt0.
  - exact Hha.
  - exact Hbud.
  - exact (zr_step_at_head0 c q Hm Hw).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact Hlast.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Print Assumptions inf_loop_after_iter.
Print Assumptions zr_typedo_cases.
Print Assumptions zr_copy_frame.
Print Assumptions zr_copy_loop.
Print Assumptions zr_typedo_ride.
Print Assumptions zr_stored_trip.
Print Assumptions zr_body_tail.
Print Assumptions zr_body_blocks.
Print Assumptions zr_body_walk.
Print Assumptions zr_body_walk_head0.
