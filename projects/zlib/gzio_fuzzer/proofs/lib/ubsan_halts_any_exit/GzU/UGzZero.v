(* SPDX-License-Identifier: MIT *)
(** * GzU.UGzZero — on the UBSan image ([usegs]), from projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzP/GzZero.v — gz_zero's contract (gzwrite.c)

    gz_zero at 0x1dfc0 (gz_init first when nothing is allocated yet): the pending input compressed (gz_comp), then
    [len] zeros, at most [size] at a time.  The first round memsets the start of [in] (musl's memset); every round
    points [next_in] at [in], sets [avail_in], moves [x.pos] and calls gz_comp(Z_NO_FLUSH).  The binary peels the
    first round, as the model's [first] flag does.  The callees by their statements at [gzio_pc_u] /
    [gzio_callee_pc_u]: [GzContracts.gz_init_stmt] (proved: UGzInit) / [gz_comp_stmt2] and 
    [UCallees.memset_cspec]; the caller's world by [GzEnvLaws.env_laws].  The UBSan code differs from the plain
    build's in:
    - its 48-byte frame saves ra and s0..s3 above 8 bytes it does not write; s4 is not used;
    - the result is in a1 at the epilogue (0x1e104), and the zeros left are in s1 in the first round, then in s2
      with 0xffffffff in s1 in the loop (the plain build: s1, with s3 the mask);
    - UBSan's checks: the state's alignment after the entry ([UTrap.handle_align]), and in each round x.pos + n
      and the zeros left - n (signed), closed by [UTrap.utrap_close]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzCallees
     GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall GzInit GzComp GzZFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzI Require GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UCallees UGzComp.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_UGzZero () := KReplay.lz_vm "##YXI99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit2Gz6GzDefs4gzst00I47Corelib7Numbers7BinNums1Z00C!t:b;GzContracts5gz_ok!t>,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!tu?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!wzi6x_have!stj3g_x!u4G1!u4mnex!wW>mul!t9kg_size!t9=opp!{Bo7POS_MAX!u5j5x_pos!too6in_int!v}mmod!zFk4g_fd!thmwa!u^l8g_direc!svk5g_how!ssj7g_star!tjneof!wMmpast!u`mleve!~{k:g_strategy!tomrese!|mnskip!#;q72eq!#=,d!t6-ee!#=%29Datatypes4bool!#=-=3eqb!z<nrr!ssks_ain!vCntrm!stks_nou!y?ls_aoutC!#B27no!}6lGZ_READ!suj4zle!wdlb_data!thkg_!yNe5GzRel8out_li!#C3k5g_out!}a,5Lists7ListDef6Forall00C!~&;3snd!~G=list!#3]npath!#6Zlag!~,m7set_srcK!ubkz_src!#GJk!tm$ain!#OKi3gzx!#OJ-!xf3prod00!t;j5gzbuf!t=>6option!t?l6gzstrm00!x;j!#Rq$1!#6M77and_indK!#Qv;!xqpinb!tU88eq_ind_!#;qj8!{u$eek!svpkip!v'oposK!#AB:!w<k:!u/'14".
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** UBSan's checks: the trap on the branch's taken side. *)
Local Ltac br_trap := let K := fresh "K" in if_cases K; GiKit.br_norm K; [utrap_close K | clear K].

(** GzP/GzInit's [ileave] at [usegs]. *)
Local Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM usegs c s Q ms)
  | _ => idtac
  end.

Section Zero.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = munr.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable wr_ok : St -> Z -> Prop.

Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hinit : gz_init_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Hypothesis Hcomp : gz_comp_stmt2 usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                     iblocks env frame wr_ok.
(* memset at the UBSan image: GzU/UCallees text of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzP/GzZero's memset_cspec *)
Hypothesis Hmemset : memset_cspec cstack_of addr env frame.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.
Hypothesis Hstk_init : 48 + stack_of FGz_init <= stack_of FGz_zero.
Hypothesis Hstk_comp : 48 + stack_of FGz_comp <= stack_of FGz_zero.
Hypothesis Hstk_memset : 48 + cstack_of CMemset <= stack_of FGz_zero.
Hypothesis Hzrd_keep : zrd_keep_law usegs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law usegs addr zri iblocks.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.

(* [hide_impls] wraps every Prop implication hypothesis
   [H : A -> B] as [H : hid (A -> B)]. lia reads an implication hypothesis as a disjunction and splits on it, also
   inside zstep (zsimp's range rewrite and the store side conditions). After a call these walks carry twenty-odd of
   them, and one lia then took 400 s. A hidden implication still applies, since [hid] unfolds by delta, so only lia
   and zify stop seeing it. The statements are unchanged. *)
Local Definition hid (P : Prop) : Prop := P.
Local Ltac hide_impls :=
  repeat match goal with
  | H : ?A -> ?B |- _ =>
      let T := type of H in
      lazymatch type of T with Prop => change (hid (A -> B)) in H end
  end.

(** What gz_zero keeps of its entry handle [g] in the current one [gh]: the direct flag, the position not
    lowered and the position plus the pending skip, no caller buffer pending and room after the input, the size
    once set. *)
Definition zk (g gh : G) : Prop :=
  g_direct gh = g_direct g /\ x_pos (g_x g) <= x_pos (g_x gh)
  /\ x_pos (g_x gh) + g_skip gh = x_pos (g_x g) + g_skip g
  /\ src_ok gh /\ room_ok gh /\ (g_size g <> 0 -> g_size gh = g_size g)
  (* w_back's two appended clauses *)
  /\ (src_in g -> src_in gh) /\ (size_want g -> size_want gh).

(** gz_zero's frame (entry [sp]; ra and s0..s3 saved, the 8 bytes below them [j] as the entry left them) and the
    handle [gh] in state [st] and memory [mm]: what holds at every point of its body between calls. *)
Definition zinv (ra sp tp s0 s1 s2 s3 : word) (j : list byte) (c : Cl) (s : St) (m : mem) (lo file : Z) (g : G)
    (gh : G) (st : St) (mm : mem) : Prop :=
  zk g gh
  /\ env c st mm (owned dblocks iblocks (Some gh)) (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo
  /\ frame c s st m mm sp []
  /\ rw_cells usegs mm (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
  /\ file = addr (g_self gh) /\ g_fd gh = g_fd g /\ g_mode gh = GZ_WRITE
  /\ gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm file gh /\ gz_ok gh
  /\ fresh_ok gh /\ msg_ok gh /\ out_ok gh.

(** A round's handle: [k] bytes pending in [in] from its start. *)
Lemma zr_ok_round : forall (g : G) k, gz_ok g -> 0 <= k < 2 ^ 32 -> gz_ok (set_src (SrcIn 0) (set_ain k g)).
Proof using. ltac2:(KReplay.run1z (kr_t_UGzZero ()) [] "#1Njp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10p,3ptrp,2DSp,2ISO3g001>S11g001\S12!sH3f1O4g002nS13g003IS14g003eS15f1O2g004CS16f1g004_S17g005<S18g005ZS19g006?S1:O1O1S1;Q18Q19!s%1!sB$O1S1<!s,%=O1S1>O2S1?O2O2Q!u/5Q13!s%$4Q15g006dS1@g0082S1A!u940O4S1BO1S1CO2Q16Q1CQ17Q!tZ$g009=S1DQ!s%,!t\&O1S1EO1O2S1F!tT%!tA09bS1GQ!s}%HO2!s>$Hg00;0S1IQ1;g00;MS1J!t\9KO2S1L!s}0g00<[S1Mg00=8S1NO1g00>LS1O!t4&P!t4&PQ1N!s`&g00?YS1Qg00@lS1R!t;9SO1!t1$Qg00B:S1T!sM7!sJ&!uW&Q1K!vI&KQ!uu48Q1<O1S1Ug00CFS1V!tE9W!t~&W!xa7!s%/DQ1EO1S1X!w?'!s$/S1Y!tM+Qg00DTS1Z!u7>Qg00EdS1[!u[Eg00G1S1\!u59]!uw&]!yB+Q!tp$2S1^!t`0H@S1_!t`BIMS1`!sJBJ[S1a!sJBKjS1b!sJBM<S1c!utHNKS1d!ut9e!ut&eQ!ud+g00OYS1fQ11g00P3S1g!sb7g00QAS1h!sM%QaS1i!sm$5O2!yo$8!|p$n010!s#$20000O3!u4+R>S1j!u4HSKS1k!sJ,g00TXS1l!uF9mO3S1n!uK&nQ!#3_&!sw0UfS1o!s_,Q!s[%p!{,&pQ!}g1!s^,W4S1q!s^4r!t;&r!t;&g00XBS1sQ!v`$Q1Sg00X[S1tO3O1!sr$!sj0!u>51O4O3Q1I!zK$J!sE7S1uO2O2pB1000!tx&!t>+KQ15!t9%!x0&YjS1v!s1%[6S1w!sx%g00\DS1x!tM8!uu$IQ!xK$Q1iQ!#3x51O4Q1tO2S1y!xZ'Q1;!x]1Q!tv$3!tv%!yp%]PS1z!x%7!u5'v!s+$!ts,^_S1{!tsFy!}r'!z34!tT6_lS1|!s]$!z'%6Q15f!vh$6f0!#4u0=!#4Q'2O2i201cpB0120S1}g00`MS1~!tz+`jS20Q11O1g00aJS21!{G83S22!{p&6!ug&2!uC$>O2!|'%bXS23!|'9O2!s$S!{+/Q1@Q!#<$4g00cgS24!s>6e6S25Q15!uI$fFS26!te44f1O5O5S27O4S28O1S29!{z%29!#9K45Q1GQ!sL%:!}$%2:!{S<Q!sz%;O2S2<!so2MQ1NO1Q1O!st&=!st&=!#;}+Q1Q!zy6!s{&>!#6I&Q!#;o4!sI$!#;p12;!uK&;!uK5UQ!#;c4!t5&?!te&?Q!#;#-Q!#:z4!tB/QQ!#:v4!tb7!#:r4!tD&@!tz&@Q!#:c-Q!#:^4!tD2`!sFBa!sFBb!sFBc!uLHd!uL:A!uL&A!uL/!#3=$g!sY8!#4p+2A!#:8HQ!#:34!tq8!#:/,!#7j5!t~&BO3S2!#Eb%2C!#:'5Q!#9~/!sV%D!yG&DQ!{Y1!sY+q!sY4E!t1&E!t1+!#8\&2>Q!#9oKQ!~_5Q!~Z&Q!~U65f2!~U%F!#:N?Q2FO4S2GO!#:O:2;!#:O/!#8P1Q!#:@4!sx$O!#:AD!sN$!#:B$2H!#:B<!ti$!#8l+Q!#:=4!ya&!tl8{!tlF2H!#::<!tL4!#:5$}Q!#9M&Q!#9H%Q!#9C4!zW%3S2I!#9D2IO!#9D'Q!#9?4!{7&O2!s$Si211HpB1121f!s|&g00gU!#<8$g00hb!u'1O2S2J!sD+iBS2K!sG%O1Q!s1-1!s%Hg00jQQ2JO1g00k3!uF,O!#;%HlCS2L!{,4GfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OKS2MO4S2NO1S2O!}/&O!#;-:!sL$!#O7%2P!|3>!sz$QO2S2RO!#;-;!st$S!st&S!#;-D!s{$T!#;-?M!#;-4Q!uK&Q!#;-J!t5$U!te&U!#;-DM!#;-AM!#;-G!tD$V!tz&V!#;-DM!#;-AM!#;-AM!#;-AM!#;-AM!#;-G!uL$W!uL&W!#;-GM!#;-/W!#;-]M!#;-T!t~$XO3S2Y!u'&Y!#;-D!sV$Z!yG&ZQ!{Y1!#;-8!sY$[!t1&[!#;-4T!#;-N!~d5H!~fQOKS2\!#;=A\O4S2]O!#;=;Q!#;=S\!#;=I\!#;='^!#;==]!#;=DM!#;=N!tl42^!#;==]!#;=^M!#;=$_!#;=2_O!#;=@M!#;=Xg00mQS2`!zZ-@fGO1!zL%!s2%!#6&%S2a!{'1G!sO'4!s2&!yH%fCO2S2b!sY%c!sY-!#8<'!s^-!s2$!#8<%S2d!sT1FO1S2efF!t[$fF!tV+f!sM,2ef!#DP$fE!sE$S2gO2S2h!tx/!t_%iQ16fC!sK&jO2S2k!sK-UfB!t`$fB!#82%S2l!t40?!t4%?!tS+m!sE0=!sE%=!sE+n!tP0!#Mv$f;!#5K%S2o!sd0:!sE%:!sd+p!sE0!#Q%$f!#Q$&S2q!sE08!sE%8!sE+r!sE07!sE%7!sE+s!sE06!sE%6!sE+t!u005!sE%5!u0+u!sB$fQ11f!#7B+f5!#7ABS2v!tE03!s~%3!tE+w!tE/!#7C/f1O3S2x!sW$Q2x!#7&B!sU%y!x=$Q2yQ!zI'z!sX'!s[+q!s[3{!t2&{!#7'2fF!#7&9f2O3S2|!{`&DO2S2}!#5l+S2~!t=$!sl'C!#5n>fB!tv$30!#5[-fG!#5E$31!#5E;fD!#3v+S3!v6%z!#689!tE7AO!#51/31!#51;!t8%S3!#53FfDO3S34O3S35!sO$!#4x&34O!#4x$S36!x},<!x}%<!x}'37!s,%8O2!s$MQ13Q!#4S$!#3~$!#3V$!#35$!~q%!~R%!~9%!}x%!}_%!}F%!},%!|l%!|S%!|:%!{y%!{`%!{,%!zl1fcO2S39Q16fc!yP&S3:!sN$!z3$!xt%!wa=!#QROcQ2\O5O5S3;O4S3<Q!wU'S3=Q!vNQO2Q!#7z4H!#7z,HO1Q2}O!#I'9!sQ-!s2$!#I'-!xF'G!xF%G!#6v$3!xe$?!v2$f!v`0DO2S3@Q16fD!sQ&A!tC0UfC!t9$fC!#HR-!t4'!#[Y$f@!yT+B!sE0>!sE%>!sE+C!tJ0!z:,!#59$3D!sd0!#7b+!sd&EQ!yB>!s|+!#6V+!#Ff0f5!~;,6!#FOG!tW'!|G$6f4!tW&!t</!#6-0!}[$!#;|$Q3F!#6-C!sU$!wo$4Q3G!x_2!sX'2|!sv%2|!#5r3G!#5r:3O3S3H!#5r%EO2S3I!#D`8fD!#5o?C!w>%J!#5o/H!#5o%K!#5o<E!#D5D!#GU4I!#GWPOKS3L!#6Y'!#7c-3K!#6G<E!#DQIfEO3S3M!#D;13MO!#D;%2nO2!s$QQ2`!z_&eO2S3NQ16fe!xA$S3O!y:1@fI!#D7,I!#D7'!sL1G!sL'4!s2&Q3IO!#38:!sQ,!s2$!#386H!{L%H!|}+PQ13Q!#3;$!tD'!yc%QQ2g!t60Uf!#b?$fD!#3'6!#e8$fA!t#+RQ1!#8T&!t#+!#CN+!~j&S!tL$7!s+$!~W:!sc+!#BH+!~Q26!zu,7!~QP!#B\+!w@/3NQ3OO!~0>!}/$T!w0%3T!wW2!sX'3!w0%Q3H!~04H!~0;!#O}'f!t^$!~&8E!~&@D!t8%!~#-I!~#&U!~#=F!~#E!#<2Oe!~W7J!~YQOKO5O5!~X,!#4L,3U!~X=F!~XKFO3S3V!~X3VO!~X&3CO2!s$SQ!~M%f!x^$!~g+Q1@fKO1O2S3W!~J&K!~J&S3X!z1'WQ3X!z13G!s^%!~Y&!s[$!y2$GO2S3!}72!~c-!s[,!s2$!~c7J!{^%J!tT&ZO2S3[!sH0I!sH%I!sH&\O2S3]!tm/!tT%^Q3>!tU0U!#P]$4fF!#3&6CO2Q2jO2S3_!ul$R!sx0!#Oj+!~{&`!sK$CQ1!#Dv&!#3/4!sc+!#O'+!~{28!{q,9!~{G!#?N1gO2S3aQ16fg!#>$C5O3S3b!wC%3bQ!wj1!sX+q!sX3c!u1$Q3c!#3/3J!#3/:6!#3/'HO!#3/:G!#3/?!#5G%!#3/,K!#3/%d!#3/<H!#3/qg!#3/6LfK!#33N!#3/1!u]2E!u]13d!#3A<H!#3AJHO3S3e!#3A2eO!#3A&BO2!s$SQ!~z+L!~z&Q!#[{/GfM!~i-M!~i+IO2S3fO!|<$g!y}-!~l,!s^,!s2$!#[R&3!#Za,2efL!|L%L!#=S'i!sE0!$=@$f!$=?$S3!}x$!#Z}-5!tW%lQ!#3/$!#>2-U!#?X$4fH!#[@&3!#Oy$!tO$!~f%!sl+!#?&+!~`&o!sK$BQ!#?0'!~l5!#[2%!{Y$:!{4,;!#Y$C3!#?P,!w0,!#I_-7O3S3q!}T&q!~]D!sU$r!w4%3rQ!w^'!#3V'!~`8!s[$t!t2&t!~`4L!~`;8O3S3u!xu&JO2S3v!#Xg,3!#SG$!sl'I!~i@H!tv%x!~l0M!~l&!$6a<fJ!#Xg-!#[E$!#IyGNfM!~COOKS3{!~>;GO!~>1!$72<!t}%S3|!~AGJO3S3}!~A3}!~A'1!|#'B!zo%B!|F+~!s,$40O2!s$K!y11@!}g'6!s2&!#Eq,!~@%!}p%!}W%!};%!|~%!|e5!|LM!{q7fiO2S41Q16fi!{a-!{5%!yv%!xc=!#8TOiQ3{!#7j%!wd+!v`OO2O2Q!#5U9N!#5U,N!#AC8M!x2%M!#53$4!x-$!sE$!#5[-15!|s$44Q3Z!wz0U!#Aa$4fI!#A#,!#ja1DO2Q3AO2S45!sx0!yT,!#@B'!#AI$!wz<!#Y1$!~2$;!}b,<!#@fG!#Af/!#5?08O3S4!#YH$Q46!#5?C!sU$7!vv%47Q3vO!#@v53u!sv%3u!#5'3M!#5':9O3S48!#5'%KO2S49!#@k9J!#5$?IO!x4$:!#5$/N!#5$$4;!#5$<K!#WxVO!#5#POK!#LC+!#6q,4;!#4h<K!#@$JKO3S4<!#4e14<O!#@$&_O2!s$O!#L2,GfOO1O2S4=!s8$!s5$Q49O2S4>!y?1@!sP%!#4p%OO!#W}14=Q4!#JQ0!}c,O!}c-O!}c9N!|A%N!}c&?O2S4@!s~$!z<0!yS%AQ3j!t90U!#Lh$4fJ!}c-!#d_%!#AG&!#tx'!#?i$4!}A$3!#h1$!}S:!#Wl$!zW%<!z/,=!}MG!#L;$!u-+kO2S4CQ16fk!}=D!|<$!$=J%4D!wT$O!}=44!#tm$Q48!}=4N!}=;:!#J|'LO2S4E!}::K!}:@J!t;%!}7-O!}7&F!}7=L!#K#qk!}g7P!}iQ!#K#1!#3\-4F!}k=L!}kKLO3S4G!}k3GO!}k&45O2!s$SQ!}]+PO1Q4E!#Jm/!|~,Q!|~-Q!|~+S4H!yX,2efP!}%%P!#@r&4I!sE0!$:#$f!$9~$S4JO2S4K!{:0MO2S4LQ!#<H$M!sA-U!#K>$4fL!#J:&4NQ13Q!#Vh$!#br'3QQ!$#g$!}H&OQ13Q!#<9$!#@w%!}T4!#V9$!ze%>!z@,?!#J3C4PQ!#<\'1!#;r7;O3S4!$:G%4Q!}[D!sU$R!}[&R!|e&!v0$S!uD%T!sb'!se+q!se3U!t<&U!}y4P!}y;<O3S4V!t=&NO2S4W!#J=,4!#\f$!#<~,!~#>L!tv%Y!~&0Q!~&&Z!~&=N!#J=,4!#\L$!#<>GRfQ!}YOOKS4!#|k;KO!#43/4Z!}f=!t}$S4]!}iGNO3S4^!}i3^!}i'2!#O`$4!#<]K!xn1@!}O'6!s2&!#<00!sL&G!}u-!s2$Q!yh%Q13Q!}x%!}_%!}C%!}-%!|m5!|[M!|$7fmO2S4`Q16fm!{p-!{:%!y{%!xh=!#7oOmQ4\!#7,%!wi+4!#@]R!#5/1!}{%f!$EC$S4aO2S4bQ!vW+!u[+!|M$cQ4?!wI0U!#JW$4fM!#?2-!ud$!#pb$!sf+!$5w+!#I]'!#?T$!w=;!s`+!#|g+!#c[1?!}@,@!#?LG!#}%/!#5#0<O3S4d!z-%4d!#5#C!sU$e!z7%4eQ4WO!#?\6!$GD%4V!#4a3Q!#4a:=O3S4f!#4a%OO2S4g!#?_9N!#4^?MO!}3$h!#4^/R!#4^%i!#4^<O!#IsV!#4]Q!#Is,!#6O-4i!#4F<O!#?-JOO3S4j!#4C2jO!#Is&?O2!s$M!#Iq&!#>k+S!#Iv$k!s=$!s5$Q1!|$$l!yB1@!sP%!#4l%S!#4l;S!#4l,SO1Q4g!sL-4kQ4l!sZ/2efR!{s%R!}e&mO2S4n!sS$b!t&/!yQ%oQ4J!tB0U!#JY$4fN!}e/!#Y6$!#o?&3^Q!$/s$!#?O%!#Xd$!$4N,!}g6!#b\,@!z,,!$a%G!#{b1oO2S4qQ16fo!};D!|:$!#bI%4r!vZ1!sX+4f!wM%4f!};4R!};;>!#Iq'PO!#mo:O!}5@!#Nr%!}2-S!}2&s!}2=P!#Inqo!}b7T!}dQ!#In2!#3W,4s!}f=P!}fKPO3S4t!}f3tO!}f'PO2!s$SQ!}U+T!}U&!#In+2efT!|P%T!#I@'u!yF,2efS!sE%S!|o&vO2S4!$<70QO2S4xQ!#;q$y!sA-U!#JD$4fP!#I@'zQ1!#TD&!#mB'3lQ!#yK$!|o&{Q!#;t'!$9m-!|{/!#T-$!z7%B!yj,C!#I@D|Q!#<?3!#;?0?O3S4}!|2&}!}&D!sU$~!}&&~!|4&QO2S50!uD$5!$Wf'!se+q!se25!t/$6Q52!}H4!$VD:f@O3S5!}K'RO2S54!#I@,5!#b0$!#<K,!}Q>!yh$S56!}T0U!}T%57!}T=R!#I@,58!t?$!#;cGVfU!}'OOKS59!#I@:OO!#3]/57!}8=!t}$S5:!};GRO3S5;!};25;!};+[!vQ%<O!}4F!yS3@fU!#;P,U!#;P;U!#;P,UO1Q!yf%!sL-!#<s+!sQ,!s2$!#^`,!~&%!}f%!}Q%!}85!|~M!|K7fqO2S5=Q16f!#ub-!{]%!zF%!y3=!#7dOqQ59!#6z%!x4+!wIK!s$'!v/'u!u90!|N$>Q4m!v~0U!#J%$4fQ!#>Z,!#b5$!#lr'44Q!$/X$!#kq+!#M]$!vl:13Q!$GW'!#I31C!}3,D!#I3G~Q1!#4r:!~|$!$/_$Q5?!#4rC!sU$@!yY%5@Q54!sU/!sX'5!$US$Q53!#4T3U!#4T:AO3S5A!#4T%SO2S5B!#>|9R!#4Q?QO!|~$C!#4Q/V!#4Q%D!#4Q<S!#I3VW!#4PP!#I3,!#6B-5D!#49<S!#>KJSO3S5E!#462EO!#46&kO2!s$K!#I1%2efVO2S5FQ16fV!#=j$5G!y11@fW!#4P,W!#4P;W!#4P,WO1Q5BO!#4P:!sQ,!s2$!#l205FQ5GO2S5!#T70!#]v$fU!ts&IO2S5J!tR/!yh%KQ4v!tD0U!#J2$4fR!}n/!#X>$!{9'4AQ!$-8$!#?Y$5LQ1!#TU'!}w:!#Xb$!zl%D!zD,E!}bH!$-O0sO2S5MQ16fs!}RD!|Q$!#Kk$Q5N!w&2!}R+!%,_%5A!}R4V!}R;B!#IJ'TO!#IJ:S!}L@!$p4%!}I-W!}I&O!}I=T!#IJqs!}y7X!}{Q!#IJ1!#3n-5O!}}=T!}}KTO3S5P!}}3PO!}}'iO2!s$SQ!}x%W!|'&Q!#IH/WO2Q5QO2S5!#=A0UO2S5SQ!|Y%T!sA-U!#I{$4fT!#Hw&5UQ1!#SJ&!#l#'4LQ!$%I$!|D&VQ1!$,J1!|P4!#S4$!yd%F!y?,G!#HwC5WQ!#;|-1!#;'4CO3S5X!{_&X!|WD!sU$Y!|W&!#Y\$;!v0%Z!uD%!$F%'!se+q!se3\!t<&\!|u4X!|u;DO3S5]!t=&VO2S5^!#Hw-!~w%!#<7,!|~>!}^$S5`!}%0Y!}%&a!}%=V!#Hw-!#Xd$!#;OGZfY!|XOOKS5c!#Hw:!#hS%!|e+a!|e=!t}$S5d!|hGVO3S5!$Ak25!$Ak'4@!vQ%fO!|aG!xj0@fY!#;K,Y!#;K;Y!#;K,YO1Q!yd%!sL-!#;K+!sQ,!s2$!$$W6!{5%fX!#T:&5gQ13Q!}}%!}h%!}O5!}=M!|b7fuO2S5hQ16fu!#I6-!si$!z]%!yJ=!#7POuQ5c!#I6&!xK'!w`I!s$,Q!#5$1!|_$iQ5G!w90U!#>z$4f!%1r-!#aL%!#l3&4cQ!$+`$!#HU'!$7E-!vf5!tA+!$^%+!#I71G!}K,H!#`wG!$jk/!#520DO3S5j!z=%5j!#52C!sU$k!ys%5kQ5^!sU/!sX'5!%[_%5]!#4l3Y!#4l:EO3S5l!#4l%WO2S5m!#>i9V!#4i?UO!{4$n!#4i/Z!#4i%o!#4i<W!#I7V[!#4hP!#I7-!#6Z,5o!#4Q<W!#>8JWO3S5p!#4N2pO!#4N&KO2!s$I!#I5+YO2S5qQ16fY!#>;%!$cV/Q1@f[!#4h,[!#4h;[!#4h,[O1Q5mO!#4h:!sQ,!s2$!#4h6Z!t@$fZ!tb&sO2S5!%#{&5qQ5rO2S5!#S}0!yf$vQ5Q!tD0UfV!t:$fV!}s/!#Wh$!#lA&4oQ!$,3$!#?o%!sD%!$7X,!}|5!#X4$!zj%H!zB,I!#I5G!$i>0wO2S5xQ16fw!}PD!|O$!%$e%5y!w&2!}P+l!wu%5l!}P4Z!}P;F!#I5'XO!#I5:W!}J@V!t8%!}G-[!}G&z!}G=X!#I5qw!}w7\!}yQ!#I52!#3l,5z!}{=X!}{KXO3S5{!}{3{O!}{'IO2!s$S!{y$s!$Z+-!~6%|!|7&}!y6-U!#>T$4fX!#Hk'~Q13Q!#Rk$!#kR'4!zP$Q!{z'6!uK$!$'s/!|-4!#RU$!yB%J!xu,K!#HkC61Q!#;_3!#:_0GO3S6!yv$6Q62!|5D!sU$3!|5%6!{?'YO2S64!uD%!$LQ'!se+q!se3!$K0%66!|S4\!|S;HO3S67!t=&ZO2S68!#Hk,69Q!|\/Y!|\@!}<$S6!$J;0]!|_%6!$J;=Z!#Hk,6<Q1!#;'J^f]!|6OOKS6=!#Hk:!$'3%!u/'6!$JS=!t}$S6>!|FGZO3S6?!|F26?!|F+n!vQ%@O!|=E!xh0@f]!#;#,]!#;#;]!#;#,]O1Q64O!#;#:!sQ,!s2$!#;#6!#Ob$f\!#;#$6AO2S6!%-00!%ID$f[!sH&CO2S6DQ13Q!~,%!}l5!}ZM!}#7fyO2S6EQ16fy!|o-!|9%!zz%!yg=!#7KOyQ6=!#6a%!xh+!w}G!s$/Q!#5&1!#T8$fY!#={,!#a6$!#kb'5>Q!$'_$!#Hp+!$6F,!vN5!v6+!$hE+!#Hp1K!}P,L!#>6G!$tl,!#572HO3S6!%0}%6!%0}D!sU$!%0}%6GQ68!sU/!sX'6!%#r$Q67!#4q3]!#4q:IO3S6!%0}&[O2S6!%0}:Z!#4n?!#9P$6!%0}0^!#4n%!%0}=[!#HpV_!#4mP!#Hp,!#6_-6!%0z=[!#=sJ[O3S6L!#4S2!yY$>O2Q4wO!{CF!%0p-!wJ$MQ6!$;b1@f_!#4c,_!#4c;_!#4c,_O1Q6!%0f<!sQ,!s2$!#4c6^!t@$f^!#VN&6N!sE0!#Ox$f]!#4`%OO2S6!$?L&!u:$!tH0U!#I[$4fZ!}k/!#WB$!#k_&5KQ!$+[$!#?l%QQ1!#T%'!}t:!#Wf$!zb%L!z:,M!}XH!$s60{O2S6RQ16f{!}HD!|G$!%bZ%6S!w-2!}H+!%0=%6!%0=4^!}H;J!#Hh'\O!#Hh:[!}B@!#\1%!}?-_!}?&T!}?=\!#Hhq{!}o7`!}qQ!#Hh1!#3d-6T!}s=\!}sK\O3S6U!}s3UO!}s'uO2!s$S!{^$A!#Hh,U!#>8$4f\!#HM&6!zo$!#R'$!#\~'5SQ!#t[$!{_&WQ1!$&]1!{k4!#Qm$!y#%N!xZ,O!#HMD!$Lr$!zi1!#:</KO3S6!%cG%6!%cGC!sU%!%cF%6Z!z|&]O2S6!$-h$6\Q!|#2!{X0!se$!#\L%6!#\L4`!|8;LO3S6^!t=&^O2S6_!#HM-!wI%!#;H,!|A>!|y$S6a!|D0a!|D&b!|D=^!#HM-!%]N$!#:`Gbfa!{sOOKS6d!#HM:!w&$!|$-b!|$=!t}$S6e!|'G^O3S6f!|'3f!|''5!$}7$6gO!{xC!xf0@fa!#:f,a!#:f;a!#:f,aO1Q!y`%!sL-!#:f+!sQ,!s2$!#:f6`!t@$f`!#:G%hO2S6!%+{0_O2S6jQ16f_!sK&kO2S6!$Je/!{9%mQ6!%A~%!~#5!}mM!}:7f}O2S6nQ16f!$>7-!|L%!{5%!yz=!#7CO}Q6d!#H`&!x{'!x8E!s$1!uu't!s+$!${/&5iQ!$+H$!#Gb'!#Kx%!v2:!ur+!$fO+!#HD1O!}G,P!#=jF!#>T$1!#5-7LO3S6o!z=%6!$L?D!sU$!&@V%6pQ6_O!#=z6!#A[$Q6^!#4h3a!#4h:MO3S6q!#4h%!z9$r!#>$9^!#4e?]O!}:$s!#4e/b!#4e%t!#4e<_!#HDVc!#4dP!#HD-!#6V,6t!#4M<_!#=OJ_O3S6u!#4J2uO!#4J&RO!{#G!#HB%U!#92$vQ14f^Q1YO2S6!%h#1@fc!#4d,c!#4d;c!#4d,cO1Q6rO!#4d:!sQ,!s2$!#4d6b!t@$fb!#4?%xO2S6y!sH0aO2S6zQ16fa!sK&{O2S6|!tf/!yv%}Q6k!t,+6vQ6w!s4%!#V`%!#S;'vQ!$+E$!#?m%!#Vr$HQ!}~>!#W+$!zl%P!zD,Q!}bH!$qJ/p+01@O2S70Q16!s3$!}XDMO3S7!vg&7!w63!}X+!%;4%6q!}X4b!}X;N!#HT'`O!#HT:_!}R@!#4u%!}O-c!}O%72!}O=`!#HTp!vc%!~&6d!~+Q!#HW2!#3w,72!~-=`!~-K`O3S73!~-273O!~-'!#:9QO2O2Q!~/%_!~/$Q2`Q!#QP$6!%e~&5|Q!#uZ$!{P%74Q!#:e'!#QJ%!{\4!#QD$!xj%R!xE,S!#H?C7!$L3$!#;7/!#:70OO3S7!#hP%7!%4ZD!sU$!%4Z%7!#hO&aO2S78!uD%9Q!{j2!{C0!se$!%y6$Q7:!{{4d!{{;PO3S7;!t=&bO2S7<!#H?,7=Q!|+/a!|+@!|d$S7>!|/0e!|/&?!|/=b!#H?,7!#>$$!#:[Gffe!{[OOKS7A!#H?:!#>E%!{h+?!{h=!t}$S7B!{kGbO3S7C!{k3C!{k+t!vQ%DO!{^A!xd0@fe!#:W,e!#:W;e!#:W,eO1Q78O!#:W:!sQ,!s2$!#:W6!$qn$fd!#[}&7E!sE0!%Uq$fc!#:Q$7!s'$!$Iz/!{1%HQ6{!tR0U!#I>$4f`!#\/,!~5/!}{M!}H7p+01BO2S7I!#9u%B!}>-!|`%!{I%!z6=!#7BRBQ7A!#6X%!y:+!xOC!s$3!ux'!#mc,15!$&-,!#HW+!#Ko$!v<:!s`+!$ef+!#HW1S!}_,T!#=sG!%--=PO3S7!%`?$Q7J!#5FC!sU$K!z5%7KQ7!&O/77!&VO%7;!#5$3e!#5$:QO3S7L!#5$%cO2S7M!#>'9b!#4}?aO!{N$N!#4}/f!#4}%!$KU=c!#HWVg!#4|P!#HW,!#6n-7!$Jy=c!#=OJcO3S7!$Jy27!$Jy'6!{2FQ2`Q6jQ6!#ea/Q1@fg!#4h,g!#4h;g!#4h,gO1Q7MO!#4h:!sQ,!s2$!#4h6fO2S7QQ!%ig$FO2S7RO2S7S!sK0!&lR$fe!sH&TO2S7U!sH&39Q7F!tN0U!#I>$4fb!#4d-lQ!#4j'13Q6MQ!#xH$!#?s%!#S`-!}l:!#Vi$!zZ%T!z2,U!}PH!#LM/p+01DO2S7W!#5N%D!}FD!|E$!$,,$Q7X!w:2!}F+!#vG$Q7L!}F4f!}F;R!#HE'dO!#HE:c!}@@b!t8%!}=-g!}=&Y!}==d!#HEtD!}p7h!}rQ!#HE1!#3e-7Y!}t=d!}tKdO3S7Z!}t3ZO!}t'!%frV6jQ6h!~2$!#^z&6mQ!#s'$!{C&[Q!#:M'!#Q4%!{O4!#Q-$!x]%V!x8,!&NJCS7\Q!#:p3!#9p0SO3S7!#h;%7]!{PD!sU$^!{P&!#h:&eO2S7_!uD%`Q!{]2!{60!se$a!t<&a!{n4h!{n;TO3S7b!t=&fO2S7c!#H8-!&F2$!#:|,!{w>!|W$S7e!{z0i!{z&f!{z=f!#H8-!#`m$!#:<Gjfi!{NOOKS7h!#H8:cO!~'07f!{[=!t}$S7i!{^GfO3S7!%3[27!%3['6!%JP$7!$iU?!xb1@fi!#:L,i!#:L;i!#:L,iO1Q7_O!#:L:!sQ,!s2$!#:L6h!t@$fh!#H6'!&J]0g!sE%g!#:F%mO2S7!#Br&3NQ7T!tH0U!#I,$4fd!#:F-|Q!#:L'!}oM!}<7p+0!tU%o!#9\%!$-s-!|T%!{=%!z&=!#7%RFQ7h!#H+&!y-'7!$nrMO2O2Q!#lq1!$%H+!#GD'!#HN-!v65!s`+!$YR+!#G~1W!}M,X!#=TF!$nf-!#542TO3S7p!t8$Q7p!#54C!sU$q!y}%7qQ7c!sU/!#=^'!#bf$Q7b!#4n3i!#4n:UO3S7r!#4n%gO2S7s!#=d9f!#4k?eO!{>$t!#4k/j!#4k%u!#4k<g!#G~Vk!#4jP!#G~-!#6\,7u!#4S<g!#=0JgO3S7v!#4P2vO!#4P&lO!zvC2`Q6zQ6{!xk1@fk!#4V,k!#4V;k!#4V,kO1Q7sO!#4V:!sQ,!s2$!#4V6!$\8$fj!#47%wO2S7x!sH0iO2S7yQ!%qM$!sK$zO2S7!u4'3aQ7!%%T2f!tD$ff!#4\,!#VD$!#iu'6}Q!#wv$!#?_%!#4z$NQ!}j>!#V@$!zX%X!z0,Y!}NH!$aR/p+01HO2S7}!#5F%H!}DD!|C$!%72%7~!w:2!}D+!'56%7r!}D4j!}D;V!#G|'hO!#G|:g!}>@f!t8%!};-k!};%80!};=h!#G|tH!}n7l!}pQ!#G|2!#3c,80!}r=h!}rKhO3S81!}r28!|3$!}r$!$vmV6zQ6x!$2t%7HQ!#rO$!{=%8!#9{$iQ!#=?'!{I57!$;&,Z!x2,[!#GvC8!{@%!#:h/!#9h0WO3S8!&P4$Q84!{JD!sU$!tC$4Q85!zT&iO2S86!uD%7Q!{W2!{00!se$!%lk%8!%lk4l!{h;XO3S89!t=&jO2S8:!#Gv,8;Q!{q/i!{q@!|Q$S8<!{t0m!{t&=!{t=j!#Gv,8!%se$!#:4Gnfm!{HOOKS8?!#Gv:!%Mh%!{U+=!{U=!t}$S8@!{XGjO3S8A!{X3A!{X+y!vQ%!#P]=!x`1@fm!#:D,m!#:D;m!#:D,mO1Q!yZ%!sL-!#:D+!sQ,!s2$!#:D6lO2S8CQ16fl!#9z$8DO2S8!#i20k!te$fk!sH&!s'$!#i2&41Q7z!tN0U!#Hq$4fh!#:D-UQ!#:J'!}sM!}@7p+01JO2S8H!#9Z%!#dx-!|X%!{A%!z-=!#7#RJQ8?!#6=%!y2+8!#U~Q!ul'|!ur?!uZ'!$XG,!#G^1[!}5,\!#=6G!&m{/!#4t0!~~$!&IU$Q8I!#4tC!sU$!%|d$Q8JQ8:O!#=@58!'BT%89!#4V3m!#4V:YO3S8K!#4V%kO2S8L!#=F9j!#4S?iO!}$$M!#4S/n!#4S%N!#4S<k!#G^Vo!#4RP!#G^,!#6D-8N!#4;<k!#<jJkO3S8O!#482OO!#48%7GO!zXA2`Q!&jr'^O2S8!zJ0Q1@fo!#4H,o!#4H;o!#4H,oO1Q8!'\b0!#4H-!sQ,!s2$!#4H6!'SF$fn!#U>&8Q!sE0m!sE%m!#4B%RO2S8!#i$&4CQ8!#h^2j!t>$fj!#4B-nQ!#4H'!#i<$8PO2S8TQ13Q!$3;$!}e;!#Um$!zS%\!z',]!}IG6!&il,!#4}$LO2S8U!#4}%L!}?D!|>$!$wW$Q8V!w,2!}?+!'_:%8K!}?4n!}?;Z!#GY'lO!#GY:k!}9@j!t8%!}6-o!}6&W!}6=l!#GYtL!}i7p!}kQ!#GY1!#3^-8W!}m=l!}mKlO3S8X!}m3XO!}m'EO2!s$S!}~&d!}~&YQ2`Q!$#n$!#P4%!{;4!#P-$!xI%^!w|,_!#GKDZQ!#:U3!#9U0[O3S8!'6+%8[!{<D!sU$!$UM$Q8\!zF&mO2S8!$C7$8^Q!{I2!zz0!se$_!t<&_!{Z4p!{Z;\O3S8!%,Y$;fnO2S8a!#GK-!$%c$!#:a,!{c>!|C$S8c!{f0q!{f&!&YB=n!#GK-eQ1!#9yJrfq!{:OOKS8f!#GK:kO!}o08!&Xl=!t}$S8g!{JGnO3S8h!{J3h!{J+!&/`$8!#P+;!x^1@fq!#:#,q!#:#;q!#:#,qO1Q!yX%!sL-!#:#+!sQ,!s2$!#:#6!#b8$fp!#9`%jO2S8k!sH0oO2S8lQ!%rN$!sK$!zv$!#hE&4`Q8R!tN0Ufl!tD$fl!#:,-{Q!#:3'!#h{$!#|^$!#RP%o!sD$!~'F!}P7p+01NO2S8p!#9\%N!#G[-!|h$!{Q%!z>=!#7%RNQ8f!#G[&!yB'8!#U]Q!uf'!ul:!uT'!$WQ,!#GU1_!}?,`!#=2G!$kr,!#4~2\O3S8!$G<%8!&[JD!sU$!%x#%8rQ8aO!#=<6!u0%Q8`!#4`3q!#4`:]O3S8!$D{$;!z9%t!#=B9n!#4]?mO!yn$u!#4]/r!#4]%v!#4]<o!#GUVs!#4\P!#GU-!#6N,8v!#4E<o!#<fJoO3S8w!#4B2wO!#4B&!&~$?Q2`Q7QQ7!%t;1@fs!#4H,s!#4H;s!#4H,sO1Q8tO!#4H:!sQ,!s2$!#4H6rO2S8xQ16fr!#3~%yO2S8z!sK0!zp%fq!sH&{O2S8!|L'4qQ8!#h12n!tD$fn!#4H,!#UC$!#hg-!#v`$!#4H%}!sD$SQ!#Gs'!}f58!}J-`!z+,a!}JH!#t;/p+01PO2S8~!#4x%P!}@D]O3S9!|&$4Q90!w:2!}@+s!x,%8s!}@4r!}@;^!#GV'pO!#GV:o!}:@!z&$!}70s!}7%9!'?,=p!#GVtP!}j7t!}lQ!#GV2!#3_,91!}n=p!}nKpO3S9!'tb29!v^$!}n$!#r}C!s$5!~%$m!~2$!#Or$!{'4!#Os$!x9%b!wl,c!#GFC9!zz%!#:F/!#9F0_O3S9!#gk%9!#gkD!sU$!#gk%9!#gk&qO2S9!#gk$9!#gk@!se$!#gk%9!#gk4t!{J;`O3S9!#gk&rO2S9!#gk-9!#gk0q!{S@!|3$S9!#gk0u!{V&!#gk=r!#GF,9!#gkMvfu!{&OOKS9!#gk;oO!}_09!#gk=!t}$S9!#gkGrO3S9!#gk29!#gk'7x!vQ%!#bJ9!x\1@fu!#9z,u!#9z;u!#9z,uO1Q9!#gg<!sQ,!s2$!#9z6!&t_$ft!#ZE&9C!sE0!#6T$fs!#9t$9DO2S9!#h'&5=Q8!$Qc2!$mO$fp!#9t-!}K$!#h?-!#{x$!#9t$9FQ13Q!$1{$!}{A!}H7p+01RO2S9G!#9D%R!}>-!|`%!{I%9!#gskRQ9!#gs&!y:+9!#gsR!u`&!uf4!uN'fdO2Q8YO!#<e,c!}&,d!#<eG!&7|-!#4i1!~s$!%0u%9!#}zD!sU$!&p'$Q9IQ9!#g`79!#g`%9!#g`4u!#4K:aO3S9!%-_$;fsO2S9K!#<u9r!#4H?qO!ya$L!#4H/v!#4H%M!#4H<s!#G1Vw!#4GP!#G1,!#69-9M!#40<s!#<AJsO3S9N!#4,2NO!#4,%8!#g`=Q2`Q7yQ7z!xe1@fw!#43,w!#43;w!#43,wO1Q9KO!#43:!sQ,!s2$!#436v!t@$fv!#43'O!sE0!&t-$fu!#43%PO2S9!#gt&5MQ9D!tH0Uf!#Nt$fr!#43-!|y$!#h0-!#ug$!#43%RQ13Q!$1U$!#Tu%!#4?38!&J>,d!y|,!+?SG!$`x0p+01TO2S9S!#4c%T!}8D!|7$!'E>%9T!w42!}8+!$\J%9J!}84v!}8;b!#G%'tO!#G%:s!}2@!$t+%!}/-w!}/&!'E>=t!#G%tT!}b7x!}dQ!#G%1!#3W-9!'EA=t!}fKtO3S9!'EA29!'EA'8!#gYV7yQ7w!~+$!z}4!#O@$!x3%f!wf,g!#F{DWQ!#:13!#980cO3S9!%~G%9!%~GD!sU$!%~G%9!%~G&uO2S9!%~G$9!%~G@!se$!%~G%9!%~G4x!{D;dO3S9!%~G&vO2S9!%~G-9!%~G0u!{M@!$nG$9!%~G0y!{P&!%~G=v!#F{-!%~GMzfy!z|OOKS9!%~G;!$<B%!{1+!%~G=!t}$S9!%~GGvO3S9!%~G29!%~G'8!&>@$9!%ye7!xZ1@fy!#9l,y!#9l;y!#9l,yO1Q9!%~7<!sQ,!s2$!#9l6!'oO$fx!#9l'g!sE0w!sE%w!#9l%hO2S9!%;F&5hQ9P!tH0U!#Gp$4ft!#9l-!#fO$!#go,!#{9$!#9l%j!sD$!#Fa$!#ZA$!}y:!}F7p+01VO2S9k!#9<%V!#Fy-!|^$!{G%9!&#1g!t0%9!&#4&!y8+9!&#4R!uZ&!u`-!uH'!$U1,!#g,1g!}%,h!#<^G!+`B/!#4h0!~r$!%r[%9l!#4hC!sU$m!ya%9mQ9^O!#<h6!$_B%9!%HW4y!#4J:eO3S9!%pE$;fwO2S9o!#<n9v!#4G?uO!yb$p!#4G/z!#4G%q!#4G<w!#FzV{!#4FP!#Fz-!#68,9q!#4/<w!#<:JwO3S9r!#4+2rO!#4+&!#g,;Q2`Q8CQ8!$'M/Q1@f{!#42,{!#42;{!#42,{O1Q9oO!#42:!sQ,!s2$!#426z!t@$fz!#3k%sO2S9t!sH0yO2S9uQ!%h@$!sK$vO2S9!$o4&5xQ9h!tN0U!#Gu$4fv!#48,!#Tc$!#g_-!#uD$!#48%!}D$!$0p$!#T]%!#4D3!#TW$!zP%h!z$,i!}FH!${\/p+01XO2S9y!#4h%!#>~D!|;$!vJ$4Q9z!w:2!}<+!+_Y%9n!}<4z!}<;f!#F~'xO!#F~:w!}6@!'A%%!}3-{!}3&{!}3=x!#F~tX!}f7|!}hQ!#F~2!#3[,9{!}j=x!}jKxO3S9|!}j3|O!}j'!$c-QO2O2!~%$R!~2$!zw-!#O7$!x,%j!w`,k!#FxD!#os$!$\01!#96-gO3S9~!z$&~!zxDgO3S:!#n{%:!'tc$;!~2$:1O2O2S:!{,4!z^0!se$!&Zd%:!&Zd4|!{>;hO3S:4!t=&zO2S:5!#Fx,:6!{G0y!{G@!#cJ$:7!{J0}!{J%:8!{J=z!#Fx,:9!{M;!zr5~f}!zvOOKS::!#Fx:wO!}S0:8!{'=!t}$S:;!{-GzO3S:!'H+2:!'H+'8z!vQ%=!zm6!xX0@f}!#9j,}!#9j;}!#9j,}O1Q!yR%!sL-!#9j+!sQ,!s2$!#9j6!+#G$f|!#Fv&:>!sE0!+6Z$f{!#9d$:?O2S:!%Uu&6EQ9!&ZX2x!t>$fx!#9d-QQ!#9j'!#gO$!#z`$!#9d$:AQ13Q!$0R$!#Z6%!#9p3!}w%!}D7p+01ZO2S:B!#94%Z!}:-!|\%!{E%!z2=!#6YRZQ::!#5o%!y6+!xK7!s$?!uT'!#Ep/!$2e$6fl!#Fp3k!|y,l!#<PG!$h%,!#4`2!~j$!+a8%:!+a8C!sU%!'Jk%:DQ:5O!#<Z5:!#uO%:4!#4B3}!#4B:iO3S:E!#4B%{O2S:F!#<`9z!#4??!$YP$:G!#4?/~!#4?%!+_K<f{!#FpUp+01@!#4AP!#Fs,!#63-:!+_g<!th4!#4#;{O3S:!+_P2:!+_P'9!#\/9Q2`Q8lQ8!',}/Q1@!uT$!#40+!s5&!#438!sR-4!s5,Q:!sR3!#49'!sW1!s5'!#4?6!#<<$f~!#4?'J!sE0!&}o$f}!#4?%KO2S:!&;L$3Q6RQ:!'<|2!#DV$fz!#4?-iQ!#4E'!#g[$!#u'$!#4?%MQ13Q!$0F$!#Ta%!#4K3!#T[$!z]%l!z5,m!}SG8!#f}3\O2S:N!#4o%\!}ID!|H$O!vh%:O!w:2!}I+!+kH%:!+kH3!|'%!}I7j!#F}'|O!#F}:{!}C@z!t8%!}@,!xV$!}C&P!}C=|!#G$t\!}v:A!}{T!#G-1!#3q-:P!}}=|!}}K|O3S:Q!}}3QO!}}'!+,IV8lQ8j!~G$!zz$!#O9$!x0%n!zn,o!#G$C:RQ!#:F3!#9F0kO3S:!'3%$Q:S!z{D!sU$!#nz%:T!z,&}O2S:!&V`$:V!{03!za0!se$!+bk%:W!{A3!xN$!{D;lO3S:X!t@&~O2S:Y!#G'-Z!{M0}!{M@!|,$S:[!{P3B!{P&\!{P=~!#G--]!{S;!zx8C!t1$!{&UOKS:^!#G::{O!}h0:\!{7=!u1$S:_!{:G~O3S:`!{:3`!{:+O!v`%a!zw4!xh0@!uh$!#:10B!#:1>B!#:10BO1Q!yn%!sR-!#:1/B!#:10B!#:17!w9$!tR$!yw&!#:7%b!sK3@!sK+!+LB$S:cO2S:!+^^&6nQ:K!tZ0U!#HM$4f|!#:=-wQ!#:C'!#h+$!#{5$^O2S:eO2S:f!sG$CQ!#Zi+!#:L3!~P%!}u7p+0!sq%g!tz&^!#GY-!}5$!{s%!z]=!#72R^Q:^!#GY&!yU'!xj5!s$AQ8!&8x0!$T7+!#GS1o!#56+p!#<~G!$gq,!#532lO3S:!#hW$Q:h!#53C!sU$i!yg%:iQ:YO!#=06!#v#%:X!#4m6B!#4m:mO3S:j!#4m$!z&&S:k!#=<9~!#4m?}O!z}$l!#4m2C!#4m%m!#4m;!tG&!#G_WDp!#4r[!#Gk-!#6s,:m!#4[;!tw7!#4[:!sR%3S:n!#4^2nO!#4^&!$WQ7Q2`Q8xQ8!$5r1@!ud$!#4d0D!#4d>D!#4d0DO1Q:kO!#4d=D!#4d0D!#4d;!#ON$!xJ&!#4d%o!sK3B!sK+!+--$S:pO2S:!+'|&70Q:c!tZ0U!#Hr$4f~!#4d,!#Ul$!#hX-!#v,$!#G{%r!sD$OQ!#Uf+!#4m3!#U`$!{#%p!}{,q!}{H!#gz3`O2S:s!uO&`!}qD!|m$!#w[$Q:t!wF2!}q+!&r/%:j!}q7C!}q;n!#G~&p!#9?$!}k9!zE$!}n@~!tA%!}k1D!}k&u!}k@A!#H/t`!~F:Ep!~K_!#H;2!#4S,:u!~M@A!~MNAO3S:!%DK2:!%DK'9!%{tV8xQ9DQ2`Q!#PO$!{-%r!{-,s!#H;D!|K$8!$P4=oO3S:!+pa%:!+paD!sU$!&nz%:y!zB,BO2S:!#bu%{!{K3!zy0!sh$!+az%:|!{\7E!{\;pO3S:}!tC,CO2S:~!#HA,;0!{e3B!{e?!xR'2S;1!{k3F!{k%;2!{k@C!#HJ,;3!{n;!{;8G!t4$p!{E`OKS;4!#HV9p!#:N%!~=-;2!{U@!uC$S;5!{XJCO3S;6!{X2;6!{X+!$4@$;7!{;2!y/0@!u{$!#:w0F!#:w>F!#:w0FO1Q!z5%!sR-!#:w/F!#:w0F!#:w;!#X+$!s0$!#:w&;8!sK3D!sK+!+n\%;9O2S;:!sN&7IQ:p!tZ0Up!#I`&4!s0$!#:}-LQ!#;''!#iq$!#|r$!#:}$;!$O}$gQ!#\L+!#;13!~u%!~B7p+01bO2S;<!t}&b!#H`-!}W$!|:%!zs=!#7cRbQ;4!#6g%!yY+!xk3!s$C!#5?/s!#5?+t!#=GG!$JI1k!#3@1;!+fQ$Q;=!#5<C!sU$>!yN%;>Q:~O!#=Q6!'`_%:}!#4s6!+~f;qO3S;?!#4s+DO2S;@!#=W<C!#4pB!+~l$;A!#4p2!+~o%;B!#4p?D!#HJYHp!#4rg!#HV,!#7&-;B!#4X?D!#=/MDO3S;!&182;!&18':!&nr5Q2`Q5hQ:e!y81@!un$!#4[0H!#4[>H!#4[0HO1Q;@O!#4[=H!#4[0H!#4[;!+|<$!s0$!#4['D!sK3F!sK+!,5H$S;EO2S;!$06$3Q7WQ;9O!#4[3!+|M$!s0$!#4[-dQ!#4a'!#j5$!#wi$!#4[%GQ13Q!$2w$!#Vj%!#4g3!#Va$!~9%t!~9,u!~9G!#x8'!#53'dO2S;!%H0&!+#1D!}'$!$[h%;I!wL2!sX';!']t%;?!~/7!+z{;r!#HZ-EO!#HZ=D!~%CC!tD%!}~1!+z~%;J!}~@E!#H]td!~Y:Ip!~^k!#Hi1!#4r-;J!~`@E!~`NEO3S;K!~`3KO!~`'>O2!s$S!#_%%v!{g$Q2`!{>&v!{>,w!#HjC;!|[$9!#[r=sO3S;!+UK$Q;M!{KD!sU$!'Zu%;N!zR,!~Y$!#dM$;P!{[3!{10!sh$!+>p%;Q!{l7I!{l;tO3S;R!tC,GO2S;S!#Hj-T!{u3F!{uC!|[$S;U!{x3J!{x&V!{x@!,[{,S;W!{{;!{H8K!t4$p!{RlOKS;X!#Hv=!+{R1;V!{b@!uO$S;Y!{eJGO3S;!&,#2;!&,#':J!w+%[!{F0!y90@!v,$!#;?0J!#;?>J!#;?0JO1Q!z?%!sR-!#;?/J!#;?0J!#;?;!%Ue$!s0$!#;?'\!sK3H!sK+!,+k$S;]O2S;!%C#&7oQ;EO!#;?3!s9$4!s0$!#;?-qQ!#;E'!#k7$!#~i$!#;?%_!sD$>Q!#]E+!#;K3!#]?$!~L7p+01f!tz+!+/b+3Q!}^%!|A%!zz=!#7wRfQ;X!#Hq&!yT'!xf1!s$E!u?'!,2A1k!~i3!%9/%;!#^fD!sU$a!xm%;aQ;SO!#=26!+6R$Q;R!#4D6!+yt;uO3S;b!#4D+HO2S;c!#=8<G!#4AB!z1&d!#4A2!+z1%;e!#4A?H!#H;YLp!#4Cs!#HG-!#6_,;e!#4%?H!#<eMHO3S;!&sr2;!&sr':d!yq42`!#tR+!yn6!x;$!&/f$Q;!,$rD!sU$!%fi$Q;hQ;c!x%%i!yq4!&&%%;b!yq7K!yq;vO3S;!#pL,IO2S;!#pL,S;l!yt3H!ytCG!tq%m!yt3L!yt&n!yt@I!#;7-o!ywPMp!y|wOKS;p!y},!|C-;n!y}@!u@$S;q!z$JIO3S;!$Ya2;!$Ya':!,Tf$;s!z%-!yL0@!ut$!#:~0L!#:~>L!#:~0LO1!yu&!sR-!#:~/L!#:~0L!#:~;!%^T$!s0$!#:~'t!sK3J!sK+!,5-%;uO2S;!,Xf&7}Q;]O!#:~3!'>h$!s0$!#:~,!#]R$!#qQ-!$#U'!#;%%w!sG$JQ!#]I+!#;53!#]C$!#G&$x!#G&+y!#OBG!~P0p+01h!uU+!#{f-!}o%!|c%!{D=!#;YRhQ;p!#;Y&!z,'!y?/!s$G!#4c?vO3S;!#j~%;!#j~D!sU$!#j~%;yQ;!#s;7;!#s;%;!#s;7!,&g;wO3S;z!#4`+JO2S;{!#;S<I!#4]B!'+\$;|!#4]2!,&p%;}!#4]?J!#;SYNp!#4_y!#;Y-!#7%,;}!#4Z?J!#;YMJO3S;~!#4W2~O!#4W&q!yo22`Q9uQ9v!yF1@p+01N!#4]0N!#4]>N!#4]0NO1Q;{O!#4]=N!#4]0N!#4];M!}a+M!#4]&<0!sK3L!sK+!,6t$S<1O2S<!ss'8HQ;uO!#4]3!#ZL$!s0$!#4]-FQ!#4c'!#k7$!t$%!,$$&S<!s>$!$5_$!#]K%!#4i3!#]E$!#4]$z!#4]+{!#4]G!&Y]3j!uU+!'pcDwO3S<4!vz%<4!wL2!~=+!$k;$Q;z!~=7!,#y;x!#\v-KO!#\v=J!~7C!'F6%!~41!,#|%<5!~4@K!#\vtj!~g:!zZ%p!~lx!#]02!#5:,<5!~n@K!~nNKO3S<!#vA2<!#vA':oO2!s$SQ9uQ9!'g+/!#:-0yO3S<!'Uj%<!'Uj&S<8!zr=!sX$9!zr&9!yy,LO2S<:!se%;!{&3!zX0!sh$!,dK$Q<<!{;7O!{;;zO3S<=!tC,MO2S<>!#H4,<?!{D3L!{DC!|&$S<@!{G3P!{G&A!{G@M!#H4,<B!{J;!zo8Q!t4$p!zy~OKS<C!#\W=!,$y1<A!{1@!ua$S<D!{4JMO3S<!+DH2<!+DH';!'$U$<F!zi+!yG0@p+01P!#:t0P!#:t>P!#:t0PO1Q<:O!#:t=P!#:t0P!#:t;!+~g$!s0$!#:t'G!sK3N!sK+!,1Y%<HO2S<!++:&8UQ<1O!#:t3!&uF$!s0$!#:t-^Q!#:z'!#qP$!t$%!+NP&S<!#:b$oQ!#]$+!#;$3!#\z$!#:t$|!#:t+}!#:tF:!'AV/p+01l!uU+!%,Z-!~G%!}&%!{c=!#8/RlQ<C!#6m%!z'+!y=,!s$IQ!#4q>zO3S<!&ya%<KQ<>O!#<e5<!#~^%<=!#4P6!,$N;{O3S<L!#4P+NO2S<M!#<k<M!#4MB!,$T$<N!#4M2!,$W%<O!#4M?N!#G|YRp!#4O~!#4O%!#H0,!#6}-<O!#45?N!#<@MNO3S<!&zZ2<!&zZ';!yl0Q!,>4+k!x@3QO2S<R!x~$!#oo$!yt1@p+01R!#4\0R!#4\>R!#4\0RO1Q<!&zt;!sW1!s5'!#4\9Q!}`+!-D{&S<S!sK3P!sK+!,54$S<TO2S<!%<`&8pQ<HO!#4\3!+~v$!s0$!#4\-vQ!#4b'!#jm$!t$%!+~u&S<V!sG$!}G$!#V^%!#4h3;!']?,~!{N0!+~eG!$#p'!#4_'n!uX+n!#HUC!xP$!-pa%<W!wO2!~n+!&{1%<L!~n7!+~[;|!#HU-OO!#HU=N!~hC!te&!~e1!+~^%<X!~e@O!#HUtn!#3@9!#3E~!#3E-!#Ha1!#5w-<X!#3G?O!#3GMOO3S<Y!#3G2YO!#3G&!'7/QO2O2Q!#3N$!#3j/!y<$!,pK&!zb8}O3S<!'dn%<Z!yi,PO2S<!'dq$<!'dq@!sh$!%C@%<]!{'7S!{';~O3S<^!tC,QO!{--S<_!{13P!{1C!$#e$<`!{43T!{4&a!{4@Q!#HB-!%PsLp+0!#4v$Tp!zf~!zf/OKS<c!#HN=!#7g%!zv+a!zv@!um$S<d!zyJQO3S<!%Qf2<!%Qf';!'iF$<!%L?%!yN1@p+01T!#:n0T!#:n>T!#:n0TO1Q<!'ee;!sW1!s5'!#:n9!$qp$!s0$!#:n'g!sK3R!sK+!,04%<hO2S<!#e_&8~Q<!&{P1p!#IO&4!s0$!#:n,<!#:t,!#j]$!t$%!+Me&S<j!sG$DQ!#\o+!#:z3!#\f$!{w+A!{L0B!#:qG!-K;-5p+020!u['20!#HR-!~T$!}:%<!%RZj20Q<!%RZ&!z/+<!%RZR!#4?4<!'d7%<^!#4-6!,#1:p+!$d-$<k!#41+RO2S<l!#<<<Q!#41B!,#:$<!#v[3!,#=%<!#v[@R!#G~YVp!#43~!#435!#H2-!#6m,<!#vp@R!#;iMRO3S<o!#3n2oO!#3n&v!y$-!#H0+o!xM6pO2S<qQ14Q<pQ<lO2S<!+PG2p+01V!#4F0V!#4F>V!#4F0VO1!t#$O!#4F;V!#4F0V!#4F;U!}D'1U!#4F's!sK3TO2S<t!sN&!,4,$S<uO2S<!#3e&9GQ<!%R/1p!#I<&4!s0$!#4I-IQ!#4O'!#jI$!t$%!+}t&S<wQ13Q!$4q$!#VD%!#4U3!#V;$!|7+C!{d0!+}nG:!,p>/p+0!/&%$6!s0$!#H<0<qQ<r!uU,!~f+!&k&$Q<k!~f7U!~f>A!#Gv-SO2S<x!~c=R!~cCQ!tJ%!~`1!+}L%<y!~`@S!#Gys22!#3;9Wp!#3@~!#3@8!#H,2!#5~,<y!#3B?S!#3BMSO3S<z!#3B2zO!#3B&tO2!s$SQ!#3H$!#3g2AO3Q<x!#H0+!#3,'!yv2BO3S<!-Yf%<{!z\7W!z\>C!z\/UO!#GL/|!z\3T!z\C!&V,$<}!z_3X!z_&~!z_@U!#GL,=!#:DPY!t4$p!z9~!z95OKS=1!#GR=!+}a1<~!zC@!us$S=2!zFJUO3S=!'ms2=!'ms'<!,@w$=!+N\2!#:0&X!#:00X!#:0>X!#:00!sR$!yH'TO2S=5O!#:==X!#:=0X!#:=;WO2S=6!#8n%!+|r%=7O2S=!$hT3!,WY$!s0$!sN&9O2S=!#|C&9SQ<!#}#5!+?~$!s0$!#:@-UQ!#:F'!#im$!t$%!+LX&S=;Q13Q!$43$!#\$%!#:L3<!'-I+p!$Gf$!{c-F!#:@F!#~P'!#:@'4!u['2!&ERCp!~e&=<!w1%=<Q!w[,!}}%=!#8Bk4Q=1!#6h%!zl+!y~%!s$MQ!#3b4U!#3bB!+}@$==!#3b2!+}C%=>!#3b?V!#F}YZp!#3d~!#3d8!#G$-!#6I,=>!#3G?V!#:dMVO3S=!+\42=!+\4'<!+eT'!#Z}0!#921DO3S=!/>C%=!+$e&S=A!xF0Y!#9s=E!#9s-WO!#9s'S=!'lf/!#4S%Z!#4b0Z!#4b>Z!#4b0Z!#4b-VO2S=CO!#4b=Z!#4b0Z!#4b;YO2S=D!#38%!+sA%=EO2S=F!sQ3XO2S=!&FD&!,#r$S=HO2S=!#4%&9kQ=!$h^5U!#4e'!+|h-!#V$$!#iv-!t$%!+|k&S=J!sG$!xz$!#Uw%!#4q3<!%S:+p!$AM$!|f-!+|^G;!u^-!#4e$6!#4e'6!#4eF!yZ$!#u0%=KQ!w^0=AQ=B!s4&!yh-V!#30B!%E5%!#3,0!+{_%=L!#3,?W!#GJt6!#3`9[p!#3e~!#3e8!#GJ1!#6K-=L!#3d?W!#3dMWO3S=!-eA2=!-eA'<!'-nA!s$7Q!#3\1Z!#3\=FO3S=!$f},!}0$O!#3b&Q2`!sp0X!ydCWO!|]$P!yg3\!yg&Q!yg@Y!#FR-R!yj;!y78]!t4$p!yA~!yA5OKS=S!#FR=!+z~1=Q!yK@!us$S=T!yNJYO3S=!+Vx2=!+Vx'<!#J|$=V!#3Y2@p+01\!#8l0\!#8l>\!#8l0\O1Q=!$eu?\!#8_0\!#8_;[O2S=!$-|&!+ns%=!z?$Y!sQ3ZO2S=Z!sQ&!,'i%=!sf$!#bc&9yQ=!#zs5!#xF$!s0$!#8_-vQ!#8e'!#gg$!t$%!+JZ&S=]!sG$GQ!#Z5+!#8k3<!#zs+p!$EO$!{W-J!#8_G^!t}-5p+02!&cZ$!s0$!#8_F!}t$!'nZ%=^!w^2!s['=!$4'$Q=N!#RN6[!~{>G!#?Y-!v[$!#Z%-!}X=!#8DR8Q=S!#GL&!{f'=VO2!s$OQ!#37Q^p!#3<~!#3<8!#F&,!#5y4!+}A$!#3%?Z!#9NMZO3S=!/<~2=!/<~'<!%Ox%!#f2,!xk2HO3S=`O2S=a!yT$!$kb$S=!+?j1@p+01^!#3V0^!#3V>^!#3V0^!#ED-!~E$!$^Z?^!#3c0^!#3c;]O2S=d!~6&!+mv%=eO2S=f!sQ3\!}''1!+|J%=gO2S=!,E<&:BQ=[O!#3`3!&O#$!s0$!#3`,!#S^$!#f~-!t$%!+y<&S=!#Eb$SQ!#Eh'!#3l4=!$^`+p!$>;$!y>-!+y/G;!$U\/p+0!/fY$6!s0$!#3`F!xl$!'DU$Q=jQ!w[13Q=aQ=bO!#3P0]!#3P=IO3S=!#r>,[O!$/Q=Z!#?LB!w4&!|N1!+xy%=l!#?I?[!#F2t:!#3h9_p!#3m~!#3m8!#F21!vY5X!vY1=l!#3w?[!#3wM[O3S=m!#3w2mO!#3w&!%QJV!#4%%k!$/d+!#8,Jap+01`p!wM~!wM5OKS=n!wB>!+vT3p!%Zy$!zu$o!wO@]!#DK$p!#GC&q!wUD]O3S=!$oM2=!$oM'<sO2O2S=!-w|/!#7e%`!#7t0`!#7t>`!#7t0`!#7t-\O2S=!'22;!sd1!s5'!#7t9!'FJ$!s0$!tZ4!sH%^O2S=u!sK&!,#U$S=vO2S=!$_j&:NQ=!/101p!{J%!#7n%[!#7n-IQ!#7t'!#dT$!t$%!+FS&S=xQ13Q!$-&$<!#7z9=!#w20M!xg0N!#7nF<!w:0p+02<!v$'2<!#7nFJO3S=!$m9%=yQ=!'2M7!#7T2!s[$!$b6%=!$b67_!#8:=K!#Dd-!/Ye;p!#<]$!#87@!+tG1=o!#8&?]!#8&t<Q=n!#Ep&!}3&Q=!$rPR!}dF^O3S=!,Hp2=!,Hp'=!$WQ$2`!slA_O3S=|O3S=}!so1!&Js'=8O2S=!,|g1!~D$b!~S1b!~S?b!~S1b!~S/^O2S>!-'p;!sd1!s5'!~S:a!{Q'1a!~S:`O2S>1!sK&!+wB%>2O2S>!{G':gQ=!&C&1!yA&!~S&]!~S/\Q!~Y+!#bB$!t$%!+t;$S>4O2S>5Q13Q!$+:$!#PU%!~b4!#PL$!{M+O!~V0!+t1G<!-N%/p+02>!v''2>!~VGLO3S>6!w-%>6Q!wX1!~V;!s[$!$fm%>7!~V7a!~V>M!~V/_O!~V>^!~VC!'QY%!#;p0!+tD%>8!~c@_!~cu>!#?J9c!td$p!#?T~!#?T3!#CgC\!vY1>8!#?>?!vL2=}Q=~O2!s$QQ!#3t1!#4H6`O!#|\'=I!#4x%!sV?aO3S>9!sY&S>:Q!#m:-!#4b'd!#4b0d!#4b>d!#4b0d!#4b-`O2S>;O!#4b=d!#4b0d!#4b;!+bx$!s0$!#4b9b!sH+!+w=%><!sK+:sQ>!tT1U!wl&!#4\%_!#4\-hQ!#4b'!#^?$!s}%!+>^-!#~M$!#QK%!#4b3!#QB$!}M+Q!|}0R!#4VG!&q<22!&2b'2@!#4VFNO3S>!087%>=Q!wL1!#4V:!s[$!#5g$Q>>!#4V6c!#4V=O!#4V-aO!#4V=`!#4VB!+l61!vW%d!#4V%?!#4V?a!#4Vt@!#4V9!z5$dp!#4`~!#4`3!#4VC^!vY1>?!#4V?a!#Q?9>9!zF%>:Q=FO2!s$S!s^$\Q2`Q=WQ=X!z31@p+01f!#3i0f!#3i>f!#3i0f!#3i-bO2S>!%ee?f!#3i0f!#3i;e!|p'1e!#3i9d!sH+!+pO$S>!/bu+;<Q!#3w,!#3i'!%M%$!s0$!#3i-wQ!#3o'!#^H$!s}%!+m'-!#7@$!#MF%!#3u3=!&HH+p!$2k$!|8-!+lsG<!%=I22!&1g'2B!#3iFPO3S>!/u~$Q>BQ>!%ee7!#3'2!s[$!&[m%>C!#3i6e!#3i=Q!#3i-cO!#3i=b!#3iB!'dX%!#3i0!+m-%>D!#3i?c!#3itB!#3i9g!td$p!#3s~!#3s3!#3iC`!vY1>D!#3i?c!#^&McO3S>!%$K2>!%$K'=YO2!s$SQ=WQ=gg00mnS>F!zW-@p+01hO1O2S>G!#48+h!#48%S>HO!#4;6!sX&I!#4>+h!#4>-dO2S>JO2S>KO2S>!$p/-!#4D/!sm&M!#4G+h!#4G%S>!s'$!'E3/p+01gO2S>P!#3/%!+\$%>QO2S>R!sQ3fO2S>!#YP&!+p=%>TO2S>!#?=&;HQ>AO2S>V!to-U!wu&S>W!#4b%cQ1YO2S>XO2S>YQ13Q!#Og$!#[B-!t4%!+8S$S>ZO2S>[!sJ$!sV$!#Oa%!#4z3!#OU$!}e+U!}=0V!#4nBS>!$2Y$!#kT3DO2S>]!#4t%!+p<$S>!tg$!-GO/!#4z3RO3S>`O2S>aQ14Q>`Q!x3%bO2S>!0-4'!#5':!sd$!xh$eQ16Q>!%ty$S>!wN$g!#4F/g!#54%S>h!#576S!#57-!+YY$>!+^_%S>jO2S>!&Kt$!sx-d!#5@%S>l!}h<!+f+1!w+%h!#5C%!&He@eO2O3S>n!tS'!%Nsj2D!#5I9!tj%p!#5S~!#5S3!#5I&S>p!vb<!+tm1>!&JC@!vU&!%QD%S>!$_8$!#5R>eO3S>sO3S>!%V%$!#5U's!#5U%S>uQ=!yi$vO2S>wO2S>xO2S>yO2S>zO2S>{O2S>|O2S>}O2S>~O2S?0O2S?1O2S?2O2S?3O2S?4O2S?5O2S?6O2S?7O2S?8O2S?9O2S?:O2S?;O2S?<O2S?=O2Q>FQ>GQ>Hp!#k`'O4!s;$LQ?=!s/$IQ>Kp!#}$+!sD%OQ?<!s/$MQ>Np!$DJ+!sD%RQ?;!s/$PQ>Qp!$dg%!sA%UQ?:!s/$SQ>Tf{fz!s>&VQ?9Q>F!#4n$fwfv!s>&YQ?8!s/$WQ>Xfsfr!s>&3Q?7!s/$1Q>2fofn!s>%=wQ?6!s/$uQ=vfkfj!sV&[Q?5Q>FQ:NQ>Zfgff!sV&YQ?!s/%WQ=Xfcfb!s>&\Q?3!s/$ZQ=[f_f^!s>&FQ?!vS$=DQ=Ef[fZ!s>&IQ?1!s/$GQ=HfWfV!s>&8Q?0!s/$6Q=7fSfR!t^&5Q>~Q>FQ9kQ>4fOfN!s>&\Q>}fMQ>FQ<vQ>|!s/$tQ<ufIfH!sI&_Q>{!s/$]Q>!|'$!#X<$!sD&cQ>z!s/$aQ>bfAf@!s>&kQ>y!s/$gQ>j!s/$eQ>ff9f8O4Q>hf=f0O1Q>if0i223H50pB2122i233H48pB0123!sq&oQ>xQ>lf<!sY%nf!sR&!sK%!sI$rQ>wQ>pf8!sI%q!sI6tQ>vf!wZ$!{e$f!w5%dQ=ef1f0O4!s$Ui243H49!t2$4i253H47!s3$5f0O5!tI%i263H46!s3$6!s=+5i273H44!s3$7!s=+6i283H40!s3$8f2O5i293H4!sD%9i2:3H4!uJ%:f3!s[&7i2;3H33!s3$;!s[%<3H4!s7%<!sr&1!sT&:!sM/=3H41!s7$=i2>3H3!w>%>!sT+8!sT/?3H3!uc%?i2@3H3!uL%@!sT+>!sT/A3H3!v+%Ai2B3H3!sJ%B!sT+@!sT&!us'Bi2C2H!ur%C!sj%D3H3!vB%Di2E3H3!t{%E!sj+;!sT/F3H3!v;%Fi2G3H2!t{%G!sT+E!sT/H3H3!t;%Hi2I3H2!t{%I!sT+G!sT/J3H!v'&Ji2K3H2!sJ%K!sT+I!sT/L3H2!v;%Li2M3H2!wR%M!sT+K!sT/N3H2!u\%Ni2O3H2!u\%O!sT+M!sT/P3H!{=&Pi2Q3H1!u\%Q!sT+O!sT/R3H2!u\%Ri2S3H1!u\%S!sT+Q!sT/T3H1!u\%Ti2U3H1!sJ%U!sT+S!sT/V3H1!u\%Vi2W3H1!u\%W!sT+U!sT/X3H1!u\%Xi2Y3H1!u\%Y!sT+W!sT/Z3H1!u\%Zi2[2H!u[%[!sS+Y!sS/\3H1!u[%\i2]2H!uZ%]!sS+[!sS/^2H!uY%^i2_2H!sH%_!sR+]!sR/`2H!uW%`i2a2H!u$%a!sR+_!sR&4O5i2b2H!uU%bi2c2H!v&%cf3O5i2d2H!uC%d!s+$1fc!sh&a!sh&0O5Q1!0>c61QfFO!0X1%fE!s0%!0>k-1Qf?!sF+=!sF&!#B8$Qf:!s@+9!s0+8!s0+7!s0+6!s^&u!s+$!#G1$Qf3!s<%!0>o:3=!s+$!/2w$6Q1Qf<O!0OOU!&AK2!0a~5Q3;O4S?>O1S?!&<B%??!#['8Q!sL%!-s/%?!%E'$!0V&7!sz%AO2S?!-m&;!st&!&@Q$Q?C!#[5-!0a47!s{%D!vw'!0a463;!0[73?!-j9%?A!uK5!0a47!t5%!&,w$Q?!&,u-!0a48!tB-!0a47!tb6!0a45!tD%!-3V%?!/C[-!0a48!tD1`!sFBa!sFBb!sFBc!uLHd!uL:!&G#$Q?G!uL/!#I5$g!sY8!#Ln'!sZ$!#^bD!0a48!tq7!%>U,!0_/6!t~%HO3S?!+cR%?!+cRCQ!sV%!+cS%?JQ?!-qY7!#PQ-!sY&!+YL%?!+YL3Q?D!#_D9!0u<ddQ3LO5O5S?L!0`~@?LO4S?MO!#`L9!|_$!#`J<!0`~6!t@$!#R@1!~G7?LO!0`~%?!+e@<Q?M!#]H03<!tW:{!tWF?!+dj<!t74!#P,;!0`i6!zC$3S?!+e%2?!+e%'!0`i8!z{%O2!s$Se!#;J$i2e6g_strm!s6$ei2f5g_msg!s5$fi2g5g_err!s5$gi2h6g_seek!s6$hi2i6g_skip!s6$ii2j7g_reset!s7$ji2k:!t,$ategy!s:$ki2l7g_level!s7$li2m6g_pas!s[%mi2n5g_eof!s5$ni2o7g_star!sF%oi2p7g_again!s7$pi2q5g_how!s5$qi2r6g_jun!tt%ri2s8g_direc!sh%si2t5g_ou!s5%ti2u4g_!st&ui2v6g_wan!sD%vi2w6g_siz!vQ%wi2x!t}$th!s6$xi2y4g_f!#?;$yi2z6g_mod!sT%zi2{3g_x!s3${i2|!v^$l!uQ%|!0kBPf0OHi2}1gn3000112}0101H112|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12ef1O1Q!1LO4!#3>Q2f3!#Ys$ei2~2H!wJ%~!s+$1i301!s7$!#Ij%}o").
Qed.

(** [in]'s bytes replaced, as many. *)
Lemma zr_ok_inb : forall (g : G) l, gz_ok g -> zlen l = zlen (b_data (g_in g)) -> gz_ok (set_inb l g).
Proof using. ltac2:(KReplay.run1z (kr_t_UGzZero ()) [] "#19Tp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2g0000S10p,3ptrp,2DSp,2ISO3g00`jS11g001>S12O!s0$\S13!sR3f1O4g00OYS14Q12g00YjS15Q12f1O2Q!s0$g00[6S16!sb%g00\DS17!sp42O4O2O2O3Q!ta5g002nS18Q18g003IS19g003eS1:g006dS1;g0082S1<!s~40O4S1=O1S1>O2g004CS1?Q1>g004_S1@g005<S1Ag005ZS1Bg006?S1CO1O1S1DQ!s@$9=S1EQ!s%,!sD$!sH%FO1O2S1GO2O2Q!tq$Q19Q!tg$9bS1HQ!tK%IO2!s>$Ig00;0S1JQ1Dg00;MS1K!u&9LO2S1M!s}0g00<[S1Ng00=8S1O!w_$>LS1P!t4&Q!t4&QQ1O!s`&g00?YS1Rg00@lS1S!t;9TO1!t1$Rg00B:S1U!sM7!sJ&!uW&Q1LO2Q1?Q1LQ!uu4AQ1B!s%'!vK&S1VO1S1Wg00CFS1X!tW9Y!u8&Y!sj1!s%5EQ1FO1S1Z!wQ'!s$/S1[!t_+Rg00DTS1\!uI>Rg00EdS1]!umEg00G1S1^!u59_!v1&_Q1@Q!yT$Q!tp$2S1`!t`0H@S1a!t`BIMS1b!sJBJ[S1c!sJBKjS1d!sJBM<S1e!utHNKS1f!ut9g!ut&gQ!ud-!~w&P3S1h!s]7g00QAS1i!sM%QaS1j!sh$:O2!y|$A!yX$n010!s#$20000O3!u/+R>S1k!u/HSKS1l!sJ,g00TXS1m!uA9nO3S1o!uF&o!x<-!z<%V!y|%pO1S1qO2S1r!~^6UfS1s!t#,Q!s{%t!{H&tQ!~<1!s^,W4S1u!s^4v!t[&vQ!t;%g00XBS1w!w$%Q1Tg00X[S1xO3O1!sr$!sj0!u^51O4O3Q1J!uP$K!sE7S1yO2O2pB1000!tx&!t>+LQ1:!t9%!s6%5!s+$!#85%Q!#8051!#80$S1z!tC$i!sV$jQ!#4A51O4Q1xO2S1{!xn'Q1D!xq1Q!tj$3!tj%!#5>$]PS1|!x=7!tq8g00^_S1}!tv;!ts-{!xk'!zG4!tT6_lS1~!s]$!vO%?Q1:f!v\$?f0!#5+0p!#4`'2O2i201cpB0120S20g00`MS21!vm'1Q!#<v%aJS22!{V83S23!|#&?!ub&23O2Q1qO2!|:%bXS24!|:9O2!s$S!vs/f4O2Q1z!tL&!#8o';Q!#=#4g00nIS25!tU45f2O5S26O4S27O1S28!{W%28!#9U4:Q1HQ!sL%9!|]%29!{0<Q!sz%:O2S2;!so2NQ1OO1Q1P!st&<!st&<!#</+Q1R!zb6!s{&=!#6A&Q!#;y4!sI$!#;z12:!uK&:!uK5WQ!#;[4!t5&>!te&>Q!#:w-Q!#:r4!tB/RQ!#:n4!tb7!#:j4!tD&?!tz&?!#7u-RQ!#:V4!tD2b!sFBc!sFBd!sFBe!uLHf!uL:@!uL&@!#:C2Q!#:>4!sY$!#4Y+2@!#:5HQ!#:04!tq8!#:+,!#7G5!t~&AO3S2B!u'&BQ!#9`4Q!#9[/!sV%C!yG&CQ!{Y1!sY+u!sY4D!t1&D!t1+!#89&2=Q!#9LKQ!~866f3O5S2E!#9f?Q2EO4S2FO!#9g:2:!#9gQ!sx$O!#7p0!#9e6!sN$!#9f$2G!#9f<!ti$!#88+Q!#9a4!yD&!tl8}!tlF2G!#9^<!tL4~!sX$0Q!#8q2Q!#8l4!z:%3S2H!#8m2HO!#8m'Q!#8h4!zr&O2!s$Si212HlpB1121i221H!s1$2f!#PN%g00gU!#;h$g00hb!u71O2S2I!sD+iBS2J!sG%O1Q!s1-!#<O%!s%Bg00jQQ2IO1g00k3!uR,!|Q3!#:I9lCS2!#AQ4GfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OKS2LO4S2MO1S2N!|v&N!#:u:!sL$O!}w&O!|?>!sz$PO2S2QO!#:u;!st$R!st&R!#:uD!s{$S!#:u?L!#:u4P!uK&P!#:uJ!t5$T!te&T!#:uDL!#:uAL!#:uG!tD$U!tz&U!#:uDL!#:uAL!#:uAL!#:uAL!#:uAL!#:uG!uL$V!uL&V!#:uGL!#:u/V!#:u]L!#:uT!t~$WO3S2X!u'&X!#:uD!sV$!#Ut%2YQ!{Y1!#:u8!sY$Z!t1&Z!#:u4S!#:uN!~d5H!~fQOKS2[!#;IA[O4S2\O!#;I;P!#;IS[!#N3%2]!#;LC[!#;L'^!#;L=\!#;LDL!#;LN[!#;L3^!#;L=\!#;L^L!#;L$_!#;L2_O!#;L@LO!#M7dcO2Q2]O3g00oX!v95fBO!wl$`!s;$!#:7/fIO1!{&%!s2%!#9,8!sL'9!s2&!y{%fEO2S2a!t&%b!sY-!#8o'!s^-!s2$!#8o%S2c!sT1GO1S2dfH!tX$fH!tS$S2eO2S2f!sP,2dfG!sH%G!tu&S2g!tx/!t_%hQ1?fE!sj&iO2S2j!sK-WfD!t`$fD!#8e%S2k!t10A!t1%A!t1+l!sE0!#K}$f?!sE+m!tP0=!sE%=!#5~%S2n!sd0<!sE%<!sd+o!sE0;!sE%;!sE+p!sE0!#OE$f!#OD&S2q!sE09!sE%9!sE+r!sE0!#RP$f!#RO&S2s!u007!sE%7!u0+t!sB$4Q12f6!~:+f7!#7tBS2u!tE05!s~%5!tE+v!tE/!#7v/f3O3S2w!sW$Q2w!#6R%S2x!sX1s!sX3y!yz%2yQ!zL'z!sX'!s[+u!s[3{!t5&{!#7a2fH!#7`9f!~?$|!{c&FO2S2}!#6J+S2~!t=$!sl'E!#6L%S30!s8&1!#5{-fI!#5e$31!#5e;!t1$3!#5gC!#M%4e!#9G6JfI!#9KNOKS33O5S34!#6n9fC!w1$35!uL,31!#6[;fFO2O3S36!#6]EfFO3S37!#6G13!z_$qO2!yq,>!yq%>!yq'38!s,%9O2!s$Oi231zpB0123g00mQS3:!yO-;fH!#5y,H!#5y'S3;!yx1H!sO'9!s2&!y?&DO2S3<!sY%=!sY-!#5|+!s^,!s2$!#5|&3>Q18Q!#59-2dfF!uj%F!#56$3?O2S3@!tW/!t>%AQ1?fD!sK&BO2S3C!sK-Wf!#Tq$fC!#5[&3D!t40!#Wm$f@!ub+EQ18Q3!|b0!#4{,!#38$3F!t~$p!s+$q!s+$r!s+$s!t&0!#3o+!t&&G!s|06!sE%6!s|+H!sB$!|P$5!|M,6!#46C3I!tE04!s~%4!tE+J!tE/!#460!zi$K!xc%3K!#46&3L!sX1s!sX3M!x4%3MQ!x^'N!sX'!#467!s[$O!t5&O!#463G!#46,2{Q2a!#3s,3P!sz$!sQ'D!#3s'Q!}c&!}N/1j!#5&$2S3R!#3t<EO2S3S!#3t&S3T!t0$!#3w5!#3b4!#3`Of2OKS3U!#3]'2`!#3H,R!#3H<E!#3H$V!#3HFEO3S3WO3S3X!sO$!#3K'WO!#3K$S3Y!y1,!#=K+!y1&Z!s,%!|%$!s$KQ18Q!~q%!~D%!}t/!}X%!}9%!|x%!|_/!|FA!|,%!{l%!{9%!zx%!zL%!yx%!x|%!wx=!#8q4dQ3UO5S3\O4S3]Q!vt'S3^Q!umQO2!ul&!#D0$!#C`$!#C<$!ur%!#B\$!#BC$!#B&$!#Ai$!#AP$!#A7$!ur;!#?j$!#?7$!#>v$!#>J$!#=v$!#<_$!#<M&!#:=2DO!x2$_Q!#<0C33O4Q!#:8'!#94PQ3:!~8';fJO1O2S3`!#8z%J!#8z%S3a!tH$8Q3`Q3aO!#H+3J!#9-,JO1Q2}O!#HR0!#8y+!sQ,!s2$!#Yh-!{4'I!{4%I!tJ&bO2S3!w\-!tG'!#?D$dQ3?!t90WfE!t/$fE!#Y,-!t&'!#gP$fB!|8+eQ!{3+!t#+!#=,+!#7h%!tF$3ZQ!x^>!sc+!#E|+!#Vg0f7!#4{+8!#VPG!u&'!#9G+GO!#LI3l!#Ce13!$#L%3g!#V3B!sU%h!wT%3h!w{2!sX'2|!sv%2|!#8,3I!#E=:5!#Tt&f!u#$!#T[6fF!#TZ>fEO!#RS/1jfJ!#8N%i!#8N<GO!#EAUf!#8]6K!#ECPOKO5!#8\'3_!#8\,i!#8\<G!#TZIfGO3S3j!#D{2jO!#D{%2mO2!s$SQ!~A+K!~A&Q!#Da/HfL!~0-L!#D8'HO2S3kO!{z$!#Pd,!~=-!s^,!s2$!#D8'm!{80!#@$$fK!}<+!#Ps0J!sE%J!~_&oO2S3!#PW,1:!tW%qQ2eO2S3!}6/W!#Sh$9fG!#DG'!#CC0DO2Q!#D~$tQ18Q!~^%!s~+!#De+!~X&!#7`$!u4$!#;2%!~d4!sc+!#R<+!sc&!#P7$!{U$9!{0,:!#D#DwQ1!#EL0!~H36O3S3x!}P%3x!#Cf'y!sX1s!sX3z!~K&zQ!x4'{!sX'!s[+u!s[3!~_&3!~_5K!~_;7O3S3}!yK&IO2S3~!#D%,4!{W%!#Qd,!~h>!y7%4!#Q10L!~k%42!~k=I!|m,S4!|J%!#D8GMfL!~]OOKS4!#Po;FO!#4t/42!~l=!t}$S45!~oGIO3S46!~o246!~o+l!vQ%7O2!s$K!xp1;!}|'?!s2&!#9o,!~U%!~,%!}l%!}P%!};%!|z%!|h/!|OG!|6%!{[/!{/%!z[%!yD%!x1=!#7y4hQ44O5O4Q!vm+!v&OO2O2Q!#549M!#54,M!#@K8!$C<$f!$C;$S48O2S49Q!vL+!w+'!{|$4:Q3b!wD0W!#ay$9fH!#@K6EO2Q2iO2S4;!s>0C!tB%C!#6M&4<!t90!#aG+!#?x'!#A#$!w];!s`+!#`]+!#@Z1:!}B,;!#@ZF!#AZ0!#4z07O3S4!#L0$Q4=!#@DC!sU$!$1h%4>Q3~O!#@D53}!sv%3}!#4c3L!#4c:8O3S4?!#4c%JO2S4@!#@J9I!#4`?H!wJ%A!#4`/M!#4`%B!#4`<J!#@MD!#4]4N!#4_POK!#4Z'!#6Q-4B!#4H<J!#@6JJO3S4C!#4E2!zZ$qO2Q3eO2!s$O!#K_,HfNO1O2S4D!s8$!s5$Q4@O2S4!#I//Q1;!sP%!#4i%NO!#l}14DQ4E!ys0!~:,N!~:-N!~:9M!{u%M!~:&FO2S4G!s~$9!tU/!yS%HQ3o!t90W!#LG$9fI!~:-!#S_%t!sf0!#Kk+!#?/$4IQ1!#Q2&!}p;!#T2$!z^%;!z6,<!}TH!#kM,!}T3!{|$!#Bo$Q4J!}TD!sU$K!vg%4K!wk$O!}T44!$;A%4?!}T4M!}T;9!#Jr'KO2S4L!}Q:J!}Q@I!t;%!}N-N!}N&M!}N=K!#JuVj!}c7O!}eQ!#Ju/!#3V-4M!}e=K!}eKKO3S4N!}e3NO!}e&4<O2!s$SQ!}W+OO1Q4L!#Ju/!|x,P!|x-P!|x+S4O!y;,2df!#b5$fO!#:s'P!sE0!$2F$f!$2E$S4QO2S4R!y|/fLO2S4SQ!#<q$T!sA-W!#KF$9fK!#JB&4UQ1!#V]&!#h['!#hQ'!};&VQ18Q!#<I$!#@j$!}G6!#WG$!zH$=!y{,>!#IhC4WQ!#<l3!}>1:O3S4!$+?%4!$+?&S4Y!sX1s!sX3Z!}A&Z!|K&!v3$!uk&\!sb'!se+u!se3]!t?&]!}_4O!}_;;O3S4^!t=&MO2S4_!#Ir-`!t=$!#<{,!}e>K!tv%a!}h0P!}h&b!}h=M!#Ir-!#}@$!#<;GQfP!}ZOOKS4d!#Ir:JO!#3q/4b!}i=!t}$S4e!}lGMO3S4f!}l3f!}l+;!vQ%gO2!s$I!xn1;!}R'?!s2&!#\a7H!}x-!s2$Q4!#:n'!}{%!}b%!}F%!}1%!|p5!|^M!|'/!{W%!zy%!yb%!xO=!#7<4lQ4d!#J8$!w3'!vHM!s$%Q!#4T1!$=0$f!$=/$S4hO2S4iQ!uy+!vS'!{o%jQ4F!vk0W!#JM$9fL!#>Q-!#cr$!#v4&!$+='!#I3+tQ!vX>!tA+!$'o+!#I31>!|[,?!#>]F!#?G$1!#4E7!~L$k!yI%4k!#>]C!sU$l!yR%4lQ4_O!#>]6^!sv&^!#3|3P!#3|:<O3S4m!#3|%NO2S4n!#>`9M!#3y?LO!|N$o!#3y/Q!#3y%p!#3y<N!#I3VR!#3xP!#I3-!#5j,4p!#3a<N!#>LJNO3S4q!#3^2qO!#I3&@O2!s$M!#I1&!#>1+R!#I6$r!s=$!s5$Q1OO2S4!#]z1;!sP%!#4/%R!#4/;R!#4/,RO1Q4n!sL-4rQ4s!sZ/2dfQ!{s%Q!}^&tO2S4u!sS$i!t&/!yQ%vQ4Q!tB0W!#Iq$9fM!}^/!#lr$!#nR&3dQ!$$e$!#>m%w!t+$!#vN$!}g;!$3/$!zU$?!z,,!$XUG!$$Y0!}K1!{s$!#aT%4x!}KD!sU$!$3I%4y!vj1!sX+4m!sv&m!}K4Q!}K;=!#I&'OO!#lv:N!}E@!$l1%!}B-R!}B&z!}B=O!#I#Vn!}W7!}YR!#I#0!#3J,4z!}Y=O!}YKOO3S4{!}Y3{O!#a,&!#:hQO2O2Q!}H+S!}H&!#I#+2dfS!|C%S!#HQ'|!y%,2dfR!sE%R!|b&}O2S4~!yK/fPO2S50Q4hO2S5!$L5-W!#IU$9fO!#HQ&5!#>}$!#^i$!#jv&3qQ!$AE$!|b%5!#Qd$!$#x,!|n5!#S2$!yr%A!yM,B!#HQC54Q!#<23!|e1>O3S5!$=d$Q55!#HQ&56!sX1s!sX37!|h%57!{r&!v3$!$7O$5!#V6'!se+u!se3!$iI%5:!}-4!$Mw:f?O3S5;!t=&QO2S5<!#HQ,5!$7&$!#<A,!}7>!#NY$5>!}:0T!}:%5?!}:=Q!#HQ,5!#Mh$!#;YGUfT!}+OOKS5A!#HQ:NO!#3C/5?!};=!t}$S5B!}>GQO3S5!#]~25!#]~+c!vQ%DO!}7FO!#7=1;fT!#;F,T!#;F;T!#;F,TO1Q!yf%!sL-!#<i+!sQ,!s2$!#]n,!~,%!}i%!}T%!};5!}%M!|N/!{z%!{D%!z,%!xr=!#714pQ5AO5O4Q!wV+!vkK!s$'!uQ'!#4^,1:!{p%EQ4t!vH0W!#I:$9fP!#=r,!#`e$!#ky'4:Q!$,g$!#Gp'!$2?-!v65!tA+!#k`+!#HR1B!|\,C!#`1G!#nO-!#4F1!~M$!$AM$Q5F!#>,C!sU$!#{l$Q5GQ5<O!#>,55!#li$Q5;!#3}3T!#3}:@O3S5H!#3}%RO2S5I!#>39Q!#3z?PO!|O$J!#3z/U!#3z%K!#3z<R!#HRVV!#3yP!#HR,!#5k-5K!#3b<R!#=wJRO3S5L!#3_2LO!#3_&pO2!s$K!#HP%2dfUO2S5MQ1?fU!#=>$5N!y11;fV!#3y,V!#3y;V!#3y,VO1Q5IO!#3y:!sQ,!s2$!#ji05MQ5NO2S5!#SO0T!tQ$fT!ts&PO2S5Q!tR/!yh%RQ4}!tD0W!#IQ$9fQ!}u/!#Vx$!#<L&4HQ!$+}$!#?,%SQ1!#Sm'!}~:!#WD$!zl%C!zD,D!#HiG!$,&/!}b1!|2$!ub%Q5T!}bD!sU$U!vk%5U!w:2!}b+!$[}$Q5H!}b4U!}b;A!#Hi'SO!#Hi:R!}\@!$gH%!}Y-V!}Y&V!}Y=S!#HiVr!}n7W!}pQ!#Hi/!#3a-5V!}p=S!}pKSO3S5W!}p3!$H9&Q3nO2!s$SQ!}k%V!{v&X!#Hg/VO2Q5XO2S5!#f~/fTO2S5ZQ!|L%[!sA-W!#IB$9fS!#H>'!#_%$!#]B$!#jW&4SQ!$$J$!|7&]Q1!$'m1!|C4!#RF$!yG%E!xz,F!#H>D^Q!#;v3!|:1BO3S5!%C9%5_!#H>'`!sX1s!sX3a!|=&!#Xq$D!v3%b!sb%!$eM'!se+u!se3d!t?&d!|[4W!|[;CO3S5e!t=&UO2S5f!#H>-!#`X$!#<,,!|d>!}D$S5h!|g0X!|g&!$@J=U!#H>-!$fm$!#;EGYfX!|YOOKS5k!#H>:RO!~p05!$@K=!t}$S5l!|kGUO3S5m!|k3m!|k'4!#QR$5!|rH!xj1;fX!#;A,X!#;A;X!#;A,XO1Q!yd%!sL-!#;A+!sQ,!s2$!$#+6!~u$?fW!#S\&5oQ18Q!~$%!}k%!}R5!}@M!|e/!|9%!{[%!zD%!y1=!#6u4tQ5k!#HU$!wm'5!#4vQQ!#4M1!|%$pQ5N!v[0W!#>:$9f!%$6-!#`'%!#jc&4jQ!$&W$!#Gm'!$5k-!v05!tA+!$p>+!#HO1F!|m,G!#=kF4!$cs1l!~^3q!y_%5q!#=kC!sU$r!y=%5rQ5fO!#=k6e!sv&e!#463X!#46:DO3S5s!#46%VO2S5t!#=q9U!#43?TO!zV$u!#43/Y!#43%v!#43<V!#HOVZ!#42P!#HO-!#5|,5v!#3s<V!#=]JVO3S5w!#3p2wO!#3p&RO2!s$I!#HM+XO2S5xQ1?fX!#=`%!$H21;fZ!#42,Z!#42;Z!#42,ZO1Q5tO!#42:!sQ,!s2$!#426Y!t@$fY!tb&zO2S5!$IA&5xQ5yO2S5!#SD0!yf$}Q5X!tD0Wf!#Et$fU!}s/~Q1!#jx,4vQ!$'0$!#?<%!sD%!$5O,!}|5!#Vu$!zj%G!zB,H!#HMG!$l|/!}`1DO3S6!%OT$Q60!}`D!sU$!vk&6!w:3!}`+s!sv%5s!}`4Y!}`;E!#HM'WO!#HM:V!}Z@U!t8%!}W-Z!}W%6!$LC=W!#HMVv!}l7[!}nQ!#HM0!#3_,6!$LB=W!}nKWO3S6!%Sc26!%Sc'4PO2!s$S!{l$z!$W|-!~%$64!|&%65!xq-W!#=i$9fW!#H'&6!#^>$QQ!{s+18Q50Q!#~h$!{m%67Q1!$%`1!{y4!#Q`$!x}%I!xX,J!#H'C6!t@$!#;R0!{p1FO3S6!%%g$Q69!#H'&6:Q!{s<!sX$;!{s&!#h+&!v3$!$rJ$6!$x&'!se+u!se3!$dH$Q6>!|94[!|9;GO3S6!$G}&YO2S6!$G},S6AQ!|B/X!|B@!|z$S6B!|E0\!|E&C!|E=Y!#H',6!$xv$!#:yG]f\!|7OOKS6E!#H':VO!~N06C!|F=!t}$S6F!|IGYO3S6G!|I3G!|I+u!vQ%HO!|@E!xh0;f\!#:u,\!#:u;\!#:u,\O1Q6<O!#:u:!sQ,!s2$!#:u6[!t@$f[!#:u$6IO2S6J!sH0!%?V$fZ!sH&KO2S6LQ18Q!~0%!}o5!}]M!}&/!|V%!{x%!za%!yN=!#6p4xQ6EO5O4Q!x2+!wGG!s$/Q!#4O1X!vX$fX!#=;,!#_f$!#jA'5EQ!$%V$!#H0+!$46,!up5!x3'!$eb,!#H01!|r-K!#=NG!%:r-!#4\1!~c$!$MU$Q6M!#=NC!sU$N!yD%6NQ6!$Jd76!$Jd%6!$Jd4\!#4;:HO3S6!%O[%fZO2S6P!#=T9Y!#48?XO!|e$Q!#48/]!#48%!%$1=Z!#H0V^!#47P!#H0,!#6%-6!%$$=Z!#=@JZO3S6S!#3u2SO!#3u&~O!{CF!$U2,!wJ%TQ6K!x{1;f^!#4,,^!#4,;^!#4,,^O1Q6PO!#4,:!sQ,!s2$!#4,6!$Fl$f]!#U0&6U!sE0\!sE%\!#4&%VO2S6W!sH&!u:$!tH0W!#Hs$9fY!}k/!#U|$!#j7&5RQ!$&_$!#?9%XQ1!#SA'!}t:!#VH$!zb%K!z:,L!}XH!$nn/!}X1!|$$!#Ju$Q6Y!}XD!sU$!$J{%6Z!w>2!}X+!%29%6!%294]!}X;I!#H$'!vS$!}R8Z!}R@Y!t8%!}O-^!}O&[!}O=[!#H$Vz!}d7_!}fQ!#H$/!#3W-6[!}f=[!}fK[O3S6\!}f3!{/$!}f$|O2!s$S!{Q$I!#H$,W!#=M$9f[!#Ge'!zb$!#Q6$!#\1'5ZQ!#r~$!{R&^Q1!$$Q0!{^5!#Px$!xb%M!x=,N!#GeD_Q!#;/3!{U1JO3S6`!z]&`!#Ge'aQ!{X<!sX$b!{X&b!zb&\O2S6!$+_$6dQ!{e2!{>0!se$!#[Z%6!#[Z4_!{v;KO3S6f!t=&]O2S6g!#Ge-hQ!|#/\!|#@!wc&i!|&0`!|&&j!|&=]!#Ge-!%P:$!#:VGaf`!{tOOKS6l!#Ge:ZO!~306j!|'=!t}$S6m!|-G]O3S6n!|-3n!|-'5!$5U$6oO!{{C!xf0;f`!#:\,`!#:\;`!#:\,`O1Q!y`%!sL-!#:\+!sQ,!s2$!#:\6!#px$f_!#:=%pO2S6!%R~0^O2S6rQ1?f^!sK&sO2S6!$-q0!{9$uQ6V!t,%!~&5!}pM!}=/!|i%!|3%!zt%!ya=!#6h4|Q6l!#Gx$!xE'!wZE!s$1!u?'{!s+$!$_O&5pQ!$&8$!#Fz'!#JZ%!uT:!vD+!$b|+!#G\1N!|i,O!#hfG!%Is/!#4S0!~Z$!&3_%6v!#=&C!sU$w!y=%6wQ6gO!#=&6f!sv&f!#423`!#42:LO3S6x!#42%!y[$y!#=09]!#4/?\O!|\$!&3g/fa!#4/%!&3R<f^!#G\Vb!#4-P!#G\-!#5x,6!&3c<!te4!#3l;^O3S6|!#3l2|O!#3l&YO!{#G!#GZ%W!#8T$}Q19f]Q1[O2S6!$HD/Q1;fb!#4-,b!#4-;b!#4-,bO1Q6yO!#4-:!sQ,!s2$!#4-6a!t@$fa!#3a$70O2S71!sH0`O2S7!sK$`!sK&3O2S74!tf/!yv$75Q6!$Tp+6}Q6~!s4%!#UB$!#iP'5}Q!$&B$!#?:$7!#UT$OQ!}~>!#Uf$!zl%O!zD,P!}bH!$mw/!}b1LO3S7!%U0$Q77!}bD!sU$8!vq%78!w@2!}b+!$Tr%6x!}b4a!}b;M!#Gf'_O!#Gf:^!}\@]!t8%!}Y-b!}Y%79!}Y=_!#GfV~!}n7c!}pQ!#Gf0!#3a,79!}p=_!}pK_O3S7:!}p27!y@$!}p$!#9{QO2O2Q!}q%^!}q$Q3:Q!#PR$6!%YR&64Q!#st$!{:&;Q!#:O'!#PL%!{F4!#PF$!xJ%Q!w},R!#GNC7!$I6$!#:y/!{=1NO3S7!%0k%7!%0k&S7>Q!{@<!sX$?!{@&!#fv&!~X$@!sb%AQ!{M2!z~0!se$!&6N%7B!{^4c!{^;OO3S7C!t=&aO2S7D!#GN,7!$U,$!#;0,!{g>!|G$S7F!{j0d!{j&!&41<fa!#GN,7!%`C$!#:HGefd!{\OOKS7I!#GN:^O!}s07!&4b<!t}%S7J!{nGaO3S7K!{n3K!{n+{!vQ%LO!{aA!xd0;fd!#:D,d!#:D;d!#:D,dO1Q7@O!#:D:!sQ,!s2$!#:D6c!t@$fc!#[&&7M!sE0b!sE%b!#:>%NO2S7!$F#,1:!{1%PQ73!tR0W!#HM$9f_!#[4,!~8/!}~M!}K/!|w%!|A%!{&%!yo=!#6^3p+01AQ7IO5O4Q!xV+!wkC!s$3!u<'!%gT/!$#g,!#G`+!#JB$!uX:!s`+!$b3+!#G`1R!|{,S!#<|G!%ve,!#4e2!~l$!$lb$Q7Q!#<|C!sU$!&7+%7RQ7DO!#<|57!$T{$Q7C!#4D3d!#4D:PO3S7S!#4D%bO2S7T!#=&9a!#4A?!#8Z%U!#4A/e!#4A%!$H>=b!#G`Vf!#4@P!#G`,!#62-7!$H#=b!#<nJbO3S7!$H#27!$H#'6!{2FQ3:Q6rQ6!$sp3f!#4+,f!#4+;f!#4+,fO1Q7TO!#4+:!sQ,!s2$!#4+6eO2S7XQ1?fe!#3h%YO2S7Z!sK0!$EX$fd!sH&[O2S7\!tf/!y`%]Q7!$<72!$Fy$fa!#42-tQ!#48'18Q6TQ!#v=$!yh&^Q1!#Rs'!}v:!#UF$!zd%S!z<,T!}ZH!#K`1l!|&3!$IU%7_!}ZD!sU$`!w#%7`!wN2!}Z+!#3d$Q7S!}Z4e!}Z;Q!#GX'cO!#GX:b!}T@a!t8%!}Q-f!}Q&a!}Q=c!#GXUp+01C!}i7g!}kQ!#G[/!#3\-7a!}k=c!}kKcO3S7b!}k3bO!}k'JO2!s$S!}x$p!~%$!#]D&6uQ!#qC$!{0&cQ!#:D'!#P4%!{<4!#P-$!x@%U!ws,!&B>CS7dQ!#:g3!{31RO3S7!#f]%7!#f]&S7!$171s!sX3g!{6&g!z@&dO2S7h!sb%!#Hd'!se+u!se3j!t?&j!{T4g!{T;SO3S7k!t=&eO2S7l!#GN-!%e>$!#:v,!{]>!#in$7n!{`0h!{`&o!{`=e!#GN-!#tA$!#:6Gifh!{OOOKS7q!#GN:!$O$%!{^+o!{^=!t}$S7r!{aGeO3S7s!{a3s!{a+U!vQ%tO!{R?!xb0;fh!#:F,h!#:F;h!#:F,hO1Q!y\%!sL-!#:F+!sQ,!s2$!#:F6!%rc$fg!#GL'!&:10!#az$ff!#:@%vO2S7w!t`/!{/%xQ7[!tR0W!#HM$9fc!#:@,!#[F$!~6%!}|M!}I/!|u%!|?%!{$%!ym=!#6R7EQ7q!#GL$!xT'!wiA!s$5Q!#jd1!$#1+!#Fd'!#Gn-!uR5!s`+!$Uu+!#GF1V!|s,W!#<jF!$k#-!#4]2!~d$y!ym%7y!#<jC!sU$!%lk%7zQ7lO!#<j6!%=]%7k!#4<3h!#4<:TO3S7{!#4<%fO2S7|!#<p9e!#49?dO!zd$}!#49/i!#49%~!#49<f!#GFVj!#48P!#GF-!#6&,7~!#3y<f!#<YJfO3S80!#3v18!vZ$q!zS$O!zvC3:Q72Q73!xk1;fj!#3|,j!#3|;j!#3|,jO1Q7|O!#3|:!sQ,!s2$!#3|6i!t@$fi!#3]$81O2S8!sH1hO2S83Q1?fh!sK&4O2S8!$;3-:!y^$86Q7v!tX0Wfe!tN$fe!#4&-!|2$!#hP'75Q!#us$!#?:$87Q18Q!$1|$!}t;!#U-$!zb%W!z:,X!}XH!%T+1l!|$28!&vb%88!}XD!sU$!&vk%89!wN2!}X+!&I%%7!&I%4i!}X;U!#GD'gO!#GD:f!}R@e!t8%!}O-j!}O%8:!}O=g!#GDYG!}g7k!}iQ!#GD0!#3Z,8:!}i=g!}iKgO3S8;!}i3;O!}i'qO2!s$S!}x$0!$0a%7PQ!#po$!{&&<Q18Q!#~G$!#Or%!{647!#OH,Y!wm,Z!#G>C8!%1R$!#:_/!{,1VO3S8!$O\%8!$O\&S8?Q!{0<!sX$@!{0&@!z:&!~V$A!sb%BQ!{=2!zn0!se$!#ZH%8!#ZH4k!{N;WO3S8D!t=&iO2S8E!#G>,8!%j<$!#:n,!{W>!|7$S8G!{Z0l!{Z&H!{Z=i!#G>,8!%?m$!#:-Gmfl!{IOOKS8J!#G>:!$hZ%!{X+H!{X=!t}$S8K!{[GiO3S8!%-Y28!%-Y'71!vQ%MO!{J=!x`0;fl!#:>,l!#:>;l!#:>,lO1Q!yZ%!sL-!#:>+!sQ,!s2$!#:>6kO2S8NQ1?fk!#9t%OO2S8!%h#0!#NR$fj!sH&QO2S8!%h#0!{3$SQ84!tX0W!#HC$9fg!#:>-\Q!#:D'!~$M!}M/!|y%!|C%!{+%!yq=!#6P7IQ8JO5O4Q!xX+!wm?!s$7!u0&!#I^%!u6:!v<+!$Tr+!#F~1Z!|[,[!#<LG{!s~/!#4E0!~L$!%0U%8!%0UD!sU$!%0U%8UQ8EO!#<L58!''%%8!''%3!~[%!#3|6XO3S8V!#3|%jO2S8W!#<R9i!#3y?!#V1$8X!#3y/m!#3y%Y!#3y<j!#F~Vn!#3xP!#F~,!#5j-8Y!#3a<j!#<;JjO3S8Z!#3^2ZO!#3^&OO!zXA3:Q7]Q!#rO$`O2S8[!xs1;fn!#3n,n!#3n;n!#3n,nO1Q8WO!#3n:!sQ,!s2$!#3n6!%Xy$fm!#T+&8\!sE0l!sE%l!#3h%]O2S8^!t`/!y`%_Q8!%\t2i!tH$fi!#3h-wQ!#3n'18Q7]Q8[O2S8`!s4$1Q!}o>!#T[$!z]%[!z5,\!}SG6!&[Q1l!{{3!$2l$Q8a!}SD!sU$!$H#%8b!wA2!}S+!&|o%8V!}S4m!}S;Y!#Fy'kO!#Fy:j!}M@i!t8%!}J-n!}J&c!}J=k!#FyYK!}b7o!}dQ!#Fy/!#3U-8c!}d=k!}dKkO3S8d!}d3dO!}d'!#9NQO2O2!}u&c!}u&e!~0$MQ!#OA+!{$48!$7g,]!w_,^!#FkD!$fX$!#:L/!zw1ZO3S8!&R^%8!&R^&S8hQ!zz<!sX$!}L%Q8!$>u$DflO2S8j!sb%!&vY'!se+u!se3!~m%Q8l!{@4o!{@;[O3S8!%oT&mO2S8!%oT,S8!$F\$!#:[,!{I>!&I>$8p!{L0p!{L&q!{L=m!#Fk-!&=4$!#9sGqfp!{;OOKS8s!#Fk:!w&$!{J-q!{J=!t}$S8t!{MGmO3S8u!{M3u!{M+!&dK$8vO!{:;!x^0;fp!#9y,p!#9y;p!#9y,pO1Q!yX%!sL-!#9y+!sQ,!s2$!#9y6!'Xj$fo!#9Z%wO2S8x!sH0nO2S8yQ1?fn!sK&zO2S8!#BS/!{1%|Q8]!tX0Wfk!tN$fk!#:#,!#Zc$!#gm'7xQ!#{J$!#Q}%}!s;$!~8F!}]/!}1%!|S%!{<%!z%=!#6R7MQ8s!#F{$!xh'!w}=!s$9!u&'!u0:!vH+!$T++!#Fu1^!|e,_!#<HG!$hC,!#4O2!~V$~!yc%8~!#<HC[O3S90!yA%90Q8!%r778!%r7%8!%r74p!#4-:\O3S9!&Zs&nO2S9!#<N:m!#4'?!&Px$93!#4'/q!#4'$94!#4'<n!#FuVr!#4&P!#Fu-!#5t,94!#3k<n!#<7JnO3S95!#3h195O!#3h&wO!zP?3:Q7XQ7!#b[1;fr!#3n,r!#3n;r!#3n,rO1Q92O!#3n:!sQ,!s2$!#3n6qO2S96Q1?fq!#3L$97O2S98!sK0p!te$fp!sH&9O2S9!%-#/!yZ%;Q8z!tX0W!#Gp$9fm!#3n-RQ!#3t'18Q8!tK$f!#3n&9!#Qa$Z!s+$!#T'$!}p4!#R,$!z^%_!z6,`!}TH!%Qf=!{|$!$GR%9!&Q?D!sU$!&Q?%9>!wN2!sX'9!xA&91!}T4q!}T;]!#Fv'oO!}N;n!}N@m!t8%!}K-r!}K&!%rQ=o!#FvYO!}c7s!}eQ!#Fv/!#3V-9!%rS=o!}eKoO3S9@!}e3@O!}e'uO2!s$S!}x$v!~%$!#O#$!zp4!#O$$!wt%a!wO,b!#FfC9!$D\$!#:=/!zg1^O3S9!$Mz%9!$Mz&S9CQ!zj<!sX$!'>6$Q9!#e<&pO2S9E!sb%FQ!zw2!zP0!se$!%NI$Q9G!{04s!{0;_O3S9!%mh&qO2S9!%mh,S9!$Ei$!#:L,!{9>!{q$S9K!{<0t!{<&L!{<=q!#Ff,9!$JJ$!#9dGuft!{'OOKS9N!#Ff:!#=N%!{:+L!{:=!t}$S9O!{=GqO3S9P!{=3P!{='8!zg$S9Q!{$:!x\0;ft!#9t,t!#9t;t!#9t,tO1Q9EO!#9t:!sQ,!s2$!#9t6!%HH$fs!#Y_&9R!sE0r!sE%r!#9n%SO2S9!&O/-:!{%%UQ99!tR0W!#Ge$9fo!#9n-!#eq$!t0'8SQ!#zd$!#9n%VQ18Q!$05$!~0A!}U/!}%%!|K%!{4%!yy=!#6:7QQ9NO5O4Q!x`+!wu;!s$;!t|'!u&4!vB+cO2Q8e!v?&!|x$b!|P,c!#;{F7!'W$<!~A%!$/Z$Q9W!#;{C!sU$!%:l$Q9XQ9!%ow79!%ow%9!%ow4t!#3q:`O3S9Y!#3q%rO2S9Z!#<%9q!#3n?pO!x}$[!#3n/u!#3n%\!#3n<r!#FQVv!#3mP!#FQ,!#5_-9\!#3V<r!#;jJrO3S9]!#3S2]O!#3S&!%Y2=Q3:Q83Q8!#:P1;fv!#3Y,v!#3Y;v!#3Y,vO1Q9ZO!#3Y:!sQ,!s2$!#3Y6u!t@$fu!#3Y'^!sE0t!sE%t!#3Y%_O2S9!%nO/!yR%aQ9!'i:0Wfq!tH$fq!#3Y-{Q!#3_'18Q8_Q!#t#$!#3Y%b!s;$!sP%!#Sc$!#3e3!#S]$!zV%c!z-,d!}LH!$8n=!{t$!$^i$Q9c!}LD!sU$d!vy%9d!wH2!}L+!%8l%9Y!}L4u!}L;a!#FI'sO!#FI:r!}F@q!t8%!}C-v!}C&e!}C=s!#FIY!}[8w!}]Q!#FI0!#3N,9e!}]=s!}]KsO3S9!&[F29!&[F'8!%XyV83Q81!}{$!zj49!#N%,e!wI,f!#FCDgQ!#:$3!za1bO3S9h!yi&h!#FC'i!zd=!sX$j!zd&j!yn&tO2S9!#d3$9l!zq3!zJ0!se$!#X{%9!#X{4w!{&;cO3S9!$>7$DfuO2S9o!#FC-p!{30t!{3@!{k$S9q!{60x!{6&r!{6=u!#FC-s!{9;!zy5yfx!z}OOKS9t!#FC:!vM&!{4+r!{4=!t}$S9u!{7GuO3S9v!{73v!{7+!%,J$9!#YH7!xZ1;fx!#9f,x!#9f;x!#9f,xO1Q!yT%!sL-!#9f+!sQ,!s2$!#9f6!'`;$fw!#9f'!#e|0!%1t$fv!#9f%yO2S9z!t`/!{#%{Q9_!tR0W!#GB$9fs!#9f,!#Yk$!#fa'8|Q!#y}$!#9f%!$,F$PQ!#Fe'!~-;!}S/!}#%!|I%!{2%!yw=!#627UQ9t!#FA$!x^'9!#^=?!s$5!tv'!t|-!v<+!$R#+!#em1f!|O,!+EdG7!&cK=!~@$!'+`%9}!#;tC!sU$~!y/%9~Q9oO!#;t6n!sv&n!#3p3x!#3p:dO3S:0!#3p%vO2S:1!#;z9u!#3m?tO2O2S:!#;}0y!#3m$:3!#3m<v!#FBVz!#3lP!#FB-!#5^,:3!#3U<v!#;cJvO3S:4!#3R1:4O!#3R&{!z@<3:Q8NQ8!#B01;fz!#3X,z!#3X;z!#3X,zO1Q:1O!#3X:!sQ,!s2$!#3X6!$U,$fy!#39$:5O2S:6!sH0!x6$7Q1?fx!sK&8O2S:!%`f0!yV$:Q9y!tX0W!#GG$9fu!#3^-TQ!#3d'18Q9;Q!#s\$!#3^$:;Q18Q!$/&$!#SK%!#3j39!&Ae,g!z2,h!}PH!$\h/!}P1!{x$!'e=$Q:<!}PD!sU$=!w#%:=!wN2!sX':0!sv&0!}P4y!}P;e!#FF'wO!#FF:v!}J@u!t8%!}G-z!}G&>!}G=w!#FFYW!}_7{!}aQ!#FF/!#3R-:>!}a=w!}aKwO3S:?!}a3?O!}a'xO2!s$S!}x$]!~%$!zd-!#ND$!wh%i!wC,j!#F@C:@Q!#:,3!z[1fO3S:!'AS$Q:A!#F@&:B!z^=!sX$!+D'%:!%4[&!xs$!'`;$:E!zk3!zD0!se$!&U?%:F!z|4{!z|;gO3S:!$=Q$DfyO2S:H!#F@,:I!{,0x!{,@!{e$S:!&TJ0|!{0&!&TJ=!+T6,S:L!{3;!zs5}f|!zwOOKS:M!#F@:vO!}90:!&Tb=!t}$S:N!{1GyO3S:O!{13O!{1'9!&fi$:!#NX5!xX1;f|!#9d,|!#9d;|!#9d,|O1Q:DO!#9d:!sQ,!s2$!#9d6!$\A$f{!#F>&:Q!sE0z!sE%z!#9^%RO2S:S!t`/!z}%TQ:8!tR0W!#G?$9fw!#9^-!#do$!#fA&9UQ!#yL$!#9^%UQ18Q!$-d$!#YP%!#9j3!~+%!}Q/!|}%!|G%!{0%!yu=!#6&7YQ:MO5O4Q!x\+:!#SKQ!tp'!$CJ0!$jl$fk!#F83j!|G,k!#;fF8!xp2l!~83!$AQ%:V!#;fC!sU$!&-k$Q:WQ:HO!#;f6!#rG%:!#rG4|!#3h:hO3S:!$?U$DfzO2S:Y!#;l9y!#3e?xO!xx$Z!#3e/}!#3e%!%l,=z!#F8V~!#3dP!#F8,!#5V-:!%kn=z!#;UJzO3S:!%kn2:!%kn'9T!z8:3:Q8yQ8!#P`/Q1;f~!#3P,~!#3P;~!#3P,~O1Q:YO!#3P:!sQ,!s2$!#3P6!#MW$f}!#3P']!sE0!'a=$f|!#3P%^O2S:_!t`/!yN%`Q:R!tR0W!#G7$9fy!#3P-!uh$!#f8'9aQ!#s-$!#3P%a!s;$!sA%!#S:$!#3\3!#S4$!zR%k!z&,l!}HH!%U^=!{p$!%Dt$Q:b!}HD!sU$!$|C$Q:c!wH2!}H+!'C>%:X!}H4}!}H;i!#F0'{O!#F0:z!}B@!%W9%!}?-~!}?&d!}?={!#F0Y[!}W6p+01@!}\Q!#F30!#3M,:d!}\={!}\K{O3S:e!}\3eO!}\'!&J>K!s$,!}u$w!}~$!za$:!$t=,m!w@,n!#F,DfQ!#9z3!zX1jO3S:!$LL%:!$LL':!$LL=!sX$!$LL%:!$LL&|O2S:!$LL$:!$LL@!se$!$LL%:!$LL3!xL$!z|;kO3S:!$LO&}O2S:!$LO-:!$LO0|!{,@!%QQ$:!$LO/!%M0$!{3%!$LR=}!#F3-!$LRLp+01B!t1$!{$ROKS:!$L[;zO!}E0:!$L[=!u-$S:!$L[G}O3S:!$L[2:!$L['9^!v]%!$G\3!xe1;!ue$!#9k+!s5&!#9n8!sR-9!s5,Q:!$L_;!sW1!s5'!#9z5!w6$!tR$!yt&!#:$%!#V`,2df!$Gg$f~!#:$%!xt$!&TD/!{J%zQ:^!t^0W!#GS$9f{!#:$,!#Yl$!#fR'9{Q!#yU$`O2S:{O2S:|!s>$RQ!#Fy'!#:74!~T%!}y/!}M%!|o%!{U%:!$LhP]Q:!$Lh$!xu+:!$LhR!$P?-1:!$Pa,!#FO1n!#4V+o!#<,G!#rt=!~W$!#ea%:!#eaD!sU$!#ea%:~Q:!$LP7:!#rS%:m!#426A!#42:lO3S;!#ed&~O2S;!#ed:}!#4/?|O2O2S;2!#4/2B!#4/$;!#eg=~!#FUUp+01C!#41Y!#Fa-!#6/,;!#es=~!#<'J~O3S;!#es2;!#es'9z!zB83:Q96Q97!xq1;!u[$!#3u0C!#3u>C!#3u0CO1Q;!#e{;!sW1!s5'!#3u9!$A}$!x>&!#3u$;5!sK3A!sK+!+Xd$S;6O2S;!uL0!yy%8Q:x!td0W!#G~$9f}!#3{-SQ!#4%'18Q::!#sj%!#F}$;!#4A$^Q!#GI'!#4+4!#Ss$!z}%o!}v,p!}vH!$w?=!|C$!si$?Q;:!}vD!sU$!&VR%;;!wZ2!sX';!#f/%;0!}v7B!}v;m!#G$&!{i$O!#G':~!}s@!+:2%!}p1C!}p&<!}p<!tA'!#G1V_!~3:!u>$!~8Y!#G=/!#48-;<!~8<!u97!~;;!sR%3S;=!~>3=O!~>'!#fPV96Q9SQ3:Q!#O8$!ww%q!zm,r!#G=C;>Q1!#oA,!zp6nO3S;!&Oq%;!&Oq&S;@!zs=!sX$A!zs&A!yz,AO2S;!+gP$;C!{'3!zY0!sh$!%#U%;D!{<7D!{<;oO3S;E!tC,BO2S;F!#GC,;G!{E/!#3z%!{H=!|'+S;H!{N3E!{N&I!{N@B!#GL,;J!{Q;!{98F!t4$!{C^OKS;K!#GX:!+'`%!{R+I!{R@!u=$S;L!{UJBO3S;M!{U3M!{U':6!vr%N!{82!y%0;!uu$!#:e0E!#:e>E!#:e0EO1Q!z/%!sR-!#:e/E!#:e0E!#:e;!zK%!s0$!#:e'O!sK3C!sK+!+2I$S;PO2S;!%^U/p!{o'RQ;6!tg0Wp!#Hl&9!s0$!#:n-_Q!#:t'18Q:T!#zz%!#:n%!s>$!$0#$!#[?%!#:z3!#3#$!~L/!}x%!}?%!{z%!z[=!#7-7aQ;!#65$!y&+!x<3!s$C!#4e/r!#4e+s!#<TF9!#3F1l!~c3!%4m%;!%4mD!sU$!%4m%;UQ;FO!#<T6E!sv&E!#4>6E!#4>:pO3S;V!#4>+CO2S;!%4s9p!#=E$!#4;@!%Cl$;X!#4;2F!#4;%Y!#4;?C!#GXYGp!#4=d!#Gd,!#6J-;Y!#3~?C!#<RMCO3S;!%5E2;!%5E':S!zB63:Q9{Q:!#C:1;!uk$!#4%0G!#4%>G!#4%0GO1Q;!%5;;!sW1!s5'!#4%9!#zo$!s0$!#4%'[!sK3E!sK+!+z7%;\O2S;!#h1,!#4%$!z=$^Q;PO!#4%3BO!#4%&B!#4%-yQ!#4/'18Q:`!#uE%!#4%%!#4G$6Q!#H='!#454:!#gp,s!~C,t!~CH!$\}/!~C1!|h$!&Va%;`!~CD!sU$!'@J%;a!wc2!~C+!#s2%;V!~C7F!~C;q!#Gq-DO2!~==C!~=C!#:M%!~:1G!~:&b!~:@D!#GwYc!~R:!{/%p!~Wc!#H'0!#4f,;b!~W@D!~WNDO3S;c!~W3cO!~W'!$a'QO2O2!#]A%u!{Q$Q3:!{$&u!{$,v!#H+DdQ1!#q=,!{'6rO3S;!%un%;!%un';!%un=!sX$!%un%;g!z5,EO2S;!%Ff$;!%uq@!sh$!%uq%;j!{O7!,$/;sO3S;k!tC,FO2S;!%uw-;m!{X3E!{XC!$1Q$;n!{[3!,$N%;o!{[@!,J7,S;!%v'Lp+01J!t4$p!{PiOKS;!%vL:p!#:e%!#H;-o!{b@!,$[$;r!{eJFO3S;!%vU2;!%vU':]!w%%!%id/!y61;!v&$!#;60I!#;6>I!#;60IO1Q;!%vQ;!sW1!s5'!#;69!$hk$!s0$!#;6'u!sK3G!sK+!,6i$S;vO2S;!$@y/p!{|'xQ;\O!#;63!$wU$!s0$!#;6,!#\c$!#if':z!#}'%!#;6%!#;T$QQ!#H]'!#;B4!#\M$!~Y/!~,%!}L%!|/%;!%v~PeQ;!%v~$!y$+;!%v~R!t^&!#uV=!~:$!$4>$Q;z!#<>C!sU$!#l_$Q;{Q;!%uJ7;!%uJ%;k!#3m6!+n_;tO3S;|!#3m+!xO$}!#<D<F!#3jB!$|t$;~!#3j2!+nt%<0!#3j?G!#G[YKp!#3lp!#Gg-!#6,,<0!#3R?G!#<6MGO3S<1!#3O1<!}o$qO2Q:y!yn43:Q!$Yg0!yk1tO3S<!xf$?Q<2!#:~&<3!yn=!sX$4!yn%<4Q;}!sX%5!yq4!+in%;|!yq7J!yq;uO3S<6!yq,HO2S<7!#:`,<8!yt3G!ytCF!tq%9!yt3K!yt&:!yt@H!#:`,<;!ywPLp!y|tOKS<<!y},!|@-<:!y}@!u=$S<=!z$JHO3S<>!z$3>!z$+!$G/$<?!z%-!yI0;!uq$!#:O0K!#:O>K!#:O0KO1!yr&!sR-!#:O/K!#:O0K!#:O;!+Yt$!s0$!#:O&<@!sK3I!sK+!,%n%<AO2S<!$L;/p!#5A%<CQ;!%}31p!#Oo&9!s0$!#:O-QQ!#:U'18Q;8!#}R%!#:O$<DQ18Q!$8y$!#\4%!#:[3;!'G+,w!#F]+x!#N_G!~Z$!~-%!}Z%!|N%!{/=!#;#7gQ<<O5O4Q!yV+!xh/!s$G!#44?!~S$!#Z^%<E!#:yC!sU$!w4%Q<FQ<7O!#:y5<!,'}$Q<6!#4-6!+vy;vO3S<G!#4-+IO2S<H!#:y<H!#4'B!z/&I!#4'2!+w&%<J!#4'?I!#:yYMp!#4,v!#;#,!#6L-<J!#4$?I!#;#MIO3S<!&_O2<!&_O';!+t71Q3:Q:7Q:!xi1!#3t$M!#4'0M!#4'>M!#4'0MO1Q<HO!#4'=M!#4'0M!#4';!+t~$!s0$!#4''L!sK3K!sK+!,'Y$S<MO2S<!+$8/!vh&S<OQ<AO!#4'3!+uN$!s0$!#4'-]Q!#41'18Q;R!#}]+!#4-%PQ18Q!$3#$!#\9%!#4:3!#\3$!#4-$y!#4-+z!#4-F:!'3J=!|y$!&];%<!&];D!sU$!&];%<R!wf2!~T+!$N{%<G!~T7!+tj;w!#[g-JO!#[g=I!~NC!te&!~K1!+tm%<S!~K@J!#[gYi!~c:Np!~hz!#[y/!#51-<S!~h@J!~hNJO3S<T!~h3TO!~h'5O2!s$SQ:7Q:5Q!,6i/!zO/xO3S<!,q6%<U!#G3'V!zR=!sX$!$VO%<W!yY,KO2S<!'LS$<Y!zb3!z80!sh$!,lt%<Z!zs7N!zs;yO3S<[!tC,LO2S<\!#GQ-]!z|3K!z|C!{b$S<^!{#3O!{#&_!{#@L!#GQ-`!{&;!zj8P!t4$p!zt{OKS<a!#[E=!+u01<_!{-@!u^$S<b!{1JLO3S<!#d+2<!#d+';O!w;%d!zf+1!#:k3O!#:k0O!#:k>O!#:k0OO1Q!zJ%!sR-!#:k/O!#:k0O!#:k;!+s;$!s0$!#:k'e!sK3M!sK+!+~#%<fO2S<!,k//p!|2'hQ<MO!#:k3JO!#:k&J!#:k-wQ!#:q'18Q;^!#}c+!#:k%!#Z`$5Q!#H?'!#:w4!#[h$!#:k${!#:k+|!#:kGSQ18Q!~n%!~5%!|p%!{Q=!#7U7kQ<a!#Gs$!yW'!xi,!s$IQ!#4B>!~u$!%85%<jQ<\O!#;n6!&3m$Q<[!#3y6!+tK;zO3S<!#h-,MO2S<l!#;t<L!#3vB!+tQ$<m!#3v2!+tT%<n!#3v?M!#GDYQp!#3x~fzfy!#GP-!#6K,<n!#3^?M!#;fMMO3S<o!#3[2oO!#3[&]!yG0!,2'+l!x=3pO2S<q!x{$p!x{$S<!,8|1;p+01Q!#400Q!#40>Q!#400QO1Q<lO!#40=Q!#400Q!#40;!+s6$!s0$!#40's!sK3O!sK+!,%4$S<tO2S<!&{v/!w5&S<vQ<fO!#403!+s^$!s0$!#40,!#Ue$!#i<';x!#}j+!#40%!#4Q$OQ!#HD'!#4<4!#UI$!#40$}!#40+~!#40G!#}~&<qQ<rO!#GT=!xI$x!vs%<x!wE2!~d+!#f}%<!#f}7!+s3;{!#GT-NO!#GT=M!~^CLO!#<f/!~[%!+s6%<y!~[@N!#GTYm!~s:Rp!~x~!~x'!#G`0!#5M,<y!~x@N!~xNNO3S<z!~x3zO!~x'[O2!s$SQ!#3#$!#3C/!xt$r!#3b%!zB8|O3S<!#nA%<{!yI,OO2S<!$Um$<}!zR3!z$0!sh$!%~/%<~!zc7R!zc;}O3S=0!tC,PO!zf-S=1!zi3O!ziC!{O$S=!zl4S!zl%=3!zl@P!#GA,=4!zo;!zW8T!t4$p!za~!za+OKS=5!#GM=!+sV1=3!zs@!uj$S=6!zvJPO3S=!,}L2=!,}L';!'|z$=8!zQ&1!#:A3S!#:A0S!#:A>S!#:A0SO1Q<!&f;;!sW1!s5'!#:A9!+r5$!s0$!#:A&=9!sK3Q!sK+!+|A%=:O2S=!+A[/p!|9&=<Q<!+eJ1p!#H[&9!s0$!#:A-NQ!#:G'18Q<C!#|u+!#:A$==Q18Q!$9X$!#[e%!#:M3!#[\$!|%+@!{V0A!#:GG!+==1l!~32=!&^R%=!+/0+8Q!~k%!}Q%!|2=!#7{7oQ=5O5O4Q!z++!y>'!s$KQ!#494=!$Yo%=!$Yo7!+sE;~O3S=?!#4$+QO2S=@!#;k<P!#4$B!#P-$=A!#4$2!+sN%=B!#4$?Q!#GKYUp!#4&~!#4&2!#GW,!#6a-=B!#3h?Q!#;]MQO3S=!+s~2=!+s~'<B!xz-!#GU+s!xG3DO2S=EQ19Q=DQ=@O2S=F!{R1;p+01U!#4:0U!#4:>U!#4:0UO1!t#$O!#4:;U!#4:0U!#4:;!$M:$!s0$!#4:'G!sK3SO2S=H!sN&!,$;$S=IO2S=!'F2/!w6&S=KQ=:O!#4=3!+rd$!s0$!#4=-gQ!#4C'18Q<O!#vc+!#4=%LQ18Q!$2_$!#U7%!#4I3!#U-$!|>+B!{k0!+r]G!$h90!#4=0!xD$!+0&%=!+0&1=EQ=!,>q,!~w+!$^n%=?!~w7!+r?:p+01@!#Ga-RO2S=N!~w=Q!~wC!'~t%!~t1!+rH%=O!~t@R!#GdX21!#349Vp!#39~!#395!#Gp/!#5r-=O!#39?R!#39MRO3S=!&+P2=!&+P'<!,=+O!s$%Q!#3B$!#3^-p!y-&=N!#Gs+!zh+!yV2AO3S=!#pB%=Q!z<7V!z<>B!z</TO!#G7/R!z<3S!z<CRO!}w$S!z?3W!z?&T!z?@T!#G7-U!zB;!z&8X!t4$p!z4~!z45OKS=V!#G@=!+r,1=T!zC@!us$S=W!zFJTO3S=X!zF3X!zF+!,G\$=!%?e2!#:&&W!#:&0W!#:&>W!#:&0!sR$!yH'SO2S=!&#D;!sd1!s5'!#:79VO2S=[!#8[%!+q[%=\O2S=]!sQ3!#qG$!s0$!sN&^O2S=!%A2/!tl+`Q=IO!#::3!#y+$!s0$!#::-uQ!#:@'18Q<h!#|r+!#::%a!s>$@Q!#[A+!#:F3!#[8$!|C+D!{p0E!#::G!'G=<p!~P'!%AG%=!%AGC!sX+!%AJ%=cQ!wx,!~B%!|{=!#8?73Q=V!#H$$!zl'=!'vnG!s$,Q!#3b4T!#3bB!+q~$=d!#3b2!+r%%=e!#3b?U!#FqYYp!#3d~!#3d8!#Fw-!#6I,=e!#3G?U!#:dMUO3S=!&%&2=!&%&'<!,F7'!#Zh0!#921CO3S=!%A5%=!%A5'=h!xF0X!#9s=D!#9s-VO!#9s'S=!&$B1;p+01Y!#4b0Y!#4b>Y!#4b0Y!#4b-UO2S=!%;`?Y!#4b0Y!#4b;XO2S=k!#3'%!+h]%=lO2S=m!sQ3WO2S=n!sQ&!+tX$S=oO2S=!+D1/!to+qQ=^!#4e4T!#4e'!+r9-!#U{$!#iD'<v!#vl+!#4e%r!s>$LQ!#HH'!#4q4!#U\$!w~+F!|s0!+r/G!$hJ0!#4e3!yE$!+fX%=s!#4eF!sX$!/>=%=tQ!w{0=hQ=iO!#GG3U!#3MB!']{%!#3J0!+q@%=u!#3J?V!#GGY5!#3b9Zp!#3g~!#3g8!#GJ0!#6K,=u!#3d?V!#3dMVO3S=!&,W2=!&,W'<!-#]QO2O2Q!#3\1Y!#3\=EO3S=w!~N,!}0$x!#3b&Q3:!sp0W!yGCVO!|P$y!yJ3[!yJ&z!yJ@X!#FR-{!yM;!y58\!t4$p!y?~!y?5OKS=|!#FR=!+p21=z!yK@!us$S=}!yNJXO3S=~!yN3~!yN+!&7R$>0O!#FP6[!#8l0[!#8l>[!#8l0[O1Q=xO!#8_=[!#8_0[!#8_;ZO2S>1!#6}%!+dA%>!u+$3!sQ3YO2S>4!sQ&!+y,%>5O2S>!,We/p!{$&>7Q=!--<1p!z\%!#8_%V!#8_-JQ!#8e'18Q=<!#{C+!#8_$>!#8w$eQ!#Fm'!#8k4!#Y~$!|7+H!{d0I!#8_G!&#n<p!}_&>!+p?%>9!#8_F!sX$!tF$9Q>:!w{2!s['=!-qd%=w!#Rk6Z!#3@=F!#?v-XO!#zd1!}u=!#8D77Q=|!#GL$!{f'>0O2!s$OQ!#37Q]p!#3<~!#3<8!#F&-!#5y3!+rg$!#3%?Y!#9NMYO3S>!'ON2>!'ON'=;!vU&!#f%+!xN2GO3S><O2S>=!z2$!&-}$S>!+6:1;p+01]!#3V0]!#3V>]!#3V0]!#ED-!~E$?O!#3c=]!#3c0]!#3c;\O2S>@!~%&!+cz%>AO2S>B!sQ3!$72$!s0$!sN&CO2S>!-p`,!#3`$!tl$EQ>5O!#3`3!&[Y$!s0$!#3`-_Q!#3f'18Q=K!#tb+!#3`%FQ18Q!$0P$!#SU%!#3l3=!%7k+p!$=$$!yK-!+o@G!$_+0!#3`3!xW$!$Nv%>G!#3`F!sX$!$RP$Q>HQ!wx18Q>=Q>>O!#3P0\!#3P=HO3S>I!xt,ZO!$/9=Y!#?iB!$BI%!vF1!+oB%>!$[4@Z!#F2Y9!#3j9^p!#3o~!#3o8!#F2/!v<5W!v<1>J!#3w?Z!#3wMZO3S>!$\%2>!$\%'=!-}kQO2O2Q!#4%%I!$/O+!#8,J`p+01_p!wK~!wK5OKS>L!wB>!+lH3p+01_!zX&M!wO@\O2O3S>!&+Q%S>O!wUD\O3S>!#kB2>!#kB'=!#t|$>!#^{1;!ta$!#7t0_!#7t>_!#7t0_!#7t-[O2S>RO!#7t=_!#7t0_!#7t;!-/y$!s0$!tZ4!sH%]O2S>S!sK&!+uY$S>TO2S>!'4?/!tf+VQ>CO!#7n3!+rq$!s0$!#7n-pQ!#7t'18Q=`!#x;+!#7n%W!s>$9Q!#V^+!#7z3!#VU$!#4v'L!xt0M!#7nG!,d%1!#7n1IO3S>!%}A%>X!#7nF!sX$!/Ft%>YQ!wr1!s[+u!s[6!$Y$%>!$Y$7^!#8:=J!#Dd-!/Eb;!wl$!#87B!+jr1>M!#8&?\!#8&Y;Q>LO5O4Q!}3'Q>!&u9R!}dF]O3S>[!}d3[O!}d'!-8w$3:!slA^O3S>!~W$]!so1!&1@'=!|5$!%-d1!~D$a!~S1a!~S?a!~S1a!~S/!t/$_O!~S>a!~S1a!~S<!%ES$!s0$!~S:_O2S>!}D'!+mP%>aO2S>!/Ee-:!tf&Q>TO!~P4!v9$!~P$\!~P-!#Pe$!#bL'=q!#pQ+`O2S>cO2S>d!sA$GQ!#Cj'!~_5!#PI$!{:+N!~S0!+k#G!$ZW0!~S4KO3S>!%@o%>e!~SG!sX$f!wH%>fQ>!-?j7!}m3!s[$!#i4%>g!~S7`!~S>L!~S/^O!~S>]!~SC!$YD%!#<20!+kJ%>h!~`@^!~`Z=!#?I9b!tI$p!#?S~!#?S3!#CdA[!v<1>h!#?;?!v/2>]Q>^O2!s$QQ!#3q1!#4E6_O!,L:'=p!#4u%!sV?`O3S>i!sY&S>jQ!#m7-!#4_'c!#4_0c!#4_>c!#4_0c!#4_-_O2S>!&jb;!sd1!s5'!#4_9!#y]$!s0$!#4_9a!sH+!+m~%>l!u#1!t`&Q>!/3,0W!wv&!#4Y%^!#4Y-DQ!#4_'18Q>7!#pE+!&%_'!#~T$!#QE%!#4_3>!-dj+p!$96$!|j-Q!#4SG!+Wr<p+!$^j$>!&%<%>m!#4SF!sX$n!w<%>nQ!wf1!#4S:!s[$!0/|%>o!#4S6b!#4S=N!#4S-!vX$!#4S:_!#4SB!+cL1!vg%c!#4S%p!#4S?`!#4SY?!#4S9!z4$cp!#4]~!#4]3!#4SA!+qW1>p!#4S?`!#Q99>i!z9%!~}$O2!s$SQ>jQ>6Q3:Q>1Q>!zK2;p+01e!#3f0e!#3f>e!#3f0e!#3f-aO2S>qO!#3f=e!#3f0e!#3f;!+YP$!s0$!#3f9c!sH+!+gH$S>!$c+1!t`&Q!#3~1W!w1&!#3f%`!#3f-UQ!#3l'18Q>E!#kL+!#3f+mQ!#Ae'!#3r4!#M4$!|M+R!{}0!+dZG=!,n|<p+01OO3S>!#{s%>!#{sG!sX$!#{s%>tQ!wf1!#3f:!s[$!'6_$Q>u!#3f6d!#3f=P!#3f-bO!#3f=a!#3fB!w>&!#3f0!+d}%>v!#3f?b!#3fYA!#3f9f!tI$p!#3p~!#3p3!#3fA_!v<1>v!#3f?b!#]yMbO3S>!,po2>!,po'>3O2!s$SQ>1Q>Cg00mnS>x!z:-;p+01gO1O2S>y!#45+g!#45%S>zO!#486!sX&{!#4;+g!#4;-cO2S>|O2S>}O2S>!+ce-!#4A/!sm%?0!#4D+g!#4D%S?!s@$!#4$3fO2S?3!~z&!+S`%?4O2S?!&9E3eO2S?6!sQ&!+go%?7O2S?!}60!t~'?9Q>rO2S?!$Hi-W!x&&S?;!#4b%bQ1[O2S?<O2S?=Q18Q!#Ok$!#[F'>V!#lT+`O2S?>O2S??!sA$!#9A$!#O[$!#4z3!#OO$!}U+T!},0U!#4nBS?!#xo$!$T{/!#4q3QO3S?AO2S?BQ1?Q?!&qF$S?CO2S?!#nH/!#4z3!sa$EO2S?FQ19Q?EQ!xP$?!vu$H!sa'!#5':!sd$IO2S?J!tG$!#eB$S?KO2S?L!#4F/f!#54%S?M!#576R!#57-!+R0$?!#c7&?!yP$!$c]$!sx-c!#5@%S?Q!~,<!+^%1!w<%g!#5C$?R!#5C?dO2O3S?S!tS'!/XnLp+02C!#5I9h!tO$p!#5S~!#5S3!#5I$S?U!vE<!+l31?R!#5L?!v8&!/[<&?!#=8$!#5R>dO3S?XO3S?!%;W$!#5U&?!$Lu&S?ZQ>BO2S?!}=$\O2S?]O2S?^O2S?_O2S?!}+$aO2S?!}p$!~;$dO2S?!~p$fO2S?gO2S?hO2S?iO2S?jO2S?kO2S?lO2S?mO2S?nO2S?oO2S?pO2S?qO2Q>xQ>yQ>zp!#S/+4!s;$~Q?q!s/${Q>}p!#p3+!sD$?2Q?p!s/$0Q?!u[$!$7]%!sD%5Q?o!s/$3Q?4p!$XD%!sA%8Q?n!s/$6Q?7f{fz!s>&:Q?m!s/$9Q>rfwfv!s>&=Q?l!s/$;Q?<fsfr!tm&bQ?k!s/$`Q>afofn!s>&UQ?j!s/$SQ>Tfkfj!sn&?Q?i!s>$VQ?>fgff!sV&3Q?h!s/$1Q>2fcfb!s>&6Q?g!s/$4Q>5f_f^!s>%=mQ?f!s/$kQ=lf[fZ!s>&pQ?e!s/$nQ=ofWfV!s>&]Q?d!s/$[Q=\fSfR!t-&dQ?c!s>$qQ>cfOfN!tv&@Q?bfM!s@$JQ?a!s/$HQ=IfIfH!sI&DQ?`!s/$BQ?CfEfD!s>&HQ?_!s/$FQ?GfAf@!s>&PQ?^!s/$LQ?O!s/$JQ?Kf9f8O4Q?Mf=f0O1Q?Nf0i243H48pB2124i253H46pB0125!sq&TQ?]Q?Qf<!sY%Sf0!sR%!sK%!sI$WQ?\Q?Uf8!sI%V!sI6YQ?[f!s1%ZQ>Bf3!v0$@Q>Af1f0O4!s$Ui263H47!t2$6i273H45!s3$7f0O!s0%5i283H4!tV%8!s=+7i293H42!s3$9!s=+8i2:3H38!s3$:f2O5i2;3H43!s7$;i2<3H40!s3$<f3!s[&9i2=3H31!s3$=!s[%>3H4!s7%>!sr&1!sT&<!sM/?3H39!s7$?i2@3H3!w>%@!sT+:!sT/A3H3!uc%Ai2B3H3!uL%B!sT+@!sT/C3H3!s=%Ci2D3H3!u;%D!sT+B!sT&!us'Di2E2H!uT%E!sj%F3H3!vB%Fi2G3H2!t{%G!sj+=!sT/H3H3!se%Hi2I3H2!t{%I!sT+G!sT/J3H2!w/%Ji2K3H2!sJ%K!sT+I!sT/L3H2!v;%Li2M3H2!uD%M!sT+K!sT/N3H!z9&Ni2O3H2!wR%O!sT+M!sT/P3H2!u\%Pi2Q3H1!u\%Q!sT+O!sT/R3H2!u\%Ri2S3H1!u\%S!sT+Q!sT/T3H1!u\%Ti2U3H1!sJ%U!sT+S!sT/V3H1!u\%Vi2W3H1!u\%W!sT+U!sT/X3H1!u\%Xi2Y3H1!u\%Y!sT+W!sT/Z3H1!u\%Zi2[2H!u[%[!sS+Y!sS/\3H1!u[%\i2]2H!uZ%]!sS+[!sS/^2H!uY%^i2_2H!sH%_!sR+]!sR/`2H!uW%`i2a2H!uV%a!sR+_!sR/b2H!uU%bi2c2H!uT%c!sR+a!sR/d2H!uS%d!s+$2!sL+!0_j$Ef1O5!#<o$fdO2f0O6Q1!/t,61RfGO!0CJ%fF!s0%!/t5-1Rf@!sF+>!sF&!#aE$Rf;!s@+:!s0+9!s0+8!s0+7!s^&!/tQ,1Rf!0BW%!/tU5!#Cr/feO2Q!/ym+!sG$^!s+$X!s+$YQ1Rf=O!0;$U!-\u1!0MZ6Q3\O4S?rO1S?!#V>%?s!#[,8Q!sL%!#V2%?t!#Fi$!0A^6!sz%uO2S?vO!#[=9!st&!,]D%?w!#[7-!0Lh7!s{%x!w:'!0Lh63\!0Fk3?!#WT%?u!uK5!0Lh7!t5%!/%C%?!'$A-!0Lh8!tB-!0Lh7!tb6!0Lh5!tD%!&%R%?z!#\G,!0Lh8!tD1b!sFBc!sFBd!sFBe!uLHf!uL:!+nr%?{!uL/!{e%h!sY8!#LV'!sZ$!#^ZD!0Lh8!tq7!#Q%,!0Jc6!t~%|O3S?!&o$%?!&o$CQ!sV%!&o%%?~Q!{Y1!#Q'6!sY%@!%1R%@!%1R3Q?!'Uw:!u'84!0K{@34O4S@1O!#_U9!|$$!#_S<!0K{6!t@$!#QI1!}h84O!0Kx%@!-Ei<Q!ti$!#5R-]!tW:}!tWF@!$Iu<!t74!#OS;!0Kc6!yd$3S@!-E;2@!0qx,!0Kc6!zD%O2!s$SepB01!#@t%2i2e6g_strm!s6$ei2f5g_msg!s5$fi2g5g_err!s5$gi2h6g_seek!s6$hi2i6g_skip!s6$ii2j7g_reset!s7$ji2k:!t,$ategy!s:$ki2l7g_level!s7$li2m6g_pas!s[%mi2n5g_eof!s5$ni2o7g_star!sF%oi2p7g_again!s7$pi2q5g_how!s5$qi2r6g_jun!tt%ri2s8g_direc!sh%si2t5g_ou!s5%ti2u4g_!st&ui2v6g_wan!sD%vi2w6g_siz!vW%wi2x!t}$th!s6$xi2y4g_f!#?3$yi2z6g_mod!sT%zi2{3g_x!s3${i2|!v^$l!uQ%|!07>Nf1f0OHi2}1gn3000112}0101H112|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e!t0$2Q!17R4!#Zb5f2f3O5O4!yc2~1!xB%~!s+$}o").
Qed.

(** After a round: [x.pos] and [skip] moved, the ghost seek with them. *)
Lemma zr_ok_skip : forall (g : G) p v, gz_ok g -> - POS_MAX <= p <= POS_MAX -> 0 <= v < 2 ^ 63 ->
  gz_ok (set_skip14 v (set_pos p g)).
Proof using. ltac2:(KReplay.run1z (kr_t_UGzZero ()) [] "#2$bp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000S10p,3ptrp,2DSp,2ISO3g001>S11Q11g001\S12!sK3f2O4g002nS13g003IS14g00<[S15g00=8S16O1f2O2Q14f2Q16O!s2$3Q!sN$3eS17f2O2g004CS18f!s0$_S19g005<S1:g005ZS1;g006?S1<O1O1S1=Q!s@$9=S1>Q!s%0!sG$!sK%?O1S1@O1O2S1A!tF%!u\4!tY$3Q14Q17g006dS1Bg0082S1C!uc40O4S1DO1S1EO2Q18Q1EQ19Q!t\$Q1?!t8%F!uX+!s},9bS1GQ!sa%H!v&$Q1Hg00;0S1IQ1=g00;MS1J!t@9KO2S1L!s}25Q16O1g00>LS1M!t&&N!t&&N!w/,g00?YS1Og00@lS1P!t19QO1!t#$Og00B:S1R!sM7!sJ&!uM&Q1K!u{&KQ!uk4:Q1;!s%'!wX&S1SO1S1Tg00CFS1U!tW9V!u8&V!sj1!s%5@!xV'!s$/S1W!tW+Og00DTS1X!uA>Og00EdS1Y!ueEg00G1S1Z!u,9[!v%&[Q!z$'!t+&H@S1\!tPBIMS1]!sJBJ[S1^!sJBKjS1_!sJBM<S1`!udHNKS1a!ud9b!ud&b!ud,g00OYS1c!#32$P3S1d!sb7g00QAS1e!sM%QaS1f!sm$7O2!yi$:!yE$n010!s#$20000O3!u4+R>S1g!u4HSKS1h!sJ,g00TXS1i!uF9jO3S1k!uK&k!~1-!z%%S!yq%lO1S1mO2S1n!~A6UfS1o!t#,Q!s{%p!{5&pQ!}w1!s^,W4S1q!s^4r!t[&rQ!t;%g00XBS1sQ!w$$Q1Qg00X[S1tO3O1!sr$!sj0!u^51O4O3Q1I!uP$J!sE7S1uO2O2pB1000!tx&!t>+KQ17!t9%!xP&YjS1v!s1%[6S1w!sx%g00\DS1x!tM8!uu$IQ!xk$Q1fQ!#4:51O4Q1tO2S1y!xz'Q1=!x}1Q!tv$3!tv%!z8%]PS1z!xI7!u5'v!s+$!ts,^_S1{!tsFy!xw'!zS4!tT6_lS1|!s]$!zK%8Q17f!vh$8f0!#4}0l!#4a'2O2i201cpB0120S1}g00`MS1~!tz+`jS20Q11O1g00aJS21!{g83S22!|8&8!ug&2!uC$mO2!|K%bXS23!|K9O2!s$S!{+/Q1BQ!#;t4g0106S24!s>3!xo+f5!~VAS25g011FS26!u+45g012VS27!s@46f1O5O5O5S28O4S29O1S2:!|]%2:!#:H47Q1GQ!sL%;!}c%2;!|6<Q!sz%<O2S2=O!#=#6Q1M!st&>!st&>!#A'-O!{\6!s{&?!#7L&Q!#<l4!sI$!#<m12<!uK&<!uK5TQ!#<N4!t5&@!te&@Q!#;r-Q!#;m4!tB/OQ!#;i4!tb7!#;e4!tD&A!tz&A!#;f/Q!#;a4!tD2]!sFB^!sFB_!sFB`!uLHa!uL:B!uL&B!uL/!#3x$d!sY8!#5S+2B!#;;HQ!#;64!tq8!#;2,!#8M5!t~&CO3S2D!u'&DQ!#:f4Q!#:a/!sV%E!yG&EQ!{Y1!sY+q!sY4F!t1&F!t1+!#9?&2?Q!#:RKQ!#3B>6!#3BBGQ!#3=56Q!#3857f2!#38&H!#;l?Q2HO4S2IO!#;m:2<!#;m/!#9n1Q!#;^4!sx$O!#;_D!sN$!#;`$2J!#;`<!ti$!#:2+Q!#;[4!zD&!tl8{!tlF2J!#;X<!tL4!#;S$}Q!#:k&Q!#:f%Q!#:a4!{:%3S2K!#:b2KO!#:b'Q!#:]4!{r&O2!s$Si211HpB1121f5!s|%g00gU!u%$1g00hb!u'1O2S2L!sD+iBS2M!sG%O1Q!s1-1!s%Hg00jQQ2LO1g00k3!uF,O!#<GG0lCS2N!{/4GfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OKS2OO4S2PO1S2Q!}j&Q!#;i:!sL$R!~k&R!|3>!sz$SO2S2TO!#;i;!st$U!st&U!#;iD!s{$V!#;i?O!#;i4S!uK&S!#;iJ!t5$W!te&W!#;iDO!#;iAO!#;iG!tD$X!tz&X!#;iDO!#;iAO!#;iAO!#;iAO!#;iAO!#;iG!uL$Y!uL&Y!#;iGO!#;i/Y!#;i]O!#;iT!t~$ZO3S2!#T|%2[!#;iD!sV$\!yG&\Q!{Y1!#;i8!sY$]!t1&]!#;i4V!#;iN!~d5H!~fQOKS2^!#;=A^O4S2_O!#;=;S!#;=S^!#;=I^!#;='`!#;==_!#;=DO!#;=N!tl42`!#;==_!#;=^O!#;=$a!#;=2aO!#;=@O!#;=Xg00mQS2b!zZ-BfGO1!zL%!s2%!#6&%S2c!{'1G!sO'4!s2&!yH%fCO2S2d!sY%e!sY-!#8<'!s^-!s2$!#8<-!sQ+FO1S2ff!#Di$fF!tS+g!sM,2ff!#eN$fE!sE$S2hO2S2i!tu/!t\%jQ18fC!sK&kO2S2l!sK-TfB!t]$fB!#8/%S2m!t40?!t4%?!tS+n!sE0=!sE%=!sE+o!tP0;!sE%;!#5H%S2p!sd0!#QB$f!#QA&S2q!sE09!sE%9!sE+r!sE08!sE%8!sE+s!sE07!sE%7!sE+t!sE06!sE%6!sE+u!u005!sE%5!#7R2f4Q25!z`&!sq'3!sR%3!sq+v!sq/!#6l/f1O3S2w!sW$Q2w!#5H%S2x!sX1o!sX3y!wl$Q2yQ!yu'z!sX'!s[+q!s[3{!t5&{!#6W2fF!#6V9f2O3S2|!{4&DO2S2}!#5@+S2~!t=$!sl'C!#5B>fB!tv$30!#5/-fG!#4q$31!#4q;fD!#3J+S3!w?%z!#5d9!tE7!wu&!tB'31!#4];!t8%S3!#4_FfDO3S34O3S35!sO$!#4L&34O!#4L$S36!y$,!#W6$f!#W5&S37!s,%8O2!s$MQ13Q!#4#$!#3R5fe!y$$fe!#3H%S39!sP$g!s+$!~f$!~G%!~-%!}m%!}T%!};%!|z%!|a%!|H%!|/%!{n2d!u@%d!}x'3:!sB$!w@%!xD'd!#Q8A3;Q3;O3S3<!t0$!|,$!{Y%!{,%!yn%!x[=!#R[43;!#R26d!#R26eQ2^!#R3%3=O4S3>Q!xa'S3?Q!wZQO2Q!#8Z4H!#8Z,HO1Q2}O!#7z3!#8M%!sQ,!s2$!#8M32ffG!w8%G!#7Y$3@O2S3AQ!xJ+!w`+DO2S3BQ18fD!sQ&C!tC0Tf!s6$4fC!#I2-!t4'@!t4%@!z`+D!sE0>!sE%>!sE+E!tJ0!{F,A!t$4!#8B+!sa&FQ!z,>!sy+!#76+!#6o15Q2G!#6o1!}&$8f4!t1&!sn/!#6l0!~>$!vo%Q3G!#FAB!sU%!#z3%3H!x62!sX'2|!sv%2|!#6U3G!#6U:3O3S3I!#6U%EO2S3J!#Do8fD!#6R?C!vp%K!#6R/H!#6R%L!#6R<E!#DDD!#Gd4I!#GfPOKS3M!#7<'!#8F-3L!#7&<E!#D`IfEO3S3N!#DJ13NO!#DJ%2oO2!s$QQ2b!}S-fgO2S3OQ14fg!}L$S3P!y?1BfI!#DK,I!#DK'!sL1G!sL'4!s2&Q3J!sL-3OQ3PO!|?1!z/$8fH!|?+Q!sP$A!t#/!yK%RQ2h!t?0TfD!t:$fD!~B7!#h8$fA!t#+SQ1!#8Y&!t#+!#CH+!#8/%T!tL$7!s+$!}q:!sc+f!sc%f!sc$S3UO2S3V!sE$!#8o0f!#8oBWQ3W!~C2!#B`+!~CB!|k$!#V1%3X!~CD!sU$Y!wi%3Y!we1!sX+3I!sv&I!~C4H!~C;!#PG'f!u#$!~=8E!~=@D!t8%!~:-I!~:&Z!~:=F!~:E!#<-5W!#<-6f!#<-6g!~z7J!~|QOK!#<p$!~},!#4q,3Z!~}=F!~}KFO3S3[!~}3[O!~}&3EO2!s$SQ!~m%h!~m$!#34&7fhO2S3\Q18fh!{]&]!z'1BfK!#3/,K!#3/;K!#3/,K!#PQ'GO2S3^!sV2!#4R%i!sV$fi!#>u6J!t@$fJ!~K+_!sE0!{6%fI!#>i%`O2S3a!t`/!tG%bQ3@!tH0T!#Q=$4fF!#3h6CO2Q2kO2S3cQ13Q3!$8R/!#PJ,!#=i'!#?-$!#E^$!#3j413Q3\Q3]!t4&!#3J0h!#3JBdQ3d!xo%!#?A0!#3405O3S3e!we%3e!#34C!sU$f!wn%3fQ!w`1!sX+q!sX3g!t/&g!#3E3J!#3E:6!#3E'HO!#3E:G!#3E?!y|&!#3E,K!#3E%h!#3E<H!#3EWd!#3E6h!#3E6i!#3E6LfK!#3IN!#3E3!uo2E!uo13h!#3W<H!#3WJHO3S3i!#3W2!}8$mO2Q3DO2!s$SQ!#3=$i!#3=%j!#3Z'Q1BfMO1O2S3k!#3=%M!#3=%S3!#ZM&3kQ3l!zi3G!s^%!#3L%M!#3L'IO2S3mO!#3L7k!sV$fk!#3L6L!zv$fL!tJ&nO2S3o!sH0!$@8$f!$@7$S3pO2S3!#ZU,17!tJ%rQ3`!tK0T!#@v$4fH!#3O,!#Q_$3!#Mh/!#@E,!#?x%s!sK$DQ!#@K'!#3L4!sc+j!sc%j!sc+!~i%!#3Q0j!#3QBuQ3u!#3Q%!#\b,!#3Q27O3S3v!t?$Q3v!#3QC!sU$w!ws%3wQ!we1!#3Q7!sX$x!t/&x!#3Q3L!#3Q:8!#3Q'JO!#3Q:I!#3Q?HO!#3Q2M!#3Q%!$9D<!t;$!#3QTu!#3Q6j!#3Q6k!#3Q6NfM!#3UN!#3QBG!uo13!$:U<!ue4!#3Q;JO3S3z!#3Q2zO!#iM&!|i'!$/j$fB!#=Y'{O2!s$SQ!#3H'N!#3H%Q!#iY/GfO!#37,O!#37'KO2S3|O!tE$}!zP-!#Wa+!s^,!s2$!#3D6N!u7%N!u7+~!sE0M!sE%M!#3A$40O2S4!#tG/!tT$42Q3pO2S4!|#/T!#@n$4fJ!#hv&44Q!#M<'!#in'!#id'!~[%45!sJ${Q!#@&'!#3L4!#L^$!{z%<!{U,=!#voF!#@J$1!~{89O3S4!#W{$Q46!#fg&4!#4\/!~~1!sX$8!w&%48Q!wT&49!sX'!#3%7!s[$!$=&%4:!#3%3N!#3%::O3S4!$=4%fLO2S4<!#fg,4=!t=$!sl'K!#32?J!tv%>!#35/O!#35$4?!#35<L!#fg,4@!t?$!#W>GPfO!~TOOKS4A!~M;IO!~M04?!~M=!t}$S4B!~PGLO3S4C!~P24C!~P4DO2Q3CO2S4D!vc%!#KmM!y&1B!}V'8!s2&!#K;,!~/6f!tU$4fm!}}-!}d%!}H%!}3%!|r5!|`G!tc'fl!~N%l!$$~4!y<'l!#<wA4FQ4F!|z/!|N%!{z%!zc%!yP=!#9b44F!#9b6l!#9b6mQ4A!#8x'!xc+4!#PUQQ!#6J9P!#6J,P!#6J8O!v[%O!#6'%GO2S4HQ!wm+!w'+!}r$IQ3n!y$0T!#C-$4fK!#BL,!#\G$!#gm'!#gc'!#N\+!#O+$!xL:!tA+!#gC+!#f%1=!xH,>!#6>G!#5d1h!#4O2!#R3$Q4J!#B;C!sU$!uj%Q4KQ4<!sU/!sX'4!#hj$Q4;!#6#3O!#6#:;O3S4L!#6#%MO2S4M!#B09L!#5|?KO!~?$N!#5|/P!#5|%O!#5|<M!#f9VQ!#5{POK!#5v'!#7m-4O!#5d<M!#A3JMO3S4P!#5a2PO!#f6&iO2!s$O!#MJ,GfQO1O2S4Q!s8$!s5$Q4!wi$R!y?1B!sP%!#5s%QO!#Z014QQ4R!ys0!#5{%o!yf$fo!}V7!u8$8fP!}V&SO2S4T!st$H!tK/!yI%UQ40!t/0T!#N$$4fL!}V/aQ1!#fw,3RQ!$'f$!#@[%V!t+$!}G$!}_;!tD+!~l$8fn!sc+W!sB$!#6|0n!#6|BXQ4X!#Lu%!$'^/!}`1!|0$!$:;%4Y!}`D!sU$Z!ut$Q4Z!ww$O!}`5!#Q?$Q4L!}`4P!}`;<!#Ld'NO2S4[!}]:M!}]@!$b9%!}Z-Q!}Z&\!}Z=N!#LgV4X!#:'6n!#:'6o!~B7R!~DQ!#Lg3!#49-4\!~H=N!~HKNO3S4]!~H3]O!~H'gO2!s$SQ!~:+RO1Q4[!#L</!#<=+S!#<=,S!#<='S4^!yj,2ff!~A$8fR!#Kd&4!#dP0!$I+$f!$I'$S4`O2S4!#dP0OO2S4bQ!#<z$!#WZ-T!#Lh$4fN!#Kd'dQ13Q!#Xg$!#e>'3bQ!#}o$!}J&eQ1!$'80!~;6!#p~$!zw$@!zR,A!#<LF!#=L0!}j1=O3S4!#qt$Q4f!#Kd'!$#H/!}m1!sX$h!}m&h!|w&!v0$i!sb%j!sb'!se+q!se3!$m-%4k!~34R!~3;>O3S4l!t=&PO2S4m!#Kn-!uY%!#=[,!~9>N!tv%o!~<0S!~<&p!~<=P!#Kn-!#^%$!#<sGTf!}[POKS4r!#Kn:!#5{%!}f+p!}f=!t}$S4s!}iGPO3S4t!}i3t!}i'3Q!vQ%uO2!s$I!xn1B!}O'8!s2&!#oo9!}u,!s2$Q!yh%!sL-!#<}%q!|s%q!#<},!}z%!}^%!}I%!}05!|vG!t]'fp!~d%p!#Kz<p!#;|BvQ4v!}8/!|d%!|-%!zo%!y\=!#8u5v!#8u6p!#8u6qQ4r!#Kz+!xo'!x+M!s$%Q!#651!$UO$f!$UN$S4wO2S4xQ!wB+!vX+!}S$yQ4!$Yo0T!#L7$4fO!#@w-!#f8$!sf1!$%=+!#KV+!$4f,!x$5!s`+!#^v+!#KV1A!w|,!$gJG!#A{0!#600>O3S4z!t8$Q4z!#@tC!sU${!uq$Q4{Q4!#fk74!#S$$Q4l!#5g3S!#5g:?O3S4!$B@&QO2S4}!#@w9P!#5d?OO!~9$~!#5d/T!#5d$50!#5d<Q!#KVVU!#5cP!#KV-!#7U,50!#5L<Q!#@4JQO3S51!#5I151O!#5I&aO2!s$M!$2b0Q1MfUO1O2S5!#?t&U!#?t%!y?1B!sM%!#5o%U!#5o;U!#5o,UO1Q4!$>W8fs!sL$fs!#Kn6T!t6$fT!}u%53O2S54Q13Q4!$JR/!ya$55Q4!#ql2P!t&%P!}u-!#[i$!#rT'3rQ!$#@$!#@e$56!s;$!$43,!}w5!tD+!%&{$fr!sc+!#Uh$!#6p0r!#6pA58Q58!}x&!$#h/!}x1?O3S5!$Oz$Q59!}xD!sU$:!wF%5:!wB2!}x+!$=c%4!$=c4T!}x;@!#Kn'RO!#qT:Q!}r@P!t8%!}o-U!}o&;!}o=R!#KkV58!#9t6r!#9t6s!~W7V!~YQ!#Kk4!#4N,5;!~]=R!~]KRO3S5<!~]3<O!~]'_O2!s$SQ!~L+V!~L'!#Kk'2ffV!{I%V!#K=&5=!yX,2ffU!sE%U!}V&>O2S5?!yz/fSO2S5@Q4wO2S5!$=l-T!#LA$4fR!#K=&5BQ1!#W$&!#pi'4!t/$K!|q+CQ!#<k'!#Vp%!}b44!$<s+fD!y|,E!#<3G!$LN1!}9/AO3S5!${|%5!${|&S5!#g]/!}<1!sX$!$3I$Q5F!|F&!v0$G!sb%!#Yd'!se+q!se3!$<z%5!$<z4!$gF:fBO3S5J!t=&TO2S5K!#K=,5L!t=$!#=B,!}c>!~C$S5M!}f0W!}f&N!}f=T!#K=,5O!t?$!#<ZGXfW!},OOKS5P!#K=:QO!#3o/5N!}8=!t}$S5Q!};GTO3S5R!};3R!};+o!vQ%SO!}4FO!#<J3W!#<J,W!#<J;W!#<J,WO1Q!yf%!sL-!#<J%u!|q%u!#<J,!}x%!}\%!}G%!}-5!|tG!t]'ft!~b%t!#K;<t!#;IBTQ5T!}6/!|b%!|+%!zm%!yZ=!#8E5T!#8E6t!#8E6uQ5P!#7['!xm+!x&K!s$'!vr'=!v60!}/$UQ53!w_0T!#KY$4fS!#?z-!$K=$!#p&&4IQ!$45$!#Jj+!#Ox$!wW:!tA+!$jS+!#Jj1E!wS,F!#5]F4!#Jj=BO3S5!#8f$Q5V!#?pC!sU$!$|8%5WQ5KO!#?p55!#p:%5J!#5<3W!#5<:CO3S5X!#5<%UO2S5Y!#?v9T!#59?!x[$S5Z!#59/X!#59%[!#59<U!#JjVY!#58P!#Jj,!#7&-5[!#4y<U!#?3JUO3S5\!#4v2\O!#4v%4!$s\M!#Jh%2ffXO2S5]Q18fX!#>R%^!y11BfY!#58,Y!#58;Y!#58,YO1Q5YO!#587!$9I$fw!#J\05]Q5^O2S5!#dT0!zE$8fW!ti&`O2S5!#dT0!y^$bQ5>!t:0T!#KO$4fT!}k/!#Z>$!#=Y&4UQ!$2=$!#@7%!#Z>$!#V&$!}t:!tD+!$<5$fv!#6A<v!#6ABdQ5!$Iv&!$u^/!}r1!|B$!$Iv%5!$IvD!sU$!$Iv%5f!wJ2!}r+!$V|%5X!}r4X!}r;D!#Jd'VO!#Jd:U!}l@!%&>%!}i-Y!}i&g!}i=V!#JdW!$Ie7v!#9E6w!~Q7Z!~SQ!#Jd3!#4H-5g!~W=V!~WKVO3S5h!~W3hO!#@O&~O2!s$SQ!~R%Y!|g&i!#Jb/YO2Q5iO2S5j!{\0WO2S5kQ!}=%!$}-0!%`L$fV!#J9'mQ!#UK'!#o>'4bQ!$,:$!}$&!$1<$!$1~,!}45!#U5$!yv%H!yQ,I!#J9G!#<Z/!|f1EO3S5o!{n&o!#J9'p!sX1o!sX3!#g:$Q5q!{s&!v0$r!sb%!$bJ'!se+q!se3!#BX$Q5t!}/4Z!}/;FO3S5u!t=&XO2S5v!#J9-w!t=$!#<i,!}8>!}p$S5x!};0[!};&!$GO=X!#J9-!$}_$!#<%G\f[!|ZOOKS5{!#J9:UO!#3D/5!$Fg=!t}$S5|!|hGXO3S5}!|h3}!|h'4T!vQ%!|oH!xj1Bf[!#;},[!#;};[!#;},[O1Q!yd%!sL-!#;}%!%&1$fy!#_[6Z!t6$fZ!#UJ&6!ul$!}s%!}^%!}E5!}3G!tv'f!$O;$fx!}p$S61O!#;86x!#;8A62Q62!}P/!||%!|F%!{/%!yt=!#84462!#846x!#846yQ5{!#JS+!y/'5!#65QQ!#5d1XO2S63Q5^!wu0T!#@B$4f!%Dr-!#d1%!vs'4yQ!$1B$!#>{'!$;r-!wT5!tA+!$dd+!#JM1!~/-J!#5qG!#@]/!#5q0FO3S6!$zR$Q64!#?YC!sU$5!uj$Q65Q5vO!#?Y6u!sv%5u!#5P3[!#5P:GO3S66!#5P%YO2S67!#?_9X!#5M?!#:/$68!#5M/\!#5M$69!#5M<Y!#JMV]!#5LP!#JM-!#7>,69!#55<Y!#>tJYO3S6:!#5216:O!#52&!#n9K!#JK+[O2S6;Q18f[!#>w$6<!y/1Bf]!#5L,]!#5L;]!#5L,]O1Q67O!#5L7!#u%$f{!#5L6\!t6$f\!tX&=O2S6>!sH&6;Q6<O2S6!#cb0!y\$@Q5i!t:0TfX!t5%X!}i/!s`$!#nt'55Q!$0|$!#@I$6A!sD$!$<0,!}r5!tD+!#wm$fz!#JK<z!#69BBQ6B!}p&!#Lm/!}p1!|@$C!wE%6C!}pD!sU$!$}$$Q6D!wJ2!sX'6!$Uk%66!}p4\!}p;H!#JK'ZO!#JK:Y!}j@X!t8%!}g-]!}g&E!}g=Z!#JKV6B!#9=6z!#9=6{!~O7^!~QQ!#JK3!#4F-6E!~U=Z!~UKZO3S6F!~U3FO!~U'!#n1V6;Q6=!$`$-!~h%G!|s&!$Dq-T!#?t$4fZ!#J%&6IQ13Q!#Te$!#n&'5@Q!$'l$!|^&JQ1!$0,1!|j4!#TO$!yT%L!y/,M!#;6G!#<6/!|D1IO3S6!&-P%6K!#J%&6LQ!|G<!sX$M!|G&!#[+$=!v0%!$7[$6OQ!|T2!|,0!se$!$H_$Q6P!|e4^!|e;JO3S6Q!t=&\O2S6R!#J%,6!#z&$!#<E,!|n>!}N$S6T!|q0_!|q&U!|q=\!#J%,6!#ql$!#;]G`f_!|8OOKS6W!#J%:!#Wz%!|C+U!|C=!t}$S6X!|FG\O3S6Y!|F3Y!|F'54!vQ%ZO!|=E!xh0Bf_!#;Y,_!#;Y;_!#;Y,_O1Q!yb%!sL-!#;Y%}!|m%}!#;Y6^!t6$f^!#;Y%!zQ$\!sH0!%\l$f]!sH&]O2S6^Q13Q!}{%!}b5!}PG!u='f!$$,$f|!#;0<|!#;0B_Q6_!}j/!}>%!|`%!{I%!z6=!#8+5_!#8+6|!#8+6}Q6W!#7B'!yI+!x^G!s$/Q!#5c1[!wt%[!#?@-!#X#$!#n:&5UQ!$/W$!#J'+!$:N,!w95!w3+!$n}+!#J'1M!w5,N!#5sG!$S4=JO3S6`!t8$Q6`!#?9C!sU$a!uj$Q6aQ6RO!#?96!%n0%6Q!#5R3_!#5R:KO3S6b!#5R%!zt$c!#??9\!#5O?[O!}|$d!#5O/`!#5O%e!#5O<]!#J'Va!#5NP!#J',!#7@-6e!#57<]!#>TJ]O3S6f!#542fO!#54&?O!{CF!%8f-!wJ$gQ6!%8\3a!#5D,a!#5D;a!#5D,aO1Q6cO!#5D6p+01!&-6$!s0$!#5J6!z[%f`!#XK'h!sE0_!sE%_!#5G%iO2S6!#Tv&!u6$!tD0T!#Jt$4f\!}g/!#Y?$!#HG&5bQ!$/h$!#@I%kQ!#U8+!}p:!up'f~!t\%~!#5w<~!#5wBlQ6l!x6%4!%oM<!|>%m!wO%6m!}nD!sU$n!wX%6n!wT2!}n+!&CD%6b!}n4`!}n;L!#J%'^O!#J%:]!}h@\!t8%!}e-a!}e&o!}e=^!#J%Wl!#8{6~!#8{5!zK%!~P6b!~RQ!#J+4!#4G,6o!~V=^!~VK^O3S6p!~V3pO!~V'=O2!s$S!|E$[!#J+,T!#?^$4f^!#Ii'!#=Q$!$-1$!||'5kQ!#wq$!|F&rQ1!$-[1!|R4!#Sm$!y<%P!xo,Q!#:tF!#;t0!|+1MO3S6s!{4&s!#Ii'!%A~1o!sX3!$0k$Q6!#kU&_O2S6v!sb%wQ!|<2!{m0!se$!%51%6!%514b!|M;NO3S6y!t=&`O2S6z!#Ii-!$Uc$!#<',!|V>!}6$S6|!|Y0c!|Y&}!|Y=`!#Ii-!#Cu$!#;CGdfc!{uOOKS7!&HF:f]O!~b06}!|$=!t}$S71!|'G`O3S7!&Fz272!|'+_!vQ$73O!{xC!xf0Bfc!#;I,c!#;I;c!#;I,cO1Q6vO!#;I:!%td$!s0$!#;I6!#7>$fb!#;&$74O2S75!sH0aO2S76Q18fa!sK&7O2S78!tb/!{5$79Q6!#^\%!}{5!}iG!st'p+01!%@i$!s0$!#;7;!sD&!#;:?7:Q7:!~4/!}`%!}&%!{k%!zX=!#8647:!#865!tV%!#898BQ70!#7O'!yq+!y-E!s$1!vo'>!s+$!zY%3Q63Q!$0J$!v>+!#N<%!w+:!wt+!$m6+!#Iu1Q!~=,R!#6#G!#@1/!#6#0NO3S7!%#m%7;!#?,C!sU$<!{<%7<Q6zO!#?,6y!sv%6y!#5^3c!#5^:OO3S7=!#5^%!{3$>!#?39`!#5[?!~0&?!#5[/d!#5[$7@!#5[<a!#IuVe!#5ZP!#Iu-!#7L,7@!#5C<a!#>EJaO3S7A!#5@2!}V$mO2Q5jO!{#G!#Is%Tf`O2S7BQ14f`Q1WO2S7C!y'1Bfe!#5Z,e!#5Z;e!#5Z,eO1Q7>O!#5Z:!#hw$!s0$!#5Z6!%w`+FO2S7DO2S7E!sH0cO2S7FQ18fc!sK&GO2S7!#S[0!yr$IQ77!t,+7BQ7!%sq%!#Xx%!#cJ&6@Q!$/i$!#@_$7JQ1!#U4'!}z:1!#5t,!#ko$!s0$!#5t?C!#5tBKQ7!&F{%4!#m3=!|Q$!%$6%7L!~%D!sU$!#cj%7M!w_2!sX'7!%jm$Q7=!~%4d!~%;P!#J0'bO!#J0:a!}{@`!t8%!}x-e!}x&!$QV=b!#J0V7K!#8x9C!#8x9D!~f7f!~hQ!#J33!#4]-7!$R2=b!~lKbO3S7O!~l3OO!~l&60O2!s$SQ!~m%a!~m$Q2bQ!#Sk$6!$D;&6GQ!#y+$!|:&PQ!#;K'!#Se%!|F4!#S_$!y#%T!xZ,U!#:rG!&3$1!{o/QO3S7!#\q%7!#\q&S7!%6C1o!sX3!$O+$Q7S!z|&cO2S7!$2>$7UQ!|#2!{X0!se$!$MV%7V!|84f!|8;RO3S7W!t=&dO2S7X!#Is,7YQ!|A/c!|A@!|y$S7!$La0g!|D&!$La=d!#Is,7!#gp$!#;AGhfg!{]OOKS7]!#Is:aO!~M07!$Ly=!t}$S7^!{kGdO3S7_!{k3_!{k+>!vQ%`O!{^A!xd0Bfg!#;=,g!#;=;g!#;=,gO1Q7!&RN8p+01!$b'$!s0$!#;=6!%z1+!#^<$7a!sE0!$Ip$fe!#;7%bO2S7!$z+0!{,$dQ7G!tN0T!#Jr$4fb!#^F,!~1/!}wG1!#;3,!&B]$!s0$!#;3?!$f2AS7eQ7e!~B/!}n%!}8%!{y%!zf=!#8/5e!#8/9E!#8/9FQ7]!#J%+!z#'!y<C!s$3!vi'!#qR,17!$-O,!v?+!#?R$!w,;!s`+!$k{+!#J&1U!~L,V!#66F!#@40!#660RO3S7!%6C%7f!#?#C!sU$g!y\$Q7gQ7XO!#?#6!$TO$Q7W!#5m3g!#5m:SO3S7!%79&eO2S7i!#?,9d!#5j?cO!|?$j!#5j/h!#5j%k!#5j<e!#J&Vi!#5iP!#J&,!#7[-7k!#5R<e!#><JeO3S7l!#5O2lO!#5O&^O!z~E2bQ76Q7!%R/1Bfi!#5U,i!#5U;i!#5U,iO1Q7!%5X8p+0!'4b%!s0$!#5U6hO2S7mQ!&$+$FO2S7nO2S7!%qz0!%z<$fg!sH&pO2S7!$AN0!y\$rQ7b!tT0T!#Js$4fd!#5[,!#Y&$!#mY-!#|=$!#@f%s!s;$!#U9$!}r:1!#5m,!&<[$!s0$!#5m?G!#5mBtQ7!%:w%!$w50!}y1!|I$!$B%%7u!}yD!sU$v!wq%7v!wm2!}y+h!sv&h!}y4h!}y;T!#Iz'fO!#Iz:e!}s@d!t8%!}p-i!}p&w!}p=f!#IzWt!#8q9G!#8q9H!~^7j!~`Q!#Iz4!#4U,7w!~d=f!~dKfO3S7x!~d3xO!~d'\O2!s$S!~q$4!~z$!#b7&79Q!#v{$!|,&yQ!#;='!#SS%!|94!#SM$!xr%X!xM,!&fQG5!#R^=UO3S7!%:p%7!%:p&S7!%AF/!{e1!sX$|!{e&!%9z&gO2S7}!sb%!$-{'!se+q!se28!{<$8Q80!|'4j!|';VO3S8!%tW&hO2S8!|1-S8!t=%!#;l,!|4>!|l$S84!|70k!|7%85!|7=h!#Im,8!$_$$!#;+Glfk!{POOKS87!#Im:eO!~@085!{[=!t}$S88!{^GhO3S89!{^289!{^+h!vQ%:O!{O?!xb0Bfk!#;<,k!#;<;k!#;<,kO1Q7!%:}8p+01!%xL$!s0$!#;<6!&'|+!#Ik$8;!sE0i!sE%i!#;6$8<O2S8!$zH0gO2S8>Q7p!tN0T!#Jl$4ff!#;6-HQ!#;<'!}uG1!#:|,!%-H$!s0$!#:|?!$edAS8?Q8?!~@/!}l%!}6%!{w%!zd=!#7x48?!#7x9I!#7x9JQ87!#76'!y}+!y:A!s$5Q!#p}1!$-7+!#Ie+!#J5,!w#5!s`+!$`>+!#Ie1Y!~D,Z!#6-G!#?w/!#6-0VO3S8!&XF$Q8@!#>jC!sU$A!yV$Q8AQ82O!#>j58!|6&81!#5e3k!#5e:WO3S8B!#5e%iO2S8C!#>p9h!#5b?gO!|9$D!#5b/l!#5b%!$O|=i!#IeVm!#5aP!#Ie,!#7S-8!$O6=i!#>#JiO3S8!$O628!$O6'7!&`_CQ2bQ7FQ7G!xk1Bfm!#5M,m!#5M;m!#5M,mO1Q8CO!#5M:!%m;$!s0$!#5M6!%|O+FO2S8GO2S8H!sH0kO2S8IQ18fk!sK&JO2S8K!tb/!yZ%LQ8<!tT0Tf!%`|$fh!#5S-cQ!#5Y'13Q7!t%$a!#@\&8MQ13Q!$8~$!}p;1!#5e,!$P2$!s0$!#5e?K!#5eBNQ8!&Zy%!$gy0!}w1!|G$!%|F$Q8O!}wD!sU$!%Lm$Q8P!wm2!}w+!'?_%8B!}w4l!}w;X!#Ic'jO!#Ic:i!}q@h!t8%!}n-m!}n&Q!}n=j!#IcV8N!#8i9K!#8i9L!~\7n!~^Q!#Ic3!#4S-8Q!~b=j!~bKjO3S8!%?h28!%?h'75O2!s$S!~q$D!$7l%7dQ!#vU$!|#&S!s;$5Q!#S6+!|347!%lY,\!xG,]!#:UF6!#RA=YO3S8!%U\$Q8T!#I]&8UQ!{_<!sX$!'a4%8V!zi&kO2S8!$:'$8XQ!{l2!{E0!se$!%x^%8Y!{}4n!{};ZO3S8!#Zz$=flO2S8!%wi,S8!#aQ$!#;d,!|->!|f$S8]!|10o!|1&^!|1=l!#I]-!#>I$!#:|Gpfo!{JOOKS8`!#I]:!#VR%!{U+^!{U=!t}$S8a!{XGlO3S8b!{X3b!{X+E!vQ%cO!{G=!x`0Bfo!#;4,o!#;4;o!#;4,oO1Q8WO!#;4:!%vC$!s0$!#;46nO2S8!|f$n!#:j%eO2S8f!sK0!$Hp$fm!sH&gO2S8!$L-,17!{/%iQ8J!tT0T!#Jb$4fj!#;4-qQ!#;:'!}yG1!#:z,!&F'$!s0$!#:z?!$eDAS8jQ8j!~D/!}p%!}:%!{{%!zh=!#7v5j!#7v9M!#7v9NQ8`!#Ia+!z%'!y>?!s$7!v]'H!vc?!wi+!$_\+!#IE1]!~+,^!#5nG!#?Y/!#5n0ZO3S8!%z0%8k!#>LC!sU$l!{1%8lQ8[O!#>L6!#KO$Q8Z!#5M3o!#5M:[O3S8m!#5M%mO2S8n!#>R9l!#5J?kO!}w$!%z}0p!#5J%!%z}=m!#IEVq!#5IP!#IE-!#7;,8!%ze=m!#=aJmO3S8q!#5/2qO!#5/&!zhBQ2bQ7rQ!#xb$AO2S8!&ZP1Bfq!#5?,q!#5?;q!#5?,qO1Q8!yg3!#5?+!#E'$!s0$!#5?6!%yz+!#Wt%!'9O0!%;k$fo!#59%!xN$!'0C0!y\$vQ8g!tN0T!#JN$4fl!#59,!#XV$!#ll'7rQ8rO2S8w!s4$EQ!}k>1!#5D,!#G|$!s0$!#5D?O!#5DBxQ8!#eZ%6!%Le1h!|B3!$A+%8y!}rD!sU$z!wd%8z!w`2!}r+!$Z{%8m!}r4p!}r;\!#I@'!sX$!}l8m!}l@l!t8%!}i-q!}i&{!}i=n!#I@Wx!#8H9O!#8H9P!~W7r!~YQ!#I@4!#4N,8{!~]=n!~]KnO3S8|!~]3|O!~]'!%wvO!s$%Q7rQ3U!~w$!#_C$!#RS$!{s4!#RM$!xT%`!x/,a!#:8G!#Q^=]O3S8}!zL&}!#I$'!$rx/!{G1]O3S9!z7$4Q9!'/`$=foO2S91!sb$9!{T4!{,0!se$!'Dt$Q93!{e4r!{e;^O3S9!#Z=$=fpO2S95!#I$,9!#b`$!#;G,!{n>!uZ%97!{q0s!{q%98!{q=p!#I$,9!&^%$!#:_Gtfs!{2OOKS9:!#I$:!&'b%!u/'98!{==!t}$S9;!{@GpO3S9!%tY29!%tY'7!%jD$9!$bO;!x^1Bfs!#:e,s!#:e;s!#:e,sO1Q!yX%!sL-!#:e+!%t+$!s0$!#:e6!%}r+FO2S9>O2S9?!sH0qO2S9@Q18fq!sK&AO2S9B!tb/!{,%CQ8t!tT0T!&Ki$4fn!#:k-KQ!#:q'13Q8>Q!$$t$!#:/'!~-A1!#:o,!$@]$!s0$!#:o?!$dhAS9DQ9D!~Q/!}}%!}G%!|0%!zu=!#7k49D!#7k9Q!#7k9RQ9:!#7%'!z6+9!$htQ!vW'!v]:!wr+!$^v+!#I/1a!~3,!+3%G!#?H0!#5u0^O3S9!+=L%9E!#>;C!sU$!%y8%9FQ95O!#>;59!%H,%94!#5T3s!#5T:_O3S9G!#5T%!{1$H!#>A9p!#5Q?!}~&I!#5Q/t!#5Q%!'si<fq!#I/Vu!#5PP!#I/,!#7B-9!'t&<!te4!#56;qO3S9!'sk29!'sk'8!zb@Q2bQ7mQ7!&Kj1Bfu!#5<,u!#5<;u!#5<,uO1Q9HO!#5<:!%i-$!s0$!#5<6!wl$LQ!%we$FO2S9MO2S9N!sK0!$p$$fs!sH&OO2S9!'Ce/!yV%QQ9A!tT0T!#J&$4fp!#5<-!|&$!#l2'8LQ3jO2S9!$C>$o!s+$!#W_$!}e41!#58,!&Bv$!s0$!#58?S!#58BSQ9S!x4%!#wv0!}l1!|<$!#be%9T!}lD!sU$!'tC%9U!wf2!}l+!'Mq%9G!}l4t!}l;`!#I%'rO!#I%:q!}f@p!t8%!}c-u!}c&V!}c=r!#I%V9S!#8<9S!#8<9T!~Q7v!~SQ!#I%3!#4H-9V!~W=r!~WKrO3S9W!~W3WO!~W';O2!s$SQ7mQ8<Q2b!#R/&!{m4!#R0$!xN%d!x%,e!{DC!&cG%7!${C=aO3S9!#ig%9!#ig&S9ZQ!{D<!sX$!%:$$Q9[!zN&sO2S9\!sb%!%1{'!se+q!se3!#^c$Q9^!{b4v!{b;bO3S9_!t=&!zp$`!#H~-!$8:$!#;>,!{k>!%k%$9b!{n0w!{n&c!{n=t!#H~-dQ1!#:VJxfw!{/OOKS9e!#H~:qO!}w09c!{:=!t}$S9f!{=GtO3S9g!{=3g!{=+H!vQ%h!{$:!x\0Bfw!#:f,w!#:f;w!#:f,wO1Q!yV%!sL-!#:f+!#r/$!s0$!#:f6!%|/+!#\c$9i!sE0!$Fb$fu!#:`%jO2S9k!t\/!z}%lQ9O!tN0T!#I}$4fr!#:`-uQ!#:f'13Q8iQ!$$/$!#9|'!$6~$!~%;1!#:d,!&A5$!s0$!#:d?!$ckAS9mQ9m!~I/!}u%!}?%!|$%!zm=!#7`5m!#7`9U!#7`9VQ9e!#Hv+!z-'!yC;!s$;!vQ&!vW5!'Xd,fe!'X:'!#>S0!#5'0bO3S9!&re$Q9n!#=FC!sU$!&uF$Q9oQ9`O!#=F6!%>:$Q9_!#4b3w!#4b:cO3S9p!#4b%uO2S9q!#=L9t!#4_?sO!{<$r!#4_/x!#4_%s!#4_<u!#H4Vy!#4^P!#H4-!#6P,9s!#4G<u!#<[JuO3S9!&ey29!&ey'8!yx>Q2bQ8IQ8J!xe1Bfy!#4J,y!#4J;y!#4J,yO1Q9qO!#4J:!%fm$!s0$!#4J6!%uD+!#4J%u!sE0!'zm$fw!#4J%vO2S9w!t\/!yN%xQ9j!tN0T!&Ao$4ft!#4J,!#V|$!#jo'8v!#yE%!$'O$9y!s;$HQ!#HP'!#4Y41!#4M,!$_t$!s0$!#4M?W!#4MBzQ9!'CH%7!&M6=!|;$!'|e%9{!}kD!sU$!$NN%9|!wg2!}k+!#nM$Q9p!}k4x!}k;d!#H3'vO!#H3:u!}e@t!t8%!}b-y!}b&!%;`=v!#H3Wz!#7Q9W!#7Q9X!~P7z!~RQ!#H34!#4G,9!%<<=v!~VKvO3S9~!~V3~O!~V'fO2!s$S!~k$G!~t$!{g4!#Q4$!xH%h!w{,i!#[3F7!%g2=eO3S:!$UJ%:!$UJ&S:1!{;=!sX$!yS$4Q:!yY%=fwO2S:3!sb%4!{H3!zy0!se$!'lj$Q:5!{Y4z!{Y;fO3S:!%{c&xO2S:!%{c,S:8!{b0w!{b@!%F?$:9!{e0{!{e%::!{e=x!#H&,:;!{h;!zz5|f{!z~OOKS:<!#H&:uO!}n0::!{1=!t}$S:=!{4GxO3S:>!{42:>!{4+!#=t$:!%Y'7!xZ1Bf{!#:\,{!#:\;{!#:\,{O1Q!yT%!sL-!#:\+!%pn$!s0$!#:\6!%yd+!#:\$:@!sE0!#ze$fy!#:\$:AO2S:!#ix0!z{$CQ9v!tN0T!#I%$4fv!#:\-PQ!#:b'13Q9C!#~h%!#H$+fQ!#HI'!}|51!#:Y,!#R/$!s0$!#:Y?!$a~AS:DQ:D!~G/!}s%!}=%!{~%!zk=!#7U4:!#ix:Y!#7U9ZQ:<!#6k'!z++:!%_FI!s$'!vK'!vQ-!'`i,fi!'`?'7!%f:=fO3S:!#i0%:!#i0D!sU$!#i0%:FQ:!%~M7:!%~M%:!%~M4{!#4Z:gO3S:!#i0&yO2S:!#i0:x!#4W?wO!{6$!#i00|!#4W%!#i0=y!#GzV}!#4VP!#Gz,!#6H-:!#i0=y!#<JJyO3S:!#i02:!#i0'9B!y\<2bQ8dQ8e!xc1Bf}!#4B,}!#4B;}!#4B,}O1Q:!#i+<!%dd$!s0$!#4B6!%rv+FO2S:LO2S:M!sH0{O2S:NQ18f{!sK&OO2S:!#i+0!yR$QQ:!#i+2x!tL$fx!#4H-kQ!#4N'13Q9Q!#xE%!#G~$:RQ13Q!$4W$!#Ut%!#4W31!#4K,!+U,$!s0$!#4K?[!#4KBSQ:!#i3%!$fP0!}o1!|?$!#i3%:!#i3D!sU$!#i3%:U!wm2!}o+!#i3%:!#i34|!}o;h!#G~'zO!#G~:y!}i@x!t8%!}f-}!}f&!#i3=z!#G~V:!#i3:[!#7O9\!~T7~!~VQ!#G~3!#4K-:!#i3=z!~ZKzO3S:!#i32:!#i3'9!#9NQO2O2!~q$t!~z$!{a-!#Py$!xB%l!wu,m!#GxF!$`/0!{21iO3S:!&[w%:!&[w&S:Y!{5=!sX$!'MH%:!$Sg&!~~$!%wc$:\!{B3!zs0!se$!+^c%:!+^c3f~!{S;jO3S:^!t=&|O2S:_!#Gx-`!{\0{!{\@!|<$S:a!{_/p!%tn$!{b$b!{b=|!#G{-c!{e;N!{77A!t1$!{%OOKS:d!#H%:yO!}q0:b!{4=!u'$S:e!{7G|O3S:!%z#2:!%z#'9!&5X$:!'MT5!xa1B!ud$!#:f+!s5&!#:i8!sR-4!s5,Q:[O!#:o:!%o8$!s0$!#:o6!%wn+!#H3%!%yk0!$;T$f}!#:i%iO2S:!$PB0!{6$kQ:!#i52!$C}$fz!#:i-wQ!#:o'13Q9l!#}r%!#9~'!$4U$!#\8%!#:r31!#:f,!{}%!s0$!#:f?!$`TAS:lQ:l!~Z/!~-%!}P%!|9%!z{=!#7b5l!#7b9]!#7b9^Q:d!#H3+!z6':!'SyQ!vE'!s+$!'[y,fm!'[O'8!#w-=jO3S:!$HT%:!%|QD!sU$!%|Q%:nQ:_O!#=<6!#ve%:!#ve3!#3F'!#4j6kO3S:!$F%$=f}O2S:p!#=E9|!#4g?{O!{3$q!#4g2A!#4g%r!#4g<}!#H3Up+0!}o%!#4iR!#H<-!#6d,:r!#4R<}!#<`J}O3S:s!#4O2sO!#4O&k!yc:2bQ9@Q9!&gZ1!uU$B!#4U0B!#4U>B!#4U0BO1Q:pO!#4U:`O!#4U&`!#4U5p!%q:2!#4[%t!sK3@!sK+!+X0$S:uO2S:!+eo/!yn%wQ:!&R[2!#fP$f|!#4a,!#VP$!#j4'9x!#ws%!#HL%x!s;$NQ!#V@+!#4p31!#4d,_!tl+_!#4d?_!#4dByQ:y!~6&!$=G=!|[$!%8w%:!'LiD!sU$!'Li%:{!ws2!~6+!&mA%:o!~67A!~6;l!#HO'~O!#HO:}!~0@|!t;%!~,1B!~,&|!~,=~!#HRWy!#7n9_!#7n9`!~s:Cp!~xY!#H^4!#4y,:|!~|=~!~|K~O3S:!&l_2:!&l_'9!'r>QO2O2Q9@Q9>Q2b!{m&:!#iR,p!#HX+q!#HXGu!{>=mO3S:!#@G$Q:~!#HX&;0!{A=mO3S;!#4=%;!%?x%!#35%S;!u2$S;3!{Q3!{#0!sh$!$F'%;4!{b7C!{b;nO3S;5!tC,AO2S;6!#Ha,;7!{n/!#4k%!{q>!|Q$S;8!{t3D!{t%;!&fI<!tM&!#Hg';:!{z;!{48E!t4$!{>[OKS;;!#Hs:!%?%%!uG';!&fv<!u:+S;<!{OF!sU%3S;=!{R2;=!{R+u!vo%>!{74!x}0!ue$D!#;H0D!#;H>D!#;H0DO1Q;!s~3!#;H+!%c-$!s0$!#;H9!%vf/!#;H$;?!sK3B!sK+!+?6$S;!{K$!#=d/p!{a'BQ:u!t]0T!#J/$4f~!#;K-PQ!#;Q'13Q:C!#~t%!{/$!%yH%!$4e$!#]C%!#;W3!tG/a!to+a!#;K?!$`]AS;DQ;D!#33-!~_%!}~%!|a%!{E=!#8A4;!#j>:a!#8A9bQ;;!#7K'!zI+!y[5!s$A!v?&!'Y6,fq!'Xd'!#?$0!#5[0nO3S;!#j2%;!#j2D!sU$!#j2%;FQ;!yw0!sX';!#wf%;5!#576D!#57:oO3S;G!#57+BO2S;!#j89p!&5<&!#54:!zZ&O2S;I!#572E!#57%J!#57?B!#I7YFp!#59a!#IC,!#7C-;J!#4z?B!#=HI!sR%3S;!#j_2;!#j_':!#j_7Q2bQ9LQ9M!y41!uQ$F!#4}0F!#4}>F!#4}0FO1Q;!#jg<!%bP$!s0$!#4}9!%pX/!#4}%L!sK3D!sK+!+{4%;MO2S;!$U=,!#3\$!z2$OQ;!+cL1p!#JW&!tX$A!#5'-jQ!#51'13Q:Q!#yC%!#W3+uQ!#Iq'!#544!tJ/c!tr+c!#5$?c!#5$BPQ;!+60%!$eb0!~X1!|}$!%~5%;Q!~XD!sU$!,K;%;R!wy2!~X+!#js%;G!~X7E!~X;p!#IM&p!#:=$!~R=B!~RC!vV&!~O1F!~O&S!~O@C!#IYV;P!#8>9c!#8>9d!#3=9!{s%p!#3B_!#Ie3!#5R-;S!#3F?C!#3FMCO3S;T!#3F2TO!#3F&@O2!s$SQ9LQ9jQ2bQ!#Rl$!#:b$t!#Ie+u!#IeF!$_|0!{V1qO3S;!$K6$Q;U!#Ie'V!{Y=!sX$!'T#%;W!z`,DO2S;X!se%Y!{i3!{?0!sh$!%2s%;Z!{z7!,'z;rO3S;[!tC,EO2S;\!#Ie-]!|'3D!|'C!,+-$;^!|-3!,+1%;_!|-@!,&J,S;`!|1;!{C8I!t4$p!{MfOKS;a!#It9p!#;M%!#Iw-_!{[@!uI$S;b!{^JEO3S;c!{^3c!{^+M!v~%d!{A2!y50!u^$H!#;v0H!#;v>H!#;v0HO1Q;XO!#;v:!%c8$!s0$!#;v9!%va/!#;v%e!sK3F!sK+!,Iv$S;fO2S;!'c>/p!{q'hQ;MO!#;v3C!tX+!,8P-!#_&$!#lk':k!$$q%!#;6'!$6]$!#^o%!#<&3!tJ/e!tr+e!#;v?!$aZB;iQ;i!#3F-!~r%!~9%!|t%!{U=!#8`5i!#8`9e!#8`9fQ;a!#Ix+!zJ'!y\3!s$C!#66/u!'Wr'!#?M0!#5h0rO3S;!%jZ$Q;j!#>@C!sU$!+r\$Q;kQ;!$]B/!#>@'!,ZP%;[!#5D6!,-{;sO3S;l!#5D+!z1$m!#>F<E!#5AB!+^O$;n!#5A2!,/8%;o!#5A?F!#IrYJp!#5Cm!#I~-!#7Y,;o!#5%?F!#=^MFO3S;!&iC2;!&iC':!&Q|5Q2bQ:CQ;!&QV2!ut$!#5+0J!#5+>J!#5+0JO1Q;!+yg8p+01!%bi$!s0$!#5+9!%pi/!#5+%q!sK3H!sK+!,;4$S;rO2S;!#k#3!sA$tQ;fO!#5+3E!tX+E!#5+,!#Xf$!#m6':w!#{4%!#5++MQ!#XP+!#583!tJ/g!tr+g!#5+?g!#5+BuQ;!$@b%!$fh0!~b1!}/$!+y{%;!+y{D!sU$!+y{%;w!wy2!~b+!+:6%;l!~b7I!~b;t!#I|-GO!#I|=F!~\C!,'X1!vP%J!~Y&x!~Y@G!#I|Wu!#8B9g!#8B9h!#3G9Kp!#3Lp!#J04!#5h,;x!#3P?G!#3PMGO3S;y!#3P2yO!#3P&!$j#QO2O2Q:CQ61Q2b!#:r%x!#J&+y!#J&BS;zQ1!#vo,!{_6uO3S;!$_R%;!$_R&S;|!{b=!sX$!'8<$Q;}!zi,HO2S;!#jk$<0!{r3!{H0uO3S<!#5z%<1!|'7K!|';vO3S<2!tC,IO2S<3!#J,,<4!|43H!|4C!+/i$<5!|73L!|7%<6!|7@!-#J,S<7!|:;!{L8M!t4$p!{VrOKS<8!#J9=!#:%%!ub'<6!{d@!uU$S<9!{gJIO3S<!'U32<!'U3':t!w2%!%%R/!y?1!uT$L!#<10L!#<1>L!#<10LO1Q!zE%!sR-!#<1+!%cf$!s0$!#<19!%w5/!#<1$<<!sK3J!sK+!,Cq$S<=O2S<!%x&3HO2S<?Q;rO!#<13G!tX+G!#<1-NQ!#<7'13Q;B!$&_+!#<4+hQ!#_Y+!#<@3!tM/i!tu+i!#<4?!$cgAS<@Q<@!#<4%w!tf$|Q13Q!~F%!}%%!{b=!#8v4<@!#8v9i!#8v9jQ<8!#7h'!zK+<!%01QQ!#5e%!#{S=vO3S<!-=r%<A!#>FC!sU$!&|4$Q<BQ<!$_D/!sX'<2!sv&2!#5A6!,95;wO3S<C!#5A+JO2S<D!#>L<I!#5>B!%'@$<E!#5>2!,9J%<F!#5>?J!#J&YNp!#5@y!#J6,!#7b-<F!#4~?J!#=dMJO3S<G!#4{2!}n$mO2Q;A!yw42bQ:!#h:=!xA$!#HL$Q<H!#<[&<I!yw=!sX$!&=M$Q<JQ<!#O6$<K!yz4!'_E%<C!yz7M!yz;xO3S<L!yz,KO2S<!+}0,S<N!y}3J!y}CI!tq%O!y}3N!y}&P!y}@K!#<=-Q!z$POp!z,}OKS<R!z-,!|R-<P!z-@!uF$S<S!z1JKO3S<!#gy2<!#gy';?!v{%U!z2-!yR0!u9$N!#<+0N!#<+>N!#<+0NO1!y{&!sR-!#<++!%jY$!s0$!#<+9!%x?/!#<+%V!sK3L!sK+!,LQ%<WO2S<X!tn/p!#5I&YQ<=O!#<+3I!tX+I!#<+-gQ!#<2'13Q;O!t5&!+c[-!$@5$!#_g%!#<83!tM/k!tu+k!#<+?k!#<+BZQ<Z!xB%!~|%!~P%!}|%!|p%!{Q=!#<+5Z!#<+9k!#<+9lQ<R!#<++!zI'!y[/!s$G!#50?xO3S<!#^2%<!-9\C!sU%!-9[%<\Q<!,$L7<!'#<%<L!#5&6!,B2;yO3S<]!#5&+LO2S<^!#;~<K!#5#B!,B8$<_!#5#2!,B;%<`!#5#?L!#;~YPp!#5%~x!#<+-!#7Q,<`!#4|?L!#<+MLO3S<!-8U2<!-8U';N!yu22bQ:NQ:O!yL1!u7$P!#5#0P!#5#>P!#5#0PO1Q<!,fG8p+01!$S?$!s0$!#5#9!%wz/!#5#%b!sK3N!sK+!,N4$S<cO2S<d!tn/!v^&S<eQ<WO!#5#3K!tX+!,>k-!#_{$!#n/';h!t5&!,>n-!$9l$!#_b%!#533!tM/m!tu+m!#5#?!$etAS<fQ<!$_R%:!#ya=!}@$!,eZ%<g!~sD!sU$!,%R%<h!w|2!~s+!$eY%<]!~s7!,>~;z!#_;-MO!#_;=L!~mC!+PF%!~j1!,?%%<i!~j@M!#_;V<f!#8=9m!#8=9n!#3X9Qp!#3]~fzfy!#_M3!#63-<i!#3a?M!#3aMMO3S<j!#3a2jO!#3a&LO2!s$SQ:NQ:LQ!,ZD/!{2/{O3S<!&5>%<!&5>&S<l!{5=!sX$m!{5&m!z<,NO2S<!se&o!{E3!zs0!sh$!%?^%<p!{V7Q!{V;|O3S<q!tC,OO2S<r!#IO-s!{_3N!{_C!#}m$<t!{b3R!{b&u!{b@O!#IO-v!{e;!zw8!s'$Rp!{%~!{%%OKS<w!#^x=!,?|1<u!{7@!ug$S<x!{:JOO3S<!#ga2<!#ga';e!wD%z!zo+!yM0!uD$R!#;m0R!#;m>R!#;m0RO1Q<!#7F2!#;m'20O!#:;%20!#;m9!%xx/!#;m%{!sK3P!sK+!,I#%<|O2S<!,TL-7p!|1'~Q<cO!#;m3M!tX'1M!#;m,!#__$!#tp';t!t5&!+b_-!$@\$!#_F%!#;y3!tM/o!tu+o!#;m?o!#;mA=0Q=!$6P%!#K%$!#35$!~T%!}7%!{p=!#8W4=0!#8W9o!#8W820Q<w!#In+!zG'!yY,!s$IQ!#5;>|O3S=!y`&=1Q<!+I\/!#=J'q!vo$Q<q!#4r6!,?[;}O3S=!#lZ,PO2S=3!#=P<O!#4oB!$xR$=4!#4o2!,?d%=5!#4o?P!#I?Y!zu$!#4q~!#4q+!#IK-!#7M,=5!#4W?P!#<hMPO3S=6!#4T1=6O!#4T&s!yP0!,U|+h!xF37O2S=8Q18Q=7!y+$S=9!y}1!uT$T!#5%0T!#5%>T!#5%0TO1Q=!%F,;!/+y$4!s0$!#5%9!%xi/!#5%$=:!sK3R!sK+!,L@$S=;O2S=!+Dn/!w'&S==Q<|O!#5%3O!tX'1!,=4-!#X\$!#mh'<?!t5&!,=0-!$9g$!#XC%!#553!tM-21!tu'21!#5%>21!#5%B>Q=!%KG%!$'m'=8Q=9!wX3o!x_3?!wb%=?!w[2!sX'=!s:$8Q=!#jD7!,<w;~!#IO-QO!#IO=P!~}CO!tD%!~z1!,<z%=@!~z@Q!#IOV=>!#7v821!#7v92!#3h9Up!#3m~!#3m2!#I[3!#6O-=@!#3q?Q!#3qMQO3S=!'aR2=!'aR';qO2!s$SQ!#3x$!#4</!yW$n!#4[%!z}7!uo$O3S=!#rF%=B!z/,RO2S=!$J,$=D!{83!zf/!sk+!$aZ%=E!{L7U!{L:!wG$O3S=F!tI,SO!'15-=G!{U3R!{UC!,Pd$=H!{X3V!{X&I!{X@S!#IE,=J!{[;!zm8W!t4$p!zw~!zw5OKS=K!#IQ=!,=b1=I!{,@!us$S=L!{0JSO3S=M!{03M!{0'<<!wP%!#^O%!yZ1!u:$V!#;L0V!#;L>V!#;L0VO1Q=!&{a;24O!#;L&4!#;L9!%yQ/!#;L%O!sK3T!sK+!,F`%=PO2S=!+_t/p!|>'RQ=;O!#;L3Q!tX'1Q!#;L-dQ!#;R'13Q<Y!t5&!+aa-!$@/$!#^h%!#;X3!tM-23!tu'23!#;L?3!#;LBSQ=!%MF%;!+qC<p!~R'!%MI%=!%MI-!#35$!}m%!|N=!#9'5!%Jn923!#9'94Q=!#7W+!zq+=!#eT1!s$CQ!#554=!/:s%=F!#4y6V!#4y=BO3S=U!#4y+TO2S=V!#=P<S!#4yB!,=s$=W!#4y2!,=v%=X!#4y?T!#IOYXp!#4{~!#4{8!#IX,!#7`-=X!#4^?T!#<eMTO3S=!+P>2=!+P>'<X!y'-!#IV+o!xP6ZO2S=[Q14Q=ZQ=VO2S=!&r>/!#4|%X!#530X!#53>X!#530XO1!t#$O!#5386!#3Y&26!#539!%z7/!#53%]!sK3!u0$^!sN&!,J_$S=_O2S=`!tq/!w/&S=aQ=!-aS/!y'&!t['1!,;w-!#XJ$!#m?'<e!t5&!,;z-!$94$!#X1%!#5B3!tM-25!uE'25!#56?!/PvB=bQ=!&{'%;!$XG<!xW+!$q$$Q=c!#lQ0=[Q=\!v#,!#3>'!$gc%=U!#3>6W!#3>=C!#Ib-UO2S=d!#3;<T!#3;BS!tJ%!#380!,;u%=e!#38?U!#IeWb!#7`95!#7`96!#3~9Yp!#4'~!#4'8!#Ik4!#6k,=e!#4+?U!#4+MUO3S=!%T52=!%T5'<VO2!s$SQ!#42$!#4Q2CO3Q=d!#In+!{H+!z32DO3S=!#ts%=g!zq7Y!zq>E!zq/!~T$!#I%+h!zq3V!zqCUO2O2S=i!zt3Z!zt&j!zt@W!#I%-k!zw;!z18[!t4$p!z;~!z;5OKS=l!#I%=!,<#1=j!zC@!us$S=m!zFJWO3S=n!zF3n!zF+!'zW$=oO!#:F3Bp+01Z!#:r0Z!#:r>Z!#:r0!sR$!yH'VO2S=!%M};2!-K,$!s0$!#;#9YO2S=q!#9K%!,:t%=rO2S=s!sQ3!%d;$!s0$!sN&!yj$!$_@3!tb$vQ=_O!#;&3U!t^'1U!#;&,!#^K$!#lT'<~!t5&!+`p-!$82$!#^2%!#;63!tM-27!tu'27!#;&?7!#;&BwQ=w!#;&%!-&O1h!~`6!+LS%=x!$$UB!sX+!/7S%=yQ!x0,!~R%!}3=!#9+5w!#9+97!#9+98Q=l!#If+!{V'=!-|GQQ!#4L4W!#4LB!,<6$=z!#4L2!,<9%={!#4L?X!#HTY\p!#4N~!#4N8!#HT-!#73,={!#41?X!#;NMXO3S=!&|~2=!&|~'<}!wo+!#]M/!#9t1FO3S=!&{I%=!&{I'=~!xF0[!#:]=G!#:]-YO!#:]'S>0!{g1Bp+01\!#5L0\!#5L>\!#5L0\!#5L-XO2S>!&v/;!/nz$4!s0$!#5L9[O2S>!#4|&!,1I%>3O2S>4!sQ3ZO2S>5!sQ&!,>h$S>6O2S>!'y;/!te+8Q=!&vA1p!#Jf&4!s0$!#5O-QQ!#5U'13Q==!t5&!,;$-!$8Z$!#X5%!#5[3!tM-2!,v2$!s0$!#5O?9!#5OA>9Q>!'h7%;!%Eh<p!yU&>!-]+%>:!#5OF!sX$!/s<%>;Q!x30=~Q>!#Hv5X!#3]B!vm&!#3Z0!,:F%><!#3Z?Y!#HvV>9!#6p99!#6p9:!#4H9]p!#4M~!#4M8!#Hv4!#75,><!#4N?Y!#4NMYO3S>!%T22>!%T2'<!-ijV!#4F1\!#4F=HO3S>>!#38+!}|$?!#4L&Q2b!sp0Z!yyCYO2O2S>@!y|3^!y|&A!y|@[!#G~,>B!z#;!y98_!t4$p!yC~!yC5OKS>C!#G~=!,9Z1>A!yK@!us$S>D!yNJ[O3S>E!yN3E!yN'=:!wP%F!#3n2Bp+01^!#9V0^!#9V>^!#9V0^O1Q>?O!#9I:!+Zz$!s0$!#9I9]O2S>G!#7g%!,,=%>HO2S>I!sQ3\O2S>J!sQ&!,Be%>KO2S>!#h_2!zv%MQ>!-3b0!xM$Y!ta'1Y!#9I-`Q!#9O'13Q=R!t5&!+^m-!$66$!#\H%!#9U3!tM-!0'f$8!s0$!#9I?;!#9IBNQ>!'fx%<!'OR<p!}o'!'f{%>O!#9IF!sX$!'f~%>P!x32!s['>!-cS$Q>>!#TO6]!#3P=I!#@p-[O!#~~1!~,=!#9-5!'ez92;!#9-9<Q>C!#7T'!|P+>FO2!s$OQ!#3yQ`p!#3~~!#3~8!#GV,!#6c4!,<M$!#3k?\!#:8M\O3S>Q!#3h2QO!#3h&Q!vU&!#i2+!y$2JO3S>RO2S>S!yi$R!$3e$>!+gu1Bp+01`!#4@0`!#4@>`!#4@0`!#Fp-\O2S>UO!#4M:!05P$!s0$!#4M9_O2S>V!~k&!,+C%>WO2S>X!sQ3!&'Q$!s0$!sN&YO2S>!&|V/!tb+[Q>KO!#4J3[!t^'1!,7g-!#V%$!#j3'=a!t5&!,7j-!$5W$!#Uh%!#4V3!tM-2=!tu'2=!#4J?!-}yAS>\Q>!,xk%!$gG0!#4J3!xg$!$Uu%>]!#4JF!sX$!&6Q$Q>^Q!x013Q>SQ>TO!#4:0_!#4:=KO3S>_!y+,]O!$4==\!#@cB!&8S%!|{1!,7y%>!$bR@]!#G^W\!#5V9=!#5V9>!#4P9ap!#4U~!#4U8!#G^3!vn5Z!vn1>!$cp@]!#4aM]O3S>!$cp2>!$cp'=OO2!s$SQ!#4k%_!$4J+!#8oJcp+01bp!wO~!wO5OKS>b!wB>!,5C3p!%vW$!{2$c!wO@_!#Ew$d!#Ho&e!wUD_O3S>!#nB2>!#nB'=!}M$S>!#ak1B!ta$!#8^0b!#8^>b!#8^0b!#8^-^O2S>hO!#8^:!,>9'2@!#8^9!%w=/F!sH7`O2S>i!sK&!,>d$S>jO2S>!%E}/!t\+lQ>YO!#8X3]!tX'1]!#8X,!#Y2$!#ga'=v!t5&!+Zg-!$2c$!#Xq%!#8d3!tM-2?!uB'2?!#8X??!#8XBmQ>!',s%!$jx0!#8X3LO3S>!''<%>n!#8XF!sX$!''?%>oQ!x&1!s[+q!s[6!$`-%>!$`-7a!#8|=M!#F8-!0,b;!x-$!#8yB!,3N1>c!#8l?_!#8lW!'1A92?!#8l9@Q>b!#GD+!}u&Q>!&G2R!~NF`O3S>!'ny2>!'ny'=!&qC$2b!slAaO3S>rO3S>s!so1r!so+sO2S>!,<;1Bp+01d!#3=0d!#3=>d!#3=0d!#3=-!~2$uO!#3=:!,6,'2B!#3=9!%uR/!#3=7bO2S>!~-'!,6X%>wO2S>!+tI/!t\&Q>!'+Z1!yV&!#3:%_!#3:-LQ!#3@'13Q>8!t2&!,2a-!$0j$!#Rb%!#3F3!tJ-2!&DM'2!,6a?2!,6aB>yQ>!$e'%!$bE0!#3:3NO3S>!&B=%>z!#3:F!sX$!&B@%>{Q!x#1!#3::!s[$!-]E%>|!#3:6c!#3:=O!#3:-aO!#3:=`!#3:B!&ON%!#=%0!,39%>}!#3G?a!#3GW!&Bc92!,:<92B!#@n9e!tw$p!#@x~!#@x3!#E5E^!vn1>}!#@d?!va2>sQ>tO2!s$QQ!#4X1!#5+6bO3O!#4m%>7!#5\%!sV?cO3S>!'/E&S?0Q>!+q01Bp+01f!#5F0f!#5F>f!#5F0f!#5F-bO2S?!#s/<!,5q'2D!#5F9!%nz/!#5F7d!sH+!,6A%?!tu2!tV&Q>wO!#5@3a!tO'1a!#5@-ZQ!#5F'13Q>M!t/&!+RV-!$&}$!#SX%!#5L3!tJ-2!&>E'2!,6,?2!,6,B?3Q?3!#5@$!$b\0!#5@3PO3S?!&F{%?4!#5@F!sX$!-/2%?5Q!wy1!#5@:!s[$!&},%?6!#5@6e!#5@=Q!#5@-cO!#5@=b!#5@B!,'/1!#5@$f!#5@$?7!#5@?c!#5@V?3!#5@9!,6\92D!#5@9g!tw$p!#5J~!#5J3!#5@E!,:F1?7!#5@?c!#SO9>!'<D%?0Q>4O2!s$S!s^$LQ2bQ>GQ>!&d=1Bp+01h!#4S0h!#4S>h!#4S0h!#4S-dO2S?8O!#4S:!,//'2F!#4S9!%nI/!#4S7f!sH+!,/W$S?!$jn1!tV&Q!#4k1T!w#&!#4S%c!#4S-kQ!#4Y'13Q>[!t/&!,'L-!#8&$!#OS%!#4_3!tJ-2!&=s'2!,/M?2!,/MB?:Q?!%`l%=!-<Y<p+01RO3S?!,N`%?;!#4SF!sX$!,Nc%?<Q!wy1!#4S:!s[$!,Ct%?=!#4S6g!#4S=S!#4S-eO!#4S=d!#4SB!,hh%!#4S0!,'|%?>!#4S?e!#4SW!,V'92!,3$92F!#4S9i!tw$p!#4]~!#4]3!#4SEb!vn1?>!#4S?e!#`|MeO3S??!#P}1??O!#BE&IO2!s$SQ>GQ>Yg00mnS?@!zl-Bp+01jO1O2S?A!#4z+j!#4z%S?BO!#4}6!sX&C!#5$+j!#5$-fO2S?DO2S?EO2S?!/iu-!#5-+HO2S?G!#51%!,-c$S?!s;$!#{w3iO2S?!#{w&!+r=%?KO2S?!&Iw3hO2S?!#Ag&!,/B%?NO2S?!#AO2!tt%PQ?9O2S?!#33-T!wx&S?R!#5O%eQ1WO2S?SO2S?TQ13Q!#R+$!#^I'>l!tA&!+L;$S?UO2S?V!sA$!uE$!#Qt%!#5g3!t_-2GO2S?W!#5^%!,/>$S?XO2S?!&?d$!#5d3!,/DB?ZQ?ZO3S?[Q1!#q/,!#5g8TO3S?\O2S?]Q18Q?\!#u,$?^O2S?!+p>1o!sa6`O2S?aQ14Q?`Q!xl%bO2S?!'XV'!#5y:!sd$dO2S?e!tG$d!tG&!wf$g!#5</i!#6&%S?h!#6,6U!#6,-!+o^$?i!#fV%?jO2S?!wv%!sx-f!#66%S?l!~I<!+}$1!#41$j!#69%m!#69?gO2O3S?n!tS'!%B-$!#6?H!%Y<92!,0N92H!#6?9k!t}$p!#6I~!#6I3!#6?+S?p!vw<!,4;1?m!#6B?!vj&q!vj'!+O#$!#6H>gO3S?sO3S?!#_;$!#6K'!&zt&S?uQ>!|p$vO2S?wO2S?xO2S?yO2S?zO2S?{O2S?|O2S?}O2S?~O2S@0O2S@1O2S@2O2S@3O2S@4O2S@5O2S@6O2S@7O2S@8O2S@9O2S@:O2S@;O2S@<O2S@=O2Q?@Q?AQ?Bp!#so'O4!s;$FQ@=!s/$CQ?Ep!$<m'!sD&IQ@<!s/$GQ?!s?$!#VD$!sD&LQ@;!s/$JQ?Kp!%&0$!sA&OQ@:!s/$MQ?Nf{fz!s>&QQ@9!s/$PQ?9fwfv!s>&TQ@8!s/$RQ?Sfsfr!s>%>xQ@7!s/$vQ>wfofn!s>&kQ@6!s/$iQ>jfkfj!sn&VQ@5!s>$lQ?Ufgff!sV&IQ@!s/%GQ>Hfcfb!s>&LQ@3!s/$JQ>Kf_f^!s>&4Q@!vS$>2Q>3f[fZ!s>&7Q@1!s/$5Q>6fWfV!s>%=sQ@0!s/$qQ=rfSfR!t^&YQ?~!s/$WQ?!zz$!#sm$!sD&[Q?}g013!zO%Z!wn%=`Q?|!s/$^Q=_fIfH!sT&_Q?{!s/$]Q?^fEfD!s>&cQ?z!s/$aQ?bfAf@!s>&kQ?y!s/$gQ?j!s/$eQ?ff9f8O4Q?hf=f0O1Q?if0i223H52pB2122i233H50pB0123!sq&oQ?xQ?lf<!sY%nf0!sR%!sK%!sI$rQ?wQ?pf8!sI%q!sI6tQ?vf!we$!{p$f!w@%VQ>Wf1f0O4!s$Ui243H51!t2$4i253H49!s3$5f0O5!tI%i263H48!s3$6!s=+5i273H46!s3$7!s=+6i283H4!u+%8f2O5i293H47!s7$9i2:3H44!s3$:f3!s[&7i2;3H3!s3%;!s[%<3H4!s7%<!sr&1!sT&:!sM/=3H43!s7$=i2>3H4!w>%>!sT+8!sT/?3H4!uc%?i2@3H3!sD%@!sT+>!sT/A3H3!v+%Ai2B3H3!u;%B!sT+@!sT&!us'Bi2C2H!tP%C!sj%D3H3!vB%Di2E3H3!t{%E!sj+;!sT/F3H3!v;%Fi2G3H3!t{%G!sT+E!sT/H3H3!w/%Hi2I3H2!t{%I!sT+G!sT/J3H3!ti%Ji2K3H2!uD%K!sT+I!sT/L3H!vY&Li2M3H2!sJ%M!sT+K!sT/N3H2!u\%Ni2O3H2!u\%O!sT+M!sT/P3H2!u\%Pi2Q3H2!u\%Q!sT+O!sT/R3H!{k&Ri2S3H1!u\%S!sT+Q!sT/T3H2!u\%Ti2U3H1!u\%U!sT+S!sT/V3H1!u\%Vi2W3H1!sJ%W!sT+U!sT/X3H1!u\%Xi2Y3H1!u\%Y!sT+W!sT/Z3H1!u\%Zi2[3H1!u\%[!sT+Y!sT/\3H1!u\%\i2]2H!u[%]!sS+[!sS/^3H1!u[%^i2_2H!uZ%_!sS+]!sS/`2H!uY%`i2a2H!tT%a!sR+_!sR&6O5i2b2H!uW%bi2c2H!sH%cf5O5i2d2H!uE%di2e2H!ur%efeO5i2f2H!u3%f!s+$1fd!t+&a!t+&0O5Q1!0nx0!0nZ$1OfFO!1/r%fE!s0%!0nb-1Of!1I/'f=!sF&!-yv$Of:!s@+9!s0+8!s0+7!s0+6!s0%!0ne$!0n-$1Of3!st&x!s+$!0n233?!s+$!0/B$6Q1Of<O!1#8U!']+2!19g5Q3=O4S@>O1S@!$%T$Q@?!#]48Q!sL%!1K'%@!$At$!1,k7!sz%AO2S@BO!#]D6Q1M!st&!&[Z$Q@C!#]H-!18u7!s{%D!vw'!18u63=!12x3@!&4p%@A!uK5!18u7!t5%!1G?%@!&O9-1!18u7!tB-!18u7!tb6!18u5!tD%!%45%@!/>k/!18u7!tD1]!sFB^!sFB_!sFB`!uLHa!uL:!&r`%@!,Yv5d!sY8!#MT'!sZ$!#Qn>!#XI%!18u7!tq7!#R#,!16p6!t~%HO3S@!/OI%@I!#`~BQ!sV%!&4G%@JQ!{Y1!#R%6!sY&!-cW%@K!#`z2Q@!'%H:!1M`I9!/~H7!&bL6ffQ3M!#N?$S@L!18y@@LO4S@!%sx;!|q$!#b8<!18y6!t@$!#S81!~Y7@LO!18y%@!-#f<Q@!%q-13>!tW:{!tWF@!,~D<!t74!#Ph;!18d6!zU$3S@!,~[2@!,~['!18d8!{5%O2!s$Se!#;\$i2g6g_strm!s6$gi2h5g_msg!s5$hi2i5g_err!s5$ii2j6g_seek!s6$ji2k6g_skip!s6$ki2l7g_reset!s7$li2m:!t,$ategy!s:$mi2n7g_level!s7$ni2o6g_pas!s[%oi2p5g_eo!#=O$pi2q7g_star!sF%qi2r7g_again!s7$ri2s5g_how!s5$si2t6g_jun!tt%ti2u8g_direc!sh%ui2v5g_ou!s5%vi2w4g_!st&wi2x6g_wan!sD%xi2y6g_siz!vQ%yi2z!t}$th!s6$zi2{4g_fd!s4${i2|6g_mod!sT%|i2}3g_x!s3$}i2~!v^$l!uQ%~f!1N}RHi301gn300011300101H112~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12gf2O1Q!1~-4g014?!#3#3!%H[6f4f!#ZR%ei312HvpB0131i322H!y8$!#J9%1i331!sC%3i341!sB%4!s+$0o").
Qed.

(** With gz_ok's seek law, the position used is [x.pos + skip]. *)
Lemma gz_used_ok : forall (g : G), gz_ok g -> gz_used g = x_pos (g_x g) + g_skip g.
Proof using.
  intros g H. unfold gz_used. rewrite (gz_ok_seek g H).
  destruct (Z.eqb_spec (g_skip g) 0) as [E|E]; cbn; lia.
Qed.

Lemma zlen_zrep : forall k v, 0 <= k -> zlen (zrep k v) = k.
Proof using. intros k v Hk. unfold zlen, zrep. rewrite repeat_length. lia. Qed.

(** The first round's [in]: [k] zeros, then the rest as it was. *)
Lemma lput_zeros : forall (l : list Z) k, 0 <= k ->
  lput l 0 (zrep k 0) = zrep k 0 ++ skipn (Z.to_nat k) l.
Proof using. intros l k Hk. unfold lput, zrep. cbn [Z.to_nat firstn app]. rewrite repeat_length. reflexivity. Qed.

Theorem gz_zero_ok :
  gz_zero_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.
Proof using Hwr_frame Hzri_keep Hzrd_keep Hstk_memset Hstk_comp Hstk_init Hstk_nn Hcstk Hmemset Hcomp Hinit Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret.
  unfold gz_zero_stmt, gz_contract, call_contract.
  intros g file Hskp Hmode Hpm Hfresh Hmsgok Houtok Hsrc Hrm.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv ([Hf Ha0] & Hwr) Hlo Hsp Hfc.
  subst a0. unfold gzio_pc_u.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst0. pose proof Hst0 as (Hlo0 & _ & _).
  pose proof (Hstk_nn FGz_init) as Hsi. pose proof (Hstk_nn FGz_comp) as Hsc. pose proof (Hcstk CMemset) as Hsm.
  assert (Hspm : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) <= bv_unsigned sp)
    by (rewrite sp_minus by lia; lia).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile _] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi.
  (* the frame, carved here so that its unwritten 8 bytes [j0] can name the invariant *)
  carve_frame 48%nat Hst0.
  lazymatch goal with FR : rw_cells _ _ _ [CB 48 ?jk] |- _ =>
    apply (rw_cells_split_CB usegs _ _ [] 48 jk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity];
    cbn [mk_CB_cells app] in FR
  end.
  lazymatch goal with FR : rw_cells _ _ _ (CB 8 ?jk :: _) |- _ => set (j0 := jk) in FR end.
  pose (ZI := zinv ra sp tp s0 s1 s2 s3 j0 c s m lo file g).
  pose (Q := gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
               (fun r0 : G * Z => owned dblocks iblocks (Some (fst r0)))
               (fun r0 s0' m0' a0' => res_w usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file
                                        r0 s0' m0' a0'
                                      /\ w_back g (fst r0) /\ gz_used (fst r0) <= x_pos (g_x g) + g_skip g
                                      /\ (snd r0 = 0 \/ snd r0 = -1) /\ g_direct (fst r0) = g_direct g
                                      /\ x_pos (g_x g) <= x_pos (g_x (fst r0))
                                      /\ (snd r0 = 0 -> x_pos (g_x (fst r0)) = x_pos (g_x g) + g_skip g
                                                        /\ g_skip (fst r0) = 0)
                                      /\ (g_size g <> 0 -> g_size (fst r0) = g_size g)
                                      /\ (snd r0 = 0 -> s_ain (g_strm (fst r0)) = 0)
                                      /\ (g_size g <> 0 -> snd r0 = 0)
                                      /\ s_ain (g_strm (fst r0)) = 0)).
  (* the epilogue at 0x17edc: a0 = s1, ra and s0..s3 back, the frame popped *)
  hide_impls.
  assert (EPI : forall gh st mm r (ra' t0' t1' t2' s0' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3'
                                      t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     ZI gh st mm -> frm0 fc' -> (r = 0 \/ r = -1) -> (r = 0 -> g_skip gh = 0) ->
     s_ain (g_strm gh) = 0 -> (g_size g <> 0 -> r = 0) ->
     evt usegs (Q (gh, r) st)
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0' (Z_to_bv 64 r) a0' a1' a2' a3' a4'
                a5' a6' a7' s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 124752) fc' None mm (seg_rom usegs))).
  { intros gh st mm r ra' t0' t1' t2' s0' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' t3' t4' t5' t6'
           F' fc' Hzi Hfc' Hr Hr0 Hra Hrz.
    destruct Hzi as (Hzk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk').
    hide_impls.
    do 8 zstep.
    apply evt_done. unfold Q, gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc'|].
    split.
    { cbn [fst]. eapply (Lpop c st mm _ sp (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo s m _ Henv' Henv Hspm).
      rewrite sp_minus by lia. pose proof (stk_of_rw_cells usegs _ _ _ FR') as Hs'. cbn in Hs'.
      change (Z.of_nat 48) with 48 in Hs'.
      replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hs' by lia. exact Hs'. }
    split; [exact Hfr'|].
    split; [apply keeps_nil|].
    destruct Hzk as (Edir & Ep & Eps & Hsr & Hrr & Esk & Hsin & Hswt).
    pose proof (gz_used_ok gh Hok') as Eu.
    cbn [fst snd].
    split.
    { unfold res_w, res_int. cbn [fst snd].
      split; [split; [rewrite gzw_wz; reflexivity|]| split; [exact Hfresh'| split; [exact Hmsg'| exact Houtk']]].
      split.
      - split; [exact Efile| exact Hrel'].
      - intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| unfold GZ_STATE_SIZE; lia]]. }
    split; [unfold w_back; split; [rewrite Emode', Hmode; reflexivity| split; [exact Efd| split; [intros _ _; split; assumption| split; [exact Hsin| exact Hswt]]]]|].
    split; [lia|]. split; [exact Hr|]. split; [exact Edir|]. split; [exact Ep|].
    split; [intros E; specialize (Hr0 E); lia|]. split; [exact Esk|]. split; [intros _; exact Hra|].
    split; [exact Hrz| exact Hra]. }
  (* a gz_comp(state, Z_NO_FLUSH) call from the body, back at [rpc] with the handle carried *)
  hide_impls.
  assert (CALLC : forall gh st mm (rpc : Z) (K : G * Z -> M St (G * Z))
                         (t0' t1' t2' s1' a2' a3' a4' a5' a6' a7' s2' s3' t3' t4' t5' t6' : word)
                         (F' : bvmap 5 word) (fc' : bv 32),
     ZI gh st mm -> frm0 fc' -> s_ain (g_strm gh) < 2 ^ 31 ->
     (forall g3 r st1 m1 (t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' : word)
             (F'' : bvmap 5 word) (fc'' : bv 32),
        ZI g3 st1 m1 -> frm0 fc'' -> (r = 0 \/ r = -1) -> s_ain (g_strm g3) = 0 ->
        (g_size gh <> 0 -> g_size g3 = g_size gh) -> (g_size gh <> 0 -> r = 0) ->
        x_pos (g_x g3) = x_pos (g_x gh) -> g_skip g3 = g_skip gh ->
        implM usegs (K (g3, r)) st1 Q
          (MS (mkR (Z_to_bv 64 rpc) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0'' t1'' t2'' (Z_to_bv 64 file) s1'
                   (gzw r) a1'' a2'' a3'' a4'' a5'' a6'' a7'' s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'')
              F'' (ret_pc (Z_to_bv 64 rpc)) fc'' None m1 (seg_rom usegs))) ->
     implM usegs (mbind (gz_comp gops gfuel gh Z_NO_FLUSH) K) st Q
       (MS (mkR (Z_to_bv 64 rpc) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 file) s1'
                (Z_to_bv 64 file) (Z_to_bv 64 0) a2' a3' a4' a5' a6' a7' s2' s3' s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6')
           F' (Z_to_bv 64 126472) fc' None mm (seg_rom usegs))).
  { intros gh st mm rpc K t0' t1' t2' s1' a2' a3' a4' a5' a6' a7' s2' s3' t3' t4' t5' t6' F' fc'
           Hzi Hfc' Hain Hcont.
    pose proof Hzi as (Hzk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk').
    pose proof Hzk as (Edir & Ep & Eps & Hsr & Hrr & Esk & Hsin & Hswt).
    eapply implM_bind.
    { pose proof (Hcomp gh file 0) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc_u] in HC.
      eapply HC.
      - unfold Z_BLOCK. lia.
      - exact Emode'.
      - exact Hfresh'.
      - exact Hmsg'.
      - exact Houtk'.
      - exact Hain.
      - exact Henv'.
      - split.
        { split; [split; [split; [exact Efile| exact Hrel']|]| reflexivity].
          intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| unfold GZ_STATE_SIZE; lia]]. }
        split; [rewrite gzw_wz; reflexivity|].
        split; [rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr' Hwr)|].
        intros bs off ua Esrc Ha. destruct (Hsr Ha) as [o Eo]. rewrite Eo in Esrc. discriminate Esrc.
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc'. }
    intros [g3 r] st1 ms1 Hpost1.
    destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                        F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
    subst ms1. cbn [fst snd] in Henv1, HR1.
    destruct HR1 as ([[Ea0 Hgzf1] [Hfresh1 [Hmsg1 Houtk1]]] & Hwb & Eu1 & Hr & Esz & Ep1 & Hain1 & Edir1 & Hnf1
                     & Hain3).
    subst e0.
    pose proof Hgzf1 as [[Hfile1 Hrel1] Hok1]. destruct (Hok1 g3 eq_refl) as [Hgok1 _].
    destruct Hwb as (Emd3 & Efd3 & Hsr3 & Hsi3 & Hsw3).
    assert (Esk3 : g_skip g3 = g_skip gh).
    { pose proof (gz_used_ok g3 Hgok1) as U3. pose proof (gz_used_ok gh Hok') as Uh. lia. }
    apply Hcont; [| exact Hfc1| exact Hr| exact Hain3| exact Esz| exact Hnf1| exact Ep1| exact Esk3].
    split.
    { split; [rewrite Edir1; exact Edir|]. split; [rewrite Ep1; exact Ep|]. split; [rewrite Ep1, Esk3; exact Eps|].
      destruct (Hsr3 Hsr Hrr) as [Hsr3a Hrr3a]. split; [exact Hsr3a|]. split; [exact Hrr3a|].
      split; [intros Hs0; rewrite <- (Esk Hs0); apply Esz; rewrite (Esk Hs0); exact Hs0|]. split; [intros Hi; exact (Hsi3 (Hsin Hi))| intros Hw; exact (Hsw3 (Hswt Hw))]. }
    split; [exact Henv1|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H)))|].
    split.
    { apply (rw_cells_agree usegs mm m1 _ _ FR'). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
    split; [exact Hfile1|]. split; [rewrite Efd3; exact Efd|]. split; [rewrite Emd3; exact Emode'|].
    split; [exact Hrel1|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1| exact Houtk1]. }
  (* the state block lies outside gz_zero's frame *)
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss_all. cbn [owned gz_allocs] in Hss_all.
  pose proof Hss_all as Hssep. cbn [fp_of map] in Hssep.
  apply Forall_inv in Hssep. cbn [fst snd] in Hssep. rewrite <- Hfile in Hssep. unfold GZ_STATE_SIZE in Hssep.
  (* the loop at 0x17e74: s1 = -1, s2 = skip, s3 = -1 *)
  assert (LOOP : forall n gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                        (F' : bvmap 5 word) (fc' : bv 32),
     ZI gh st mm -> frm0 fc' -> g_size gh <> 0 -> 0 < g_skip gh ->
     implM usegs (gz_zero_loop gops gfuel n gh false) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 file) (Z_to_bv 64 (-1))
                a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (g_skip gh)) (Z_to_bv 64 (-1)) s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6')
           F' (Z_to_bv 64 124624) fc' None mm (seg_rom usegs))).
  { induction n as [|n IH]; intros gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
           F' fc' Hzi Hfc' Hsz Hsk.
    { cbn [gz_zero_loop]. rewrite gunr_munr. apply implM_unr. }
    pose proof Hzi as (Hzk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk').
    pose proof Hzk as (Edir & Ep & Eps & Hsr & Hrr & Esk & Hsin & Hswt).
    pose proof Hok' as Hok''. gz_ok_parts Hok''.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    cbn [gz_zero_loop].
    set (k := if g_size gh >? g_skip gh then g_skip gh else g_size gh).
    assert (Hk : 0 < k <= g_skip gh /\ k <= g_size gh).
    { unfold k. destruct (Z.gtb_spec (g_size gh) (g_skip gh)); lia. }
    unfold implM. apply impl_from_evt.
    hide_impls.
    zstep. rewrite zx32_wz by lia.
    match goal with |- evt _ ?P _ => set (PR := P) end.
    (* both arms of [n = min(skip, size)] meet at 0x17e80 with n in s2 *)
    assert (RND : forall s2v, s2v = Z_to_bv 64 k ->
                  evt usegs PR
                    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 file)
                             (Z_to_bv 64 (-1)) (Z_to_bv 64 (g_size gh)) a1' a2' a3' a4' a5' a6' a7' s2v
                             (Z_to_bv 64 (-1)) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F' (Z_to_bv 64 124636) fc' None mm (seg_rom usegs))).
    { intros s2v Es2v. subst s2v PR.
      pose proof Hfields as Hfields0.
      destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
      destruct (F1 Hsz) as (pin & Epin & Einp).
      assert (Hdl : zlen (b_data (g_in gh)) = 2 * g_size gh) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
      assert (Hsep_in : file + 248 <= inp \/ inp + 2 * g_size gh <= file).
      { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in D.
        cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
        rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
      pose proof Hmem as Hm. destruct Hm as (Hin & _). specialize (Hin Hsz).
      pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
      pose proof (keep_intro _ Hin) as KHin. clear Hin.
      pose proof (munch_refl [(file, file + 184)] mm) as MUs. pose proof (wmono_refl usegs mm) as WMs.
      hide_impls.
      zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m2 end.
      (* the handle is [g2] now: next_in = in, avail_in = k *)
      set (g2 := set_src (SrcIn 0) (set_ain k gh)).
      unfold keep in KHin.
      assert (Hin2 : u8arr usegs m2 inp (gz_bytes (b_data (g_in gh)))).
      { eapply u8arr_transport; [exact KHin| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
        split; [| exact I]. unfold zlen in Hdl. lia. }
      assert (Hrel2 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 file g2).
      { rewrite Efile.
        eapply (gz_rel_zin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                 mm m2 gh g2 nxt inp outp start skip ni inp no ti to how eof past rst ao pad0 pad1 p1 p2
                 nxt start skip no how eof past rst ao).
        - exact Hsz.
        - exact Hfields0.
        - exact Hmem.
        - rewrite <- Efile. exact Hz.
        - exact Hdisj.
        - exact Hrng.
        - eapply zf_hzin_keeps; [exact Hsz| exact Epin| exact Hdisj| | exact WMs].
          eapply munch_weaken; [| exact MUs]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
          rewrite <- Efile in Hx. split; [lia| exact I].
        - rewrite <- Efile. exact Hhead.
        - rewrite <- Efile. exact Hzs.
        - refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj F8 _)))))))).
          + intros _. cbn. lia.
          + (* next_in = in, the round's zeros from its start *)
            intros _. split; [intros _; cbn; left; split; lia| intros Hs0; exfalso; exact (Hsz Hs0)].
        - exact Hin2.
        - intros _. exists 0. split; [reflexivity|]. split; [lia|]. cbn. rewrite Hdl. lia.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gh))))
        by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
      destruct (Lown c st mm m2 _ (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo Henv') as [Henv2 Hf2].
      { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
      { exact WMs. }
      { exact Hmi. }
      assert (Hzi2 : ZI g2 st m2).
      { split.
        { split; [exact Edir|]. split; [exact Ep|]. split; [exact Eps|].
          split; [intros _; exists 0; reflexivity|].
          split; [intros _ _; cbn; unfold in_off; cbn; lia|]. split; [exact Esk|].
          split; [intros _; exists 0; reflexivity| exact Hswt]. }
        split; [exact Henv2|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H)))|].
        split; [exact FR'|].
        split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
        split; [exact Hrel2|].
        split; [apply zr_ok_round; [exact Hok'| lia]|].
        split; [split; [intros E; exfalso; exact (Hsz E)| exact (proj2 Hfresh')]|].
        split; [exact Hmsg'| exact Houtk']. }
      hide_impls.
      zstep. zstep. zstep. ileave. rewrite gbind_mbind.
      hide_impls.
      eapply (CALLC g2 st m2 124660); [exact Hzi2| exact Hfc'| cbn; lia|].
      intros g3 r st1 m1 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc''
             Hzi3 Hfc3 Hr Hain3 Esz3 Hnf3 Ep3 Esk3.
      replace (ret_pc (Z_to_bv 64 124660)) with (Z_to_bv 64 124660) by (apply bv_eq; vm_compute; reflexivity).
      cbv beta iota zeta.
      destruct Hr as [-> | ->]; [| exfalso; specialize (Hnf3 Hsz); discriminate Hnf3].
      change (0 =? -1) with false. cbv iota.
      rewrite Hain3, Z.sub_0_r.
      (* the round's zeros counted at 0x17e98: x.pos + k, skip - k *)
      clear Hhead Hzs Hfields0 F1 F2 F3 F4 F5 F6 F7 F8 Hmem Hz Hdisj Hrng KHin MUs WMs Hin2 Hrel2 Henv2 Hf2 Hzi2.
      assert (Hsz3 : g_size g3 <> 0) by (rewrite (Esz3 Hsz); exact Hsz).
      assert (Hsk3 : k <= g_skip g3) by (rewrite Esk3; cbn; lia).
      pose proof Hzi3 as (Hzk3 & Henv3 & Hfr3 & FR3 & Efile3 & Efd3 & Emode3 & Hrel3 & Hok3 & Hfresh3 & Hmsg3
                          & Houtk3).
      pose proof Hzk3 as (Edir3 & Ep3' & Eps3 & Hsr3 & Hrr3 & Esk3' & Hsin3 & Hswt3).
      pose proof Hok3 as Hok3'. gz_ok_parts Hok3'.
      destruct Hrel3 as (nxt3 & inp3 & outp3 & start3 & skip3 & ni3 & no3 & ti3 & to3 & how3 & eof3 & past3 & rst3
                         & ao3 & pad03 & pad13 & p13 & p23 & Hhead3 & Hzs3 & Hfields3 & Hmem3 & Hz3 & Hdisj3 & Hrng3).
      unfold gz_head in Hhead3. unfold GZ_OFF_STRM, zs_head in Hzs3. rewrite Hain3 in Hzs3.
      pose proof Hfields3 as Hfields30. destruct Hfields3 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
      rewrite G6 in Hhead3.
      destruct (G1 Hsz3) as (pin3 & Epin3 & Einp3).
      assert (Hdl3 : zlen (b_data (g_in g3)) = 2 * g_size g3) by (rewrite (Hinlen0 Hsz3), Emode3; reflexivity).
      assert (Hsep_in3 : file + 248 <= inp3 \/ inp3 + 2 * g_size g3 <= file).
      { pose proof Hdisj3 as D. unfold gz_fp, gz_allocs, fp_of in D.
        rewrite (zf_owned_split _ _ g3 pin3 Hsz3 Epin3) in D.
        cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
        rewrite <- Efile3, <- Einp3 in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl3 in D1. lia. }
      pose proof Hmem3 as Hm3. destruct Hm3 as (Hin3 & _). specialize (Hin3 Hsz3).
      pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi3.
      pose proof (keep_intro _ Hin3) as KHin3. clear Hin3.
      pose proof (munch_refl [(file, file + 184)] m1) as MUs3. pose proof (wmono_refl usegs m1) as WMs3.
      unfold implM. apply impl_from_evt.
      assert (Hpk3 : - POS_MAX <= x_pos (g_x g3) + k <= POS_MAX) by lia.
      assert (Hpk30 : - POS_MAX <= x_pos (g_x g3) <= POS_MAX) by lia.
      unfold POS_MAX in Hpk3, Hpk30.
      hide_impls.
      do 9 zstep. br_trap. do 6 zstep. br_trap. do 1 zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m4 end.
      match type of Hhead3 with context [bv_swrap 32 (k - ?u)] =>
        replace u with 0 in * by (vm_compute; reflexivity) end.
      assert (Ek : bv_swrap 32 (k - 0) mod 18446744073709551616 mod 4294967296 = k).
      { rewrite Z.sub_0_r, SysStep.swrap32_small by lia. rewrite !Z.mod_small by lia. reflexivity. }
      rewrite Ek in Hhead3. rewrite Ek.
      set (g4 := set_skip14 (g_skip g3 - k) (set_pos (x_pos (g_x g3) + k) g3)).
      unfold keep in KHin3.
      assert (Hin4 : u8arr usegs m4 inp3 (gz_bytes (b_data (g_in g3)))).
      { eapply u8arr_transport; [exact KHin3| exact MUs3| exact WMs3|]. unfold gz_bytes. rewrite length_map. cbn.
        split; [| exact I]. unfold zlen in Hdl3. lia. }
      assert (Hrel4 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m4 file g4).
      { rewrite Efile3.
        eapply (gz_rel_zin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                 m1 m4 g3 g4 nxt3 inp3 outp3 start3 (g_skip g3 - k) ni3 ni3 no3 ti3 to3 how3 eof3 past3 rst3 ao3
                 pad03 pad13 p13 p23 nxt3 start3 skip3 no3 how3 eof3 past3 rst3 ao3).
        - exact Hsz3.
        - exact Hfields30.
        - exact Hmem3.
        - rewrite <- Efile3. exact Hz3.
        - exact Hdisj3.
        - exact Hrng3.
        - eapply zf_hzin_keeps; [exact Hsz3| exact Epin3| exact Hdisj3| | exact WMs3].
          eapply munch_weaken; [| exact MUs3]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
          rewrite <- Efile3 in Hx. split; [lia| exact I].
        - rewrite <- Efile3. exact Hhead3.
        - rewrite <- Efile3. replace (s_ain (g_strm g4)) with 0 by (cbn; first [exact Hain3| symmetry; exact Hain3]). exact Hzs3.
        - refine (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj _ (conj G7 G8))))))). reflexivity.
        - exact Hin4.
        - intros Ha. exfalso. cbn in Ha. lia.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      assert (Hin_b3 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some g3))))
        by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile3; reflexivity).
      destruct (Lown c st1 m1 m4 _ (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo Henv3) as [Henv4 Hf4].
      { eapply munch_weaken; [| exact MUs3]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b3 Hx). lia. }
      { exact WMs3. }
      { exact Hmi3. }
      assert (Hzi4 : ZI g4 st1 m4).
      { split.
        { split; [exact Edir3|]. split; [cbn; lia|]. split; [cbn; lia|].
          split; [intros Ha; cbn in Ha; lia|]. split; [intros _ Ha; cbn in Ha; lia|]. split; [exact Esk3'|].
          split; [exact Hsin3| exact Hswt3]. }
        split; [exact Henv4|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr3 (Lmono _ _ _ _ _ _ _ [] [] Hf4 Hspm (fun x H => H)))|].
        split; [exact FR3|].
        split; [exact Efile3|]. split; [exact Efd3|]. split; [exact Emode3|].
        split; [exact Hrel4|].
        split; [apply zr_ok_skip; [exact Hok3| unfold POS_MAX in *; lia| lia]|].
        split; [split; [intros E; exfalso; exact (Hsz3 E)| exact (proj2 Hfresh3)]|].
        split; [exact Hmsg3| exact Houtk3]. }
      hide_impls.
      zstep. first [if_lit | idtac].
      hide_impls.
      zstep. brf Kd.
      - (* more zeros left: the next round *)
        ileave.
        rewrite (proj2 (Z.eqb_neq (g_skip g4) 0) ltac:(cbn; lia)). cbv iota.
        hide_impls.
        eapply IH; [exact Hzi4| exact Hfc3| cbn; exact Hsz3| cbn; lia].
      - (* all [skip] zeros in: 0 *)
        ileave.
        rewrite (proj2 (Z.eqb_eq (g_skip g4) 0) ltac:(cbn; lia)). cbv iota. rewrite gret_mret. apply implM_ret.
        hide_impls.
        zstep. zstep.
        hide_impls.
        apply (EPI g4 st1 m4 0); [exact Hzi4| exact Hfc3| left; reflexivity| intros _; cbn; lia
                                  | cbn; exact Hain3| intros _; reflexivity]. }
    hide_impls.
    zstep. brf Kb.
    - apply RND. unfold k. rewrite !signed64_small in Kb by lia.
      destruct (Z.gtb_spec (g_size gh) (g_skip gh)); [reflexivity| lia].
    - zstep. apply RND. unfold k. rewrite !signed64_small in Kb by lia.
      destruct (Z.gtb_spec (g_size gh) (g_skip gh)); [lia| reflexivity]. }
  (* the first round at 0x17e00: memset the start of [in], then on as the loop *)
  assert (FIRST : forall n gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s1' t3' t4' t5' t6' : word)
                         (F' : bvmap 5 word) (fc' : bv 32),
     ZI gh st mm -> frm0 fc' -> g_size gh <> 0 -> 0 < g_skip gh ->
     implM usegs (gz_zero_loop gops gfuel n gh true) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 file) s1'
                a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 124484) fc' None mm (seg_rom usegs))).
  { intros n gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s1' t3' t4' t5' t6' F' fc'
           Hzi Hfc' Hsz Hsk.
    destruct n as [|n]; [cbn [gz_zero_loop]; rewrite gunr_munr; apply implM_unr|].
    pose proof Hzi as (Hzk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk').
    pose proof Hzk as (Edir & Ep & Eps & Hsr & Hrr & Esk & Hsin & Hswt).
    pose proof Hok' as Hok''. gz_ok_parts Hok''.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    cbn [gz_zero_loop].
    set (k := if g_size gh >? g_skip gh then g_skip gh else g_size gh).
    assert (Hk : 0 < k <= g_skip gh /\ k <= g_size gh).
    { unfold k. destruct (Z.gtb_spec (g_size gh) (g_skip gh)); lia. }
    pose proof Hfields as Hfields0.
    destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    rewrite F6 in Hhead.
    unfold implM. apply impl_from_evt.
    hide_impls.
    zstep. zstep. rewrite zx32_wz by lia. zstep.
    match goal with |- evt _ ?P _ => set (PR := P) end.
    (* both arms of [n = min(skip, size)] meet at 0x17e10 with n in s1 *)
    assert (RND : forall s1v, s1v = Z_to_bv 64 k ->
                  evt usegs PR
                    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 file) s1v
                             (Z_to_bv 64 inp) (Z_to_bv 64 (g_size gh)) a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3' t4' t5' t6')
                        F' (Z_to_bv 64 124504) fc' None mm (seg_rom usegs))).
    { intros s1v Es1v. subst s1v PR.
      destruct (F1 Hsz) as (pin & Epin & Einp).
      assert (Hdl : zlen (b_data (g_in gh)) = 2 * g_size gh) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
      assert (Hsep_in : file + 248 <= inp \/ inp + 2 * g_size gh <= file).
      { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in D.
        cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
        rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
      assert (Hin_r : 0 < inp /\ inp + 2 * g_size gh < 2 ^ 63).
      { pose proof Hrng as R. unfold gz_fp, gz_allocs, fp_of in R. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in R.
        cbn [map fst snd] in R. apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
        rewrite <- Einp, Hdl in R. lia. }
      (* [in] split at [k]: memset's bytes, and the tail it keeps *)
      pose proof Hmem as Hm. destruct Hm as (Hin & _). specialize (Hin Hsz).
      rewrite <- (firstn_skipn (Z.to_nat k) (b_data (g_in gh))) in Hin.
      unfold gz_bytes in Hin. rewrite map_app in Hin. apply u8arr_app in Hin. destruct Hin as [HinA HinB].
      assert (EkA : Z.of_nat (length (map (Z_to_bv 8) (firstn (Z.to_nat k) (b_data (g_in gh))))) = k)
        by (rewrite length_map, length_firstn; unfold zlen in Hdl; lia).
      rewrite EkA in HinB.
      set (bsA := map (Z_to_bv 8) (firstn (Z.to_nat k) (b_data (g_in gh)))) in *.
      hide_impls.
      zstep. zstep. rewrite (Z.mod_small k 4294967296) by lia.
      hide_impls.
      zstep. zstep. ileave.
      (* memset(in, 0, k): no step of the model *)
      lazymatch goal with |- implM _ ?Mo _ _ _ => refine (implM_pure tt (fun _ => Mo) st Q _ _) end.
      pose proof Henv' as HenvM.
      change (owned dblocks iblocks (Some gh)) with ((g_self gh, GZ_STATE_SIZE) :: gz_owned dblocks iblocks gh) in HenvM.
      rewrite (zf_owned_split _ _ gh pin Hsz Epin) in HenvM.
      eapply implM_bind.
      { pose proof (Hmemset [(g_self gh, GZ_STATE_SIZE)] (zf_rest dblocks iblocks gh) pin (zlen (b_data (g_in gh))) k 0
                      bsA ltac:(lia) ltac:(lia) EkA) as HM.
        unfold call_contract in HM. cbn [gzio_callee_pc_u] in HM.
        eapply HM.
        - exact HenvM.
        - split; [rewrite <- Einp; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
          split; [lia|]. split; [rewrite Hdl; lia|]. rewrite <- Einp. exact HinA.
        - rewrite sp_minus by lia. pose proof (Hcstk CMemset). lia.
        - rewrite sp_minus by lia. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc'. }
      intros [] st1 ms1 Hpost1.
      destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                          FF1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
      subst ms1. destruct HR1 as [Ea0 Hzero].
      replace (ret_pc (Z_to_bv 64 124520)) with (Z_to_bv 64 124520) by (apply bv_eq; vm_compute; reflexivity).
      cbv beta.
      (* what memset kept: the state block, the tail of [in], gz_zero's frame *)
      assert (Hblk1 : agree_on mm m1 file GZ_STATE_SIZE).
      { eapply keeps_agree_iv; [exact Hkp1| right; left; reflexivity| cbn [fst snd]; rewrite <- Efile; lia|].
        cbn [fst snd]. rewrite <- Efile. lia. }
      pose proof (rw_cells_agree usegs mm m1 _ _ Hhead
                    ltac:(intros x Hx; apply Hblk1; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as Hhead1.
      pose proof (rw_cells_agree usegs mm m1 _ _ Hzs
                    ltac:(intros x Hx; apply Hblk1; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as Hzs1.
      assert (FR1 : rw_cells usegs m1 (bv_unsigned sp + -48) [CB 8 j0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (rw_cells_agree usegs mm m1 _ _ FR'). intros x Hx. cbn in Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
      assert (HinB1 : u8arr usegs m1 (inp + k) (map (Z_to_bv 8) (skipn (Z.to_nat k) (b_data (g_in gh))))).
      { apply (u8arr_agree usegs mm m1 _ _ HinB).
        eapply keeps_agree_iv; [exact Hkp1| left; reflexivity| |].
        - rewrite <- Einp. lia.
        - rewrite length_map, length_skipn. unfold zlen in Hdl |- *. rewrite <- Einp. lia. }
      assert (Hin1 : u8arr usegs m1 inp (gz_bytes (lput (b_data (g_in gh)) 0 (zrep k 0)))).
      { rewrite lput_zeros by lia. unfold gz_bytes. rewrite map_app. apply (proj2 (u8arr_app _ _ _ _)). split.
        - rewrite Einp. exact Hzero.
        - rewrite length_map. change (Z.of_nat (length (zrep k 0))) with (zlen (zrep k 0)).
          rewrite zlen_zrep by lia. exact HinB1. }
      clear Hhead Hzs FR' HinA HinB HinB1.
      pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
      pose proof (keep_intro _ Hin1) as KHin1. clear Hin1.
      pose proof (munch_refl [(file, file + 184)] m1) as MUs. pose proof (wmono_refl usegs m1) as WMs.
      unfold implM. apply impl_from_evt.
      hide_impls.
      zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m2 end.
      (* the handle is [g2] now: [in] zeroed at its start, next_in = in, avail_in = k *)
      set (g1 := set_inb (lput (b_data (g_in gh)) 0 (zrep k 0)) gh).
      set (g2 := set_src (SrcIn 0) (set_ain k g1)).
      assert (Elen : zlen (lput (b_data (g_in gh)) 0 (zrep k 0)) = zlen (b_data (g_in gh)))
        by (apply lput_len; [lia| rewrite zlen_zrep by lia; lia]).
      unfold keep in KHin1.
      assert (Hin2 : u8arr usegs m2 inp (gz_bytes (lput (b_data (g_in gh)) 0 (zrep k 0)))).
      { eapply u8arr_transport; [exact KHin1| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
        split; [| exact I]. unfold zlen in Elen, Hdl. lia. }
      assert (Hk12 : keeps usegs (zf_rest_ivs addr dblocks iblocks gh) mm m2).
      { apply (keeps_trans usegs _ mm m1 m2).
        - eapply keeps_sub; [exact Hkp1|]. apply not_outside_sub.
          apply Forall_cons.
          + exists (addr (g_self gh), addr (g_self gh) + GZ_STATE_SIZE). split; [right; left; reflexivity|].
            cbn [fst snd]. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB. lia.
          + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia]. right. right. exact Hiv.
        - eapply zf_hzin_keeps; [exact Hsz| exact Epin| exact Hdisj| | exact WMs].
          eapply munch_weaken; [| exact MUs]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
          rewrite <- Efile in Hx. split; [lia| exact I]. }
      assert (Hrel2 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 file g2).
      { rewrite Efile.
        eapply (gz_rel_zin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                 mm m2 gh g2 nxt inp outp start (g_skip gh) ni inp no ti to how eof past rst ao pad0 pad1 p1 p2
                 nxt start skip no how eof past rst ao).
        - exact Hsz.
        - exact Hfields0.
        - exact Hmem.
        - rewrite <- Efile. exact Hz.
        - exact Hdisj.
        - exact Hrng.
        - exact Hk12.
        - rewrite <- Efile. exact Hhead1.
        - rewrite <- Efile. exact Hzs1.
        - refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj _ (conj _ (conj (proj1 F8) _)))))))).
          + reflexivity.
          + intros _. cbn. lia.
          + (* next_in = in, the round's zeros from its start *)
            intros _. split; [intros _; cbn; left; split; lia| intros Hs0; exfalso; exact (Hsz Hs0)].
        - exact Hin2.
        - intros _. exists 0. split; [reflexivity|]. split; [lia|]. cbn. rewrite Elen, Hdl. lia.
        - reflexivity.
        - reflexivity.
        - exact Elen.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      assert (Hin_b : In (file, file + 248)
                        (fp_of addr ([(g_self gh, GZ_STATE_SIZE)] ++ (pin, zlen (b_data (g_in gh)))
                                     :: zf_rest dblocks iblocks gh)))
        by (left; cbn; rewrite Efile; reflexivity).
      destruct (Lown c st1 m1 m2 _ (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo Henv1) as [Henv2 Hf2].
      { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
      { exact WMs. }
      { exact Hmi1. }
      assert (Eown : owned dblocks iblocks (Some g2)
                     = [(g_self gh, GZ_STATE_SIZE)] ++ (pin, zlen (b_data (g_in gh))) :: zf_rest dblocks iblocks gh).
      { change (owned dblocks iblocks (Some g2)) with ((g_self g2, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g2).
        rewrite (zf_owned_split _ _ g2 pin Hsz Epin).
        replace (zlen (b_data (g_in g2))) with (zlen (b_data (g_in gh))) by exact (eq_sym Elen). reflexivity. }
      assert (Hzi2 : ZI g2 st1 m2).
      { split.
        { split; [exact Edir|]. split; [exact Ep|]. split; [exact Eps|].
          split; [intros _; exists 0; reflexivity|].
          split; [intros _ _; cbn; unfold in_off; cbn; lia|]. split; [exact Esk|].
          split; [intros _; exists 0; reflexivity| exact Hswt]. }
        split; [rewrite Eown; exact Henv2|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Ltrans _ _ _ _ _ _ _ _ _
                         (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H))
                         (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H))))|].
        split; [exact FR1|].
        split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
        split; [exact Hrel2|].
        split; [exact (zr_ok_round g1 k (zr_ok_inb gh _ Hok' Elen) ltac:(lia))|].
        split; [split; [intros E; exfalso; exact (Hsz E)| exact (proj2 Hfresh')]|].
        split; [exact Hmsg'| exact Houtk']. }
      hide_impls.
      zstep. zstep. zstep. ileave. rewrite gbind_mbind.
      hide_impls.
      eapply (CALLC g2 st1 m2 124544); [exact Hzi2| exact Hfc1| cbn; lia|].
      intros g3 r st3 m3 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc''
             Hzi3 Hfc3 Hr Hain3 Esz3 Hnf3 Ep3 Esk3.
      replace (ret_pc (Z_to_bv 64 124544)) with (Z_to_bv 64 124544) by (apply bv_eq; vm_compute; reflexivity).
      cbv beta iota zeta.
      destruct Hr as [-> | ->]; [| exfalso; specialize (Hnf3 Hsz); discriminate Hnf3].
      change (0 =? -1) with false. cbv iota.
      rewrite Hain3, Z.sub_0_r.
      (* the round's zeros counted at 0x17e3c: x.pos + k, skip - k *)
      clear Hhead1 Hzs1 Hfields0 F1 F2 F3 F4 F5 F6 F7 F8 Hmem Hz Hdisj Hrng KHin1 MUs WMs Hin2 Hrel2 Henv2 Hf2 Hzi2
            Hk12 Eown.
      assert (Hsz3 : g_size g3 <> 0) by (rewrite (Esz3 Hsz); exact Hsz).
      assert (Hsk3 : k <= g_skip g3) by (rewrite Esk3; cbn; lia).
      pose proof Hzi3 as (Hzk3 & Henv3 & Hfr3 & FR3 & Efile3 & Efd3 & Emode3 & Hrel3 & Hok3 & Hfresh3 & Hmsg3
                          & Houtk3).
      pose proof Hzk3 as (Edir3 & Ep3' & Eps3 & Hsr3 & Hrr3 & Esk3' & Hsin3 & Hswt3).
      pose proof Hok3 as Hok3'. gz_ok_parts Hok3'.
      destruct Hrel3 as (nxt3 & inp3 & outp3 & start3 & skip3 & ni3 & no3 & ti3 & to3 & how3 & eof3 & past3 & rst3
                         & ao3 & pad03 & pad13 & p13 & p23 & Hhead3 & Hzs3 & Hfields3 & Hmem3 & Hz3 & Hdisj3 & Hrng3).
      unfold gz_head in Hhead3. unfold GZ_OFF_STRM, zs_head in Hzs3. rewrite Hain3 in Hzs3.
      pose proof Hfields3 as Hfields30. destruct Hfields3 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
      rewrite G6 in Hhead3.
      destruct (G1 Hsz3) as (pin3 & Epin3 & Einp3).
      assert (Hdl3 : zlen (b_data (g_in g3)) = 2 * g_size g3) by (rewrite (Hinlen0 Hsz3), Emode3; reflexivity).
      assert (Hsep_in3 : file + 248 <= inp3 \/ inp3 + 2 * g_size g3 <= file).
      { pose proof Hdisj3 as D. unfold gz_fp, gz_allocs, fp_of in D.
        rewrite (zf_owned_split _ _ g3 pin3 Hsz3 Epin3) in D.
        cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
        rewrite <- Efile3, <- Einp3 in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl3 in D1. lia. }
      pose proof Hmem3 as Hm3. destruct Hm3 as (Hin3 & _). specialize (Hin3 Hsz3).
      pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi3.
      pose proof (keep_intro _ Hin3) as KHin3. clear Hin3.
      pose proof (munch_refl [(file, file + 184)] m3) as MUs3. pose proof (wmono_refl usegs m3) as WMs3.
      unfold implM. apply impl_from_evt.
      assert (Hpk3 : - POS_MAX <= x_pos (g_x g3) + k <= POS_MAX) by lia.
      assert (Hpk30 : - POS_MAX <= x_pos (g_x g3) <= POS_MAX) by lia.
      unfold POS_MAX in Hpk3, Hpk30.
      hide_impls.
      do 9 zstep. br_trap. do 6 zstep. br_trap. do 2 zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m4 end.
      match type of Hhead3 with context [bv_swrap 32 (k - ?u)] =>
        replace u with 0 in * by (vm_compute; reflexivity) end.
      assert (Ek : bv_swrap 32 (k - 0) mod 18446744073709551616 mod 4294967296 = k).
      { rewrite Z.sub_0_r, SysStep.swrap32_small by lia. rewrite !Z.mod_small by lia. reflexivity. }
      rewrite Ek in Hhead3. rewrite Ek.
      set (g4 := set_skip14 (g_skip g3 - k) (set_pos (x_pos (g_x g3) + k) g3)).
      unfold keep in KHin3.
      assert (Hin4 : u8arr usegs m4 inp3 (gz_bytes (b_data (g_in g3)))).
      { eapply u8arr_transport; [exact KHin3| exact MUs3| exact WMs3|]. unfold gz_bytes. rewrite length_map. cbn.
        split; [| exact I]. unfold zlen in Hdl3. lia. }
      assert (Hrel4 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m4 file g4).
      { rewrite Efile3.
        eapply (gz_rel_zin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                 m3 m4 g3 g4 nxt3 inp3 outp3 start3 (g_skip g3 - k) ni3 ni3 no3 ti3 to3 how3 eof3 past3 rst3 ao3
                 pad03 pad13 p13 p23 nxt3 start3 skip3 no3 how3 eof3 past3 rst3 ao3).
        - exact Hsz3.
        - exact Hfields30.
        - exact Hmem3.
        - rewrite <- Efile3. exact Hz3.
        - exact Hdisj3.
        - exact Hrng3.
        - eapply zf_hzin_keeps; [exact Hsz3| exact Epin3| exact Hdisj3| | exact WMs3].
          eapply munch_weaken; [| exact MUs3]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
          rewrite <- Efile3 in Hx. split; [lia| exact I].
        - rewrite <- Efile3. exact Hhead3.
        - rewrite <- Efile3. replace (s_ain (g_strm g4)) with 0 by (cbn; first [exact Hain3| symmetry; exact Hain3]).
          exact Hzs3.
        - refine (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj _ (conj G7 G8))))))). reflexivity.
        - exact Hin4.
        - intros Ha. exfalso. cbn in Ha. lia.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      assert (Hin_b3 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some g3))))
        by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile3; reflexivity).
      destruct (Lown c st3 m3 m4 _ (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo Henv3) as [Henv4 Hf4].
      { eapply munch_weaken; [| exact MUs3]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b3 Hx). lia. }
      { exact WMs3. }
      { exact Hmi3. }
      assert (Hzi4 : ZI g4 st3 m4).
      { split.
        { split; [exact Edir3|]. split; [cbn; lia|]. split; [cbn; lia|].
          split; [intros Ha; cbn in Ha; lia|]. split; [intros _ Ha; cbn in Ha; lia|]. split; [exact Esk3'|].
          split; [exact Hsin3| exact Hswt3]. }
        split; [exact Henv4|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr3 (Lmono _ _ _ _ _ _ _ [] [] Hf4 Hspm (fun x H => H)))|].
        split; [exact FR3|].
        split; [exact Efile3|]. split; [exact Efd3|]. split; [exact Emode3|].
        split; [exact Hrel4|].
        split; [apply zr_ok_skip; [exact Hok3| unfold POS_MAX in *; lia| lia]|].
        split; [split; [intros E; exfalso; exact (Hsz3 E)| exact (proj2 Hfresh3)]|].
        split; [exact Hmsg3| exact Houtk3]. }
      hide_impls.
      zstep. first [if_lit | idtac].
      hide_impls.
      zstep. brf Kd.
      - (* all [skip] zeros in: 0 *)
        ileave.
        rewrite (proj2 (Z.eqb_eq (g_skip g4) 0) ltac:(cbn; lia)). cbv iota. rewrite gret_mret. apply implM_ret.
        hide_impls.
        zstep. zstep.
        hide_impls.
        apply (EPI g4 st3 m4 0); [exact Hzi4| exact Hfc3| left; reflexivity| intros _; cbn; lia
                                  | cbn; exact Hain3| intros _; reflexivity].
      - (* more zeros left: on to the loop with s3 = -1 *)
        hide_impls.
        zstep. ileave.
        rewrite (proj2 (Z.eqb_neq (g_skip g4) 0) ltac:(cbn; lia)). cbv iota.
        eapply LOOP; [exact Hzi4| exact Hfc3| cbn; exact Hsz3| cbn; lia]. }
    hide_impls.
    zstep. brf Kb.
    - apply RND. unfold k. rewrite !signed64_small in Kb by lia.
      destruct (Z.gtb_spec (g_size gh) (g_skip gh)); [reflexivity| lia].
    - zstep. apply RND. unfold k. rewrite !signed64_small in Kb by lia.
      destruct (Z.gtb_spec (g_size gh) (g_skip gh)); [lia| reflexivity]. }
  (* at 0x17de4, the buffers allocated: the pending input compressed first, if any *)
  assert (AINT : forall gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s1' t3' t4' t5' t6' : word)
                        (F' : bvmap 5 word) (fc' : bv 32),
     ZI gh st mm -> frm0 fc' -> g_size gh <> 0 -> 0 < g_skip gh ->
     implM usegs (gbind gops (if negb (s_ain (g_strm gh) =? 0) then gz_comp gops gfuel gh Z_NO_FLUSH
                              else gret gops (gh, 0))
                    (fun x => match x with
                              | (g1, r1) => if r1 =? -1 then gret gops (g1, -1)
                                            else gz_zero_loop gops gfuel gfuel g1 true
                              end)) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 file) s1'
                a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 124456) fc' None mm (seg_rom usegs))).
  { intros gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s1' t3' t4' t5' t6' F' fc'
           Hzi Hfc' Hsz Hsk.
    pose proof Hzi as (Hzk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk').
    pose proof Hzk as (Edir & Ep & Eps & Hsr & Hrr & Esk & Hsin & Hswt).
    pose proof Hok' as Hok''. gz_ok_parts Hok''.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    assert (Hain31 : s_ain (g_strm gh) < 2 ^ 31).
    { destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [E|Ha]; [lia|].
      destruct (Hsr Ha) as [off Eoff]. pose proof Hmem as (_ & _ & Hus & _). specialize (Hus Ha). rewrite Eoff in Hus.
      specialize (Hrr Hsz Ha). unfold in_off in Hrr. rewrite Eoff in Hrr. lia. }
    unfold implM. apply impl_from_evt.
    hide_impls.
    zstep. rewrite sx32_wz by lia. zstep. brf Ka.
    - (* nothing pending *)
      assert (Ha0 : s_ain (g_strm gh) = 0) by (first [exact Ka| apply (mod64_int_eq_l _ 0 Ka); lia]).
      ileave. rewrite Ha0. change (negb (0 =? 0)) with false. cbv iota.
      rewrite gbind_mbind, gret_mret. apply implM_ret_bind. cbv beta iota. change (0 =? -1) with false. cbv iota.
      eapply FIRST; [exact Hzi| exact Hfc'| exact Hsz| exact Hsk].
    - assert (Ha : s_ain (g_strm gh) <> 0) by (first [exact Ka| intro E; apply Ka; rewrite E; reflexivity]).
      hide_impls.
      zstep. zstep. zstep. ileave.
      rewrite (proj2 (Z.eqb_neq _ _) Ha). change (negb false) with true. cbv iota. rewrite gbind_mbind.
      hide_impls.
      eapply (CALLC gh st mm 124476); [exact Hzi| exact Hfc'| exact Hain31|].
      intros g1 r st1 m1 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc''
             Hzi1 Hfc1 Hr Hain1 Esz1 Hnf1 Ep1 Esk1.
      replace (ret_pc (Z_to_bv 64 124476)) with (Z_to_bv 64 124476) by (apply bv_eq; vm_compute; reflexivity).
      cbv beta iota.
      destruct Hr as [-> | ->].
      + change (0 =? -1) with false. cbv iota.
        unfold implM. apply impl_from_evt.
        hide_impls.
        zstep. zstep. first [if_lit | idtac]. ileave.
        eapply FIRST; [exact Hzi1| exact Hfc1| rewrite (Esz1 Hsz); exact Hsz| rewrite Esk1; exact Hsk].
      + (* -1: not once allocated *)
        exfalso. specialize (Hnf1 Hsz). discriminate Hnf1. }
  (* the prologue: the frame, the size test, gz_init when nothing is allocated *)
  pose proof Hf as Hfa. destruct Hfa as [[_ Hrel] _].
  pose proof Hrel as Hrel0. rewrite Hfile in Hrel0.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. clear Hzs Hfields Hmem Hz.
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_zero.
  unfold implM. apply impl_from_evt.
  hide_impls.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as HAal. rewrite <- Hfile in HAal.
  rewrite ?gzw_wz.
  do 9 zstep. br_trap. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into mP end.
  assert (HenvP : forall O, env c s m O sp tp lo -> munch [(lo, bv_unsigned sp)] m mP -> wmono usegs m mP ->
                  mem_inv usegs mP -> env c s mP O (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo).
  { intros O HO HMU HWM HMI. eapply (Lpush c s m mP O sp _ tp lo HO); [rewrite sp_minus by lia; lia| |exact HWM| exact HMI].
    eapply munch_weaken; [| exact HMU]. intros x Hx. destruct Hx as [Hx1 _]. split; [exact Hx1| exact I]. }
  assert (Hrel1 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mP (addr (g_self g)) g).
  { apply (gz_rel_keep addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep (fun r => r) m mP g);
      [exact Hrel0| lia| |].
    - eapply disj_all_keeps; [exact MU| exact WM|]. unfold gz_fp. refine (Forall_impl _ _ Hss_all).
      intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *. split; [lia| exact I].
    - intros bs off ua Esrc Ha. destruct (Hsrc Ha) as [o Eo]. rewrite Eo in Esrc. discriminate Esrc. }
  assert (Hzi0 : ZI g s mP).
  { split.
    { split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [exact Hsrc|]. split; [exact Hrm|]. split; [intros _; reflexivity|]. split; intros Hx; exact Hx. }
    split; [exact (HenvP _ Henv MU WM Hmi)|].
    split; [exact (Lloc c s m mP sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia]))|].
    split; [exact FR|].
    split; [exact Hfile|]. split; [reflexivity|]. split; [exact Hmode|].
    split; [rewrite Hfile; exact Hrel1|]. split; [exact Hgok|]. split; [exact Hfresh|]. split; [exact Hmsgok| exact Houtok]. }
  rewrite sx32_wz by lia. zstep. brf Ksz.
  - (* buffers allocated: on at 0x17de4 *)
    assert (Hsz : g_size g <> 0) by (intro E; apply Ksz; rewrite E; reflexivity).
    ileave. rewrite (proj2 (Z.eqb_neq _ _) Hsz). rewrite gbind_mbind, gret_mret. apply implM_ret_bind.
    cbv beta iota. change (0 =? -1) with false. cbv iota.
    eapply AINT; [exact Hzi0| exact Hfc| exact Hsz| lia].
  - (* nothing allocated yet: gz_init, then on at 0x17de4 (or -1) *)
    destruct (proj1 Hfresh Ksz) as (Hain0 & Hz0).
    assert (Hout0 : g_direct g <> 0 -> b_ptr (g_out g) = None) by (intros Hd; exact (proj1 (proj2 Hfresh Hd))).
    hide_impls.
    zstep. zstep. ileave.
    rewrite (proj2 (Z.eqb_eq (g_size g) 0) Ksz). rewrite gbind_mbind.
    eapply implM_bind.
    { eapply (Hinit g file Ksz Hmode Hain0 Hz0 Hout0 Hmsgok).
      - exact (HenvP _ Henv MU WM Hmi).
      - split; [| reflexivity]. split; [split; [exact Hfile| rewrite Hfile; exact Hrel1]| exact Hok].
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc. }
    intros [g0 r0] st0 ms0 Hpost.
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
                       F0 & fc0 & m1 & Ems & Hfc0 & Henv1 & Hfr1 & Hkp1 & HR1).
    subst ms0. cbn [fst snd] in Henv1, HR1.
    destruct HR1 as ([[Ea0 Hgzf1] [Hfresh1 [Hmsg1 Houtk1]]] & Hr0 & Efd0 & Emode0 & Eain0 & Epos0 & Eseek0 & Eskip0
                     & Esrc0 & Edir0 & Esw0).
    subst b0.
    replace (ret_pc (Z_to_bv 64 124448)) with (Z_to_bv 64 124448) by (apply bv_eq; vm_compute; reflexivity).
    assert (FR1 : rw_cells usegs m1 (bv_unsigned sp + -48) [CB 8 j0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs mP m1 _ _ FR). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
    pose proof Hgzf1 as [[Hfile1 Hrel1'] Hok1]. destruct (Hok1 g0 eq_refl) as [Hgok1 _].
    assert (Hzi1 : ZI g0 st0 m1).
    { split.
      { split; [exact Edir0|]. split; [lia|]. split; [rewrite Epos0, Eskip0; reflexivity|].
        split; [intros Ha; exfalso; apply Ha; rewrite Eain0; exact Hain0|].
        split; [intros _ Ha; exfalso; apply Ha; rewrite Eain0; exact Hain0|].
        split; [intros E; exfalso; exact (E Ksz)|]. split; [intros [o Eo]; exists o; rewrite Esrc0; exact Eo| intros _; exact Esw0]. }
      split; [exact Henv1|].
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Lloc c s m mP sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia]))
                       (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H)))|].
      split; [exact FR1|].
      split; [exact Hfile1|]. split; [exact Efd0|]. split; [rewrite Emode0; exact Hmode|].
      split; [exact Hrel1'|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1| exact Houtk1]. }
    cbv beta iota.
    destruct Hr0 as [[-> Hsz0] | ->].
    + (* gz_init gave the buffers *)
      change (0 =? -1) with false. cbv iota.
      unfold implM. apply impl_from_evt.
      hide_impls.
      zstep. zstep. first [if_lit | idtac]. ileave.
      eapply AINT; [exact Hzi1| exact Hfc0| exact Hsz0| rewrite Eskip0; lia].
    + (* gz_init failed: -1 *)
      change (-1 =? -1) with true. cbv iota. rewrite gret_mret. apply implM_ret.
      hide_impls.
      zstep. zstep. first [if_lit | idtac].
      hide_impls.
      apply (EPI g0 st0 m1 (-1)); [exact Hzi1| exact Hfc0| right; reflexivity| intros E; discriminate E
                                  | rewrite Eain0; exact Hain0| intros E; exfalso; exact (E Ksz)].
Qed.

End Zero.
