(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 6def6b48f41b405b38965c74c96efbef *)
                                                  
(** * GzP.GzWriteP — gz_write's contract on gzio_fuzzer's image (c2), zlib 1.4
(* reloc_lits: moved to the unpatched link (inv3) *)

    gz_write (gzwrite.c 1.4, at 0x179e0): nothing for [len] = 0; gz_init when nothing is allocated yet; a pending
    skip's zeros (gz_zero, when [skip] is not 0); then a small write ([len] < [size]) copied into [in] after the
    pending input (musl's memcpy), compressing whenever [in] fills, or a large one handed to gz_comp straight from
    the caller's buffer (one round: [len] < 2^31, below UINT_MAX; [x.pos] moved by what gz_comp consumed, all of
    it, and [next_in] back at [in] afterwards).  The callees by their statements:
    [GzContracts.gz_init_stmt] / [gz_comp_stmt2] / [gz_zero_stmt] (proved: GzInit, GzComp, GzZero; gz_comp
    cannot fail once allocated, so neither can gz_zero) and [memcpy_cspec], a section hypothesis for the instance
    (its bridge: GzFP/P/F_memcpy's [memcpy_spec]); the caller's world by [GzEnvLaws.env_laws]; the caller's
    buffer lies above [sp], and everything the gz layer owns below the stack ([GzEnvLaws.law_heap_below]). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import TacG1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzCallees
     GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall GzInit GzComp GzZFrame.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzWriteP () := KReplay.lz_vm "##^$I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2Gz6GzDefs4gzst00I47Corelib4Init9Datatypes4li!sF17Numbers7BinNums1Z00C!tiq;GzContracts5gz_ok!tm25Logic2eq!tIt!v4'zlen!t%y6b_data!u-zg_in!vK83and00C56Stdlib6ZArith6BinInt1Z2leK!xQ?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!tS=opp!z_~7POS_MAX!yDzx_have!t'y3g_x!vzG1!uR|nex!yT>mul!tHzg_siz!vtz5x_pos!z0~6in_int!v9|mode!#4M{fd!u-|wa!v3{8g_direc!t,z5g_how!t&y7g_star!u0}eof!x@|past!v5|leve!#3fy:g_strategy!u5|rese!~b}skip!t'}eek!#EG<bool!#@8=3eqb!{3}rr!t&zs_ain!vp}trm!t'zs_nou!z#{s_aoutC!#F/7no!~Z{GZ_READ!t+r5GzRel8out_li!#C9z5g_out!|K,5Lists7ListDef6Forall00C!|l;3sn!#<o|path!#5F{ag!|O|7set!#C:u!t+/!u2~et_inb!#Utx3gzx!#Us>prod00!tJy5gzbuf!tL>6option!tN{6gzstrm00K!t,x!#Yo$1!#5R78eq_ind_r!sD87and_indK!#U>;1!v0|_src!#Ykz!{1$src".
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.flia ::= flia_g1.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Tac.zt_ins Wq A sT k kfail ::= zt_ins_g1 Wq A sT k kfail.
Section Write.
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
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable wr_ok : St -> Z -> Prop.

(** memcpy(q + off, S, |bs|) into the owned block [q] of [n] bytes (readable and writable there) from [bs]
    readable at [S], apart: [bs] written there, the rest of [q] and the other owned blocks kept, [q + off] back
    in a0. *)
Definition memcpy_cspec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (q : ptr) (n off S : Z) (bs : list Z) (old : list byte),
  0 <= off -> off + zlen bs <= n -> Z.of_nat (length old) = zlen bs ->
  call_contract psegs env frame (gzio_callee_pc CMemcpy) (cstack_of CMemcpy) (O1 ++ (q, n) :: O2) (mret tt) []
    ((addr q, addr q + off) :: (addr q + off + zlen bs, addr q + n) :: fp_of addr (O1 ++ O2)) (fun _ => O1 ++ (q, n) :: O2)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ => a0 = wz (addr q + off) /\ a1 = wz S /\ a2 = wz (zlen bs)
       /\ 0 < addr q /\ addr q + n < 2 ^ 63 /\ u8arr psegs m (addr q + off) old /\ bytes_at psegs m S (gz_bytes bs)
       /\ (S + zlen bs <= addr q + off \/ addr q + off + zlen bs <= S))
    (fun _ _ m' a0' => a0' = wz (addr q + off) /\ u8arr psegs m' (addr q + off) (gz_bytes bs)).

Hypothesis Hlaws : env_laws psegs addr env frame client.
Hypothesis Hinit : gz_init_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Hypothesis Hcomp : gz_comp_stmt2 psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                     iblocks env frame wr_ok.
Hypothesis Hzero : gz_zero_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                     iblocks env frame wr_ok.
Hypothesis Hmemcpy : memcpy_cspec.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.
Hypothesis Hstk_init : 64 + stack_of FGz_init <= stack_of FGz_write.
Hypothesis Hstk_comp : 64 + stack_of FGz_comp <= stack_of FGz_write.
Hypothesis Hstk_zero : 64 + stack_of FGz_zero <= stack_of FGz_write.
Hypothesis Hstk_memcpy : 64 + cstack_of CMemcpy <= stack_of FGz_write.
Hypothesis Hzrd_keep : zrd_keep_law psegs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law psegs addr zri iblocks.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis Hheap : law_heap_below addr env.

(** What gz_write keeps of its entry handle [g] in the current one [gh], [d] of its bytes in: the direct flag,
    the position not lowered, the position used grown by at most [d], no caller buffer pending and room after
    the input, and the pending input from the start of [in] if it was so at entry. *)
Definition wk (g gh : G) (d : Z) : Prop :=
  g_direct gh = g_direct g /\ x_pos (g_x g) <= x_pos (g_x gh) /\ gz_used gh <= gz_used g + d
  /\ src_ok gh /\ room_ok gh
  /\ ((s_ain (g_strm g) <> 0 -> in_off g = 0) -> s_ain (g_strm gh) <> 0 -> in_off gh = 0)
  (* w_back's two appended clauses *)
  /\ (src_in g -> src_in gh) /\ (size_want g -> size_want gh).

(** gz_write's frame (entry [sp], ra and s0..s5 saved) and the handle [gh] in state [st] and memory [mm], the
    caller's buffer still there: what holds at every point of its body between calls. *)
Definition winv (ra sp tp s0 s1 s2 s3 s4 s5 : word) (c : Cl) (s : St) (m : mem) (lo file Bf : Z) (buf : list Z)
    (g : G) (d : Z) (gh : G) (st : St) (mm : mem) : Prop :=
  wk g gh d
  /\ env c st mm (owned dblocks iblocks (Some gh)) (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo
  /\ frame c s st m mm sp []
  /\ (exists j, rw_cells psegs mm (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
  /\ file = addr (g_self gh) /\ g_fd gh = g_fd g /\ g_mode gh = GZ_WRITE
  /\ gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm file gh /\ gz_ok gh
  /\ fresh_ok gh /\ msg_ok gh /\ out_ok gh
  /\ bytes_at psegs mm Bf (gz_bytes buf).

Lemma wr_ok_src : forall (g : G) v, gz_ok g -> gz_ok (set_src v g).
Proof. intros g v H. unfold gz_ok in *. destruct g; cbn in *. exact H. Qed.

(** A copy round's handle: [in]'s bytes replaced (as many), [avail_in] and [x.pos] moved. *)
Lemma wr_ok_cp : forall (g : G) l a p, gz_ok g -> zlen l = zlen (b_data (g_in g)) -> 0 <= a < 2 ^ 32 ->
  - POS_MAX <= p <= POS_MAX -> gz_ok (set_pos p (set_ain a (set_inb l g))).
Proof. ltac2:(KReplay.run1z (kr_t_GzWriteP ()) [] "#1s[p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10p,3ptrp,2DSp,2ISO3g001MS11g001mS12O1Q12Q12g002KS13!sX3f3O4g003lS14!sM%4FS15Q12f3O2Q!s0$g005aS16!sb%g007>S17!sp44O4O2O2!tR$8YS18g0094S19g009PS1:f3O2g009nS1;f3g00:JS1<g00:gS1=g00;ES1>g00;jS1?O1O1S1@Q1=Q1>!s%1!sB$O1S1A!s,%BO1S1CO2S1DO2O2Q18Q!tD$<OS1Eg00<lS1FO1!uH%9f3Q1F!sN%!v_4!sa$8Q19Q1:g00>OS1Gg00?lS1H!ug40O4S1IO1S1JO2Q1;Q1JQ1<Q!u&$g00AFS1KQ!s%,!u+&O1S1LO1O2S1M!t|+!tA,AkS1NQ!s}%O!t~$Q1Og00CHS1PQ1@g00CeS1Q!t\9RO2S1S!s}2EQ1FO1g00EBS1T!t&&U!t&&U!v'+8g00F^S1Vg00H@S1W!t19XO1!t#$Vg00I]S1Y!sM7!sJ&!uM&Q1R!v?&RQ!uk4=Q1AO1S1Zg00K8S1[!tE9\!t~&\!y#7!s%/KQ1LO1S1]!w5'!s$/S1^!tM+Vg00LUS1_!u7>Vg00N4S1`!u[Eg00OPS1a!u59b!uw&b!y8+Q!tp$2S1c!t`0PnS1d!t`BRJS1e!sJBSgS1f!sJBUES1g!sJBVfS1h!utHXDS1i!ut9j!ut&jQ!ud-!#3v%YaS1k!s]7g00[>S1l!sM%[^S1m!sh$:O2!yj$=!|a$n010!s#$20000O3!u/+\;S1n!u/H]WS1o!sJ,g00_3S1p!uA9qO3S1r!uF&rQ!#3x,!sw,`PS1s!s_,Q!s[%t!{$&tQ!}X1!s^,amS1u!s^4v!t;&v!t;&g00cJS1w!v`%Q1Xg00ccS1xO3O1!sr$!sj0!u>51O4O3Q1P!zF$Q!sE7S1yO2O2pB1000!tx&!t>+RQ1:!t9%!s6%5!s+$!#8l%Q!#8g51!#8g$S1z!tC$l!sV$mQ!#3g51O4Q1xO2S1{!xN'Q1@!xQ1Q!tj$3!tj%!#4d$eAS1|!wu7!tq8g00f_S1}!tv;!ts-{!}a'!z#4!tT6h;S1~!#<\$!vO$;Q1:f!v\$;f0!#4d0B!#4@'2O2i201cpB0120S20g00h\S21!vm'1Q12O1g00i9S22!{683S23!{_&;!ub&23O2Q1CO2!{r%jVS24!{r9O2!s$S!vs/f8O2Q1z!tL&!#8='GQ!#;u4g00l4S25!tU47g00mRS26!s@48g00o0S2!yi59f2O5O5O5S28O4S29O1S2!~w$;Q2:!#9[4:Q1NQ!sL%;!}=%2;!{h<Q!sz%<O2S2=O!#<:6Q1T!st&>!st&>!#<5+Q1V!{B6!s{&?!#6Y&Q!#<#4!sI$!#<$12<!uK&<!uK5ZQ!#;s4!t5&@!te&@Q!#;7-Q!#;24!tB/VQ!#;-4!tb7!#;&4!tD&A!tz&A!#85-VQ!#:n4!tD2e!sFBf!sFBg!sFBh!uLHi!uL:B!uL&B!#:[2Q!#:V4!sY$!#59+2B!#:MHQ!#:H4!tq8!#:D,!#8#5!t~&CO3S2D!u'&D!#:@5Q!#:;/!sV%E!yG&EQ!{Y1!sY+u!sY4F!t1&F!t1+!#8q&2?Q!#:+KQ!~p68Q!~k69Q!~f6:f3!~f'G!#:t?Q2GO4S2HO!#:u:2<!#:uQ!sx$O!#8~0!#:s6!sN$!#:t$2I!#:t<!ti$!#9F+Q!#:o4!yr&!tl8}!tlF2I!#:l<!tL4~!sX$0Q!#:#2Q!#9z4!zh%3S2J!#9{2JO!#9{'Q!#9v4!{H&O2!s$Si212HlpB1121i221H!s1$2f!wi&g010N!#<v$g011j!u71O2S2K!sD+2JS2L!sG%O1Q!s1-!#=]%!s%Bg013hQ2KO1g014J!uR,!}#3!#;W815iS2M!{;4GfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OKS2NO4S2OO1S2P!}L&P!#;K:!sL$Q!~M&Q!|?>!sz$RO2S2!#P_8Q1T!st&T!st&T!#;KD!s{$U!#;K?N!#;K4!#PM%2R!#;KJ!t5$V!te&V!#;KDN!#;KAN!#;KG!tD$W!tz&W!#;KDN!#;KAN!#;KAN!#;KAN!#;KAN!#;KG!uL$X!uL&X!#;KGN!#;K/X!#;K]N!#;KT!t~$YO3S2Z!u'&Z!#;KD!sV$[!yG&[Q2!#N`6!#;K1!sY$\!t1&\!#;K4U!#;KN!~d5H!~fQOKS2]!#;IA]O4S2!{q$!#;I8!#O@R!sx$O2O2S2_!#;LC]!#;L'`!#;L=^!#;LDN!#;LN]!#;L3`!#;L=^!#;L^N!#;L$a!#;L2aO!#;L@NO!#NEdgO2Q2_O3g017F!v95fBO!wl$b!s;$!#:7/fIO1!{&%!s2%!#9,8!sL'9!s2&!y{%fEO2S2!~n$S2d!sY-!#8o$!td$19fg!#8e-!sG+MO1S2efH!tK$fH!tF$S2fO2S2g!sP,2efG!sH%G!th&S2h!tk/!tR%iQ1;fE!sj&jO2S2k!sK-ZfD!tX%D!#8X%S2l!t10!#L#$fA!t1+m!sE0?!sE%?!sE+n!tP0=!sE%=!#5q%S2o!sd0!#O$$f!#O#&S2p!sE0;!sE%;!sE+q!sE0!#R3$f!#R2&S2r!sE09!sE%9!sE+s!sE08!sE%8!sE+t!u007!sE%7!u0+u!sB$4Q12f6!~,+f7!#7gBS2v!tE05!s~%5!tE+w!tE0hO2S2xQ1;fh!#7@Bf3O3S2y!x,$Q2yQ!z+'z!sX'!s[+u!s[3{!tS$Q2{!#7A2fH!#7@9f!}w$|!{C&FO2S2}!#6&+S2~!t=$!sl'E!#6+%S30!s8&1!#5[-fI!#5E$31!#5E;!t1$3!#5GC!#M74g!#M76h!#M76i!#9Q6JfI!#9UNOKS3!#M}&34!#6|9fC!w_$35!uz,31!#6i;fFO2O3S36!#6kEfFO3S37!#6U13!zz$C!yQ&!z4$>!z4%>!z4'38!s,%9O2!s$Oi231zpB0123g017dS3:!y}-GfH!#6/,H!#6/'S3;!zN1N!sO'9!s2&!ym&DO2S3<!sY%=!sY-!#G{'!s^-!s2$!#6<,!#5Q-2ef!#T0$fF!#5N$3>O2S3?!tT/!t;%@Q1;fD!sK&AO2S3B!sK-Zf!vc$9fC!#5s&3C!t40@!t4%@!u_+DQ18Q3!}50!#5;,!}W%3E!t~$q!s+$r!s+$s!s+$t!t&0!#4/+!t&&F!s|06!sE%6!s|+G!sB$!|{$5!|x,6!#4NC3H!tE04!s~%4!tE+I!tE/!#E9/f!zf$!#x/%3J!#4^C!sU$K!x-%3KQ!xX'L!sX'!#4^7!s[$M!t2&M!#4^3G!#4^,2{Q2c!#4C,3N!sz$!sQ'D!#4C'O!}]&!}H/1m!#5R$2S3P!#4D<EO2S3Q!#4D&S3R!t0$!#4G5!#3`4!#3^Of2OKS3S!#3W'2b!#3B,P!#3B<E!#3B$T!#3BFEO3S3UO3S3V!sO$!#3E'UO!#3E$S3W!y-,!#=`+!y-&X!s,%YO2!s$MQ18Q!~k%!~>6ff!|{%f!~4&S3ZQ!~7+!}s%!}T%!};%!|z/!|aA!|H%!|/%!{T%!{;1fgO2S3[Q1;fg!yw&S3\!sN$!zZ$!y^%!xZ=!#9{4f!#9{6g!#9{6hQ3S!#96&]O4S3^Q!x+'S3_Q!v}QO2!v|&!#EH5Q1T!#F$,!s2$!#6<-gQ!w1+!#DN$!#D5$!#Ct$!#C[$!#CB$!#C%$!w1;!#A\$!#A%$!#@h0!#3@03O3S3`!~4&`!#3@,!#@L$!#?5$!#>{&!#<=2!wh&aQ!#>^C33O4Q!#<8'!#;4PQ3:!y5&iO2S3bQ1;fi!tx$S3c!uP1GfJ!#;?,J!#JH;J!#;<,JO1Q2}O!#Ir3FO1fh!{o%h!#J;32efI!}>%I!}>+!xY$!#J6-1:!#As$eQ3>!t+0Zf!#iA$fE!#[<-!t#'!#l:$fB!t#+fQ!|t+!t#+!#?-+!#9l%!tF$3XQ!y0>!sc+!#H@+!#Xv0f7!#7&+8!#X_G!u&'!#;K+!w6/3bQ3cO!#:#=4O3S3!w'%Q3h!wM2!sX'2|!t'$Q2|!#9k3I!#GK:5!#Vb&fGO!#VI9fF!#VH>fE!t8%!#:4,J!#:4%i!#:4<GO!#GOUh!#4R6i!#4R6j!#:m6K!#GQPOK!#5<$!#:p'3a!#:p,i!#:p<G!#VvIfGO3S3j!#G12jO!#G1%2nO2!s$SQ!~T%j!xo$!~n'!}Z&jO2S3kQ19fj!}]$S3l!z/1GfL!~s-L!~s<L!~s-L!#G1'HO2S3m!sV-3kQ3lO!}i1K!{e%K!}i+n!sE0!#Bx$fJ!#F]%oO2S3!#Sg,1:!t4%qQ2f!te0Z!#VV$9fG!#3-6!v%$AO2S3!~B$!#3,$!sx+!#G8+!#3#%!#8k$!tg$!#=B%!#333!sc+!#U#+!#3#19!{u,:!#3#F!#Tz1kO2S3tQ1;fk!#E{C6O3S3u!wX%3uQ!wJ0!sX,u!sX3!$3P%3v!#333K!#33:7!#33'IO!#33:H!#33?GO!#332L!#33%w!#33<I!#33Vj!#336k!#336l!#336MfL!#37N!#333!un2F!un13w!#3E<I!#3EJIO3S3x!#3E2xO!#3E&mO2!s$SQ!~~%k!~~$!#?5'Q1GfNO1O2S3y!~{&N!~{&S3!#ZZ&3yQ3z!ze3N!s^%!#32%N!#32'JO2S3{O!{=1!#4U%l!sV$fl!#?16!#Ml$fM!tJ&|O2S3}!sH0L!sH%L!sH&~O2S40!tc/!tJ$41Q3o!tK0Z!#@5$9fI!#3H,!#I9%r!sf0!#?\+!#36$4!sQ$!#EM$!#?b$!#3B4!#Id$!|/%;!{b,<!~xH!tM1m!tM%m!~uD8O3S4!$LS$Q43Q!w51!~u8!sX$!#ST$Q44!~u4M!~u;9!~u+KO!~u;J!~u@IO!~u3N!~u%45!~u=K!~uWl!~u7m!~u7n!~u7OfN!~yO!~uCH!un145!~u=K!~uKKO3S46!~u246O!#_G2!s3$;fC!#<y&47O2!s$SQ!~o+O!~o&Q!#_F/NfP!~^-P!~^+LO2S4!#`_$49!zO-!#O_+!s^,!s2$!~k7O!u7%O!u7+:!sE0N!sE%N!~h%4;O2S4<!{c/!tT%=Q!#3'$>!sA-Z!#@6$9fK!#_+&4!~h$!#Kz$!#_|'!#_r'!~g&@Q18Q47Q!#?J'!~s6!#Ld$!{y$=!{T,>!#^2C4AQ!#?j'!v~,!#QW-:O3S4!$:=%4B!~}D!sU$!#ac$Q4CQ!wT'!#MS'!#3$7!s[$E!t2&E!#3$3O!#3$:;O3S4F!xk&!wU$G!#^4,4!#`^$!sl'L!#31?K!tv%I!#34/P!#34%J!#34<M!|N,S4K!t?$!#^CGQfP!~TOOKS4L!~M;JO!~M1J!~M=!t}$S4M!~PGMO3S4N!~P3N!~P4EO2Q2jO2S4O!vc%PO2!s$K!y&1G!}V';!s2&!#JH,!~/6fn!|]%n!}}-!}d%!}H%!}3%!|r5!|`M!|,7foO2S4QQ1;fo!{u-!{I%!z2%!xw=5!#8^6!#904o!#906pQ4L!#8F'!x1+!w4OO2O2Q!#5p9Q!#5p,Q!#5p8!$8E$f!$8D$S4RO2S4SQ!w;+!v?+!sD$TQ3|!xN0Z!#A{$9fL!#AA-!#ZS$!#nq&!#}:'!#Le'!#A\$!wr;!tA+!#|l+!#MG1>!~+,?!#AMF!#B7$1!#5a7;O3S4U!z^%4U!#5aC!sU$!$8n%4VQ4G!sU/!sX'4!$F`%4!$F`3!#4+$!#5M6<O3S4W!#5M%NO2S4X!#AU9M!#5J?LO!}e$Y!#5J/Q!#5J%Z!#5J<N!#AXD!#5G4R!#5IPOK!#5D'!#7;-4Z!#52<N!#@YJNO3S4[!#5/2[O!#5/%3?O2!s$O!#L?,NfRO1O2S4\!s8$!s5$Q4XO2S4]!y?1G!sP%!#5A%RO!#Xc14\Q4]!ys0!#5I%p!yf$fp!}V7Q!{k%Q!}V&^O2S4_!st$!$n2/!yI%`Q4;!t/0Z!#Lu$9fM!}V/!#WD$!#e'&3eQ!#yB$!#@%%a!t+$OQ!}_?!#d%$!zM$?!y},@!}CH!|:0fq!uV%q!}0D!|/$b!uD$Q4b!wG$O!}05!$A{%4W!}04Q!}0;=!#KY'OO2S4c!},:N!},@!xV&!}&-R!}&&d!}&=O!#K\Vp!#9R6q!#9R6r!}i7!}kR!#K\3!#3`-4d!}o=O!}oKOO3S4e!}o3eO!#WA&hO2!s$SQ!}a+SO1Q4c!#K1/!#;d+T!#;d,T!#;d'S4!#a&,2efS!z_%S!#JY'!$9[0!$K$$f!$K#$S4hO2S4i!{H0PO2S4jQ!#<I$!$9T0!$wN$fO!#JY'lQ18Q!#W'$!#cS'3qQ!$;-$!}V&!#tc$!#y-,!}b54!#;s,A!zQ,!$\CCS4!#A^$!#<v/!#;v0>O3S4o!|t&o!}lD!sU$!#56$Q4p!|v&!v0$q!uD%!#WX'!se+u!se3s!t<&s!~24S!~2;?O3S4t!t=&QO2S4u!#Jc-!$9k$!#=&,!~8>!#F~%w!~;0T!~;&x!~;=Q!#Jc-y!t?$!#<BGUfT!}[OOKS4z!#Jc:NO!#4D/4x!}f=!t}$S4{!}iGQO3S4|!}i3|!}i'3d!vQ%}O2!s$I!xn1G!}O';!s2&!#mq9!}u,!s2$Q!yh%!sL-!#<L%r!|s%r!#Jo-!#J#$!}^$!}I%!}05!|vM!|C7fsO2S4~Q1;fs!#Jo-!sc%!z>$!y'=5!#7q6!#8C4s!#8C6tQ4z!#Jo+!x='!wRM!s$%Q!#5[1T!wV$fT!#5<$50O2S51Q!vh+!ul+QO2S52Q4^!wO0Z!#K+$9fP!#?l-}!s+$!$G80!#~>+!#Ii'!$'C-!wN5!s`+!#]9+!#JK1B!}l,C!#drG!$I9,!#5S2?O3S53!zZ%53!#5SC!sU$4!zc%54Q4u!sU/!sX'4t!sv%4t!#553T!#55:@O3S5!$7E$@fRO2S56!#@D9Q!#52?PO2O2S57!#52/U!#52$58!#52<R!#JKVV!#51P!#JK-!#6{,58!#4r<R!#?ZJRO3S59!#4o159O!#4o&pO2!s$M!#|%0Q1TfVO1O2S5!s=%!s5$!#p3$!y?0G!sM%!#5=%V!#5=;V!#5=,VO1Q56O!#5=7!%+T$ft!#Jc6!#R>$fU!}u&;O2S5<Q18Q5!$^a/!ya%=Q4h!t/0Z!#KK$9fQ!}u-!#Z+%!#p>&41Q!#|{$!#@3$5>Q1!#U_'!}w:!#ZP$!ze%C!z=,D!#JcG!#}-0u!uV%u!}HD!|G$?!vn%5?!vj2!sX'5!$Q<$Q55!}H4!$`%:fA!#Jc'SO!#o>:!$^d?fQ!t8%!}?-V!}?&@!}?=S!#J`Vt!#9C6u!#9C6v!}~7W!~$Q!#J`3!#3u-5@!~+=S!~+KSO3S5A!~+3AO!~+'!$/BV!}s+W!}s'!#J`'2ef!#Pt$fW!#J2&5!$M-,2efV!sE%V!|}&CO2S5!#>\0TO2S5EQ!#<7$!$L%-Z!#K6$9fS!#J2&5GQ1!#UD&!#nS'4=Q!#zX$!|}&!$C>$!#?n$pQ!}18!#U-$!zH%E!y{,F!#J2C5IQ!#<]3!#;]0BO3S5!$LX%5!$LXD!sU$!$LX%5K!|E&!v0$!#]S$5M!sb'!se+u!se3!#qh$Q5N!}Y4W!}Y;CO3S5O!t=&UO2S5P!#J2,5Q!t=$!#<i,!}b>!~B$S5R!}e0X!}e&S!}e=U!#J2,5T!t?$!#<%GYfX!},OOKS5U!#J2:RO!#3n/5S!}8=!t}$S5V!};GUO3S5W!};3W!};+}!vQ%XO!}4F!yS3GfX!#;q,X!#;q;X!#;q,XO1Q!yf%!sL-!#;q%v!|q%v!#;q,!}x%!}\%!}G%!}-5!|tM!|A7fw!u8$fw!|--!{P%!z9%!x~=5!#7>6!#7h4w!#7h6xQ5U!#6~'!x8+!wMK!s$'!v='!$[E-:!|R%YQ5!#bQ2!$}l$fT!#>l-!#c9$!#mi&4TQ!$0i$!#Hz'!#N8%!vz:!tA+!$lA+!#I\1F!}>,G!#?#F!#?i$1!#4}7CO3S5!$xQ%5!$xQC!sU%!$xP%5[Q5P!sU/!sX'5!$#h$Q5O!#4_3X!#4_:DO3S5\!#4_%VO2S5]!#?@9U!#4\?TO!}1$^!#4\/Y!#4\%_!#4\<V!#I\VZ!#4[P!#I\,!#6M-5_!#4D<V!#>VJVO3S5`!#4A2`O!#4A%4<O2!s$K!#IZ%2efYO2S5aQ1;fY!#=u%b!y11GfZ!#4[,Z!#4[;Z!#4[,ZO1Q5]O!#4[7x!sL$fx!#IN05aQ5bO2S5!$Ss,2ef!%&L$fX!ti&dO2S5e!tH/!y^%fQ5C!t:0Z!#JA$9fU!}k/!#Xn$!#m~&4`Q!$/J$!#?Z%!#|k$}Q!}t>!#Y:$!zb%G!z:,H!#IYG!$h_0y!uP%y!}ED!|D$!$Qu%5h!vu2!}E+!%&]%5!%&]3!|#%!}E7E!#IY'WO!#IY:V!}?@U!t8%!}<-Z!}<&!$Qu=W!#IYVx!#8o6y!#8o6z!}{7[!}}Q!#IY4!#3r,5!$Qu=W!~%KWO3S5!$Qu25!$Qu'4:O2!s$SQ!}|%Z!|9&k!#IW/ZO2Q5kO2S5!$Qn/fXO2S5mQ!|g%!#]Q-Z!#J2$9fW!#I-'oQ!#Sg'!#m$'4jQ!$&K$!|R&!#bH$!$-],!|^5!#SQ$!yu%I!yP,J!#I-D!$\Z$!#<//!#;/0FO3S5!%\A%5r!|hD!sU$s!|h&s!{r&!v0$t!uD%u!sb'!se+u!se3!$Op%5!$Op4[!}-;GO3S5!#[H$@!#6}$x!#I--!#dt$!#<;,!}7>!}o$S5!%[U/f\!}:&!%[@<fY!#I--|!t?$!#;SG]f\!|ZOOKS5}!#I-:VO!#3C/5!%[i<!t}%S5~!|hGYO3S60!|h260!|h+_!vQ$6!%3-G!xj1Gf\!#;O,\!#;O;\!#;O,\O1Q!yd%!sL-!#;O%z!|o%z!#]w6[!t6$f[!#T?&6!sE$!}s%!}^%!}E5!}3M!|X7f!%+T$f{!#IE-!{g$!zP%!y==5!#7&6!#7T4{!#7T6|Q5}!#IE+!xO'6!%7lQQ!#5+1YO2S63Q5b!w=0Z!#?4$9fX!#>R,!#am$!#ld'5!uz$Q!#I?-!$8K,!vt5!tA+!$`'+!#I?1J!}O,K!#>eG!$r'-!#561GO3S6!$Ps%64!#56C!sU$5!zJ%65Q5x!sU/!sX'5!#O,$Q5w!#4p3\!#4p:HO3S66!#4p%ZO2S67!#>~9Y!#4m?!$yK$68!#4m/]!#4m$69!#4m<Z!#I?V^!#4lP!#I?-!#6^,69!#4U<Z!#><JZO3S6:!#4R2!y2$CO2Q4iO2!s$I!#I=+\O2S6;Q1;f\!#>?$6!$Nn/Q1Gf^!#4l,^!#4l;^!#4l,^O1Q67O!#4l7|!sL$f|!#4l6]!t6$f]!tX&=O2S6!$P2&6;Q6<O2S6!#G50!y\$@Q5k!t:0ZfY!t5%Y!}i/!#W{$!#lX&5=Q!$--$!#?i$6AQ1!#TN'!}r:!#XG$!z`%K!z8,L!}VH!$GN0}!ua%}!}CD!|B$B!vy%6B!vu2!sX'6!$u9$Q66!}C4]!}C;I!#I='[O!#I=:Z!}=@Y!t8%!}:-^!}:&C!}:=[!#I=V|!#8g6}!#8g6~!}y7_!}{Q!#I=3!#3p-6C!~#=[!~#K[O3S6D!~#3DO!~#'gO2!s$S!|/$=!$[Q-!~:%E!|E&!#j{0!#ZE$f[!#Hs&6GQ18Q!#S%$!#ki'5EQ!$$z$!|0&!$N}$!$+a-!|<4!#Rk$!yS%M!y-,N!#HsC6IQ!#;c3!#:c0JO3S6!#j{%6!#j{D!sU$!#j{%6!#j{&!v0$!#j{$6!#j{@!se$!#j{%6!#j{4_!|d;KO3S6!#j{&]O2S6!#j{-6!#j{0\!|m@!}M$S6!#j{0`!|p&!#j{=]!#Hs,6!#j{Maf`!|8OOKS6!#j{;ZO!~y06!#j{=!t}$S6!#j{G]O3S6!#j{26!#j{'5!%>&$6!#fTE!xh1Gf`!#;',`!#;';`!#;',`O1Q6!#jw9~!|m%~!#;'6_!t6$f_!#;'%YO2S6Z!sH0^!sH%^!sH&[O2S6\Q18Q!}{%!}b5!}PM!|u7p+01!$}#$!s0$!|h-!|2%!zs%6!#k]M~!#7U5!t&%!#7X4p+01AQ6!#kc+!xx+6!#kcR!#5:1!&9g$f\!#>A-c!s+$!#l,&5YQ!$+<$!#HJ'!$73-!vh5!vP'!$i},!#I+1N!}`,O!#>TG!$vH,!#5G2KO3S6!#AI$Q6]!#5GC!sU$!yQ$9Q6^Q6!#kE76!#kE%6!#kE4`!#5%:LO3S6!%b=$@f^O2S6`!#>m9]!#4~?\O!}S$a!#4~/a!#4~%b!#4~<^!#I+Vb!#4}P!#I+,!#6o-6b!#4f<^!#>'J^O3S6c!#4c2cO!#4c&DO!{CF!$Y@,!wJ%dQ6[!x{1Gfb!#4s,b!#4s;b!#4s,bO1Q6`O!#4s6!}O$!sO$!}Y%!#4y5a!t<$fa!#Vl'e!sE0!%BX$f`!#4v%fO2S6!#S7&!u6$!tD0Z!#Iu$9f]!}g/!#W`$!s~'5fQ!$+~$!#?x%h!s;$!$7$,!}p5!#X+$!z^%O!z6,P!#usG!#Lz/p+01!$rJ$!s0$!}GD!|F$i!w1%6i!w,2!}G+!#8]$Q6_!}G4a!}G;M!#I0'_O!#I0:^!}A@!#lz%!}>-b!}>&j!}>=_!#I0U!yQ%!#8\8B!#8\9C!~-7c!~0Q!#I94!#3},6j!~4=_!~4K_O3S6k!~43kO!~4'BO2!s$S!{{$Y!#I9,Z!#>k$9f_!#Hv'!{v$!#Rb$!#]S'5mQ!#uB$!{|&mQ1!$'O1!|04!#RL$!yA%Q!xt,R!#HvDnQ!#;U3!#:U0NO3S6!$X#%6!$X#D!sU$!$X#%6!$X#&`O2S6!$X#$6!$X#@!se$!$X#%6!$X#4c!|R;OO3S6!$X#&aO2S6!$X#-6!$X#0`!|[@!#g@%!$X#0d!|^&!$X#=a!#Hv-!$X#Mefd!{uOOKS6!$X#;!#6g%!|$+!$X#=!t}$S6!$X#GaO3S6!$X#26!$X#'5!zg&!$SSC!xf1Gfd!#;#,d!#;#;d!#;#,dO1Q6!$Ww8p+0!$}B$9!#3|$!#;#5c!t<$fc!#:`%~O2S70!sH0bO2S71Q1;fb!sK%72O2S73!tb/!{5$74Q6!%G#%!}{5!}iM!}67p+01!&>m$!s0$!#I7-!|K$!{4%6!$XuL!#7+%!#7\7D!#7\9EQ6!$X~+!y<+6!$X~R!v:&>!s+$!wS'63Q!$,>$!#Hv+!#Ll$!vO:!w?+!$hB+!#Hv1R!}`,S!#>HG_!s~/!#5G0OO3S7!$LY%75!#5GC!sU$6!z_%76Q6!$Ws76!$Ws%6!$Ws4d!#5%:PO3S7!$J2$@!zV%8!#>[9a!#4~?`O!{%$9!#4~/e!#4~$7:!#4~<b!#HvVf!#4}P!#Hv-!#6o,7:!#4f<b!#=hJbO3S7;!#4c17;O!#4c&lO!{#G!#Ht%ZfaO2S7<Q19faQ1^O2S7=!y'1Gff!#4},f!#4};f!#4},fO1Q78O!#4}:!%_`$!}E%!#4}5e!t<$fe!#4X%>O2S7?!sH0dO2S7@Q1;fd!sK&AO2S7!$@>0!yr$CQ7!t,,7<Q7=!s4%!#WP%!s}'6!ss$Z!#@&&7!}b%!#T5$!}z:6!#k+,S!z@,T!}^H!$s9/p+0!$[v$;!s0$!}QD!|P$!&M_%7E!w/2!sX'7!%v1$Q77!}Q4e!}Q;Q!#I$'!u}$!}K8b!}K@a!t8%!}H-f!}H&F!}H=c!#I$YE!#8J9F!#8J9G!~87g!~:Q!#I$3!#4/-7F!~>=c!~>KcO3S7G!~>3GO!~>&6!~<F!s$3Q!~?%b!~?$Q3:Q!#R>$!{j%18Q6EQ!#vX$!{d&!{@$!$&r/!{p4!#R2$!y%%U!x\,V!#HhC7IQ!#;G3!#:G0RO3S7!#j`%7!#j`D!sU$!#j`%7!#j`&dO2S7!#j`$7!#j`@!se$!#j`%7!#j`4g!|:;SO3S7!#j`&eO2S7!#j`-7!#j`0d!|C@!w<&!#j`0h!|F&!#j`=e!#Hh,7!#j`Mifh!{]OOKS7!#j`;bO!~O07!#j`=!t}$S7!#j`GeO3S7!#j`27!#j`'6>!vQ%!#eQA!xd1Gfh!#:g,h!#:g;h!#:g,hO1Q7!#j\8p+01!%gA$!#3b$!#:g5g!t<$fg!#\g&7Y!sE0f!sE%f!#:a%ZO2S7!#^k/!{,%\Q7A!tN0Z!#Ig$9fc!#\q,!~1/!}wM!}D7p+01!&Ad$!s0$!}7-!|Y%!{B%7!#k/L!#6z%!#7R7H!#7R9IQ7!#k2+!yJ+7!#k2S!v4%!#nw,1:!$'F,!#H='!#>G$!vP;!s`+!$g/+!#Hw1V!}o,W!#>?F5!$-=1o!#3`2!#jo%7!#joD!sU$!#jo%7^Q7!#jo77!#jo%7!#jo4h!#58:TO3S7!#jo&fO2S7!#jo:e!#55?!%+M$7!#jo0i!#55%!#jo=f!#HwVj!#54P!#Hw,!#6~-7!#jo=f!#=_JfO3S7!#jo27!#jo'6\O!z~E3:Q71Q7!#4x3j!#4x,j!#4x;j!#4x,jO1Q7!#ja<!%hq$!}0%!#4x5iO2S7dQ!&'|$MO2S7eO2S7!%+d0h!ta$fh!sH&gO2S7!&MZ0!y\$iQ7Z!tT0Z!#Ih$9fe!#4~,!#WB$!#kO-!#yb$!#;s%j!s;$!#T-$!}r:6!$W4,W!z8,!&[lG!$qv0p+0!'69%!s0$!}ID!|H$k!wA%7k!w=2!}I+!#jq%7!#jq4i!}I;U!#Ho'gO!#Ho:f!}C@e!t8%!}@-j!}@&l!}@=g!#HoYI!#8C9J!#8C9K!~07k!~2Q!#Ho4!#4#,7l!~6=g!~6KgO3S7m!~63mO!~6'ZO2!s$SQ71Q6~!~L$!#_y&74Q!#tC$!{W&nQ!#:g'!#Qr%!{c4!#Ql$!xt%Y!xO,Z!#HbD!$MC$!#;2/!#:20VO3S7p!zo&p!{gD!sU$q!{g&q!zq&hO2S7r!uD%!&4z'!se+u!se3!#\I%7!#\I4k!|,;WO3S7u!t=&iO2S7v!#Hb-!&<1$!#;>,!|6>!|n$S7x!|90l!|9&y!|9=i!#Hb-!%z_$!#:VGmfl!{POOKS7{!#Hb:fO!~B07y!{[=!t}$S7|!{^GiO3S7}!{^3}!{^+e!vQ%~O!{O?!xb0Gfl!#:f,l!#:f;l!#:f,lO1Q!y\%!sL-!#:f+!#Oo$!#3S$!#:f5k!t<$fk!#H`&8!#jE0!'>>$fj!#:`$81O2S8!sg'2xQ7g!tD0Z!&bW,!#:V+BQ!#:\'!}kM!}87p+01!&#Z$!s0$!#HV-!|M$!{6%!y{=5!#6a9!#797L!#799MQ7{!#HV+!y>'!xSA!s$5Q!#n$1!$&p+!#HP+!#Hx,!vJ5!s`+!$[@+!#HP1Z!}],[!#=xG!&EM1o!#3N18!%C>%8!%C>D!sU$!%C>%84Q7v!sU/!#>,'!%9k$Q7u!#4~3l!#4~:XO3S8!%C>&jO2S8!%C>:i!#4{?hO!{R$!%C>0m!#4{$8!%C>=j!#HPVn!#4zP!#HP-!#6l,8!%C>=j!#=@JjO3S8!%C>28!%C>'73O!zvC3:Q7@Q7A!xk1Gfn!#4f,n!#4f;n!#4f,nO1Q8!%Bj8!|v$O!#4f&M!#4f6!&0i+MO2S8:O2S8;!sH0lO2S8<Q1;fl!sK&=O2S8!&#b-:!yZ%?Q81!tT0Zf!$1u$fi!#4v-[Q!#4|'18Q7CQ!#y3$!#?u$8@Q18Q!$5_$!}p;7!#j?,[!z6,\!}TH!$c8/p+01!#`1$!s0$!}GD!|F$!$7{$Q8A!w=2!sX'8!#ub%8!%C=4m!}G;Y!#HN'kO!#HN:j!}A@i!t8%!}>-n!}>&B!}>=k!#HNYM!#8;9N!#8;9O!~-7o!~0Q!#HN3!#3}-8B!~4=k!~4KkO3S8C!~43CO!~4'0O2!s$S!~C$>!$4A%7\Q!#s_$!{Q&!#=7$!tc$!#QK%!{]4!#QE$!xn%]!xI,^!#HHC8EQ!#;&3!#:&0ZO3S8!%xo%8!#rzD!sU$!#bu$Q8G!zk&!~z$H!uD%!&`;'!se+u!se3!#kB%8J!|#4o!|#;[O3S8!#kC&mO2S8L!#HH,8!#kI$!#;6,!|0>!|h$S8N!|30p!|3&O!|3=m!#HH,8PQ1!#:NJqfp!{JOOKS8Q!#HH:jO!~<08O!{U=!t}$S8R!{XGmO3S8S!{X3S!{X+?!vQ%TO!{G=!x`0Gfp!#:^,p!#:^;p!#:^,pO1Q!yZ%!sL-!#:^+!%nY$!#3K$!#:^5oO2S8UQ!&/V$MO2S8VO2S8W!sK0n!ta$fn!sH&XO2S8!#jP,1:!{/%ZQ8=!tT0Z!#IM$9fk!#:^-!#iV$[Q18Q!}yM!}F7p+01!&-u$!s0$!}9-!|[%!{D%!z1=5!#6i9!#7A7P!#7A9QQ8Q!#6W'!yL+!xa?!s$7!v$'B!v-?!w4+!$Za+!#H:1^!}O,_!#=dF6!#?l/!#560[O3S8!#IL$Q8[!#56C!sU$!'k&%8\Q8!#qR/!#=q'!$ye$Q8K!#4p3p!#4p:\O3S8]!#4p%nO2S8^!#=w9m!#4m?lO!}B$!'9^/fq!#4m%!'9H<fn!#H:Vr!#4lP!#H:,!#6^-8!'9a<!te4!#4R;nO3S8!'9J28!'9J'7[O!zXA3:Q7iQ!#ue$cO2S8!%A^3r!#4b,r!#4b;r!#4b,rO1Q8^O!#4b:!%c,$!|l%!#4b5!&,A+!#V&%!%Ar0!#^L$fp!#4\%dO2S8!#s40!y\$fQ8X!tN0Z!#IC$9fm!#4\,8!#4b,18Q7iQ8bO2S8!}G$!$4k$!}k;!#Vc$!zY%_!z1,`!}OH\!u#/p+0!'uW%!s0$!}BD!|A$!%Aq%8h!w02!}B+!#tx%8]!}B4q!}B;]!#H5'oO!#H5:n!}<@!&bG%!}9-r!}9&!%Aq=o!#H5YQ!#7r9R!#7r9!~%8s!~'Q!#H54!#3x,8!%Az=o!~/KoO3S8!%Az28!%Az'7!&|;QO2O2!~@&g!~@&k!~S$YQ!#=>'!{O58!%lc,a!x;,b!#H#D!$H/$!#:o/!#9o0^O3S8!#S^$Q8!&]JD!sU$!&JK$Q8n!z]&pO2S8!zb$S8!%%/'!se+u!se3!#3X$Q8q!{q4s!{q;_O3S8r!t=&qO2S8s!#H#-!&ka$!#:{,!{z>!tv&u!{}0t!{}&v!{}=q!#H#-!#jb$!#:;Guft!{<OOKS8x!#H#:nO!~-08v!{G=!t}$S8y!{JGqO3S8z!{J3z!{J+f!vQ%{O!{7;!x^0Gft!#:A,t!#:A;t!#:A,tO1Q!yX%!sL-!#:A+!%lL$!#3;$!#:A5!$[X$fs!#9z%|O2S8!&hC0rO2S8~Q1;fr!sK%90O2S9!$PN0pO2S92Q8d!tT0Zfo!tL$fo!#:G->Q!#:M'!#j3$!#~0$!#S2$9!#im$!~1F!}V7p+01!&+h$!s0$!#H7-!|k$!{T%!zA=5!#6k9!#7C7T!#7C9UQ8x!#H7+!y\'!xq=!s$9!uz'!v$:!w@+!$Yp+!#H11b!}Y,c!#=`G!#wc=_O3S9!%@f%9!%@fD!sU$!%@f%95Q8sO!#=m6!%On%8r!#4z3t!#4z:`O3S9!%@f&rO2S9!%@f:q!#4w?pO!z&$!%@f0u!#4w$9!%@f=r!#H1Vv!#4vP!#H1-!#6h,9!%@f=r!#=$JrO3S9!%@f29!y2$CO2Q8!zPA3:Q7dQ7!y>2Gfv!#4b,v!#4b;v!#4b,vO1Q9!%@F8!|P$O!#4b&U!#4b6uO2S9;Q!&&^$MO2S9<O2S9=!sK0!#~;$ft!sH&>O2S9!#rg0!yV$@Q90!tT0Z!#I+$9fq!#4b-!}<$!#j%'8?Q!#x2$!#4b%AQ18Q!$49$!#V3%!}l48!$&8,c!z2,d!}PG!#uQ0p+01!%~-$!s0$!}CD!|B$!%@f%9B!w=2!sX'9!%@f%9!%@f4u!}C;a!#H2'!~>$!}=8r!}=@!$h=%!}:-v!}:&!%@f=s!#H2YU!#7m9V!#7m9W!~&7w!~+Q!#H23!#3y-9!%@o=s!~0KsO3S9!%@o29!%@o'8!#iAWdQ81Q3:!#Pb&!{?4!#Pc$!xP%e!x',f!#GzC9EQ!#:`3!#9`0bO3S9!#h{%9!#h{D!sU$!#h{%9!#h{&tO2S9!#h{$9!#h{@!se$!#h{%9!#h{4w!{a;cO3S9!#h{&uO2S9!#h{-9!#h{0t!{j@!|J$S9!#h{0x!{m&!#h{=u!#Gz,9!#h{Myfx!{+OOKS9!#h{;!$/k%!{7+!#h{=!t}$S9!#h{GuO3S9!#h{29!#h{'8;!vQ%!#c@9!x\1Gfx!#:<,x!#:<;x!#:<,xO1Q9!#hw<!%k>$!#3%$!#:<5!&&T+!#[;$9U!sE0!%h^$fv!#:6%VO2S9!#i;,1:!z}%XQ9!'Id2!%j#$fs!#:6-eQ!#:<'18Q8ZQ!#}T$!#:6%!}c%!#GZ$!~%@!}N7p+01!%x+$!s0$!}A-!|c%!{L%9!#i'PW!#7'9X!#7'9YQ9!#i'+!yT+9!#i'S2!uz918Q3[Q8!%Wz&!}e$f!}=,g!#=4G!#vy=cO3S9!&'_%9!&'_D!sU$!&'_%9[Q9!#hi79!#hi%9!#hi4x!#4^:dO3S9!&'_&vO2S9!&'_:u!#4[?!%q,$9!&'_0y!#4[%!&'_=v!#G^Vz!#4ZP!#G^,!#6L-9!&'_=v!#<TJvO3S9!&'_29!&'_'8!#]`=Q3:Q8<Q8!$u&3z!#4F,z!#4F;z!#4F,zO1Q9!&';8!|:$O!#4F&Y!#4F6!&$^+!#4F%a!sE0x!sE%x!#4F%bO2S9!$:?/!yN%dQ9V!tN0Z!&L:$9fu!#4F,!#Ut$!#iC'8fQ!#w<$!#4F%!#4d$;Q!#Gz'!#4R4!#U^$!zR%g!z&,h!}HH!$cI/p+01!}9%!s0$!};D!|:$!'cB$Q9f!w72!};+!&'U%9!&'U4y!};;e!#GV'wO!#GV:v!}5@!%%8%!}2-z!}2&g!}2=w!#GVYY!#7Q9Z!#7Q9[!}z7{!}|Q!#GV4!#3q,9g!~$=w!~$KwO3S9h!~$3hO!~$'WO2!s$S!~=$:!~F$!{949!%>=,i!w},!+`&CS9iQ!#:D-!#9R5fO3S9!+ae%9j!{=D!sU$!$[X%9k!zG&!yR$!#yf$9m!{J3!z{0!se$!$&=$Q9n!{[4{!{[;gO3S9o!t=&yO2S9p!#GP-q!{d0x!{d@!|D$S9r!{g0|!{g&s!{g=!+\m,S9t!{j;!zz5}f|!z~OOKS9u!#GP:!$H_%!{1+s!{1=!t}$S9v!{4GyO3S9w!{43w!{4+!#6n%x!zu8!xZ0Gf|!#:-,|!#:-;|!#:-,|O1Q!yT%!sL-!#:-+!#@W$!~y%!#:-5!&$]+!#:-%y!sE0z!sE%z!#:-%zO2S9{!t\/!z{%|Q9!&#'2!uu$9fw!#:--?Q!#:4'18Q9!t%$p!#:-'}Q18Q!$2i$!#[0%!~#:!}L7p+0!+q%$;!s0$!#GN-!|a$!{J%!z7=5!#6K9!#6{7\!#6{9]Q9u!#GN+!yR'!xg9!s$=!un'!ut-18Q!'_Q'!#h/1j!}<,k!#=,G!&d1/!#4{0gO3S9~!z>%9~!#4{CgO3S:0!zG%:0Q9pO!#=:6!%M2%9o!#4]3|!#4]:hO3S:!'NG&zO2S:!#=@:y!#4Z?!w?$S:3!#4Z/}!#4Z$:4!#4Z<z!#GOV~!#4YP!#GO-!#6K,:4!#4B<z!#<MJzO3S:5!#4?1:5O!#4?%9!&2V;Q3:Q8UQ8V!xc1Gf~!#4E,~!#4E;~!#4E,~O1Q:2O!#4E:!%^;$!|C%!#4E5!%~n+MO2S:6O2S:7!sH0|O2S:8Q1;f|!sK&9O2S:!'Dl0!yR$;Q9!'a+0Z!#HT$9fy!#4K-WQ!#4Q'18Q9@Q!#vj$!#4K$:<Q18Q!$2X$!#UE%!#4W3!#U?$!zV%k!z-,l!}LG8!vj0p+01!%o|$!s0$!}?D!|>$=!wA%:=!w=2!sX':!x0&:1!}?4}!}?;i!#GS'{O!}9;z!}9@y!t8%!}6-~!}6&>!}6={!#GSY]!#7V9^!#7V9_!}~6p+01@!~'Q!#GV3!#3x-:>!~/={!~/K{O3S:?!~/3?O!#?H&!%Q,QO2O2!~F$d!~O$!{6-!#O{$!xG%m!wz,n!#GPC:!#~L$!$Cg=jO3S:!+q$%:A!{:D!sU$!#p?%:B!zD&!~S$!+C?$:D!{G3!zx0!se$!'[M%:!'[M3!xS$!{[;kO3S:!'[P&}O2S:!'[P-:!'[P0|!{d@!|D$S:!'[P/p!%mu$!{j$!'[S=}!#GV,:!'[SLp+01B!t1$!{/ROKS:!'[\;zO!}|0:!'[\=!u-$S:!'[\G}O3S:!'[\2:!'[\'9=!v]%O!z|6!xg0G!ug$!#:A+!s5&!#:D8!sR-9!s5,Q!ym%!sR-!#:J+!%hd$!#37$!#:J4p!&#62!#Go$:P!sK/!&%Y$;f~!#:J%QO2S:R!th/!{B%SQ:9!tT0Z!#Hp$9f{!#:J-cQ!#:P'18Q9X!#|R%!#:J%TQ18Q!$2^$!#[I%!#:V3!~F%!}k7p+01`!uE+!+8T-!}$%!{f%:!']+L!vV%!#7?8`!#7?9aQ:!']5+!yb+!xw7!s$?!uh'!#^?&!'_O'!#Gi1n!#5?+o!#=CG!+MP1o!#3C2!'Zv%:!'ZvD!sU$!'Zv%:VQ:!'Zv7:!#w0%:F!#4v6A!#4v:lO3S:!'Zy&~O2S:!'Zy:}!#4s?|O!yl$Y!#4s2B!#4s%!'Z|=~!#GoUp+01Cp!#4uX!#G{,!#6s-:!'[0=~!#<rJ~O3S:!'[02:!'[0'9!#]J9Q3:Q8~Q90!xs1G!u]$!#4a0C!#4a>C!#4a0CO1Q:XO!#4a:aO!#4a&a!#4a9!%}q/!#4a%\!sK3A!sK+!+bI$S:]O2S:^!tn/!yq%_Q:Q!tZ0Z!#I:$9f}!#4g-{Q!#4m'18Q9d!#w'%!#4g%`!s;$=Q!#HW'!#4s4!#U|$!zu%o!}n,p!}nH!$a{/p+0!,E|%!s0$!}aD!|]$!vv%Q:a!wC2!}a+!'[O%:W!}a7B!}a;m!#H6&!{T$O!#H9:~!}^@!+Ag%!}[1C!}[&!%GF<!tA'!#H?Va!#7~9b!#7~9c!~N:Dp!~S\!#HK4!#4W,:!%HN<!um7!~Z;!sR%3S:!%HT2:!%HT'9UO2!s$SQ8~Q8|Q3:!{N&!#Ps$!xY%q!{B,r!#HKDdQ!#;--!#:55nO3S:!%j-$Q:e!{RD!sU$!#q4%:f!zY,AO2S:!%:q$:h!{b3!{80!sh$i!t?&i!{s7D!{s;oO3S:j!tC,BO2S:k!#HQ-l!{|/!tf$!|#?!xX'2S:m!|,3E!|,&n!|,@B!#HZ-o!|0;!{@8F!t4$!{J^OKS:p!#Hf:~O!~Q0:n!{U@!u=$S:q!{XJBO3S:r!{X3r!{X+a!vr%s!{=41!#;/3E!#;/0E!#;/>E!#;/0EO1Q!z1%!sR-!#;/+!%]X$!s0$!#;/9!%~i/!#;/%t!sK3C!sK+!+33$S:uO2S:!+s+,!#9#$!{g$wQ:!'p^0Zp!#Iz&!tX$!,E[-!#]#$!#jR'9|!#}u%cO2S:!z9$y!s>$UQ!#IH'!#;G4!~w%!~D7p+01d!u2+d!#H|-!}V$!|9%!zr=5!#7L9!#7|7d!#7|9eQ:p!#H|+!yu'!y/5!s$AQ!$WX'!']V'!#Hv1r!#5j+s!#>-G!%=1=oO3S:!#oD$Q:z!#5gC!sU$!#NH$Q:{Q:kO!#>;6!#xV%:j!#5F6E!#5F:pO3S:|!#5F+CO2S:}!#>A8p!#?+$!#5C@AO!{K$~!#5C2F!#5C$;0!#5C?C!#I&Y!~8$!#5Ea!#I6-!#7R,;0!#5-?C!#=]MCO3S;1!#5'1;1O!#5'&!$Z~7Q3:Q9;Q9!&lZ2!um$!#510G!#51>G!#510GO1Q:!+bL8p+01!%]c$!s0$!#519!%~'/!#51$;!sK4E!sK+!,,F%;3O2S;4!tn/!vd&S;5Q:uO!#513B!tX+B!#51-RQ!#57'18Q:;!#xx%!#IC$;6Q18Q!$4M$!#WV%!#5:3!#WP$!~;%s!~;,t!~;G9!%n&3f!u_+f!~-DpO3S;7!wS%;7!wL2!~-+!+bK%:|!~-7F!~-;q!#IC-!s^$!~$;C!~$CB!tD%!}}1G!}}&8!}}@D!#IIYe!#8K9f!#8K9g!~m:Hp!~rh!#IU4!#5,,;8!~v@D!~vNDO3S;!%IY2;!%IY'9yO2!s$SQ9;Q9VQ3:Q!#R7$!{N%u!{N,v!#IOC;!#>|$!$Er=rO3S;!,6Q$Q;;!{^D!sU$<!{^&<!ze,EO2S;!#eE$;>!{n3!{D0!sh$!+;%$Q;?!|#7!,3t;sO3S;@!tC,FO2S;A!#IO,;B!|03E!|0C!tM$S;C!|33!,4;%;D!|3@F!#IO,;E!|6;!{F8J!t4$p!{PiOKS;F!#I[9p!#;$%!~f-;D!{^@!uL$S;G!{aJFO3S;H!{a3H!{a':7!w%%I!{D21!#;Q3I!#;Q0I!#;Q>I!#;Q0IO1Q;!,hJ8p+01!%^^$!s0$!#;Q9!&#O/!#;Q%J!sK3G!sK+!,B;$S;KO2S;L!tn/p!{t'MQ;3O!#;Q3D!tX+D!#;Q-^Q!#;W'18Q:S!$#~%!#;Q%NQ18Q!$5p$!#^@%!#;]3!#3%$!~N7p+01h!u/+!,?#-!}`%!|C%!z|=5!#7\9!#847h!#849iQ;F!#7/'!yp+!y&3!s$C!#5_/v!#5_+w!#>/G!$N:1o!#3`2!&$%%;O!#5\C!sU$!'~Z$Q;PQ;AO!#><5;!#r3$Q;@!#5;6!+yd;tO3S;Q!#5;+GO2S;R!#>B<F!#58BEO!yZ$S!#582!+yy%;T!#58?G!#IDYKp!#5:p!#IP,!#7S-;T!#4x?G!#=XMGO3S;U!#4u2!,5M&Q:R!zN63:Q9|Q:x!yA1!u^$K!#4{0K!#4{>K!#4{0KO1Q;RO!#4{:!%^c$!s0$!#4{9!%~b/!#4{%V!sK3I!sK+!,,M$S;WO2S;!+PB/!vb&S;YQ;KO!#4{3F!tX+F!#4{-vQ!#5%'18Q:_!#zW%!#4{%Z!s;$7Q!#Ir'!#5/4!#Wz$!~E%w!~E,x!~EHW!u73j!u_+!$M6D!}4$!$_b%;[!wL2!~8+!+Kc$Q;Q!~87J!~8;u!#IN-!,pg;!w9$!~2C!xd&!~/1K!~/&\!~/@H!#INYi!#8@9j!#8@9k!~w:Lp!~|t!#IZ3!#5C-;\!#3$?H!#3$MHO3S;]!#3$2]O!#3$&!+]TQO2O2!#`_%y!|+$Q3:!{[&y!{[,z!#I[D!|x$9!#]C=vO3S;!&1]%;_!{kD!sU$`!{k&`!zr,IO2S;!#f4$;b!{{3!{Q0!sh$!%3Z$Q;c!|47L!|4;wO3S;d!tC,JO2S;e!#I[-f!|=3I!|=C!$xT$;g!|@3M!|@&h!|@@J!#I[-i!|C;!{S8N!t4$p!{]uOKS;j!#Ig=!,+s1;h!{k@!uX$S;k!{nJJO3S;l!{n3l!{n+!',P$;!,&;/!yB1!uk$M!#;h0M!#;h>M!#;h0MO1Q!zH%!sR-!#;h+!$]w$!s0$!#;h9!&$^/!#;h%n!sK3K!sK+!,6K$S;oO2S;!'J8/p!{~'qQ;WO!#;h3H!tX+H!#;h,!#^{$!#m4':w!$%[+!#;k%r!s>$PQ!#J4'!#;w4!#^_$!~[7p+01l!u2+l!#Ih-!}m$!|P%!{1=5!#7v9!#8N7l!#8N9mQ;j!#Ih+!yq';!,0@Q!uV'!$nd,!#532wO3S;!&z1%;s!#53C!sU$!-DI%;tQ;eO!#=x6!#oz$Q;d!#4j6!,'l;xO3S;u!#4j+KO2S;v!#=~<J!#4gBIO!x|$w!#4g2!,+%%;x!#4g?K!#I2YOp!#4i|!#I>-!#76,;x!#4O?K!#=<MKO3S;y!#4L2yO!#4L&v!yz43:Q!$b30!yw1!xD$!#rI%;!#rID!sU$!#rI%;{Q;!t>$S;|!yz4!&0W%;u!yz7N!yz;yO3S;}!yz,LO2S;~!#;f,<0!y}3K!y}CJ!tq$<1!y}3O!y}%<2!y}@L!#;f,<3!z$PPp!z,~fxOKS<!,kF+!|U/<2!z-@!uI$S<5!z1JLO3S<!,2n2<!,2n':!%%g$<!,2\,!yU1!uP$O!#;U0O!#;U>O!#;U0OO1!y~&!sR-!#;U+!%ff$!s0$!#;U9!&-S/!#;U$<8!sK3M!sK+!,>[%<9O2S<!$^0/p!#5L%<;Q;!,><1p!#QO&!tX$J!#;U-LQ!#;['18Q;5!t5&!+W{&S<!$$N$\Q!#Pf'!#;a4!#^c$!#Ge${!#Ge+|!#PBG{!u:3n!ub+n!#<,-!}{$!|o%!{P=!#<,7m!#<,9n!#<,9oQ<4!#<,'!zG+<!,97Q!#5-?yO3S<!,f@$Q<=!#5-C!sU$!-N=%<>Q;~O!#<#6!$dg$Q;}!#5'6!,4k;zO3S<?!#5'+!yt$@!#<#<L!#5$B!,4q$<A!#5$2!,4t%<B!#5$?M!#<#YQp!#5&~fzfy!#<,,!#7U-<B!#4}?M!#<,MMO3S<!&4D2<CO!#4z%;4!yx23:Q:8Q:9!yO1!uN$Q!#5$0Q!#5$>Q!#5$0QO1Q<@O!#5$:!%aG$!s0$!#5$9!&%_/!#5$%D!sK3O!sK+!,@p$S<EO2S<!,vR/!v^&S<GQ<!$Xi1p!#Jg&!tX$!,2%-!#_+$!#m/';M!t5&!,2+&S<!$Wl$tQ!#I~'!#544!#^h$!#5$$}!#5$+~!#5$F:!#7<220!ub'20!~ID!}E$!&dx$Q<I!wO2!sX'<!#wk%<!#wk7!,1g;{!#^D-NO!#^D=M!~CC!%@g%!~@1!,1j%<J!~@@N!#^DYo!#7m820!#7m821!#309Rp!#35~!#35%!#^V3!#5f-<J!#39?N!#39MNO3S<K!#392KO!#39&!#:=;!s$=Q:8Q:6Q!,LX/!#:Z-|O3S<!#Ts$Q<!&VQ&S<M!{:=!sX$N!{:&N!zA,OO2S<!+{3$<P!{J3!zx0!sh$!#fy%<!#fy7R!{[;}O3S<R!tC,PO2S<S!#I'-T!{d3O!{dC!|J$S<U!{g3S!{g&V!{g@P!#I'-W!{j;!zz8T!t4$p!{+~!{++OKS<X!#]}=!#9D%!{:+V!{:@!uj$S<Y!{=JPO3S<Z!{=3Z!{=+!#ML%!&2o'!yP1!u[$S!#;H0S!#;H>S!#;H0SO1Q!zV%!sR-!#;H'2!sR%!#3i$!#;H8!&/h/!#;H%!$_G3Q!sK+!,;p%<]O2S<!$_G/p!|4'_Q<EO!#;H3N!tX'1N!#;H-pQ!#;N'18Q;Y!t5&!+Wi&S<!$$?$!sS%!#^N$!#;T3!#^E$!{y+@!{N0A!#;NGR!u@222!uh'22!#;N,!~Y%!}<%!{u=5!#819!#8a72!#8a93Q<X!#IP+!zK'<!&9NA!s$3Q!#5B>}O3S<!$aa%<aQ<!-Sc7<!-['%<R!#4y6!,3%;~O3S<b!#4y+QO2S<c!#=\<P!#4vB!#6z%d!#4v2!,32%<e!#4v?Q!#HyYUp!#4x~!#4x2!#I,-!#7W,<e!#4^?Q!#<rMQO3S<f!#4[2fO!#4[&!'37/Q!,Ht+o!xI3gO2S<h!y/$!-4f$!y}1!uh$U!#5,0U!#5,>U!#5,0UO1Q<cO!#5,:3!#3S&23!#5,9!&&w/!#5,%i!sK3S!sK+!,?f$S<jO2S<!,?+-:!w$&S<lQ<!$YE5P!tX'1!,14-!#X<$!#lq';q!t5&!,10&S<m!s>$JQ!#Iv'!#594<!$e>+p!$LB$!{]-!,0{G:!#7G224!uh'2!&&7D!xV$!&8Q%<n!wU2!~}+!/5X%<b!~}7!,0q:p+01@!#IX-RO!#IX=Q!~zC!'7j%!~w1!,0w%<o!~w@R!#IXX23!#7u94!#7u95!#3g9Vp!#3l~!#3l5!#Id4!#6Q,<o!#3p?R!#3pMRO3S<p!#3p2pO!#3p&VO2!s$SQ!#3w$!#4;-p!y_'!-03&!{07!uu$O3S<!''%%<q!z7,SO2S<!''+$<!''+?!sk+!''/%<t!{W7V!{W>BO3S<!#rU,TO!{Z-S<v!{]3S!{]C!|C$S<!#rU3W!{`&!#rU@T!#IQ-!'ngLp+01X!t4$p!z}~!z}5OKS<z!#IZ=!,2?1<!#s0@!us$S<{!{3JTO3S<!'o`2<!'o`';n!wP%!%@-%!yZ1!uN$W!#;Q0W!#;Q>W!#;Q0WO1Q<!'+0;2!&:X$!#3i$!#;Q8!&16/!#;Q%~!sK3U!sK+!,:e%=0O2S=!$]T3SO2S=2Q<jO!#;Q3R!tX'1R!#;Q-FQ!#;W'18Q<;!t5&!+X&&S=!vt$!$>w$!#^O%!#;]3<!&vZ+p!$LB$!{U-E!#;QG!$p2226!uh'26!#IX-!~c$!}C%<!'pjO25!#8a96!#8a97Q<!'pj+!zI+<!'pjR!#4e4<!#y%%<!#y%7W!#4Q=CO3S=4!#4Q+UO2S=5!#=0<T!#4QB!,2%$=6!#4Q2!,2+%=7!#4Q?U!#I+YYp!#4S~!#4S8!#I2-!#78,=7!#46?U!#<@MUO3S=8!#431=8O!#43%<!+rD,!#I0,s!xP69O2S=!sH$=9Q=5O2S=!%>&1!u^$Y!#4c0Y!#4c>Y!#4c0YO1!t#$O!#4c87!#31&27!#4c9!&+;/!#4c$=<!sK3WO2S==!sN&!,>m$S=>O2S=!$WA3!{0$@Q=0O!#4f3T!t['1!,0b-!#X'$!#lS'<G!t5&!,0e&S=AQ18Q!$7u$!#Wm%!#4r3<!$VG+p!$L,$!{j-!,0XG!$og328!v8'28!#I90=:Q=!,33,!wf'=!&Ly%=4!~l7X!~l>D!#Hp-VO2S=B!~i=U!~iCTO!#=7/!uz%!,06%=C!~f@V!#HsY7!#7898!#7899!#3V9!y=$!#3[~!#3[5!#Hv3!#6C-=C!#3\?V!#3\MVO3S=!&Br2=!&Br'<8O2!s$SQ!#3b$!#4%2DO3Q=B!#Hv+!#3G'!z52EO3S=!%Wz%=!%Wz7Z!zs>F!zs/XO!#H1-=F!zs3W!zsCVO!~I$G!zv3[!zv&H!zv@X!#H1,=I!zy;!z18\!t4$p!z;~!z;5OKS=J!#H1=!,0o1=H!zC@!us$S=K!zFJXO3S=L!zF3L!zF+!#qq$=!#9v5!u8$[!#:J0[!#:J>[!#:J0!sR$!yH'WO2S=NO!#:W:9O!#:W&9!#:W9ZO2S=O!#8{%!,/e%=PO2S=Q!sQ3YO!#;&&!,;3%=RO2S=!+7l3!tb$TQ=!&BB1p!#IR&9!s0$!#:Z-kQ!#:`'18Q<_!t5&!+W@&S=U!s>$!sD%!#]B$!#:f3<!'aF+p!$Jw$!{f-I!#:ZG!$np2!/Zi%!s0$!#\mBp!~h'!%V5%=VQ!w^,!~$%!|a=5!#8+9!#8\7:!#8\9;Q=J!#7&'!{-+!z@%!s$MQ!#3|4X!#3|B!,0W$=W!#3|2!,0Z%=X!#3|?Y!#G\Y]p!#3~~!#3~8!#G\,!#6c-=X!#3a?Y!#:~MYO3S=Y!#3^2!}1$CO2Q<^!wo+!#\,/!#9L1GO3S=!&GB%=!&=,&S=[!xF0\!#:5=H!#:5-ZO!#:5'S=!'#z/!#4m%]!#4|0]!#4|>]!#4|0]!#4|-YO2S=!&Bc;!/db%!{R%!#4|8\O2S=^!#3E%!+~J%=_O2S=`!sQ3[O2S=a!sQ&!,31$S=bO2S=!$V43!te$dQ=R!#5#4X!#5#'!,/~-!#W-$!#k_'<l!t5&!,0%&S=e!s>$DQ!#I&'!#534!#Vg$!wt+J!|i0!,/tG!$nt3!/fE%!s0$!#5#F!y]$!%Q#%=fQ!wa0=[Q=\O!#G~3Y!#33B!%Z?%!#300!,-u%=g!#30?Z!#G~Y;!#6H9<!#6H9=!#3x9^p!#3}~!#3}8!#G~4!#6e,=g!#3~?Z!#3~MZO3S=!&CB2=!&CB'<!'zmE!s$3Q!#3v1]!#3v=IO3S=i!~h,!}T$j!#3|&Q3:!sp0[!y{CZO!|t$k!y~3_!y~&l!y~@\!#G--m!z%;!y98`!t4$p!yC~!yC5OKS=n!#G-=!,-`1=l!yK@!us$S=o!yNJ\O3S=!#pF2=!#pF'<i!wP%qO!#G+6_!#9-0_!#9->_!#9-0_O1Q=jO!#8y:!&0E$!~'%!#8y8^O2S=r!#7?%!+zD%=sO2S=!%W,3]O2S=u!sQ&!,7>%=vO2S=!/1,/p!zv'xQ=!&An1p!&S-&9!s0$!#8y-?Q!#9#'18Q=!#H1&!+UD&S=yQ18Q!$4R$!#['%!#9,3=!&Lx+p!$HB$!{Z-M!#8yG!$l,2!/yI$;!s0$!#8yF!}w$!,Hc$Q=z!wa2!s['=!%bY%=!%bY7^!~~>J!#?v-\O!#|l1!}[=5!#8-9!#8^7>!#8^9?Q=n!#H$+!|$'=qO2!s$OQ!#3QQap!#3V~!#3V8!#F^-!#6;3!,1+$!#3C?]!#9hM]O3S={!#3@2{O!#3@%=!&@]%!#gB,!y&2KO3S=|O2S=}!yk$!%Ov$S=~!zg1Gp+01a!#3p0a!#3p>a!#3p0a!#Ex-]O2S>0O!#3}:?!~B'2?!#3}9`O2S>1!~C&!+yK%>2O2S>3!sQ3_!}8'1!,05%>4O2S>5!u%/!tb+6Q=vO!#3z3\!t^'1!,+o-!#Ta$!#hC'=@!t5&!,+r&S>7Q18Q!$3G$!#TK%!#4-3!#TB$!}s+N!yA0!,+eG!$dR32!&1#'2@!#3zFKO3S>8!wr%>8Q!w^18Q=}Q=~O!#3j0`!#3j=LO3S>9!xZ,!vN$!#3m-!#@[1!#?i@\O!#<d/!v6%!,+W%>:!#?f?^!#FfY?!#5-9!,3x92A!#4$9bp!#4,~!#4,8!#Ff3!vp5[!vp1>:!#49?^!#49M^O3S>!+dc2>!+dc'<!+%FQO2O2Q!#4C$>9!$1b+!#8GJdp+01cp!wO~!wO5OKS><!wB>!,&J3p!%r:$!{4$=!wO@`O2O3S>>!#Gw%>?!wUD`O3S>@!wU3@!wU'=!,@o$>!'}M2!ta$!#860c!#86>c!#860c!#86-_O2S>BO!#86:!,2q'2A!#869!&-B/M!sH7aO2S>C!sK&!,3D$S>DO2S>E!t{/!t\+FQ>4O!#803^!tX'1^!#80-cQ!#86'18Q=T!t5&!+QQ&S>GQ18Q!$/~$!#WT%!#8<3=!&JT+p!$Cw$!xj-Q!#80G!$gZ22!&4N'2B!#80FMO3S>!%2L$Q>HQ!wX1!s[+u!s[6!%HV$Q>I!#E@6b!#8T=N!#E@-`O!#8Q=_!#8QB^!|C1>=!#8D?`!#8DY!,3`92!,3`92CQ><!#6j'!}M'Q>AO2!s$OQ!}~FaO3S>!06M2>!06M'=!$T/$3:!slAbO3S>KO3S>L!so1!$dy'=QO2S>!$UP1!~^$e!~m1e!~m?e!~m1e!~m/!}b$!#pu<CO!~m'C!~m:!%~L/!~m8cO2S>!#q?&!,'2%>PO2S>!#q?,!~m%aO2Q>!$Q:0Z!yX&!~j&`!~j/wQ!~p+18Q=d!t2&!,#p$S>RO2S>!#D@$<Q!#DF'!~y5=!%PM+p!$;;$!~m-!,#fG!$_#32!&+4'!0ChDp+01OO3S>!07M%>TQ!wX1!~m;!s[$!&I2%>U!~m7d!~m>P!~m/bO!~m>a!~mC!+U>%!#6F0!,#y%>!$hf@b!~zZ!,-~92!,-~92E!#?y9f!ty$p!#@'~!#@'3!#D@E_!vp1>!$i_@!vc2>LQ>!#usQO2Q!#431!#4_6cO!0W]'=!%Q6&!sV?dO3S>!+n{&S>XQ!#nk-!#4y'g!#4y0g!#4y>g!#4y0g!#4y-!~R$YO!#4y:!,&['2E!#4y9!%}g/!#4y7e!sH+!,''%>!+``0:!tV&Q>PO!#4s3b!tO'1b!#4s,!#RT$!#_V'=x!t/&!+I`-!$$@$=!#4y9!#R2$!}d+T!}<0U!#4mG!$^g22!&'p'2F!#4mFQO3S>!%^E%>[Q!wL1!#4m:!s[$!'5$%>\!#4m6f!#4m=R!#4m-dO!#4m=c!#4mB!+wr1!vW%g!#4m%]!#4m?d!#4mY!,'I92!,'I92G!#4m9h!ty$p!#4w~!#4w3!#4mE!,/51>]!#4m?d!#R/9>!+{O%>XQ=`O2!s$S!s^$wQ3:Q=rQ=!/m\/!#3q%i!#4$0i!#4$>i!#4$0i!#4$-eO2S>^O!#4$:!+{t'2G!#4$9!%vn/!#4$7g!sH+!+|D$S>_O!#4$3eO2Q!#4@1Z!w#&!#4$%d!#4$-EQ!#4-'18Q>6!t/&!+xn-!#7W$!#N3%!#443>!0+]+p!$4h$!|O-!+x^G!$W>32!%|G'2H!#4$FSO3S>!%bZ%>`Q!wL1!#4$:!s[$!+Z&$Q>a!#4$6h!#4$=T!#4$-fO!#4$=e!#4$BdO!#4$5!+xq%>!&XQ@f!#4$Y!,#w92!,#w92I!#4$9j!ty$p!#42~!#423!#4$Ec!vp1>!&YG@f!#_1MfO3S>!&YG2>!&YG'=tO2!s$SQ=rQ>4g018AS>d!zn-Gp+01kO1O2S>e!#4O+k!#4O%S>fO!#4R6!sX&g!#4U+k!#4U-gO2S>hO2S>iO2S>j!sh-!#4[+IO2S>k!#4^%!+{Z$S>lO2S>!-~/,!#4B$jO2S>n!#3<%!+gb%>oO2S>p!sQ3!t?$!$v;&!+|9%>rO2S>!#7>/!tt+tQ>_O2S>u!sD-Z!wx&S>v!#4|%fQ1^O2S>wO2S>xQ18Q!#Pa$!#\V'>F!tA&!+CR$S>yO2S>zQ18Q!#{S$!#PQ%!#5<3!#PE$!~#+X!}W0Y!#50BS>{Q1!#nF,!#53'JO2S>|!#56%!'fx$S>}O2S>!#r91!#5<1UO3S?0O2S?1Q19Q?0Q!x6$?2O2S?!#pm'!#5E:!sd$4O2S?5Q1;Q?!$V>$S?6O2S?7!#4`/j!#5N%S?8!#5Q6V!#5Q-!+e4$?9!#d,%?:O2S?!$\m$!sx-g!#5Z%S?<!}k<!+qo1!w+%k!#5]$?!#\J@hO2O3S?!#eZ&?!w9%!#5cJ!+}?92!+}?92K!#5c9l!u#$p!#5m~!#5m3!#5c+S?@!vy<!,%-1?!#iH@!vl&A!vl'!&@n$!#5l>hO3S?CO3S?!%MD$!#5o&?C!#5o%S?EQ>3O2S?FO2S?GO2S?HO2S?IO2S?JO2S?KO2S?LO2S?MO2S?NO2S?OO2S?PO2S?QO2S?RO2S?SO2S?TO2S?UO2S?VO2S?WO2S?XO2S?YO2S?ZO2S?[O2S?\O2Q>dQ>eQ>!wF$!#qC%4!s;$jQ?\!s/$gQ>!ws$!$9I%!sD%mQ?[!s/$kQ>!xH$!#m`%!sD%pQ?Z!s/$nQ>op!$|z%!sA%sQ?Y!s/$qQ>rf{fz!s>&uQ?X!s/$tQ>_fwfv!s>&xQ?W!s/$vQ>wfsfr!s>&QQ?V!s/$OQ>Pfofn!s>&EQ?U!s/$CQ>Dfkfj!s>&zQ?T!s/$FQ>yfgff!s>%=tQ?S!s/$rQ=sfcfb!s>&wQ?R!s/$uQ=vf_f^!s>&`Q?Q!s/$^Q=_f[fZ!s>&cQ?P!s/$aQ=bfWfV!s>&QQ?O!s/$OQ=PfSfR!t^&SQ?N!s>$dQ>RfOfN!s>&{Q?MfM!s@$?Q?L!s/$=Q=>fIfH!sI&~Q?K!s/$|Q>}p!#Y%+!sD$?3Q?J!s/$1Q?2fAf@!s>&;Q?I!s/$7Q?:!s/$5Q?6f9f8O4Q?8f=f0O1Q?9f0i243H52pB2124i253H50pB0125!sq&?Q?HQ?<f<!sY%>f0!sR%!sK%!sI$BQ?GQ?@f8!sI%A!sI6DQ?Ff!s1%EQ>3f3!uJ$1Q>!0rp$4!s$Ui263H51!t2$6i273H49!s3$7f0O5!tI%i283H48!s3$8!s=+7i293H46!s3$9!s=+8i2:3H42!s3$:f2O5i2;3H47!s7$;i2<3H4!uJ%<f3!s[&9i2=3H3!s3%=!s[%>3H4!s7%>!sr&1!sT&<!sM/?3H43!s7$?i2@3H4!w>%@!sT+:!sT/A3H4!uc%Ai2B3H3!uL%B!sT+@!sT/C3H3!v+%Ci2D3H3!u;%D!sT+B!sT&!us'Di2E2H!tP%E!sj%F3H3!vB%Fi2G3H3!t{%G!sj+=!sT/H3H3!v;%Hi2I3H3!t{%I!sT+G!sT/J3H3!w/%Ji2K3H2!t{%K!sT+I!sT/L3H3!ti%Li2M3H2!uD%M!sT+K!sT/N3H2!v;%Ni2O3H2!sJ%O!sT+M!sT/P3H2!u\%Pi2Q3H2!u\%Q!sT+O!sT/R3H!{=&Ri2S3H2!u\%S!sT+Q!sT/T3H2!u\%Ti2U3H1!u\%U!sT+S!sT/V3H2!u\%Vi2W3H1!u\%W!sT+U!sT/X3H1!u\%Xi2Y3H1!sJ%Y!sT+W!sT/Z3H1!u\%Zi2[3H1!u\%[!sT+Y!sT/\3H1!u\%\i2]3H1!u\%]!sT+[!sT/^3H1!u\%^i2_2H!u[%_!sS+]!sS/`3H1!u[%`i2a2H!uZ%a!sS+_!sS/b2H!uY%bi2c2H!tT%c!sR+a!sR&6O5i2d2H!uW%di2e2H!sH%ef5O5i2f2H!uE%fi2g2H!ur%gffO5i2h2H!u3%h!s+$2fe!t+&!1@0$Ef1O5!#=Y$fhO2f0O6Q1!0S50!0Ro$1VfGO!#Tk$VfF!s0%!0Rw-1Vf@!sF+>!sF&!#He$Vf;!s@+:!s0+9!s0+8!s0+7!s^&!0S;,1Vf!0yg%!0R{5O!#A=-fiO2Q!0Xu+!sG$_!s+$V!s+$WQ1Vf=O!0r8U!+?12!1+j5Q3]O4S?]O1S?!'R8$Q?^!#\K8Q!sL%!'BS$Q?!,PG%!0xn6!sz%`O2S?!&4:8Q1T!st&!/f?%?b!#\_-!1'x7!s{%c!w:'!1'x63]!0}{3?!0S=%?`!uK5!1'x7!t5%!#\w$Q?!#\u-!1'x8!tB-!1'x7!tb6!1'x5!tD%!'+v%?e!#]o,!1'x8!tD1e!sFBf!sFBg!sFBh!uLHi!uL:!#nl$Q?f!uL/!{e%k!sY8!#Mt'!sZ$!#`&D!1'x8!tq7!%Bf,!1%s6!t~%gO3S?!#co$Q?!0s^CQ!sV%!-;f%?iQ!{Y1!#RI6!sY&!&zs%?!&zs3Q?!-2M:!u'84!1'3@34O4S?!,/5;!|$$!#a3<!1'36!t@$!#Rg1!}h84O!1'0%?!$ZL<Q?!,,-13^!tW:}!tWF?!$Xh<!t74!#P=;!1&s6!yd$3S?!,O}2?!,O}'!1&s8!zD%O2!s$SepB01!#@T%2i2i6g_strm!s6$ii2j5g_msg!s5$ji2k5g_err!s5$ki2l6g_seek!s6$li2m6g_skip!s6$mi2n7g_reset!s7$ni2o:!t,$ategy!s:$oi2p7g_level!s7$pi2q6g_pas!s[%qi2r5g_eof!s5$ri2s7g_star!sF%si2t7g_again!s7$ti2u5g_how!s5$ui2v6g_jun!tt%vi2w8g_direc!sh%wi2x5g_ou!s5%xi2y4g_!st&yi2z6g_wan!sD%zi2{6g_siz!vW%{i2|!t}$t!#>}$|i2}4g_fd!s4$}i2~6g_mod!sT%~i303g_xpB0130i31!v^$l!uQ$31f!1A=RHi321gn300011320101H113113012~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12if3f!{X$!1pO3!#\$5f4!#[}5f5!#[z5f6f7!#ZD&ei332H!yC$33i342Ha!s2$!#C1$!zQ'351!sI%5i361!sH%6i371!yF$!#LF$32o").
Qed.

(** The direct round's handle: the caller's buffer pending, [avail_in] and [x.pos] moved. *)
Lemma wr_ok_dir : forall (g : G) v a p, gz_ok g -> 0 <= a < 2 ^ 32 -> - POS_MAX <= p <= POS_MAX ->
  gz_ok (set_pos p (set_ain a (set_src v g))).
Proof. ltac2:(KReplay.run1z (kr_t_GzWriteP ()) [] "#1h-p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10p,3ptrp,2DSp,2ISO3g018\g001mS11Q11g002KS12!sP3f3O4g008YS13g0094S14g009PS15f2O2g009nS16f2g00:JS17g00:gS18g00;ES19g00;jS1:O1O1S1;Q18Q19!s%1!sB$O1S1<!s,%=O1S1>O2S1?O2O2Q13Q!tD$<OS1@g00<lS1AO1f!sB$4f2Q1A!sN%!u_4!sa$3Q14Q15g00>OS1Bg00?lS1C!ua40O4S1DO1S1EO2Q16Q1EQ17Q!u&$g00AFS1FQ!s%,!u+&O1S1GO1O2S1H!t|+!tA,AkS1IQ!s}%J!t~$Q1Jg00CHS1KQ1;g00CeS1L!t\9MO2S1N!s}2@Q1AO1g00EBS1O!t&&P!t&&P!v'+3g00F^S1Qg00H@S1R!t19SO1!t#$Qg00I]S1T!sM7!sJ&!uM&Q1M!v?&MQ!uk48Q1<O1S1Ug00K8S1V!tE9W!t~&W!y#7!s%/FQ1GO1S1X!w5'!s$/S1Y!tM+Qg00LUS1Z!u7>Qg00N4S1[!u[Eg00OPS1\!u59]!uw&]!y8+Q!tp$2S1^!t`0PnS1_!t`BRJS1`!sJBSgS1a!sJBUES1b!sJBVfS1c!utHXDS1d!ut9e!ut&eQ!ud+g003lS1f!#3R$YaS1g!sb7g00[>S1h!sM%[^S1i!sm$5O2!yo$8!|f$n010!s#$20000O3!u4+\;S1j!u4H]WS1k!sJ,g00_3S1l!uF9mO3S1n!uK&nQ!#3},!sw,`PS1o!s_,Q!s[%p!{,&pQ!}]1!s^,amS1q!s^4r!t;&r!t;&g00cJS1sQ!v`$Q1Sg00ccS1tO3O1!sr$!sj0!u>51O4O3Q1K!zK$L!sE7S1uO2O2pB1000!tx&!t>+MQ15!t9%!x0&4FS1v!s1%5aS1w!sx%g007>S1x!tM8!uu$KQ!xK$Q1iQ!#3x51O4Q1tO2S1y!xZ'Q1;!x]1Q!tv$3!tv%!yp%eAS1z!x%7!u5'v!s+$!ts,f_S1{!tsFy!}r'!z34!tT6h;S1|!s]$!z'%6Q15f!vh$6f0!#4u0=!#4Q'2O2i201cpB0120S1}g00h\S1~!tz+1MS20Q11O1g00i9S21!{G83S22!{p&6!ug&2!uC$>O2!|'%jVS23!|'9O2!s$S!{+/Q1BQ!#;v4g00l4S24!t@45g00mRS25!s@46g01:;S26!s@47f1O5O5O5S27O4S28O1S29!|3%29!#9\45Q1IQ!sL%:!}9%2:!{d<Q!sz%;O2S2<O!#<;6Q1O!st&=!st&=!#<6+Q1Q!{26!s{&>!#6Z&Q!#<$4!sI$!#<%12;!uK&;!uK5UQ!#;t4!t5&?!te&?Q!#;8-Q!#;34!tB/QQ!#;/4!tb7!#;'4!tD&@!tz&@Q!#:t-Q!#:o4!tD2`!sFBa!sFBb!sFBc!uLHd!uL:A!uL&A!uL/!#3N$g!sY8!#5%+2A!#:IHQ!#:D4!tq8!#:@,!#7{5!t~&BO3S2C!u'&C!#:<5Q!#:7/!sV%D!yG&DQ!{Y1!sY+q!sY4!#Ft%2E!t1+!#8m&2>Q!#:$KQ!~p66Q!~k67Q!~f68f2!~f'F!#:p?Q2FO4S2GO!#:q:2;!#:q/!#8r1Q!#:b4!sx$O!#:cD!sN$!#:d$2H!#:d<!ti$!#96+Q!#:_4!yr&!tl8{!tlF2H!#:\<!tL4!#:W$}Q!#9o&Q!#9j%Q!#9e4!zh%3S2I!#9f2IO!#9f'Q!#9a4!{H&O2!s$Si211HpB1121f!y%&g010N!#<Z$g01!|\'!u''O2S2J!sD+2JS2K!sG%O1Q!s1-1!s%Hg013hQ2JO1g014J!uF,O!#;KG15iS2!#BO4GfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OKS2MO4S2NO1S2O!}@&O!#;?:!sL$!#OY%2P!|3>!sz$QO2S2RO!#;?;!st$S!st&S!#;?D!s{$T!#;??M!#;?4Q!uK&Q!#;?J!t5$U!te&U!#;?DM!#;?AM!#;?G!tD$V!tz&V!#;?DM!#;?AM!#;?AM!#;?AM!#;?AM!#;?G!uL$W!uL&W!#;?GM!#;?/W!#;?]M!#;?T!t~$XO3S2Y!u'&Y!#;?D!sV$Z!yG&ZQ!{Y1!#;?8!sY$[!t1&[!#;?4T!#;?N!~d5H!~fQOKS2\!#;=A\O4S2]O!#;=;Q!#;=S\!#;=I\!#;='^!#;==]!#;=DM!#;=N!tl42^!#;==]!#;=^M!#;=$_!#;=2_O!#;=@M!#;=Xg017dS2`!zZ-BfGO1!zL%!s2%!#6&%S2a!{'1I!sO'4!s2&!yH%fCO2S2b!sY%c!sY-!#8<'!s^-!s2$!#8<-!sQ+HO1S2dfF!tX$fF!tS+e!sM,2df!#D^$fE!sE$S2fO2S2g!tu/!t\%hQ16fC!sK&iO2S2j!sK-UfB!t]$fB!#8/%S2k!t40?!t4%?!tS+l!sE0=!sE%=!sE+m!tP0!#N+$f;!#5H%S2n!sd0:!sE%:!sd+o!sE0!#Q7$f!#Q6&S2p!sE08!sE%8!sE+q!sE07!sE%7!sE+r!sE06!sE%6!sE+s!u005!sE%5!u0+t!sB$fQ11f!#7?+f5!#7>BS2u!tE03!s~%3!tE+v!tE/!#7@/f1O3S2w!sW$Q2w!#7#B!sU%x!x=$Q2xQ!zF'y!sX'!s[+q!s[3z!t2&z!#7$2fF!#7#9f2O3S2{!{]&DO2S2|!#5i+S2}!t=$!sl'C!#5k>fB!tv%~!#5X-fG!#5B$30!#5B;fD!#3s+S3!#;#$z!#659!tE7!}/&!tB'30!#5-;!t8%S32!#50EfDO3S33O3S34!sO$!#4u&3!xh$>O2S35!x},<!x}%<!x}'36!s,%7O2!s$MQ13Q!#4P$!#3{5fd!y$$fd!#3q%S38!sP$e!s+$g!s+$!~p$!~W%!~>%!}}%!}d%!}K%!}2%!|q%!|X%!|?%!{~%!{K%!{21feO2S39Q16fe!yn&S3:!sN$!zQ$!y:%!x#=!#Q~4d!#Q~6e!#Q~6fQ2\!#R#%3;O4S3<Q!x+'S3=Q!v}QO2Q!#8N4H!#8N,HO1Q2|O!#7n3!#8A%!sQ,!s2$!#8A32dfG!xu%G!#7M$3!y<$?!vC$e!vq0DO2S3@Q16fD!sQ&A!tC0UfC!x\%C!#H~-!t4'!#\>$f@!z'+B!sE0>!sE%>!sE+C!tJ0!zi,^!t$4!#86+!sa&DQ!yP>!sy+!#7&+!#G70f5!~g,6!#FxG!tW'4!sx%4!tW&!t</!#6Z0!~/$!#Yi%3E!#6ZC!sU$F!vz$Q3F!x\2!sX'2{!sv%2{!#6F3G!#6F:3O3S3G!#6F%EO2S3H!#E18fD!#6C?C!w>%I!#6C/H!#6C%J!#6C<E!#D^D!#G~4I!#H$POKS3K!#7,'!#87-3J!#6s<E!#DzIfEO3S3L!#Dd13LO!#Dd%2mO2!s$QQ2`!z_&gO2S3MQ16fg!xA$S3N!y:1BfI!#D`,I!#D`'!sL1I!sL'4!s2&Q3!sL3!#7S%f!sL$ff!#3'6H!{B%H!|s+OQ13Q!#3-$!t:'!yY%PQ2f!t+0Uf!#bo$fD!~v7!#eh$fA!t#+QQ1!#8X&!t#+!#Cp+!#AG$3R!tL$6!s+$!~M:!sc+!#Bj+!~G26!zk,7!~GP!#B~+!vh/3MQ3NO!}~>!|}$!#Yb%3S!wM2!sX'3!#75$Q3G!}~4H!}~;!#PD'fFO!#P'9fE!}x@D!t8%!}u-I!}u&T!}u=F!}uE4!#;d6!#<64g!#<66h!~\7J!~^QOK!#<x$!~_+!#4S-3T!~_=F!~_KFO3S3U!~_3UO!~_&3CO2!s$SQ!~T%h!xo$!~n'!}Z&hO2S3VQ14fh!}]$S3W!z/1BfK!~s-K!~s<K!~s-K!#PR'GO2S3X!sV-3VQ3WO!}i1J!{e%J!}i+Y!sE0I!sE%I!#>c%ZO2S3[!tM/!t4%\Q3>!te0U!#Q'$4fF!#3-6CO2Q2iO2S3]!tf$Q!sx0!#P8+!#3#%^!sK$CQ1!#D~&!#334!sc+!#OQ+!#3#18!{u,9!#3#F!#?H1!t|$_Q16fi!#=zC5O3S3`!wX%3`Q!wJ0!sX,q!sX3a!u1$Q3a!#333J!#33:6!#33'!x+$!#337G!#33?FO!#332K!#33%b!#33<H!#33Vh!#336i!#336j!#336LfK!#37N!#333!un2E!un13b!#3E<H!#3EJHO3S3c!#3E2cO!#3E&BO2!s$SQ!~~%i!~~$!#?5'Q1BfMO1O2S3d!~{&M!~{&S3!#I_&3dQ3e!ze3I!s^%!#32%M!#32'IO2S3fO!{=1!#4U%j!sV$fj!#?16L!zr$fL!tJ&gO2S3h!sH0K!sH%K!sH&!|V$!#\#-5!tJ%kQ3Z!tK0U!#@5$4fH!#3H,!#Pu$!#3<$!sf+!#?\+!#36%l!sK$BQ!#?b'!#3B4!#\-%!|/$:!{b,;!~xHp!tM0kO2S3mQ16fk!~xD7O3S3n!wF%3nQ!w81!~x8!sX$o!uX$Q3o!~x4L!~x;8!~x+JO!~x;I!~x@!#9`%!~x-M!~x&p!~x=J!~xWj!~x7k!~x7l!~x7NfM!~|O!~xCG!un13p!~x=J!~xKJO3S3q!~x3qO!#h^&!|;'B!{1%B!#<|'rO2!s$SQ!~r+N!~r&Q!#hj/IfO!~a-O!~a+KO2S3sO!tE$t!zO-!#V~+!s^,!s2$!~n7N!u7%N!u7+!#c;0!$JN$f!$JM$S3vO2S3w!{c/!tT%xQ!#3-$y!sA-U!#@9$4fJ!#h/&3zQ!#K}'!#i#'!#hu'!~j&{!sJ$rQ!#?M'!~v5!#KG$!{y%<!{T,=!#ehC3|Q!#?m'!v~,!#Us-9O3S3}!}t&}!~}D!sU$~!w&%3~Q!wT&40!sX'!#3$79O3S4!#DT%41!#3$3N!#3$::O3S4!{O%;fLO2S43!#eO,4!#bS$!sl'K!#31?J!tv%5!#34/O!#34$46!#34<L!#eO,47!t?$!#V5GPfO!~TOOKS48!~M;IO!~M046!~M=!t}$S49!~PGLO3S4:!~P24:!~P4DO2Q3AO2S4;!vc%<O2!s$K!y&1B!}V'6!s2&!#JK,!~/6fl!|]%l!}}-!}d%!}H%!}3%!|r5!|`M!|,7fmO2S4=Q16fm!{u-!{I%!z2%!xw=4!#8^6!#904m!#906nQ48!#8F'!x1+!w4OO2O2Q!#5p9P!#5p,P!#5p8!$2&$f!$2%$S4>O2S4!vu$!#5y-15!}@%@Q3g!xN0U!#A~$4fK!#AD,!#ZV$!#fX'!#fN'!#Lh'!#Mu%!wr:!tA+!#f-+!#MJ1=!~+,>!#APF!#B:$1!#5a7:O3S4!$BQ%4A!#5aC!sU$!#yI$Q4BQ43!sU/!sX'42!sv&2!#5M3O!#5M:;O3S4C!#5M%MO2S4D!#AU9L!#5J?KO!}e$E!#5J/P!#5J%F!#5J<M!#dVVQ!#5IPO!#dS+!#7;-4F!#52<M!#@YJMO3S4G!#5/2GO!#dS&gO2!s$O!#LB,IfQO1O2S4H!s8$!s5$Q4DO2S4I!y?1B!sP%!#5A%QO!#Xf14HQ4I!ys0!#5I%!#HH$fn!}V7P!{k%P!}V&JO2S4K!st$!#dF0!yI$LQ3v!t/0U!#Lx$4fL!}V/[!s+$!sf'3PQ!$&E$!#@%$4M!t+$;Q!}_>!#XI$!zM%>!y},?!#KmG!$%x0oO2S4NQ16fo!}3D!|2$O!uG$Q4O!wJ$O!}35!$KQ%4C!}34P!}3;<!#K\'NO2S4P!}0:M!}0@L!t;%!},-Q!},&Q!},=N!#K_Vn!#9U6o!#9U6p!}l7R!}nQ!#K_3!#3c-4Q!}r=N!}rKNO3S4R!}r3RO!}r'eO2!s$SQ!}d+RO1Q4P!#K4/!#;g+S!#;g,S!#;g'S4!$qP,2df!tX$6fR!#J\&4T!sE0!$Dh$f!$Dg$S4UO2S4V!{K0OO2S4WQ!#<L$X!sA-U!#K`$4fN!#J\&4YQ13Q!#W1$!#cY'3\Q!#|+$!}Y&ZQ1!$$p0!}e6!#<:$!zv$@!zQ,!$UwCS4!tC$!#<y0!#;y0=O3S4\!|t&\!}lD!sU$]!}l&]!|v&!v0$!uD&_!sb'!se+q!se3`!t<&`!~24R!~2;>O3S4a!t=&PO2S4b!#Jf-!$+w$!#=,,!~8>N!tv%d!~;0S!~;&e!~;=P!#Jf-f!t?$!#<EGTf!}[POKS4g!#Jf:MO!#4D/4e!}f=!t}$S4h!}iGPO3S4i!}i3i!}i'3O!vQ%jO2!s$I!xn1B!}O'6!s2&!#mw9!}u,!s2$Q4!$'@1!#<O&!$om$fp!#<O,!}z%!}^%!}I%!}05!|vM!|C7fqO2S4kQ16fq!#Jr-!{U$!z>%!y'=4!#7q6!#8C4q!#8C6rQ4g!#Jr+!x='!wRM!s$%Q!#5[1S!wV$fS!#5<%lO2S4mQ!vh+!ul+!|y$nQ4J!wO0U!#K/$4fO!#?o-h!s+$Y!sf0!#~D+!#JN+!$2I,!wN5!s`+!#]<+!#JN1A!}l,B!#JNG!$2V,!#5S2>O3S4!#d#%4!#@AD!sU$!$w+%4pQ4b!sU/!sX'4!#pq%4!#pq4S!#55:?O3S4q!#55%QO2S4r!#@D9P!#52?!}_&s!#52/T!#52%t!#52<Q!#JNVU!#51P!#JN-!#6{,4t!#4r<Q!#?ZJQO3S4u!#4o2uO!#4o&[O2!s$M!#|/0Q1OfU!#JQ$v!s=$!s5$!#p9$!y?0B!sM%!#5=%U!#5=;U!#5=,UO1Q4rO!#5=7r!sL$fr!#Jf6T!t6$fT!}u&wO2S4xQ13Q4!#H^0!ya$yQ4U!t/0U!#KN$4fP!}u/!#Z/$!#pD&3kQ!#}%$!#=m%!#ZA$!$1:,!}w6{!sb$!ze$B!z=,C!}[H!#}40sO2S4{Q16fs!}KD!|J$|!vq%4|!vm2!}K+q!w`%4q!}K4!$Yl:f@!#Jf'RO!#oD:!$XO?fP!t8%!}B-U!}B&}!}B=R!#JcVr!#9F6s!#9F6t!~%7V!~'Q!#Jc4!#3x,4}!~/=R!~/KRO3S4~!~/3~O!~/'YO2!s$SQ!}v+V!}v'!#Jc'2df!$e\$fV!#J5&5!#j/'!sE$!|P$6fU!}$%51O2S5!zS0fSO2S53Q4lO2S54!sA-U!#K9$4fR!#J5&55Q1!#UJ&!#nY'3xQ!#za$!}$%5!$,U$!#@U$!#U:$!}44!#U4$!zH%D!y{,E!#J5C57Q!#<`3!#;`0AO3S5!$Vr$Q58!};D!sU$9!};%59!|E&!v0$:!uD%;!sb'!se+q!se3!$HA$Q5<!}Y4V!}Y;BO3S5=!t=&TO2S5>!#J5,5!#Xc$!#<l,!}b>!~B$S5@!}e0W!}e%5A!}e=T!#J5,5!#?Q$!#<+GXfW!},OOKS5C!#J5:QO!#3n/5A!}8=!t}$S5D!};GTO3S5E!};25E!};+h!vQ%FO!}4F!yS3BfW!#;t,W!#;t;W!#;t,WO1Q!yf%!sL-!#;t%t!|q%t!#;t,!}x%!}\%!}G%!}-5!|tM!|A7fuO2S5GQ16fu!|1-!{S%!z<%!y%=4!#7A6!#7k4u!#7k6vQ5C!#7%'!x;+!wPK!s$'!v@'0!uJ0!|U$HQ4w!w,0U!#JQ$4fS!#>r,!#cB$!#mr'4@Q!$0u$!#Ib+!#N>$!v}:!tA+!$fz+!#Ib1E!}A,F!#?,F4;!s~/!#5$0BO3S5!$>i$Q5I!#5$C!sU$!%Ls%5JQ5>!sU/!sX'5!$JF$Q5=!#4b3W!#4b:CO3S5K!#4b%UO2S5L!#?C9T!#4_?SO!}4$M!#4_/X!#4_%N!#4_<U!#IbVY!#4^P!#Ib,!#6P-5N!#4G<U!#>YJUO3S5O!#4D2OO!#4D&wO2!s$K!#I`%2dfXO2S5PQ16fX!#=x%!#Eg/Q1BfY!#4^,Y!#4^;Y!#4^,YO1Q5LO!#4^7v!sL$fv!#IT05PQ5QO2S5R!sX,2df!$|:$fW!ti&SO2S5!#TV0!y^$UQ51!t:0U!#JG$4fT!}k/!#Xt$!}8'4LQ!$/S$!#?]%!sD$!#Tz%!}t:!#Y@$!zb%F!z:,G!#mGG!$qk0wO2S5WQ16f!$l`D!|G$X!v|%5X!vx2!}H+!$=a$Q5K!}H4X!}H;D!#I_'VO!#I_:U!}B@T!t8%!}?-Y!}?&Y!}?=V!#I_Vv!#8r6w!#8r6x!}~7Z!~$Q!#I_3!#3u-5Y!~+=V!~+KVO3S5Z!~+3ZO!~+'uO2!s$SQ!~#%Y!|<&[!#I]/YO2Q5[O2S5\!zG0WO2S5]Q!|j%^!sA-U!#J8$4fV!#I4'!#a&$!#^m$!#m1&4!{'$O!|U+!tA$!$-i/!|a4!#SZ$!yu%H!yP,I!#I4DaQ!#<23!#;20EO3S5b!{p&b!|hD!sU$c!|h&c!{r&!v0$d!uD%!$k^'!se+q!se3f!t<&f!}-4Z!}-;FO3S5g!t=&XO2S5h!#I4-i!t=$!#<>,!}7>!}o$S5j!}:0[!}:&k!}:=X!#I4-!#fo$!#;VG\f[!|ZOOKS5m!#I4:UO!#3C/5k!|e=!t}$S5n!|hGXO3S5o!|h3o!|h'4!$,2$5pO!|aG!xj0Bf[!#;R,[!#;R;[!#;R,[O1Q!yd%!sL-!#;R%!$}\$fx!#^$6!~h$6fZ!#TE'qQ13Q!}s%!}^%!}E5!}3M!|X7fyO2S5rQ16fy!#IK-!{j$!zS%!y@=4!#7,6!#7W4y!#7W6zQ5m!#IK+!xR'!wgI!s$,Q!#5/1!|f$sQ5Q!w@0U!#?:$4fW!#>X-!#ay$!#?@&4nQ!$-&$!#Hc'!$8Z-!vw5!tA+!$`=+!#IE1I!}R,J!#aLGO!s~/!#590FO3S5t!zD%5t!#59C!sU$u!zM%5uQ5h!sU/!sX'5g!sv&g!#4s3[!#4s:GO3S5v!#4s%YO2S5w!#?%9X!#4p?WO!{E$x!#4p/\!#4p%!%b_<fY!#IEV]!#4oP!#IE-!#6a,5!%bp<!te4!#4U;YO3S5z!#4U2zO!#4U&VO2!s$I!#IC+[O2S5{Q16f[!#>B%|!y/1Bf]!#4o,]!#4o;]!#4o,]O1Q5wO!#4o7!t|$4fz!#4o6!$&9$f\!tX&}O2S5~!sH&5{Q5|O2S6!#T00YO2S61Q5[!t:0Uf!#Fz$fX!}i-!#X+$!#ld'4yQ!$-:$!#?l$6!sD%!$8p,!}r5!#XP$!z`%J!z8,K!}VH!$k+0{O2S63Q16f{!}FDGO3S64!v|%64!vx2!}F+v!wk%5v!}F4\!}F;H!#IC'ZO!#IC:Y!}@@!$j$%!}=-]!}=%65!}==Z!#ICVz!#8j6{!#8j6|!}|7^!}~Q!#IC4!#3s,65!~&=Z!~&KZO3S66!~&266O!~&'TO2!s$S!|2$}!$[c-!~=$67!|H&8!yG-U!#>l$4fZ!#Hy&69Q13Q!#S2$!#ku'5!za$S!|3+:Q1!$+p1!|?4!#Rt$!yS%L!y-,M!#HyC6!#up$!#;f/!#:f0IO3S6!#iq%6<!|FD!sU$!%lf%6!#ip&!v0$>!uD%!#@Z'!se+q!se3!%jH%6@!|d4^!|d;JO3S6A!t=&\O2S6B!#Hy,6!%5R$!#;r,!|m>!}M$S6D!|p0_!|p&E!|p=\!#Hy,6FQ1!#;2J`f_!|8OOKS6G!#Hy:!#6v%!|C+E!|C=!t}$S6H!|FG\O3S6!%cG26!%cG'4x!vQ%JO!|=E!xh0Bf_!#;-,_!#;-;_!#;-,_O1Q6>O!#;-7!#|T$f|!#;-6^!t6$f^!#;-$6KO2S6L!sH0!&,]$f]!sH&MO2S6NQ13Q!}{%!}b5!}PM!|u7f}O2S6OQ16f!$c[-!|/%!zp%!y]=4!#7$6!#7R4}!#7R6~Q6G!#6h'!xo+!x+G!s$/Q!#511[!wB%[!#>;-R!s+$!#>{&5HQ!$+B$!#H~+!$79,!v_5!vG+!$j-+!#H~1M!}W,N!#>NG!$vT,!#5>2JO3S6!$Qv$Q6P!#5>C!sU$Q!zT%6QQ6B!sU/!sX'6!$ZI%6A!#4x3_!#4x:KO3S6R!#4x%]O2S6S!#>d9\!#4u?[O!}J$T!#4u/`!#4u%U!#4u<]!#H~Va!#4tP!#H~,!#6f-6U!#4]<!%\zJf]O3S6V!#4Z2VO!#4Z%5!{AFO2!%>t-!wJ$WQ6M!x{1Bfa!#4j,a!#4j;a!#4j,aO1Q6SO!#4j7!$np$f~!#4j6!$Jo$f`!#Vc&6X!sE0_!sE%_!#4g%YO2S6!#iy$3Q!u0$!t>0U!#Ii$4f\!}a/!#WW$!#Sa&5UQ!$+{$!#?i%!$E7$!$7$,!}j5!#W{$!zX%N!z0,O!}NH!$tm/p+01@O2S6\Q16!s3$!}DD!|C$!$Nt%6]!w&2!}D+!$Rx$Q6R!}D4`!}D;L!#H|'!v$$!}>8]!}>@\!t8%!};-a!};&!%fw<!t;$!#H|S~!#8P5!v]%!#8S4p+01A!~$7b!~&Q!#I&3!#3w-6!%h'<!uX4!~-<^O3S6!%gl26!%gl'50O2!s$S!{{$K!#I&,U!#>\$4f^!#Hg'!sB$!#RV$!#]G'5]Q!#u<$!{|&aQ1!$'L0!|056!#:L,P!xq,Q!#HgDbQ!#;O3!#:O0MO3S6c!{9&c!|1D!sU$!%\+$Q6!$Ev$;f_O2S6e!uD%fQ!|>2!{o0!se$!#\m%6!#\m4b!|O;NO3S6h!t=&`O2S6i!#Hg-!#AH$!#;[,!|X>!w<&k!|[0c!|[&l!|[=`!#Hg-!#W0$!#:sGdfc!{uOOKS6n!#Hg:]O!~d06l!|$=!t}$S6o!|'G`O3S6p!|'3p!|'+!$8C$6qO!{xC!xf0Bfc!#:y,c!#:y;c!#:y,cO1Q!y`%!sL-!#:y$p+0!$Jl$4!#3|$!#;#5!#ri$fb!#:`%rO2S6s!sH0aO2S6tQ16fa!sK&uO2S6!%c&0!{5$wQ6Y!t,%!}{5!}iM!}67p+01BO2S6x!#:7%B!#I--!|N$!{7%!y|=4!#7/9!#7_7B!#7_9CQ6n!#I7+!y?'!xTE!s$1!v=&!#`{$5!%U8&5sQ!$,;$!#H9'!#L`%!vR:!wB+!$hE+!#Hs1Q!}c,R!#>KF!#?5$1!#5J7NO3S6y!zY%6y!#5JC!sU$!#d'$Q6zQ6iO!#>U6h!sv&h!#5+3c!#5+:OO3S6!%p>&!zY$|!#>[9`!#5%?_O!}V$}!#5%/d!#5%%~!#5%<a!#HsVe!#5$P!#Hs-!#6r,6~!#4i<a!#=kJaO3S70!#4f17!vZ$>O2Q5\O!{#G!#Hq%Uf`O2S71Q14f`Q1YO2S7!#5$3e!#5$,e!#5$;e!#5$,eO1Q6!%lv8!};$O!#5$&C!#5$6d!t<$fd!#4[$73O2S74!sH0cO2S75Q16fc!sK&6O2S77!tb/!yr$78Q6u!t,+71Q7!#3y&!#WD$!#Sf&61Q!$,,$!#;o$7!#WV$!#T2$!}z:!#Wh$!zh%R!z@,S!}^H!$s</p+01DO2S7:!#5r%D!}TDOO3S7;!w6%7;!w22!}T+!%kL%6!%kL4d!}T;P!#I''bO!#I':a!}N@`!t8%!}K-e!}K%7<!}K=b!#I'U!yV%!#8M8D!#8M9E!~;7f!~=Q!#I-4!#42,7<!~A=b!~AKbO3S7=!~A3=O!~A'!#:LQO2O2Q!~B%a!~B$Q2`Q!#RD$6!%l4&67Q!#vR$!{g&>Q!#:x'!#R>%!{s4!#R8$!y%%T!x\,U!#HnC7?Q!#;J3!#:J0QO3S7!#iA%7!#QyD!sU$!#A]$Q7!#i@&cO2S7!&&0$7!%wf'!se+q!se3D!t<&D!|:4f!|:;RO3S7!%%Y$;fdO2S7F!#Hn,7GQ!|C/c!|C@!&,x$7H!|F0g!|F&I!|F=d!#Hn,7JQ1!#:nJhfg!{]OOKS7K!#Hn:aO!~O07I!{h=!t}$S7L!{kGdO3S7M!{k3M!{k+~!vQ%NO!{^A!xd0Bfg!#:j,g!#:j;g!#:j,gO1Q7BO!#:j:EO!#:j&E!#:j6!$;A$ff!#\m&7O!sE0!&n?$fe!#:d%PO2S7!$ie0!{,$RQ76!tN0U!#Im$4fb!#\w,!~1/!}wM!}D7p+01FO2S7S!#:0%F!}:-!|\%!{E%!z2=4!#6}9!#7U7F!#7U9GQ7!#6k+!yM+!xbC!s$3!v7'!#nq,15!$'C,!#HC'!#L]%!vS:!s`+!$g5+!#H}1U!}r,V!#>EGx!s~/!#5Y0RO3S7!$r&$Q7T!#5YC!sU$!&Pr%7UQ7F!sU/!sX'7!&'m%7!&^X3!#3r$!#5;6SO3S7V!#5;%eO2S7W!#>U9d!#58?cO!{e$X!#58/h!#58%!$Lx=e!#H}Vi!#57P!#H},!#7%-7!$L3=e!#=bJeO3S7!$L327!$L3'6!{2FQ2`Q6tQ6!%M~/Q1Bfi!#4{,i!#4{;i!#4{,iO1Q7WO!#4{:GO!#4{&G!#4{6hO2S7[Q!%x]$HO2S7\O2S7]!sK0!#^#$fg!sH&^O2S7!%7_&39Q7P!tJ0U!&<D,!#4w+vQ!#4}'13Q6WQ!#yR$!#@&%!#T&,!}h;!#WS$!zV%V!z-,!&USG!$qr0p+0!u?%a!#5a%H!}BD!|A$!#7F$Q7b!w62!}B+!&Z9%7V!}B4h!}B;T!#Hk'fO!#Hk:e!}<@!$H4%!}9-i!}9&c!}9=f!#HkYG!#8<9H!#8<9I!~%7j!~'Q!#Hk3!#3x-7c!~/=f!~/KfO3S7d!~/3!{+$!~/$LO2!s$S!~<$r!~E$!#_{&6wQ!#tE$!{Z&eQ!#:`'!#=w$!{f5!#Qk$!xt%X!xO,Y!#H^DfQ!#;'3!#:'0UO3S7!#i8%7g!{gD!sU$h!{g&!#i7&gO2S7i!uD%!$'S'!se+q!se3k!t<&k!|,4j!|,;VO3S7l!t=&hO2S7m!#H^-!%v0$!#;7,!|6>!|n$S7o!|90k!|9&!%sE=h!#H^-!#aN$!#:OGlfk!{POOKS7r!#H^:!#gp%!{[+!%r^=!t}$S7s!{^GhO3S7t!{^3t!{^+X!vQ%!$_{?!xb1Bfk!#:_,k!#:_;k!#:_,kO1Q7iO!#:_:IO!#:_&I!#:_6j!t<$fj!#H\'v!sE0i!sE%i!#:Y%wO2S7!#C%&3MQ7^!tD0U!&?J,!#:Y'!#\r$!}}%!}kM!}87p+01JO2S7y!#9o%J!#HR-!|P$!{9%!y~=4!#6d9!#7<7J!#7<9KQ7r!#HR+!yA'7!$eSQQ!#n,1!$&u+!#HL+!#Ht,!vM5!s`+!$[<+!#HL1Y!}`,Z!#=~G!$pW,!#5G2VO3S7!&Zk%7z!#5GC!sU${!x|$Q7{Q7m!sU/!#>0'l!sv&l!#5%3k!#5%:WO3S7|!#5%%iO2S7}!#>69h!#4~?gO!{U$!&[`0l!#4~$8!&[`=i!#HLVm!#4}P!#HL-!#6o,8!&\5=i!#=CJiO3S81!#4c181O!#4c&vO!zvC2`Q75Q7!%m/1Bfm!#4i,m!#4i;m!#4i,mO1Q7}O!#4i:!%p-$!}$%!#4i5!yS%fl!#4J$82O2S83!sH0kO2S84Q!&1>$!sK$5O2S8!u0'3_Q7!%'>2!#=:$fh!#4o-QQ!#4u'13Q78Q!#y-$!#?n$8!#55$XQ!}f>!#Vy$!zT%Z!z+,[!}JH!$c#/p+01LO2S88!#5Y%L!}@DWO3S8!%8{%89!w62!}@+|!x%%7|!}@4l!}@;X!#HJ'jO!#HJ:i!}:@!$b5%!}7-m!}7&:!}7=j!#HJYK!#849L!#849M!~#7n!~%Q!#HJ4!#3v,8:!~,=j!~,KjO3S8;!~,3;O!~,'sO2!s$S!~<$3!$4?%7RQ!#sZ$!{T&<Q13Q!$&+$!#QJ%!{`47!$<j,\!xI,]!#HDC8=Q!#:{3!#9{0YO3S8>!zi%8>!{aD!sU$!'AV%8?!zk&!~s$@!uD%AQ!{n2!{G0!se$!%Xh$Q8B!|#4n!|#;ZO3S8!%z-&lO2S8!%z-,S8EQ!|0/k!|0@!|h$S8F!|30o!|3&G!|3=l!#HD,8HQ1!#:GJpfo!{JOOKS8I!#HD:!#Ej%!{U+G!{U=!t}$S8J!{XGlO3S8K!{X3K!{X'74!vQ%!#Q'=!x`1Bfo!#:W,o!#:W;o!#:W,oO1Q!yZ%!sL-!#:W+MO!#:W&M!#:W6nO2S8MQ16fn!#:5%NO2S8!#i~0m!ta$fm!sH&PO2S8!#i~&3mQ85!tJ0U!&Ha,!#:W+_Q!#:]'!}oM!}<7p+01!tr$R!#9m%N!}2-!|T%!{=%!z&=4!#6b9!#7:7N!#7:9OQ8I!#6P'!yE+8!#V_Q!v'&!#K_%!v1:!uq'!$ZI,!#H+1]!}H,^!#=`G~!s~/!#5/0ZO3S8!%gM$Q8S!#5/C!sU$!%9d$Q8TQ8!%}d78!%}d%8!%}d4o!#4i:[O3S8U!#4i%mO2S8V!#=p9l!#4f?kO!};$W!#4f/p!#4f%X!#4f<m!#H+Vq!#4eP!#H+,!#6W-8X!#4N<m!#<}JmO3S8Y!#4K2YO!#4K&QO!zXA2`Q!&zu'^O2S8!zJ0Q1Bfq!#4[,q!#4[;q!#4[,qO1Q8VO!#4[:!%ms$!|l%!#4[5p!t<$fp!#Uw&8[!sE0!%l=$fo!#4U%\O2S8!#it&4=Q8!#iR2!&?I+!#4U+xQ!#4['!#j0$8ZO2S8^!s=$4Q!}a>!#VN$!zO%^!z#,_!}EG6!&p}/p+01PO2S8_!#58%!$_[D!|:$!&`b%8`!w%2!};+!%]a$Q8U!};4p!};;\!#H#'nO!#H#:m!}5@l!t8%!}2-q!}2&a!}2=n!#H#YO!#7k9P!#7k9Q!}z7r!}|Q!#H#3!#3q-8a!~$=n!~$KnO3S8b!~$3bO!~$'OO2!s$S!~9&f!~9&cQ2`Q!$%4$!#Pq%!{R4!#Pk$!x`%`!x;,a!#GqDdQ!#:h3!#9h0]O3S8!'qd%8e!{SD!sU$!#`l$Q8f!z]&oO2S8!#Y?$8!$iC'!se+q!se3!#b'$Q8i!{q4r!{q;^O3S8!%/k$;fpO2S8k!#Gq-!%8h$!#:t,!{z>!|Z$S8m!{}0s!{}&n!{}=p!#Gq-!&mp$!#:4Gtfs!{<OOKS8p!#Gq:!#^|%!{G+n!{G=!t}$S8q!{JGpO3S8r!{J3r!{J+]!vQ%!#PR;!x^1Bfs!#::,s!#::;s!#::,sO1Q!yX%!sL-!#::+!$o9$!#3;$!#::5!'v%$fr!#9s%!x8$!&\L0qO2S8vQ!&+v$!sK$wO2S8!#i9&4NQ8\!tJ0U!&D@,!#:@'!#[x$!#io-!#}e$!#Rr%y!sD$!~#F!}L7p+01RO2S8z!#9o%R!#H%-!|d$!{M%!z:=4!#6d9!#7<7R!#7<9SQ8p!#H%+!yU'8!#V>Q!u}'!v':!uk'!$YY,!#G{1a!}R,b!#=\G!&=i-!#591^O3S8!$I$%8!%5{D!sU$!%zy%8|Q8kO!#=f6!#p?$Q8j!#4s3s!#4s:_O3S8!$FP$;!zP%~!#=l9p!#4p?oO2O2S90!#4p/t!#4p$91!#4p<q!#G{Vu!#4oP!#G{-!#6a,91!#4X<q!#<yJqO3S9!'{$29!wB$>O2Q7xO!zP?2`Q7[Q7!#du/Q1Bfu!#4[,u!#4[;u!#4[,uO1Q8~O!#4[:!%ky$!|Z%!#4[5!wl$3Q16ft!#49$94O2S95!sK0s!ta$fs!sH&6O2S9!|H'4kQ8!#h}2!&<L+!#4[+!#UF$!#i[,!#wg$!#4[$98Q13Q!$3g$!#Uv%!}b4!#R}$!zP%b!z$,c!}FH!#u'/p+01TO2S99!#53%!$<eD_O3S9!'}O%9:!w62!}<+!&j_%8}!}<4t!}<;`!#G|'rO!#G|:q!}6@p!t8%!}3-u!}3&;!}3=r!#G|YS!#7f9T!#7f9U!}{7v!}}Q!#G|3!#3r-9;!~%=r!~%KrO3S9<!~%3<O!~%'!#t+C!s$5!~<$w!~E$!#PW$!{B48!&Y%,d!x',!+8jCS9=Q!#:Y3!#9Y0aO3S9!#h_%9!#h_D!sU$!#h_%9!#h_&sO2S9!#h_$9!#h_@!se$!#h_%9!#h_4v!{a;bO3S9!#h_&!zo$!#h_-9!#h_0s!{j@!|J$S9!#h_0w!{m&!#h_=t!#Gl,9!#h_Mxfw!{+OOKS9!#h_;qO!}v09!#h_=!t}$S9!#h_GtO3S9!#h_29!#h_'83!vQ%!#c'9!x\1Bfw!#:5,w!#:5;w!#:5,wO1Q9!#h[<!$L1$!#3%$!#:55!%O[$fv!#Z~&9M!sE0u!sE%u!#:/%NO2S9!#hw&4{Q9!$SK2!&A>+!#:/+!}G$!#i3-!#}#$!#:/%PQ13Q!$3=$!}wA!}D7p+01VO2S9Q!#9W%!$D&+3Q!|\%!{E%9!#hgPU!#6|9V!#6|9WQ9!#hg+!yM+9!#hgR!uw&!u}4!ue'ffO2Q8c!w:&!}e$e!}=,f!#=7F!$lf-!#4|2bO3S9!%3^%9R!#4|C!sU$!'Kw%9SQ9!#hT79!#hT%9!#hT4w!#4^:cO3S9!%11$;fuO2S9U!#=G9t!#4[?!'%c$9V!#4[/x!#4[%W!#4[<u!#GWVy!#4ZP!#GW,!#6L-9W!#4C<u!#<TJuO3S9X!#4@2XO!#4@&!#hT=Q2`Q84Q85!xe1Bfy!#4F,y!#4F;y!#4F,yO1Q9UO!#4F:!%j1$!|K%!#4F5x!t<$fx!#4F'!'Jd0!'n9$fw!#4F%ZO2S9!#hh&5GQ9!'Sp0U!&9h,!#4F+!|u$!#h|-!#vn$!#4F%\!sD$!sA$!#UV%!#4R3!#UP$!zH%f!yx,g!}>H!$bs/p+01XO2S9]!#4v%X!}4D!|3$!%88$Q9^!w02!}4+!$^-%9T!}44x!}4;d!#GO'vO!#GO:u!}-@t!t8%!}'-y!}'&_!}'=v!#GOYW!#7Q9X!#7Q9Y!}s7z!}uQ!#GO4!#3j,9_!}y=v!}yKvO3S9`!}y3`O!}y'!#hMV84Q8!~?%!{<4!#O}$!xJ%h!w},i!#GIDaQ!#:D3!#9K0eO3S9!&%T%9!&%TD!sU$!&%T%9!&%T&wO2S9!&%T$9!&%T@!se$!&%T%9!&%T4z!{[;fO3S9!&%T&xO2S9!&%T-9!&%T0w!{d@!|D$S9!&%T0{!{g&!&%T=x!#GI-!&%TM|f{!z~OOKS9!&%T;uO!}p09!&%T=!t}$S9!&%TGxO3S9!&%T29!&%T'8!%U5$9!%|k7!xZ1Bf{!#:#,{!#:#;{!#:#,{O1Q9!&%D8!~o$O!#:#&Y!#:#6!$Kz$fz!#:#'!+'Q0!%7f$fy!#:#%rO2S9!%>'&5WQ9!'Q92!&?1+!#:#'!#[$$!#hc-!#|@$!#:#%t!sD$!#G/$!#Zz$!}u:!}B7p+01ZO2S9u!#9O%Z!#GG-!|Z$!{C%9!&&DL!#6D%!#6t7Z!#6t9[Q9!&&M+!yK+9!&&MR!uq&!uw-!u_'!$W0,!#gy1i!}<,j!#=0G!&Y_=fO3S9!%u~%9v!#4{C!sU$w!zG%9wQ9!&%>79!$a=%9!%KO4{!#4]:gO3S9!%sW$;fyO2S9y!#=@9x!#4Z?wO!yy$z!#4Z/|!#4Z%{!#4Z<y!#GHV}!#4YP!#GH-!#6K,9{!#4B<y!#<MJyO3S9|!#4?2|O!#4?&!#gy;Q2`Q8MQ8!'vj3}!#4E,}!#4E;}!#4E,}O1Q9yO!#4E:!%hQ$!|J%!#4E5!$N/$f|!#3~%}O2S9~!sH0{O2S:0Q!%~_$HO2S:1O2S:!sm'5rQ9r!tJ0U!&8&,!#4K+OQ!#4Q'!#hS$!#vK$!#4K$:!}@%[Q!#Gp'!#4W4!#U8$!zL%j!y|,k!}BH!$}f/p+01\O2S:4!#4{%!'/$DgO3S:!t6$4Q:5!w62!}8+!#K3$Q9x!}84|!}8;h!#GL'zO!#GL:y!}2@!yz$!}/0}!}/%:!'R>=z!#GLY[!#7V9\!#7V9]!}w7~!}yQ!#GL4!#3n,:!'Rt=z!}}KzO3S:7!}}2:7O!}}'!&KVV8MQ8\!~E$!{6-!#Ot$!xD%l!ww,m!#GFC:8Q!#:I3!#9I0iO3S:!+nN%:9!{7D!sU$!#p-%:!+nW%!~I%!'UD$:<!{D3!zu0!se$!&^F%:!&^F4~!{U;jO3S:>!t=&|O2S:?!#GF,:@!{^0{!{^@!|>$S:A!{a/p!%j7$!{d$B!{d=|!#GI,:C!{g;L!{77A!t1$!{%OOKS:D!#GO:!#3N%!{4+B!{4=!u'$S:E!{7G|O3S:F!{73F!{7'95!vZ%G!zv6!xa0B!ud$!#:1+!s5&!#:48!sR-4!s5,Q!yg%!sR-!#::+!%n[$!#3-$!#::5~!tE$f~!#GY&:H!sE0!#wc$f}!#:4%IO2S:!%:T$3Q63Q:1!tD0U!&=G,!#:4+[Q!#::'!#hX$!#{|$!#:4%KQ13Q!$2%$!#[+%!#:@3!~0%!}U7p+01^O2S:L!#9\%^!}K-!|m%!{V%!z@=4!#6Q9!#7%7^!#7%9_Q:D!#6?'!yU+!xj7!s$?!uk'!&oq0!,,h$fn!#GS3m!#53+n!#=7F8!#3r1k!#3:2!,76%:M!#50C!sU$!'Gz$Q:NQ:!sU0!sX':!#vk%:>!#4j2!#3I'!#4m6kO3S:O!#4m%}O2S:!'P7:|!#4j?{O!yv$Q!#4j2A!#4j%R!#4j<}!#GYUp+0!}r%!#4lR!#Gb,!#6g-:R!#4U<}!#<cJ}O3S:S!#4R2SO!#4R&!#]19Q2`Q8vQ8!%{d/!#4I%B!#4X0B!#4X>B!#4X0BO1Q:PO!#4X:_O!#4X&_!#4X5p!%l;&6!x3&!#4^%T!sK3@!sK+!+K$$S:UO2S:!%[{&6OQ:!'[e0U!&6},!#4d+sQ!#4j'!#hv$!#vY$!#4d%W!sD$5Q!#Ui+!#4p39!+ZI,n!}a,o!}aH!#h@3`O2S:X!uO&`!}WD!|S$!#X|$Q:Y!w<2!}W+!+sh%:O!}W7A!}W;l!#Gu'~O!#Gu:}!}Q@!%_W%!}N1B!}N&Z!}N=~!#GxY_!#7u9`!#7u9a!~>:Cp!~CY!#H+3!#4D-:Z!~G=~!~GK~O3S:[!~G3[O!~G'MO2!s$S!~`$t!~i$!{B$!#PN$!xM%p!{6,q!#G~D!#qU$!#ZI=mO3S:!,G3%:]!{CD!sU$!#p]%:^!zJ%!~X&S:!%o@$:`!{S3!{%0!sh$!'J,%:a!{d7C!{d;nO3S:b!tC,AO2S:c!#H/-d!{p/!#46%!{s>!%Z%$:e!{v3D!{v&f!{v<!tM&!#H5+g!{|;!{48E!t4$!{>[OKS:h!#HA:!%#_%!{I+f!{I<!u:+S:i!{OF!sU%3S:j!{R3j!{R+!&/o$:k!{74!x}0!ue$D!#:k0D!#:k>D!#:k0DO1Q!z'%!sR-!#:k+!ys$4!s0$!#:k9!$&K$!s0$!#:k'l!sK3B!sK+!+24$S:mO2S:!+n~&6\Q:!'Ja2!&<~+!#:k':!#:q,!#ib$!#|~$^O2S:oO2S:p!sG$MQ!#\4+!#:z3!~^%!~'7p+01bO2S:q!tz&!#sA-!}@%!{{%!z_=4!#7,9!#7]7b!#7]9cQ:h!#HT+!ye'!xw5!s$AQ8!'}%0!$Vx+!#HN1q!#5[+r!#=kG!&`c/!#5X0nO3S:!,O5%:r!#5XC!sU$s!zM%:sQ:cO!#=u6!#wp%:b!#576D!#57:oO3S:t!#57+BO2S:u!#=~8p!#>f$!#54<p!#7=$O2S:v!#572E!#57%w!#57?B!#HZYFp!#59a!#Hf-!#7C,:w!#4z?B!#=HI!sR%3S:x!#4w2xO!#4w&!$Z/7Q2`Q93Q9!$8&1!uQ$F!#4}0F!#4}>F!#4}0FO1Q:uO!#4}:!#}|$!s0$!#4}9!%dL$!s0$!#4}'y!sK3D!sK+!+mO%:zO2S:!'WF$3Q6xQ:m!tP0Up+!&7&1!#5'+JQ!#51'!#jB$!#x&$!#Hp%|Q13Q!$3P$!#W$%!#543!#Vz$!~'%r!~',s!~'H!#id3dO2S:}!uU&d!}yD!|u$!+=D%:~!wB2!}y+!&w-%:t!}y7E!}y;p!#Hp&p!#9^$!}s=B!}sC!xZ&!}p1F!}p%;0!}p@C!#H|Yc!#8E9d!#8E9e!~`:Gp!~ee!#I04!#4u,;0!~i@C!~iNCO3S;!%H92;!}X$!~i$!&$CV93Q9NQ2`Q!#Qd$!{N%t!{N,u!#I0C;!#>v$!$Rs=qO3S;!,+{$Q;3!{[D!sU$!&tK%;4!zb,DO2S;!#d_$;6!{k3!{A0!sh$!+l6$Q;7!{|7!+u:;rO3S;8!tC,EO2S;9!#I0,;:!|,3D!|,C!+uF$;;!|03!+uI%;<!|0@!+sb,S;=!|3;!{C8I!t4$p!{MfOKS;>!#I?9p!#:p%!~`-;<!{[@!uI$S;?!{^JEO3S;@!{^3@!{^+!#M3$;A!{A2!y50!u^$H!#;A0H!#;A>H!#;A0HO1Q!z;%!sR-!#;A+eO!#9t&e!#;A9!+q^$!s0$!#;A&;B!sK3F!sK+!,;P$S;CO2S;!+F^&7:Q:zO!#;A3!&=C/!#;A+VQ!#;G'!#kO$!#~x$!#;A$;!$Rd$qQ!#Ij'!#;M4!~q%!~>7p+01fO2S;F!t}&!$<H+3Q!}S%!|6%!zo=4!#7L9!#7|7f!#7|9gQ;>!#6z'!yf+!xx3!s$C!#5R/u!#5R+v!#=zF9!$M01k!#3S2!+wG%;G!#5OC!sU$!+bq$Q;HQ;9O!#>+5;!'fU%;8!#5-6!+xB;sO3S;I!#5-+FO2S;J!#>2<E!#5'BDO!y]$K!#5'2!+xW%;L!#5'?F!#I#YJp!#5,m!#I3,!#7C-;L!#4k?F!#=HMFO3S;!&5x2;!&5x':!&tD5Q2`Q5WQ:!+sz/!#4_%J!#4n0J!#4n>J!#4n0JO1Q;JO!#4n:g!#3I'g!#4n9!'_b$!s0$!#4n'N!sK3H!sK+!,+$$S;OO2S;!$2O$3Q7SQ;CO!#4n3!&7G/!#4n+nQ!#4t'!#kY$!#yZ$!#4n%QQ13Q!$58$!#W`%!#4z3!#WW$!~5%v!~5,w!~5HO!tt-5p+01h!uR+h!~$D!||$!'s>$Q;R!w?2!~$+!'cU%;I!~$7I!~$;t!#I--!,hc;p!#9:$!}zA!+tP1!}w%J!}w&S!}w@G!#I-Yg!#809h!#809i!~g:Kp!~lq!#I:3!#50-;S!~p@G!~pNGO3S;T!~p3TO!~p'HO2!s$S!#`9%x!|%$Q2`!{X&x!{X,y!#I;DUQ1!#tx,!#:j5uO3S;!&/x%;V!{hD!sU$!-68%;W!zo,!~s$!%zg$;Y!{x3!{N0!sh$!%t9$Q;Z!|17K!|1;vO3S;[!tC,IO2S;\!#I;-]!|:3H!|:C!|x$S;^!|=3L!|=&_!|=@I!#I;-`!|@;!{P8M!t4$p!{ZrOKS;a!#IG=!,';1;_!{h@!uU$S;b!{kJIO3S;!,$T2;!,$T':T!w2%d!{L0!y?0!uT$L!#;U0L!#;U>L!#;U0LO1Q;XO!#;U:iO!#:0&i!#;U9!'hw$!s0$!#;U'e!sK3J!sK+!,4k$S;fO2S;!'jc&7aQ;OO!#;U3!&=y/!#;U+{Q!#;['!#lC$!$$N'!#;X%h!sG$HQ!#Il'!#;d4!#^/$!~K7p+01j!t}+j!#IE-!}]$!|@%!zy=4!#7c9!#8;7j!#8;9kQ;a!#IE+!yd'!xv1!s$E!uV'!+Eb/!#4{0vO3S;!%J]%;!,6+D!sU$!%d?$Q;jQ;\O!#=e6!,lJ%;[!#4Z6!,%|;wO3S;k!#4Z+JO2S;l!#=k<I!#4WB!zK&m!#4W2!,&9%;n!#4W?J!#HgYNp!#4Yy!#Hs-!#6{,;n!#4??J!#=%MJO3S;!$bk2;!$bk':n!yw42`!#u~+!yt6!xA$!%]~$Q;p!ytD!sU$q!yt&qQ;l!x/%r!yw4!&<_%;k!yw7M!yw;xO3S;s!yw,KO2S;t!#;S-u!yz3J!yzCI!tq%!#qd3N!yz&!#qd@K!#;S-x!y}POp!z&}OKS;y!z',!|O-;!#r,@!uF$S;z!z-JKO3S;{!z-3{!z-+!xn&|!z/-!yR0!u9$N!#;B0N!#;B>N!#;B0NO1!y{&!sR-!#;B+!y|$4!s0$!#;B9!$CI$!s0$!#;B'}!sK3L!sK+!,<h%;~O2S<!v=%3Q7yQ;!,Tf1p+!&>\1!#;B'!#^?$!#r`-!t$%!+Uu&S<1!sG$TQ!#^6+!#;N3!#^0$!#GB$z!#GB+{!#OtG!~L0p+01l!uU+l!#;r-!}k$!|_%!{@=!#;r7k!#;r9l!#;r9mQ;y!#;r+!z:'!yL/!s$G!#4v?xO3S<!uP$6Q<2!#4vC!sU$3!z$%<3Q;tO!#;l6!%KX$Q;s!#4s6!,2h;yO3S<!#lz,LO2S<5!#;l<K!#4pB!,2n$<6!#4p2!,2q%<7!#4p?L!#;lYPp!#4r~x!#;r-!#7B,<7!#4m?L!#;rMLO3S<8!#4j1<8O!#4j&{!yu22`Q:0Q:!-0a1!u7$P!#4p0P!#4p>P!#4p0PO1Q<!#kS<mO!#3K&m!#4p9O!}t+!-:V&S<9!sK3N!sK+!,>j$S<:O2S<!+?K&88Q;~O!#4p3!&>c/!#4p+PQ!#4v'!#l7$!t$%!,/q&S<!$VF$lQ!#^8+!#4|3!#^2$!#4p$|!#4p+}!#4pF:!vu0p+0!-\3%!s0$!~9D!}5$!'c>%<=!wB2!sX'<!,nO$Q<4!~97!,/T;z!#]f-MO!#]f=L!~3CK!tD%!~01!,/W%<>!~0@M!#]fYm!#7]9n!#7]9o!~x:Qp!~}~!~}$!#]x3!#5S-<>!#3%?M!#3%MMO3S<?!#3%2?O!#3%&yO2!s$SQ:0Q9!'m]/!#:G0{O3S<!'#s%<!'#s&S<A!{7=!sX$!,7b%<B!z>,NO2S<!#}F$<D!{G3!zu0!sh$!&qd%<E!{X7Q!{X;|O3S<F!tC,OO2S<G!#H`,<H!{a3N!{aC!|G$S<I!{d3R!{d&J!{d@O!#H`,<K!{g;!zw8!s'$Rp!{%~!{%%OKS<L!#]G=!,1%1<J!{7@!ug$S<M!{:JOO3S<N!{:3N!{:';!'-C$<!$^$'!yM1!uD$R!#;50R!#;5>R!#;50RO1Q!zS%!sR-!#;5+oO!#9h&o!#;59!,-T$!s0$!#;5'P!sK3P!sK+!,9W%<QO2S<!&Yy&8RQ<:O!#;53!&?A/!#;5+gQ!#;;'!#rV$!t$%!+U:&S<SQ13Q!$=R$!#]p%!#;A3!#]g$!#;5$~!{;0@!#;8GJ!tz-5p+020!uX'20!#;8,!~F%!}%%!{b=4!#7s9!#8K620!#8K821Q<L!#7''!z;+<!%BZQQ!#5/>|O3S<!&<x%<TQ<!,[q%!#4w0<!$,>$Q<F!#4f6!,0U;}O3S<U!#4f+PO2S<V!#=F<O!#4cB!,0[$<W!#4c2!,0^%<X!#4c?P!#HSYTp!#4e~!#4e/!#H_,!#7A-<X!#4K?P!#<\MPO3S<!&=w2<!&=w';P!yP0!,FH+k!xF3ZO2S<[!y+$!#p{$!yz1!uQ$T!#4r0T!#4r>T!#4r0TO1Q<!&>3;21!#3M&21!#4r9S!}s'1S!#4r'\!sK3R!sK+!,=7$S<]O2S<!+O8&8_Q<!+A@1p+!&?X1!#4r'!#WQ$!#ks-!t$%!,-L&S<_!sG$BQ!#WH+!#4~3!#W?$!{x+A!{M0!,-?G:!'Jg2!-vI$6!s0$!#I/C!xI$!&>R%<`!wH2!~m+!&>R%<U!~m7!,-5;~!#I/-QO!#I/=P!~gCO!tD%!~d1!,-8%<a!~d@Q!#I/X21!#7b92!#7b93!#3T9!yX$!#3Y~!#3Y/!#I;4!#6;,<a!#3]?Q!#3]MQO3S<!&?T2<!&?T';!'=6QO2O2Q!#3d$!#4$/!yY$!-,L&!{#7!uo$O3S<!%Tp%<c!z1,RO2S<!%Ts$<!%Ts?!sk+!%Tv%<f!{N7U!{N:!wG$O3S<g!tI,SO!{T-S<h!{W3R!{WC!|=$S<i!{Z3V!{Z&j!{Z@S!#H}-k!{];!zm8W!t4$p!zw~!zw5OKS<l!#I1=!,/O1<j!{,@!us$S<m!{0JSO3S<n!{03n!{0+!'r>$<o!zc&!yZ0!u:$V!#;;0V!#;;>V!#;;0VO1Q<!%V#;2!#dZ$!#3c$!#;;8!#7?$!s0$!#;;'p!sK3T!sK+!,7x%<qO2S<!#sF&8zQ<]O!#;;3!&@Y/!#;;+;Q!#;A'!#kl$!t$%!+T|&S<sQ13Q!$=P$!#]k%!#;G3<!&1f+p!$Js$!{H-D!#;;G!-^:,!#;;$4!u['24!#I2-!~V$!}6%!{o=4!#7v9!#8N74!#8N95Q<l!#I2+!z<'!yN'!s$KQ!#4X4<!%T]%<g!#4D6V!#4D=BO3S<!$jc,TO2S<!$jc=S!#4DB!'ug$<!#w}3!,//%<!#w}@T!#H^YXp!#4F~!#4F8!#Hg-!#7',<!#x7@T!#<0MTO3S<!$k>2<!$k>'<!+&x,!#He,o!xP6yO2S<zQ14Q<yQ<uO2S<{!yX0!uJ%X!#4V0X!#4V>X!#4V0XO1!t#$O!#4V85!#31&25!#4V9W!}T'1W!#4V'|!sK3VO2S<!$i2&!,;p$S<~O2S=!#3u&99Q<qO!#4Y3!&@W/!#4Y+RQ!#4_'!#kU$!t$%!,,X&S=1Q13Q!$6T$!#W7%!#4e3!#W-$!|0+E!{]0!,,KG:!wR0p+026!v''26!#Hn0<zQ<{O!#HM4!$kF%<!$kF7W!~_>C!#HP-UO2S=!#HS=T!~\C!+7}%!~Y1!,,%%=3!~Y@U!#HSY5!#7'96!#7'97!#3I9Yp!#3N~!#3N8!#HY4!#66,=3!#3O?U!#3OMUO3S=4!#3O1=4O!#@O&}O2!s$SQ!#3U$!#3t2CO3Q=2!#H\+!#3:'!z52DO3S=!|$$6Q=5!zs7Y!zs>E!zs/WO!#Go-=6!zs3V!zsCUO!~I$7!zv3Z!zv&8!zv@W!#Go,=9!zy;!z18[!t4$p!z;~!z;5OKS=:!#Go=!,,_1=8!zC@!us$S=;!zFJWO3S=!&GQ2=!&GQ'<9!wP%=O!#9i3Bp+01Z!#:=0Z!#:=>Z!#:=0!sR$!yH'VO2S=!+WH8p+027O!#:J&7!#:J9YO2S=?!#8{%!,+U%=@O2S=A!sQ3XO!#:u&!,7~%=BO2S=!'sr&9QQ<!#~@5!&@o/!#:M+^Q!#:S'!#jm$!t$%!+S~&S=DQ13Q!$5_$!#\j%!#:Y3!#\a$!|++G!{Y0H!#:MF;!-4Z/p+028!u['2!,NgCp!~['!$_X$Q=EQ!wQ,!}s%!|T=4!#7w9!#8O78!#8O99Q=:!#6u'!zy+!z3%!s$MQ!#3o4W!#3oB!,,:$=F!#3o2!,,=%=G!#3o?X!#GBY\p!#3q~!#3q8!#GB,!#6V-=G!#3T?X!#:qMXO3S=H!#3Q2HO!#3Q&R!wo+!#[^/!#9?1FO3S=!$d2%=!$d2&S=J!xF0[!#:$=G!#:$-!}_$!#8Y&!+;k1Bp+01\!#4o0\!#4o>\!#4o0\!#4o-XO2S=!,C^8!{H$!#3D&29!#4o9[O2S=M!#3E%!+{&%=NO2S=O!sQ3ZO2S=P!sQ&!,/l$S=QO2S=!#46&9]Q=B!#4r4!&AC/!#4r+rQ!#4x'!#jm$!t$%!,+T&S=S!sG$!~b$!#Hh$!#4~4!#V@$!wg+I!|\0!,+GG;!#zZ,!#4r$:!#4r':!#4rF!yP$!#u{%=TQ!wT0=JQ=KO!#Gd3X!~~C!'lq%!~{1!,'H%=U!~{@Y!#GdY9!#6;9:!#6;9;!#3k9]p!#3p~!#3p8!#Gd3!#6X-=U!#3q?Y!#3qMYO3S=!+c72=!+c7'<!#uv/!s$IQ!#3i1\!#3i=HO3S=!$i5,!}G$X!#3o&Q2`!sp0Z!y{C!}@$S=Y!y~3^!y~&Z!y~@[!#Fl-[!z%;!y98_!t4$p!yC~!yC5OKS=\!#Fl=!,'01=Z!yK@!us$S=]!yNJ[O3S=^!yN3^!yN+\!wP%_O!#Fj6^!#8y0^!#8y>^!#8y0^O1Q=!$h#;!/jq$4!~'%!#8l8]O2S=`!#7?%!+vl%=aO2S=b!sQ3\O2S=c!sQ&!,3i%=dO2S=!#c'&9uQ=!#{w5!&@0/!#8l'!#Ze$!#hF-!t$%!+Qk&S=f!sG$PQ!#Z\+!#8x3=!#{w0!{M1L!#8lG!,Uz/p+02!,&>$!s0$!#8lF!}j$!%$_$Q=g!wT2!s['=!/V`%=W!#R^6]!~q>I!#?\-[O!#ZP1!}N=4!#7y9!#8Q7<!#8Q9=Q=\!#Gf+!{s'=_O2!s$OQ!#3DQ`p!#3I~!#3I8!#FD-!#6-3!,,G$!#36?\!#9[M\O3S=h!#332hO!#33&!-iY%!#ff,!y&2JO3S=iO2S=j!yk$!$mi$S=k!zg1Bp+01`!#3c0`!#3c>`!#3c0`!#E^-!~\$!$`U;!/xl%!yJ%!#3p8_O2S=m!~C&!+uu%=nO2S=o!sQ3^!}8'1!,+P%=pO2S=!&L$&:4Q=dO!#3m3!&?X/!#3m+CQ!#3s'!#gZ$!t$%!,%1&S=!#E|$\Q!#S|+!#3y3!#Ss$!}f+M!y40!,$|G!#uz'!#3m'>!u['2>!#3mF!xb$!%^]%=sQ!wQ13Q=jQ=kO!#3]0_!#3]=KO3S=!#rk,!/^v;!xj$!#?OB[O!#<J/!v6%!,$n%=u!#?L?]!#FLY=!#4y9>!#4y9?!#3s9ap!#3x~!#3x8!#FL3!vp5Z!vp1=u!#4+?]!#4+M]O3S=v!#4+2vO!#4+&!&R2QO2O2Q!#46%t!$0l+!#8:Jcp+01bp!wO~!wO5OKS=w!wB>!+~d3p!%ln$!{4$x!wO@_!#De$y!#G]&z!wUD_O3S=!$qU2=!$qU'<|O2O2S=!,Pc2!ta$!#8%0b!#8%>b!#8%0b!#8%-^O2S=!'y~;!000%!|R%!#8%8!%yl$!s0$!tP4!sH%`O2S=~!sK&!,/a$S>0O2S>!$f&&:LQ=pO!#7{3!&=A/!#7{+RQ!#8%'!#e0$!t$%!+MX&S>!sM$!$-{$<!#8/9=!#ws0O!x]0P!#7{G!,~@/p+02!&0w'2@!#7{FLO3S>!$o&%>3Q=!'z;7!#7a2!s[$!$d'%>!$d'7a!#8G=M!#D~-_O!#8D=^!#8DB!+|61=x!#87?_!#87Y?!#879!,/p92AQ=w!#F2+!}@&Q=!$tXR!}qF`O3S>5!}q2>!yM$>O2Q=!$Y:$2`!slAaO3S>6O3S>7!so1!,R%'=AO2S>8!y'1!~Q$d!~`1d!~`?d!~`1d!~`/`O2S>9O!~`;!%nk'2A!~`:c!{^'1c!~`:bO2S>!$nF&!,#B%>;O2S>!&OX&:XQ>0O!~`4!&;I/!~`,eQ!~f+!#bv$!t$%!+{s$S>=O2S>>Q13Q!$,0$!#P|%!~o4!#Ps$!{Z+Q!~c0!+{iG<!+8D/p+02!&$o'2B!~cGNO3S>!';\%>?Q>!%Y>7!}}3!s[$!$hR%>@!~c7c!~c>O!~c/aO!~c>`!~cC!&+]%!#;s0!+{|%>A!~p@a!~pZ!,'%92!,'%92C!#?b9e!ty$p!#?l~!#?l3!#D%E^!vp1>A!#?X?!vc2>7Q>8O2!s$QQ!#4%1!#4U6bO!/p4&Q=R!#5,%!sV?cO3S>B!sY&S>CQ!#n,-!#4o'f!#4o0f!#4o>f!#4o0f!#4o-bO2S>DO!#4o:!%hA'2C!#4o9!'g1$!s0$!#4o9d!sH+!,#-%>E!sK+:qQ>;O!#4i3!&5G/!#4i+qQ!#4o'!#^s$!s}%!+EW-!$#C$!#@o$!#4o4!#Qi$!}Z+S!}20T!#4cG!-,L-5p+02!&$U'2D!#4cFPO3S>!/k<%>FQ>!';C7!#3}2!s[$!%h/%>G!#4c6e!#4c=Q!#4c-cO!#4c=b!#4cB!+sh1!vW%f!#4c%H!#4c?c!#4cY!,#?92!,#?92E!#4c9g!ty$p!#4m~!#4m3!#4cE!,''1>H!#4c?c!#Qf9>B!z]%>CQ=!'2AV>CQ=eQ2`Q=`Q=!/xg1Bp+01h!#3v0h!#3v>h!#3v0h!#3v-dO2S>IO!#3v:!%gI'2E!#3v9g!|}'1g!#3v9f!sH+!+x:$S>!-o>+:}Q!#4+,!#3v'!&4@/!#3v'!#My$!#^|-!s}%!+tW-!#7C$!#Mm%!#4&3!#Md$!|m+U!|E0!+tGG<!/a2/p+02!%y2'2F!#3vFRO3S>!%4[$Q>KQ!wB1!#3v:!s[$!%C`$Q>L!#3v6g!#3v=S!#3v-eO!#3v=d!#3vB!&?r%!#3v0!+tZ%>M!#3v?e!#3vY!+{`92!+{`92G!#3v9!ty%p!#4$~!#4$3!#3vEb!vp1>M!#3v?e!#^^MeO3S>!%&[2>!%&['=bO2!s$SQ=`Q=pg018AS>O!zn-Bp+01jO1O2S>P!#4E+j!#4E%S>QO!#4H6!sX&R!#4K+j!#4K-fO2S>SO2S>TO2S>U!sh-!#4Q+GO2S>V!#4T%!+wC$S>WO2S>!,bn/p!%b=$S>Y!#3<%!+cR%>ZO2S>[!sQ3hO2S>!%`z&!+wz%>]O2S>!#?W&;FQ>JO2S>!'7N-U!wk&S>`!#4o%eQ1YO2S>aO2S>bQ13Q!#P6$!#[v-!t4%!+?@$S>cO2S>dQ13Q!#zY$!#P0%!#5/3>!+VL+p!$3w$!}J-X!#4{BS>!s}%!#l=3!u`$f!#5%%!+wy$S>gO2S>!,nf1!#5/1TO3S>!w$$jQ14Q>iQ!x%%kO2S>!&RZ'!#58:!sd$mO2S>nQ16Q>!/Oi$S>oO2S>p!#4S/i!#5A%S>q!#5D6U!#5D-!+-S$>r!#cM%>sO2S>!&f:$!sx-f!#5M%S>u!}^<!+mR1!w+%j!#5P%v!#5P?gO2O3S>w!tS'!%QWO2!+xz92!+xz92I!#5V9k!u#$p!#5`~!#5`3!#5V+S>y!vy<!+|i1>v!#5Y?!vl&!%T$%S>!$\6$!#5_>gO3S>|O3S>!%X|$!#5b'!'8v&S>~Q=oO2S?0O2S?1O2S?2O2S?3O2S?4O2S?5O2S?6O2S?7O2S?8O2S?9O2S?:O2S?;O2S?<O2S?=O2S?>O2S??O2S?@O2S?AO2S?BO2S?CO2S?DO2S?EO2S?FO2Q>OQ>PQ>Qp!#ph'O4!s;$UQ?F!s/$RQ>Tp!$8T'!sD&XQ?E!s/$VQ>!w<$!#m,$!sD&[Q?D!s/$YQ>!wi$@f~!sA&^Q?C!s/$\Q>]f{fz!s>&_Q?BQ>O!#5,$fwfv!s>&bQ?A!s/$`Q>afsfr!s>&<Q?@!s/$:Q>;fofn!s>&1Q??Q>OQ=~Q>0fkfj!s>&dQ?>Q>OQ:LQ>cfgff!s>%=bQ?=!s/$`Q=afcfb!s>&eQ?<!s/$cQ=df_f^!s>&OQ?;!s/$MQ=Nf[fZ!s>&RQ?:!s/$PQ=QfWfV!s>&AQ?9!s/$?Q=@fSfR!t^&>Q?8Q>OQ9]Q>=fOfN!s>&eQ?7fM!sX$0Q?6Q>OQ<}Q<~fIfH!sI&hQ?5!s/$fQ>!|P$!#Xe$!sD&lQ?!s/%jQ>kfAf@!s>&tQ?3!s/$pQ>s!s/$nQ>of9f8O4Q>qf=f0O1Q>rf0i223H52pB2122i233H50pB0123!sq&xQ?2Q>uf<!sY%wf0!sR%!sK%!sI${Q?1Q>yf8!sI%z!sI6}Q?0f!u?%~Q=of!s<$=mQ=nf1f0O4!s$Ui243H51!t2$4i253H49!s3$5f0O5!tI%i263H48!s3$6!s=+5i273H46!s3$7!s=+6i283H4!u+%8f2O5i293H47!s7$9i2:3H44!s3$:f3!s[&7i2;3H3!s3%;!s[%<3H4!s7%<!sr&1!sT&:!sM/=3H43!s7$=i2>3H4!w>%>!sT+8!sT/?3H4!uc%?i2@3H3!sD%@!sT+>!sT/A3H3!v+%Ai2B3H3!u;%B!sT+@!sT&!us'Bi2C2H!tP%C!sj%D3H3!vB%Di2E3H3!t{%E!sj+;!sT/F3H3!v;%Fi2G3H3!t{%G!sT+E!sT/H3H3!w/%Hi2I3H2!t{%I!sT+G!sT/J3H3!ti%Ji2K3H2!uD%K!sT+I!sT/L3H!vY&Li2M3H2!sJ%M!sT+K!sT/N3H2!u\%Ni2O3H2!u\%O!sT+M!sT/P3H2!u\%Pi2Q3H2!u\%Q!sT+O!sT/R3H!{k&Ri2S3H1!u\%S!sT+Q!sT/T3H2!u\%Ti2U3H1!u\%U!sT+S!sT/V3H1!u\%Vi2W3H1!sJ%W!sT+U!sT/X3H1!u\%Xi2Y3H1!u\%Y!sT+W!sT/Z3H1!u\%Zi2[3H1!u\%[!sT+Y!sT/\3H1!u\%\i2]2H!u[%]!sS+[!sS/^3H1!u[%^i2_2H!uZ%_!sS+]!sS/`2H!uY%`i2a2H!tT%a!sR+_!sR&6O5i2b2H!uW%bi2c2H!sH%cf5O5i2d2H!uE%di2e2H!ur%efeO5i2f2H!u3%f!s+$1fd!t+&a!t+&0O5Q1!0VN0!0V0$1QfFO!0oq%fE!s0%!0V8-1Qf?!sF+=!sF&!%%j$Qf:!s@+9!s0+8!s0+7!s0+6!s^&!0VT,1Qf3!s<%!0V<:3=!s+$4!s+$5Q1Qf<O!0g7U!&-i,15!0yf8Q3;O4S?GO1S?!&C^$Q?H!#[c8Q!sL%!%r[$Q?!&K,%!0mj6!sz%JO2S?KO!#[s6Q1O!st&!/ct$Q?L!#[w-!0xt7!s{%M!vw'!0xt63;!0rw3?!&1T$Q?J!uK5!0xt7!t5%!':/%?N!#\?,!0xt8!tB-!0xt7!tb6!0xt5!tD%!'0S%?O!#]9,!0xt8!tD1`!sFBa!sFBb!sFBc!uLHd!uL:!-?7%?!-c+-!#IS%g!sY8!#MK'!sZ$!#_LD!0xt8!tq7!%@d,!0vo6!t~%QO3S?!+%F%?!+%FCQ!sV%!+%G%?SQ!{Y1!#Qx6!sY&!'wK%?!'wK3Q?!&+U:!155I!&YW6f!&YT6fgQ3!#N3%S?U!0xw@?UO4S?!-|l;!|p$!#aE<!0xw6!t@$!#S-1!~X7?UO!0xw%?!+'E<Q?!-zn13<!tW:{!tWF?!+&o<!t74!#P\;!0xb6!zT$3S?!+'-2?!+'-'!0xb8!{4%O2!s$Se!#;[$i2g6g_strm!s6$gi2h5g_msg!s5$hi2i5g_err!s5$ii2j6g_seek!s6$ji2k6g_skip!s6$ki2l7g_reset!s7$li2m:!t,$ategy!s:$mi2n7g_level!s7$ni2o6g_pas!s[%oi2p5g_eo!#=N$pi2q7g_star!sF%qi2r7g_again!s7$ri2s5g_how!s5$si2t6g_jun!tt%ti2u8g_direc!sh%ui2v5g_ou!s5%vi2w4g_!st&wi2x6g_wan!sD%xi2y6g_siz!vQ%yi2z!t}$th!s6$zi2{4g_fd!s4${i2|6g_mod!sT%|i2}3g_x!s3$}i2~!v^$l!uQ%~f!16{RHi301gn300011300101H112~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12gf2O1Q!1e04!#3O6!%B]6f!%BZ6f5f6!#Z[&ei312H!yA$31i322Ha!s2$!#C+$1i331!sC%3i341!sB%4i351v!s1$5!s+$0o").
Qed.

(** [avail_in] set; [x.pos] set. *)
Lemma wr_ok_ain : forall (g : G) a, gz_ok g -> 0 <= a < 2 ^ 32 -> gz_ok (set_ain a g).
Proof. ltac2:(KReplay.run1z (kr_t_GzWriteP ()) [] "#1=7p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10p,3ptrp,2DSp,2ISO3g001mS11g002KS12!sH3f1O4g008YS13g0094S14g009PS15f1O2g009nS16f1g00:JS17g00:gS18g00;ES19g00;jS1:O1O1S1;Q18Q19!s%1!sB$O1S1<!s,%=O1S1>O2S1?O2O2Q!u/5Q13!s%$4Q15g00>OS1@g00?lS1A!u940O4S1BO1S1CO2Q16Q1CQ17Q!tZ$g00AFS1DQ!s%,!t\&O1S1EO1O2S1F!tT%!tA0AkS1GQ!s}%HO2!s>$Hg00CHS1IQ1;g00CeS1J!t\9KO2S1L!s}0g00<OS1Mg00<lS1NO1g00EBS1O!t4&P!t4&PQ1N!s`&g00F^S1Qg00H@S1R!t;9SO1!t1$Qg00I]S1T!sM7!sJ&!uW&Q1K!vI&KQ!uu48Q1<O1S1Ug00K8S1V!tE9W!t~&W!xa7!s%/DQ1EO1S1X!w?'!s$/S1Y!tM+Qg00LUS1Z!u7>Qg00N4S1[!u[Eg00OPS1\!u59]!uw&]!yB+Q!tp$2S1^!t`0PnS1_!t`BRJS1`!sJBSgS1a!sJBUES1b!sJBVfS1c!utHXDS1d!ut9e!ut&eQ!ud+g003lS1fQ11g00YaS1g!sb7g00[>S1h!sM%[^S1i!sm$5O2!yo$8!|p$n010!s#$20000O3!u4+\;S1j!u4H]WS1k!sJ,g00_3S1l!uF9mO3S1n!uK&nQ!#3_&!sw0`PS1o!s_,Q!s[%p!{,&pQ!}g1!s^,amS1q!s^4r!t;&r!t;&g00cJS1sQ!v`$Q1Sg00ccS1tO3O1!sr$!sj0!u>51O4O3Q1I!zK$J!sE7S1uO2O2pB1000!tx&!t>+KQ15!t9%!x0&4FS1v!s1%5aS1w!sx%g007>S1x!tM8!uu$IQ!xK$Q1iQ!#3x51O4Q1tO2S1y!xZ'Q1;!x]1Q!tv$3!tv%!yp%eAS1z!x%7!u5'v!s+$!ts,f_S1{!tsFy!}r'!z34!tT6h;S1|!s]$!z'%6Q15f!vh$6f0!#4u0=!#4Q'2O2i201cpB0120S1}g00h\S1~!tz+1MS20Q11O1g00i9S21!{G83S22!{p&6!ug&2!uC$>O2!|'%jVS23!|'9O2!s$S!{+/Q1@Q!#<$4g00mRS24!t@44f1O5S25O4S26O1S27!{S%27!#8|45Q1GQ!sL%8!|Y%28!{+<Q!sz%9O2S2:!so2MQ1NO1Q1O!st&;!st&;!#;V+Q1Q!zR6!s{&<!#5z&Q!#;H4!sI$!#;I129!uK&9!uK5UQ!#;<4!t5&=!te&=Q!#:X-Q!#:S4!tB/QQ!#:O4!tb7!#:K4!tD&>!tz&>Q!#:<-Q!#:74!tD2`!sFBa!sFBb!sFBc!uLHd!uL:?!uL&?!uL/!~n%g!sY8!#4I+2?!#9iHQ!#9d4!tq8!#9`,!#7C5!t~&@O3S2A!u'&A!#9\5Q!#9W/!sV%B!yG&BQ!{Y1!sY+q!sY4!#FF%2C!t1+!#85&2<Q!#9HKQ!~865f2O5S2D!#9b?Q2DO4S2EO!#9c:29!#9c/!#7d1Q!#9T4!sx$O!#9UD!sN$!#9V$2F!#9V<!ti$!#8$+Q!#9Q4!yD&!tl8{!tlF2F!#9N<!tL4!#9I$}Q!#8a&Q!#8\%Q!#8W4!z:%3S2G!#8X2GO!#8X'Q!#8S4!zr&O2!s$Si211HpB1121f!s|&g010N!#;L$g01!|-'!u''O2S2H!sD+2JS2I!sG%O1Q!s1-1!s%Hg013hQ2HO1g014J!uF,O!#:=G15iS2!#AA4GfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OKS2KO4S2LO1S2M!|j&M!#:i:!sL$N!}k&N!|3>!sz$OO2S2PO!#:i;!st$Q!st&Q!#:iD!s{$R!#:i?K!#:i4O!uK&O!#:iJ!t5$S!te&S!#:iDK!#:iAK!#:iG!tD$T!tz&T!#:iDK!#:iAK!#:iAK!#:iAK!#:iAK!#:iG!uL$U!uL&U!#:iGK!#:i/U!#:i]K!#:iT!t~$VO3S2W!u'&W!#:iD!sV$X!yG&XQ!{Y1!#:i8!sY$Y!t1&Y!#:i4R!#:iN!~d5H!~fQOKS2Z!#;=AZO4S2[O!#;=;O!#;=SZ!#;=IZ!#;='\!#;==[!#;=DK!#;=N!tl42\!#;==[!#;=^K!#;=$]!#;=2]O!#;=@K!#;=Xg017dS2^!zZ-@fGO1!zL%!s2%!#6&%S2_!{'1G!sO'4!s2&!yH%fCO2S2`!sY%a!sY-!#8<'!s^-!s2$!#8<%S2b!sT1FO1S2cfF!t[$fF!tV+d!sM,2cfE!sE%E!sE$S2eO2S2f!tx/!t_%gQ16fC!sK&hO2S2i!sK-Uf!#EU$fB!#82%S2j!t40!#HQ$f?!tS+k!sE0=!sE%=!sE+l!tP0;!sE%;!#5K%S2m!sd0:!sE%:!sd+n!sE0!#N?$f!#N>&S2o!sE08!sE%8!sE+p!sE0!#QJ$f!#QI&S2q!sE06!sE%6!sE+r!u005!sE%5!u0+s!sB$fQ11f!#7B+f5!#7ABS2t!tE03!s~%3!tE+u!tE/!#7C/f1O3S2v!sW$Q2v!#7&B!sU%w!x=$Q2wQ!zI'x!sX'!s[+q!s[3y!t2&y!#7'2fF!#7&9f2O3S2z!{`&DO2S2{!#5l+S2|!t=$!sl'C!#5n>fB!tv%}!#5[-fG!#5E%~!#5E;fD!#3v+S3!#5G;Z!#5G9fAO!#510~!#51;!t8%S31!#53EfDO3S3!sU$!w9%!#4x&3!t<$>O2S34!x},<!x}%<!x}'35!s,%6O2!s$MQ13Q!#4S$!#3~$!#3V$!#35$!~q%!~R%!~9%!}x%!}_%!}F%!},%!|l%!|S%!|:%!{y%!{`%!{,%!zl1fcO2S37Q16fc!yP&S38!sN$!z3$!xt%!wa=!#Q54cQ2ZO5S39O4S3:Q!w8'S3;Q!v1QO2Q!#7]4H!#7],HO1Q2{O!|_1!#7P+!sQ,!s2$!#Hf-!x%'G!x%%G!#6Y$3<O2S3=!um$d!vC0DO2S3>Q16fD!sQ&?!tC0UfC!t9$fC!#H5-!t4'@!t4%@!y7+@!sE0!#[>$f>!sE+A!tJ0!yu,!#4t$3B!sd0!#7E+!sd&CQ!x}>!s|+!#69+!#FI0f5!}v,6!#F2G!tW'4!sx%4!tW&!t</!#5i0!|g$D!sT$Q3D!#5iC!sU$E!v}$Q3E!x_2!sX'2z!sv%2z!#5U3G!#5U:3O3S3F!#5U%EO2S3G!#DC8fD!#5R?C!w>%H!#5R/H!#5R$3I!#5R<!#X/E!#G84I!#G:POKS3J!#6<'!#7F-3I!#6&<!#XKJfEO3S3K!#Cv13KO!#Cv%2lO2!s$QQ2^!z_&eO2S3LQ16fe!xA$S3M!y:1@fI!#Cr,I!#Cr'!sL1G!sL'4!s2&Q3GO!#38:!sQ,!s2$!#386H!{L%H!|}+NQ13Q!#3;$!tD'!yc%OQ2e!t60Uf!{[$4fD!#3'6!#bQ$fA!t#+PQ1!#87&!t#+!#C1+!~j&Q!tL$5!s+$!~W:!sc+!#B'+!~Q26!zu,7!~QP!#B?+!w@/3LQ3MO!~0>!}/$R!w0%3R!wW2!sX'3!#Ga$Q3F!~04H!~0;!#O`'f!t^$!~&8E!~&@D!t8%!~#-I!~#&S!~#=F!~#E!#;m4e!~<7J!~>QOKO!#d1+!#4/-3S!~;=F!~;KFO3S3T!~;3TO!~;&3AO2!s$SQ!~0%f!xA$!~J+Q1@fKO1O2S3U!~,&K!~,&S3V!yl'UQ3V!yl3G!s^%!~<&!s[$!xm$GO2S3WO!~F;!s[,!s2$!~F7J!{A%J!tT&XO2S3Y!sH0I!sH%I!sH&ZO2S3[!tm/!tT%\Q3<!tU0U!#O{$4fF!~e7CO2Q2hO2S3]!ul$P!sx0!#O0+!~^&^!sK$AQ1!#D<&!~j5!sc+!#NI+!~^28!{T,9!~^G!#?11gO2S3_Q16fg!#=cC5O3S3`!wC%3`Q!wj1!sX+q!sX3a!u1$Q3a!~j4J!~j;6!~j+HO!~j;G!~j@!#5&%!~j-K!~j&b!~j=H!~jWg!~j7LfK!~nO!~j0!u@2E!u@13b!~|=H!~|KHO3S3c!~|3cO!~|'@O2!s$SQ!~]+L!~]&Q!#Z|/GfM!~L-M!~L+IO2S3dO!{w$e!y`-!~O,!s^,!s2$!#ZS&3!#Yb,2cfL!|/%L!#<q'g!sE0!$;U$f!$;T$S3!}[$!#Y~-5!tW%jQ!~j%!#=P-U!#>v$4fH!#ZA&3!#Nz$!tO$!~I%!sl+!#>H+!~C&m!sK$@Q!#>N'!~O5!#Z3%!{<$:!zo,;!#X%C3!#>n,!w0,!#H}-7O3S3o!}7&o!~@D!sU$!$6/%3pQ!w^'!#39'!~C8!s[$!$6+%3r!~C4L!~C;8O3S3s!xu&JO2S3t!#Wh,3!#RH$!sl'I!~L@H!tv%v!~O0M!~O&w!~O=J!#Wh-!#ZF$!#I?GNfM!~AOOKS3y!~>;!#Aw%!~>+w!~>=!t}$S3z!~AGJO3S3{!~A3{!~A'1!|#'B!zo%B!|F+|!s,%}O2!s$K!y11@!}g'6!s2&!#E7,!~@%!}p%!}W%!};%!|~%!|e5!|LM!{q7fiO2S3~Q16fi!{a-!{5%!yv%!xc=!#874iQ3yO5O4Q!wG+!vCOO2O2Q!#589N!#58,N!#@a8!#{\$f!#{[$S40O2S41Q!ve+!ui+JO2S42Q3X!w]0U!#A#$4fI!#@E,!#iE1DO2Q3?O2S4!~J0!y7-!#?`'!#@g$!w]<!#X2$!}m$;!}E,<!#@+G!#A+/!#4z08O3S4!#WO$Q44!#4zC!sU$!t@$4Q45Q3tO!#@<53s!sv%3s!#4f3M!#4f:9O3S46!#4f%KO2S47!#@19J!#4c?IO2O2S48!#4c/N!#4c$49!#4c<K!#VyVO!#4bPO!#tU+!#6T-49!#4K<K!#?cJKO3S4:!#4H14:O!#?c&]O2!s$O!#KP,GfOO1O2S4;!s8$!s5$Q47O2S4<!y?1@!sP%!#4S%OO!#V~14;Q4!#Io0!}c,O!}c-O!}c9N!|A%N!}c&=O2S4>!s~$!#~H/!yS%?Q3h!t90U!#L-$4fJ!}c-!#c`%!#A&&!#s\'!#?L$4!}A$3!#fm$!}S:!#Vm$!zW%<!z/,=!}MG!#KY$!u-+kO2S4AQ16fk!}=D!|<$!$;i%4B!wT$O!}=44!#cX$Q46!}=4N!}=;:!#JB'LO2S4C!}::K!}:@J!t;%!}7-O!}7&D!}7=L!#JEVk!}L7P!}NQ!#JE/!#3?-4D!}N=L!}NKLO3S4E!}N3EO!}N&43O2!s$SQ!}@+PO1Q4C!#J3/!|a,Q!|a-Q!|a+S4F!y;,2cfP!|d%P!#@8&4G!sE0!$5y$f!$5x$S4HO2S4I!zu0MO2S4JQ!#<'$K!sA-U!#J\$4fL!#IX&4LQ13Q!#Ui$!#aV'3OQ!#~-$!}'&MQ13Q!#;t$!#@=%!}74!#U:$!zH%>!y{,!$FZCS4NQ!#<?'1!#;U7;O3S4!$8f%4O!}>D!sU$!$ba%4P!|H&!v0$Q!uD%R!sb'!se+q!se3S!t<&S!}\4P!}\;<O3S4T!t=&NO2S4U!#I[,4!#[g$!#<a,!}b>L!tv%W!}e0Q!}e&X!}e=N!#I[,4!#[M$!#;yGRfQ!}WOOKS4!#{2;KO!#3n/4X!}f=!t}$S4[!}iGNO3S4\!}i3\!}i'2!#N~$4!#<@K!xn1@!}O'6!s2&!#;k0!sL&G!}u-!s2$Q!yh%Q13Q!}x%!}_%!}C%!}-%!|m5!|[M!|$7fmO2S4^Q16fm!{p-!{:%!y{%!xh=!#7R4mQ4ZO5O4Q!wL+4!#?{R!#4j1Q!#4K$Q!#4K%_O2S4`Q!v:+!u>+!|0$aQ4=!w+0U!#Iu$4fM!#>P-!uG$!#o%$!sf+!$3y+!#H{'!#>r$!vx;!s`+!#{-+!#b?1?!|{,@!#>jG!#{H/!#4b0!~l$b!yi%4b!#4bC!sU$c!yr%4cQ4UO!#>z6!$EF%4T!#4D3Q!#4D:=O3S4d!#4D%OO2S4e!#>}9N!#4A?MO!|n$f!#4A/R!#4A%g!#4A<O!#I9V!#4@Q!#I9,!#62-4g!#4%<O!#>iJOO3S4h!#3~2hO!#I9&=O2!s$M!#I7&!#>N+S!#I<$i!s=$!s5$Q1!|$$j!yB1@!sP%!#4O%S!#4O;S!#4O,SO1Q4e!sL-4iQ4j!sZ/2cfR!{s%R!}e&kO2S4l!sS$`!t&/!yQ%mQ4H!tB0U!#Iw$4fN!}e/!#X7$!#m{&3\Q!$-:$!#?2%!#We$!$2P,!}g6!#a],@!z,,A!#S^G!#z%0oO2S4oQ16f!#aJD!|:$!#aJ%4p!vZ1!sX+4d!wM%4d!};4!$I|:f>!#I7'PO!#lS:!$H_?f!#N8%!}2-S!}2&q!}2=P!#I4Vo!}G7T!}IQ!#I40!#3:,4q!}I=P!}IKPO3S4r!}I3rO!}I'NO2!s$SQ!}8+T!}8&!#I4+2cf!#6v$fT!#H^'s!y%,2cf!#D[$fS!|R&!w]$!$9t0QO2S4vQ!#;T$w!sA-U!#Ib$4fP!#H^'xQ1!#SE&!#k~'3jQ!#wj$!|R&yQ!#;W'!$7o-!|^/!#S/$!yr%B!yM,C!#H^DzQ!#;z3!#:z0?O3S4{!{m&{!|eD!sU$|!|e&|!{o&!v0$}!uD%~!sb'!se+q!se25!$u0$Q50!}'4T!}';@O3S5!#q2&RO2S5!}1-S5!t=%!#<-,!}4>!}l$S54!}70U!}7%55!}7=R!#H^,56!t?$!#;FGVfU!}%OOKS57!#H^:OO!#3@/55!}8=!t}$S58!};GRO3S59!};259!};+!{3%5:O!}4F!yS3@fU!#;3,U!#;3;U!#;3,UO1Q!yf%!sL-!#<V+!sQ,!s2$!#]a,!~&%!}f%!}Q%!}85!|~M!|K7fqO2S5;Q16fq!#I%-!{]$!zF%!y3=!#7G4qQ57O5O4Q!wo+!w+K!s$'!uj's!tt0!|1$<Q4k!va0U!#IG$4fQ!#=x,!#`q$!#kV'42Q!$,Z$!#jU+!#L^$!vO:13Q!$E<'!#HQ1C!|n,D!#HQG|Q!y'0k!~_3!$9A$Q5=!#4UC!sU$>!y<%5>Q52!sU/!sX'5!zV&51!#473U!#47:AO3S5?!#47%SO2S5@!#>B9R!#44?!#Wd$5A!#44/V!#44%B!#44<S!#HQVW!#43P!#HQ,!#5}-5B!#3t<S!#>-JSO3S5C!#3q2CO!#3q&iO2!s$K!#HO%2cfVO2S5DQ16fV!#=M$5E!y11@fW!#43,W!#43;W!#43,WO1Q5@O!#43:!sQ,!s2$!#jn05DQ5EO2S5!#SU0!$kS$fU!ts&GO2S5H!tR/!yh%IQ4t!tD0U!#IP$4fR!}n/!#W?$!#ka&4?Q!$+W$!#?<$5JQ1!#Ss'!}w:!#Wc$!zl%D!zD,E!}bH!$+n0sO2S5KQ16fs!}RD!|Q$!#c@$Q5L!w&2!}R+!%&b%5?!}R4V!}R;B!#Hh'TO!#Hh:S!}L@R!t8%!}I-W!}I&M!}I=T!#HhVs!}^7X!}`Q!#Hh/!#3Q-5M!}`=T!}`KTO3S5N!}`3NO!}`'gO2!s$SQ!}[%W!{f&O!#Hf/WO2Q5OO2S5!#<_0UO2S5QQ!|<%R!sA-U!#IA$4fT!#H=&5SQ1!#RK&!#jc'4JQ!$#h$!|#&TQ1!$'L1!|34!#R5$!yG%F!xz,G!#H=C5UQ!#;_-1!#:f4CO3S5V!{B&V!|:D!sU$!%KX%5!#X]$;!v0%X!uD%!$Cf'!se+q!se3Z!t<&Z!|X4X!|X;DO3S5[!t=&VO2S5\!#H=-!~Z%!#;r,!|a>!}A$S5^!|d0Y!|d&_!|d=V!#H=-!#We$!#;2GZfY!|VOOKS5a!#H=:SO!~m05_!|e=!t}$S5b!|hGVO3S5!$?m25!$?m'4>!vQ%dO!|aG!xj0@fY!#;-,Y!#;-;Y!#;-,YO1Q!yd%!sL-!#;-+!sQ,!s2$!#~v6X!t@$fX!#SX&5eQ13Q!}}%!}h%!}O5!}=M!|b7fuO2S5fQ16fu!|R-!{t%!z]%!yJ=!#734uQ5a!#HT$!x-'!wCI!s$,Q!#4c1!|B$gQ5E!vt0U!#>@$4fU!#=^-!#`0$!#jo&4aQ!$&b$!#Gs'!$5G-!vI5!tA+!$[++!#HU1G!}-,H!#_[G!$gn/!#4m0!~w$h!yx%5h!#4mC!sU$i!yV%5iQ5\!sU/!sX'5[!sv&[!#4O3Y!#4O:EO3S5j!#4O%WO2S5k!#>/9V!#4L?UO!zo$l!#4L/Z!#4L%m!#4L<W!#HUV[!#4KP!#HU-!#6=,5m!#44<W!#=sJWO3S5n!#412nO!#41&IO2!s$I!#HS+YO2S5oQ16fY!#=v%!$`Y/Q1@f[!#4K,[!#4K;[!#4K,[O1Q5kO!#4K:!sQ,!s2$!#4K6!#;D$fZ!tb&qO2S5!$|a&5oQ5pO2S5!#SC0!yf$tQ5O!tD0UfV!t:$fV!}s/!#Vi$!#j}&4mQ!$'R$!#?R%!sD%!$5Z,!}|5!#W5$!zj%H!zB,I!#HSG!$fA0wO2S5vQ16fw!}PD!|O$!$}K%5w!w&2!}P+j!wu%5j!}P4Z!}P;F!#HS'XO!#HS:W!}J@V!t8%!}G-[!}G&x!}G=X!#HSVw!}\7\!}^Q!#HS0!#3O,5x!}^=X!}^KXO3S5y!}^3yO!}^'GO2!s$S!{\$q!$WL-!}q%z!{r&{!xq-U!#=r$4fX!#H1'|Q13Q!#Ql$!#j6'4!z3$Q!{]+}Q1!$%u1!{i4!#QV$!x}%J!xX,K!#H1D~Q!#;B3!#:B0GO3S6!#h2%60!{pD!sU$!#3M%6!#h1&YO2S6!vM$S6!{z+!se+q!se3!$Hm%64!|64\!|6;HO3S65!t=&ZO2S66!#H1,67Q!|?/Y!|?@!#J%$6!$Gx0]!|B%6!$Gx=Z!#H1,6:Q1!#:fJ^f]!|4OOKS6;!#H1:!$d{%!u/'6!$H8=!t}$S6<!|FGZO3S6=!|F26=!|F+l!vQ%>O!|=E!xh0@f]!#:b,]!#:b;]!#:b,]O1Q6!sr3!#:b+!sQ,!s2$!#:b6\!t@$f\!#:b$6?O2S6!%&n0!#Ay$f[!sH&AO2S6BQ13Q!~,%!}l5!}ZM!}#7fyO2S6CQ16f!%6z+3Q!|9%!zz%!yg=!#7-4yQ6;O5O4Q!xK+!w`G!s$/Q!#4e1Y!vq$fY!#=A,!#_r$!#jF'5<Q!$%a$!#H6+!$4H,!v15!uq+!$eH+!#H61K!}3,L!#=TG!$qR,!#4r2!~|$!%,F%6!%,FD!sU$!%,F%6EQ66!sU/!sX'65!sv&5!#4T3]!#4T:IO3S6!%,F&[O2S6!%,F:Z!#4Q?!#93$6!%,F0^!#4Q%!%,F=[!#H6V_!#4PP!#H6,!#6B-6I!#49<!%JQJf[O3S6J!#462JO!#46&uO!{CF!%,9-!wJ$KQ6!$9d1@f_!#4F,_!#4F;_!#4F,_O1Q6!%,/<!sQ,!s2$!#4F6^!t@$f^!#UO&6L!sE0!&#q$f]!#4C%MO2S6!$=N&!u:$!tH0U!#Hy$4fZ!}k/!#VC$!#jC&5IQ!$&z$!#?O$6OQ1!#SG'!}t:!#Vg$!zb%L!z:,M!}XH!$p90{O2S6PQ16f!$%^D!|G$!%^^%6Q!w-2!}H+!%+^%6!%+^4^!}H;J!#H-'\O!#H-:[!}B@Z!t8%!}?-_!}?&R!}?=\!#H-V{!}T7`!}VQ!#H-/!#3G-6R!}V=\!}VK\O3S6S!}V3SO!}V'sO2!s$S!{A$?!#H-,U!#=V$4f\!#Gk&6!zR$!#Q+$!#\#'5QQ!#rz$!{B&UQ1!$$_1!{N4!#Pn$!xb%N!x=,O!#GkC6!$J:$!%_G<fKO3S6!%_-%6!%_-C!sU%!%_,%6X!z_&]O2S6!uh&ZQ!{b2!{;0!se$!#[M%6!#[M4`!{s;LO3S6\!t=&^O2S6]!#Gk-!wI%!#;',!{|>!|\$S6_!|#0a!|#&`!|#=^!#Gk-!%Y5$!#:CGbfa!{qOOKS6b!#Gk:[O!~006`!|$=!t}$S6c!|'G^O3S6d!|'3d!|''5!#8C%eO!{xC!xf0@fa!#:I,a!#:I;a!#:I,aO1Q6YO!#:I:!sQ,!s2$!#:I6`!t@$f`!#:&%fO2S6!%%a0_O2S6hQ16f_!sK&iO2S6!$HJ/!{9%kQ6!%>&%!~#5!}mM!}:7f}O2S6lQ16f}!#G~-!|L$!{5%!yz=!#6~4}Q6b!#G~$!x^'!wsE!s$1!uX'r!s+$!$wm&5gQ!$&J$!#G$'!#Jy%!um:!uU+!$cR+!#Gb1O!}&,P!#=0F!#=r$1!#4i7!~s$m!yx%6m!#4iC!sU$n!yV%6nQ6]O!#=@6!#NA$Q6\!#4K3a!#4K:MO3S6o!#4K%!yt$p!#=F9^!#4H?!t_$S6q!#4H/b!#4H%r!#4H<_!#GbVc!#4GP!#Gb-!#69,6r!#40<_!#=2J_O3S6s!#4,2sO!#4,&PO!{#G!#G`%U!#8m$tQ14f^Q1YO2S6!%cI1@fc!#4G,c!#4G;c!#4G,cO1Q6pO!#4G:!sQ,!s2$!#4G6!$[]$fb!#3z%vO2S6w!sH0aO2S6xQ16fa!sK&yO2S6z!tf/!yv%{Q6i!t,+6tQ6u!s4%!#Ua%!#RY'tQ!$&d$!#?P%!#Us$FQ!}~>!#V,$!zl%P!zD,Q!}bH!$nM/p+01@O2S6}Q16!s3$!}XD!|W$~!vg%6~!w62!}X+!%7U%6o!}X4b!}X;N!#Gr'`O!#Gr:_!}R@!#4u%!}O-c!}O%70!}O=`!#GrU!vH%!}g6d!}iQ!#Gu0!#3Z,70!}i=`!}iK`O3S71!}i27!{j$!}i$!#9tQO2O2Q!}j%_!}j$Q2^Q!#PQ$6!%aH&5zQ!#sy$!{3%7!#:,$!$#h-!{?4!#PE$!xM%R!x$,S!#G]C7!{6%!#:r/!#9r0OO3S7!#g4%7!%0{D!sU$!tC$4Q7!#g3&aO2S76!uD%7Q!{M2!z~0!se$!%sU$Q78!{^4d!{^;PO3S79!t=&bO2S7:!#G],7;Q!{g/a!{g@!%qc$7<!{j0e!{j&=!{j=b!#G],7!#=c$!#:>Gffe!{YOOKS7?!#G]:_O!}s07=!{h=!t}$S7@!{kGbO3S7A!{k3A!{k+r!vQ%BO!{^A!xd0@fe!#::,e!#::;e!#::,eO1Q76O!#:::!sQ,!s2$!#::6!$cd$fd!#Z~&7C!sE0c!sE%c!#:4$7DO2S7!$G_/!{1%FQ6y!tR0U!#H\$4f`!#[0,!~5/!}{M!}H7p+01BO2S7G!#9X%B!}>-!|`%!{I%!z6=!#6}7BQ7?O5O4Q!xu+!x2C!s$3!u['!#l&,15!$$0,!#Gu+!#Jp$!uw:!s`+!$bi+!#Gu1S!}B,T!#=9G!%&O=PO3S7!$2{$Q7H!#5%C!sU$!%Am$Q7IQ7!&IR77!&Pr%79!#4c3e!#4c:QO3S7J!#4c%cO2S7K!#=I9b!#4`?aO!{1$L!#4`/f!#4`%!$Hu=c!#GuVg!#4_P!#Gu,!#6Q-7!$H^=c!#=2JcO3S7!$H^27!$H^'6!{2FQ2^Q6hQ6!#dE/Q1@fg!#4K,g!#4K;g!#4K,gO1Q7KO!#4K:!sQ,!s2$!#4K6fO2S7OQ!%e1$FO2S7PO2S7Q!sK0!&fN$fe!sH&RO2S7!&pT&37Q7D!tN0U!#H\$4fb!#4G-jQ!#4M'13Q6KQ!#vg$!#?V%!#R~-!}l:!#Uj$!zZ%T!z2,!&@mG!$mR0p+01DO2S7U!#51%!#ryD!|E$!$4$$Q7V!w:2!}F+!%fy$Q7J!}F4f!}F;R!#Gc'dO!#Gc:c!}@@b!t8%!}=-g!}=&W!}==d!#GcYD!}U7h!}WQ!#Gc/!#3H-7W!}W=d!}WKdO3S7X!}W3XO!}W'!%b<V6hQ6f!}m$!#]^&6kQ!#qJ$!z~&YQ!#:0'!#P5%!{24!#P/$!x@%V!ws,W!#GVDZQ!#:S3!#9S0SO3S7!#fw%7[!{3D!sU$!#jl$Q7!#fv&eO2S7!#Xs$7^Q!{@2!zq0!se$_!t<&_!{Q4h!{Q;TO3S7`!t=&fO2S7a!#GV-!&@U$!#:_,!{Z>!%9Q$7c!{]0i!{]&d!{]=f!#GV-!#_n$!#9wGjfi!{LOOKS7f!#GV:cO!}f07d!{[=!t}$S7g!{^GfO3S7!%/|27!%/|'6!%@O$7!$fX?!xb1@fi!#:/,i!#:/;i!#:/,iO1Q7]O!#:/:!sQ,!s2$!#:/6!$LE$fh!#GT'!&E$0g!sE%g!#:%%kO2S7!#BU&3LQ7R!tH0U!#HK$4fd!#:%-zQ!#:/'!}oM!}<7p+0!tU%m!#9?%F!#GJ-!|T$!{=%!z&=!#6d7FQ7f!#GJ$!xi'7!$kXMO2O2Q!#k81!$#J+!#Fb'!#Gl-!uq5!s`+!$VU+!#GD1W!}0,X!#<rF!$kL-!#4o2!~y$!&|O%7n!#4oC!sU$o!y`%7oQ7a!sU/!#<|'!#nk$Q7`!#4Q3i!#4Q:UO3S7p!#4Q%gO2S7q!#=&9f!#4N?eO!zy$r!#4N/j!#4N%s!#4N<g!#GDVk!#4MP!#GD-!#6?,7s!#46<g!#<kJgO3S7t!#432tO!#43&jO!zvC2^Q6xQ6y!xk1@fk!#49,k!#49;k!#49,kO1Q7qO!#49:!sQ,!s2$!#496!$N6$fj!#3r%uO2S7v!sH0iO2S7wQ!%lR$!sK$xO2S7!u4'3_Q7!$~:2f!tD$ff!#4?,!#UE$!#hY'6{Q!#v=$!#?B%!#4]$LQ!}j>7!}N-X!z0,Y!}NH!$^r/p+01HO2S7{!#5%%!#QbD!|C$!%3S%7|!w:2!}D+p!x,%7p!}D4j!}D;V!#GB'hO!#GB:g!}>@f!t8%!};-k!};&}!};=h!#GBYH!}S7l!}UQ!#GB0!#3F,7}!}U=h!}UKhO3S7~!}U3~O!}U'!$sSV6xQ6v!$0v%7FQ!#pn$!zx%8!t]$!#~_$!#Of%!{+47!$8g,Z!wm,[!#G<C81Q!#:K3!#9K0WO3S8!xn$6Q82!{,D!sU$3!{,%8!z7'iO2S84!uD%5Q!{:2!zk0!se$!%gp%8!%gp4l!{K;XO3S87!t=&jO2S88!#G<,89Q!{T/i!{T@!|4$S8:!{W0m!{W%8;!{W=j!#G<,8!%nj$!#9oGnfm!{FOOKS8=!#G<:!z9$!u/,8;!{U=!t}$S8>!{XGjO3S8?!{X28?!{X+w!vQ%!#O{=!x`1@fm!#:#,m!#:#;m!#:#,mO1Q!yZ%!sL-!#:#+!sQ,!s2$!#:#6lO2S8AQ16fl!#9]$8BO2S8!#gn0k!te$fk!sH&DO2S8!#gn&3~Q7x!tN0U!#H7$4fh!#:#-SQ!#:,'!}sM!}@7p+01JO2S8F!#9=%!#Xa+3Q!|X%!{A%!z-=!#6b7JQ8=O5O4Q!xm+8!#U#Q!uO'z!uU?!u='!$UJ,!#F|1[!|p,\!#<TG!&gG/!#4W0!~a$!&[W$Q8G!#4WC!sU$!'O\%8HQ88!sU/!sX'8!';[%87!#493m!#49:YO3S8I!#49%kO2S8J!#<d9j!#46?iO!|c$K!#46/n!#46%L!#46<k!#F|Vo!#45P!#F|,!#6#-8L!#3v<k!#<MJkO3S8M!#3s2MO!#3s%7EO!zXA2^Q!&d>'^O2S8!zJ0Q1@fo!#4',o!#4';o!#4',oO1Q8JO!#4':!sQ,!s2$!#4'6!#NU$fn!#T?&8O!sE0!$81$fm!#3}%PO2S8!#gd&4AQ8!#gB2j!t>$fj!#3}-lQ!#4''!#gx$8NO2S8RQ13Q!$1=$!}e;!#Tn$!zS%\!z',]!}IG6!&cU,!#4`$LO2S8S!#4`%L!}?D!|>$!%4l$Q8T!w,2!}?+!&Nl$Q8I!}?4n!}?;Z!#Fw'lO!#Fw:k!}9@j!t8%!}6-o!}6&U!}6=l!#FwYL!}N7p!}PQ!#Fw/!#3A-8U!}P=l!}PKlO3S8V!}P3VO!}P'CO2!s$S!}a&d!}a&WQ2^Q!#}p$!#O5%!zv4!#O/$!x+%^!w_,_!#FiDXQ!#:83!#980[O3S8!'/3%8Y!zwD!sU$!$[-$Q8Z!z%&mO2S8[O!~A$\Q!{+2!z]0!se$!']8%8]!{=4p!{=;\O3S8!%%z$;fnO2S8_!#Fi-!$#e$!#:D,!{F>!$mP$8a!{I0q!{I&!&S'=n!#Fi-cQ1!#9\Jrfq!{8OOKS8d!#Fi:!$}{%!{G+!&Rr=!t}$S8e!{JGnO3S8f!{J3f!{J+!%Qb$8!#OJ;!x^1@fq!#9b,q!#9b;q!#9b,qO1Q!yX%!sL-!#9b+!sQ,!s2$!#9b6!#U{$fp!#9C%hO2S8i!sH0oO2S8jQ!%mS$!sK$kO2S8!#g%&4^Q8P!tN0Ufl!tD$fl!#9h-yQ!#9n'!#g_$!#z}$!#Qn%m!sD$!~'F!}P7p+01NO2S8n!#9?%N!#Fy-!|h$!{Q%!z>=!#6d7NQ8d!#Fy$!x}'8!#T^Q!uI'!uO:!u7'!$TT,!#Fs1_!|z,`!#<PG!$hX,!#4a2!~k$!$D\%8!%rgD!sU$!%rg%8pQ8_O!#<Z6!#i]$Q8^!#4C3q!#4C:]O3S8!$B`$;!yt%r!#<`9n!#4@?mO!yQ$s!#4@/r!#4@%t!#4@<o!#FsVs!#4?P!#Fs-!#61,8t!#4$<o!#<IJoO3S8u!#3}2uO!#3}&!&w/?Q2^Q7OQ7!%o@1@fs!#4',s!#4';s!#4',sO1Q8rO!#4':!sQ,!s2$!#4'6rO2S8vQ16fr!#3a%wO2S8x!sK0q!te$fq!sH&yO2S8!|L'4oQ8!#fm2!$Wy$fn!#4',!#TD$!#gK-!#u#$!#4'%{!sD$QQ!#G9'!}f5!#Qy$!zT%`!z+,a!}JH!#rw/p+01PO2S8|!#4[%P!}@D!|?$}!vk%8}!w:2!}@+!vF%Q8q!}@4r!}@;^!#Ft'pO!#Ft:o!}:@n!t8%!}7-s!}7&!'7o=p!#FtYP!}O7t!}QQ!#Ft0!#3B,8!'8^=p!}QKpO3S90!}Q29!vq$!}Q$!#qDC!s$5!}d$k!}m$!#Ns$!zf4!#Nt$!wt%b!wO,c!#FdC91Q!#:%3!#9%0_O3S9!xP$6Q9!#fOD!sU$!#fO%9!yq'qO2S9!#fO$9!#fO@!se$!#fO%9!#fO4t!{,;`O3S9!#fO&rO2S9!#fO-9!#fO0q!{6@!{n$S9!#fO0u!{9%9!#fO=r!#Fd,9!#fOMvfu!{$OOKS9!#fO;oO!}B09!#fO=!t}$S9!#fOGrO3S9!#fO29!#fO'7v!vQ%!#aK9!x\1@fu!#9],u!#9];u!#9],uO1Q9!#fK<!sQ,!s2$!#9]6t!t@$ft!#YF&9A!sE0!&`b$fs!#9W$9BO2S9!#fg&5;Q8!$O'2!#AJ$fp!#9W-!}K$!#f{-!#z?$!#9W$9DQ13Q!$/}$!}{A!}H7p+01RO2S9E!#9#%R!}>-!|`%!{I%9!#fWPRQ9!#fW$!xu+9!#fWR!uC&!uI4!u1'fdO2Q8W!v^&!}5$c!|e,d!#<'G!&2G-!#4L1!~V$!%+y%9F!#4LC!sU$G!yC%9GQ9!#fD79!#fD%9!#fD4u!#4-:aO3S9!%'$$;fsO2S9I!#<;9r!#4'?qO!yD$J!#4'/v!#4'%K!#4'<s!#FOVw!#4&P!#FO,!#5t-9K!#3k<s!#;|JsO3S9L!#3h2LO!#3h%8!#fD=Q2^Q7wQ7x!xe1@fw!#3n,w!#3n;w!#3n,wO1Q9IO!#3n:!sQ,!s2$!#3n6!'Ti$fv!#3n'M!sE0u!sE%u!#3n%NO2S9!#fX&5KQ9B!tH0Ufr!t>$fr!#3n-!|y$!#fl-!#t-$!#3n%PQ13Q!$/W$!#Sv%!#3z38!&DD,d!y|,!+6oG!$]{0p+01TO2S9Q!#4F%T!}8D!|7$!'=c%9R!w42!}8+!$Yj%9H!}84v!}8;b!#FG'tO!#FG:s!}2@!#Gz%!}/-w!}/&!'=c=t!#FGYT!}G7x!}IQ!#FG/!#3:-9!'=f=t!}IKtO3S9!'=f29!'=f'8!#f=V7wQ7u!}g$!z`4!#NA$!wn%f!wI,g!#FADUQ!#9l3!#8s0cO3S9!%y/%9!%y/D!sU$!%y/%9!%y/&uO2S9!%V+$9!%y/@!se$!%y/%9!%y/4x!{#;dO3S9!%y/&vO2S9!%y/-9!%y/0u!{0@!{h$S9!%y/0y!{3&!%y/=v!#FA-!%y/Mzfy!zzOOKS9!%y/;sO!}<09!%y/=!t}$S9!%y/GvO3S9!%y/29!%y/'8O!vQ%!%tj7!xZ1@fy!#9O,y!#9O;y!#9O,yO1Q9!%xw<!sQ,!s2$!#9O6x!t@$fx!#9O'e!sE0w!sE%w!#9O%fO2S9!%7J&5fQ9N!tH0U!#G6$4ft!#9O-!#e3$!#fS,!#yX$!#9O%h!sD$!#F#$!#YB$!}y:!}F7p+01VO2S9i!#8w%!}</!|^%!{G%9!%yqL!sm%9!%yt$!xs+9!%ytR!u=&!uC-!u''!$R4,!#ei1g!|d,h!#;|G!$ep,!#4K2!~U$!%mC%9j!#4KC!sU$k!yD%9kQ9!%xe79!$\E%9!%D>4y!#4,:eO3S9!%kJ$;fwO2S9m!#<49v!#4&?uO!yE$n!#4&/z!#4&%o!#4&<w!#F@V{!#4%P!#F@-!#5s,9o!#3j<w!#;uJwO3S9p!#3g2pO!#3g&!#ei;Q2^Q8AQ8!$%O/Q1@f{!#3m,{!#3m;{!#3m,{O1Q9mO!#3m:!sQ,!s2$!#3m6!'dF$fz!#3N%qO2S9r!sH0yO2S9sQ!%cE$!sK$!xH$!$kr&5vQ9f!tN0U!#G;$4fv!#3s,!#Sd$!#fC-!#sc$!#3s%!}D$!$-r$!#S^%!#4#3!#SX$!zP%h!z$,i!}FH!$xB/p+01XO2S9w!#4K%X!}<D!|;$x!vk%9x!w:2!}<+l!x,%9l!}<4z!}<;f!#FD'xO!#FD:w!}6@v!t8%!}3-{!}3&!+Sd<!t;$!#FDVX!}K7|!}MQ!#FD0!#3>,9!+T7<!u#4!}M<xO3S9z!}M3!{M$!}M$!$`1QO2O2!}d$P!}m$!zZ-!#N8$!wh%j!wC,k!#F>D!#n:$!$Y31!#8q-gO3S9|!yc&|!z[D!sU$!#mB%9!'l1$;!}m%~O2O2S:0!zh3!zA0gO3S:!#4$%:!&TM4|!zy;hO3S:!z8%;fzO2S:3!#F>,:4!{&0y!{&@!{b$S:5!{,0}!{,%:6!{,=z!#F>,:7!{0;!zp5~f}!ztOOKS:8!#F>:wO!}60:6!{'=!t}$S:9!{-GzO3S:!'@Q2:!'@Q'8!vQ&;!zm6!xX0@f}!#9M,}!#9M;}!#9M,}O1Q!yR%!sL-!#9M+!sQ,!s2$!#9M6!z{%f|!#F<&:<!sE0!&iz$f{!#9G$:=O2S:!%Q\&6CQ9!&TA2!#6x$fx!#9G-OQ!#9M'!#f3$!#y#$!#9G$:?Q13Q!$-T$!#Y7%!#9S3!}w%!}D7p+01ZO2S:@!#8o%!#O<+3Q!|\%!{E%!z2=!#6<7ZQ:8O5O4Q!xq+!x-7!s$?!u7'!#E6/!$0J$6fl!#F63k!|\,l!#;nG!$dg,!#4C2!~M$!+W_%:!+W_C!sU%!'Bs%:BQ:3O!#;x5:2!sv&2!#3}3}!#3}:iO3S:C!#3}%{O2S:D!#;~9z!#3z?yO!y?$E!#3z/~!#3z%!+V7<f{!#F6Up+01@!#3|P!#F9,!#5n-:!+VS<!th4!#3b;{O3S:!+V<2:!+V<'9!#[09Q2^Q8jQ8!&~g/Q1@!uT$!#3k+!s5&!#3n8!sR-4!s5,Q:DO!#3t9!sW1!s5'!#3z6~!tO$f~!#3z'H!sE0}!sE%}!#3z%IO2S:!&5o$3Q6PQ:!'5f2z!tA$fz!#3z-gQ!#4$'!#f?$!#sJ$!#3z%KQ13Q!$-H$!#Sb%!#4-3!#S\$!z]%l!z5,m!}SG8!#ea3\O2S:L!#4R%\!}ID!|H$!'85$Q:M!w:2!}I+!+ao%:!+ao3!|'%!}I7j!#FC'|O!#FC:{!}C@z!t8%!}@,!xV$!}C&N!}C=|!#FFY\!}[:A!}`T!#FL/!#3T-:N!}`=|!}`K|O3S:O!}`3OO!}`'!'|RV8jQ8h!~&$!z]$!#N:$!wk%n!zQ,o!#FFC:PQ!#:%3!#9%0kO3S:!'?~$Q:Q!z^D!sU$!#mA%:R!yh&}O2S:SO!|o$T!zk3!zD0!se$!+Y:%:U!z|3!xL$!{#;lO3S:V!t@&~O2S:W!#FI-X!{00}!{0@!'iR$:Y!{33B!{3&Z!{3=~!#FL-[!{6;!zv8C!t1$!{$UOKS:\!#FX:!+;P%!{7+Z!{7=!u1$S:]!{:G~O3S:^!{:3^!{:+!'A$$:_!zw4!xh0@!uh$!#9l0B!#9l>B!#9l0BO1Q!yn%!sR-!#9l/B!#9l0B!#9l7!w9$!tR$!yw&!#9r%`!sK3@!sK+!+C-$S:aO2S:!+U,&6lQ:I!tZ0U!#Gk$4f|!#9x-uQ!#9~'!#fh$!#yT$^O2S:cO2S:d!sG$AQ!#Yj+!#:/3!~P%!}u7p+0!sq%e!tz&^!#Fw-!}5$!{s%!z]=!#6m7^Q:\!#Fw$!y8'!xM5!s$AQ8!&2~0!$Q:+!#Fq1o!#4q+p!#<DG!$dW,!#4n2!~u$f!yx%:f!#4nC!sU$g!yJ%:gQ:!+-;7:!#tF%:V!#4P6B!#4P:mO3S:h!#4P$!ye&S:i!#<Z9~!#4P?!'8K$:j!#4P2C!#4P%k!#4P;!tG&!#F}WDp!#4U[!#G1-!#6V,:k!#4>;!tw7!#4>:!sR%3S:l!#4A2lO!#4A&!$Tq7Q2^Q8vQ8!$3t1@!ud$!#4G0D!#4G>D!#4G0DO1Q:iO!#4G=D!#4G0D!#4G;!#CQ$!xJ&!#4G%m!sK3B!sK+!'}7$S:nO2S:!'{,&6}Q:a!tZ0U!#H8$4f~!#4G,!#Tm$!#g<-!#tL$!#GA%p!sD$MQ!#Tg+!#4P3!#Ta$!{#%p!}{,q!}{H!#f^3`O2S:q!uO&`!}qD!|m$!$0K$Q:r!wF2!}q+!&kS%:h!}q7C!}q;n!#GD&p!#8z$!}k9!zE$!}n@!#Z/%!}k1D!}k&s!}k@A!#GMY`!~':Ep!~0_!#GY0!#46,:s!~0@A!~0NAO3S:!%@22:!%@2'9!%v\V8vQ9BQ2^Q!#OP$!zi%r!zi,s!#GYD!|-$8!$MT=oO3S:!+fN%:!+fND!sU$!&h%%:w!y},BO2S:!#aY%y!{-3!z\0!sh$!+X+%:z!{?7E!{?;pO3S:{!tC,CO2S:|!#G_-}!{H3B!{H?!xR'2S:~!{N3F!{N%;0!{N@C!#Gh,;1!{Q;!{98G!t4$p!{C`OKS;2!#Gt9p!#:1%!}x-;0!{U@!uC$S;!{XKCO3S;4!{X2;4!{X+!%vI$;5!{;2!y/0@!u{$!#:Z0F!#:Z>F!#:Z0FO1Q!z5%!sR-!#:Z/F!#:Z0F!#:Z;!+ti$!s0$!#:Z&;6!sK3D!sK+!+df%;7O2S;8!sN&7GQ:n!tZ0Up!#H~&4!s0$!#:`-JQ!#:f'!#hU$!#{9$!#:`$;!$ME$eQ!#[M+!#:l3!~u%!~B7p+01bO2S;:!t}&!'hg-!}W%!|:%!zs=!#7F7bQ;2O5O4Q!y<+!xN3!s$C!#4z/s!#4z+t!#<eG!$Gi1k!~{2;!+gc$Q;;!#4wC!sU$<!y1%;<Q:|O!#<o6!'XJ%:{!#4V6!+t6;qO3S;=!#4V+DO2S;>!#<u<C!#4SB!+t<$;?!#4S2!+t?%;@!#4S?D!#GhYHp!#4Ug!#Gt-!#6e,;@!#4;?D!#<jMDO3S;!&'[2;!&'[':!&h>5Q2^Q5fQ:c!y81@!un$!#4>0H!#4>>H!#4>0HO1Q;>O!#4>=H!#4>0H!#4>;!%=P$!s0$!#4>'B!sK3F!sK+!,&p$S;CO2S;!$-8$3Q7UQ;7O!#4>3!+r:$!s0$!#4>-bQ!#4D'!#hq$!#v0$!#4>%EQ13Q!$0y$!#Uk%!#4J3!#Ub$!~9%t!~9,u!~9G!#vW'!#4n'dO2S;!%Co&d!~/D!}'$!$Y0%;G!wL2!sX';!'U|%;=!~/7!+ph;r!#Gx-!,JA;p!#8e$!~%AC!tD%!}~1!+pk%;H!}~@E!#G{Yd!~>:Ip!~Ck!#H//!#4U-;H!~C@E!~CNEO3S;I!~C3IO!~C'<O2!s$S!#]e%v!{J$Q2^!zy&v!zy,w!#H0C;!|>$9!#Zs=sO3S;!,n9%;K!{-D!sU$!'R`%;L!z5,!~<$!#c1$;N!{>3!zl0!sh$!+5\%;O!{O7I!{O;tO3S;P!tC,GO2S;Q!#H0,;R!{X3F!{XC!|>$S;S!{[3J!{[&T!{[@G!#H0-U!{^;!{F8K!t4$p!{PlOKS;V!#H<=!+pz1;T!{b@!uO$S;W!{eJGO3S;!&#g2;!&#g':!+[5$;Y!{F0!y90@!v,$!#:z0J!#:z>J!#:z0JO1Q!z?%!sR-!#:z/J!#:z0J!#:z;!%F;$!s0$!#:z'Z!sK3H!sK+!+z;$S;[O2S;!%?'&7mQ;CO!#:z3!&{o$!s0$!#:z-oQ!#;$'!#is$!#}0$!#:z%]!sD$<Q!#\F+!#;-3!#\@$!~L7p+01f!tz+!#f4-!}^%!|A%!zz=!#7Z7fQ;V!#H7$!y7'!xI1!s$E!tz'!,#L1k!~L3!%53%;^!#4HC!sU$_!xP%;_Q;QO!#<P6!&a=$Q;P!#4#6!+oD;uO3S;`!#4#+HO2S;a!#<V<G!#3|B!yl&b!#3|2!+oY%;c!#3|?H!#GYYLp!#3~s!#Ge,!#6B-;c!#3d?H!#<HMHO3S;!&ly2;!&ly':b!yq42^!#rq+!yn6!x;$!,|\%;e!ynD!sU$!%to$Q;fQ;!&CK$;g!yq4!%|i%;`!yq7K!yq;vO3S;!#o0,IO2S;!#o0,S;j!yt3H!ytCG!tq%k!yt3L!yt&l!yt@I!#:r-m!ywPMp!y|wOKS;n!y},!|C-;l!y}@!u@$S;o!z$JIO3S;!$W%2;!$W%':!&Vo$;q!z%-!yL0@!ut$!#:a0L!#:a>L!#:a0LO1!yu&!sR-!#:a/L!#:a0L!#:a;!#CW$!s0$!#:a'r!sK3J!sK+!,&V%;sO2S;!,MT&7{Q;[O!#:a3!#L3$!s0$!#:a,!#\S$!#p5-!#}t'!#:d%u!sG$HQ!#\J+!#:p3!#\D$!#Fe$x!#Fe+y!#N`G!~P0p+01h!uU+!'[4-!}o%!|c%!{D=!#;<7hQ;n!#;<$!yh'!xz/!s$G!#4F?!~h$!#ib%;!#ibD!sU$!#ib%;wQ;!#qZ7;!#qZ%;!#qZ7!+x7;wO3S;x!#4C+JO2S;y!#;6<I!#4@B!#D-%z!#4@2!+x@%;{!#4@?J!#;6YNp!#4By!#;<-!#6d,;{!#4=?J!#;<MJO3S;|!#4:2|O!#4:&o!yo22^Q9sQ9t!yF1@p+01N!#4@0N!#4@>N!#4@0NO1Q;yO!#4@=N!#4@0N!#4@;M!}D+!,rE&S;}!sK3L!sK+!,+D$S;~O2S<!vM%3Q8FQ;sO!#4@3!&[9$!s0$!#4@-DQ!#4F'!#is$!t$%!+um&S<1Q13Q!$3a$!#\L%!#4L3!#\F$!#4@$z!#4@+{!#4@G!&SF3j!uU+!$ngDwO3S<!sH$4Q<2!wL2!~=+!$u,$Q;x!~=7!+uf;x!#[w-KO!#[w=J!~7C!%,V%!~41!+ui%<3!~4@K!#[wYj!~L:!z?%p!~Qx!#\10!#4u,<3!~Q@K!~QNKO3S<!#t`2<!#t`':mO2!s$S!~r$!'^o/!#9i0yO3S<!{0$6Q<!'Mr&S<6!zU=!sX$7!zU&7!y\,LO2S<8!se%9!ze3!z;0!sh$!,hU$Q<:!zv7O!zv;zO3S<;!tC,MO2S<<!#GR,<=!{#3L!{#C!{e$S<>!{&3P!{&&?!{&@M!#GR,<@!{,;!zm8Q!t4$p!zw~OKS<A!#[X=!+vI1<?!{1@!ua$S<B!{4JMO3S<!+;42<!+;4';!&y\$<D!zi+!yG0@p+01P!#:W0P!#:W>P!#:W0PO1Q<8O!#:W=P!#:W0P!#:W;!#c1$!s0$!#:W&<E!sK3N!sK+!,#%%<!s'$!'{`&8SQ;~O!#:W3KO!#:W&K!#:W-\Q!#:]'!#p4$!t$%!+E<&S<!#:E$mQ!#\%+!#:c3!#[{$!#:W$|!#:W+}!#:WF:!':@/p+01l!uU+!$w2+3Q!~G%!}&%!{c=!#7j7lQ<AO5O4Q!yf+!xx,!s$IQ!#4T>zO3S<!&rh%<IQ<<O!#<'5<!#|}%<;!#436!+uv;{O3S<J!#43+NO2S<K!#<1<M!#40B!&\S$<L!#402!+v#%<M!#40?N!#GBYRp!#42~!#42%!#GN,!#6`-<M!#3p?N!#;{MNO3S<!&sa2<!&sa';!yl0Q!,3?+k!x@3OO2S<P!x~$!#nS$!yt1@p+01R!#4?0R!#4?>R!#4?0RO1Q<!&s{;!sW1!s5'!#4?9Q!}C+Q!#4?'Q!sK3P!sK+!,&\$S<RO2S<!%8d&8nQ<FO!#4?3!$cT$!s0$!#4?-tQ!#4E'!#iQ$!t$%!+tb&S<T!sG$!}G$!#U_%!#4K3;!'UG,~!{N0!+tRG!#~7'!#4B'n!uX+!&^:D!xP$!+4/$Q<U!wO2!~n+!&t8%<J!~n7!+tH;|!#Gs-OO!#Gs=N!~hC!#n}%!~e1!+tK%<V!~e@O!#GsYn!~}:!#3&~!#3&-!#H#/!#5Z-<V!#3&?O!#3&MOO3S<W!#3&2WO!#3&&!'/qQO2O2Q!#31$!#3M/!xw$!,dW&!zE8}O3S<!'\Y%<X!yL,PO2S<!|}$S<!'\\@!sh$!%?D%<[!zf7S!zf;~O3S<\!tC,QO!+gn-<]!zl3P!zlC!%I%$<^!zo3T!zo&_!zo@Q!#G`-!%LZLp+0!#4Y$Tp!zd~!zd/OKS<a!#Gl=!#7J%!zv+_!zv@!um$S<b!zyJQO3S<!%MM2<!%MM';Z!wJ%!%HC%!yN1@p+01T!#:Q0T!#:Q>T!#:Q0TO1Q<YO!#:Q=T!#:Q0T!#:Q;!+s`$!s0$!#:Q'e!sK3R!sK+!+}\%<fO2S<!#d`&8|Q<!&tW1p!#Hm&4!s0$!#:Q,!#[y$!#iA-!t$%!+DQ&S<h!sG$BQ!#[p+!#:]3!#[g$!{w+A!{L0B!#:TG!->e-5p+020!u['2!+1U-!~T%!}:%<!%NAO20Q<!%NA$!yj+<!%NAR!#3z4<!'[z%<\!#3i6!+tY:p+!$a1$<i!#3l+RO2S<j!#;Z<Q!#3lB!+tb$<!#tz3!+te%<!#tz@R!#GDYVp!#3n~!#3n5!#GP-!#6P,<!#u7@R!#;LMRO3S<m!#3Q2mO!#3Q&t!y$-!#GN+o!xM6nO2S<oQ14Q<nQ<jO2S<!+Fn2p+01V!#4%0V!#4%>V!#4%0VO1!t#$O!#4%;V!#4%0V!#4%;U!}#'1U!#4%'q!sK3TO2S<r!sN&!,%U$S<sO2S<!#3H&9EQ<!%Mn1p!#HZ&4!s0$!#4+-GQ!#42'!#i,$!t$%!+sa&S<uQ13Q!$2s$!#UE%!#483!#U<$!|7+C!{d0!+s[G:!,dJ/p+0!-tJ$6!s0$!#GZ0<oQ<pO!#G94i!x0%<i!~f7U!~f>A!#G<-SO2S<v!~c=R!~cC!$1B%!~`1!+s9%<w!~`@S!#G?X22!~x:Wp!~}~!~}:!#GK0!#5a,<w!~}@S!~}NSO3S<x!~}3xO!~}'rO2!s$SQ!#3'$!#3J2AO3Q<v!#GN+!~h+!yY2BO3S<!-LV%<y!z?7W!z?>C!z?/UO!#Fj/z!z?3T!z?C!%/X$<{!zB3X!zB&|!zB@U!#Fj-}!zE;!z,8Y!t4$p!z7~!z75OKS<~!#Fp=!+s11<|!zC@!us$S=0!zFJUO3S=!'e^2=1!zF+!$|]$=!yw%1!#9k3X!#9k0X!#9k>X!#9k0!sR$!yH'TO2S=3O!#9x=X!#9x0X!#9x;WO2S=4!#8Q%!+r_%=5O2S=!$eW3!%$[$!s0$!sN&7O2S=!#zb&9QQ<!#{F5!-lc$!s0$!#9{-SQ!#:%'!#hQ$!t$%!+CD&S=9Q13Q!$25$!#[%%!#:/3<!'#P+p!$EK$!{c-F!#9{F!#|o'!#9{'4!u['2!'h4Cp!~e&=:!w1%=:Q!w[,!}}%!|^=!#7}74Q<~O5O4Q!zO+=!#4vC!s$1Q!#3E4U!#3EB!+rh$=;!#3E2!+rk%=<!#3E?V!#FCYZp!#3G~!#3G8!#FF-!#6+,=<!#3&?V!#:GMVO3S=!+R>2=!+R>'<!+[^'!#Y~0!#8m1DO3S=>!#31$=>!#{@&=?!xF0Y!#9V=E!#9V-WO!#9V'S=!'dQ/!#46%Z!#4E0Z!#4E>Z!#4E0Z!#4E-VO2S=AO!#4E=Z!#4E0Z!#4E;YO2S=B!~s&!+i-%=CO2S=D!sQ3XO2S=!&@J&!+uB$S=!s'$!#3d&9iQ=!$ea5U!#4H'!+rU-!#U%$!#hZ-!t$%!+rX&S=!#tq$!~8$!#Tx%!#4T3<!%Ny+p!$?2$!|f-!+rKG;!u^-!#4H$6!#4H'6!#4HF!yZ$!#sl%=IQ!w^0=?Q=@O!#Fh3V!#30B!,^/%!#3,0!+qL%=J!#3,?W!#FhY6!#3E9[p!#3J~!#3J8!#Fh/!#6--=J!#3G?W!#3GMWO3S=!-Wl2=!-Wl'<!'#XA!s$7Q!#3?1Z!#3?=FO3S=!$d$,!|k$M!#3E&Q2^!sp0X!yGCWO!|@$N!yJ3\!yJ&O!yJ@Y!#Ep,=P!yM;!y58]!t4$p!y?~!y?5OKS=Q!#Ep=!+pN1=O!yK@!us$S=R!yNJYO3S=!+MG2=!+MG'<!&s2$=TO!#En6\!#8O0\!#8O>\!#8O0\O1Q=!$bx?\!#8B0\!#8B;[O2S=!$+~&!+d`%=VO2S=W!sQ3ZO2S=X!sQ&!+y9%=YO2S=!#ad&9wQ=!#y:5!&<h$!s0$!#8B-tQ!#8H'!#fK$!t$%!+AF&S=[!sG$EQ!#F3'!#8N4<!#y:+p!$C4$!{W-J!#8BG\!t}-5p+0!/Kh$6!s0$!#8BF!}t$!'fE%=\!w^2!s['=!$E^$Q=L!#Ql6[!~{>G!#?<-!v[$!#Y&-!}X=!#8#78Q=Q!#Fj$!{I'=TO2!s$OQ!~rR^p!~w~!~w:!#EH,!#5\4!+ri$!~d@Z!#91MZO3S=!/-o2=!/-o'<!%K_%!#dn,!xN2HO3S=^O2S=_!y7$!$he$S=!+6V1@p+01^!#390^!#39>^!#390^!#Db-!~$$!$[]?^!#3F0^!#3F;]O2S=b!}q&!+cc%=cO2S=d!sQ3\!|f'1!+qr%=eO2S=!,:&&:@Q=YO!#3C3!+n{$!s0$!#3C,!#R_$!#eb-!t$%!+o%&S=!#E$$QQ!#E-'!#3O4=!$[c+p!$;x$!y>-!+ntG;!$R|/p+02:!u['2:!#3CF!xl$!'Iy$Q=hQ!w[13Q=_Q=`O!#330]!#33=IO3S=!#pz,!/:E;!xt$!#?/B!w4&!|N1!+nf%=j!#?+?[!#EPY:!#3M9_p!#3R~!#3R8!#EP/!v<5X!v<1=j!#3Z?[!#3ZM[O3S=k!#3Z2kO!#3Z&!%M1V!#3d%i!$,f+!#7hJap+01`p!wK~!wK5OKS=l!wB>!+k|3p!%VC$!zX$m!wO@]!#Ci$n!#Fa&o!wUD]O3S=!$l32=!$l3'<!&f`$=!-j2/!#7H%`!#7W0`!#7W>`!#7W0`!#7W-\O2S=!'&t;!sd1!s5'!#7W9!'~p$!s0$!tZ4!sH%^O2S=s!sK&!+t}$S=!vx$!$\m&:LQ=!-zy1p!{J%!#7Q%[!#7Q-GQ!#7W'!#c8$!t$%!+=?&S=vQ13Q!$++$<!#7]9=!#uQ0M!xg0N!#7QF!#vz'!#7Q'<!v$'2<!#7QFJO3S=!$j<%=wQ=!''77!#772!s[$!$_9%=!$_97_!#7u=K!#D&-]O!#7r=\!#7rB!+j41=m!#7e?]!#7eY<Q=l!#E6$!|n&Q=!$o6R!}GF^O3S=!,=^2=!,=^'=!$TT$2^!slA_O3S=zO3S={!so1!&Dy'=6O2S=!,pV1!~#$b!~61b!~6?b!~61b!~6/!|y$!,wB;!sd1!s5'!~6:a!{4'1a!~6:`O2S=~!sK&!+lj%>0O2S>!+k=&:eQ=!&=01!x|&!~6&]!~6/ZQ!~<+!#`~$!t$%!+j$$S>2O2S>!}1%qQ!#C3'!~E5!#OM$!{0+O!~90!+ivG<!-A6/p+0!/op%!s0$!~9GLO3S>4!w-%>4Q!wX1!~9;!s[$!$cp%>5!~97a!~9>M!~9/_O!~9>^!~9C!+1^%!#;S0!+j1%>6!~F@_!~FZ>!#>j9!y~$bp!#>t~!#>t3!#C,A\!v<1>6!#>\?!v/2={Q=|O2!s$QQ!#3W1!#4'6`O3O!#3l&G!#4[%!sV?aO3S>7!sY&S>8Q!#kY-!#4E'd!#4E0d!#4E>d!#4E0d!#4E-`O2S>9O!#4E=d!#4E0d!#4E;!+Xe$!s0$!#4E9b!sH+!+le%>:!sK+:qQ>0O!#4?3!%<B$!s0$!#4?-fQ!#4E'!#\{$!s}%!+5J-!#|O$!#PL%!#4E3!#PC$!}0+Q!|`0R!#49G!&jC22!&,,'2@!#49FNO3S>!0$d%>;Q!wL1!#49:!s[$!#@]$Q><!#496c!#49=O!#49-aO!#49=`!#49B!+a{1!vW%d!#49%=!#49?a!#49Y@!#499e!tI$p!#4C~!#4C3!#49A^!v<1>=!#49?a!#P@9>7!z%%!~c$O2!s$S!s^$ZQ2^Q=UQ=V!yn1@p+01f!#3L0f!#3L>f!#3L0f!#3L-bO2S>!%`j?f!#3L0f!#3L;e!|S'1e!#3L9d!sH+!+ew$S>!$eG+;:Q!#3Z,!#3L'aO!#3L&a!#3L-uQ!#3R'!#]+$!s}%!+bp-!#6{$!#LG%!#3X3=!&BN+p!$0P$!{s-!+b`G<!%9022!&+2'2B!#3LFPO3S>@!vz%>@Q>!%`j7!~f3!s[$!&UV%>A!#3L6e!#3L=Q!#3L-cO!#3L=b!#3LB!#^C%!#3L0!+bs%>B!#3L?c!#3LYB!#3L9g!tI$p!#3V~!#3V3!#3LA`!v<1>B!#3L?c!#\fMcO3S>!$|O2>!$|O'=WO2!s$SQ=UQ=eg018AS>D!z:-@p+01hO1O2S>E!#3s+h!#3s%S>FO!#3v6!sX&G!#3y+h!#3y-dO2S>HO2S>IO2S>!$lP-!#4#/!sm&K!#4&+h!#4&%S>LO2S>!'=;/p+01gO2S>N!~j&!+Qm%>OO2S>P!sQ3fO2S>!#X4&!+ee%>RO2S>!#>[&;FQ>?O2S>T!to-U!wu&S>U!#4E%cQ1YO2S>VO2S>WQ13Q!#Nh$!#Y~-!t4%!+/?$S>XO2S>Y!sJ$!sV$!#Nb%!#4]3!#NV$!}H+U!|x0V!#4QBS>!$0>$!#is3DO2S>[!#4W%!+ed$S>\O2S>!-:?/!#4]3RO3S>!u7$_Q14Q>^Q!x3%`O2S>!/vD'!#4f:!sd$bO2S>cQ16Q>!%}Q$S>!x{$e!#4%/g!#4o%S>f!#4r6S!#4r-!+Oc$>!+Ti%S>hO2S>!&Ez$!sx-d!#4{%S>j!}h<!+[q1!w+%h!#4~%!&Bk@eO2O3S>l!tS'!%J=O2D!#5+9!tO%p!#56~!#563!#5+$S>n!vE<!+ix1>!&D+@!v8&!%Lf%S>!$[v$!#55>eO3S>qO3S>!%Q-$!#58'q!#58%S>sQ=!yL$!w`$uO2S>vO2S>wO2S>xO2S>yO2S>zO2S>{O2S>|O2S>}O2S>~O2S?0O2S?1O2S?2O2S?3O2S?4O2S?5O2S?6O2S?7O2S?8O2S?9O2S?:O2S?;O2Q>DQ>EQ>Fp!#j#'O4!s;$JQ?;!s/$GQ>!#{&-!sD%MQ?:!s/$KQ>!s]$!$Aj%!sD%PQ?9!s/$NQ>Op!$aM%!sA%SQ?8!s/$QQ>Rf{fz!s>&TQ?7Q>D!#4Q$fwfv!s>&WQ?6!s/$UQ>Vfsfr!s>&1Q?5Q>DQ=~Q>0fofn!s>%=uQ?!s/%sQ=tfkfj!sV&YQ?3Q>DQ:LQ>Xfgff!sV&WQ?!u{$=UQ=Vfcfb!s>&ZQ?1!s/$XQ=Yf_f^!s>&DQ?0!s/$BQ=Cf[fZ!s>&GQ>~!s/$EQ=FfWfV!s>&6Q>}!s/$4Q=5fSfR!t^&3Q>|Q>DQ9iQ>2fOfN!s>&ZQ>{fMQ>DQ<tQ>z!s/$rQ<sfIfH!sI&]Q>y!s/$[Q>!{w$!#W;$!sD&aQ>x!s/$_Q>`fAf@!s>&iQ>w!s/$eQ>h!s/$cQ>df9f8O4Q>ff=f0O1Q>gf0i223H50pB2122i233H48pB0123!sq&mQ>vQ>jf<!sY%lf!sR&!sK%!sI$pQ>uQ>nf8!sI%o!sI6rQ>tf!x2$!{e$f!s<$=bQ=cf1f0O4!s$Ui243H49!t2$4i253H47!s3$5f0O5!tI%i263H46!s3$6!s=+5i273H44!s3$7!s=+6i283H40!s3$8f2O5i293H4!sD%9i2:3H4!uJ%:f3!s[&7i2;3H33!s3$;!s[%<3H4!s7%<!sr&1!sT&:!sM/=3H41!s7$=i2>3H3!w>%>!sT+8!sT/?3H3!uc%?i2@3H3!uL%@!sT+>!sT/A3H3!v+%Ai2B3H3!sJ%B!sT+@!sT&!us'Bi2C2H!ur%C!sj%D3H3!vB%Di2E3H3!t{%E!sj+;!sT/F3H3!v;%Fi2G3H2!t{%G!sT+E!sT/H3H3!t;%Hi2I3H2!t{%I!sT+G!sT/J3H!v'&Ji2K3H2!sJ%K!sT+I!sT/L3H2!v;%Li2M3H2!wR%M!sT+K!sT/N3H2!u\%Ni2O3H2!u\%O!sT+M!sT/P3H!{=&Pi2Q3H1!u\%Q!sT+O!sT/R3H2!u\%Ri2S3H1!u\%S!sT+Q!sT/T3H1!u\%Ti2U3H1!sJ%U!sT+S!sT/V3H1!u\%Vi2W3H1!u\%W!sT+U!sT/X3H1!u\%Xi2Y3H1!u\%Y!sT+W!sT/Z3H1!u\%Zi2[2H!u[%[!sS+Y!sS/\3H1!u[%\i2]2H!uZ%]!sS+[!sS/^2H!uY%^i2_2H!sH%_!sR+]!sR/`2H!uW%`i2a2H!u$%a!sR+_!sR&4O5i2b2H!uU%bi2c2H!v&%cf3O5i2d2H!uC%d!s+$1fc!sh&a!sh&0O!/Se$!0-V31QfFO!#nu$QfE!s0%!0-^-1Qf?!sF+=!sF&!#As$Qf:!s@+9!s0+8!s0+7!s0+6!s^&s!s+$!#Fl$Qf3!s<%!0-b:3;!s+$3!s+$4Q1Qf<O!0?BU!%$Z,15!0Qq8Q39O4S?<O1S?!&6e%?=!#ZI8Q!sL%>!#Uh$?!%A/$!0Eu7!sz%?O2S?!-_U;!st&!&H4$Q?A!#ZS-!0Q#7!s{%B!vw'!0Q#639!0K&3?!-\d%??!uK5!0Q#7!t5%!&<[$Q?!0/p/!0Q#7!tB-!0Q#7!tb6!0Q#5!tD%!-#E%?!-k?/!0Q#7!tD1`!sFBa!sFBb!sFBc!uLHd!uL:!&Nb$Q?E!uL/!#I5$g!sY8!#LQ'!sZ$!#^$D!0Q#8!tq7!%:v,!0Nz6!t~%FO3S?!+Yy%?!+YyCQ!sV%!+Yz%?HQ?!-d+7!#P4-!sY&!+Os%?!+Os3Q?!&lO:!0djIdQ3JO5S?J!0PT@?JO4S?!%dW;!|B$!#_K<!0PT6!t@$!#Q^1!~&7?JO!0PT%?!+[J<Q?!%bE13:!tW:{!tWF?!+Zt<!t74!#Oh;!0P?6!y~$3S?!+[32?!+[3'!0P?8!z^%O2!s$Se!#;,$i2e6g_strm!s6$ei2f5g_msg!s5$fi2g5g_err!s5$gi2h6g_seek!s6$hi2i6g_skip!s6$ii2j7g_reset!s7$ji2k:!t,$ategy!s:$ki2l7g_level!s7$li2m6g_pas!s[%mi2n5g_eof!s5$ni2o7g_star!sF%oi2p7g_again!s7$pi2q5g_how!s5$qi2r6g_jun!tt%ri2s8g_direc!sh%si2t5g_ou!s5%ti2u4g_!st&ui2v6g_wan!sD%vi2w6g_siz!vQ%wi2x!t}$th!s6$xi2y4g_f!#>v$yi2z6g_mod!sT%zi2{3g_x!s3${i2|!v^$l!uQ%|!0ZpPf0OHi2}1gn3000112}0101H112|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12ef1O1Q!1;94!~y72f3O5O4ei2~2H!#AX$~!s+$1i301!s7$!#I0%}o").
Qed.

Lemma wr_ok_pos : forall (g : G) p, gz_ok g -> - POS_MAX <= p <= POS_MAX -> gz_ok (set_pos p g).
Proof. ltac2:(KReplay.run1z (kr_t_GzWriteP ()) [] "#1=9p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10p,3ptrp,2DSp,2ISO3g001mS11g002KS12!sH3f1O4g008YS13g0094S14g00<OS15g00<lS16O1f1O2Q14f1Q16O2O2Q!t95Q13!s%$4g009PS17g00>OS18g00?lS19!tH40O4S1:O1S1;O2g009nS1<Q1;g00:JS1=g00:gS1>g00;ES1?g00;jS1@O1O1S1AQ!s@$AFS1BQ!s%,!sD$!sH%CO1O2S1D!u#%!tl&Q!tg$AkS1EQ!tK%F!uQ$Q1Fg00CHS1GQ1Ag00CeS1H!u&9IO2S1J!s}25Q16O1g00EBS1K!t&&L!t&&L!vV+3g00F^S1Mg00H@S1N!t19OO1!t#$Mg00I]S1P!sM7!sJ&!uM&Q1IO2Q1<Q1IQ!uk4>Q1?!s%'!vA&S1QO1S1Rg00K8S1S!tW9T!u8&T!sj1!s%5BQ1CO1S1U!wG'!s$/S1V!t_+Mg00LUS1W!uI>Mg00N4S1X!umEg00OPS1Y!u59Z!v1&ZQ1=Q!yJ$Q!tp$2S1[!t`0PnS1\!t`BRJS1]!sJBSgS1^!sJBUES1_!sJBVfS1`!utHXDS1a!ut9b!ut&bQ!ud+g003lS1cQ!~q$YaS1d!sb7g00[>S1e!sM%[^S1f!sm$7O2!z%$>!y]$n010!s#$20000O3!u4+\;S1g!u4H]WS1h!sJ,g00_3S1i!uF9jO3S1k!uK&k!xA-!zA%Q!z%%lO1S1mO2S1n!~Y6`PS1o!t#,Q!s{%p!{M&pQ!~71!s^,amS1q!s^4r!t[&rQ!t;%g00cJS1sQ!w$$Q1Og00ccS1tO3O1!sr$!sj0!u^51O4O3Q1G!uP$H!sE7S1uO2O2pB1000!tx&!t>+IQ17!t9%!xP&4FS1v!s1%5aS1w!sx%g007>S1x!tM8!uu$GQ!xk$Q1fQ!#4R51O4Q1tO2S1y!xz'Q1A!x}1Q!tv$3!tv%!z8%eAS1z!xI7!u5'v!s+$!ts,f_S1{!tsFy!xw'!zS4!tT6h;S1|!s]$!zK%<Q17f!vh$<f0!#5=0l!#4q'2O2i201cpB0120S1}g00h\S1~!tz+1MS20Q11O1g00i9S21!{g83S22!|8&<!ug&2!uC$mO2!|K%jVS23!|K9O2!s$S!{+/Q18Q!#<v4g00l4S24!t@44f1O5S25O4S26O1S2!~[$<Q27!#9V47Q1EQ!sL%8!|Y%28!{+<Q!sz%9O2S2:O!#<56Q1K!st&;!st&;!#<0+Q1M!zR6!s{&<!#6B&Q!#;z4!sI$!#;{129!uK&9!uK5RQ!#;\4!t5&=!te&=Q!#:x-Q!#:s4!tB/MQ!#:o4!tb7!#:k4!tD&>!tz&>Q!#:\-Q!#:W4!tD2]!sFB^!sFB_!sFB`!uLHa!uL:?!uL&?!uL/!~n%d!sY8!#4I+2?!#:1HQ!#:+4!tq8!#:$,!#7C5!t~&@O3S2A!u'&AQ!#9\4Q!#9W/!sV%B!yG&BQ!{Y1!sY+q!sY4C!t1&C!t1+!#85&2<Q!#9HKQ!~865f2O5S2D!#9b?Q2DO4S2EO!#9c:29!#9c/!#7d1Q!#9T4!sx$O!#9UD!sN$!#9V$2F!#9V<!ti$!#8$+Q!#9Q4!yD&!tl8{!tlF2F!#9N<!tL4!#9I$}Q!#8a&Q!#8\%Q!#8W4!z:%3S2G!#8X2GO!#8X'Q!#8S4!zr&O2!s$Si211HpB1121f!s|&g010N!#;L$g011j!u'1O2S2H!sD+2JS2I!sG%O1Q!s1-1!s%Hg013hQ2HO1g014J!uF,O!#:=G15iS2J!{'4GfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OKS2KO4S2LO1S2M!|j&M!#:i:!sL$N!}k&N!|3>!sz$OO2S2PO!#:i;!st$Q!st&Q!#:iD!s{$R!#:i?K!#:i4O!uK&O!#:iJ!t5$S!te&S!#:iDK!#:iAK!#:iG!tD$T!tz&T!#:iDK!#:iAK!#:iAK!#:iAK!#:iAK!#:iG!uL$U!uL&U!#:iGK!#:i/U!#:i]K!#:iT!t~$VO3S2W!u'&W!#:iD!sV$X!yG&XQ!{Y1!#:i8!sY$Y!t1&Y!#:i4R!#:iN!~d5H!~fQOKS2Z!#;=AZO4S2!x,$!#;=8O!#;=SZ!#;=IZ!#;='\!#;==[!#;=DK!#;=N!tl42\!#;==[!#;=^K!#;=$]!#;=2]O!#;=@K!#;=Xg017dS2^!zZ-8fGO1!zL%!s2%!#6&%S2_!{'1E!sO'4!s2&!yH%fCO2S2`!sY%a!sY-!#8<'!s^-!s2$!#8<-!sQ+DO1S2bfF!tX$fF!tS+c!sM,2bfE!sE%E!sE$S2dO2S2e!tu/!t\%fQ1<fC!sK&gO2S2h!sK-Rf!#ER$fB!#8/%S2i!t40!#HN$f?!tS+j!sE0=!sE%=!sE+k!tP0;!sE%;!#5H%S2l!sd0:!sE%:!sd+m!sE0!#N<$f!#N;&S2n!sE08!sE%8!sE+o!sE0!#QG$f!#QF&S2p!sE06!sE%6!sE+q!u005!sE%5!u0+r!sB$cQ11f!#7?+f5!#7>BS2s!tE03!s~%3!tE+t!tE/!#7@/f1O3S2u!sW$Q2u!#5t%S2v!sX1o!sX3w!x@$Q2wQ!zI'x!sX'!s[+q!s[3y!t5&y!#7'2fF!#7&9f2O3S2z!{`&!yu${!#5l+S2|!t=$!sl'C!#5n>fB!tv%}!#5[-fG!#5E%~!#5E;fD!#3v+S3!#5G;Z!#5G9fAO!#510~!#51;!t8%S31!#53EfDO3S3!sU$!w9%!#4x&3!t<$mO2S34!y$,<!y$%<!y$'35!s,%!~w$!s$KQ13Q!#4S$!#3~5fc!y$$fc!#3t%S37!sP$c!s+$e!s+$!~s$!~Z%!~A%!~$%!}g%!}N%!}5%!|t%!|[%!|B%!|%%!{N%!{5%!za%!z5%!xv%!wc=!#Q74cQ2ZO5S38O4S39Q!w:'S3:Q!v3QO2Q!#7_4H!#7_,HO1Q2{O!#7#3!#7R%!sQ,!s2$!#7R32bfG!x'%G!#6^$3;O2S3<!um$!#7S,17!|,$3=Q1<fD!sQ&>!tC0RfC!wj%C!#H7-!t4'@!t4%@!y9+?!sE0!#[@$f>!sE+@!tJ0!yw,!#4y$3A!sd0!#7J+!sd&BQ!xa>!s|+!#6>+!#FK0f5!}x,6!#F4G!tW'4!sx%4!tW&!t</!#5n0!|i$!#XO%3C!#EoB!sU%D!v}$Q3D!x_2!sX'2z!sv%2z!#5W3G!#5W:3O3S3E!#5W%EO2S3F!#DE8fD!#5T?C!w>%G!#5T/H!#5T$3H!#5T<!#X1E!#G:4I!#G<POKS3I!#6>'!#7H-3H!#6+<!#XMJfEO3S3J!#Cx13JO!#Cx%2kO2!s$QQ2^!}|-feO2S3KQ14fe!}u$S3L!y?18fI!#Cy,I!#Cy'!sL1E!sL'4!s2&Q3F!sL-3KQ3LO!}j1H!{4%H!|e+M!sP$<!t#/!yK%NQ2d!t?0Rf!zl%fD!~k7!#b;$fA!t#+OQ1!#7[&!t#+!#Bv+!~R&P!tL$5!s+$!~?:!sc+!#Ap+!~926!z],7!~9P!#B++!~9B!|a$Q!wV%3Q!~9D!sU$R!w_%3R!w[1!sX+3!#GP$Q3E!~94H!~9;!#Ok'f!sy$!~38E!~3@!u_&!~0-I!~0&S!~0=F!~0E!#;v4e!~E7J!~GQOKO!#d<+!#48-3S!~D=F!~DKFO3S3T!~D3TO!~D&3@O2!s$SQ!~4%f!~4$!~S'!~-$KO1O2S3U!~1&K!~1&S3V!y+&3UQ3V!yl3E!s^%!~@&K!#O8'GO2S3WO!zD1!#3c%g!sV$fg!#>W6J!{X%J!tJ&XO2S3Y!sH0!$0_$f!$0^$S3ZO2S3[!tc/!tJ%\Q3;!tK0R!#P#$4fF!~|7CO2Q2gO2S3]!ub$O!sx0!#O4+!~u&^!sK$@Q1!#Cw&!#3%4!sc+!#NM+!~u28!{J,9!~uG!#?00!~_15O3S3_!t8$Q3_!~_D!sU$`!w~%3`Q!wp1!sX+q!sX3a!t/&a!~p4J!~p;6!~p+HO!~p;G!~p@!#4K%!~p-K!~p&b!~p=H!~pWg!~p7LfK!~tO!~p0!u@2E!u@13b!#3&<H!#3&JHO3S3c!#3&2cO!#3&&?O2!s$SQ!~c+L!~c&Q!#[5/EfM!~R-M!~R+IO2S3dO!|/$!#YH-!#J8+!s^,!s2$!~_7L!|<%L!#=='f!sE0K!sE%K!~\&!}h$!#Z7-7!tT%iQ!~w%!#=t-R!#?B$4fH!#ZR&3!#Nj$!tz$!~V%!sl+!#>l+!~P&l!sK$?Q!#>r'!~\5!#ZD%!{9$:!zl,;!#X:C3!#?:,1!~=87O3S3n!}4&n!#Wy&3!#?f/!~@1!sX$!$6@%3pQ!w^'!#ZL'!~C8!s[$!$6=%3r!~C4L!~C;8O3S3s!xu&JO2S3t!#Wy,3u!t=$!sl'I!~L@H!tv%v!~O0M!~O&w!~O=J!#Wy-!#ZW$!#INGNfM!~AOOKS3y!~>;GO!~>1w!~>=!t}$S3z!~AGJO3S3{!~A3{!~A'1!|&'B!zr%B!|I+|!s,%}O2!s$K!y118!}g'<!s2&!#E^,!~@6fi!|n%i!~6-!}u%!}Y%!}D%!}'5!|jM!|7/!{c%!{7%!yx%!xe=!#894iQ3yO5O4Q!wI+!vEOO2O2Q!#5:9N!#5:,N!#5:8!#{o$f!#{n$S3~O2S4!xr$!#5C-17!|X$41Q3X!w_0R!#A9$4fI!#@W,!#i[1DO2Q3>O2S4!xA0!y9-!#?r'!#@y$!wD<!#XC$!}o$;!}G,<!#@>G!#A>/!#5#08O3S4!#fS$Q43!#@>C!sU$4!vv%44Q3tO!#@>53s!sv%3s!#4h3M!#4h:9O3S45!#4h%KO2S46!#@39J!#4e?IO2O2S47!#4e/N!#4e$48!#4e<K!#W2VO!#4dPO!#th+!#6V-48!#4M<K!#?eJKO3S49!#4J149O!#?e&]O2!s$O!#KX,EfOO1O2S4:!s8$!s5$Q46O2S4;!y?18!sP%!#4U%OO!#W214:Q4!#J%0!#4]%k!|U%k!}Y7N!|7%N!}Y%4<O2S4=!st$0!tK/!yI%>Q3g!t/0R!#L6$4fJ!}Y-!#cg%!#3<&!#sh'!#?G$4!}7$3!#ft$!}I:!#W4$!zM%<!y},=!}CG!#Ka$1!}C8!{k$!#d[$Q4@!}CD!sU$A!uW$Q4A!wZ$O!}C44!#Wb$Q45!}C4N!}C;:!#JJ'LO2S4B!}@:K!}@@!$P9%!}=-O!}=&C!}==L!#JMVk!}R7P!}TQ!#JM/!#3E-4C!}T=L!}TKLO3S4D!}T3DO!}T&4!}HF!s$3Q!}F+PO1Q4B!#J;/!#;L+Q!#;L,Q!#;L'S4E!y;,2bfP!|t%P!#@@&4F!sE0!$6:$f!$69$S4GO2S4H!y|/fMO2S4IQ!#<1$J!sA-R!#Jg$4fL!#Ic&4KQ13Q!#V%$!#b,'3NQ!#~J$!};&LQ13Q!#;z$!#@&%!}G4!#UR$!zH%>!y{,!$FsCS4MQ!#<E'1!}>8;O3S4!#4$$Q4N!#I\&4!#W2/!}A1!sX$P!}A&P!|K&!v3$Q!sb%R!sb'!se+q!se3S!t?&S!}_4P!}_;<O3S4T!t=&NO2S4U!#If,4!#[x$!#<j,!}e>L!tv%W!}h0Q!}h&X!}h=N!#If,4!#[h$!#<&GRfQ!}ZOOKS4!#{N;KO!#3q/4X!}i=!t}$S4[!}lGNO3S4\!}l3\!}l'2c!vQ%!#<IK!xn18!}R'<!s2&!#h'7E!}x-!s2$Q!yh%!sL-!#<4%m!|v%m!#<4,!}}%!}a%!}L%!}35!|yM!|F/!{r%!{<%!y}%!xj=!#7W4mQ4ZO5O4Q!wN+4!#@-R!#4o1!#k9$fQ!#4P%^O2S4_Q!uy+!vn'!|2%`Q4<!v`0R!#J$$4fM!#>e-!uG$!#o]$!sf+!$4B+!#I-'!#?/$!v_;!s`+!#{J+!#b\1?!|},@!#?#G!#{d/!#4g0!~n$!#aS%4a!#?#C!sU$b!yt%4bQ4UO!#?#6!$Ed%4T!#4F3Q!#4F:=O3S4c!#4F%OO2S4d!#?&9N!#4C?MO!|p$e!#4C/R!#4C%f!#4C<O!#IDV!#4BQ!#ID,!#64-4f!#4'<O!#>nJOO3S4g!#4$2gO!#ID&<O2!s$M!#yI0Q1KfS!#IG$h!s=$!s5$!#nE$!y?08!sM%!#4N%S!#4N;S!#4N,SO1Q4dO!#4N7o!sL$fo!#I\6R!t6$fR!}u&iO2S4jQ13Q4!$-~/!ya%kQ4G!t/0R!#JD$4fN!}u/!#X9$!#nP&3\Q!$-f$!#?G%!$26$!$2`,!}w6!#a},@!z=,A!#SyG!#zm/!}[1!|'$m!|c&m!}[D!sU$n!w%%4n!v}2!}[+c!sv&c!}[4!$Jb:f>!#I\'PO!#m$:!$IE?fN!t8%!}R-S!}R&o!}R=P!#IYVo!}g7T!}iQ!#IY0!#3Z,4o!}i=P!}iKPO3S4p!}i3pO!}i'MO2!s$SQ!}X+T!}X'!#IY'2bf!#7>$fT!#I''!$CH,2bf!#D}$fS!|b&rO2S4!$Bj,17fQO2S4tQ!#;t$u!sA-R!#J/$4fP!#I''vQ1!#Sz&!#lV'3iQ!#xO$!|b&wQ!#;w'!$8S-!|n/!#Sd$!yr%B!yM,C!#I'DxQ!#<B3!|e1?O3S4!$CM%4!$CM&S4z!sX1o!sX3{!|h&{!{r&!v3$!#f/$4}!sb'!se+q!se3~!t?&~!}-4T!}-;@O3S50!t=&RO2S51!#I',5!}71Q!}7@!}o$S53!}:0U!}:%54!}:=R!#I',55!t?$!#;iGVfU!}+OOKS56!#I':OO!#3C/54!};=!t}$S57!}>GRO3S58!}>258!}>+Y!vQ%9O!}7FO!#;Y3U!#;Y,U!#;Y;U!#;Y,UO1Q!yf%!sL-!#;Y%q!|t%q!#I%-!}{$!}_%!}J%!}15!|wM!|D/!{p%!{:%!y{%!xh=!#7#4qQ56O5O4Q!wL+!vaK!s$'!uQ'!$Pv0!{f$:Q4i!v>0R!#IG$4fQ!#=h,!#a-$!#ka'41Q!$,w$!#j`+!#LE$!v6:13Q!$EX'!#HQ1C!|K,D!#HQG|Q1!#45:!~<$!$E&$Q5;!#=tC!sU$<!yD%5<Q51O!#=t55!%&_$Q50!#3l3U!#3l:AO3S5=!#3l%SO2S5>!#=z9R!#3i?!#Wf$5?!#3i/V!#3i%@!#3i<S!#HQVW!#3hP!#HQ,!#5Z-5@!#3Q<S!#=fJSO3S5A!#3N2AO!#3N&hO2!s$K!#HO%2bfVO2S5BQ1<fV!#=,$5C!y118fW!#3h,W!#3h;W!#3h,WO1Q5>O!#3h7s!sL$fs!#HC05BQ5CO2S5D!sX,2bf!$kg$fU!ti&EO2S5!#SE0!y^$GQ4r!t:0R!#I6$4fR!}d/!#Vt$!#kl&4>Q!$+]$!#>j$5!sD$!#Si%!}m:!#W@$!zb%D!z:,E!}XH!$+t/!}X1!|$$!%CU%5I!}XD!sU$!#m]$Q5J!w02!}X+!$EG$Q5=!}X4V!}X;B!#HN'TO!#HN:S!}R@R!t8%!}O-W!}O&K!}O=T!#HNVs!}d7X!}fQ!#HN/!#3W-5K!}f=T!}fKTO3S5L!}f3LO!}f'fO2!s$SQ!}a%W!{v&M!#HL/WO2Q5MO2S5N!xx/fUO2S5OQ!|L%P!sA-R!#I#$4fT!#G{&5QQ1!#RA&!#jn'4IQ!$#y$!|7&RQ1!$'D1!|C44!#Q_,F!xz,G!#G{C5SQ!#;e-!|:6CO3S5!#[G%5!#[G&S5U!sX1o!sX3V!|=&V!{G&!v3$W!sb%X!sb'!se+q!se3!$uh%5!$uh3fX!|[;DO3S5Z!t=&VO2S5[!#G{-\!t=$!#;{,!|d>!}D$S5]!|g0Y!|g&^!|g=V!#G{-!#W^$!#;;GZfY!|YOOKS5`!#G{:SO!~p05^!|h=!t}$S5a!|kGVO3S5b!|k3b!|k'4=!vQ%cO!|dG!xj08fY!#;7,Y!#;7;Y!#;7,YO1Q5!$KZ9u!|r%u!#\T6X!t6$fX!#S7&5dQ13Q!}v%!}a%!}H5!}6M!|[/!|/%!{Q%!z:%!y#=!#6k4uQ5`!#H:$!wc'!vxI!s$,Q!#4C1!{w$eQ5C!vQ0R!#>0$4fU!#=N-!#_^$!#>6&4`Q!$&]$!#GY'!$58-!v05!tA+!$[F+!#H;1!|c-H!#_1G!$gp/!#4M0!~T$f!yU%5f!#=aC!sU$!$Ql$Q5gQ5[O!#=a6!%W}%5Z!#4+3Y!#4+:EO3S5h!#4+%WO2S5i!#=g9V!#4%?UO!zV$j!#4%/Z!#4%%k!#4%<W!#H;V[!#4$P!#H;-!#5r,5k!#3i<W!#=SJWO3S5l!#3f2lO!#3f&HO2!s$I!#H9+YO2S5mQ1<fY!#=V%!$He18f[!#4$,[!#4$;[!#4$,[O1Q5iO!#4$7!$ym$fw!#4$6!yi%fZ!tX&oO2S5!$U[&5mQ5nO2S5!#Rw0!y\$rQ5M!t:0Rf!#<I$fV!}i/!#V+$!#jI&4kQ!$'3$!#?$%!sD%!$5K,!}r5!#VP$!z`%H!z8,I!#H9G!$fQ/!}V1!{~$t!|^&t!}VD!sU$!#7h$Q5u!w02!}V+h!sv&h!}V4Z!}V;F!#H9'XO!#H9:W!}P@!w3&!}M-[!}M&v!}M=X!#H9Vw!}b7\!}dQ!#H90!#3U,5v!}d=X!}dKXO3S5w!}d3!{f$!}d$FO2!s$S!{l$o!$WE-!}w%x!|&&y!xq-R!#=_$4fX!#Go'zQ13Q!#Qb$!#iZ'4tQ!#~P$!{m&{Q1!$%H1!{y4!#QL$!x}%J!xX,K!#GoD!#s7$!#;H/!{p1GO3S5}!zx&}!#Go'~Q!{s<GO3S6!zc$4Q6!#gU&YO2S61!sb$6!|$4!{Y0!se$!$Hg%63!|94\!|9;HO3S64!t=&ZO2S65!#Go,66Q!|B/Y!|B@!|z$S6!$Gr0]!|E%6!$Gr=Z!#Go,69Q1!#:oJ^f]!|7OOKS6:!#Go:!#E5%!u/'6!$H2=!t}$S6;!|IGZO3S6<!|I26<!|I+j!vQ%=O!|@E!xh08f]!#:k,]!#:k;]!#:k,]O1Q61O!#:k7y!|p%y!#:k6\!t6$f\!#:k$6>O2S6!%&o0[!sH%[!sH&@O2S6AQ13Q!}~%!}e5!}SM!|x/!|L%!{n%!zW%!yD=!#6f4yQ6:O5O4Q!x$+!w=G!s$/Q!#4E1Y!vS%Y!#=1,!#_H$!#ij'5:Q!$$u$!#Gt+!$3l,!up5!x%'!$d|,!#Gt1K!|h,L!#=DG!$q;,!#4R2!~Y$!$VX$Q6B!#=DC!sU$!%1,$Q6CQ65O!#=D56!%-T$Q64!#413]!#41:IO3S6D!#41%[O2S6E!#=J9Z!#4-?!#rI$6F!#4-/^!#4-%G!#4-<[!#GtV_!#4,P!#Gt,!#5w-6G!#3n<[!#=6J[O3S6H!#3k2HO!#3k&sO!{CF!$Tr,!wJ%IQ6!$9018f_!#3{,_!#3{;_!#3{,_O1Q6EO!#3{7!#|y$f{!#3{6^!t6$f^!#Tj&6J!sE0]!sE%]!#3x%KO2S6!%-h&!u0$!t>0R!#H_$4fZ!}a/!#U^$!#RW&5GQ!$%t$!#>}$6!#U@$!$3[,!}j5!#V&$!zX%L!z0,M!}NH!$oc/!}N1!{v$!$Jm%6N!}ND!sU$O!w8%6O!w42!}N+D!sv&D!}N4^!}N;J!#Gl'\O!#Gl:[!}H@Z!t8%!}E-_!}E&P!}E=\!#GlV{!}Z7`!}\Q!#Gl/!#3M-6P!}\=\!}\K\O3S6Q!}\3QO!}\'qO2!s$S!{Q$>!#Gl,R!#=C$4f\!#GQ&6!zb$!#Pz$!#[k'5OQ!#rV$!{R&SQ1!$#p1!{^4!#Pd$!xb%N!x=,O!#GQC6TQ!#:}3!{U1KO3S6!%`{%6U!#GQ&6VQ!{X<!sX$W!{X&!$B&$Af]O2S6!#EY%!#;;'!se+q!se3!#[<%6!#[<4`!{v;LO3S6[!t=&^O2S6\!#GQ-!#t1$!#;4,!|#>!|_$S6^!|&0a!|&&_!|&=^!#GQ-`Q1!#:LJbfa!{tOOKS6a!#GQ:!#?x%!|'+_!|'=!t}$S6b!|-G^O3S6!%%G26!%%G'5!#8V%dO!{{C!xf08fa!#:R,a!#:R;a!#:R,aO1Q!y`%!sL-!#:R%}!|n%}!#:R6`!t6$f`!#:3%eO2S6!%%<0_O2S6gQ1<f_!sK&hO2S6!%\1,17!{/%jQ6K!t,%!}x5!}fM!}3/!|_%!|%%!zj%!yW=!#6^4}Q6a!#Gd$!x;'!wPE!s$1!u?'p!s+$d!tI$3Q5eQ!$%T$!#Ff'!#JF%!uT:!vD+!$ba+!#GH1O!|_,P!#<xF!#=b$1!#4I7!~P$!&;&%6k!#<xC!sU$l!y^%6lQ6\O!#<x6!#MD$Q6[!#4$3a!#4$:MO3S6m!#4$%!y[$n!#<~9^!#3}?]O!|R$o!#3}/b!#3}%p!#3}<_!#GHVc!#3|P!#GH-!#5n,6p!#3e<_!#<jJ_O3S6q!#3b2qO!#3b&NO!{#G!#GF%R!#8J$rQ14f^Q1VO2S6!$GO/Q18fc!#3|,c!#3|;c!#3|,cO1Q6!yw3!#3|$p+01@!sO$!s0$!#4&6!&E4$fb!#3]%!x?$u!sH0aO2S6vQ1<fa!sK&wO2S6x!tb/!yr%yQ6h!t,+6rQ6s!s4%!#U&%!#R;'rQ!$%d$!#?+%!#U<$DQ!}z>!#UN$!zh%P!z@,Q!}^H!$mX/!}^1!|-${!|f&{!}^D!sU$|!w@%6|!w<2!}^+!$Sy%6m!}^4b!}^;N!#GX'`O!#GX:_!}X@^!t8%!}U-c!}U&}!}U=`!#GXU!y`%!}m6d!}oQ!#G[0!#3`,6}!}o=`!}oK`O3S6~!}o3~O!}o'!#9zQO2O2Q!}p%_!}p$Q2^Q!#PG$6!%`t&5xQ!#sK$!{=%7!tp$!#~y/!{I4!#P;$!xM%R!x$,S!#GCC71Q!#:x3!{@1OO3S7!y%$<Q72!#GC&7!zi1!{C0!sX$!%0A%7!#fW&aO2S7!%jG$76Q!{P2!{%0!se$7!t?&7!{a4d!{a;PO3S7!&E=%fbO2S79!#GC,7:Q!{j/a!{j@!%q<$7;!{m0e!{m%7<!{m=b!#GC,7!#=l$!#:GGffe!{\OOKS7>!#GC:_O!}v07<!{k=!t}$S7?!{nGbO3S7@!{n27@!{n+p!vQ%AO!{aA!xd08fe!#:C,e!#:C;e!#:C,eO1Q75O!#:C:!%{c$!s0$!#:C6d!t<$fd!#Zs&7B!sE0!$br$fc!#:=$7CO2S7!$EH,17!{,%EQ6w!tN0R!#HH$4f`!#Z},!~4/!}zM!}G/!|s%!|=%!z~%!yk=!#6]7BQ7>O5O4Q!xR+!wgC!s$3!u<'!#k5,17!$#D,!#G[+!#J=$!uX:!s`+!$a9+!#G[1S!|w,T!#<{G!$h~=!~h$!$uO$Q7F!#<{C!sU$G!yx%7GQ79O!#<{57!&$K$Q78!#4@3e!#4@:QO3S7H!#4@%cO2S7I!#=%9b!#4=?aO!zj$J!#4=/f!#4=%!$G_=c!#G[Vg!#4<P!#G[,!#6--7!$GH=c!#<jJcO3S7!$GH27!$GH'6!{2FQ2^Q6gQ6!#cs18fg!#4$,g!#4$;g!#4$,gO1Q7IO!#4$:!%lp$!s0$!#4$6fO2S7MQ1<ff!#3d%NO2S7O!sK0e!ta$fe!sH&PO2S7Q!tb/!y\%RQ7!$;^2!${Z$fb!#4--iQ!#44'13Q6IQ!#ux$!#?<%SQ1!#Rj'!}r:!#U=$!z`%T!z8,!&@%G!$l$0!}V1!{~$!$Hr%7T!}VD!sU$!$>7$Q7U!wJ2!}V+!$=U$Q7H!}V4f!}V;R!#GS'dO!#GS:c!}P@b!t8%!}M-g!}M&V!}M=d!#GSYD!}e7h!}gQ!#GS/!#3X-7V!}g=d!}gKdO3S7W!}g3WO!}g'!%aIV6gQ6e!}}$!#];&6jQ!#q0$!{0&XQ!#:@'!#P/%!{<4!#P%$!x@%V!ws,W!#GFDYQ!#:c3!{31SO3S7!#fJ%7!#fJ&S7!$0h1o!sX3!#jE$Q7\!z@&eO2S7!#Xl$7^Q!{C2!zt0!se$!%k7%7_!{T4h!{T;TO3S7`!t=&fO2S7a!#GF-bQ!{]/e!{]@!%`a$7c!{`0i!{`&d!{`=f!#GF-!$Ts$!#:2Gjfi!{OOOKS7f!#GF:cO!}i07d!{^=!t}$S7g!{aGfO3S7h!{a3h!{a+J!vQ%iO!{R?!xb08fi!#:B,i!#:B;i!#:B,iO1Q!y\%!sL-!#:B+!%t6$!s0$!#:B6!$@6$fh!#GD'j!sE0g!sE%g!#:<%kO2S7!&Ce,17!{'%mQ7P!tN0R!#HE$4fd!#:<-xQ!#:B'!}xM!}E/!|q%!|;%!z|%!yi=!#6N7FQ7f!#GD$!xP'!weA!s$5Q!#jW1!#~r+!#F\'!#Gf-!uR5!s`+!$U@+!#G>1W!|o,X!#<fF!$j@-!#4Y2!~`$!%l:%7n!#<fC!sU$!%4s$Q7oQ7aO!#<f6!#n2$Q7`!#483i!#48:UO3S7p!#48%gO2S7q!#<l9f!#45?eO!zd$r!#45/j!#45%s!#45<g!#G>Vk!#44P!#G>-!#5~,7s!#3u<g!#<UJgO3S7t!#3r2tO!#3r&!{+DQ2^Q6vQ6w!xk18fk!#3x,k!#3x;k!#3x,kO1Q7qO!#3x:!%uO$!s0$!#3x6j!t<$fj!#3Y%uO2S7v!sH0iO2S7wQ1<fi!sK&xO2S7!$:f-7!yZ%zQ7k!tT0Rff!tL$ff!#3~,!#T~$!#hC'6yQ!#ub$!#?2%{!s;$JQ!}p>!#Tz$!z^%X!z6,Y!}TH!$]|/!}T1!{|$|!|\&|!}TD!sU$!#x[$Q7}!wJ2!}T+p!sv&p!}T4j!}T;V!#G<'hO!#G<:g!}N@f!t8%!}K-k!}K&!&O@=h!#G<YH!}c7l!}eQ!#G<0!#3V,7!&P/=h!}eKhO3S80!}e28!vq$!}e$!$rGV6vQ6t!$0F%7EQ!#pb$!{&%81Q13Q!#~6$!#Oj%!{647!#O@,Z!wm,[!#G6C8!xv$!#:[0!{,1WO3S8!$O,%8!$O,&S84Q!{0<!sX$5!{0%8!%ox&iO2S8!%`I$87Q!{=2!zn0!se$!#Z<%8!#Z<4l!{N;XO3S89!t=&jO2S8:!#G6,8!%lY$!#:j,!{W>!|7$S8<!{Z0m!{Z%8=!{Z=j!#G6,8>Q1!#:&Jnfm!{IOOKS8?!#G6:gO!}c08=!{X=!t}$S8@!{[GjO3S8!%,d28!%,d'6u!vQ%BO!{J=!x`08fm!#::,m!#::;m!#::,mO1Q8!#9k1!#::,!%%Y$!s0$!#::6lO2S8CQ1<fl!#9p$8!s'$!%Y}0!$&y$fk!sH&FO2S8G!tb/!{/%HQ7x!tT0R!#H;$4fh!#::-QQ!#:@'!}|M!}I/!|u%!|?%!{$%!ym=!#6L7JQ8?O5O4Q!xT+!wi?!s$7!u0'x!u6?!v<+!$TI+!#Fv1[!|W,\!#<HG!&?I=!~H$!%/f%8!%/fD!sU$!%/f%8JQ8!'0p78!'88%89!#3x3m!#3x:YO3S8K!#3x%kO2S8L!#<N9j!#3u?iO!|J$M!#3u/n!#3u%N!#3u<k!#FvVo!#3tP!#Fv,!#5f-8N!#3]<k!#<7JkO3S8O!#3Z2OO!#3Z%7DO!zXA2^Q7RQ!#r?$[O2S8P!xs18fo!#3j,o!#3j;o!#3j,oO1Q8LO!#3j:!%rj$!s0$!#3j6!#NK$fn!#Sx&8Q!sE0!$+/$fm!#3d%RO2S8S!t\/!y\%TQ8F!tN0R!#H#$4fj!#3d-lQ!#3j'13Q7RQ8PO2S8UQ13Q!$0y$!}k;!#TO$!zY%\!z1,]!}OG6!&b[,!}O3!{w$V!|W&V!}OD!sU$!$G\%8W!w=2!}O+!&BG$Q8K!}O4n!}O;Z!#Fq'lO!#Fq:k!}I@j!t8%!}F-o!}F&!%sP=l!#FqYL!}^7p!}`Q!#Fq/!#3Q-8!%sR=l!}`KlO3S8Y!}`3YO!}`'!#9JQO2O2!}q&d!}q&Z!~+$BQ!#O9+!{$47!$7R,^!w_,_!#FcD[Q!#:H3!zw1[O3S8!#:Z$Q8\!#Fc'!%Bb1o!sX3^!zz&!$>\$AfmO2S8_!sb%`Q!{/2!z`0!se$!%oN%8!&Q{4p!{@;\O3S8b!t=&nO2S8c!#Fc-!$FC$!#:W,!{I>!|%$S8!%nY0q!{L&!%nY=n!#Fc-gQ1!#9oJrfq!{;OOKS8h!#Fc:kO!}U08!%nq=!t}$S8i!{MGnO3S8j!{M3j!{M+O!vQ%!&iJ;!x^18fq!#9u,q!#9u;q!#9u,qO1Q!yX%!sL-!#9u+!%m=$!s0$!#9u6!#Ut$fp!#9V%lO2S8!'&p0oO2S8nQ1<fo!sK&!s8$!&rx0!{,$qQ8R!tT0Rf!$Jg$fl!#9{-yQ!#:%'13Q7mQ!#{6$!#Qq%r!s;$!~4F!}Y/!},%!|O%!{8%!y}=!#6N7NQ8h!#Fs$!xd'8!&nEQ!u&'!u0:!vH+!$Sg+!#Fm1_!|a,`!#<DG!&39-!#4K1!~R$!&E$%8s!#<DC!sU$t!yh%8tQ8cO!#<D6!'f{%8b!#4&3q!#4&:]O3S8u!#4&%!yM$v!#<J9n!#4#?mO!y2$w!#4#/r!#4#%x!#4#<o!#FmVs!#3~P!#Fm-!#5p,8x!#3g<o!#<3JoO3S8y!#3d2yO!#3d&lO!zP?2^Q7MQ7!#bO18fs!#3j,s!#3j;s!#3j,sO1Q8vO!#3j:!%pH$!s0$!#3j6rO2S8zQ1<fr!#3H%{O2S8|!sK0q!ta$fq!sH&}O2S8!%,@/!yV$90Q8o!tT0R!#Gh$4fn!#3j,!#T/$!#gI'7!tK$g!#3j&91!s;$OQ!#G3'!}l5!#Qy$!zZ%`!z2,a!}PH!#rq/!}P1]O3S9!tt$<Q92!}PD!sU$3!wN%93!wJ2!}P+!'8>%8u!}P4r!}P;^!#Fn'pO!#Fn:o!}J@!t8&!}G-s!}G%9!%q;=p!#FnYP!}_7t!}aQ!#Fn0!#3R,9!%q==p!}aKpO3S95!}a295O!}a'jO2!s$S!}t$k!}}$!#Nw$!zp4!#Nx$!wt%b!wO,c!#F^C9!%,Q$!#:9/!zg1_O3S9!$MZ%9!$MZ&S98Q!zj<!sX$9!zj&!#e+&qO2S9:!sb%!&RY'!se+q!se3!'3~$Q9<!{04t!{0;`O3S9!%lc&rO2S9!%lc,S9!$EM$!#:H,!{9>!$KH$9@!{<0u!{<&A!{<=r!#F^,9!$J-$!#9`Gvfu!{'OOKS9C!#F^:oO!}E09A!{:=!t}$S9D!{=GrO3S9E!{=3E!{=+v!vQ%!%A59!x\18fu!#9p,u!#9p;u!#9p,uO1Q9!'r28p+01!%kK$!s0$!#9p6!%HU$ft!#YS&9G!sE0!#AX$fs!#9j$9HO2S9I!t\/!z}%JQ8}!tN0R!#G]$4fp!#9j-!#ea$!t0'8HQ!#zP$!#9j%KQ13Q!$/u$!~+A!}Q/!|}%!|G%!{0%!yu=!#667RQ9CO5O4Q!x\+9!%F$Q!t|'!u&4!vB+dO2Q8Z!v?&!|t$c!|L,d!#;wG!&0W-!#461!~=$!%8Y$Q9L!#;wC!sU$!&Ep$Q9MQ9!%nx79!%nx%9!%nx4u!#3m:aO3S9!'f6%fsO2S9O!#;}9r!#3j?qO!x}$P!#3j/v!#3j%Q!#3j<s!#FIVw!#3iP!#FI,!#5[-9Q!#3R<s!#;fJsO3S9R!#3O2!}v$mO2Q8G!zA>2^Q7wQ7!#:L18fw!#3U,w!#3U;w!#3U,wO1Q9OO!#3U:!%nl$!s0$!#3U6v!t<$fv!#3U'S!sE0!#Be$fu!#3U%TO2S9!%mL/!yN%VQ9H!tN0Rfr!tF$fr!#3U-pQ!#3['13Q8TQ!#sk$!#3U%WQ13Q!$/O$!#SW%!#3a38!'V},d!z&,e!}HG7!$8R=!{p$!$9d$Q9X!}HD!sU$!%DU$Q9Y!wD2!}H+!%89%9N!}H4v!}H;b!#FA'tO!#FA:s!}B@r!t8%!}?-w!}?&Z!}?=t!#FAYT!}W7x!}YQ!#FA/!#3J-9Z!}Y=t!}YKtO3S9[!}Y3[O!}Y'EO2!s$S!}n$u!}w$!zj49!#My,f!wI,g!#F;D\Q!#9|3!za1cO3S9!%AV$Q9]!#F;'^!zd=!sX$_!zd&_!yn&uO2S9!$l8$9a!zq3!zJ0!se$!#Xo%9!#Xo4x!{&;dO3S9!&UK&vO2S9!&UK,S9e!{30u!{3@!{k$S9f!{60y!{6&g!{6=v!#F;-h!{9;!zy5zfy!z}OOKS9i!#F;:sO!}?09g!{4=!t}$S9j!{7GvO3S9k!{73k!{7+!&7N$9!#Y<7!xZ18fy!#9b,y!#9b;y!#9b,yO1Q!yT%!sL-!#9b+!%iK$!s0$!#9b6x!t<$fx!#9b'!#el0w!sE%w!#9b%nO2S9!'NP0!z{$pQ9T!tN0R!#G:$4ft!#9b-~Q!#9h'13Q8qQ!#yi$!#9b%!$,-$EQ!#YO+!~&:!}O/!|{%!|E%!{-%!ys=!#6-7VQ9i!#F9$!xZ'9!#^,?!s$5!tv'!t|-!v<+!$Q_+!#e]1g!|K,h!#;pG!&Mu=!~<$!'9I%9r!#;pC!sU$!&9t$Q9sQ9!&W\79!&W\%9!&W\4y!#3l:eO3S9t!#3l%wO2S9u!#;v9v!#3i?!$6p$9!':>0z!#3i%!':>=w!#F:V{!#3hP!#F:-!#5Z,9!'9~=w!#;_JwO3S9x!#3N2!}X$mO2Q8p!z@<2^Q8CQ8!#B+18f{!#3T,{!#3T;{!#3T,{O1Q9uO!#3T:!%m5$!s0$!#3T6!'c0$fz!#35%yO2S9z!sH0!s9${Q1<fy!sK&|O2S9}!tb/!yR%~Q9n!tT0R!#G?$4fv!#3Z,!#SO$!#fA'90Q!#sH$!#3Z$:!w8$!$-j$!#S?%!#3f3!#S9$!zV%h!z-,i!}LH!$\D/!}L1eO3S:!wE&:1!}LD!sU$!sH$4Q:2!wJ2!}L+!%x?%9t!}L4z!}L;f!#F>'xO!#F>:w!}F@!#g4%!}C-{!}C%:3!}C=x!#F>YX!}[7|!}]Q!#F>0!#3N,:3!}]=x!}]KxO3S:4!}]2:4O!}]'mO2!s$S!}t$R!}}$!zd-!#N<$!wh%j!wC,k!#F8C:5Q!#:%3!z[1gO3S:!'p6$Q:6!#F8&:7!z^=!sX$!+RB%:!%4'&yO2S:9!sb%:!zk3!zD0!se$!&T&%:;!z|4|!z|;hO3S:!$=5$AfzO2S:=!#F8,:>!{,0y!{,@!{e$S:!&S50}!{0&!&S5=z!#F8,:A!{3;!zs5~f}!zwOOKS:B!#F8:wO!}90:!&SM=!t}$S:C!{1GzO3S:!'4k2:!'4k'8!&eC$:!#NP5!xX18f}!#9`,}!#9`;}!#9`,}O1Q:9O!#9`:!%gm$!s0$!#9`6!$\m$f|!#F6&:F!sE0!%Ew$f{!#9Z$:GO2S:!'5,0!zy$IQ9|!tN0R!#G7$4fx!#9Z-!#d_$!#f1&9JQ!#y8$!#9Z%JQ13Q!$-L$!#YD%!#9f3!~$%!}M/!|y%!|C%!{+%!yq=!#5~7ZQ:BO5O4Q!xX+:!#S?Q!tp'!$C-0l!vX%l!#F03k!|C,l!#;bG!+2'1h!~43!$A5%:K!#;bC!sU$!+sZ%:LQ:=O!#;b5:!#r3%:!#r34}!#3d:iO3S:!$?9$Af{O2S:N!#;h9z!#3a?yO!xx$O!#3a/~!#3a%!%kF={!#F0Up+01@!#3cP!#F3,!#5U-:!%k2={!#;TJ{O3S:!%k22:!%k2'9I!z;:2^Q8nQ8!'_E18!uT$!#3R+!s5&!#3U8!sR-4!s5,Q:NO!#3[:!%$Z$!s0$!#3[6!&s8$f~!#3['R!sE0!&3&$f}!#3[%SO2S:T!tb/!yY%UQ:!'%;2z!tF$fz!#3[-!up$!#f7'9VQ!#s%$!#3[%VQ13Q!$-:$!#S=%!#3g3!#S7$!z]%l!z5,m!}SG!$[A0!}S1!{{$!+M3%:!+M3C!sU%!+M2%:X!wD2!}S+!+Vw%:M!}S4~!}S;j!#F7'|O!#F7:{!}M@z!t8%!}J,!y9$!}M&Y!}M=|!#F:Y\!}e:A!}jT!#F@/!#3^-:Y!}j=|!}jK|O3S:Z!}j3ZO!}j'!#p3=!s$;!~'$l!~4$!zg$!#N8$!wk%n!z[,o!#F:D[Q!#:33!z^1kO3S:!$LA%:!$LA':!$LA=!sX$!$LA%:!$LA&}O2S:!$LA$:!$LA@!se$!$LA%:!$LA3!xO$!{&;lO3S:!$LD&~O2S:!$LD-:!$LD0}!{3@!#Bj%e!{63B!{6&!$LG=~!#F@-!$LGLp+01C!t1$!{'UOKS:!$LS;!+:E%!{:+!$LS=!u1$S:!$LSG~O3S:!$LS2:!$LS'9S!v`%!$GX3!xh18!uh$!#9y0B!#9y>B!#9y0BO1Q:!$LW<!zE%!s0$!#9y5!w/$!tH$!ym&!#:#%l!sK3@!sK+!+Aq$S:mO2S:!&SO/!{I%oQ:!+h?0R!#Gc$4f|!#:,-}Q!#:3'13Q9p!#yY%[O2S:pO2S:q!s>$GQ!#Yk+!#:<3!~S%!}x/!}L%!|n%!{T%:!$L`P^Q:!$L`$!xq+:!$L`R8!++Z0!$PY+!#F_1o!#4U+p!#<2G!#rx=!~V$!#ei%:!#eiD!sU$!#ei%:sQ:!$LH7:!#rW%:b!#416B!#41:mO3S:!#el%!yP&S:!#eo:~!#41?}O!zK$v!#412C!#41%!#er<!tG&!#FkWDp!#46[!#Fw-!#67,:!#f+<!tw7!#3w:!sR%3S:!#f22:!#f2'9o!zQ82^Q8zQ8{!y$18!ud$!#4$0D!#4$>D!#4$0DO1Q:!#f:<!%`H$!s0$!#4$9!+K?$!x@&!#4$%y!sK3B!sK+!'{L$S:zO2S:!uB0!vd&S:|Q:m!t]0R!#H3$4f~!#4',!#TI$!#g''9~!#sz%!#G2%!#4I$SQ!#T9+!#443!#T3$!{&%p!}~,q!}~H!$w7=!|K$!'>G%:~!}~DmO3S;!|b$4Q;0!wS2!}~+!#fC%:t!}~7C!}~;n!#G5&!{k$O!#G89!w@$!}{@~!tA%!}x1D!}x%;1!}x@A!#G>Y`!~8:!zt%p!~=Z!#GJ0!#4C,;1!~=@A!~=NAO3S;!,9n2;!v_$!~=$!#fjWzQ9HQ2^Q!#OK$!zs%r!zs,s!#GJC;!zv%~!zv=oO3S;!&OF%;!&OF&S;5!zy=!sX$6!zy&6!z$,BO2S;7!se%8!{13!z_0!sh$!%#S%;9!{B7E!{B;pO3S;:!tC,CO2S;;!#GP,;<!{K3B!{K?!xU'2S;=!{Q3F!{Q&>!{Q@C!#GY,;?!{T;!{<8G!t4$p!{F`OKS;@!#Ge9p!#:A%!}{-;>!{X@!uC$S;A!{[JCO3S;B!{[3B!{[+z!vx%C!{>2!y/08!u{$!#:j0F!#:j>F!#:j0FO1Q!z5%!sR-!#:j+!%g+$!s0$!#:j9!+Rx$!s0$!#:j&;D!sK3D!sK+!+cB%;EO2S;!%^C/p!{k'GQ:z!t]0Rp!#H|&!tX$A!#:p-TQ!#:v'13Q:I!#{8%!#:p$;!#;6$mQ!#[N+!#:|3!~{%!~H/!}t%!};%!{v%!zW=!#7,7bQ;@O5O4Q!xx+!x23!s$C!#4a/s!#4a+t!#<VG!'H%=!~_$!%4g%;!%4gD!sU$!%4g%;JQ;;O!#<V5;!+w&$Q;:!#4:6!+rZ;qO3S;K!#4:+!y,$L!#<\<C!#47B!+r`$;M!#472!+rc%;N!#47?D!#G\YHp!#49g!#Gh,!#6I-;N!#3w?D!#<QMDO3S;!%5B2;!%5B':!'#G5Q2^Q9pQ:!#C?18!un$!#3z0H!#3z>H!#3z0HO1Q;!%58<d!~H+d!#3z9!+pA$!s0$!#3z'P!sK3F!sK+!,%5$S;QO2S;!#h9,!#3z$!sA$SQ;EO!#3z3C!tX+!+pb-!#US$!#h`':U!#uX%!#3z%!s>$!$0\$!#UC%!#4-3:!#gx,t!~<,u!~<G!$]$0!~<1!|a$!&V5%;U!~<D!sU$!'?N%;V!wY2!~<+!#sE%;K!~<7!+o?;r!#Gl-!,Hr;!wF$!~6CC!tD%!~31!+oB%;W!~3@E!#GoYd!~K:Ip!~Pk!#G{/!#4b-;W!~P@E!~PNEO3S;X!~P3XO!~P'!'$3V!#]G$v!{T$Q2^!{'&v!{',w!#G|DYQ1!#qH,!{-6sO3S;!%uX%;!%uX';!%uX=!sX$!%uX%;\!z8,FO2S;!%u[$;!%u[@!sh$!%u[%;_!{R7I!{R;tO3S;`!tC,GO2S;!%ua-;b!{[3F!{[C!|A$S;c!{^3J!{^&d!{^@G!#G|-!%umLp+01K!t4$p!{SlOKS;f!#H0=!#9&%!{e+d!{e@!uO$S;g!{hJGO3S;!%vB2;!%vB':R!w+%!%iU/!y918!v,$!#;20J!#;2>J!#;20JO1Q;!%v><!%gv$!s0$!#;29!#C3$!s0$!#;2'j!sK3H!sK+!+x{$S;kO2S;!$A+/p!{u'mQ;QO!#;23E!tX+E!#;2-{Q!#;8'13Q:o!#}/%!#;2%!#;P$FQ!#\J+!#;>3!#\D$!~R/!}~%!}E%!|$%;!%vePfQ;!%ve$!xv+;!%veR!t^&!#uT=!~3$o!~n&o!#<:C!sU$!+bB%;pQ;!%u17;!%u1%;`!#3f6!+mN;uO3S;q!#3f+HO2S;r!#<@<G!#3cBFO!x+$s!#3c2!+mc%;t!#3c?H!#GPYLp!#3es!#G\-!#6%,;t!#3K?H!#<2MHO3S;u!#3H2uO!#3H&n!yq42^Q!$Yq0!yn1!x;$!$mP$Q;v!#:z'w!yq=!sX$!$;5$Q;xQ;r!sX%y!yt4!%5J$Q;q!yt7K!yt;vO3S;z!yt,IO2S;!,A}-;|!yw3H!ywCG!tq%}!yw3L!yw&~!yw@I!#:\,<!yzQMp!z#wOKS<1!z$,!|F-;~!z$@!u@$S<2!z'JIO3S<3!z'2<3!z'+!%MG$<4!z+-!yL08!ut$!#:K0L!#:K>L!#:K0LO1!yu&!sR-!#:K+!%h/$!s0$!#:K9!#JJ$!s0$!#:K&<5!sK3J!sK+!,$i%<6O2S<!$LB/p!#5=%<8Q;!%|r1p!#Og&!tX$G!#:K,!#\>$!#p0':|!#}P+!#:N$<9!s>$RQ!#N~'!#:Z4;!'F?,x!#FU+y!#NZG!~V$!~&%!}V%!|J%<!#KDPhQ<1O5O4Q!yO+!xa/!s$G!#40?vO3S<!#ZR%<:!#:xC!sU$!,{,%<;Q;!,@J7;!,@J%;z!#4&6!+v';wO3S<<!#4&+JO2S<=!#:x<I!#4#B!+v1$<>!#4#2!+v4%<?!#4#?J!#:xYNp!#4%y!#:~-!#6K,<?!#3|?J!#:~MJO3S<!&_+2<!&_+':{!yo22^Q9{Q9!#bA18p+01N!#4#0N!#4#>N!#4#0NO1Q<=O!#4#:j!~M+j!#4#9!$@E$!s0$!#4#'A!sK3L!sK+!,&1$S<BO2S<!'~~/!v^&S<DQ<!+H^0Rp!#H\&!tX$!+sx-!#\C$!#iE';G!#}O+!#4#%EQ13Q!$2|$!#\,%!#433!#\#$!#4#$z!#4#+{!#4#G!$en/!~M1!|r$!&\j%<!&\jD!sU$!&\j%<G!w\2!sX'<!$O&%<<!~M7!+sh;x!#[[-KO!#[[=J!~GC!&Sy%!~D1!+sk%<H!~D@K!#[[Yj!~\:Op!~a}!#[m/!#5,-<H!~a@K!~aNKO3S<I!~a3!{P$!~a$yO2!s$SQ9{Q9yQ!,5A/!zR/yO3S<!#>F$Q<J!#G'&<K!zU=!sX$!$VY%<L!y\,LO2S<!+WJ$<N!ze3!z;0!sh$!,yy%<O!zv7O!zv;zO3S<P!tC,MO2S<Q!#GI,<R!{#3L!{#C!{e$S<S!{&3P!{&&T!{&@M!#GI-U!{,;!zm8Q!t4$p!zw~OKS<V!#[9=!+tE1<T!{1@!ua$S<W!{4JMO3S<!#c{2<!#c{';!#8k%Y!zi+!yG08p+01P!#:g0P!#:g>P!#:g0PO1Q!zM%!sR-!#:g+!%i6$!s0$!#:g9!z_%!s0$!#:g'Z!sK3N!sK+!+}'%<[O2S<\!tn/p!|'']Q<BO!#:g3K!tX+K!#:g-lQ!#:m'13Q;S!#}L+!#:g%!~0$!$9c$!#[b%!#:s3!#[\$!#:g$|!#:g+}!#:gF!#HX$!~g%!~-%!|i%!{J=!#7Q7lQ<V!#Gh$!yM'!x_,!s$IQ!#4;>!~n$!%8+%<_Q<!+l}/!#;j'!'<=$Q<P!#3r6!+sV;{O3S<!#gs,NO2S<a!#;p<M!#3oB!+s\$<b!#3o2!+s_%<c!#3o?N!#G9Y!y{$!#3q~f{fz!#GE,!#6G-<c!#3W?N!#;bMNO3S<d!#3T2dO!#3T&R!yJ0!,1$+h!x@3eO2S<f!x~$e!x~$S<g!yw18p+01R!#4%0R!#4%>R!#4%0RO1Q<aO!#4%:n!~O+n!#4%9!+qw$!s0$!#4%'h!sK3P!sK+!,$8$S<iO2S<!&{B/!w'&S<kQ<[O!#4%3M!tX+!+rJ-!#UV$!#i%';m!#}S+!#4%%!#4J$DQ!#U@+!#453!#U7$!#4%$~!{T0!+r6G!#}j'<fQ<gO!#GL=!xB$m!wE%<m!w>2!~`+!#fm%<!#fm7!+qp;|!#GL-OO!#GL=N!~ZC!#:$%!~W1!+qs%<n!~W@O!#GLYn!~o:!~t~!~t0!#GX0!#5L,<n!~t@O!~tNOO3S<o!~t3oO!~t'PO2!s$SQ!~{%!#3?/!xw$n!#3^%!zE8}O3S<!#n4%<p!yL,PO2S<!%[a$<r!zU3!z'0!sh$!%}q%<s!zf7S!zf;~O3S<!$WW,QO!zi-S<u!zl3P!zlC!&-[$<!$W]3T!zo&!$W]@Q!#G9-!,QlLp+01U!t4$p!zd~!zd/OKS<y!#GE=!+r11<!$XS@!um$S<z!zyJQO3S<!,R_2<!,R_';!'|+$<|!zT&!yN08p+01T!#:@0T!#:@>T!#:@0TO1Q<!&ep;2!$T>$!s0$!#:@9!+p^$!s0$!#:@'}!sK3R!sK+!+zj%<~O2S=0!tn/p!|2&=1Q<!+c}1p!#HS&4!s0$!#:@-CQ!#:F'13Q<8!#|a+!#:@$=!sM$!$9@$!#[Y%!#:L3!#[P$!{z+A!{O0B!#:CG!,]r=}O3S=!&^%%=!,Oq-!~d%!}J%<!,U2L!wS%<!,U5$!yz+!y4'!s$KQ!#424<!$YR%<!$YR7!+qn:p+!$`W$=4!#3|+RO2S=5!#;j<Q!#3|B!+qw$=6!#3|2!+qz%=7!#3|?R!#GFYVp!#3~~!#3~5!#GR-!#6`,=7!#3d?R!#;\MRO3S=!+rU2=!+rU'<7!y$-!#GP+o!xM69O2S=:Q14Q=9Q=5O2S=!,Q^2p+01V!#490V!#49>V!#490VO1!t#$O!#4982!~_'22!#499!$A\$!s0$!#49&=<!sK3TO2S==!sN&!+~c$S=>O2S=!'ET/!w/&S=@Q<~O!#4<3Q!t['1!+qA-!#UD$!#i3'<D!#vR+!#4<%AQ13Q!$2J$!#U-%!#4H3<!,HO+p!$E|$!{g-!+q>G!$gv0!#4</!x=+!+/6%=!+/61=:Q=!,VK,!si'=!$^M%=4!~y7U!~y>A!#G_-SO2S=C!~v=R!~vC!#U'%!~s1!+q+%=D!~s@S!#GbX22!#339Wp!#38~!#388!#Gn/!#5t-=D!#38?S!#38MSO3S=!&+<2=!&+<'<5O2!s$SQ!#3>$!#3]2AO3Q=C!#Gq+!zn+!yY2BO3S=!#p;%=F!z?7W!z?>C!z?/UO!#G5-=G!z?3T!z?C!%%=$=H!zB3X!zB&I!zB@U!#G5,=J!zE;!z,8Y!t4$p!z7~!z75OKS=K!#G;=!+pv1=I!zC@!us$S=L!zFJUO3S=M!zF3M!zF+!$hq$=!%?V2!#9~&X!#9~0X!#9~>X!#9~0!sR$!yH'TO2S=!&#4;2!'b_$!s0$!#:39WO2S=P!#8W%!+pB%=QO2S=R!sQ3!&cj$!s0$!sN&SO2S=!%@u/!tb+UQ=!-Ib1p!#H\&4!s0$!#:6-jQ!#:<'13Q<]!#|a+!#:6%V!s>$5Q!#Gs'!#:B4!#[2$!|9+E!{f0F!#:6F;!'F_<p!~F'!%A2%=!%A2C!sX+!%A5%=XQ!wn,!~8%!|q=!#8874Q=!#6^$!zb+=!'v/G!s$,Q!#3X4U!#3XB!+pe$=Y!#3X2!+ph%=Z!#3X?V!#FiYZp!#3Z~!#3Z8!#Fl,!#6?-=Z!#3=?V!#:ZMVO3S=!&$l2=!&$l'<\!wo+!#Z\/!#9$1DO3S=!%@r%=!%@r'=]!xF0Y!#9i=E!#9i-WO!#9i'S=!#;/18p+01Z!#4X0Z!#4X>Z!#4X0Z!#4X-VO2S=!%;B;26!~x'26!#4X9YO2S=`!~y&!+gD%=aO2S=b!sQ3XO2S=c!sQ&!+s?$S=dO2S=!+{{/!te+fQ=S!#4[4U!#4['!+px-!#Ul$!#i4'<k!#vU+!#4[%g!s>$AQ!#H:'!#4g4!#UM$!wt+!|i1!+pnG!$g{0!#4[3!y;$!+eI%=h!#4[F!sX$!-+q$Q=iQ!wq0=]Q=^!s4&!y{-V!#3CB!,\H%!uU1!+p#%=j!#3@?W!#G6Y6!#3X9[p!#3]~!#3]8!#G60!#6A,=j!#3Z?W!#3ZMWO3S=!&,72=!&,7'<ZO2!s$SQ!#3R1Z!#3R=FO3S=l!~D,!}0$m!#3X&Q2^!sp0X!yGC!,,C$=n!yJ3\!yJ&o!yJ@Y!#F>-p!yM;!y58]!t4$p!y?~!y?5OKS=q!#F>=!#3y%!yK+o!yK@!us$S=r!yNJYO3S=s!yN3s!yN+!'=d$=t!#3<28p+01\!#8b0\!#8b>\!#8b0\O1Q=mO!#8U:!%sL$!s0$!#8U9[O2S=u!#6s%!+c2%=vO2S=w!sQ3ZO2S=x!sQ&!+wl%=yO2S=!,Uu/p!zv'{Q=!-]%1p!zR%!#8U%W!#8U-?Q!#8['13Q=1!#{%+!#8U%!$NE$ZQ!#FY'!#8a4=!-7E+p!$Cf$!{Z-J!#8UG!&#L<p!}U'!+n~%=}!#8UF!sX$!%Bf$Q=~!wq2!s['=!%lx$Q=l!#RM6[!#36=G!#?b-YO!#zG1!}k=!#8:78Q=q!#G8$!{\'=tO2!s$OQ!#3,Q^p!#32~!#328!#En-!#5o3!+qN$!~w@Z!#9DMZO3S>0!~t2>!wd$mO2Q=0!vU&!#eb+!xN2HO3S>1O2S>!y7$>!&-[$S>!yV1!#3=$^!#3L0^!#3L>^!#3L0^!#E0-ZO2S>4O!#3Y::!}v'2:!#3Y9]O2S>5!}w&!+bk%>6O2S>7!sQ3!#HF$!s0$!sN&8O2S>9!u%/!tb+:Q=yO!#3V3Y!t^'1!+n1-!#SM$!#fc'=@!#t?+!#3V$>;Q13Q!$0+$!#S7%!#3b3=!%7%+p!$<U$!yA-!+n#G!$^Q0!#3V3!xM$!$NG%><!#3VF!sX$!/U1%>=Q!wn13Q>2Q>3O!#3F0]!#3F=IO3S>>!xj,!v:$!#3I-!#@G1!#?U@YO!#<P/!vF%!+n%%>!$ZV@[!#EvY:!#3`9_p!#3e~!#3e8!#Ev/!v<5X!v<1>!$[H@[!#3mM[O3S>!$[H2>!$[H'<!-O2QO2O2Q!#3w%>!$-}+!#7{Jap+01`p!wK~!wK5OKS>A!wB>!+k93p!%Z:$!zX$B!wO@]O2O3S>!&+%%S>D!wUD]O3S>!#jr2>!#jr'=<O2O2S>!#^]18!ta$!#7j0`!#7j>`!#7j0`!#7j-\O2S>GO!#7j:!,dY$!s0$!#7j9!%/m$!s0$!tP4!sH%^O2S>H!sK&!+t@$S>IO2S>!'3M/!t\+KQ>8O!#7d3[!tX'1[!#7d-eQ!#7j'13Q=U!#wg+!#7d%LQ13Q!$,P$!#V@%!#7p3!#V7$!#4l'M!xj0N!#7dG!,b61!#7d1JO3S>!%|\%>M!#7dF!sX$!/Ta%>NQ!wh1!s[+q!s[6!$XD%>!$XD7_!#80=K!#DP-]O!#8,=\!#8,B[!|S1>B!#7x?]!#7xY<Q>AO5O4Q!}%'Q>!&tOR!}ZF^O3S>P!}Z3PO!}Z'T!so$2^!slA_O3S>QO3S>R!so1!&0c'=RO2S>!%,{1!~:$b!~I1b!~I?b!~I1b!~I/!}>$TO!~I;>O!~I'>!~I:!%|]$!s0$!~I:`O2S>!}:'!+l7%>VO2S>W!t{/!t\&Q>IO!~F4]!tU'1]!~F/zQ!~L+13Q=f!#ow+[O2S>XO2S>Y!sA$<Q!#CV'!~U5!#P'$!{0+O!~I0!+ifG!$Yp0!~I4LO3S>!%?u%>Z!~IG!sX$!#54$Q>[Q!wh1!~I;!s[$!#hZ%>\!~I7a!~I>M!~I/_O!~I>^!~IC!%:M%!#;v0!+j1%>]!~V@_!~VZ>!#?59c!tI$p!#??~!#??3!#CPA\!v<1>]!#?#?!v/2>RQ>SO2!s$QQ!#3g1!#4;6`O!%,='=e!#4k%!sV?aO3S>^!sY&S>_Q!#lg-!#4U'd!#4U0d!#4U>d!#4U0d!#4U-`O2S>!&ir;2!+l7'2@!#4U9!&cl$!s0$!#4U9b!sH+!+l_%>a!tu1!tV&Q>!/1/0R!wl&!#4O%_!#4O,!#Q@$!#]v'={!#ok+!#;T%3Q!#}p$!#Q#%!#4U3!#Pv$!}0+Q!|`0R!#4IG!+VT<p+!$]v$>!&$>%>b!#4IF!sX$!/NL$Q>cQ!w\1!#4I:!s[$!+]A$Q>d!#4I6c!#4I=O!#4I-aO!#4I=`!#4IB!+b&1!vg%d!#4I%e!#4I?a!#4IY@!#4I9e!tI$p!#4S~!#4S3!#4IA!+p81>e!#4I?a!#Ps9>^!z9%!~s$O2!s$S!s^$zQ2^Q=uQ=!&Pk18p+01f!#3\0f!#3\>f!#3\0f!#3\-bO2S>fO!#3\:!+eP'2B!#3\9!+X+$!s0$!#3\9d!sH+!+ex$S>!$b51!tV&Q!#3t1R!w#&!#3\%a!#3\-JQ!#3b'13Q>:!#jr+!#3\+bQ!#AQ'!#3h4>!-'\+p!$1t$!{s-!+c2G!$ST0!#3\3PO3S>!#{7%>!#{7G!sX$!#{7%>iQ!w\1!#3\:!s[$!+<_$Q>j!#3\6e!#3\=Q!#3\-cO!#3\=b!#3\B!$f|%!#3\0!+cU%>k!#3\?c!#3\YB!#3\9g!tI$p!#3f~!#3f3!#3\A`!v<1>k!#3\?c!#]QMcO3S>!,nr2>!,nr'=wO2!s$SQ=uQ>8g018AS>m!z:-8p+01hO1O2S>n!#4'+h!#4'%S>oO!#4-6!sX&p!#41+h!#41-dO2S>qO2S>rO2S>!+bA-!#47+!t,$t!#4:%!+eb$S>uO2S>!+E0/p+01gO2S>w!~p&!+R6%>xO2S>!&8-3fO2S>z!sQ&!+fA%>{O2S>!%=3/!tt+}Q>!t+$!&-L-R!wx&S?0!#4X%cQ1VO2S?1O2S?!#4^$WQ!#4d'13Q>K!#kz+[O2S?3O2S?4Q13Q!#y'$!#O=%!#4p3!#O1$!}K+U!|{0V!#4dBS?!#x3$!$T#/!#4g3RO3S?6O2S?7Q1<Q?!&p@$S?8O2S?!#mn/!#4p3!sa$:O2S?;Q14Q?:Q!xF$?<O2S?!,:n'!#4y:!sd$>O2S??!tG$!#dh$S?@O2S?A!#4</g!#5&%S?B!#5,6S!#5,-!+P^$?!#b]&?DO2S?!$b`$!sx-d!#56%S?F!}{<!+\S1!w<%h!#59$?G!#59?eO2O3S?H!tS'!%t/$!#5?JD!#5?9i!tO$p!#5I~!#5I3!#5?$S?J!vE<!+j]1?G!#5B?!v8&K!v8'!#=-$!#5H>eO3S?MO3S?!%:K$!#5K&?!$Ks&S?OQ>7O2S?PO2S?QO2S?RO2S?SO2S?TO2S?UO2S?!}[$WO2S?XO2S?YO2S?ZO2S?!}J$\O2S?]O2S?^O2S?_O2S?`O2S?aO2S?bO2S?!~T$dO2S?eO2S?fO2Q>mQ>nQ>op!#j}'O4!s;$sQ?f!s/$pQ>!vE$!#|;%!sD%vQ?e!s/$tQ>up!#SR'!sD&yQ?d!s/$wQ>xp!$cR%!sA%|Q?c!s/$zQ>{f{fz!s>&~Q?b!s/$}Q>gfwfv!s>%?2Q?a!s/$0Q?1fsfr!sV&WQ?`!s/$UQ>Vfofn!s>&JQ?_!s/$HQ>Ifkfj!sn&4Q?^!s>$KQ?3fgff!s>%=wQ?]!s/$uQ=vfcfb!s>&zQ?\!s/$xQ=yf_f^!s>&bQ?[!s/$`Q=af[fZ!s>&eQ?Z!s/$cQ=dfWfV!s>&RQ?Y!s/$PQ=QfSfR!tv&YQ?X!s>$fQ>XfOfN!tv&5Q?WfM!s@$?Q?V!s/$=Q=>fIfH!sI&9Q?U!s/$7Q?8fEfD!s>&=Q?T!s/$;Q?<fAf@!s>&EQ?S!s/$AQ?D!s/$?Q?@f9f8O4Q?Bf=f0O1Q?Cf0i223H50pB2122i233H48pB0123!sq&IQ?RQ?Ff<!sY%Hf!sR&!sK%!sI$LQ?QQ?Jf8!sI%K!sI6NQ?Pf5!s1$OQ>7f!s<$>5Q>6f1f0O4!s$Ui243H49!t2$4i253H47!s3$5f0O5!tI%i263H46!s3$6!s=+5i273H44!s3$7!s=+6i283H40!s3$8f2O5i293H4!sD%9i2:3H4!uJ%:f3!s[&7i2;3H33!s3$;!s[%<3H4!s7%<!sr&1!sT&:!sM/=3H41!s7$=i2>3H3!w>%>!sT+8!sT/?3H3!uc%?i2@3H3!uL%@!sT+>!sT/A3H3!v+%Ai2B3H3!sJ%B!sT+@!sT&!us'Bi2C2H!ur%C!sj%D3H3!vB%Di2E3H3!t{%E!sj+;!sT/F3H3!v;%Fi2G3H2!t{%G!sT+E!sT/H3H3!t;%Hi2I3H2!t{%I!sT+G!sT/J3H!v'&Ji2K3H2!sJ%K!sT+I!sT/L3H2!v;%Li2M3H2!wR%M!sT+K!sT/N3H2!u\%Ni2O3H2!u\%O!sT+M!sT/P3H!{=&Pi2Q3H1!u\%Q!sT+O!sT/R3H2!u\%Ri2S3H1!u\%S!sT+Q!sT/T3H1!u\%Ti2U3H1!sJ%U!sT+S!sT/V3H1!u\%Vi2W3H1!u\%W!sT+U!sT/X3H1!u\%Xi2Y3H1!u\%Y!sT+W!sT/Z3H1!u\%Zi2[2H!u[%[!sS+Y!sS/\3H1!u[%\i2]2H!uZ%]!sS+[!sS/^2H!uY%^i2_2H!sH%_!sR+]!sR/`2H!uW%`i2a2H!u$%a!sR+_!sR&4O5i2b2H!uU%bi2c2H!v&%cf3O5i2d2H!uC%d!s+$1fc!sh&a!sh&0O!/S6$!0-S,!0-5$1MfFO!0Gy%fE!s0%!0-=-1Mf?!sF+=!sF&!$>[$Mf:!s@+9!s0+8!s0+7!s0+6!s^&!0-Y,1Mf3!s<&!0-]93:!s+$3!s+$4Q1Mf<O!0??U!-QE1!0Qn6Q38O4S?gO1S?!#V%%?h!#Zf8Q!sL%!#Uu%?i!#F^$!0Er6!sz%jO2S?kO!#Zv6Q1K!st&!,[Z%?!%M_/!0P|7!s{%m!vw'!0P|638!0K#3?!#W?%?j!uK5!0P|7!t5%!-~d%?!++m-!0P|8!tB-!0P|7!tb6!0P|5!tD%!&$6%?o!#\2,!0P|8!tD1]!sFB^!sFB_!sFB`!uLHa!uL:!+mA%?!&lq3!0P|638O!0P|,?!&m0G!0P|8!tq7!#Pv,!0Nw6!t~%qO3S?!&mc%?!&mcCQ!sV%!&md%?sQ!{Y1!#Px6!sY&!%0J%?!%0J3Q?!+[0:!0dgIdQ3IO5S?u!0PQ@?uO4S?vO!#_Z9!|B$!#_X<!0PQ6!t@$!#QX1!~&7?uO!0PQ%?!%>L<Q?v!#\s039!tW:{!tWF?!%<n<!t74!#Ob;!0P<6!y~$3S?!&nT2?!&nT'!0P<8!z^%O2!s$Se!#;,$i2e6g_strm!s6$ei2f5g_msg!s5$fi2g5g_err!s5$gi2h6g_seek!s6$hi2i6g_skip!s6$ii2j7g_reset!s7$ji2k:!t,$ategy!s:$ki2l7g_level!s7$li2m6g_pas!s[%mi2n5g_eof!s5$ni2o7g_star!sF%oi2p7g_again!s7$pi2q5g_how!s5$qi2r6g_jun!tt%ri2s8g_direc!sh%si2t5g_ou!s5%ti2u4g_!st&ui2v6g_wan!sD%vi2w6g_siz!vQ%wi2x!t}$th!s6$xi2y4g_f!#>v$yi2z6g_mod!sT%zi2{3g_x!s3${i2|!v^$l!uQ%|!0ZmPf0OHi2}1gn3000112}0101H112|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12ef1O1Q!1;;4!~y72f3O5O4ei2~2H!xk%~!s+$1i301!s7$!#I0%}o").
Qed.

(** With gz_ok's seek law, the position used is [x.pos + skip]. *)
Lemma wr_used_ok : forall (g : G), gz_ok g -> gz_used g = x_pos (g_x g) + g_skip g.
Proof.
  intros g H. unfold gz_used. rewrite (gz_ok_seek g H).
  destruct (Z.eqb_spec (g_skip g) 0) as [E|E]; cbn; lia.
Qed.

Theorem gz_write_ok :
  gz_write_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.
Proof.
  unfold gz_write_stmt, gz_contract, call_contract.
  intros g file Bf len buf Hlen Ebl Hbr Hmode Hroom Hfresh Hmsgok Houtok Hsrc Hrm.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv ([Hf Ha0] & Hbf & Ha1 & Ha2 & HspB & Hwr & HB0 & HB1) Hlo Hsp Hfc.
  subst a0 a1 a2. unfold gzio_pc.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst0. pose proof Hst0 as (Hlo0 & _ & _).
  pose proof (Hstk_nn FGz_init) as Hsi. pose proof (Hstk_nn FGz_comp) as Hsc. pose proof (Hstk_nn FGz_zero) as Hsz0.
  pose proof (Hcstk CMemcpy) as Hsm.
  assert (Hspm : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) <= bv_unsigned sp)
    by (rewrite sp_minus by lia; lia).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile _] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi.
  pose (WI := winv ra sp tp s0 s1 s2 s3 s4 s5 c s m lo file Bf buf g).
  pose (Q := gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
               (fun r0 : G * Z => owned dblocks iblocks (Some (fst r0)))
               (fun r0 s0' m0' a0' => res_w psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file
                                        r0 s0' m0' a0'
                                      /\ w_back g (fst r0) /\ gz_used (fst r0) <= gz_used g + len
                                      /\ (snd r0 = 0 \/ snd r0 = len) /\ g_direct (fst r0) = g_direct g
                                      /\ x_pos (g_x g) <= x_pos (g_x (fst r0))
                                      /\ ((s_ain (g_strm g) <> 0 -> in_off g = 0) ->
                                          s_ain (g_strm (fst r0)) <> 0 -> in_off (fst r0) = 0))).
  (* the epilogue at 0x17b94: a0 = s0, the saved registers back, the frame popped *)
  assert (EPI : forall gh st mm d r (ra' t0' t1' t2' s1' s2' s3' s4' s5' a0' a1' a2' a3' a4' a5' a6' a7'
                                      t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     WI d gh st mm -> frm0 fc' -> 0 <= d <= len -> (r = 0 \/ r = len) ->
     evt psegs (Q (gh, r) st)
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 r) s1' a0' a1' a2' a3' a4' a5'
                a6' a7' s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 97432) fc' None mm (seg_rom psegs))).
  { intros gh st mm d r ra' t0' t1' t2' s1' s2' s3' s4' s5' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
           F' fc' Hwi Hfc' Hd Hr.
    destruct Hwi as (Hwk & Henv' & Hfr' & [j FR'] & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk'
                     & Hbf').
    do 10 zstep.
    apply evt_done. unfold Q, gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc'|].
    split.
    { cbn [fst]. eapply (Lpop c st mm _ sp (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo s m _ Henv' Henv Hspm).
      rewrite sp_minus by lia. pose proof (stk_of_rw_cells psegs _ _ _ FR') as Hs'. cbn in Hs'.
      change (Z.of_nat 64) with 64 in Hs'.
      replace (bv_unsigned sp + -64 + 64) with (bv_unsigned sp) in Hs' by lia. exact Hs'. }
    split; [exact Hfr'|].
    split; [apply keeps_nil|].
    destruct Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hsin & Hswt).
    cbn [fst snd].
    split.
    { unfold res_w, res_int. cbn [fst snd].
      split; [split; [rewrite gzw_wz; reflexivity|]| split; [exact Hfresh'| split; [exact Hmsg'| exact Houtk']]].
      split.
      - split; [exact Efile| exact Hrel'].
      - intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| unfold GZ_STATE_SIZE; lia]]. }
    split; [unfold w_back; split; [rewrite Emode', Hmode; reflexivity| split; [exact Efd| split; [intros _ _; split; assumption| split; [exact Hsin| exact Hswt]]]]|].
    split; [lia|]. split; [exact Hr|]. split; [exact Edir| split; [exact Ep| exact Hfl]]. }
  (* a gz_comp(state, Z_NO_FLUSH) call from the body with the buffers allocated and the pending input in [in]:
     it succeeds (gz_comp_stmt2), back at [rpc] with nothing pending *)
  assert (CALLC : forall gh st mm d (rpc : Z) (B : Type) (Qb : B -> St -> machine_state -> Prop) (K : G * Z -> M St B)
                         (t0' t1' t2' s0' s2' s3' s4' s5' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                         (F' : bvmap 5 word) (fc' : bv 32),
     WI d gh st mm -> frm0 fc' -> s_ain (g_strm gh) < 2 ^ 31 -> g_size gh <> 0 ->
     (forall g3 st1 m1 (t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' : word)
             (F'' : bvmap 5 word) (fc'' : bv 32),
        WI d g3 st1 m1 -> frm0 fc'' -> s_ain (g_strm g3) = 0 -> g_size g3 = g_size gh ->
        implM psegs (K (g3, 0)) st1 Qb
          (MS (mkR (Z_to_bv 64 rpc) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0'' t1'' t2'' s0' (Z_to_bv 64 file)
                   (gzw 0) a1'' a2'' a3'' a4'' a5'' a6'' a7'' s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'')
              F'' (ret_pc (Z_to_bv 64 rpc)) fc'' None m1 (seg_rom psegs))) ->
     implM psegs (mbind (gz_comp gops gfuel gh Z_NO_FLUSH) K) st Qb
       (MS (mkR (Z_to_bv 64 rpc) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' s0' (Z_to_bv 64 file)
                (Z_to_bv 64 file) (Z_to_bv 64 0) a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6')
           F' (Z_to_bv 64 99740) fc' None mm (seg_rom psegs))).
  { intros gh st mm d rpc B Qb K t0' t1' t2' s0' s2' s3' s4' s5' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc'
           Hwi Hfc' Hain Hsz Hcont.
    pose proof Hwi as (Hwk & Henv' & Hfr' & [j FR'] & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk'
                       & Hbf').
    pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hsin & Hswt).
    eapply implM_bind.
    { pose proof (Hcomp gh file 0) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc] in HC.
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
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc'. }
    intros [g3 r] st1 ms1 Hpost1.
    destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                        F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
    subst ms1. cbn [fst snd] in Henv1, HR1.
    destruct HR1 as ([[Ea0 Hgzf1] [Hfresh1 [Hmsg1 Houtk1]]] & Hwb & Eu1 & Hr & Esz & Ep1 & Hain1 & Edir1 & Hnf1 & _).
    specialize (Hnf1 Hsz). subst r e0.
    pose proof Hgzf1 as [[Hfile1 Hrel1] Hok1]. destruct (Hok1 g3 eq_refl) as [Hgok1 _].
    destruct Hwb as (Emd3 & Efd3 & Hsr3 & Hsi3 & Hsw3).
    apply Hcont; [| exact Hfc1| exact (Hain1 eq_refl)| exact (Esz Hsz)].
    split.
    { split; [rewrite Edir1; exact Edir|]. split; [rewrite Ep1; exact Ep|]. split; [rewrite Eu1; exact Eu|].
      destruct (Hsr3 Hsr Hrr) as [Hs3 Hr3].
      split; [exact Hs3| split; [exact Hr3| split; [intros _ E; exfalso; exact (E (Hain1 eq_refl))|
        split; [intros Hi; exact (Hsi3 (Hsin Hi))| intros Hw; exact (Hsw3 (Hswt Hw))]]]]. }
    split; [exact Henv1|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H)))|].
    split.
    { exists j. apply (rw_cells_agree psegs mm m1 _ _ FR'). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
    split; [exact Hfile1|]. split; [rewrite Efd3; exact Efd|]. split; [rewrite Emd3; exact Emode'|].
    split; [exact Hrel1|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1|].
    split; [exact Houtk1|].
    apply (bytes_at_agree psegs mm m1 _ _ Hbf'). intros x Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
  (* the state block lies outside gz_write's frame *)
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss_all. cbn [owned gz_allocs] in Hss_all.
  pose proof Hss_all as Hssep. cbn [fp_of map] in Hssep.
  apply Forall_inv in Hssep. cbn [fst snd] in Hssep. rewrite <- Hfile in Hssep. unfold GZ_STATE_SIZE in Hssep.
  (* ... and below the stack, so below the caller's buffer *)
  pose proof (Hheap _ _ _ _ _ _ _ Henv) as Hhb. cbn [owned gz_allocs fp_of map] in Hhb.
  apply Forall_inv in Hhb. cbn [fst snd] in Hhb. rewrite <- Hfile in Hhb. unfold GZ_STATE_SIZE in Hhb.
  pose proof (Hstk_nn FGz_write) as Hsw.
  assert (HroomG : gz_used g + len <= POS_MAX) by (exact (Hroom g eq_refl)).
  (* the copy loop's results, as gz_write returns them *)
  pose (QW := fun (x : G * option Z) (st' : St) (ms' : machine_state) =>
                Q (fst x, match snd x with
                          | None => len
                          | Some lft => if negb (g_again (fst x) =? 0) then len - lft else 0
                          end) st' ms').
  (* the copy loop at 0x17a50: [d] bytes in, [len - d] left in s4; s2 = buf + d, s5 = -1 *)
  assert (COPY : forall n gh st mm d (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' t3' t4' t5' t6' : word)
                        (F' : bvmap 5 word) (fc' : bv 32),
     WI d gh st mm -> frm0 fc' -> g_size gh <> 0 -> 0 <= d < len -> len < g_size gh ->
     implM psegs (gz_wbuf_loop gops gfuel n gh (skipn (Z.to_nat d) buf) (len - d)) st QW
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len) (Z_to_bv 64 file)
                a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (Bf + d)) s3' (Z_to_bv 64 (len - d)) (Z_to_bv 64 (-1))
                s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 97108) fc' None mm (seg_rom psegs))).
  { induction n as [|n IH]; intros gh st mm d ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' t3' t4' t5' t6'
           F' fc' Hwi Hfc' Hsz Hd Hls.
    { cbn [gz_wbuf_loop]. rewrite gunr_munr. apply implM_unr. }
    pose proof Hwi as (Hwk & Henv' & Hfr' & [j FR'] & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk'
                       & Hbf').
    pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hsin & Hswt).
    pose proof Hok' as Hok''. gz_ok_parts Hok''.
    assert (Hxu : x_pos (g_x gh) <= gz_used g + d).
    { pose proof Eu as E. unfold gz_used in E at 1. destruct (g_seek gh =? 0); lia. }
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    cbn [gz_wbuf_loop].
    set (g1 := if s_ain (g_strm gh) =? 0 then set_src (SrcIn 0) gh else gh).
    pose proof Hfields as Hfields0.
    destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    destruct (F1 Hsz) as (pin & Epin & Einp).
    assert (Hdl : zlen (b_data (g_in gh)) = 2 * g_size gh) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
    unfold implM. apply impl_from_evt.
    zstep. rewrite zx32_wz by lia. zstep.
    match goal with |- evt _ ?P _ => set (PR := P) end.
    (* both arms meet at 0x17a70: in in a0, avail_in in a1, next_in in a2 *)
    assert (JN : forall mm1 (a1v a2v : word),
        WI d g1 st mm1 -> s_src (g_strm g1) = SrcIn (in_off g1) -> 0 <= in_off g1 ->
        in_off g1 + s_ain (g_strm g1) <= g_size gh ->
        bytes_at psegs mm1 (file + 136) (le8 (Z_to_bv 64 (inp + in_off g1))) ->
        a1v = Z_to_bv 64 (s_ain (g_strm g1)) -> a2v = Z_to_bv 64 (inp + in_off g1) ->
        evt psegs PR
          (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len) (Z_to_bv 64 file)
                   (Z_to_bv 64 inp) a1v a2v a3' a4' a5' a6' a7' (Z_to_bv 64 (Bf + d)) s3' (Z_to_bv 64 (len - d))
                   (Z_to_bv 64 (-1)) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
              F' (Z_to_bv 64 97140) fc' None mm1 (seg_rom psegs))).
    { intros mm1 a1v a2v Hwi1 Esrc1 Hoff1 Hroom1 Hnicell Ea1 Ea2. subst a1v a2v. subst PR.
      pose proof Hwi1 as (Hwk1 & Henv1 & Hfr1 & [j1 FR1] & Efile1 & Efd1 & Emode1 & Hrel1 & Hok1 & Hfresh1 & Hmsg1
                          & Houtk1 & Hbf1).
      assert (Esz1 : g_size g1 = g_size gh) by (unfold g1; destruct (s_ain (g_strm gh) =? 0); reflexivity).
      assert (Ein1 : g_in g1 = g_in gh) by (unfold g1; destruct (s_ain (g_strm gh) =? 0); reflexivity).
      assert (Ea_1 : s_ain (g_strm g1) = s_ain (g_strm gh)) by (unfold g1; destruct (s_ain (g_strm gh) =? 0); reflexivity).
      assert (Ep_1 : x_pos (g_x g1) = x_pos (g_x gh)) by (unfold g1; destruct (s_ain (g_strm gh) =? 0); reflexivity).
      pose proof Hrel1 as Hrel1'.
      destruct Hrel1' as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1
                          & ao1 & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
      unfold gz_head in Hhead1. unfold GZ_OFF_STRM, zs_head in Hzs1.
      assert (Einp1 : inp1 = inp).
      { destruct Hfields1 as (G1 & _). destruct (G1 ltac:(rewrite Esz1; exact Hsz)) as (p & Epp & Ei).
        rewrite Ein1, Epin in Epp. inversion Epp; subst p. rewrite Ei, Einp. reflexivity. }
      subst inp1.
      clear Hhead Hzs.
      assert (Hin_r : 0 < inp /\ inp + 2 * g_size gh < 2 ^ 63).
      { pose proof Hrng as R. unfold gz_fp, gz_allocs, fp_of in R. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in R.
        cbn [map fst snd] in R. apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
        rewrite <- Einp, Hdl in R. lia. }
      pose proof (Hain) as Hain_.
      rewrite <- Ea_1 in Hain_.
      set (have := in_off g1 + s_ain (g_strm g1)) in *.
      assert (Hhv : 0 <= have <= g_size gh) by (unfold have; lia).
      zstep. rewrite Esz1, sx32_wz by lia. zstep. zstep. zstep.
      assert (Ehv : bv_swrap 32 (inp + in_off g1 + s_ain (g_strm g1) - inp) = have).
      { replace (inp + in_off g1 + s_ain (g_strm g1) - inp) with have by (unfold have; lia).
        apply swrap32_id. lia. }
      rewrite Ehv. rewrite (Z.mod_small have) by lia. rewrite (swrap32_id (g_size gh - have)) by lia.
      zstep. zstep. zstep. rewrite (Z.mod_small (g_size gh - have) 4294967296) by lia.
      set (copy := (g_size gh - have) `min` (len - d)) in *.
      assert (Hcp : 0 <= copy <= len - d /\ copy <= g_size gh - have).
      { unfold copy. destruct (Z.min_spec (g_size gh - have) (len - d)) as [[E1 E2]|[E1 E2]]; rewrite E2; lia. }
      match goal with |- evt _ ?P _ => set (PR2 := P) end.
      (* both arms of [copy = min(size - have, len)] meet at 0x17a94 with copy in s3 *)
      assert (JN2 : forall s3v, s3v = Z_to_bv 64 copy ->
                    evt psegs PR2
                      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len)
                               (Z_to_bv 64 file) (Z_to_bv 64 inp) (Z_to_bv 64 have) (Z_to_bv 64 (g_size gh - have))
                               (Z_to_bv 64 (g_size gh - have)) a4' a5' a6' a7' (Z_to_bv 64 (Bf + d)) s3v
                               (Z_to_bv 64 (len - d)) (Z_to_bv 64 (-1)) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F' (Z_to_bv 64 97176) fc' None mm1 (seg_rom psegs))).
      { intros s3v Es3v. subst s3v PR2.
        (* next_in's cell holds in + offset *)
        assert (Eni1 : Z_to_bv 64 ni1 = Z_to_bv 64 (inp + in_off g1)).
        { apply (le8_bytes_unique mm1 (file + 136)); [| exact Hnicell].
          pose proof (rw_cells_bytes_at psegs _ _ _ Hzs1) as Hb. cbn [cells_bytes cbytes] in Hb.
          apply bytes_at_app in Hb. exact (proj1 Hb). }
        rewrite Eni1 in Hzs1.
        (* [in] split around [have, have + copy) *)
        set (bs := lsub (skipn (Z.to_nat d) buf) 0 copy) in *.
        assert (Ebs : zlen bs = copy).
        { unfold bs, lsub, zlen. rewrite length_firstn, !length_skipn. change (Z.to_nat 0) with 0%nat.
          pose proof Ebl as Ebl'. unfold zlen in Ebl'. lia. }
        set (data := b_data (g_in g1)) in *.
        assert (Edata : zlen data = 2 * g_size gh) by (unfold data; rewrite Ein1; exact Hdl).
        pose proof Hmem1 as Hm1. destruct Hm1 as (Hin1 & _). specialize (Hin1 ltac:(rewrite Esz1; exact Hsz)).
        fold data in Hin1.
        rewrite <- (firstn_skipn (Z.to_nat have) data) in Hin1.
        unfold gz_bytes in Hin1. rewrite map_app in Hin1. apply u8arr_app in Hin1. destruct Hin1 as [HinA HinR].
        rewrite length_map, length_firstn in HinR.
        replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat have) (length data))) with (inp + have) in HinR
          by (unfold zlen in Edata; lia).
        rewrite <- (firstn_skipn (Z.to_nat copy) (skipn (Z.to_nat have) data)) in HinR.
        rewrite map_app in HinR. apply u8arr_app in HinR. destruct HinR as [HinB HinC].
        rewrite length_map, length_firstn, length_skipn in HinC.
        replace (inp + have + Z.of_nat (Init.Nat.min (Z.to_nat copy) (length data - Z.to_nat have)))
          with (inp + have + copy) in HinC by (unfold zlen in Edata; lia).
        set (old := map (Z_to_bv 8) (firstn (Z.to_nat copy) (skipn (Z.to_nat have) data))) in *.
        assert (Eold : Z.of_nat (length old) = zlen bs).
        { rewrite Ebs. unfold old. rewrite length_map, length_firstn, length_skipn. unfold zlen in Edata. lia. }
        (* everything the gz layer owns lies below the stack, so below the caller's buffer *)
        pose proof (Hheap _ _ _ _ _ _ _ Henv1) as Hhb1.
        change (owned dblocks iblocks (Some g1)) with ((g_self g1, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g1) in Hhb1.
        rewrite (zf_owned_split _ _ g1 pin ltac:(rewrite Esz1; exact Hsz) ltac:(rewrite Ein1; exact Epin)) in Hhb1.
        cbn [fp_of map fst snd] in Hhb1. apply Forall_inv_tail in Hhb1. apply Forall_inv in Hhb1. cbn [fst snd] in Hhb1.
        fold data in Hhb1. rewrite <- Einp in Hhb1.
        zstep. zstep. rewrite (Z.mod_small have 4294967296) by lia. zstep. zstep. zstep. zstep. ileave.
        (* memcpy(in + have, buf + d, copy): no step of the model *)
        lazymatch goal with |- implM _ ?Mo _ _ _ => refine (implM_pure tt (fun _ => Mo) st QW _ _) end.
        pose proof Henv1 as HenvM.
        change (owned dblocks iblocks (Some g1)) with ((g_self g1, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g1) in HenvM.
        rewrite (zf_owned_split _ _ g1 pin ltac:(rewrite Esz1; exact Hsz) ltac:(rewrite Ein1; exact Epin)) in HenvM.
        fold data in HenvM.
        eapply implM_bind.
        { pose proof (Hmemcpy [(g_self g1, GZ_STATE_SIZE)] (zf_rest dblocks iblocks g1) pin (zlen data) have (Bf + d)
                        bs old ltac:(lia) ltac:(rewrite Ebs; lia) Eold) as HM.
          unfold call_contract in HM. cbn [gzio_callee_pc] in HM.
          eapply HM.
          - exact HenvM.
          - split; [rewrite <- Einp; reflexivity|]. split; [reflexivity|]. split; [rewrite Ebs; reflexivity|].
            split; [lia|]. split; [rewrite Edata; lia|].
            split; [rewrite <- Einp; exact HinB|].
            split; [exact (bytes_at_lsub mm1 Bf buf d copy Hbf1 ltac:(lia) ltac:(lia) ltac:(rewrite Ebl; lia))|].
            right. rewrite <- Einp, Ebs. lia.
          - rewrite sp_minus by lia. lia.
          - rewrite sp_minus by lia. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
            rewrite Z.mod_add by lia. exact Hsp.
          - exact Hfc'. }
        intros [] st2 ms2 Hpost2.
        destruct Hpost2 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                            FF2 & fc2 & m2 & Ems & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR2).
        subst ms2. destruct HR2 as [Ea0 Hcp2].
        replace (ret_pc (Z_to_bv 64 97200)) with (Z_to_bv 64 97200) by (apply bv_eq; vm_compute; reflexivity).
        cbv beta.
        (* what memcpy kept: the state block, [in] around the copy, gz_write's frame, the caller's buffer *)
        assert (Hblk2 : agree_on mm1 m2 file GZ_STATE_SIZE).
        { eapply keeps_agree_iv; [exact Hkp2| right; right; left; reflexivity| cbn [fst snd]; rewrite <- Efile1; lia|].
          cbn [fst snd]. rewrite <- Efile1. lia. }
        pose proof (rw_cells_agree psegs mm1 m2 _ _ Hhead1
                      ltac:(intros x Hx; apply Hblk2; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as Hhead2.
        pose proof (rw_cells_agree psegs mm1 m2 _ _ Hzs1
                      ltac:(intros x Hx; apply Hblk2; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as Hzs2.
        assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -64) [CB 8 j1; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { apply (rw_cells_agree psegs mm1 m2 _ _ FR1). intros x Hx. cbn in Hx.
          apply (Labove _ _ _ _ _ _ _ x Hfr2); [rewrite sp_minus by lia; lia| exact I]. }
        assert (Hbf2 : bytes_at psegs m2 Bf (gz_bytes buf)).
        { apply (bytes_at_agree psegs mm1 m2 _ _ Hbf1). intros x Hx.
          apply (Labove _ _ _ _ _ _ _ x Hfr2); [rewrite sp_minus by lia; lia| exact I]. }
        assert (Hin2 : u8arr psegs m2 inp (gz_bytes (lput data have bs))).
        { assert (Elp : lput data have bs
                        = firstn (Z.to_nat have) data ++ bs ++ skipn (Z.to_nat copy) (skipn (Z.to_nat have) data)).
          { unfold lput. f_equal. f_equal. rewrite skipn_skipn. f_equal. unfold zlen in Ebs. lia. }
          rewrite Elp. unfold gz_bytes. rewrite !map_app.
          apply (proj2 (u8arr_app _ _ _ _)). split.
          - apply (u8arr_agree psegs mm1 m2 _ _ HinA).
            eapply keeps_agree_iv; [exact Hkp2| left; reflexivity| rewrite <- Einp; lia|].
            rewrite length_map, length_firstn. unfold zlen in Edata. rewrite <- Einp. lia.
          - rewrite length_map, length_firstn.
            replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat have) (length data))) with (inp + have)
              by (unfold zlen in Edata; lia).
            apply (proj2 (u8arr_app _ _ _ _)). split.
            + rewrite Einp. exact Hcp2.
            + rewrite length_map. change (Z.of_nat (length bs)) with (zlen bs). rewrite Ebs.
              apply (u8arr_agree psegs mm1 m2 _ _ HinC).
              eapply keeps_agree_iv; [exact Hkp2| right; left; reflexivity| rewrite <- Einp, Ebs; lia|].
              rewrite length_map, !length_skipn. unfold zlen in Edata |- *. rewrite <- Einp. lia. }
        clear Hhead1 Hzs1 FR1 Hbf1 HinA HinB HinC Hcp2.
        pose proof (Lmi _ _ _ _ _ _ _ Henv2) as Hmi2.
        pose proof (keep_intro _ Hin2) as KHin2. pose proof (keep_intro _ Hbf2) as KHbf2. clear Hin2 Hbf2.
        pose proof (munch_refl [(file, file + 184)] m2) as MUs. pose proof (wmono_refl psegs m2) as WMs.
        unfold implM. apply impl_from_evt.
        zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. zstep. zstep. zstep.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m3 end.
        zstep.
        replace (copy + x_pos (g_x g1)) with (x_pos (g_x g1) + copy) in Hhead2 by lia.
        (* the handle is [g2] now: the copy in [in], avail_in and x.pos [copy] further *)
        set (g2 := set_pos (x_pos (g_x g1) + copy) (set_ain (s_ain (g_strm g1) + copy) (set_inb (lput data have bs) g1))).
        unfold keep in KHin2, KHbf2.
        assert (Elen : zlen (lput data have bs) = zlen data) by (apply lput_len; [lia| rewrite Ebs; lia]).
        assert (Hsep_in1 : file + 248 <= inp \/ inp + 2 * g_size gh <= file).
        { pose proof Hdisj1 as D. unfold gz_fp, gz_allocs, fp_of in D.
          rewrite (zf_owned_split _ _ g1 pin ltac:(rewrite Esz1; exact Hsz) ltac:(rewrite Ein1; exact Epin)) in D.
          cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
          rewrite <- Efile1, <- Einp in D1. unfold GZ_STATE_SIZE in D1. fold data in D1. rewrite Edata in D1. lia. }
        assert (Hin3 : u8arr psegs m3 inp (gz_bytes (lput data have bs))).
        { eapply u8arr_transport; [exact KHin2| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
          split; [| exact I]. unfold zlen in Elen, Edata. clear - Elen Edata Hsep_in1. lia. }
        assert (Hbf3 : bytes_at psegs m3 Bf (gz_bytes buf)).
        { eapply bytes_at_transport; [exact KHbf2| exact MUs|]. cbn. split; [| exact I].
          unfold gz_bytes. rewrite length_map. change (Z.of_nat (length buf)) with (zlen buf). lia. }
        assert (Hrel3 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m3 file g2).
        { rewrite Efile1.
          eapply (gz_rel_zin psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                   mm1 m3 g1 g2 nxt1 inp outp1 start1 skip1 ni1 (inp + in_off g1) no1 ti1 to1 how1 eof1 past1 rst1 ao1
                   pad01 pad11 p11 p21 nxt1 start1 skip1 no1 how1 eof1 past1 rst1 ao1).
          - rewrite Esz1. exact Hsz.
          - exact Hfields1.
          - exact Hmem1.
          - rewrite <- Efile1. exact Hz1.
          - exact Hdisj1.
          - exact Hrng1.
          - apply (keeps_trans psegs _ mm1 m2 m3).
            + eapply keeps_sub; [exact Hkp2|]. apply not_outside_sub. apply Forall_cons.
              * exists (addr (g_self g1), addr (g_self g1) + GZ_STATE_SIZE). split; [right; right; left; reflexivity|].
                cbn [fst snd]. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB. lia.
              * apply Forall_forall. intros iv Hiv. exists iv. split; [| lia]. right. right. right. exact Hiv.
            + eapply zf_hzin_keeps; [rewrite Esz1; exact Hsz| rewrite Ein1; exact Epin| exact Hdisj1| | exact WMs].
              eapply munch_weaken; [| exact MUs]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
              rewrite <- Efile1 in Hx. split; [lia| exact I].
          - rewrite <- Efile1. exact Hhead2.
          - rewrite <- Efile1. exact Hzs2.
          - destruct Hfields1 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
            refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj _ (conj (proj1 H8) _)))))))).
            + intros _. change (s_src (g_strm g2)) with (s_src (g_strm g1)). rewrite Esrc1. reflexivity.
            + (* next_in stays at in + offset, the copy after the pending input *)
              intros _. split.
              * intros _. change (s_src (g_strm g2)) with (s_src (g_strm g1)). rewrite Esrc1. left.
                split; [reflexivity|]. change (b_data (g_in g2)) with (lput data have bs). rewrite Elen, Edata.
                unfold have in Hcp. lia.
              * intros Hs0. exfalso. change (g_size g2) with (g_size g1) in Hs0. rewrite Esz1 in Hs0. exact (Hsz Hs0).
          - exact Hin3.
          - intros _. exists (in_off g1). split; [change (s_src (g_strm g2)) with (s_src (g_strm g1)); exact Esrc1|].
            split; [exact Hoff1|]. change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + copy).
            change (b_data (g_in g2)) with (lput data have bs). rewrite Elen, Edata. unfold have in Hcp. lia.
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
                          (fp_of addr ([(g_self g1, GZ_STATE_SIZE)] ++ (pin, zlen data) :: zf_rest dblocks iblocks g1)))
          by (left; cbn; rewrite Efile1; reflexivity).
        destruct (Lown c st2 m2 m3 _ (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo Henv2) as [Henv3 Hf3].
        { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
          pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
        { exact WMs. }
        { exact Hmi2. }
        assert (Eown : owned dblocks iblocks (Some g2)
                       = [(g_self g1, GZ_STATE_SIZE)] ++ (pin, zlen data) :: zf_rest dblocks iblocks g1).
        { change (owned dblocks iblocks (Some g2)) with ((g_self g2, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g2).
          rewrite (zf_owned_split _ _ g2 pin ltac:(change (g_size g2) with (g_size g1); rewrite Esz1; exact Hsz)
                     ltac:(change (b_ptr (g_in g2)) with (b_ptr (g_in g1)); rewrite Ein1; exact Epin)).
          replace (zlen (b_data (g_in g2))) with (zlen data) by exact (eq_sym Elen). reflexivity. }
        pose proof Hwk1 as (Edir1 & Ep1 & Eu1 & Hsr1 & Hrr1 & Hfl1 & Hsin1 & Hswt1).
        assert (Hwi3 : WI (d + copy) g2 st2 m3).
        { split.
          { split; [exact Edir1|]. split; [cbn; lia|]. split; [unfold gz_used in Eu1 |- *; cbn; lia|].
            split; [intros _; exists (in_off g1); change (s_src (g_strm g2)) with (s_src (g_strm g1)); exact Esrc1|].
            split.
            { intros _ _. change (in_off g2) with (in_off g1).
              change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + copy).
              change (g_size g2) with (g_size g1). rewrite Esz1. unfold have in Hcp. lia. }
            (* the copy lands after the pending input, which starts at [in] (or there was none) *)
            split.
            { intros Hfg _. change (in_off g2) with (in_off g1).
              destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [Z0|Z0].
              - unfold g1. rewrite Z0. reflexivity.
              - rewrite <- Ea_1 in Z0. exact (Hfl1 Hfg Z0). }
            split; [intros _; exists (in_off g1); change (s_src (g_strm g2)) with (s_src (g_strm g1)); exact Esrc1|].
            exact Hswt1. }
          split; [rewrite Eown; exact Henv3|].
          split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Ltrans _ _ _ _ _ _ _ _ _
                           (Lmono _ _ _ _ _ _ _ [] [] Hfr2 Hspm (fun x H => H))
                           (Lmono _ _ _ _ _ _ _ [] [] Hf3 Hspm (fun x H => H))))|].
          split; [exists j1; exact FR2|].
          split; [exact Efile1|]. split; [exact Efd1|]. split; [exact Emode1|].
          split; [exact Hrel3|].
          split; [apply wr_ok_cp; [exact Hok1| exact Elen| lia| rewrite Ep_1; lia]|].
          split; [split; [intros E; exfalso; change (g_size g2) with (g_size g1) in E; rewrite Esz1 in E; exact (Hsz E)
                         | exact (proj2 Hfresh1)]|].
          split; [exact Hmsg1|]. split; [exact Houtk1| exact Hbf3]. }
        destruct (Z.eq_dec (len - d - copy) 0) as [E0|N0].
        + (* all of buf in: len *)
          rewrite E0. first [if_lit | idtac]. ileave.
          change (0 =? 0) with true. cbv iota.
          rewrite gret_mret. apply implM_ret. unfold QW. cbn [fst snd].
          apply (EPI g2 st2 m3 (d + copy) len); [exact Hwi3| exact Hfc2| lia| right; reflexivity].
        + (* [in] full: compress it, then the next round *)
          brf Kz; [exfalso; exact (N0 Kz)|].
          zstep. zstep. zstep. zstep. ileave.
          rewrite (proj2 (Z.eqb_neq _ _) N0). cbv iota. rewrite gbind_mbind.
          eapply (CALLC g2 st2 m3 (d + copy) 97248); [exact Hwi3| exact Hfc2| | |].
          { change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + copy). unfold have in Hcp. lia. }
          { change (g_size g2) with (g_size g1). rewrite Esz1. exact Hsz. }
          intros g3 st3 m4 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc''
                 Hwi4 Hfc4 Hain4 Esz4.
          replace (ret_pc (Z_to_bv 64 97248)) with (Z_to_bv 64 97248) by (apply bv_eq; vm_compute; reflexivity).
          cbv beta iota. change (0 =? -1) with false. cbv iota.
          unfold implM. apply impl_from_evt.
          zstep. first [if_lit | idtac]. ileave.
          replace (len - d - copy) with (len - (d + copy)) by lia.
          rewrite skipn_skipn, <- Z2Nat.inj_add by lia. replace (copy + d) with (d + copy) by lia.
          replace (Bf + d + copy) with (Bf + (d + copy)) by lia.
          eapply IH; [exact Hwi4| exact Hfc4| | clear - Hd Hcp N0; lia| ].
          { rewrite Esz4. change (g_size g2) with (g_size g1). rewrite Esz1. exact Hsz. }
          { rewrite Esz4. change (g_size g2) with (g_size g1). rewrite Esz1. exact Hls. } }
      zstep. brf Kc.
      - apply JN2. unfold copy. rewrite Z.min_r by lia. reflexivity.
      - zstep. apply JN2. unfold copy. rewrite Z.min_l by lia. reflexivity. }
    brf Ka.
    - (* nothing pending: next_in = in *)
      assert (Ha0 : s_ain (g_strm gh) = 0) by (first [exact Ka| apply (mod64_int_eq_l _ 0 Ka); lia| lia]).
      assert (Eg1 : g1 = set_src (SrcIn 0) gh) by (unfold g1; rewrite Ha0; reflexivity).
      pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
      pose proof (munch_refl [(file, file + 184)] mm) as MUs. pose proof (wmono_refl psegs mm) as WMs.
      pose proof (keep_intro _ Hbf') as KHbf. clear Hbf'.
      pose proof (Hmem) as Hm. destruct Hm as (Hin & _). specialize (Hin Hsz).
      pose proof (keep_intro _ Hin) as KHin. clear Hin.
      zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into mm1 end.
      unfold keep in KHbf, KHin.
      assert (Hbf1 : bytes_at psegs mm1 Bf (gz_bytes buf)).
      { eapply bytes_at_transport; [exact KHbf| exact MUs|]. cbn. split; [| exact I].
        unfold gz_bytes. rewrite length_map. change (Z.of_nat (length buf)) with (zlen buf). lia. }
      assert (Hsep_in : file + 248 <= inp \/ inp + 2 * g_size gh <= file).
      { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in D.
        cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
        rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
      assert (Hin1 : u8arr psegs mm1 inp (gz_bytes (b_data (g_in gh)))).
      { eapply u8arr_transport; [exact KHin| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
        split; [| exact I]. unfold zlen in Hdl. clear - Hdl Hsep_in. lia. }
      assert (Hrel1 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm1 file
                        (set_src (SrcIn 0) gh)).
      { rewrite Efile.
        eapply (gz_rel_zin psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                 mm mm1 gh (set_src (SrcIn 0) gh) nxt inp outp start skip ni inp no ti to how eof past rst ao pad0
                 pad1 p1 p2 nxt start skip no how eof past rst ao).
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
        - refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj (proj1 F8) _)))))))).
          + intros E. exfalso. exact (E Ha0).
          + (* next_in = in, nothing pending *)
            intros _. split; [intros _; cbn; left; split; lia| intros Hs0; exfalso; exact (Hsz Hs0)].
        - exact Hin1.
        - intros E. exfalso. exact (E Ha0).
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
      destruct (Lown c st mm mm1 _ (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo Henv') as [Henv2 Hf2].
      { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
      { exact WMs. }
      { exact Hmi. }
      apply (JN mm1 (Z_to_bv 64 (s_ain (g_strm gh))) (Z_to_bv 64 inp)); rewrite Eg1.
      + split.
        { split; [exact Edir|]. split; [exact Ep|]. split; [exact Eu|].
          split; [intros E; exfalso; exact (E Ha0)|].
          split; [intros _ E; exfalso; exact (E Ha0)|]. split; [intros _ E; exfalso; exact (E Ha0)|].
          split; [intros _; exists 0; reflexivity| exact Hswt]. }
        split; [exact Henv2|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H)))|].
        split; [exists j; exact FR'|].
        split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
        split; [exact Hrel1|]. split; [exact (wr_ok_src gh _ Hok')|].
        split; [exact Hfresh'|]. split; [exact Hmsg'|]. split; [exact Houtk'| exact Hbf1].
      + reflexivity.
      + cbn. lia.
      + cbn. lia.
      + replace (inp + in_off (set_src (SrcIn 0) gh)) with inp by (cbn; lia).
        pose proof (rw_cells_bytes_at psegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
        apply bytes_at_app in Hb. exact (proj1 Hb).
      + reflexivity.
      + cbn. f_equal. lia.
    - (* pending input, at in + its offset *)
      assert (Ha : s_ain (g_strm gh) <> 0) by (first [exact Ka| intro E; apply Ka; rewrite E; reflexivity| lia]).
      assert (Eg1 : g1 = gh) by (unfold g1; rewrite (proj2 (Z.eqb_neq _ _) Ha); reflexivity).
      destruct (Hsr Ha) as [off Eoff].
      pose proof Hmem as (_ & _ & Hus & _). specialize (Hus Ha). rewrite Eoff in Hus.
      specialize (F7 Ha). rewrite Eoff in F7.
      zstep. zstep. zstep.
      apply (JN mm (Z_to_bv 64 (s_ain (g_strm gh))) (Z_to_bv 64 ni)); rewrite Eg1.
      + exact Hwi.
      + unfold in_off. rewrite Eoff. reflexivity.
      + unfold in_off. rewrite Eoff. lia.
      + exact (Hrr Hsz Ha).
      + unfold in_off. rewrite Eoff, <- F7.
        pose proof (rw_cells_bytes_at psegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
        apply bytes_at_app in Hb. exact (proj1 Hb).
      + reflexivity.
      + unfold in_off. rewrite Eoff, F7. reflexivity. }
  (* the direct round at 0x17b0c (nothing pending): next_in = buf, avail_in = len (below UINT_MAX: one round);
     after gz_comp x.pos moves by what it consumed (all of it), and next_in goes back to in *)
  assert (DL : forall n gx st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' : word)
                      (F' : bvmap 5 word) (fc' : bv 32),
     WI 0 gx st mm -> frm0 fc' -> g_size gx <> 0 -> s_ain (g_strm gx) = 0 ->
     implM psegs (gbind gops (gz_wdir_loop gops gfuel n (set_src (SrcUser buf 0) gx) len)
                    (fun y => match y with
                              | (g3, fl) => match fl with
                                            | None => gret gops (set_src (SrcIn 0) g3, len)
                                            | Some lft => gret gops (g3, if negb (g_again g3 =? 0) then len - lft else 0)
                                            end
                              end)) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len) (Z_to_bv 64 file)
                a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 Bf) s3' s4' s5' s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 97296) fc' None mm (seg_rom psegs))).
  { intros n gx st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' F' fc'
           Hwi Hfc' Hsz Ha0.
    destruct n as [|n].
    { cbn [gz_wdir_loop]. rewrite gunr_munr, gbind_mbind.
      apply implM_bind with (Q1 := fun _ _ _ => False); [apply implM_unr| intros ? ? ? []]. }
    pose proof Hwi as (Hwk & Henv' & Hfr' & [j FR'] & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk'
                       & Hbf').
    pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hsin & Hswt).
    pose proof Hok' as Hok''. gz_ok_parts Hok''.
    assert (Hxu : x_pos (g_x gx) <= gz_used g + 0).
    { pose proof Eu as E. unfold gz_used in E at 1. destruct (g_seek gx =? 0); lia. }
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    pose proof Hfields as Hfields0.
    destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    destruct (F1 Hsz) as (pin & Epin & Einp).
    assert (Hdl : zlen (b_data (g_in gx)) = 2 * g_size gx) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
    cbn [gz_wdir_loop]. replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
    pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
    pose proof (Hheap _ _ _ _ _ _ _ Henv') as Hhbx.
    pose proof Hmem as Hm. destruct Hm as (Hin & _). specialize (Hin Hsz).
    pose proof (keep_intro _ Hin) as KHin. pose proof (keep_intro _ Hbf') as KHbf. clear Hin Hbf'.
    pose proof (munch_refl [(file, file + 184)] mm) as MUs. pose proof (wmono_refl psegs mm) as WMs.
    unfold implM. apply impl_from_evt.
    zstep. zstep. zstep. zstep. zstep. zstep.
    br Kb.
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m1 end.
    (* the handle is [g2] now: the caller's buffer pending, len of it *)
    set (gs := set_src (SrcUser buf 0) gx).
    set (g2 := set_ain len gs).
    unfold keep in KHin, KHbf.
    assert (Hsep_in : file + 248 <= inp \/ inp + 2 * g_size gx <= file).
    { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gx pin Hsz Epin) in D.
      cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
      rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
    assert (Hin1 : u8arr psegs m1 inp (gz_bytes (b_data (g_in gx)))).
    { eapply u8arr_transport; [exact KHin| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
      split; [| exact I]. unfold zlen in Hdl. clear - Hdl Hsep_in. lia. }
    assert (Hbf1 : bytes_at psegs m1 Bf (gz_bytes buf)).
    { eapply bytes_at_transport; [exact KHbf| exact MUs|]. cbn. split; [| exact I].
      unfold gz_bytes. rewrite length_map. change (Z.of_nat (length buf)) with (zlen buf). lia. }
    assert (Hrel2 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m1 file g2).
    { rewrite Efile.
      eapply (gz_rel_zin2 psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
               mm m1 gx g2 nxt inp outp start skip ni Bf no ti to how eof past rst ao pad0 pad1 p1 p2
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
      - refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj (proj1 F8) _)))))))).
        + intros _. exact I.
        + (* the caller's buffer pending (SrcUser): no pin *)
          intros _. split; [intros _; cbn; exact I| intros Hs0; exfalso; exact (Hsz Hs0)].
      - exact Hin1.
      - intros _. exists Bf. split; [lia|]. split; [exact Hbf1|].
        split.
        { change (gz_fp addr dblocks iblocks g2) with (fp_of addr (owned dblocks iblocks (Some gx))).
          refine (Forall_impl _ _ Hhbx). intros [a b] Hab. cbn [fst snd] in Hab |- *. right. lia. }
        split; [lia|]. split; [rewrite Ebl; lia|]. split; [lia|]. change (s_ain (g_strm g2)) with len. lia.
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
    assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gx))))
      by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
    destruct (Lown c st mm m1 _ (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo Henv') as [Henv2 Hf2].
    { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
    { exact WMs. }
    { exact Hmi. }
    zstep. zstep. zstep. ileave.
    rewrite !gbind_mbind.
    match goal with |- implM _ (mbind _ ?k) _ _ _ =>
      apply implM_bind with (Q1 := fun y s' ms' => implM psegs (k y) s' Q ms'); [| intros y s' ms' Hy; exact Hy] end.
    eapply implM_bind.
    { pose proof (Hcomp g2 file 0) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc] in HC.
      eapply HC.
      - unfold Z_BLOCK. lia.
      - exact Emode'.
      - split; [intros E; exfalso; exact (Hsz E)| exact (proj2 Hfresh')].
      - exact Hmsg'.
      - exact Houtk'.
      - change (s_ain (g_strm g2)) with len. lia.
      - exact Henv2.
      - split.
        { split; [split; [split; [exact Efile| exact Hrel2]|]| reflexivity].
          intros g0 Eg0. inversion Eg0; subst g0. split; [| split; [lia| unfold GZ_STATE_SIZE; lia]].
          apply wr_ok_ain; [apply wr_ok_src; exact Hok'| lia]. }
        split; [rewrite gzw_wz; reflexivity|].
        split; [change (g_fd g2) with (g_fd gx); rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr'
                   (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H))) Hwr)|].
        intros bs off ua Esrc Ha Hua Hub Hb.
        change (s_src (g_strm g2)) with (SrcUser buf 0) in Esrc. inversion Esrc; subst bs off.
        assert (Eua : Z_to_bv 64 (ua + 0) = Z_to_bv 64 Bf).
        { apply (le8_bytes_unique m1 (file + 136)); [exact Hb|].
          pose proof (rw_cells_bytes_at psegs _ _ _ Hzs) as Hb2. cbn [cells_bytes cbytes] in Hb2.
          apply bytes_at_app in Hb2. exact (proj1 Hb2). }
        apply (f_equal bv_unsigned) in Eua. rewrite !unsigned_lit in Eua by lia.
        rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc'. }
    intros [g4 r] st1 ms1 Hpost1.
    destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                        FF1 & fc1 & m2 & Ems & Hfc1 & Henv3 & Hfr3 & Hkp3 & HR1).
    subst ms1. cbn [fst snd] in Henv3, HR1.
    destruct HR1 as ([[Ea0 Hgzf4] [Hfresh4 [Hmsg4 Houtk4]]] & Hwb4 & Eu4 & Hr4 & Esz4 & Ep4 & Hain4 & Edir4 & Hnf4
                     & Hain4').
    specialize (Hnf4 Hsz). subst r e0.
    pose proof Hgzf4 as [[Hfile4 Hrel4] Hok4]. destruct (Hok4 g4 eq_refl) as [Hgok4 _].
    destruct Hwb4 as (Emd4 & Efd4 & _ & _ & Hsw4).
    replace (ret_pc (Z_to_bv 64 97340)) with (Z_to_bv 64 97340) by (apply bv_eq; vm_compute; reflexivity).
    cbv beta iota zeta. change (0 =? -1) with false. cbv iota.
    rewrite Hain4', Z.sub_0_r, Z.sub_diag. change (0 =? 0) with true. cbv iota.
    rewrite gret_mret. apply implM_ret. cbv beta.
    (* what gz_comp kept: gz_write's frame and the caller's buffer *)
    assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree psegs m1 m2 _ _ FR'). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr3); [rewrite sp_minus by lia; lia| exact I]. }
    assert (Hbf2 : bytes_at psegs m2 Bf (gz_bytes buf)).
    { apply (bytes_at_agree psegs m1 m2 _ _ Hbf1). intros x Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr3); [rewrite sp_minus by lia; lia| exact I]. }
    clear Hhead Hzs Hfields0 F1 F2 F3 F4 F5 F6 F7 F8 Hmem Hz Hdisj Hrng KHin KHbf MUs WMs Hin1 Hbf1 Hrel2 FR'.
    (* the round's bytes counted at 0x17b38: x.pos + len, then next_in back at in *)
    pose proof Hgok4 as Hgok4'. gz_ok_parts Hgok4'.
    assert (Hsz4 : g_size g4 <> 0) by (rewrite (Esz4 Hsz); exact Hsz).
    destruct Hrel4 as (nxt4 & inp4 & outp4 & start4 & skip4 & ni4 & no4 & ti4 & to4 & how4 & eof4 & past4 & rst4
                       & ao4 & pad04 & pad14 & p14 & p24 & Hhead4 & Hzs4 & Hfields4 & Hmem4 & Hz4 & Hdisj4 & Hrng4).
    unfold gz_head in Hhead4. unfold GZ_OFF_STRM, zs_head in Hzs4.
    cbn [fst snd] in Hhead4, Hzs4, Hfields4, Hmem4, Hz4, Hdisj4, Hrng4, Hfile4, Hgok4.
    rewrite Hain4' in Hzs4.
    pose proof Hfields4 as Hfields40. destruct Hfields4 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
    destruct (G1 Hsz4) as (pin4 & Epin4 & Einp4).
    assert (Hdl4 : zlen (b_data (g_in g4)) = 2 * g_size g4)
      by (rewrite (Hinlen0 Hsz4), Emd4; change (g_mode g2) with (g_mode gx); rewrite Emode'; reflexivity).
    assert (Hsep_in4 : file + 248 <= inp4 \/ inp4 + 2 * g_size g4 <= file).
    { pose proof Hdisj4 as D. unfold gz_fp, gz_allocs, fp_of in D.
      rewrite (zf_owned_split _ _ g4 pin4 Hsz4 Epin4) in D.
      cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
      rewrite <- Hfile4, <- Einp4 in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl4 in D1. exact D1. }
    pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi4.
    pose proof Hmem4 as Hm4. destruct Hm4 as (Hin4 & _). specialize (Hin4 Hsz4).
    pose proof (keep_intro _ Hin4) as KHin4. pose proof (keep_intro _ Hbf2) as KHbf2. clear Hin4 Hbf2.
    pose proof (munch_refl [(file, file + 184)] m2) as MUs4. pose proof (wmono_refl psegs m2) as WMs4.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    match type of Hhead4 with context [bv_swrap 32 (len - ?u)] =>
      replace u with 0 in * by (vm_compute; reflexivity) end.
    assert (Ek : bv_swrap 32 (len - 0) mod 18446744073709551616 mod 4294967296 = len).
    { rewrite Z.sub_0_r, SysStep.swrap32_small by lia. rewrite !Z.mod_small by lia. reflexivity. }
    rewrite Ek in Hhead4. try rewrite Ek. try rewrite Z.sub_diag.
    zstep. first [if_lit | idtac].
    zstep. first [if_lit | idtac].
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m3 end.
    zstep.
    set (g5 := set_src (SrcIn 0) (set_pos (x_pos (g_x g4) + len) g4)).
    unfold keep in KHin4, KHbf2.
    assert (Hin5 : u8arr psegs m3 inp4 (gz_bytes (b_data (g_in g4)))).
    { eapply u8arr_transport; [exact KHin4| exact MUs4| exact WMs4|]. unfold gz_bytes. rewrite length_map. cbn.
      split; [| exact I]. unfold zlen in Hdl4. clear - Hdl4 Hsep_in4. lia. }
    assert (Hbf5 : bytes_at psegs m3 Bf (gz_bytes buf)).
    { eapply bytes_at_transport; [exact KHbf2| exact MUs4|]. cbn. split; [| exact I].
      unfold gz_bytes. rewrite length_map. change (Z.of_nat (length buf)) with (zlen buf). lia. }
    assert (Hrel5 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m3 file g5).
    { rewrite Hfile4.
      eapply (gz_rel_zin psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
               m2 m3 g4 g5 nxt4 inp4 outp4 start4 skip4 ni4 inp4 no4 ti4 to4 how4 eof4 past4 rst4 ao4
               pad04 pad14 p14 p24 nxt4 start4 skip4 no4 how4 eof4 past4 rst4 ao4).
      - exact Hsz4.
      - exact Hfields40.
      - exact Hmem4.
      - rewrite <- Hfile4. exact Hz4.
      - exact Hdisj4.
      - exact Hrng4.
      - eapply zf_hzin_keeps; [exact Hsz4| exact Epin4| exact Hdisj4| | exact WMs4].
        eapply munch_weaken; [| exact MUs4]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
        rewrite <- Hfile4 in Hx. split; [clear - Hx; lia| exact I].
      - rewrite <- Hfile4. exact Hhead4.
      - rewrite <- Hfile4. replace (s_ain (g_strm g5)) with 0 by (cbn; first [exact Hain4'| symmetry; exact Hain4']).
        exact Hzs4.
      - refine (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj G6 (conj _ (conj (proj1 G8) _)))))))); [| intros _; split; [intros _; cbn; left; split; lia| intros Hs0; exfalso; exact (Hsz4 Hs0)]].
        intros Ha. exfalso. cbn in Ha. exact (Ha Hain4').
      - exact Hin5.
      - intros Ha. exfalso. cbn in Ha. exact (Ha Hain4').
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
    assert (Hin_b4 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some g4))))
      by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Hfile4; reflexivity).
    destruct (Lown c st1 m2 m3 _ (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo Henv3) as [Henv5 Hf5].
    { eapply munch_weaken; [| exact MUs4]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_b4 Hx) as Hom. clear - Hom. lia. }
    { exact WMs4. }
    { exact Hmi4. }
    apply evt_done. cbv beta iota. rewrite gret_mret. apply implM_ret.
    apply (EPI g5 st1 m3 len len); [| exact Hfc1| lia| right; reflexivity].
    split.
    { split; [change (g_direct g5) with (g_direct g4); rewrite Edir4; exact Edir|]. split; [cbn; rewrite Ep4; cbn; lia|].
      split; [unfold gz_used in Eu4, Eu |- *; cbn in Eu4 |- *; lia|].
      split; [intros Ha; exfalso; cbn in Ha; exact (Ha Hain4')|].
      split; [intros _ Ha; exfalso; cbn in Ha; exact (Ha Hain4')|]. split; [intros _ Ha; exfalso; cbn in Ha; exact (Ha Hain4')|]. split; [intros _; exists 0; reflexivity| intros Hw; exact (Hsw4 (Hswt Hw))]. }
    split; [exact Henv5|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Ltrans _ _ _ _ _ _ _ _ _
                     (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H))
                     (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ _ _ [] [] Hfr3 Hspm (fun x H => H))
                        (Lmono _ _ _ _ _ _ _ [] [] Hf5 Hspm (fun x H => H)))))|].
    split; [exists j; exact FR2|].
    split; [exact Hfile4|]. split; [change (g_fd g5) with (g_fd g4); rewrite Efd4; exact Efd|]. split; [change (g_mode g5) with (g_mode g4); rewrite Emd4; exact Emode'|].
    split; [exact Hrel5|]. split; [apply wr_ok_src; apply wr_ok_pos; [exact Hgok4| rewrite Ep4; cbn; lia]|].
    split; [split; [intros E; exfalso; exact (Hsz4 E)| exact (proj2 Hfresh4)]|].
    split; [exact Hmsg4|]. split; [exact Houtk4| exact Hbf5]. }

  (* the direct branch at 0x17af0 ([len] >= [size]): the pending input compressed first, then the round *)
  assert (DIRECT : forall gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' : word)
                          (F' : bvmap 5 word) (fc' : bv 32),
     WI 0 gh st mm -> frm0 fc' -> g_size gh <> 0 ->
     implM psegs (gbind gops (if negb (s_ain (g_strm gh) =? 0) then gz_comp gops gfuel gh Z_NO_FLUSH
                              else gret gops (gh, 0))
                    (fun x => match x with
                              | (g2, r2) =>
                                  if r2 =? -1 then gret gops (g2, 0)
                                  else gbind gops (gz_wdir_loop gops gfuel gfuel (set_src (SrcUser buf 0) g2) len)
                                         (fun y => match y with (g3, fl) => match fl with None => gret gops (set_src (SrcIn 0) g3, len) | Some lft => gret gops (g3, if negb (g_again g3 =? 0) then len - lft else 0) end end)
                              end)) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len) (Z_to_bv 64 file)
                a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 Bf) s3' s4' s5' s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 97268) fc' None mm (seg_rom psegs))).
  { intros gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' F' fc' Hwi Hfc' Hsz.
    pose proof Hwi as (Hwk & Henv' & Hfr' & [j FR'] & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk'
                       & Hbf').
    pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hsin & Hswt).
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
    zstep. rewrite sx32_wz by lia. zstep. brf Ka.
    - (* nothing pending *)
      assert (Ha0 : s_ain (g_strm gh) = 0) by (first [exact Ka| apply (mod64_int_eq_l _ 0 Ka); lia| lia]).
      ileave. rewrite Ha0. change (negb (0 =? 0)) with false. cbv iota.
      rewrite gbind_mbind, gret_mret. apply implM_ret_bind. cbv beta iota. change (0 =? -1) with false. cbv iota.
      eapply DL; [exact Hwi| exact Hfc'| exact Hsz| exact Ha0].
    - assert (Ha : s_ain (g_strm gh) <> 0) by (first [exact Ka| intro E; apply Ka; rewrite E; reflexivity| lia]).
      zstep. zstep. zstep. ileave.
      rewrite (proj2 (Z.eqb_neq _ _) Ha). change (negb false) with true. cbv iota. rewrite gbind_mbind.
      eapply (CALLC gh st mm 0 97288); [exact Hwi| exact Hfc'| exact Hain31| exact Hsz|].
      intros g3 st1 m1 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc''
             Hwi1 Hfc1 Hain1 Esz1.
      replace (ret_pc (Z_to_bv 64 97288)) with (Z_to_bv 64 97288) by (apply bv_eq; vm_compute; reflexivity).
      cbv beta iota. change (0 =? -1) with false. cbv iota.
      unfold implM. apply impl_from_evt.
      zstep. zstep. first [if_lit | idtac]. ileave.
      eapply DL; [exact Hwi1| exact Hfc1| rewrite Esz1; exact Hsz| exact Hain1]. }
  (* the copy loop from its start *)
  assert (COPY0 : forall gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' t3' t4' t5' t6' : word)
                         (F' : bvmap 5 word) (fc' : bv 32),
     WI 0 gh st mm -> frm0 fc' -> g_size gh <> 0 -> 0 < len -> len < g_size gh ->
     implM psegs (gz_wbuf_loop gops gfuel gfuel gh buf len) st QW
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len) (Z_to_bv 64 file)
                a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 Bf) s3' (Z_to_bv 64 len) (Z_to_bv 64 (-1))
                s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 97108) fc' None mm (seg_rom psegs))).
  { intros gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' t3' t4' t5' t6' F' fc' H1 H2 H3 H4 H5.
    pose proof (COPY gfuel gh st mm 0 ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' t3' t4' t5' t6' F' fc'
                  H1 H2 H3 ltac:(lia) H5) as HC0.
    rewrite Z.sub_0_r, Z.add_0_r in HC0. change (skipn (Z.to_nat 0) buf) with buf in HC0. exact HC0. }
  (* at 0x17a40, the skip done: a small write copied, a large one direct *)
  assert (ENTRY : forall gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' : word)
                         (F' : bvmap 5 word) (fc' : bv 32),
     WI 0 gh st mm -> frm0 fc' -> g_size gh <> 0 -> 0 < len ->
     implM psegs (if len <? g_size gh then
                    gbind gops (gz_wbuf_loop gops gfuel gfuel gh buf len)
                      (fun x => match x with (g2, fl) => gret gops (g2, match fl with None => len | Some lft => if negb (g_again g2 =? 0) then len - lft else 0 end) end)
                  else
                    gbind gops (if negb (s_ain (g_strm gh) =? 0) then gz_comp gops gfuel gh Z_NO_FLUSH
                                else gret gops (gh, 0))
                      (fun x => match x with
                                | (g2, r2) =>
                                    if r2 =? -1 then gret gops (g2, 0)
                                    else gbind gops (gz_wdir_loop gops gfuel gfuel (set_src (SrcUser buf 0) g2) len)
                                           (fun y => match y with (g3, fl) => match fl with None => gret gops (set_src (SrcIn 0) g3, len) | Some lft => gret gops (g3, if negb (g_again g3 =? 0) then len - lft else 0) end end)
                                end)) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len) (Z_to_bv 64 file)
                a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 Bf) s3' s4' s5' s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 97092) fc' None mm (seg_rom psegs))).
  { intros gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' F' fc'
           Hwi Hfc' Hsz Hlen0.
    pose proof Hwi as (Hwk & Henv' & Hfr' & [j FR'] & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk'
                       & Hbf').
    pose proof Hok' as Hok''. gz_ok_parts Hok''.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    unfold implM. apply impl_from_evt.
    zstep. rewrite zx32_wz by lia. zstep. brf Kd.
    - (* len >= size: direct *)
      ileave. replace (len <? g_size gh) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
      eapply DIRECT; [exact Hwi| exact Hfc'| exact Hsz].
    - (* len < size: copied *)
      zstep. zstep. ileave. replace (len <? g_size gh) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      rewrite gbind_mbind.
      apply implM_bind with (Q1 := QW).
      + eapply COPY0; [exact Hwi| exact Hfc'| exact Hsz| exact Hlen0| lia].
      + intros [g2 fl] s' ms' HQ. cbv beta iota. rewrite gret_mret. apply implM_ret. apply evt_done. exact HQ. }
  (* gz_write's body after the seek (ENTRY's model) *)
  pose (MR := fun gh : G =>
    if len <? g_size gh then
      gbind gops (gz_wbuf_loop gops gfuel gfuel gh buf len)
        (fun x => match x with (g2, fl) => gret gops (g2, match fl with None => len | Some lft => if negb (g_again g2 =? 0) then len - lft else 0 end) end)
    else
      gbind gops (if negb (s_ain (g_strm gh) =? 0) then gz_comp gops gfuel gh Z_NO_FLUSH else gret gops (gh, 0))
        (fun x => match x with
                  | (g2, r2) =>
                      if r2 =? -1 then gret gops (g2, 0)
                      else gbind gops (gz_wdir_loop gops gfuel gfuel (set_src (SrcUser buf 0) g2) len)
                             (fun y => match y with (g3, fl) => match fl with None => gret gops (set_src (SrcIn 0) g3, len) | Some lft => gret gops (g3, if negb (g_again g3 =? 0) then len - lft else 0) end end)
                  end)).
  (* at 0x17a28, the buffers allocated: a pending skip's zeros first (1.4: skip <> 0, gz_zero(state)) *)
  assert (SEEK : forall g0 st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' : word)
                        (F' : bvmap 5 word) (fc' : bv 32),
     WI 0 g0 st mm -> frm0 fc' -> g_size g0 <> 0 -> 0 < len ->
     implM psegs (gbind gops (gz_seek_pending gops gfuel g0)
                    (fun x => match x with (g1, r1) => if r1 =? -1 then gret gops (g1, 0) else MR g1 end)) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2' (Z_to_bv 64 len) (Z_to_bv 64 file)
                a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 Bf) s3' s4' s5' s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 97068) fc' None mm (seg_rom psegs))).
  { intros g0 st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' t3' t4' t5' t6' F' fc'
           Hwi Hfc' Hsz Hlen0.
    pose proof Hwi as (Hwk & Henv' & Hfr' & [j FR'] & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk'
                       & Hbf').
    pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hsin & Hswt).
    pose proof Hok' as Hok''. gz_ok_parts Hok''.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    pose proof Hfields as Hfields0.
    destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    rewrite F6 in Hhead.
    pose proof (wr_used_ok g0 Hok') as Eu0.
    unfold implM. apply impl_from_evt.
    zstep. zstep. brf Ks.
    - (* no skip pending *)
      assert (Es0 : g_skip g0 = 0) by (first [exact Ks| apply (mod64_int_eq_l _ 0 Ks); lia| lia]).
      ileave. unfold gz_seek_pending. rewrite Es0. change (negb (0 =? 0)) with false. cbv iota.
      rewrite gbind_mbind, gret_mret. apply implM_ret_bind. cbv beta iota. change (0 =? -1) with false. cbv iota.
      eapply ENTRY; [exact Hwi| exact Hfc'| exact Hsz| exact Hlen0].
    - assert (Es : g_skip g0 <> 0) by (first [exact Ks| intro E; apply Ks; rewrite E; reflexivity| lia]).
      zstep. zstep. ileave.
      unfold gz_seek_pending. rewrite (proj2 (Z.eqb_neq _ _) Es). change (negb false) with true. cbv iota.
      rewrite gbind_mbind.
      eapply implM_bind.
      { pose proof (Hzero g0 file) as HZ. unfold gz_contract, call_contract in HZ. cbn [gzio_pc] in HZ.
        eapply HZ.
        - lia.
        - exact Emode'.
        - lia.
        - exact Hfresh'.
        - exact Hmsg'.
        - exact Houtk'.
        - exact Hsr.
        - exact Hrr.
        - exact Henv'.
        - split.
          { split; [split; [split; [exact Efile| exact Hrel']|]| reflexivity].
            intros g' Eg'. inversion Eg'; subst g'. split; [exact Hok'| split; [lia| unfold GZ_STATE_SIZE; lia]]. }
          rewrite Efd. exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr' Hwr).
        - rewrite sp_minus by lia. lia.
        - rewrite sp_minus by lia. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc'. }
      intros [g1 r] st1 ms1 Hpost1.
      destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                          FF1 & fc1 & m2 & Ems & Hfc1 & Henv3 & Hfr3 & Hkp3 & HR1).
      subst ms1. cbn [fst snd] in Henv3, HR1.
      destruct HR1 as ([[Ea0 Hgzf1] [Hfresh1 [Hmsg1 Houtk1]]] & Hwb1 & Eu1 & Hr1 & Edir1 & Ep1 & Ex1 & Esz1 & Hain1
                       & Hnf1 & Hain1').
      specialize (Hnf1 Hsz). subst r e0.
      pose proof Hgzf1 as [[Hfile1 Hrel1'] Hok1]. destruct (Hok1 g1 eq_refl) as [Hgok1 _].
      destruct Hwb1 as (Emd1 & Efd1 & _ & Hsi1 & Hsw1).
      replace (ret_pc (Z_to_bv 64 97084)) with (Z_to_bv 64 97084) by (apply bv_eq; vm_compute; reflexivity).
      cbv beta iota. change (0 =? -1) with false. cbv iota.
      unfold implM. apply impl_from_evt.
      zstep. zstep. first [if_lit | idtac]. ileave.
      assert (FR1 : rw_cells psegs m2 (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (rw_cells_agree psegs mm m2 _ _ FR'). intros x Hx. cbn in Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr3); [rewrite sp_minus by lia; lia| exact I]. }
      eapply ENTRY; [| exact Hfc1| rewrite (Esz1 Hsz); exact Hsz| exact Hlen0].
      split.
      { split; [rewrite Edir1; exact Edir|]. split; [lia|].
        split; [rewrite Eu0 in Eu; lia|].
        split; [intros E; exfalso; exact (E Hain1')|].
        split; [intros _ E; exfalso; exact (E Hain1')|]. split; [intros _ E; exfalso; exact (E Hain1')|]. split; [intros Hi; exact (Hsi1 (Hsin Hi))| intros Hw; exact (Hsw1 (Hswt Hw))]. }
      split; [exact Henv3|].
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ _ _ [] [] Hfr3 Hspm (fun x H => H)))|].
      split; [exists j; exact FR1|].
      split; [exact Hfile1|]. split; [rewrite Efd1; exact Efd|]. split; [rewrite Emd1; exact Emode'|].
      split; [exact Hrel1'|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1|].
      split; [exact Houtk1|].
      apply (bytes_at_agree psegs mm m2 _ _ Hbf'). intros x Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr3); [rewrite sp_minus by lia; lia| exact I]. }

  (* the prologue: the frame, [len] = 0, the size test, gz_init when nothing is allocated *)
  pose proof Hf as Hfa. destruct Hfa as [[_ Hrel] _].
  pose proof Hrel as Hrel0. rewrite Hfile in Hrel0.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. clear Hzs Hfields Hmem Hz.
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (keep_intro _ Hbf) as KHbf. clear Hbf.
  carve_frame 64%nat Hst0.
  unfold gz_write.
  unfold implM. apply impl_from_evt.
  do 8 zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into mP end.
  unfold keep in KHbf.
  assert (HenvP : forall O, env c s m O sp tp lo -> munch [(lo, bv_unsigned sp)] m mP -> wmono psegs m mP ->
                  mem_inv psegs mP -> env c s mP O (Z_to_bv 64 (bv_unsigned sp + -64)) tp lo).
  { intros O HO HMU HWM HMI. eapply (Lpush c s m mP O sp _ tp lo HO); [rewrite sp_minus by lia; lia| |exact HWM| exact HMI].
    eapply munch_weaken; [| exact HMU]. intros x Hx. destruct Hx as [Hx1 _]. split; [exact Hx1| exact I]. }
  assert (Hrel1 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mP (addr (g_self g)) g).
  { apply (gz_rel_keep addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep (fun r => r) m mP g);
      [exact Hrel0| lia| |].
    - eapply disj_all_keeps; [exact MU| exact WM|]. unfold gz_fp. refine (Forall_impl _ _ Hss_all).
      intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *. split; [lia| exact I].
    - intros bs off ua Esrc Ha. destruct (Hsrc Ha) as [o Eo]. rewrite Eo in Esrc. discriminate Esrc. }
  assert (Hbf0 : bytes_at psegs mP Bf (gz_bytes buf)).
  { eapply bytes_at_transport; [exact KHbf| exact MU|]. cbn. split; [| exact I].
    unfold gz_bytes. rewrite length_map. change (Z.of_nat (length buf)) with (zlen buf). lia. }
  assert (Hwi0 : WI 0 g s mP).
  { split.
    { split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [exact Hsrc|]. split; [exact Hrm|]. split; [exact (fun H => H)|]. split; intros Hx; exact Hx. }
    split; [exact (HenvP _ Henv MU WM Hmi)|].
    split; [exact (Lloc c s m mP sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia]))|].
    split; [eexists; exact FR|].
    split; [exact Hfile|]. split; [reflexivity|]. split; [exact Hmode|].
    split; [rewrite Hfile; exact Hrel1|]. split; [exact Hgok|]. split; [exact Hfresh|]. split; [exact Hmsgok|].
    split; [exact Houtok| exact Hbf0]. }
  brf Kl.
  - (* len = 0: 0 *)
    assert (El : len = 0) by (first [exact Kl| apply (mod64_int_eq_l _ 0 Kl); lia| lia]).
    ileave. rewrite (proj2 (Z.eqb_eq len 0) El). cbv iota. rewrite gret_mret. apply implM_ret.
    zstep. zstep.
    apply (EPI g s mP 0 0); [exact Hwi0| exact Hfc| lia| left; reflexivity].
  - assert (Hl0 : len <> 0) by (first [exact Kl| intro E; apply Kl; rewrite E; reflexivity| lia]).
    zstep. zstep. zstep. zstep. zstep. rewrite sx32_wz by lia. brf Ksz.
    + (* buffers allocated: on at 0x17a28 *)
      assert (Hsz : g_size g <> 0) by (intro E; apply Ksz; rewrite E; reflexivity).
      ileave. rewrite (proj2 (Z.eqb_neq _ _) Hl0). cbv iota.
      rewrite (proj2 (Z.eqb_neq _ _) Hsz). rewrite gbind_mbind, gret_mret. apply implM_ret_bind.
      cbv beta iota. change (0 =? -1) with false. cbv iota.
      eapply SEEK; [exact Hwi0| exact Hfc| exact Hsz| lia].
    + (* nothing allocated yet: gz_init, then on at 0x17a28 (or 0) *)
      destruct (proj1 Hfresh Ksz) as (Hain0 & Hz0).
      assert (Hout0 : g_direct g <> 0 -> b_ptr (g_out g) = None) by (intros Hd; exact (proj1 (proj2 Hfresh Hd))).
      zstep. zstep. ileave.
      rewrite (proj2 (Z.eqb_neq _ _) Hl0). cbv iota.
      rewrite (proj2 (Z.eqb_eq (g_size g) 0) Ksz). rewrite gbind_mbind.
      eapply implM_bind.
      { eapply (Hinit g file Ksz Hmode Hain0 Hz0 Hout0 Hmsgok).
        - exact (HenvP _ Henv MU WM Hmi).
        - split; [| reflexivity]. split; [split; [exact Hfile| rewrite Hfile; exact Hrel1]| exact Hok].
        - rewrite sp_minus by lia. lia.
        - rewrite sp_minus by lia. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc. }
      intros [g0 r0] st0 ms0 Hpost.
      destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
                         F0 & fc0 & m1 & Ems & Hfc0 & Henv1 & Hfr1 & Hkp1 & HR1).
      subst ms0. cbn [fst snd] in Henv1, HR1.
      destruct HR1 as ([[Ea0 Hgzf1] [Hfresh1 [Hmsg1 Houtk1]]] & Hr0 & Efd0 & Emode0 & Eain0 & Epos0 & Eseek0 & Eskip0
                       & Esrc0 & Edir0 & Esw0).
      subst b0.
      replace (ret_pc (Z_to_bv 64 97060)) with (Z_to_bv 64 97060) by (apply bv_eq; vm_compute; reflexivity).
      assert (FR1 : exists j1, rw_cells psegs m1 (bv_unsigned sp + -64)
                      [CB 8 j1; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { eexists. apply (rw_cells_agree psegs mP m1 _ _ FR). intros x Hx. cbn in Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
      pose proof Hgzf1 as [[Hfile1 Hrel1'] Hok1]. destruct (Hok1 g0 eq_refl) as [Hgok1 _].
      assert (Hwi1 : WI 0 g0 st0 m1).
      { split.
        { split; [exact Edir0|]. split; [lia|]. split; [unfold gz_used; rewrite Epos0, Eseek0, Eskip0; lia|].
          split; [intros Ha; exfalso; apply Ha; rewrite Eain0; exact Hain0|].
          split; [intros _ Ha; exfalso; apply Ha; rewrite Eain0; exact Hain0|].
          split; [intros _ Ha; exfalso; apply Ha; rewrite Eain0; exact Hain0|]. split; [intros [o Eo]; exists o; rewrite Esrc0; exact Eo| intros _; exact Esw0]. }
        split; [exact Henv1|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Lloc c s m mP sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia]))
                         (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H)))|].
        split; [exact FR1|].
        split; [exact Hfile1|]. split; [exact Efd0|]. split; [rewrite Emode0; exact Hmode|].
        split; [exact Hrel1'|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1|].
        split; [exact Houtk1|].
        apply (bytes_at_agree psegs mP m1 _ _ Hbf0). intros x Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
      cbv beta iota.
      destruct Hr0 as [[-> Hszi] | ->].
      * (* gz_init gave the buffers *)
        change (0 =? -1) with false. cbv iota.
        unfold implM. apply impl_from_evt.
        zstep. zstep. first [if_lit | idtac]. ileave.
        eapply SEEK; [exact Hwi1| exact Hfc0| exact Hszi| lia].
      * (* gz_init failed: 0 *)
        change (-1 =? -1) with true. cbv iota. rewrite gret_mret. apply implM_ret.
        zstep. zstep. first [if_lit | idtac]. zstep. zstep.
        apply (EPI g0 st0 m1 0 0); [exact Hwi1| exact Hfc0| lia| left; reflexivity].
Qed.

End Write.
