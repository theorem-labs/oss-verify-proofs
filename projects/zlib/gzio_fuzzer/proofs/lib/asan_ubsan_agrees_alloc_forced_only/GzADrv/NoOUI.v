(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Spec.Monad Spec.STree Spec.Malloc Spec.Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps Gz.GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioNodes GzH.GzioNodesMF GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzM.MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzADrv.NoOUG GzADrv.NoOUH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_NoOUI () := KReplay.lz_vm "##V9I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec6M!s>$2ev00C!t'n6GzADrv5NoOUG5noOUM!u2t4Prog6PState00I47Corelib7Numbers7BinNums1Z!uRq!tK$5Monad1M!tE,4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3eqbK!u&?1!u&z5mbind!t'z4msysK!t&n3Lib5Nodes4node08C!t'r6Decode8dec_brk0!x?=unit!y`|4mup!w[u!|1$:set_brk_ps!u3|ret!t&|getI!xcy7brk_ans!xDq!t//!yl&!xGy6ps!t'$!zp<negb!#4/;4lan!z0z;MAP_FIXED_Z!#8Ex9fixed!x&%!#3u~9!v?y>dec_mmap_!u>$!t3y9neg_errno!|Mz8!u8$!|N~e=!vF+noneK!{O<list01!#7a<prod!ts|8!ts'!w,z9range!{R~!{R&:!v>z:!v>$unmap!u5~0;!|Ty?!u4$protect_rw!#>>|nr!t&o!#HP/:noOUM_!#D#r!t209!t2%sys!t1|>nou_node_plain!~n25Logic2eq!~h>6option0!#Cm=list00K!shC2!vg~!vg$!#D>q!t17!#C<q!t17g!#DGu!#Qk%4aptr!wL~!wL%nr!#S{z<undef_reason!#Jwu4Prog7ev_step".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Lemma noOUM_lift : forall {A} (c : @Monad.M PState A), noOUM c -> noOUM (lift c).
Proof.
  intros A c Hc s. unfold lift, ebind. apply noOUT_bind; [apply Hc|]. intros [|a]; exact I.
Qed.

Create HintDb nou.

Local Ltac noOU_node :=
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  first [ apply nou_node_writef | apply nou_node_writer | (apply nou_node_plain; reflexivity) ].

Local Ltac noOU_step :=
  match goal with
  | |- noOUM (mbind _ _) => apply noOUM_bind; [| intro]
  | |- noOUM (mret _) => apply noOUM_ret
  | |- noOUM munr => apply noOUM_unr
  | |- noOUM mget => apply noOUM_get
  | |- noOUM (mput _) => apply noOUM_put
  | |- noOUM (mupd _) => apply noOUM_upd
  | |- noOUM (msys _ _) => apply noOUM_sys; noOU_node
  | |- noOUM (mpick _) => apply noOUM_pick
  | |- noOUM (lift _) => apply noOUM_lift
  | |- noOUM (if ?b then _ else _) => destruct b
  | |- noOUM (match ?x with _ => _ end) => destruct x
  | |- noOUM (let _ := _ in _) => cbv zeta
  | |- _ => solve [eauto with nou]
  end.
Local Ltac nou := repeat noOU_step.

Section WithCeiling.
Context {CE__ : Ceiling}.

Lemma noOUM_ev_step : forall e, noOUM (ev_step e).
Proof. ltac2:(KReplay.run1z_chk (kr_t_NoOUI ()) [] "##Lbp%1p'2g0000S10Q10g001MS11g002lS12g004KS13!sA%4iQ12Q13O2S14f0g006BS15Q14g006bS16!s;$7?S17O2S18g007]S19!s]%Q13g009:S1:!s7%g00:VS1;Q17O1g00<3S1<O4S1=!sT$9Q!tO$=SS1>!sT%>3S1?!s<%?OS1@f0O1O2S1AQ1>g00A0S1B!t%%f1O3pB!uO%CO5i201rpB0120S1DO5S1E!t-%!tW+BLS1FQ12O1!s9$!tJ&ChS1G!t[$!u%%GQ1;f1!t{$EIS1Hp,4CE__g00FhS1If0O1f1O3O4!sQ$GQ14f0!t7'>!sn$?!s2$@f2O1O!s;%!u$'3!u$'O5!s;+Q1If1O1O3S1Ji211an0112100020000!uH$1O5i221s!s3$2O5n010!s#$!sI$Q!wf'HEQ16g00Hc!wk$IAO2Q17O2O1S1K!ug+JcS1L!ug-Lg00LES1Mf3f2f1f0O4S1Ng00MbS1Of3f2O2O4Q1L!u%-LQ13!t2$OGS1P!v2$4Q!s/%i231e!u:+31012300!s,$!ut$!uD$!u%%Q16f1!tp$!tk+PgS1Q!tk-QQ!tY$RIS1R!wP&f2g00Sng00TN!z1%!uX%S!w[%Q!tu-Q!tu$!tg&f0i241x!v},!tb$10124S1T!tj'S1UO5!x>'!tX6TnS1V!tX+Q!tD'U!w[3!s401!uV+VNS1W!s|-Wg00X1!w<$2S1Xg00YN!s4'YO4S1ZQ1W!uH-W!uH/Q17i257changed!uO65S1[!uO,\!uO,!tQ3[0!xi&3S1]g00\Mf2f!}-$^O4S1_Q1\O5g00^3!tW%O2S1`Q1`i263reqi274addri283leni294proti2:5flagsi2;1pi2<5c!sL%=4hinti2>3why!u-$30006111264112712812912:20!s4%30!s<+3012;12<12=1012>O!v/$3Q18!yl$5Q11!vL'5!}T&!~h0Q!~c3Q!~^53O1Q!~Y+Q!~T&3!~TH4!~T45!~T,S1aQ1J!~@9!~;9O!|v%_OS1b!u6'3Q1=Q1Dg00a3S1c!s='!#6c$Q1<g00bVS1dQ!#6v+d>g00dXg00e:S1eQ13O!#5:$eZQ!s5+O2S1fO2O5!su$b!uS-AQ1Cg00f<S1g!u^&0!u^&g00g_S1h!uc&1O3i2?2a!uM%?O7!uU&7!sw'!wIK2!wI72O3S1iO4S1j!wOD3!uG%k!wR04!#9&+lO5!wR:S1m!wU'g00iB!tz,b!tz-jQ1mQ!wD&!u$,iQ!w>$!s3%!vk&!tw%!zT+!u''a!#8R/2O1O3!t\1!{@%!wN/kQ1lQ!wI+3!z%+h!uU0!w>$!s;+!#9W'i2@1b!t0$@!uf0!wk-!sD&1020101pB212@!sB$7!#3v$3!s%-K!|}<!wT%!#9Z/Q1Mf5f4f3f2O4S1nQ1Of5f4!#9P:!#7Y&6!s/&!#9FL3!#9F,!#7g3nQ!#9<+4Q1SO3S1oO4S1pQ!#8E=nQ!#8@+!s\'qO4S1r!#8FC!x0/!v-4!v+$f1O4S1sQ1Of4f3O2S1t!v1A5!v1@S1u!v4'!zZ'LQ1sQ1t!zV$s!zR+L!y6-!sY+O7Q16f!#>s$!xLB!vB2Mf6!xN%O4S1v!w,-5!#;i-!sc:v!w#-5!#<A<!vk/!sh%pQ1U!u]'!wo%o!u]$n!u]$S1wO5!s?$!u`+!#=},x!#4A+!ss%r!ss4qQ!sh%x!|#9!|;<:!s+$9!s+$8!|M&!#B:'!|M'!tI%!#<w$ZQ1\!tI'WQ1XQ1Y!u>$X!wu+W!u;-!#=i,y!}q&!t4'1f0O!#8r'!t32_!t31]Q1^!t3$]!t3+!st'!u01!#>W%g00je!s~%g00l!z\&O2S1z!sO$=!s+$<!s+$;!s[-meQ!sH&>!zu+301!#>+$7!#>+1!s4&31!#>+;!zO+g00oL!yL'0O2O3e!t4$3o").
Qed.
#[local] Hint Resolve noOUM_ev_step : nou.

Lemma noOUM_membed : forall {R} (t : stree ev Z R), noOUM (membed t).
Proof. intros R t. induction t; cbn [membed]; nou. Qed.
#[local] Hint Resolve noOUM_membed : nou.

Lemma noOUM_raw_malloc : forall n, noOUM (raw_malloc n).
Proof. intros n. unfold raw_malloc. nou. Qed.
#[local] Hint Resolve noOUM_raw_malloc : nou.

Lemma noOUM_raw_free : forall p, noOUM (raw_free p).
Proof. intros p. unfold raw_free. nou. Qed.
#[local] Hint Resolve noOUM_raw_free : nou.

End WithCeiling.
#[local] Hint Resolve noOUM_raw_malloc noOUM_raw_free : nou.

Lemma noOUM_pick_z : noOUM pick_z.
Proof. unfold pick_z. nou. Qed.
#[local] Hint Resolve noOUM_pick_z : nou.

Section Eff.
Context {CE__ : Ceiling}.

Lemma noOUM_g_malloc : forall n, noOUM (g_malloc n).
Proof. intros n. unfold g_malloc. nou. Qed.

Lemma noOUM_g_free : forall o, noOUM (g_free o).
Proof. intros o. unfold g_free. nou. Qed.

Lemma noOUM_g_fresh : forall p n, noOUM (g_fresh p n).
Proof. intros p n. unfold g_fresh. nou. Qed.

Lemma noOUM_g_sys_write : forall fd bs, noOUM (g_sys_write fd bs).
Proof. intros fd bs. unfold g_sys_write. nou. Qed.

Lemma noOUM_g_sys_read : forall fd n, noOUM (g_sys_read fd n).
Proof. intros fd n. unfold g_sys_read. nou. Qed.

Lemma noOUM_g_sys_lseek : forall fd off w, noOUM (g_sys_lseek fd off w).
Proof. intros fd off w. unfold g_sys_lseek. nou. Qed.

Lemma noOUM_g_sys_close : forall fd, noOUM (g_sys_close fd).
Proof. intros fd. unfold g_sys_close. nou. Qed.

Lemma noOUM_g_vla_open : forall i, noOUM (g_vla_open i).
Proof. intros i. unfold g_vla_open. nou. Qed.

Lemma noOUM_g_vla_close : noOUM g_vla_close.
Proof. unfold g_vla_close. nou. Qed.

End Eff.

#[global] Hint Resolve noOUM_g_malloc noOUM_g_free noOUM_g_fresh noOUM_g_sys_write noOUM_g_sys_read noOUM_g_sys_lseek
  noOUM_g_sys_close noOUM_g_vla_open noOUM_g_vla_close noOUM_ret noOUM_unr : nou.

(* ------------------------------------------------------------------------- *)
(* The five actions at GzSt's records                                        *)
(* ------------------------------------------------------------------------- *)

Section Inst.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).  (* 1.4: monadic, as GzM/MLib *)
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable out : list Z -> Monad.M GSt unit.
Variable gfuel : nat.

(** The zlib models' init and end issue no refusable node (GzModels' deflate: the source's allocator; the inflate
    model's: an inflate hypothesis). *)
Hypothesis Nd_init2 : forall lv sg, noOUM (d_init2 lv sg).
Hypothesis Nd_end : forall d, noOUM (d_end d).
Hypothesis Ni_init2 : noOUM i_init2.
Hypothesis Ni_end : forall i, noOUM (i_end i).
Hypothesis Ni_inflate : forall i inb ao, noOUM (i_inflate i inb ao).

Local Notation ops :=
  (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation hops := (hzops out).

Local Ltac dis := intros; cbn [gret gbind gunr gmalloc gfree gfresh gsys_write gsys_read gsys_lseek gsys_close
                               gd_init2 gd_end gi_init2 gi_end gi_inflate h_vla_open h_vla_close gzops hzops];
                  first [ apply noOUM_bind; assumption | eauto with nou ].

Lemma noOUI_c_close : forall fd, noOUM (c_close ops fd).
Proof. intros fd. apply noOU_c_close; dis. Qed.

Lemma noOUI_run_ops_p : forall os f, noOUM (run_ops_p ops hops gfuel f os).
Proof. intros os f. apply noOU_run_ops_p; dis. Qed.

Lemma noOUI_gzclose : forall f, noOUM (gzclose ops gfuel f).
Proof. intros f. apply noOU_gzclose; dis. Qed.

End Inst.
