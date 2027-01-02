(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzOpenKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require UGzLeaf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs UHarnessKit UHarnessLoop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require UHarnessCase1 UHarnessCaseW UHarnessCase2 UHarnessCaseR1
  UHarnessCaseFr UHarnessCaseR2 UHarnessCaseR3 UHarnessCaseR4 UHarnessCase11.
Import ITree.Exc.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UHarnessCases () := KReplay.lz_vm "##K@I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!s`@2!sD=8positive!sKI1!sKG3C!ut8not!v582eq00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzUH<UHarnessLoop7cases26!tI9or!tIzDefs9case_stmt!v/88eq_ind_r!tOo=!tO'CaseW5case0!t-|1!t-$1!t-|2!t-$2!t-o>!t-/R2:!wi$of_rd!t4}38case3!t2~eFr!vI$4!ya~case5!wQ~!vC$6!wO~!t2'7!x[~!x['8!t2r!wR69!t-}6!~5$0!#4d79False_indK!#7s:1!th~!th$2!t/~!t/$3!t/~!t/$4!{K~9!t0$5!{L~eR1!u=%6!#5#}!t0%7!wP~!wP$8!vC}4!wP%9!#5&~!x]&20!#3w~!vI%2!~6~!~6$2!~6~!~6$2!~6~!~6$24!}%~!}%$25".
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section Cases.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable stack_of : gz_fn -> Z.
Variable GZ_STACK : Z.
Hypothesis STK : forall f, 0 <= stack_of f <= GZ_STACK.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis L_cframe : forall c s m O sp sp' tp lo a n,
  env c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= a -> a + n <= bv_unsigned sp ->
  client c s sp' a n.
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at usegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM usegs (k bs) s Q ms ->
  implM usegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM usegs (k tt) s Q ms -> implM usegs (gbind gops (h_vla_close hops) k) s Q ms.
Variable wr_ok : St -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.
Hypothesis ZRDK : zrd_keep_law usegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law usegs addr zri iblocks.
(** musl's memset at U (U7). *)
Hypothesis MEMSET : memset_z_stmt.

(** The API statements the cases call, at U. *)
Hypothesis GZTELL : gztell_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame.
Hypothesis GZEOF : gzeof_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame.
Hypothesis GZOFFSET : gzoffset_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame.
Hypothesis GZCLEARERR : gzclearerr_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                          iblocks env frame.
Hypothesis GZREWIND : gzrewind_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame.
Hypothesis GZCLOSE : gzclose_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame wr_ok rd_eof.
Hypothesis GZFLUSH : gzflush_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame wr_ok.
Hypothesis GZPUTC : gzputc_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame wr_ok.
Hypothesis GZSETPARAMS : gzsetparams_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                           dblocks iblocks env frame wr_ok.
Hypothesis GZPUTS : gzputs_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame wr_ok.
Hypothesis GZFWRITE : gzfwrite_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                        dblocks iblocks env frame wr_ok.
Hypothesis GZBUFFER : gzbuffer_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame.
Hypothesis GZSEEK : gzseek_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame.
Hypothesis GZERROR : gzerror_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame (UGzLeaf.aclient client).
Hypothesis GZGETC : gzgetc_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame rd_eof.
Hypothesis GZGETC_ : gzgetc__stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame rd_eof.
Hypothesis GZDIRECT : gzdirect_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                        dblocks iblocks env frame rd_eof.
Hypothesis GZUNGETC : gzungetc_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                        dblocks iblocks env frame rd_eof.
Hypothesis GZREAD : gzread_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame client rd_eof.
Hypothesis GZGETS : gzgets_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame client rd_eof.
Hypothesis GZFREAD : gzfread_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame client rd_eof.
(** Case 11, gzprintf: its statement, the five texts, and the static "%f" and "%c". *)
Hypothesis GZPRINTF : gzprintf_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                        dblocks iblocks env frame wr_ok.
Hypothesis PFS : UHarnessCase11.pf_some gops.
Hypothesis FMTF : fmt_at usegs 67572 FMT_F.
Hypothesis FMTC : fmt_at usegs 67576 FMT_C.

Theorem cases_but11 : forall cs, 0 <= cs < 26 -> cs <> 11 ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_UHarnessCases ()) [] "#&nAp%1p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g002?S15g002]S16g003BS17Q16Q17g003gS18O1O1S19O1S1:!s2%;O2O2S1<g004LS1=g004eS1>Q10f1Q15Q17Q!sl&!sd&?O1S1@O1S1AO3O1S1Bg005?f2f1!t_$6`S1CQ!sh%2Q13O3Q!s6/5!so%!s;4!t/,D!sC57!sC+E!s`8!sc,FO1S1G!sK5!u+$H!s>5!v&$I!t@8!tC,JO1S1K!tH8!t>$LO1S1M!sk8!sF$NO1S1O!sf8!tf$PO1S1Q!sF2A!sV8!t~$RO1S1S!sF5:O1S1T!s^8J!u@%U!ts8!sC&V!s`8L!sC%W!s`8!sC&X!s`8N!sC%Y!s`8!sC&Z!s`8P!sC%[!s`8!sC&\!s`8@!sC%]!s`8!sC&^!s`8R!sC%_O3!s]3!s@&`O3O2!s$S!t7,3!{r23!t,$!{r23Q!{e13Q!{X13Q!{C13Q!{;13Q!{313Q!zv13Q!zf13Q!zV13Q!zF13!zF23Q!z613Q!z-13Q!yy13Q!yl13Q!y_13Q!yR13Q!yE13Q!y813Q!y'13Q!xv13Q!xi13Q!x\13Q!xO-3Q!xBWg007:S1ap,2Stp,3ptrp,2DSp,2ISp,2Clp,4gopsp,4h!s,$5gfuelp,4addrp,8GZ_STACKp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,6clientf4OFf0!u\&4!z6$g008]S1bQ10Q13!s+$<Q1BQ!u>~!u>f2OFi203H11pB1120i211H!s1$1i222cspB0122S1cQ11Q12!uQ$3O2Q14!s1$;O!}9$=!v%%!s9$AO3O1g009;!uo]stack_of!uz1ST!v$}p,4LAWSp,9L_f!s9'6L_csubp,5GBINDp,4GRETp,8VLA_OPENp,9VLA_CLOSEp,5wr_okp,8L_wr_!t4$6GZPUTCOQ!vf$0!s+$1f5f0f4f3O8i232Hc!s<$3f0O1!|V,4!#4k64!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k14!#4k-4!#4kW!ss,5!x075!x025!x025!x025!x025!x025!x025!x025!x025!x025!x025!x025!x025!x025!x025!x025!x025!x025!x025!x025!x025!x025!x025!x0/5!x0V!#7V~!#7Ve6!#9n,6!yw/!#9n$!s6%Q!#7T/!sJ&!#7Y$!sG'!#7^2!s>'!#7c&:[!#7c~!#7c~!#7cnMEMSETp,4ZRDK!s,$IK!#7z&SOT!#7z/7f0f6f5O8!#7t66!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U26!~U/6!~UX!sq'7!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq27!wq/7!wqT!#7F~!#7Fe8!#7F,8!y`&!#7A$D!#7<0D!#77%D!#724D!#7,+<;!#7,~!#7,~!#7,~!#7,$8GZFWRITE!#7/19f0f8f7!#7/88!~+28!~+28!~+28!~+28!~+28!~+28!~+28!~+28!~+28!~+28!~+28!~+28!~+28!~+28!~+28!~+28!~+28!~+28!~+28!~+28!~+28!~+/8!~+V!so'9!w_29!w_29!w_29!w_29!w_29!w_29!w_29!w_29!w_29!w_29!w_29!w_29!w_29!w_29!w_29!w_29!w_29!w_29!w_29!w_29!w_29!w_/9!w_R!#6c~!#6ce:!#6c,:!yN&!#6c$E!#6c0E!#6c%E!#6c4E!#6c+=[S1d!#6f~!#6f~!#6fZ6rd_e!u'$L_rd_envQ1Eg00?A!v$~!v$~!v$]8L_c!s|&7L_fdrop!v=-!#Iq3READOTOR!#9j/;f0f:f9!#9j8:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y1:!#4y-:!#4yS!sm';!wM2;!wM2;!wM2;!wM2;!wM2;!wM2;!wM2;!wM2;!wM2;!wM2;!wM2;!wM2;!wM2;!wM2;!wM2;!wM2;!wM2;!wM2;!wM2;!wM2;!wM/;!wMP!#9F~!#9Fe<!#9F,<!y<&!#9F$G!#9F0G!#9F%G!#9F4G!#9F+@e!#6A~!#6A~!#6Ao!#683SEEKOS!#66/=f0f<f;!#668<!}W2<!}W2<!}W2<!}W2<!}W2<!}W2<!}W2<!}W2<!}W2<!}W2<!}W2<!}W2<!}W2<!}W2<!}W2<!}W2<!}W2<!}W2<!}W2<!}W/<!}WR!sk'=!w;2=!w;2=!w;2=!w;2=!w;2=!w;2=!w;2=!w;2=!w;2=!w;2=!w;2=!w;2=!w;2=!w;2=!w;2=!w;2=!w;2=!w;2=!w;2=!w;/=!w;N!#5j~!#5je>!#5j,>!y&&!#5j$H!#5j0H!#5j%H!#5j4H!#5j+BF!#H/~!#H/~!#H/[GZTELLOO!#5G/?f0f>f=!#5G8>!|z2>!|z2>!|z2>!|z2>!|z2>!|z2>!|z2>!|z2>!|z2>!|z2>!|z2>!|z2>!|z2>!|z2>!|z2>!|z2>!|z2>!|z2>!|z/>!|zP!si'?!w%2?!w%2?!w%2?!w%2?!w%2?!w%2?!w%2?!w%2?!w%2?!w%2?!w%2?!w%2?!w%2?!w%2?!w%2?!w%2?!w%2?!w%2?!w%/?!w%L!#4{~!#4{e@!#4{,@!xp&!#4{$I!#4{0I!#4{%I!#4{4I!#4{%Q!#V&~!#V&~!#V&pIg00Cf!v$~!v$~!v$op,6GZGETCOQ!#Uj1Af0f@f?!#898@!#3~1@!#3~1@!#3~1@!#3~1@!#3~1@!#3~1@!#3~1@!#3~1@!#3~1@!#3~1@!#3~1@!#3~1@!#3~1@!#3~1@!#3~1@!#3~1@!#3~1@!#3~-@!#3~M!sg'A!vo2A!vo2A!vo2A!vo2A!vo2A!vo2A!vo2A!vo2A!vo2A!vo2A!vo2A!vo2A!vo2A!vo2A!vo2A!vo2A!vo2A!vo/A!voJ!#7m~!#7meB!#7m,B!x^&!#7m$K!#7m0K!#7m%K!#7m4K!#7m~!#7m~!#7mxKg00EJ!#7m~!#7m~!#7mn8GZUN!#7o7Cf0fBfA!#7o8B!#3n1B!#3n1B!#3n1B!#3n1B!#3n1B!#3n1B!#3n1B!#3n1B!#3n1B!#3n1B!#3n1B!#3n1B!#3n1B!#3n1B!#3n1B!#3n1B!#3n-B!#3nK!se'C!v]2C!v]2C!v]2C!v]2C!v]2C!v]2C!v]2C!v]2C!v]2C!v]2C!v]2C!v]2C!v]2C!v]2C!v]2C!v]2C!v]/C!v]H!#7K~!#7KeD!#7K,D!xL&!#7K$M!#7K0M!#7K%M!#7K4M!#7K~!#7K~!#7KxMg00Fn!#w>~!#w>~!#w>~!#w>,GETS!#w>3Ef0fDfC!#7a8D!#3r1D!#3r1D!#3r1D!#3r1D!#3r1D!#3r1D!#3r1D!#3r1D!#3r1D!#3r1D!#3r1D!#3r1D!#3r1D!#3r1D!#3r1D!#3r-D!#3rI!sc'E!vK2E!vK2E!vK2E!vK2E!vK2E!vK2E!vK2E!vK2E!vK2E!vK2E!vK2E!vK2E!vK2E!vK2E!vK2E!vK/E!vKF!#7=~!#7=eF!#7=,F!x:&!#7=$O!#7=0O!#7=%O!#7=4O!#fN+HR!#4=~!#4=~!#4=Z!$??5;GZSETPARAMS!$`01Gf0fFfE!#4#8F!|J2F!|J2F!|J2F!|J2F!|J2F!|J2F!|J2F!|J2F!|J2F!|J2F!|J2F!|J2F!|J2F!|J2F!|J/F!|JH!sa'G!v92G!v92G!v92G!v92G!v92G!v92G!v92G!v92G!v92G!v92G!v92G!v92G!v92G!v92G!v9/G!v9D!#3[~!#3[eH!#3[,H!x$&!#3[$Q!#3[0Q!#3[%Q!#3[4Q!#3[+J2!#3[~!#3[~!#3[m7GZFLUSH!#3W1If0fHfG!#3W8H!|42H!|42H!|42H!|42H!|42H!|42H!|42H!|42H!|42H!|42H!|42H!|42H!|42H!|4/H!|4F!s_'I!v#2I!v#2I!v#2I!v#2I!v#2I!v#2I!v#2I!v#2I!v#2I!v#2I!v#2I!v#2I!v#2I!v#/I!v#B!#33~!#33eJ!#33,J!wn&!#33$A!#330A!#33%A!#334A!#33+KS!uf~!uffQ1AOFf0g00L2!u2%O2O1O2!~40Kf0fJfI!~49J!z{2J!z{2J!z{2J!z{2J!z{2J!z{2J!z{2J!z{2J!z{2J!z{2J!z{2J!z{2J!z{/J!z{D!s]'K!um2K!um2K!um2K!um2K!um2K!um2K!um2K!um2K!um2K!um2K!um2K!um2K!um/K!um@!}h~!}hgL!}h-L!w\&!}h%S!}h1S!}h&S!}h5S!}h,LL!#Wi~!#Wi~!#Wi[GZOFFSET!$1|1Mf0fLfK!~U9L!{V2L!{V2L!{V2L!{V2L!{V2L!{V2L!{V2L!{V2L!{V2L!{V2L!{V2L!{V/L!{VB!s['M!u[2M!u[2M!u[2M!u[2M!u[2M!u[2M!u[2M!u[2M!u[2M!u[2M!u[2M!u[/M!u[>!~1~!~1gN!~1-N!wJ&!~1%T!~11T!~1&T!~15T!~1,Mm!~1~!~1~!~1`REWIND!~12Of0fNfM!~19N!{D2N!{D2N!{D2N!{D2N!{D2N!{D2N!{D2N!{D2N!{D2N!{D2N!{D/N!{D@!sY'O!uI2O!uI2O!uI2O!uI2O!uI2O!uI2O!uI2O!uI2O!uI2O!uI2O!uI/O!uI<!}e~!}egP!}e-P!w8&!}e%U!}e1U!}e&U!}e5U!}e,ON!#Sg~!#Sg~!#Sg[GZEOF!}b2Qf0fPfO!}b9P!{/2P!{/2P!{/2P!{/2P!{/2P!{/2P!{/2P!{/2P!{/2P!{//P!{/>!sW'Q!u72Q!u72Q!u72Q!u72Q!u72Q!u72Q!u72Q!u72Q!u72Q!u7/Q!u7:!}>~!}>gR!}>-R!v~&!}>%V!}>1V!}>&V!}>5VQ!#zs~!#zs~!#zswVg00Po!v$~!v$~!v$o!u6$DIRECT!$3@3Sf0fRfQ!#4W8R!~62R!~62R!~62R!~62R!~62R!~62R!~62R!~62R!~6/R!~6<!sU'S!t}2S!t}2S!t}2S!t}2S!t}2S!t}2S!t}2S!t}2S!t}/S!t}8!#43~!#43eT!#43,T!vl&!#43$W!#430W!#43%W!#434W!#>K+RT!#I2~!#I2~!#I2]BUFFER!#>N1Uf0fTfS!|u9T!zf2T!zf2T!zf2T!zf2T!zf2T!zf2T!zf2T!zf/T!zf:!sS'U!tk2U!tk2U!tk2U!tk2U!tk2U!tk2U!tk2U!tk/U!tk6!|Q~!|QgV!|Q-V!vZ&!|Q%X!|Q1X!|Q&X!|Q5X!|Q,T6!|Q~!|Q~!|Q^!$6S67GZERROR!#ta1Wf0fVfU!|e9V!zh2V!zh2V!zh2V!zh2V!zh2V!zh2V!zh/V!zh8!sQ'W!tY2W!tY2W!tY2W!tY2W!tY2W!tY2W!tY/W!tY4!|A~!|AgX!|A-X!vH&!|A%Y!|A1Y!|A&Y!|A5Y!|A,UX!|A~!|A~!|A]:GZCLEARER!#9n2Yf0fXfW!|/9X!zD2X!zD2X!zD2X!zD2X!zD2X!zD/X!zD6!sO'Y!tG2Y!tG2Y!tG2Y!tG2Y!tG2Y!tG/Y!tG2!{c~!{cgZ!{c-Z!v6&!{c%Z!{c1Z!{c&Z!{c5Z!#O^~!#O^~!#O^xZg00W9!#;~~!#;~~!#;~o!$KS97GZF!%Cl7[f0fZfY!#368Z!}]2Z!}]2Z!}]2Z!}]2Z!}]/Z!}]4!sM'[!t52[!t52[!t52[!t52[!t5/[!t50!~j~!~jg\!~j-\!u|&!~j%[!~j1[!~j&[!~j5[!~j~!~j~!~j{[g00X^!#[J~!#[J~!#[Jn7!$xS$_!#[I3]f0f\f[!~R9\!}32\!}32\!}32\!}3/\!}32!sK']!s{2]!s{2]!s{2]!s{/]!s{-!~-~!~-g^!~--^!uj&!~-%\!~-1\!~-&\!~-5\!#FW+ZC!{-~!{-~!{-]!$ES&!#cZ7!$Eg/!sW$!%HI1_f0f^f]!{?9^!z22^!z22^!z2/^!z20!sI'_!si2_!si2_!si/_!si+!zs~!zsg`!zs-`!uX&!zs%]!zs1]!zs&]!zs5]!zs,[!#9}~!#9}~!#9}YON!zB0af0f`f_!zB9`!yG2`!yG/`!yG-!sG'a!sW2a!sW/a!sW&!yv~!yvgb!yv-b!uF&!yv%^!yv1^!yv&^!yv5^!yv,]E!yv~!yv~!yvjcf0fbfa!yv9b!y5/b!y5+!sE'c!sE/c!sE$!yR~!yRgd!yR-d!u4&!yR%_!yR1_!yR&_!yR5_!yR,^f!yR~!yR~!yRjef0fdfc!yR1!vz'`!vz,`!vz1`!vz&`!vz5`!vz,`G!vz~!vz~!vz}n20010!s#$211000!s'$!sFp1!sF~!sF~!sF~!sF~!sF~!sF~!sF~!sFZ2123!sL$!sR%1!s+$2o").
Qed.

(** Case 11, gzprintf, as a hypothesis. *)
Hypothesis CASE11 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 11.

Theorem cases_all : forall cs, 0 <= cs < 26 ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.
Proof.
  intros cs H. destruct (Z.eq_dec cs 11) as [->|N]; [exact CASE11 | exact (cases_but11 cs H N)].
Qed.

(** Every case proved: case 11 from gzprintf's statement, the five texts and the static formats. *)
Theorem cases_all_pf : forall cs, 0 <= cs < 26 ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.
Proof.
  intros cs H. destruct (Z.eq_dec cs 11) as [->|N]; [| exact (cases_but11 cs H N)].
  eapply UHarnessCase11.case11 with (wr_ok := wr_ok); eassumption.
Qed.

End Cases.
