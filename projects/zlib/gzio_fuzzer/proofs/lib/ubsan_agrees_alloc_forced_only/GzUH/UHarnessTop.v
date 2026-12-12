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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require UGzLeaf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs UHarnessKit UHarnessEpi UHarnessLoop
  UHarnessCases UHarnessPro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require UHarnessCase11.
Import ITree.Exc.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UHarnessTop () := KReplay.lz_vm "##WmI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z!sD/!sf24list!v7/!sF8!tN=4prod00C56Stdlib6ZArith6BinInt1Z2le!sB<3add!wX>Z02C!xA@;bv_unsigned!to25Logic2eq!ti>6modulo!tP@1C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib2FP4frm0!uKA7Z_to_bv!tGj2Gz6GzDe!sd$en!uEn3Mem8bytes_at!s~kGzU6UImage5usegs!u|m5GzRel8gz_!u&$!yF,5Lists7ListDef6Forall!|@4!yg%3an!{SAt!{S=powK!uDl;GzContracts5gz_fn!zil4GzUH;UHarnessPro<fuzz_one_proI!zUtgzst00C!v9yowne!#3j@3!tHy3gzf!|{n4Step8rw_cells!#7TA2I!tGm5Cells4cell00K!s~y1!s~z5!vF<3nat!#=a-!sE71C!sE<app!#5GlH;Gzio!|}&9GZIO_NAME!zUy7open_ok!t+y6api!t'm4GzUH<!#47&Loop;after_proofC4!#6g%9micromega9SatDivModCZ_mod_nonneg!s,&!#7@;>pow_pos!sN&!#8G74True!#8H=:pow!sf&K!#?p:!#A{<:comparison!t2>7!sL%eI!up5:ZM!s1';!s\%!w=$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@!sbA2I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#Gn<uni!t\?4kind!u`8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#79<!v>%1!sF<!#Lv&2!wG<8B!uI&C!zT@CZ!sT$Checker_sou!w|?bool!#MT>!sF$1!t@A=!t@0C!zl<4find!#CkwEpi9epi_holds!#9oymode!#9o{7gz_room!v<{3epi!t&o=!t&'Cases<cas!sQ%_pf".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section Top.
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
(** GzH/HarnessPro's five extra laws. *)
Hypothesis L_cframe : forall c s m O sp sp' tp lo a n,
  env c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= a -> a + n <= bv_unsigned sp ->
  client c s sp' a n.
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
(** A stack cell's bytes come in through [h_vla_open]. *)
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at usegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM usegs (k bs) s Q ms ->
  implM usegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM usegs (k tt) s Q ms -> implM usegs (gbind gops (h_vla_close hops) k) s Q ms.
(** The handle survives writes that keep its blocks. *)
Hypothesis ZRDK : zrd_keep_law usegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law usegs addr zri iblocks.
(** The temp file's fd facts, read off any env. *)
Variable wr_ok : St -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.

(** musl's calls at U (U7's items). *)
Variables (mk_stk cl_stk : Z).
Hypothesis MK_STK : 0 <= mk_stk <= 65536.
Hypothesis CL_STK : 0 <= cl_stk <= 65536.
Hypothesis MKSTEMP : forall (T : Z) (slack : list byte),
  call_contract usegs env frame mkstemp_entry_u mk_stk [] (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)
    [(T, T + 12)] [] (fun _ => [])
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       a0 = wz T /\ client c s sp T 12 /\ bv_unsigned sp <= T
       /\ rw_cells usegs m T [CB 12 (gz_bytes TPL0)]
       /\ bytes_at usegs m (T + 12) slack /\ ((- (T + 12)) mod 8 <= Z.of_nat (length slack))%Z)
    (fun r _ m' a0' =>
       a0' = gzw (match r with inl fd => fd | inr _ => -1 end)
       /\ match r with inl fd => 3 <= fd <= 4096 | inr _ => True end
       /\ rw_cells usegs m' T [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]).
Hypothesis CLOSE : forall (O : list (ptr * Z)) (fd : Z),
  (fd = -1 \/ 3 <= fd <= 4096) ->
  call_contract usegs env frame close_entry_u cl_stk O (c_close gops fd) [] [] (fun _ => O)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = gzw fd) (fun _ _ _ _ => True).
Hypothesis REMOVE : forall (O : list (ptr * Z)) (P : Z),
  call_contract usegs env frame remove_entry_u 32 O (remove_path gops hops GZIO_NAME) [] [] (fun _ => O)
    (fun _ _ m _ a0 _ _ _ _ _ _ _ => a0 = wz P /\ bytes_at usegs m P (gz_bytes (GZIO_NAME ++ [0])))
    (fun _ _ _ _ => True).
Hypothesis MEMSET : memset_z_stmt.

(** The gz layer's API at U. *)
Hypothesis GZOPEN : gzopen_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame.
Hypothesis GZCLOSE : gzclose_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame wr_ok rd_eof.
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
Hypothesis GZPRINTF : gzprintf_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                        dblocks iblocks env frame wr_ok.
(** Case 11's five texts, and the static "%f" and "%c" (U6's printf model). *)
Hypothesis PFS : UHarnessCase11.pf_some gops.
Hypothesis FMTF : fmt_at usegs 67572 FMT_F.
Hypothesis FMTC : fmt_at usegs 67576 FMT_C.

Theorem fuzz_one_ok : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
                              t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (d : list Z) (Data : Z),
  env c s m [] sp tp lo ->
  (lo + GZ_STACK + 131072 <= bv_unsigned sp)%Z -> (bv_unsigned sp mod 16 = 0)%Z -> frm0 fc ->
  a0 = wz Data -> a1 = wz (zlen d) ->
  bytes_at usegs m Data (gz_bytes d) -> Forall (fun x => 0 <= x < 256) d -> client c s sp Data (zlen d) ->
  0 < Data -> Data + zlen d <= lo -> zlen d < 2 ^ 31 ->
  implM usegs (fuzz_one_p gops hops gfuel d) s
    (hpost env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz harness_entry) fc None m (seg_rom usegs)).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_UHarnessTop ()) [] "#$7Qp%1p%2p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%|g002;Q!tt$2gS1;!tk$!tc&<O1Q1:O2S1=Q10Q11Q17!s@%>!s`%3LS1?!sA'5!sA%@O1pB1!uy$Ap,2Clp,2Stg003nS1Bg004LS1CQ1BO1Q1Bp,3envf4f3f5g004lS1Dg005LS1Ep,3ptrQ1BO2O1S1FfUfSf2O7g005lS1Gg006HS1HQ1Hf3p,8GZ_STACKO2g006eS1IQ!w<4!s%48!u+%JO1!s$5S1!sr%7CS1LQ19fVO2!s7%mS1MQ!uD$8GS1NQ!sE%WO2Q1IQ!x1%O!sP$8gS1PO3g009ES1Qf9O1Q1MQ1:fQg00:XS1RQ19f4O2O3!s?'Q!s:$g00;>S1SQ1Bf6O2O2!sl$<TS1Tg00=lS1Uf;f6g00?DS1Vf7O1O4g00@]S1WQ1B!tm%A>S1XQ1GQ1Pf0O2S1Yg00AYS1Zf0!tz$JO1O2O2i201xpB0120S1[f8O3p,6clientf<f;f]f8Q!tZ%9O2O5Q1ZQ1Pf9O2!t&$Hf:!sD&;O2O2f<O2!sH$!s9$<!v#$B5S1\Q!wY&!yv&]!s6$;!s%-3!w?'^!s,%_O2S1`O2p,3STKg00BRS1aO1Q!uK'p,8stack_ofQ1aO1!t_$!s;3!y20!t\$D0!zT$!yx%p,2DSp,2IS!zn&4gopsp,4h!s,$5gfuelp,4addr!t%-!s|-!tm%p,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5frame!wH+p,4LAWSp,8L_c!sA&9L_f!sD'7L_cmonop,6L_csub!s9$fdropp,5GBINDp,4GRETp,6mk_stk!t&$!s/&MK_!u4$6CL!s/%7MKSTEMPp,6GZOPENp,8VLA_!s1%5CLOSEp,6MEMSET!~B,Q!~O$!s-$!z>$!#4:R?g00EU!wZ3O3O1S1b!{8%Q!#3@':!s%g=Q1>!s/$CQ1@O1S1cQ!s%$!#4D%ffefdQ1Ff_f]faO7!w_'fgfffdfefcf`Q1DQ1E!tl%!#4V$dO7!sf&hfefdg00FmS1e!z&5!xn5fRO6!~\%Q1H!#3[%a!zo$HIS1f!#4n6!|C'S1gO1S1h!#4l-i!}C$_fcO7g00HgS1jQ1U!{`:!{E&!{%c!vS$RfSOBQ1Qf8O1g00JAS1kQ1Ufg!uM,dO2Q!uH3;Q1<O1S1l!u;/mO2S1ng00KZS1og00L:S1pg00MRS1q!vL'PO2O1Q1oQ1pQ1qf8!s3-!sI'n!sI,g00NjS1rg00PBS1sQ!s%~sg00PaS1t!uE%u!s,%vO!#9b3w!s1,x!sD3!s$3S1yf7O2!z;$pO1O3!s$&4Q!w/%h!w/,e!w/3^!sk,zO2!vE'rQ1wQ1Vg00Q@!#91$Q]!sB$BQ1P!t6$B!t6&1!tF/S1{!tC+i!tC$!tF'fO2Q!t/%IQ1hO1S1|!t<0vf8!u70!sl'j!si,g!u13;Q1g!u0%}!u9'~!s{,qfY!xr/Z!s3/[!s3/\!s3/]!s3/^!s3/_!s3/`!s3/a!s3/b!s3/c!s3/d!s3/hO1!wu4!s$5!u|'k!u|,hO2Q1i!vZ0x!#<h$!vZ/TQ1UflfXQ1VfWO1O4Q!#>D%[fX!#=c-rfo!#3h2kO2S20Q!#35%!#=M&Y!#=~,[O!#=~&\!sD&[!sR$oO!#=~,\O2Q1`!sP'Q1Hfq!#<g/Q1!s'$!tA$oO2S2!y_$M!ts$!#Ax&pO2S22Q1OO2Q1PO3!sr$!s@$qO2Q1\Q!#>r/!#3-%S23O2S24O2g00S>!#512fcO4g00T\S25!sB4d!sB$V9!#>M\!#>B,!#><z!#=Y14LAWSg00W^S26!v=%p+01!vr$7!vZ&GQ1PQ27!s1+1OO2S28!s4'N!s]+!wL%OO2O2!#I,$!s+%g00XOS29Q1]Q23!xU&PQ1]O2S2:!t-'!s?,24!sf'S2;!s/%!t:'!sY$<g00Y7S2=g00YSS2>!t#%f1O3pB0000i212HapB0121Q2<Q2=!t3'4!th-!sC$!tc$1_O2Q!tX+!s4$!tq&`!tX,?!tX&!sv%!tC%1_!tC,!t=6!se,!t='!w%&fyO2S2@!v~0@O2Q!vs4f{!vp8f2g00Z7S2Ag00ZQg00[7!v>'!uA$eS2BO1Q2?f5Q!s0%;!#A'&og00[XS2Cg00\Dg00]0S2D!#7M$]YS2!#?f$uO2Q!s<$Q!s7&sQ1tO1O2!s6'tO2O3O3g00^BO2Q1DQ2CO1O3Q1C!s0$g00^nS2F!t#%_LS2GQ1BO1f1Q!s;$Q!sA+jQ1Bf2O2f2Q!sJ&O4!s2/!|d$`H!s4$g00`fg00aJS2!s8+b5S2Ig00bTS2JQ2Jg00c4S2Kg00cTQ!sN&Q2IQ!sD$Q!s?$d8S2L!sB;\S2!#NP%eG!#:S$O2S2Ng00ejS2Og00fQS2P!sA$;Q14O1O2S2Q!tw$g4S2RO7Q!t+9Q!t#$Q2QQ2OQ!sh&3O2S2SO4Q2RO7O7g00gTQ2JO1!sjBN!sj$!s_+8g00h6!sW,!#P}$hXf0f2Q!y?$iJS2Tg00ijS2U!#6-$!s6$jJf0f!yN$UO3dg00k6!ul%f1O3O4i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!{v$5i264__x2!s4$6!zB'!#PT&!vV$VQ1Gf1f0!zy%V!|?-5!s+$6f0!#NC=p+01FO3i277__arith!tU$7i287__sat22!s7$8i29!s7&0!s7$9i2:!s7%18!s7$:i2;!s7&9!s7$;!sN'<!s_&1!s7$<!sv'=!s=&3!s7$=g00kU!#Oq~!#Oq{!#8b19VLA_!#NW%5wr_okp,6rd_e!tk$L_rd_!su$8L_wr!s1%7GZ!#O0&REMOVEOQ!#O2lb!{U$T!s_U!s%>!#Nl':Q!#Ng1hfgffQ1Ffa!#L\$!#Ng'ifhfffgfefbQ!#NW,j!sV%!#NRHT!#NR4cO2!#Ae&afeO7Q!#Mo~!#Mo&hfgfTfUOBg00m7!#@X3VO4Q!#@o5WO4g00n!#S]3fXQ1PO5Q1Qf<O1!#EL%l!uY,iO2Q1mO2S2W!#FB+<!#FO-;O!#Mz32W!#NE-rQ1yf:O!#Kl<m!t=,jO!#JL&!#Jn+n!#Jn%20!sA&!#J_2;O!#J_6o!s|,lO2Q!#J@0!#IW}e!s3/f!s3/g!#I~3!s3'i!s3/mO!#J@Np!u],mO!#J@5<!v;3!#Hd&p!#Hd;nO2O!#Ha,21!#HW022Q!#H3$103!#62~!#62~!#62rfxfwfvfuftfsfrfqfpfofnfmflfkfjfi!#4I$fefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0p$1Z!#F\'!s+zi2>2cbpB012>i2?2j!#>j$?i2@2j!#?+$@i2A2w!#H0$Ai2B2z!s2%Bi2C2fc!s2$Ci2D1F!s1$Di2E2t6!s2$Ei2F2t5!s2$Fi2G2t4!s2$Gi2H2t3!s2$Hi2I4s11v!s4$Ii2J4s10!s4%Ji2K3s9!s3%Ki2L3s8!s3%Li2M3s7!s3%Mi2N3s6!s3%Ni2O3s5!s3%Oi2P3s3!s3%Pi2Q3s2!s3%Qi2R2a7!s2$Ri2S2a!u%%Si2T2a!u%%Ti2U2a!u%%Ui2V2a!u%%Vi2W2a!vH%Wi2X2a!vH%Xi2Y2a!v<%Yi2Z2t!sJ%Zi2[2t!sJ%[i2\2t!sJ%\i2]2r!#MA$]i2^4stop!s4$^i2_4file!s4$_i2`1f!s1$`i2a4s11o!s4$ai2b4s10!s4%bi2c3s9!s3%ci2d3s8!s3%di2e3s7!s3%ei2f3s6!s3%fi2g3s5!s3%gi2h3s4!s3%hi2i3s3!s3%ii2j3s2!s3%ji2k3s!tQ&ki2l3s!tP&li2m2t!u9%mi2n2g!s2%ni2o3sp!ul%oi2p3r!vE&pi2q2l!sd%qi2r1m!s1$ri2s1s!s1$si2t3m!zn$12ti2u4s0st!s4$ui2v1!z?%v!#FX&YQ!#ow'}!#ow$g011O!#m;~!#m;~!#m;6!#m1D!#lR,!#5qU4ZRDK!s,$IK!#m3,6GZTELLp,5GZEOF!v-$OFF!sB$:GZCLEARERR!s>$REW!t^$!#6d+7GZFLUSH!sn$PUTCp,;GZSETPARAMS!s='S!se$FWRITE!s1$BUFFER!sE$SEEK!so$ERRO!s9%GETC!s9$GETC_!sW$DIRECT!s1$UN!sF%6GZREAD!sX'S!t\%!s9%8GZPRINTFp,3PFSp,4FMTF!s,%Cf1f0Ori2w3H2!z?%wi2x2c!zX%x!vI3!yB-!y7%!w|8!wc8f{fzfy!#9z~!#9z[`!#9z~!s+H12>!s+$?!s+$@!s+$Ai2y3fc!sE%yi2z2F!s2%zi2{3t1!#7P${i2|3t1!#7,$|i2}3t1!#7-$}i2~3t1!sZ%~!s+$I!s+$J!s+$K!s+$L!s+$M!s+$Oi303s4vpB013!s]%Qi313s!#:X$31i323a14!s3$2i333a!tS%33i343a!tS%34i353a!tS%35i363a!tS%36i372a9!s2$7i382a8!s2$8i392t!s>%9i3:2t!s>%:i3;2t7!s2$;i3<4re!#5n$3<i3=2dp!s2$=!tx$_i3>1r!s7$!vi%!#9k$!#>7$!#6@$d!s+$!#9g$!#9b$g!s+$h!s+$i!s+$j!s+$k!s+$li3?3t!#7z$3?i3@3g!s3&!wg%!#7z$pi3A3lo!s?%Ai3B2m!s2%Bi3C3s!v3&C!sR$!#7{&3D2!xF%3D!{M~!{M-p$1Li3E4GZS0pB213Ei3F4DLEN!tT$Fi3G3DLO!s3$Gi3H4DPOS!s4$Hi3I3CL!yP$3Ii3J4DRNG!s4$Ji3K4DATA!s4$Ki3L2A!xd%Li3M2A!uX%Mi3N3FR!yy$3Ni3O2A!z3$3Oi3P2!tB&Pi3Q3ENV!s3$Qi3R4Dat!x0$3Ri3S1!x%$3!t`$2q!s+$!#4O$!#@x$!xe$2!w%%D!s+$E!s+$!#C5$!t{$2Hi3T3s!zT&Ti3U3s!zT&Ui3V2s!z<%Vi3W2s!z<%Wi3X2s!z<%Xi3Y2s6!s2$Yi3Z2s5!s2$Zi3[2s!{x%[i3\2s!{w%\i3]2s!xi%]!tN$R!s+$!u8%T!s+$U!s+$!ui$2W!s+$X!s+$Yi3^2s!tw%^i3_2s!tv%_!sD$Z!s+$[!s+$\!s+$!#?6$ni3`2s!{x%`!s8$]o").
Qed.

End Top.
