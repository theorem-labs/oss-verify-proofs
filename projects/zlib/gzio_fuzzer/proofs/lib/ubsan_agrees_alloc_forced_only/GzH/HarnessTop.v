(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness MuslSys MuslSeal HarnessPro HarnessDefs
  HarnessEpi HarnessLoop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
Import ITree.Exc.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_HarnessTop () := KReplay.lz_vm "##SGI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z!sD/!sf24list!v7/!sF8!tN=4prod00C56Stdlib6ZArith6BinInt1Z2le!sB<3add!wX>Z02C!xA@;bv_unsigned!to25Logic2eq!ti>6modulo!tP@1C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib2FP4frm0!uKA7Z_to_bv!tGj2Gz6GzDe!sd$en!uEn3Mem8bytes_at!s~n5Image5psegs!u{m5GzRel8gz_!u%$!yE,5Lists7ListDef6Forall!|?4!yf%3an!{RAt!{R=powK!uDl;GzContracts5gz_fn!zhmGzH:HarnessPro<fuzz_one_proI!zRtgzst00C!v7yowne!#3g@3!tHy3gzf!{xn4Step8rw_cells!#7QA2I!}AnCells4cell00K!s~y1!s~z5!vF<3nat!#=^-!sE71C!sE<app!|yn;Gzio!|}&9GZIO_NAME!zUy7open_ok!t+y6api!t'm!v:$!v6&Loop;after_proofC4!#6c%9micromega9SatDivModCZ_mod_nonneg!s,&!#7<;>pow_pos!sN&!#8C74True!#8D=:pow!sf&K!#?k:!#Av<:comparison!t2>7!sL%eI!up5:ZM!s1';!s\%!w;$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@!sbA2I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#Gi<uni!t\?4kind!u`8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#77<!v>%1!sF<!#Lq&2!wG<8B!uI&C!zT@CZ!sT$Checker_sou!w|?bool!#MO>!sF$1!t@A=!t@0C!zl<4find!#CguEpi9epi_holds".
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
Hypothesis LAWS : env_laws psegs addr env frame client.
(** HarnessPro's five extra laws. *)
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
(** The musl calls the harness makes itself (the instance gives them from GzH/MuslSeal and GzH/MuslSys). *)
Hypothesis MKSTEMP : forall (T : Z) (slack : list byte),
  call_contract psegs env frame mkstemp_entry 112 [] (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)
    [(T, T + 12)] [] (fun _ => [])
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       a0 = wz T /\ client c s sp T 12 /\ bv_unsigned sp <= T
       /\ rw_cells psegs m T [CB 12 (gz_bytes TPL0)]
       /\ bytes_at psegs m (T + 12) slack /\ ((- (T + 12)) mod 8 <= Z.of_nat (length slack))%Z)
    (fun r _ m' a0' =>
       a0' = gzw (match r with inl fd => fd | inr _ => -1 end)
       /\ match r with inl fd => 3 <= fd <= 4096 | inr _ => True end
       /\ rw_cells psegs m' T [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]).
Hypothesis CLOSE : forall (O : list (ptr * Z)) (fd : Z),
  (fd = -1 \/ 3 <= fd <= 4096) ->
  call_contract psegs env frame close_entry 32 O (c_close gops fd) [] [] (fun _ => O)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = gzw fd) (fun _ _ _ _ => True).
Hypothesis REMOVE : forall (O : list (ptr * Z)) (P : Z),
  call_contract psegs env frame remove_entry 32 O (remove_path gops hops GZIO_NAME) [] [] (fun _ => O)
    (fun _ _ m _ a0 _ _ _ _ _ _ _ => a0 = wz P /\ bytes_at psegs m P (gz_bytes (GZIO_NAME ++ [0])))
    (fun _ _ _ _ => True).
(** A stack cell's bytes come in through [h_vla_open]. *)
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at psegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM psegs (k bs) s Q ms ->
  implM psegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM psegs (k tt) s Q ms -> implM psegs (gbind gops (h_vla_close hops) k) s Q ms.
(** The gz layer's API. *)
Hypothesis GZOPEN : gzopen_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame.
(** The temp file's fd facts, read off any env (the instance's env carries them for every fd). *)
Variable wr_ok : St -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.
Hypothesis GZCLOSE :
  gzclose_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok rd_eof.
(** The switch's 26 cases. *)
Hypothesis CASES : forall cs, 0 <= cs < 26 ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.

Theorem fuzz_one_ok : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
                              t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (d : list Z) (Data : Z),
  env c s m [] sp tp lo ->
  (lo + GZ_STACK + 131072 <= bv_unsigned sp)%Z -> (bv_unsigned sp mod 16 = 0)%Z -> frm0 fc ->
  a0 = wz Data -> a1 = wz (zlen d) ->
  bytes_at psegs m Data (gz_bytes d) -> Forall (fun x => 0 <= x < 256) d -> client c s sp Data (zlen d) ->
  0 < Data -> Data + zlen d <= lo -> zlen d < 2 ^ 31 ->
  implM psegs (fuzz_one_p gops hops gfuel d) s
    (hpost env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz harness_entry) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_HarnessTop ()) [] "##m3p%1p%2p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%|g002;Q!tt$2gS1;!tk$!tc&<O1Q1:O2S1=Q10Q11Q17!s@%>!s`%3LS1?!sA'5!sA%@O1pB1!uy$Ap,2Clp,2Stg003nS1Bg004LS1CQ1BO1Q1Bp,3envf4f3f5g004lS1Dg005LS1Ep,3ptrQ1BO2O1S1FfUfSf2O7g005lS1Gg006HS1HQ1Hf3p,8GZ_STACKO2g006eS1IQ!w<4!s%48!u+%JO1!s$5S1!sr%7CS1LQ19fVO2!s7%mS1MQ!uD$8GS1NQ!sE%WO2Q1IQ!x1%O!sP$8gS1PO3g009ES1Qf9O1Q1MQ1:fQg00:XS1RQ19f4O2O3!s?'Q!s:$g00;>S1SQ1Bf6O2O2!sl$<TS1Tg00=lS1Uf;f6g00?CS1Vf7O1O4g00@\S1WQ1B!tm%A=S1XQ1GQ1Pf0!t`$AXS1Yf0!tw$JO1O2O2i201xpB0120S1Zf8O3p,6clientf<f;f]f8Q!tW%9O2O5Q1YQ1Pf9O2!t#$Hf:!sD&;O2O2f<O2!sH$!s9$<!tB$B4S1[Q!wV&!ys&\!s6$;!s%-!s?&]O1S1^!s2%_O2S1`O2p,3STKg00BQS1aO1Q!uK'p,8stack_ofQ1aO1!tb$!s;3!y20!t_$Co!zT$!yx%p,2DSp,2IS!zn&4gopsp,4h!s,$5gfuelp,4addr!t%-!s|-!tm%p,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5frame!wK+p,4LAWSp,8L_c!sA&9L_f!sD'7L_cmonop,6L_csub!s9$fdropp,5GBINDp,4GRETp,7MKSTEMPp,6GZOPENp,8VLA_!s1%5CLOSE!}m,Q!}z$!s-$!yi$!#3eR?g00ER!w,3O3!~Z$!s%$!~h'!t$S=Q1>!sd$@O1S1bQ!s%$!#3T%^f]f\Q1FfWfUfYO7!vo'f_f^f\f]f[fXQ1DQ1E!tT%O2O1O7!sc&`f]f\g00Fj!y45!wx5fJO6!}f%Q1H!~e&Y!yy$HFS1c!#3u3<!#3f0d!|@$Wf[O7g00HdQ1U!zW:!z<&!yxc!v:$JfKOBQ1Qf7O1g00J>S1eQ1Uf_!u:,\O2Q!u53;Q14!#5w/2g00KWS1fg00L7S1gg00MOS1h!v0'PO2O1Q1fQ!sA$NgS1ig00P?S1jQ!s%Og00P^S1k!vS%l!s,%mO!#7U3n!s1,of7O2!xS$gO1O3O3O4Q!u\%`!u\,]!u\3^!sg,pO2!u0%Q1iQ1nQ1Vg00Q=!#6U$QZ!sB$BQ1P!t2$B!t2&1!tB0!t@'a!t@$!tC'^O2Q!t+%I!vx-!#5S%q!tM$!tH/mf8!s{8b!sx,_!u=3;Q!so&1!su1hfQ!wV'Q1hfR!s3/S!s3/T!s3/U!s3/V!s3/W!s3/X!s3/Y!s3/Z!s3/[!s3/\!s3/`O1!ww0!s$9!uv'c!uv,`O2Q1d!vT0o!#:=$!vT/TQ1UfdfPQ1VfOO1O4Q!#;n%ZfP!#;8-jfg!~03c!t/&O2fR!#:w%Q!#;P,SO!#;P&T!sD&S!sR$gO!#;P,TO2Q1`!sP'Q1Hfi!#:6/Q1!s'$!t>$gO2O2Q1M!tm$!#?D&hO2Q1OO2Q1PO3!sl$!s=$iO2Q1[Q!#<>2!#3o'S1rO2S1s!}d$S;!#3`2f[O4g00TY!s?4\!s?$V6!#;p\!#;e,!#;_z!#:|14LAWSg00WYS1t!v?%p+01gO2S1u!v\&G!}k$u!s1,OO2S1v!s4'N!s],i!w8&O2!#FP$!s+%g00XJS1w!w9$r!xQ&PQ1\O2S1x!sm'!s?-s!sf'S1y!s/%!sK'!sY$zg00Y2S1{g00YNS1|!t#%f1O3pB0000i212HapB0121Q1zQ1{!sf's!th-!sC$!tc%!~n$!tX+_!tX,`!tX,}!tX'!sv%!tC%_!tC,!t=7`!t=3!w%&fqO2S1~!v~0~O2Q!vs4fs!vp8f2g00Z2S20g00ZLg00[2!v>'!uA$eS21O1Q1}f5Q!s0%y!#>~&fg00[SS22g00\?g00\kS23!#7L$]TS24!sL$lO2Q!s<$Q!s7&jQ1kO1O2!s6'kO2O3O3g00^=O2Q1DQ22O1O3Q1C!s0$g00^iS25!t#%_GS26Q1BO1f1Q!s;$Q!s6'2g00_eQ1Bf2O2O4!|R$`!#@s$g00`ag00aES27!s8'b0S28g00bOS29Q29g00boS2:g00cOQ!sN&Q28Q!sD$Q!s?$d3S2;!sB;WS2<!tt%e!v@%PO2S2=g00eeS2>g00fLS2?!sA$]O2S2@!tr$foS2AO7Q!t#9Q!sz$Q2@Q2>Q!sc&3O2S2BO4Q2AO7O7g00gOQ29O1!sjB=!sj$!s_+8g00h1!sW,:O2g00hSf0f2Q!y$$iES2Cg00ieS2D!#5n$!s6$jEf0f2O2Q2DO3dg00k!#E+$Pf1O3O4i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!{_$5i264__x2!s4$6!z''!#M`&1O2S2EQ1Gf1f0!zb$2E!|$-5!s+$6f0!#KO=f}O3i277__arith!tR$7i287__sat22!s7$8i29!s7&0!s7$9i2:!s7%18!s7$:i2;!s7&9!s7$;!sN'<!s_&1!s7$<!sv'=!s=&3!s7$=g00kP!#Lz~!#Lz{!#8H19VLA_!#L+%5wr_okp,6rd_e!tk$L_rd_!su$8L_wr!s1%7GZ!sW&6REMOVEOQp,5CASESfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_!#K3$f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0p$1O!#76'!s+~!s+=i2>2cb!{m$>i2?2j!{y%?i2@2j!|;%@i2A3fc0!s3$Ai2B2F!s2%Bi2C3t13!s3$Ci2D3t1!se%Di2E3t1!sf%Ei2F3t1!sZ%Fi2G3s4v!s3$Gi2H3s1!s3%Hi2I3a14!s3$Ii2J3a!t%&Ji2K3a!t%&Ki2L3a!t%&Li2M3a!t%&Mi2N2a9!s2$Ni2O2a8!s2$Oi2P2t!s>%Pi2Q2t!s>%Qi2R2t7!s2$Ri2S4rest!s4$Si2T2dp!s2$Ti2U4file!s4$Ui2V1r!s1$Vi2W4s11o!s4$Wi2X4s10!s4%Xi2Y3s9!s3%Yi2Z3s8!s3%Zi2[3s7!s3%[i2\3s6!s3%\i2]3s5!s3%]i2^3s4!s3%^i2_3s3!s3%_i2`3s2!s3%`i2a3s!tQ&ai2b3s!tP&bi2c3tp!v8%ci2d3g!s3&di2e3s!s3&ei2f3ra!s3%fi2g3lo!s3%gi2h2m!s2%hi2i3s!wG&ii2j3m!yV$12ji2k4s0!vV&ki2l2!y?&l!|R~!|R-p$1Gi2m4GZS!#6A$mi2n4DLEN!tT$ni2o3DLO!s3$oi2p4DPOS!s4$pi2q3CLI!s3$qi2r4DRNG!s4$ri2s4DATA!s4$si2t2A!z/%ti2u2A!uX%ui2v3FRM!s3$vi2w2AL!s2$wi2x2!tB&xi2y3ENV!s3$yi2z4Dat!#Cs$zi2{1d!s1${i2|2l!x$%|i2}1s!s1$}i2~1c!s1$~i301mpB0130i312f!s=$31i321F!s1$2i332t6!s2$3i342t5!s2$4i352t!|e$35i362t!|d$36i373s!|W%37i383s!|W%38i392s!|?$39i3:2s!|?$3:i3;2s!|?$3;i3<2s!t<%<i3=2s!t<%=i3>2s!t<%>i3?2s!t<%?i3@2s!yX$3@i3A2a!sn%Ai3B2a!sn%Bi3C2a!sn%Ci3D2a!sn%Di3E2a!sn%Ei3F2a!sn%Fi3G2a!u7%Gi3H2!{-%3Hi3I2s!s>%Ii3J2s!s>%Ji3K2t!sb%Ki3L2t!sJ%Li3M2t!sJ%Mi3N2t!~Y$3Ni3O2g!s2%Oi3P2s!s2%Pi3Q2r!x3$3Qo").
Qed.

End Top.
