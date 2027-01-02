(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness MuslSeal HarnessPro HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import HarnessKit.
Import ITree.Exc.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_HarnessCase () := KReplay.lz_vm "#$e>C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz;GzContracts<gzflush_stmt!t1j3Lib5Image5psegs!u0y7!sd$pcI47Corelib4Init9Datatypes3nat00I45stdpp9bitvector;definitions2bv00K!sh+7Numbers7BinNums1N02!sD=8positive!sKI3!tx<6option00I!tX=Z!sD/!sf24list00I!w-l6GzDefs4gzst00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!v#G1!u?25Peano2le!wQ/!x;72!sEA!s~4Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!xq>Z02!{~kGzH;HarnessDefs6hworldK!xEA2!}Ln2FP4frm0!uGz5croom!wL83and!xM>!ua%1!{H=prod00!#3Px5ownedC!#3/?7Z_to_bv!y_<3ad!siB;bv_unsigned!z-@3!u]y3gzf!#71ymode_ok!t+y6api!t'm!};5cells!|sn3Mem8bytes_at!v1m5GzRel8gz_!t&$!|9,5Lists7ListDef6Forall!#5I=2le!z=@1!s`>!uFn!#9Z&zlen!|d=pow!tAj4Spec5Monad5implM!#3s<bool0!#5{mM9M!z0&P8run_op_p!uLu1MC!#;e;fstI!|Nm:GzioDecode3gop!vIo!t&/;dec_op_body!~\z7at_joi!z?>sub!vu=snd!#3?m6MState2MS!s{n5Frame3mkR!#A:<of_n!#4Yk!w%32jt!#>5;!#Fw&!#@rj6Common8PropExec7seg_rom!|{u9implM_ev!#MKn4Exec3!szq8StepFast;sf_evt_step!#:4oOps5gbi!{ql2Gz7GzWrite7!#QT%!t~s4gre!zT=!#EC$1K!#8n@2K!#PhC1!#D?@D!#E&%_obligation_1K!#N'?5Instr5instr05!sRG;branch_con!uJ$!#O1F4tree02!sSO1!~BD1!#PUH6bv_eqbK!#O1:!sm<?!s<2>!s}$!sE+:fetch_word!shZ8is_ecallI!wiM!#SBB!#;/$C:d!s-$_any!~Yw8sf_cong!xm<!upB>machine_result01I!snY=!sn'state!v;C3Sem2w0!|RA6bv_add!yrI4sex!#6Zw<sf_!|v&pc!#3>A1C!{A78eq_ind_r!#;Py6!vE$i!vkA9bv_!#QV$!#:snStepD!#RW&_!#5J&!w{D3Sem5alu64!#5iGaluop01!v]z8alu!v_$!#7EM8!~%~gT!#?]r8evt_doneC4!#DU%9micromega;ZifyClasses;rew_iff_rev!sQB5mkrel!{U9!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB7!uv&!#Gt24Znat5Nat2Z6inj_le!sH>9is_nonneg!t<69SatDivModCZ_mod!sP&!sW'!#I<:>pow_po!t#'!#_l74True!#Uq=:pow!sf9!#4t+:comparison!sp>7!sL%eI!uV5:ZM!vw,!s\$!z}$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#V9<uni!t\?4ki!#Be$!tXK!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!t^G4K!v<A1!v{<8B!um&C!yL@CZ!sT$Checker_sound!sXA=!sX0C!y`<4find!#UE;6length!#5#76!#=V$C:!#SJsCase4Case8c10_tail!|6@1!{pF5!xZI3!sMI5!v/89False_!|;5!sE%5!sE$!#m$3!#4U-!y>,!#ch$4List:!#ce$_inv!sE7?!sE,!vI$!#;lm3Arr9u8ro_rea!#AWn3Mem2wa!uE79nth_error!#Z[<to_nat!#LBY=ov!uE$!#gz$!#:P=8inj_succ!yuF8!#_4<eqb!vXn!#^o%A!#E3'lit_wrap!vL=eqb_eq!tRkGzH:!}]&Kit:zlen_cons!#ja<9mod_smal!}|7!#;`:2!}?D5Psatz06!sOK4!#7m=3Pol!#8]E!sp&2!u>N1!#4h?!#:fE7!z<F3!#4=73not!#@;<eqb_neq!#PTIzext!#M_@:bv_extract!#py=N!#WsL6BvBase@le!}`%_to!#Wq$!#45p3zxb!syrAzext!v''!u3$!#Nay9b_add!#U8~load_goal!#OkM6!sRHmsize!#Qsk!u/0?sf_install!u7$I!#S{C4core00K!sOJ!#`fI9bvmap_se!wex7s!#P]&!#YR9trans!w~N3!tt{btgt!#9ux6zxb_wz!t'n!#q}-9case!$=|n!$'l1;gzputc!t0r!#m_&6!t+%!#@#<ltb!#I2~7c0!#Efn!vZ2@gzsetparams!v_z;!t1-!vG~e7c9!#LR%!}aE!#oA/2!#Nu;4neg!#:tn7ZBridgeBinr64_!#ES-!t4v6zr!t$$!#M[7proj!#M=+4Bool!s'$=negb_true_iff!sG6>!sG$f!#Na$f!$7}y<zrd_keep_law!t1|i!t1~!#4G+!|fp!{`$Gzio!{d&:h_vla_openK!t0y8vla_init!$Eco!$0z,!t/$peek!#7bzs!u-zupto_nul!xIz;!xI%close!#66~7c1!#9W$!#;$:4la!$'$k!#sc6n!#p&I!#q^$:!tXz!#q^$ndi!yDo!#BA+8sz_fac!zKq!$=q&ro8zxb!#M9n!#4x1=gzfwrite!$ZKr!#sG+ste!#Ys<3mul!~}u8!uL'!#b%73and!$+b[>ms_svc_pending!$%+Y!$%t20!t\Z4!$6xm!#^|,;lift!tj&!t+u:interp_eff!#~,D4exec!tRu8step_gen!#7#~7c2_tail".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section Case.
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
(** HarnessPro's L_fclient and L_csub. *)
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
(** A stack cell's bytes come in through [h_vla_open] (HarnessPro's VLA_OPEN and VLA_CLOSE). *)
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at psegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM psegs (k bs) s Q ms ->
  implM psegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM psegs (k tt) s Q ms -> implM psegs (gbind gops (h_vla_close hops) k) s Q ms.
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).

(** The kit, at this section's variables. *)
Let igb := @HarnessKit.igb St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let pure_call := @HarnessKit.pure_call St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gz_room_mono := @HarnessKit.gz_room_mono St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let room_k := @HarnessKit.room_k St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let room_0 := @HarnessKit.room_0 St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let frame_carry0 := @HarnessKit.frame_carry0 St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_call := @HarnessKit.hw_call St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_gen := @HarnessKit.join_gen St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_stop := @HarnessKit.join_stop St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_after := @HarnessKit.join_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_after := @HarnessKit.gzf_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_local := @HarnessKit.gzf_local St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let live_after := @HarnessKit.live_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_mode := @HarnessKit.hw_mode St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_api := @HarnessKit.hw_api St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let mode_after := @HarnessKit.mode_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let room_after := @HarnessKit.room_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hroom_after := @HarnessKit.hroom_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_call_pre := @HarnessKit.hw_call_pre St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_same := @HarnessKit.join_same St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.

(** The temp file's fd facts, read off any env (the instance's env carries them for every fd): the write calls
    take [wr_okf], gzclose also the read side. *)
Variable wr_ok : St -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.

Lemma env_wr_okf : forall c s m O sp tp lo (f : option G), env c s m O sp tp lo -> wr_okf wr_ok s f.
Proof. intros c s m O sp tp lo f E g _ _. exact (L_wr_env _ _ _ _ _ _ _ _ E). Qed.

Lemma env_rd_ok : forall c s m O sp tp lo (f : option G), env c s m O sp tp lo ->
  forall g, f = Some g -> g_mode g = GZ_READ -> rd_eof s (g_fd g).
Proof. intros c s m O sp tp lo f E g _ _. exact (L_rd_env _ _ _ _ _ _ _ _ E). Qed.

(** Case 5, gztell(file): the model is pure ([GTell] is [ret]). *)
Lemma case5 :
  gztell_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 5.
Proof.
  intros GZTELL.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGztell HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 5)) with (wz 93204).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply pure_call; [eapply (GZTELL r file (room_0 _ _ ROOM) (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
                     [exact ENV | split; [exact GZF | reflexivity]
                                                                | exact STKB | exact AL | exact FRM] |].
  intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (A0 & RNG & GZF')).
  subst ms'.
  replace (ret_pc (wz 93212)) with (wz 93212) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF' | eapply hw_mode; exact HW
                     | eapply hw_api; exact HW | exact FRM'
                     | exact (room_k _ _ ROOM)].
Qed.

(** Case 14, gzeof(file): pure as well. *)
Lemma case14 :
  gzeof_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 14.
Proof.
  intros GZEOF.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzeof HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 14)) with (wz 92736).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply pure_call; [eapply (GZEOF r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
                     [exact ENV | split; [exact GZF | reflexivity]
                                            | exact STKB | exact AL | exact FRM] |].
  intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (A0 & RNG & GZF')).
  subst ms'.
  replace (ret_pc (wz 92744)) with (wz 92744) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF' | eapply hw_mode; exact HW
                     | eapply hw_api; exact HW | exact FRM'
                     | exact (room_k _ _ ROOM)].
Qed.

(** Case 12, gzoffset(file): lseek(fd, 0, SEEK_CUR) in the model, its result dropped. *)
Lemma case12 :
  gzoffset_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 12.
Proof.
  intros GZOFF.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzoffset HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 12)) with (wz 92988).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZOFF r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW)); [exact ENV | split; [exact GZF | reflexivity]
                                      | exact STKB | exact AL | exact FRM] |].
  intros x s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (A0 & RNG & GZF')).
  subst ms'.
  replace (ret_pc (wz 92996)) with (wz 92996) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF' | eapply hw_mode; exact HW
                     | eapply hw_api; exact HW | exact FRM'
                     | exact (room_k _ _ ROOM)].
Qed.

(** Case 18, gzclearerr(file): the handle after it. *)
Lemma case18 :
  gzclearerr_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 18.
Proof.
  intros GZCLR.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzclearerr HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 18)) with (wz 93256).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZCLR r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [exact ENV | split; [exact GZF | reflexivity]
                                      | exact STKB | exact AL | exact FRM] |].
  intros r' s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (GZF' & STEP' & API')).
  subst ms'.
  replace (ret_pc (wz 93264)) with (wz 93264) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                     | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                     | exact API' | exact FRM' | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP'
                                             ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)].
Qed.

(** Cases 22-24: zlibVersion(), zlibCompileFlags(), get_crc_table(), leaf functions the case runs through. *)
Lemma case22 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 22.
Proof.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  change (wz (jt 22)) with (wz 93308).
  rewrite GRET. apply implM_ret.
  do 5 step. apply evt_done.
  eapply join_same; [exact HW | exact FRM | exact ROOM].
Qed.

Lemma case23 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 23.
Proof.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  change (wz (jt 23)) with (wz 93348).
  rewrite GRET. apply implM_ret.
  do 4 step. apply evt_done.
  eapply join_same; [exact HW | exact FRM | exact ROOM].
Qed.

Lemma case24 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 24.
Proof.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  change (wz (jt 24)) with (wz 93048).
  rewrite GRET. apply implM_ret.
  do 5 step. apply evt_done.
  eapply join_same; [exact HW | exact FRM | exact ROOM].
Qed.

(** Case 13, gzrewind(file), its result dropped. *)
Lemma case13 :
  gzrewind_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 13.
Proof.
  intros GZRW.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzrewind HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 13)) with (wz 93232).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZRW r file (room_0 _ _ ROOM) (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [exact ENV | split; [exact GZF | reflexivity]
                                                      | exact STKB | exact AL | exact FRM] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', STEP'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  replace (ret_pc (wz 93240)) with (wz 93240) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                     | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                     | exact API' | exact FRM' | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP'
                                             ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)].
Qed.

(** Case 21, gzclose(file); file = NULL. *)
Lemma case21 :
  gzclose_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok rd_eof ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 21.
Proof.
  intros GZCL.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzclose HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 21)) with (wz 93216).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZCL r file (room_0 _ _ ROOM) (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW)
                     (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV
               | split; [split; [exact GZF | reflexivity] |];
                 split; [exact (env_rd_ok _ _ _ _ _ _ _ _ ENV) | exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & NONE')).
  subst ms'. cbn [fst snd] in ENV', NONE'. subst r'.
  replace (ret_pc (wz 93224)) with (wz 93224) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  do 2 step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp [b] d' s' m' None 0);
    [exact HW | exact FRAME' | exact ENV' | split; [reflexivity | intros g HH; discriminate HH]
    | intros g HH; discriminate HH | intros g HH; discriminate HH | exact FRM' | split; intros g HH; discriminate HH].
Qed.

(** Case 10 from 0x16d04: gzflush(file, flush), its result dropped. *)
Lemma c10_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) fl
    (ra t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzflush_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= fl < 256 ->
  implM psegs (gbind gops (gzflush gops gfuel r fl) (fun x => match x with (f, _) => gret gops (f, false) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz fl) a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) (wz dp) s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16dd4) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros GZFL HW FRM ROOM HFL.
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzflush HW) as (ENV & GZF & STKB & AL).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZFL r file fl ltac:(unfold in_int; lia) (room_0 _ _ ROOM)
                       (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV
               | split; [split; [exact GZF | reflexivity] |];
                 split; [rewrite gzw_small by lia; reflexivity | exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', STEP'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  replace (ret_pc (wz 93660)) with (wz 93660) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. apply evt_done.
  eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                   | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                   | exact API' | exact FRM' | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP'
                                           ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)].
Qed.

(** Case 10, gzflush(file, flush): the flush byte, or 0 with no input left. *)
Lemma case10 :
  gzflush_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 10.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase ()) [] "#,Z%p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000g001SS10p,2Stp,3ptrp,2DSp,2ISp,2Clp,4gopsp,5gfuelg002jp,8stack_ofp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,5wr_okOFg004HS11!t[&2Stg004gS12g005JS13g005hS14Q!s%1g006MS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g0072S1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag007TS1BQ1<!s%%g0082S1CQ1<O1Q1=g008R!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Mg009jQ!ut$:VS1E!uk$!uc&FO1S1GQ1<O2!uG'!ug$HO1S1Ig00;;S1JfRg00;US1Kg00<4S1LO1O2g00<SS1MQ1Bg00<mS1NfEg00=MS1O!t3$E!s+'!t<&PO1S1Q!s2%RO2Q!sM&!tS$SO1S1TO3g00=kS1U!y~@!y_%8GZ_STACK!yju6clientfSfRfQfNfMfKfJfPfOfIfHfGg00?IS1VQ1BfFfEO3S1WOOg00?if3O1g00A<!u23fVfKO5f2Q!uR~!uRPVfUfTfQfP!uV$SfRfLfKfJQ!uM%IfHO3!uJ$BYS1X!sk%fWfVfUg00C4S1Yg00CTS1Z!u@%Q1BO2O1S1[fQfOfRO7Q1X!tD'!s_$TfUfSfQQ1YQ1Z!{=%!sX%\!sR&!t1&TfSg00D4S1]!vC5!uV5fMO6g00EPS1^Q1;g00F6S1_g00FSS1`Q1;fQO2S1ag00G=S1b!~]1!z7$cO1!s$%S1dO2O2S1e!u:+g00G[S1fQ!#5S;!#5/ifTfSfLfMOB!tD%I5S1g!y]4MO4!sE%JSS1h!sE=L0S1ifSfQfNO3!s9%MNS1jQ10fSfKg00NfS1k!x]&JfIO3S1lO1!sf'P?S1m!#4'&!s7$`S1ng00Q<S1of0O2S1pg00QZS1qf0!~''4Q1:!vg%rO1S1s!vl%ti201xpB0120S1uQ1l!tb$!zK,WfTQ1e!te$R6S1v!tD$lO2S1wO5Q1XQ1qQ1ofKO2!s3$nQ1_fKQ1wO2fR!s:&qQ1wg00SLS1x!t\'!#4#%y!s6$E!s%-5!x_,zO1S1{O2S1|!t+-Q1_fR!}>-!#4]+!s%;r!sy'!s$,S1}O1S1~O2Q1a!t'&M!uQ$NQ1a!sw$8O1S20O2Q1oO3!tI$aQ1xQ!u%3FO1S21O1S22O1S23O1O2S24O2!s$?g00SiS25!#:%%0!},$Dg00UAS26O2S27g00UaS28g00W?S29!sQ$O1!{J6!#=r$4h!#=y,fNg00XSS2:g00Y0S2;!#:E&g00ZLS2<Q1TfJO2S2=O3O9fUg00[nS2>!#5X~!#5XLYfXfWfV!#84%PfOg00]MS2?Q1_fLQ!zD&!|-$KfJO3S2@O2S2AO2!sB%g00]jS2BQ!uo,Q2=O3S2CO2O2Q2COMg00^GS2Dg00_\S2EfIQ1^Q1;!yy$`Q1;fRO2S2FQ!#4#$!tV$HfGfFfR!sO%fMO2fEfDfCfBfAf@f?f>!si+fL!y=$5O1!t?$!sW%LO2f=!sI'!t+$G!s4&!u1%!s?%v!~U$O2S2H!s;'g00a1S2IfYO1!sO,!|H26O1S2JO1S2K!{M&2S2L!uK,2FQ!#6a1!sT%M!{{+2N!t{,!|c1E!s21!s%+9!|i5!tJ,Of<f;f:f9OOf8!u?,QQ1T!sG%Pf7g00bkS2QQ1<O1S2RfTg00cMS2SQ10O1O7O7f0!#9w%!y+$Q1[fSfQfT!#:e0ZfYfWfXfVfTQ!#:U0ZfWfVQ!#:PIPO6!xt3TO2S2T!xt&S2UfRfU!t-$Q!#9p~!#9p&WfVfOfPOB!t?$!#9k4PO4!s@$h!s@<ifVfTfQO3!s4$jQ10fVfNQ!#9W'MfLO3S2V!#9W%Q!#9R%uQ2V!#8Y1ZfWQ2UfN!}6&2VO2S2W!#8T-N!#8T-NQ2WO2fU!#8T'2WQ!#7p3U!#7p1~O2Q2T!#7812TQ!#70/2TQ!#6`B!y2/[fZfX!y6$U!y22[!yh%!y2IQ!y25UO2S2X!y2+YfSfV!y2~!y22XfWfPfQ!y2<Q!y2<!s@'ifWfUfR!y2/WfO!y2,NfMO3S2Z!y25Z!y22[fXQ2YfO!y2'ZO2S2[!y2/O!y2/OQ2[O2fV!y2,[!y25V!y27X!y23X!y22X!y2BQ!#<e,27Q28Q!#<KRRQ2:!#9P/<Q1TfNO2S2\O3O9fYQ!#<7~!#<7N]f\!{e$W!#Js%SQ!#<2$P!#<2/OfNO3O2S2]O!#</%Q!#<&1\O3S2^!v]%^OMQ2DQ2EfM!{v3!~p$_!#;x&UfT!#L$$fV!#;G%QO2!#Nf$fF!#<$&!#;x+P!#;x5PO2fAQ!#;m+]O!#;m0!#:O-2If]O1O2Q!#;;/_Q!#:t%2O!#=9$f=OOf<Q2Pf;Q2RfXQ!#9a1!#3;%]f\fZf[fYfW!#3;1^f[fZ!#3;JT!#3;4XO2S2`!#3;'afVfY!#3;~!#3;0[fZfSfT!#3;;T!#3;;!s@'ifZfXfU!#3;-ZfR!#3;+QfPO3S2b!#3;4b!#3;1^f[Q2afR!z2'bO2S2c!#3;-R!#3;-RQ2cO2fY!#3;+c!#3;4Y!#3;6`!#3;2`!#3;1`!#3;B!xl+_f\f[!xlKU!xl5YO2S2d!xl+efWfZ!xl~!xl2\f[fTfU!xl<U!xl<!s@'i!{z$V!xl/[fS!xl,RfQO3S2f!xl5f!xl2_f\Q2efS!xl'fO2S2g!xl/S!xl/SQ2gO2fZ!xl,g!xl5Z!xl7d!xl3d!xl2d!xl@!#9#dV!#9#7RO2S2hO3O9f]!#9#~!#9#Oaf`f_!#59$!#H>%!#9#$T!#9#/SfR!#9#$iO!#9#9hO3S2j!v]%j!#9#'Q!{t3ZO2S2k!#9#&YfXfPfOfNfZ!#8N%UO2fM!#9;%!#9/%!#9#+T!#9#5TO2fE!#9#,iO!#9#0RO!#9#/a!#9#4k!#9#,!#OB%OOf@Q2Pf?Q2Rf\Q!#Kb6af^f]!~uKW!~u5[O2!u|,\!~o~!~o2_f^fWfX!~o<X!~o<!s@'if^f\fY!~o/^fV!~o,UfTO3S2l!~o5!#\Y2bf_!v53\O2S2m!v8'V!z&'lO2S2n!#31-V!#31-VQ2nO2f]!#31+n!#314]!#316m!#312m!#311m!#31@!w|~!w|/`f_fXfY!w|<Y!w|<!s@'if_f]fZ!w|/_fW!w|,VfUO3S2o!w|5o!w|2cf`!w|3]O2S2p!w|'W!w|'oO2S2q!w|/W!w|/WQ2qO2f^!w|,q!w|5^!w|7p!w|3p!w|2p!w|>!#8,dZ!#8,7VO2S2rO3O9fa!#8,~!#8,Oefdfcfb!~U$]f\f[!#8,%X!#8,/WfV!#8,$sO!#8,9rO3S2t!v]%t!#8,'U!xw3^O2S2u!xw']f\fTfSfRf^!#7T%Y!#_>%OfN!#85&!#8,+X!#8,5XO2fI!#8,,sO!#8,0VO!#8,/e!#8,4u!#8,,!#KO%OOfDQ2PfCQ2Rf`!#8,0!~,~!~,,bfafZf[!~,<\!~,<!s@'ifbf`f]!~,/bfZ!~,,YfXO3S2v!~,5v!~,2ffc!x43`O2S2w!x4'Z!y$'vO2S2x!~,/Z!~,/ZQ2xO2fa!~,,x!~,5a!~,7w!~,3w!~,2w!~,?!va9]!va<!s@'ifcfaf^!va/cf[!va,ZfYO3S2y!va5y!va2gfd!va3aO2S2z!va'[!va'yO2S2{!va/[!va/[Q2{O2fb!va,{!va5b!va7z!va3z!va2z!va<!#5fd^!#5f7ZO2S2|O3O9fe!#5f~!#5fOifhfgfffc!}:$`f_!#5f%\!#5f/[fZ!#5f$}O!#5f9|O3S2~!v]%~!#5f'Y!xu3bO2S30!xu'af`!#oN%b!#55%]!#Y+%!#o^'fN!#5f+\!#5f5\O2fM!#5f,}O!#5f0ZO!#5f/i!#5f330!#5f,!#H6%OOfHQ2PfGQ2Rfd!#5f2!|j5_!|j<`!|j+ffdfa!|j/ff^!|j,]f\O3S31!|j431!|j2jfg!vs3dO2S3!#Gd'^!wg&31O2S33!|j/^!|j/^Q33O2fe!|j+33!|j5e!|j632!|j232!|j132!|j=!vE9a!vE+gfefb!vE/gf_!vE,^f]O3S34!vE54!vE2kfh!vE3eO2S35!vE'_!vE'4O2S36!vE/_!vE/_Q36O2ff!vE,6!vE5f!vE75!vE35!vE25!vE:!#4/db!#4/7^O2S37O3O9fi!#4/~!#4/Omflfkfjfgff!#B{$!#4/%`!#4//_f^O3O2S38O!#4/837O3S39!v]$39!#4/']!xs3fO2S3:!xs'efd!#gF%f!#3V%a!#T4%!#gV'!#{3&!tb&!#4/3`O2fQ!#4/+!to%!#4/,^O!#4//m!#4/4:!#4/,!#D8%OOfLQ2PfKQ2Rfh!#4/2!|N5c!|N+jfhfe!|N/jfb!|N,af`O3S3;!|N5;!|N2nfk!vY3hO2S3<!vY'b!|N';O2S3=!|N/b!|N/bQ3=O2fi!|N,=!|N5i!|N7<!|N3<!|N2<!|N;!v%%kfiff!v%/kfc!v%,bfaO3S3>!v%5>!v%2ofl!v%3iO2S3?!v%'c!v%'>O2S3@!v%/c!v%/cQ3@O2fj!v%,@!v%5j!v%7?!v%3?!v%2?!v%8!#3Odf!#3O7bO2S3AO3O9fm!#3O~!#3OOqfpfofnfkfj!#@d$!#3O%d!#3O/cfb!#3O$BO!#3O9AO3S3!$/L$3C!#3O'a!xq3jO2S3D!xq'ifh!#an%j!~v&e!#OV%!#a~'!#rb&!tb&!#3O3dO2fU!#3O,BO!#3O0bO!#3O/q!#3O4D!#3O,!#Ay%OOfPQ2PfOQ2Rfl!#3O2ifmfkfh!|2/nff!|2,efdO3S3E!|25E!|22rfo!v?3lO2S3!$2['f!|2'EO2S3G!|2/f!|2/fQ3GO2fm!|2,G!|25m!|27F!|23F!|22F!|29!uq+ofg!uq,ffeO3S3H!uq5H!uq2sfp!uq3mO2S3I!uq'g!uq'HO2S3J!uq/g!uq/gQ3JO2fn!uq,J!uq5n!uq7I!uq3I!uq2I!uq6!~{ej!~{8fO2S3K!~{$q!~{~!~{Quftfsfrfofn!#?X$!~{&h!~{0gff!~{%LO!~{:KO3S3M!v]$3M!~{+e!xo3nO2S3N!xo'mfl!#\d%n!~J&i!#Lk%!#\t'!#l^&!tb&!~{4hO2fY!~{-LO!~{1fO!~{0u!~{5N!~{-!#@m%OOfTQ2PfSQ2Rfp!~{3!{z$qfi!{z,hfgO3!{w4!sB%ifhO3S3O!|'2vfs!v:3pO2S3P!v:'j!|''OO2S3Q!|'/j!|'/jQ3QO2fq!|',Q!|'5q!|'7P!|'3P!|'2P!|'7!uX5jfiO3S3R!uX2wft!uX3qO2S3S!uX'k!uX'RO2S3T!uX/k!uX/kQ3TO2fr!uX,T!uX5r!uX7S!uX3S!uX2S!uX4!~[en!~[8jO2S3U!~[$u!~[~!~[Qyfxfwfv!~_$qfpfo!~[&l!~[0kfj!~[%VO!~[:UO3S3W!v]$3W!~[+i!xm3rO2S3!$:r&!t?$!#YY$r!~&&m!#K?%!#Yi'!#g4&!tb&!~[4lO2f]!~[-VO!~[1jO!~[0y!~[5X!~[-!#?y%OOfXQ2PfWQ2Rft!~[3!{a1lfkO3!{^2zfw!uo3tO2S3Y!uo'n!v|0mfl!v|%Z!{g/n!{g/nQ3ZO2fu!{g,Z!{g5u!{g7Y!{g3Y!{g2Y!{g5!uB/{fx!uB3uO2S3[!uB'o!uB0nfm!uB%\!uB/o!uB/oQ3\O2fv!uB,\!uB5v!uB7[!uB3[!uB2[!uB2!~%er!~%8nO2S3]!~%$y!~%~!~%Q}f|f{fz!~,$uftfs!~%&p!wg0ofn!wg%^O!~%:]O3S3_!v]$3_!~%+m!xt3vO2S3!$9`&!t?$!#WS$v!}P&q!#Iq%!#Wc'!#cO&!tb&!~%4pO2fa!~%-^O!~%1nO!~%0}!~%5`!~%-!#?#%OOf\Q2Pf[Q2Rfx!$&|2!vY,z!uU3wO!#al'q!v_0pfoO3O2!{E/r!{E/r!sT0qfp!w5%aO2fy!{Y,a!{Y5y!{Y6!tZ%xO2S3b!{c3b!{c2b!{c3!tn+s!tn/s!tn0rfq!tn%cO2fz!tn,!$;C5z!tn<yO2S3!$5_23!$5_13!$5_0!}Qev!}Q8rO2S3e!}Q$}!}Q~!}QPp+01Bp+01Ap+01@f~!}^$yfxfw!}Z&t!w[0sfr!w[%fO!}Z:eO3S3g!}Z%g!}Z+q!{'3zO2S3h!{-'yfx!#U^%!{T&fu!#HP%!#Un'!#`z&!tb&!}Z4tO2fe!}Z-fO!}Z1r!}Z0!un$!}]5h!}]-!#>%%OOf`Q2Pf_Q2Rf|!#<`2!{'$u!{'/v!vN0uft!vN%iO2f}!{',i!{'5}!{'<|O2S3j!{'3j!{'2j!{'1!t_+w!t_0vfu!t_%kO2f~!t_,k!t_5~!t_<}O2S3l!t_3l!t_2l!t_-!|bez!|b8vO2S3mO3O9!x@$!|e~!|eTFp+01Ep+01Dp+01C!|o'}f|f{!|k&x!wb0wfv!wb%nO!|k:mO3S3o!|k%o!|k+u!|k3~O2S3!$47'}f|!#SN%~!|:&y!#F`%!#S^'!#^>&!tb&!|k4xO2fi!|k-nO!|k1v!|k4F!|k5p!|k-!#<k%OOfdQ2PfcQ2Rp+01A!|n3!{$$y!vD0xfwO3O2O2!sW$!{$+!sI/yfxO3O2!{94!#5D$!{<:!su&S3q!{?3q!{?2q!{?/!tL5zfy!tL<C!tL?BO2S3r!tL3r!tL2r!tL+!|ce~!|c8zO2S3s!|c'F!|c~!|cTJp+01!yw$Hp+01G!|m1!#:h,!|o&|!w`0{fz!|o%tO!|o:sO3S3u!|o%u!|o+y!|o2!t?$O2S3v!|r&!tK,!#Qk$!sG$!|J&}!#EZ%!#Q~'!#\>&!tn&!|{4|O2fm!|{-tO!|{1z!|{4J!|{5v!|{-!#<4%OOfhQ2Pfg!|{&E!#:k5!vK-|f{!{,<F!{,?EO2S3!$4{23!$4{13!$4{+g00dl!{/a!wF$!{28}O2S3xO3O9S3yp+01I!{5~!{5TMp+01Lp+01Kp!{D'!{:$!#932!{5%p!{@$!wk/~f}!{8%z!{8;xO3S3{!{8%{OMS3|!#3=1!v5'3|O6!{V&|!{V6FO2S3}!{V-!tl%!#D^$!sG$!s[%p!#6E$!#Z[%!{_+!sx+!u:&!{\3!s=$O2fp!{_-z!{_2}!{_4M!{_5}!{_-!#:~%OO!#{]+O!$x%0E!$x594Q21O1S3~!$xq%40!s/'!s,&2!$xB+S43O2S44fj!|g&H!|g,!wN%!%5y~!%5yNp!z15!#6E+!z+,!#6c+!#6T,!z/%!wm$f0O3OO!#h:$!sV+B!#h@'!sU$f1!#hC&!#]'/!sP$f2!#]-$n!x}&D!{9/!tE$f3!#=y+KO2!#4I1!sZ$f4!#4L'g00fHS45!{7$5!#3PdH!#3P75O2S46!#;\&O!#3M~!#3MRSp+01!z9$Qp+01Pp!#3a9I!#3M+F!vo3Ef5O!{-$7!#3P946O3S48!|j$48OM!#34&p!#;2+!#37/LO2S49!#37%S4:!tY1!#=A,!sS$!~d,GO2S4;!#GO&!#QD'!#3F-F!#3F-S4<!sc,FO2S4=fv!#3L+!uF%!#3L,5!#3L3SO1O2S4>!#3O/49!#3O%S4?Q2O!#4x&OOfqQ44fp!~J&N!#<3,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5f}!#33~!#33R!#:9;!#BR+!#Bk+!#B\-!#:<%Q1Y!yS$!#360!sY$A!#36/@!sP-!#3<8A!sH-!#3B,C!{-3B!sN-!#3H%J!#3H7C!sO/!#3N&g\S4@!#3N3g00i<S4A!#3SC!%:/$Q1BO2S4B!s`%jRS4C!#45E!#4-+GQ1oO8Q4B!su+!se'Q27O2f0g00kl!t[E!tM$mAS4DQ1DQ26f1g00maS4EO4O7i262x0i271fi281zn2001126000120127128!%@o%4F!#5K$N!#5K~!#5KR!#5F1Op!#5F5p!#7t$!#5K&E!#9<3!xr/S4GO2S4H!sK'!s@&2S4IO2!s5+MO6!#5K%B!#5K5KO2S4J!#5K'!tY2!#_K&!sP$Q4=!#590!#hn&!t{,!#5;-!#5x,EO2S4Mfu!#5;,!u0$!$MK&4IO2S4O!#5:/R!u@%P!#5:0J!#5:'QQ2O!#C2&OOS4RfpQ44fo!#5=%M!#5=&g00nAS4SQ1H!tn$E!#At8!%;7/4!s87!s>/4Q3~O1S4T!#B/&U!#B<-VO1!s$AS4Wg00ndS4XQ1HQ4WO2O3S4Yg00oWg010CQ4SQ1GQ1OQ22O1S4ZQ4X!s7&!t,$2O3!sI'o!sA-U!sA-3Q1QO1S4[!#Dr/23!tS,\Q4XQ4[Q4\!tN%]O4S4^!sU$6O1S4_Q2Dg0115S4`Q1<Q!s+@g011b!%=t$4ag012OS4bQ1<fqO2Q4aO4Q!s5%xO2S4c!s8/~O2S4d!sr'a!s<%Q4O!s^&S4e!sQ'!z[$O2S4f!tN1!sZ+M!t:1|O2S4g!sL32!t$,hO4!t&/BO2S4i!uX7!sb&fv!sa+j!tB'=O2S4k!t34L!sP+l!t1/AO2S4m!u592G!sZ+n!t>&zO2S4o!tT3s!sN+pO4!u9$2R!wd=!s\'w!s\+q!t^,!~^$r!vg4P!sR&!u1/!}[$s!t&9u!t&+t!s8&{O2S4u!sN3t!sN+v!t',Q4KO2!u0>Q4L!xF1}O2S4w!sL4Q!u'6@O2S4x!s}:N!s}1yO2S4y!u%3r!u%+z!w3%O4fpQ26!{Z%31S4{Q1;Q!#4m'1oO2S4|O3S4}!s9'!%Qn1E!#3c/!#Ni&!}M'~!s1+50O2S51!sl7EQ42O1S5!#O='S53O2S54n010!s#$20000S55!#5i4O7g013^S56Q1=Q1IO1S57!ud$IQ4YO2S58O2Q1MQ57g0148S59Q10Q44O2Q58O3dS5:Q56Q26Q4EO2S5;Q1MQ26g015:S5<Q4YO1Q4E!sP$=Q!t5&Zg016:S5>!#?T$5?O1S5@Q4bQ5?Q4DQ!s?$Q4^Q4_O4O2S5A!tS&@g016fS5B!s~%5A!s~$Cg017WS5D!wN%94S5Eg01:<S5FQ2D!{u=!s+%zQ4y!xj&xQ!#3h$r!y<4k!sH&wQ!#302CO2S5G!sW1!|d&Q4;O2Q!~T%!#3R'nQ4uQ!{Z%!}dE!#5t$S5H!t>,LO2S5I!{#4>!{X-!#5j'jQ4gQ4t!|n/:!|nB<!{o+!#7-4?!t2-!#4g9!#Kt,!#N^,!#FV0!t0+oQ!#4d&O4fqf0!#K`72i291ypB0129!|z%Q!|u'g01;CS5JO3g01;hS5K!s>$4g01<MS5LQ4[!s7$]O3O3S5MQ!sG'!#?S&_O2S5NO3S5O!|;-101Q55g01=8S5PQ4}Q43Q50Q53Q4_Q4[Q4]!{0$BQ!}L%Q!s4'!},$RO9O4Q4}Q26!|$%f!sK$S!|#%Q4}f0O3S5T!sF$TQ!#UQ6!#H|F4B!sP$!#HlPK!#Hl%!#G:%R!#G:~!#G:RVp+01Up+01Tp!#Un&!#GD+Np!#Un'!#G:+I!z#3H!z#,S5UO2S5VO2S5W!#E,$5X!#G0-S5Y!~{Ft!|P$aO4Q5G!~{$S5Z!}B,NO2S5[!{p>p!#;s%5\O2S5]!~+&^!|M$!#3N1FO2S5_!}R:o!s`&`!t'3JO2S5aO2S5bQ!#?E0EO2S5c!sj'n!~-$qO4O4S5d!#4#Du!t?&e!sw,OO2S5f!~O9!#Hw$VO1O2S5g!#<k5MO2S5h!t54!#6w$S5iQ4xQ5H!#4W,!#Kf4!tN$j!#Kf&5k!#4w@!#KU-I!#KU+S5lO2S5m!#42'i!s_;Q5j!#K$&5n!uH6DO2S5o!tK?5V!#5B,wQ4j!#5@$S5pO4S5qft!#4}$f1Q51Q!#=E4rfs!#5e%Q!#ZG0:1KpB112:f1!#3['g01>YS5sO3g01?9S5t!#;S$?WS5uQ5Jg01A5S5vQ13Q14Q1PO1S5wO1S5xQ4SQ5x!#J\%!s/$O2O3S5yO2S5zO2!uG$MQ1<f0Q4|O3i2;1bpB012;S5{Q!t8$!wu-oQ5!#rD$5{Q5!#7U$|!#]]+!x>&!s:$S5|!sR&g01A]S5}!sd+6g01CBS5~g01CjS60Q5JQ5L!tm$;Q5yO3O3S61g01DVS62!sD$x!s>%6!t{%Q61Q4|Q1<eO3Q!#Xf$5YQ!w<$51!vx5Q!#O}8EQ!#O?&!#B9%63Q!#Nh$63!vD$64g01F6S65Q60!#Ni,!sR$6!#NN%66!#Nd7!w-$Q5yO4S67Q4_!#4=85ZQ!#3i'5^!#<y&|O2S68!#3K&5_Q!~3'5pO4!$OG+!#OU,!#D{,69O2S6:!yv7S6;Q56Q!#D3'64O2S6<!#D3&Q!#D-$51O2Q6<O3dQ!#Cx&Q5<Q64!#Cs&!sj$!#CX3!u\$O!sx$=!#CX&Q5B!s^%6=O3dg01FbS6>!yi$<Q5EQ!#CIGj!|n$aO4Q5o!#CI$5!#O~35b!}@&b!{1$O2S6?!#7'3GO2S6@!wF1e!#6r2K!~s$6A!#6o$!#7Z+n!#4s+!#6_D!#9L$S6B!tK,PO2S6C!sJ-!#6_3W!#s}%!#4:%!y-,`Q4mQ5i!#6>?!t,$!$f~&!#6;LJ!#6;,6E!#5$+!#Fr+!#6836!$fV&!ty-c!t8@!#=]0I!#=],6FO2S6!w^$H!#Eq-qO!#Dg&uQ6:ft!{1&R!#Dh0<1tpB012!~m&f0O5g01H?S6I!~p&6;g01IXS6J!#~/&!#9%%2IQ1KQ1L!|@%KO2S6LQ2?Q6L!sA$L!v/%MO3!s^&5lQ2?Q5l!#O\$6NO3g01JCS6O!s|$B!sM%O1Q1Bf0!#b{$!s9-Q1Bg01Jh!s9%f1f0O3S6PO1!#Fw$!#cS%6QQ6LQ5lg01KFS6R!t$'!s%/_!t/0!s19_!sS&56!tF%KlS6S!tT+LOS6TQ1_!tT$2O4O2i2=1m!sc$=i2>1n!s1$>S6Up!#aU&I!sr%!s1$O2Q6K!yL'g01M3S6VQ11!ts,2!v}%!tk91!#Gu%2If0O1O2!ur'W!wV'!t%'!sN&!z]-XO<OBS6YQ6MQ6NQ!v?82?!v?E!sJ$!v?+Q!v:'Q6TQ2?!v5,!v0%!v'%!w_%Q6Y!y4'Q1oQ!umN6WQ1LQ1o!uK'!y[$ZO<OBO<g01MXS6[Q!#ef$V!zW+2Q1n!#BZ+!v$/\Q6O!tJ'J!tD$ng01N?S6]!si%!s\,!w4'!s6&O2!w-46XO<frO4Q6\g01NaS6^!#4<%Q1nQ1o!#4L-g01OFS6!#3A&R!tr%1op!#o3&!sW$1RO2S6`!s4'Np!#vF$RO2O2!&<d$!s+%g01P7Q1yQ1{O2S6a!$EL$Q1yO2S6b!se'{!#p3%oQ1|!sf'S6c!s/'d!sN'!s\$eg01P_S6fg01Q;!t&%f1O3pB0000i2?2Ha!wZ$?S6gQ6eQ6f!sf'|!tk-!sF$hf1Q56g01Q_g01RE!t4'O2Q6beO1S6iQ6c!wK$Yg01RfS6jO1Q1CQ6j!|%$SRS6k!~O$O2S6lg01T0S6m!~t$g01TNS6ng01U2S6o!s;'U]S6pg01V<S6qQ6qg01V\S6rg01W<S6s!}{%WgS6t!s1%XJS6u!tS$5O2S6vg01XmS6wQ!|K1xO3S6yg01YPS6zg01Z7S6{!{]$yQ!sT&!zT$|O3O4g01ZZS6}O7g01[:Q!tn&Q6rO2S6~g01[\f0f2!#[d%5s!#>/$26g01\Nf0f2O2Q5s!#>2$]:!t+%f1O3O4S70i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x!#6'$!$-4$!#7r%!&4{%!uY%71Q2?Q71!#BY%!x4$Cf0p+01PO1i2D7__arith!s|$Di2E6__sat9!s6$Ei2F!s6%8!s6$F!s<'G7!s<$10!s7$Gi2H4cstr!s4$Hi2I3HK!sA%IO4!#9[3g01]YS72Q1BQ5UO2!tw%3!tw$3Q2IQ!sA%!#r0'!#lE$e!#9k&WQ5XO3S74eQ74g01^9S75!t0,JQ6GO2S7!~A%!#Vc~!#Vc+M!#Vc0T!#Vc~!#VcRXp+01Wp!#Vm/!#w36Nf0!#V&+!#EWEqQ4d!#AM%c!#EW$!#CO+!#A#&6A!sH%!#I,+!#D$'HO2S77!sW0!#DG&!#EM+L!#B-$lO4Q!#Ey+n!#D#+!#EJD!#GJ$S78!tH,QO2S79!#Bt8!#7|$X!#EJ1!#H#&5eQ4iQ5`!#EJ?!t,$:!#EJS!#>|'!#Ds,Q5o!sY;Q7:!#EG4_!t5@!#EG0J!#c#9!#IE+O4fvQ6:fu!#E>%S!$Do-pB0128g01^US7;!yy6!#]h+!z'8p!$4b5Q6F!tc'!#<+%!$AS7p!$]V-!#}%%Q6H!$sH'uf!{^%f9fpfoQ!#?&'W!#?&6W!#?&/7<!#?&4Q!#>}$W!sW-!#>}-W!#>}<sO4S7=Q7<Q!#>{$X!#>{1!y}$S7>Q6!xp'RO2S7?!#>|+KO2Q!#>q1M!#>q5S7@Q6aQ6dQ6gQ6hQ!#<q%YQ!#<i1`:S7A!#:R%!#<_'`XS7B!#:j+pQ6q!s%$rQ6n!s=9sQ1BQ6|g01a<S7CQ6|O4Q6}O7!sXGcS7D!#<I&sO2S7E!sc&O7Q6~Q7!#9,$@!#;:$!#;1$!$KU&oQ1o!#A,+sO2O2f!sU%D!#:6$!#:B-!#:7$!#:/$!#:$%YQ2?Q76Q4IO2f0O6i2J1!sB%JO4OBi2K3sf!s_%K!{F$:!#\Z'Q4EO3g01bJS7F!#i7~!#i74J!#9R0Q!#9R~!#9RR!~H7!~>8!#i7+H!#472G!$1K/7GO2Q!$184!#:+Cv!#f>&Q4i!#X]%h!#5d=!tX$!#5L/!#\E&!#Tc05iQ5]!#XC%!#72'n!#ca-!#9w85`!#WP+!#9Y7U!#9Y1!#u4&5H!#UA+!#9Y;NO2S7H!#9YSH!#9Y6!#u++!#9Y4H!#9Y4G!t5?7G!s~-!#w+&O4O4fsQ54fr!#9?%P!#fZ-Q75!#GS$Q26Q26p-0f0Q6fg01biS7In0112;!#gH&i2L1e!}Q$Lg01cFQ4Ef0O6Q7IQ7FQ7If0O2!~/&!#Q`$:!sf&1!#u:$f0O1!sF$:i2M2b!#3C$MOBQ!$JllG!$Jl6!$9T,7J!$Jr&!$<M~!$<M~?Q!$;{'!$JQ07JO3S7K!xr$7K!}o+!$9R:O7O3!x;%!#L3$!wx%3!s+$4!s+$!#IL$!t+&!$GN~!$GNQ!#@V1!vA,!$Se+!#5R+!#@M,!$Ed/V!#^3'!$GU0!s`$E!$GU/!s_&f2f1!sT$!$GY8E!sL&3!$Sw$!$G]-G!#6s2F!sR&4f!sP$O!$Ga%NO!$Ga6G!sS&5f4!sS%!$Ge%1cb!tR%f6f5g01dA!s5%!v$$!sZ&6f5O3S7Lf2O5O5!sR$O1g01de!ue&!y&$J!ue0I!sb&7f6!ue%S7M!#B8'1^Q1>f7O2S7Ng01f>Q6EO1S7Of4Q56Q1@g01gPQ1?Q7Mg01gn!#5K'!$Ip$!#Bo27>Q7?Q!#AwFQ!#Ar1!#@|BQ7CQ6x!#AQ'!#@j:!#@g$!#7?&!#@_N!#sr%7OO2O;Q1MQ1=!|<$?O1S7PO1S7Qg01hNS7R!w3'Q7O!#G+'4Q4bQ7P!w3$?Q7NQ1Y!sb&S!y$$3Q!#gG'!#g?%K!#TH$!wD%TO1S7UO1S7VO1S7WQ1_Q2IQ!s>%X!#\h$7Y!#gR'1_Q1_Q7!%{5,S7Z!s3/[Q!sT$!#gbF6QQ7WQ7[!#bKQ7V!sZ-!s]+K!s]+Q7!#47$0S7\g01iSS7]Q7UQ7Z!s[<7\Q7]Q7TQ7X!#J4%7XO2O<O<O<Q7YQ7Y!s='YO2O<!#KS+X!#KS6X!#KS0^!#KS;X!sW-!#KS-X!#KS<tO4Q7^!{_&Y!#KP1!&^o$6^!xN&9O2S7_!sJ-Q7_!sH%_p!#KI'!#Kl+M!#Kl4O!#Kl5!|p7B!|s46l!|nJtQ!#`5%xO3Q6z!s7'v!#J{&!z>$`O3S7a!}:B!#_%4Q7!wO-!#_9%!sv$b!#_%+!#]?'f?O2O1!#??%!}o<i2N5cstr!tN%N!}~/!#^a'!#^9+!#TT,VQ1Bf8f7O3O3S7cO2O1!|8$!#^N&!#7S$7c!tw$!$^3%7O2!#ek$3S7deQ7d!z7,Y!z77Y!z71e!z7<Y!sW-!z7/Y!z7=uO4Q7e!z7&Z!z72Z!z71:O2S7f!z70f!z7-N!z72N!z75P!z7fg01j7S7g!#RsVQ7CQ6v!z/&S7hQ2QQ6qO1Q7hO8!z?Fp!uD%f!wN$i!#kA,!z00@O2O1f5!#Fk%!#8{@!z%0!vJ'!y<$8O2O2S7jeQ7jQ!$^F5!#R2|Of:!#R1,V!#G/~!#G/RZ!{5$p!#dg/!#]b7!#R1+M!#Ag2L!}l&:f9O3S7k!#R8$lO!$k0%f9O2O2f9!$\K,J!#OL5SO2S7!&C\&S7n!tN1!#H\$p!#EF&S!#R6+NO2S7!|-$!#^x6!to$!#^}&!#P,/M!#P,-S7p!sx,MO2S7qf}!$\p+7lO2S7r!#b9/7k!s_%s!#RG/!~@$S7t!$\x/7m!$8v&7uQ2O!$^U&OOfxQ44fw!#JI%U!$3q+Y!$LJ$!#U`D5iQ4m!#hD%@!#Q]27sO!$:44RO2S7v!#R687!$Yv'5c!#i9'f!#Sw9!#j,$S7w!sc'oO2S7x!$?K%!$UR'nQ5GQ5eO!#i6Gx!sz&y!t~,!y-$z!tx4t!uQ,!#iT'78Q5oQ6B!#VL,7n!#V/@7p!uh+_!sB4u!t2-7!sf:!$UH&!#jI+O4O4fx!$KO/7sQ4|O3S7{!$=_77|!xr5O7Q5:Q5=Q5CQ5DQ!$5AL5`Q4i!ta%!u',!#j:;f;f:O3S7}!z]%~!uh-z!uh37x!vH,!y2&!$Re0!w}'!|Y,OO!#o8'!y^,n!wl,!y$E!{C%S80!y$,TO2S81!uQ9!}<%[O!#\]/!{U+7wQ5cQ78O!#\]>!t,$2!#\]SN!#\]6!}J5!t>+82!#\]3!$^o9!w|5!#4n$7}!#o30!|v-O4fyf0fx!yl&V!$5J-pB!$S/37sQ5JO3Q5MQ!$RF37|Q5PQ7{!$RA6QQ!$R'%7{Q26Q!$Qy+!s|%~!{\$f0O3!t<$!sA-!zF5=f<!uD%!sZ,!#hF~!#hF3Sf>!#=:,Z!#=:~!#=:R^p+01]p+01\!{C$p!#{,9T!#=:+Q!yD3!#RV$Bf>f=O3S83O3O2S84!#=:'=O2O2f=!#hMH78Q5!$k\&r!zk?8!x@$S85!#9~5VO2S86!{W>!u>$!{D,4s!#i''[!}J95G!#32%7!sm3R!#45+!#jF+nQ6@Q7y!#45G5!$Se%8!#|G,W!~z,!#426^!#420!s]+UO2S89!un4!#7Y$S8:Q77Q80!#4P?WO2S8;!#4PSQ!#j/7!$T^91_Q8;!#j/4I!t5?84!#4;,_Q7w!#4;'|Q5rf{!#4<%Y!#dA-!$Q^2!~}:<f;!~}-S8<Q5sO3Q6Z!#O}&oQ5!s?$=dS8>Q8=Q5tQ1BQ5|!sD$!$3]%j[S8?!$Pn%!t25?f>!{}%@!zt%Af0O2S8B!t9$!#~@$f1Q1of0O!#4|&!st+!{I$1oO2S8C!ti%!$0s$8A!tN+Q8?f0!sJ&D!sz/0Q1NQ8@!'>G,:!#El%8Eg01k8Q8@O1S8F!tE/8E!sq&G!t=%1!#ZH$X!t:,1!u5%H!sF&MQ!#e%&S8I!#|7%8JQ6P!sX,2f1O2S8K!sX$S8L!#P^%8L!sd&3f2O3S8M!$<h'l\!t4%f1n20!#9,&12!s-%!#\y$!$A3&!tn%8J!x^$=!s+$>!up%!wI/Af@!#eH$!'B[@!s%~!s%:}!$U:-!s$wS8NO2S8O!$;&%S8P!{@&!s9$O3S8QQ!#|z~!#|z6WfB!#;Z,^!#;Z~!#;ZRbp+01ap+01`p+0!#56$!#;d+!#R4,!#;Z+U!#;Z2T!z3&BfAO3S8!&tl$8S!#;Z'AO2S8TO2fA!#;]H8:Q4s!#5T%!#6T:!#;]$RO2S8U!#8m7ZO2S8V!#6d=p!#9:&W!#6i'h!#;`&!#O>2!se'6@!#9T%X!sp3VO2S8YO2S8Z!#;f$!$89+nQ4rQ88!#;fG77!t/&[!u@,[O2S8\!u~9!#;i$b!#;i9Y!#:r2aQ5_!t/&]!#9z,a!#?m&S8^!#;w?!tY$_!#;wSU!#Uy/8`!w7+!$$z91_Q8_!#;z3!$=~4!#;z/S!#<z/87!#;z&p+01AQ51p!%ZO$Rp+01]!$#121BQ8U!#9X%1BQ1Nf0Q8N!#:%$!#9U,_Q8!&{^,S8ag01m<!{b+!$d@%BQ1NQ8a!sg,!t0&1N!#eA+BO2S8b!sr/c!sV&!tR&!#;%$!tJ,8cg01n]Q!sN$!#en+c!#en6c!#en/8d!#en;c!sW-!#en-c!#en;!vd$O4S8eQ8d!#et%d!#et1d!tE%f!#eU%W!$9W$8g!#eX+W!#eX4Y!$9W68hQ6_!vS,EO2S8i!uQ/j!vS&!so$8j!s1,!s<,!w</G!#;Y%!#kg$8NO!#fqHBQ1VQ6jg01o@S8kg01olS8lQ1Bg020US8m!s1%1!#=5$b!tm+ng021_S8o!s>$K!wr+1S8pO2O3Q!sk$Q!sF,!$^&$8q!s9'LO2S8rO3O3g022HS8sO2!#hQ&O3!$<R+234S8t!sr$!#o6$kQ1Bf!||$uf2!#yy&O4f!#z,'O4!#p?'!#i%9!#hT-!#iKV!$Rg$6O2S8vQ6zQ!#p_+!s}_8vQ7Dg023RQ1BQ7`Q13Q1zO1O3!t+4B!#kP[y!$?@HyQ!$?;'!yb$!$?8&O8O8!#k}Bi2O4__x!#VD$!#z['p!#E6&Q1_f1!#sD$8wO3Q1qf!&dq0oQ1_f3!{r/xO2Q1qQ8x!{?6!#m$-!s+$Of0!#=]2]Q2!#Dc$2HfAfBfEO5!#m>@i2P!$T>%!#ts$P!#mI-!#5d,8c!#5\$!#4c'd!#4c6d!#4c0y!#4c;d!sW-!#4c-d!#4c?AO4S8zQ8y!#4c%e!#4c1e!tE%{!#4c%X!#s:1X!#4`4Z!#s:Gp-0!u:$!#s=1!}c/!}H&f1Q6l!}YQ!#{1F!}=%PO2S8|!#{<+|!}Bg!|<%8!sr3g0245!s]7f3O6!|$GQ4__p!$&3$Q!v^'!y`$!$\?$3Q7if3!{?:Qf0Q7IQ2Hf7fAO4!{$A!zo/!s+$:!s+%!#ux%!s4%J!s@/!s8'!$Hu,8<Q4EO3Q!#S59Q8B!sF$!#RW9C!sc%!#RD5D!s]/0Q8EQ!#Qp-G!s^%1!#Qe1H!$JQ%24YS8}Q8IO1!#<:&~Q8}Q6PO!#Uy&8K!sR$S9!zz'90Q8}Q8M!sY'g0252!#QOC!$p@%!tX&8~!wL$9!s+$0Q8P!sy$QO1!%$L%5uQ8WQ5vQ!%%D+!}_&!%%I%!#DW'3S91O2S92O!%%N'=!%Kq$93Q1=Q7PQ93Q!$3j'^f0!$3i01<g025SS94Q1>Q1;g026>S95!s1&gS96Q1>g027ES97f0O1O4O3S98O2S99Q2Ri2R2bsn101!ug%21112R00!t'+8ES9:Q1^Q1>fCO2O1S9;O2S9<!w|&;S9=!%';1p+01UQ9!#FV$!sD%7QQ!$5g-!su%BO2S9>Q7SO3S9?O2Q7QQ1MQ!up-f0Q!tt$!tn69<O3i2S1o!tT$S!tQ&9:Q9>O1S9@!vm&93Q6?Q!t|,Q56Q93!#G{%9@O2S9AO2Q!v^'Q!vY$Q!vT$Q97Q9?!vP%g029X!t%$O6!wU,]Q8`!wV,f:!'B33Q8WO2!v$'5}!v7-6!%>;%8W!%,^+91O3S9BO3S9Cg02;9!sD$x!s>$!{z%93g02<Z!tM+9C!#8Y'7PQ9!%\S$RS9DO5S9EQ9A!$/1%93Q!s5$Q93!%->+!#Un~!#Un,XfC!#Un,_!#Un~!#UnRcp!#Us4!#jY1!#Us$!#Un+V!#?72U!#Un%Cf!x#$FO3O2S9GO2Q8bO2fBOMO6S9H!#Rn<!s+$87Q4f!#QT$9IQ!%'<:!tI%9F!#PA/S9JQ!#S@+!s]'8Z!st&KQ5[!#UH'!#wL0!#T-&!#U7+WO2O2S9L!#U4%!#Uw'nQ5IQ!#S=$S9M!#w-D!#X#$S9N!#TU+\O2S9O!uN9!#NN,!#Rh+!#W~'8XQ5hQ8]!tL%P!#Tf;!t0$Q!#Tf'S9R!tl:!#Ti3V!#ib6!#Z4;_Q9Q!#Tf0S9S!#X[/!s]79GO2S9T!#Tl'!#X|$S9U!uM%V!#Tr$BQ5!#Tz%!#Tr$^!%8_A!s%+!%aC7!%Tv&5wO1O1S9W!#a~39X!s95Y!%9I%9Y!#:?$Zg02>;g02>gQ4E!%9,%!%9C'1OQ!sk$!sQ$[!%9i,KO1S9\!sL-!%34$3Q91O5S9]!$-0;!{6/9KQ9<!z}$S9^!{$%!z>'9VO4S9!x-$!%ge'!%9V,!%V~+O2S9`!vs8O7S9aQ!%9V-9ZO2S9bO!%9V14O2Q9b!%9V29Z!%9V@!uZ$O4O2S9cO!%9V,!s^$9cO3dg02?SQ10!t_'!tl%!#8h%YQ9BO3!#8/'9DQ9;Q!$'a$1Zg02A7S9dQ1AO2Q4DQ!s1$g02A`g02BI!w;$<Q9[f0!}`=!|m%8Q4r!{,&eQ!$qs:!#k>-DfCO3S9f!#45/Q!~;,!sf'9L!s}&g!|[$!#42$!$&j+!xO%N!#422X!}s%h!#42%!#4a'n!~d/i!#42D!#6M&j!#42+]O2S9k!uW9!#Mu,!#42,!zF'8[Q5[Q8X!tL%l!#42;!t0$m!#42,n!tl:!#423W!#426!#8W;_Q9m!#422o!#fR5!x3<!#5M$9!&qe$9p!#5M,!#87$S9!%N[$9rO4O5p+01C!zV&54Q5NO3!}-%2R!sC%_!%4-'0!$3A%9aO2S9sf0g02C9Q9sO1O;!#?`%9HQ!}o'!}P:!%F~;!#501!#5H2!#5`4E!s%4z!#5G2t!s3/u!sD1O1S9v!s95w!#5z&w!#5O$xQ!%H@-!%o{-!sd$!%H=,OQ3~!#J#$!sF&u!sF,!#J9$9tO1S9y!#JJ%9!$K1$9zO4S9{!$==A!#>z>_Q9G!+0M&5!u<%|O2S9}O2S9~!{Z0!#6i-S:0!#6l':1!#6l8!wB-4!vA':!#6~-:3!#6~9!#6{0xO2S:4!#6{19`O2Q:4!#6{3x!#6{A{!#6{&:5!#6{/xO1Q:5O3dQ!%INL!#5o16?!}%%:6!#5N-9g!w7&!#MF'D!%0-$!#:^$:7!#5T$!#4j&9r!#>1$CQ:!|[+!|Y$!$6=3<Q5~Q60Q9T!#JJ,zO3O3S:8Q9~g02DUS:9Q1<Q:8!#4D1Q9TO2Q9|!~@$9~Q62!sn$x!sh$Q5}Q9G!sD%6O5!}U,!xX'!x#:!}UC4!s;=EQ!+G8$S::!|e4:;!s95<!|x&:<!{n$:=Q!%R:2M!|]/!si$!|},!#?g-!t?$!|x-!|p'!$T{%:>O4S:?!|p0!{b%!xM&PQ!#E$OyO2O2S:@!#D~,!#DU&!#C{$O4S:A!|_9EQ!|M,S:BO2S:C!|PG:=O2S:D!|P2:3O2Q:D!|P3:=!|PA!v&$!|P%E!|P/!s^$:E!|P`!#4H2p!zB$S:F!#<l,S:GQ9OQ!|F/S:H!wW-lQ!#<M1:6Q6CQ!#;O&!#:`$!|s+C!|sI8Y!|s,:>!|s%IQ:@Q!|n&!+BB2Q8YO!$[W%2Q:@Q62!si$x!sc$!#UJ%!x|&!|p1!xi&!xG:!|p4!#:u-!#Iu4!s%F2!yh-J!|v3!s$,S:K!s95L!};'L!|9%Mg02E!&'n6!sc$!&'n,EQ1S!si%N!sE$JO1S:OQ4XQ:NQ:O!st%PO2S:Q!}/&!v6'6:!{W:S:R!{Z1MO2S:S!{Z3CO2Q:S!{Z4M!{ZBQ!{Z+T!{Z0MO1Q:T!s^$!$M66!zVA!#3/=W!#oe$:U!#C{/!{%1S:!#P+%!%DK%!{'=9!#C&%:CQ5LQ:N!s2$PO3O3Q6:g02E_Q:BQ69!wD$P!#mo%69O2O5O4Q!%W'$9HQ:R!#``-fC!#b{$!#[v~!#[v,YfD!#[v,`!#[v~!#[vRdp!#[{4!$GV6Z!#[v+WQ9pO!$2B&CO2S:WO2S:XfC!%CO:!#5L$!ya&gQ!%aL+!#>z,!y#+!|5&!y$7!%>E$;Q!$$S28fQ8gQ8h!#~E@Q8k!#}N&m!s+$nQ8qO3Q8rO3Q!#}78!#rM&u!#r;-S:Y!#r>`!#r8$!#F2%2S:Z!#|T8!skAv!$o'+:Z!#zk%9|O2!#|>'!#qeB!s+$!$v</f1Q7b!$@y'1Q1_f!#BE%3!#y~F\Q1l!$?c$!y0$IO2fAO3!tA$!$z>H!#yl%bQ9}!#ph':WQ!%Mn~!%Mn0ZfE!}^-a!}^~!}^Tep!}c5!}D$!}c3!}^,X!wg3W!#X;%EfD!%&w$S:[!wu+DO2S:\O2S:]fD!%NPF8^Q5I!#8,$!#TQ+!#8^/f0!#YC/k!#9129h!#ao%!sY-!%iu%!~}&!#b]0!#XF&!sQ%p!$;/$O2S:^!#YO$!#Y~+n!#X%+!#YLD!#[p%:_!t+%!vs$O2S:`!uK8!$#]-!#[p59NQ5fQ8[O!$<=>!t,$a!$<=S!%%\$!#<D+!#ET=:a!$<53!$bn4!sZ/:[O2S:b!#IP'!#]-&!#ED&D!#7=%C!#7=%`!#7=38!#|1%1_!}k$yO2S:c!#3b'!zRD!%Bu,3S:!$o'$:e!{4-f0O2Q:\!#4<$!t>$!%mg1WQ2IQ8pO1S:fO2S:g!#:Q-!%,D%2!#:R%O1S:h!#Fa'hO2S:i!%,R':UQ!s4$!%,2I:gQ:UQ!%mA^!%lT$W!tx%!%lT'WO2Q:fQ1y!%-6Q8pQ1y!#A?%!uX$<OBQ:iQ:i!s;&:iO2O<Q!$/|28{!$|H+EO2S:j!$|H-:jO!$|H+Y!$041Y!$044[!$|HL!$044!#<P,!#;L?7aQ6zQ!%dq%!%'W'!#;[&7`O3O3Q:Z!$8r+!#;XQQ7b!y[%f0Q8wO2f1O!%c\'!#;M'!yn+KO2!#if$_!$|XT!%c>1W!%'c5V!#hz&!|91k!#Z0%:i!%'k,!{\'!|{$!sI$2S:l!{w/:cO2Q:WO2O3eQ9pf;!$7]':lQ:X!#<o+eQ!#<o~!#<o0[fF!#<o,b!#<o~!#<oRfp!#<t4!$SA+!#<t,f0fE!#<-G]Q5!#;G%!$wE4!#7;$8i!#7g-!#:/+!sR':^!#</4F!#<//!$gF0!#;%&!#</+!+$Y$!#<+$!$Qo,!#:a'!$fWDI!tQ-!v,$O!$fT?f!#;~1!#>S&9jQ6CQ9N!#;~?_O2S:m!#;~SY!#;~2v!sT;Q:m!#;~3!#r<1!#n>@XQ1W!$s[1!#?o+!#<8$E!#<8%D!#<8%a!#<85!%ci$!#Cz6!$ZQ1!#Ni7p!$Z[+:dfDfEp!%dT>!%dO<p+01IQ:!tF$!%+i+!%+T6ffCf~f}f>OYQ:]f0O6pB212JQ:F!s3-9;g02G;fC!#O#R!%=J<!$L1:!$Iy87h!#MkC7DQ!%aY,S:n!#NM':n!%6PGtQ1XQ7iQ1qf1!%al%!#MS-f0fJfC!#8nG!#8h&2O6O4OB!s$%!s:$K!s+$!$@4A!%W1:!s+$MOBi2T3ZL!uC%Ti2U3ZL!sH%Ui2V3RD!s3%Vi2W3BR!s3%W!%W_mK!%W_77LO2S:o!%WZ&!&Lm~!&Lm~!&Lm=7L!#N8$!#Y9'!%W|1:oO3S:q!#Eo$q!&{O0FQ5k!t:1!}>2OQ5ap!%6t2!%ns'5mQ5\fy!%6U+!tS%!#4v,7!%uX$5gQ2LQ5nQ2O!%oK&OOftQ44!&Fo8!%YMAi2X2d!sD%Xi2Y2b!s2%Y!$E9$i2Z1l!$@\$Z!zl%2112812ZfgfEfAf5f1O5Q5F!z5hC!'&\7~O2S:r!z4'J!z4~!z4T!#7@6!#737!z4,A!z43@f~!$xK%!z08rO3S:s!z0%sOMf0O7f0i2[2HP!wo$[i2\3ms'!s3$\O:i2]3_H!#:J$]!xi%!x9%n2011000010121!$JJ,!#4A$2!sLCi2^4DPOS!s4$^!sTE_3_H6!s3$!&;P%n21!tO?3!tuH4!tGE`3_H5!s3$`!sSEa3_H!{p%a!sSEb3_H!|K%b!sSEc3_H!|~%c!sSEd3_H!}/%d!vKCi2e3_H!s3%e!t$Ef2_H!s2$f!sR?2!sR$g4ROOM!sT$gi2h3FR!s3%h!s+$5i2i2H!#<=$ii2j2H!%up$ji2k2fc!s2$ki2l1F!s1$li2m2t!xp%mi2n2t!w[%ni2o2t!w:%oi2p2t!vq%pi2q3s4v!s3$qi2r2a!{+%ri2s2a!so%si2t2a!so%ti2u2a!so%ui2v2a!so%vi2w2a!wA%wi2x2a!vx%xi2y2a!v7%yi2z2t!sJ%zi2{2t!sJ%{i2|2t!sJ%|i2}2r!&:k$}i2~2d!|s%~!s+$;i302dppB0130i314file!s4$1i321r!s1$2i334rsa!uK$33i342t!sY%4i352g!s2%5i363sp!tD$36i372lo!s2$!uv%=i381s!s7$8i393m!xK%39i3:4s0st!s4$:i3;1!wK$3;i3<1k!s1$<g02HX!#6-?!#726!#6D~!#6D0Q1TOFei3=4GZFL!u&$=o").
Qed.

(** Case 0 from 0x16c94: gzputc(file, c); a negative result ends the call. *)
Lemma c0_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) cc
    (ra t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzputc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= cc < 256 ->
  implM psegs (gbind gops (gzputc gops gfuel r cc) (fun x => match x with (f, r0) => gret gops (f, r0 <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz cc) a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) (wz dp) s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16d4c) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros GZPC HW FRM ROOM HCC.
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzputc HW) as (ENV & GZF & STKB & AL).
  assert (ROOM1 : gz_room r 1).
  { eapply gz_room_mono; [| exact (proj1 ROOM)].
    assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]).
    assert (2 ^ 32 = 4294967296) by reflexivity. lia. }
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZPC r file cc ltac:(unfold in_int; lia) ROOM1 (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV
               | split; [split; [exact GZF | reflexivity] |];
                 split; [rewrite gzw_small by lia; reflexivity | exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  destruct RES' as [A0 _]. subst a0'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(split; apply Z.leb_le; vm_compute; reflexivity) ROOM)
    as HR'.
  pose proof (gzw_sign rr RNG') as SG.
  replace (ret_pc (wz 93524)) with (wz 93524) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. if_cases K; zify_cond K; cbn [snd] in K.
  - (* r >= 0: the join *)
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; apply (proj1 SG); exact K).
    apply evt_done.
    eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM'
                     | exact HR'].
  - (* r < 0: goto exit *)
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; apply (proj2 SG); exact K).
    do 2 step. apply evt_done.
    eapply join_stop; [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM'
                      | exact HR'].
Qed.

(** Case 0, gzputc(file, c): the byte, or 99 with no input left. *)
Lemma case0 :
  gzputc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 0.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase ()) [] "#,[qp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g02J9g001SS10p,2Stp,3ptrp,2DSp,2ISp,2Clp,4gopsp,5gfuelg002jp,8stack_ofp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,5wr_okOFg004HS11!t[&2Stg004gS12g005JS13g005hS14Q!s%1g006MS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g0072S1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag007TS1BQ1<!s%%g0082S1CQ1<O1Q1=g008R!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Mg009jQ!ut$:VS1E!uk$!uc&FO1S1GQ1<O2!uG'!ug$HO1S1Ig00;;S1JfRg00;US1Kg00<4S1LO1O2g00<SS1MQ1Bg00<mS1NfEg00=MS1O!t3$E!s+'!t<&PO1S1Q!s2%R!sg$Q<S1SO3g00=kS1T!ys@!yT%8GZ_STACK!y_u6clientfSfRfQfNfMfKfJfPfOfIfHfGg00?IS1UQ1BfFfEO3S1VOOg00?if3O1g00A<!u23fVfKO5f2Q!uR~!uRPVfUfTfQfP!uV$SfRfLfKfJQ!uM%IfHO3!uJ$BYS1W!sk%fWfVfUg00C4S1Xg00CTS1Y!u@%Q1BO2O1S1ZfQfOfRO7Q1W!tD'!s_$TfUfSfQQ1XQ1Y!{2%!sX%[!sR&!t1&TfSg00D4S1\!vC5!uV5fMO6g00EPS1]Q1;g00F6S1^g00FSS1_Q1;fQO2S1`g00G=S1a!~R2Q!{a%bO1S1cO1!s$%S1dO2O2S1e!uB+g00G[S1fQ!#5P;!#5+ifTfSfLfMOB!tD%I5S1g!ye4MO4!sE%JSS1h!sE=L0S1ifSfQfNO3!s9%MNS1jQ10fSfKg00NfS1k!xe&JfIO3S1lO1!sf'P?S1m!#4$&!s7$`S1nQ1Sf0O2S1og00QZS1pf0Q!~J&4Q1:!vb%qO1S1r!vg%si201xpB0120S1tQ1l!t]$!zN,WfTQ1e!t`$R6S1u!t?$lO2S1vO5Q1WQ1pQ1SfKO2!s3$nQ1^fKQ1vO2fR!s:&pQ1vg00SLS1w!t\'!#3w%x!s6$E!s%-5!xZ,yO1S1zO2S1{!t+-Q1^fR!}A-O2!uX-!s%8q!sy'!s$,S1|O1S1}O2Q1`!t'&M!uQ$NQ1`!sw$8O1S1~O2Q1SO3!tI$`Q1wQ!u%3FO1S20O1S2!t%%2S22O!s$@g00SiS23!#9v%0!},$Dg00UAS24O2S25g00UaS26g00W?S27!sQ$O1!{B6!#=g$4h!#=n,fNg00XSS28g00Y0S29!#::&g00ZLS2:Q1SfJO2S2;O3O9fUg00[nS2<!#5X~!#5XLYfXfWfV!#84%PfOg00]MS2=Q1^fLQ!zA&!{~$KfJO3S2>O2S2?O2!sB%g00]jS2@Q!uo,Q2;O3S2AO2O2Q2AOMg00^GS2Bg00_\S2CfIQ1]Q1;!yv$_Q1;fRO2S2DQ!#3w$!tV$HfGfFfR!sO%fMO2fEfDfCfBfAf@f?f>!si+fL!y:$5O1!t?$!sW%LO2f=!sI'!t+$E!s4&!u1%!s?%u!~M$O2S2F!s;'g00a1S2GfYO1!sO,!|E26O1S2HO1S2IO!zG+J!uK,2DQ!#6a1!sT%K!{x+2L!t{,!|`1E!s21!s%+9!|f5!tJ,Mf<f;f:f9OOf8!u?,QQ1S!sG%Nf7g00bkS2OQ1<O1S2PfTg00cMS2QQ10O1O7O7f0!#9w%!y+$Q1ZfSfQfT!#:e0ZfYfWfXfVfTQ!#:U0ZfWfVQ!#:PIPO6!xt3TO2S2R!xt&S2SfRfU!t-$Q!#9h~!#9h&WfVfOfPOB!t?$!#9c4PO4!s@$h!s@<ifVfTfQO3!s4$jQ10fVfNQ!#9O'MfLO3S2T!#9O%Q!#9J%tQ2T!#8V1ZfWQ2SfN!}6&2!v8$U!#8Q-N!#8Q-NQ2UO2fU!#8Q'2UQ!#7m3U!#7m1}O2Q2R!#7512RQ!#7,/2RQ!#6`B!y2/[fZfX!y6$U!y22[!yh%!y2IQ!y25UO2S2V!y2+WfSfV!y2~!y22XfWfPfQ!y2<Q!y2<!s@'ifWfUfR!y2/WfO!y2,NfMO3S2X!y25X!y22[fXQ2!sb$!y2%XO2S2Y!y2/O!y2/OQ2YO2fV!y2,Y!y25V!y27V!y23V!y22V!y2BQ!#<e,25Q26Q!#<KRRQ28!#9P/:!{b&S2ZO3O9fYQ!#<7~!#<7N]f\!{e$W!#Js%SQ!#<2$P!#<2/OfNO3O2S2[O!#</%Q!#<&1ZO3S2\!v]%\OMQ2BQ2CfM!{v3VO2S2]!#;x&UfT!#L$$fV!#;G%QO2!#Nf$fF!#<$&!#;x+P!#;x5PO2fAQ!#;m+[O!#;m0N!sR,Q2Gf]O1O2Q!#;;/]Q!#:t%2M!#=9$f=OOf<Q2Nf;Q2PfXQ!#9a1!#3;%]f\fZf[fYfW!#3;1^f[fZ!#3;JT!#3;4!|%$^!#3;'_fVfY!#3;~!#3;0[fZfSfT!#3;;T!#3;;!s@'ifZfXfU!#3;-ZfR!#3;+QfPO3S2`!#3;4`!#3;1^f[Q2_fR!z2'`O2S2a!#3;-R!#3;-RQ2aO2fY!#3;+a!#3;4Y!#3;6^!#3;2^!#3;1^!#3;B!xl+_f\f[!xlKU!xl5YO2S2b!xl+cfWfZ!xl~!xl2\f[fTfU!xl<U!xl<!s@'i!{z$V!xl/[fS!xl,RfQO3S2d!xl5d!xl2_f\Q2cfS!xl'dO2S2e!xl/S!xl/SQ2eO2fZ!xl,e!xl5Z!xl7b!xl3b!xl2b!xl@!#9#dV!#9#7RO2S2fO3O9f]!#9#~!#9#Oaf`f_!#59$!#H>%!#9#$T!#9#/SfR!#9#$gO!#9#9fO3S2h!v]%h!#9#'Q!{t3ZO2S2i!#9#&YfXfPfOfNfZ!#8N%UO2fM!#9;%!#9/%!#9#+T!#9#5TO2fE!#9#,gO!#9#0RO!#9#/a!#9#4i!#9#,!#OB%OOf@Q2Nf?Q2Pf\Q!#Kb6af^f]!~uKW!~u5[O2!u|,\!~o~!~o2_f^fWfX!~o<X!~o<!s@'if^f\fY!~o/^fV!~o,UfTO3S2j!~o5j!~o2bf_!v53\O2S2k!v8'V!z&'jO2S2l!#31-V!#31-VQ2lO2f]!#31+l!#314]!#316k!#312k!#311k!#31@!w|~!w|/`f_fXfY!w|<Y!w|<!s@'if_f]fZ!w|/_fW!w|,VfUO3S2m!w|5m!w|2cf`!w|3]O2S2n!w|'W!w|'mO2S2o!w|/W!w|/WQ2oO2f^!w|,o!w|5^!w|7n!w|3n!w|2n!w|>!#8,dZ!#8,7VO2S2pO3O9fa!#8,~!#8,Oefdfcfb!~U$]f\f[!#8,%X!#8,/WfV!#8,$qO!#8,9pO3S2r!v]%r!#8,'U!xw3^O2S2s!xw']f\fTfSfRf^!#7T%Y!#_>%OfN!#85&!#8,+X!#8,5XO2fI!#8,,qO!#8,0VO!#8,/e!#8,4s!#8,,!#KO%OOfDQ2NfCQ2Pf`!#8,0!~,~!~,,bfafZf[!~,<\!~,<!s@'ifbf`f]!~,/bfZ!~,,YfXO3S2t!~,5t!~,2ffc!x43`O2S2u!x4'Z!y$'tO2S2!#lp/Z!~,/ZQ2vO2fa!~,,v!~,5a!~,7u!~,3u!~,2u!~,?!va9]!va<!s@'ifcfaf^!va/cf[!va,ZfYO3S2w!va5w!va2gfd!va3aO2S2x!va'[!va'wO2S2y!va/[!va/[Q2yO2fb!va,y!va5b!va7x!va3x!va2x!va<!#5fd^!#5f7ZO2S2zO3O9fe!#5f~!#5fOifhfgfffc!}:$`f_!#5f%\!#5f/[fZ!#5f$!wB$!#5f6zO3S2|!v]%|!#5f'Y!xu3bO2S2}!xu'af`!#oN%b!#55%]!#Y+%!#o^'fN!#5f+\!#5f5\O2fM!#5f,{O!#5f0ZO!#5f/i!#5f4}!#5f,!#H6%OOfHQ2NfGQ2Pfd!#5f2!|j5_!|j<`!|j+ffdfa!|j/ff^!|j,]f\O3S2~!|j5~!|j2jfg!vs3dO2S30!vs'^!wg'~O2S31!|j/^!|j/^Q31O2fe!|j+31!|j5e!|j630!|j230!|j130!|j=!vE9a!vE+gfefb!vE/gf_!vE,^f]O3S32!vE432!vE2kfh!vE3eO2S33!vE'_!vE&32O2S34!vE/_!vE/_Q34O2ff!vE,4!vE5f!vE73!vE33!vE23!vE:!#4/db!#4/7^O2S35O3O9fi!#4/~!#4/Omflfkfjfgff!#B{$!#4/%`!#4//_f^O3O2S36O!#4/835O3S37!v]$37!#4/']!xs3fO2S38!xs'efd!#gF%f!#3V%a!#T4%!#gV'!#{3&!tb&!#4/3`O2fQ!#4/+!to%!#4/,^O!#4//m!#4/338!#4/,!#D8%OOfLQ2NfKQ2Pfh!#4/2!|N5c!|N+jfhfe!|N/jfb!|N,af`O3S39!|N59!|N2nfk!vY3hO2S3:!vY'b!|N'9O2S3;!|N/b!|N/bQ3;O2fi!|N,;!|N5i!|N7:!|N3:!|N2:!|N;!v%%kfiff!v%/kfc!v%,bfaO3S3<!v%5<!v%2ofl!v%3iO2S3=!v%'c!v%'<O2S3>!v%/c!v%/cQ3>O2fj!v%,>!v%5j!v%7=!v%3=!v%2=!v%8!#3Odf!#3O7bO2S3?O3O9fm!#3O~!#3OOqfpfofnfkfj!#@d$!#3O%d!#3O/cfb!#3O$@O!#3O9?O3S3!$/L$3A!#3O'a!xq3jO2S3B!xq'ifh!#an%j!~v&e!#OV%!#a~'!#rb&!tb&!#3O3dO2fU!#3O,@O!#3O0bO!#3O/q!#3O4B!#3O,!#Ay%OOfPQ2NfOQ2Pfl!#3O2ifmfkfh!|2/nff!|2,efdO3S3C!|25C!|22rfo!v?3lO2S3!$2['f!|2'CO2S3E!|2/f!|2/fQ3EO2fm!|2,E!|25m!|27D!|23D!|22D!|29!uq+ofg!uq,ffeO3S3F!uq5F!uq2sfp!uq3mO2S3G!uq'g!uq'FO2S3H!uq/g!uq/gQ3HO2fn!uq,H!uq5n!uq7G!uq3G!uq2G!uq6!~{ej!~{8fO2S3I!~{$q!~{~!~{Quftfsfrfofn!#?X$!~{&h!~{0gff!~{%JO!~{:IO3S3K!v]$3K!~{+e!xo3nO2S3L!xo'mfl!#\d%n!~J&i!#Lk%!#\t'!#l^&!tb&!~{4hO2fY!~{-JO!~{1fO!~{0u!~{5L!~{-!#@m%OOfTQ2NfSQ2Pfp!~{3!{z$qfi!{z,hfgO3!{w4!sB%ifhO3S3M!|'2vfs!v:3pO2S3N!v:'j!|''MO2S3O!|'/j!|'/jQ3OO2fq!|',O!|'5q!|'7N!|'3N!|'2N!|'7!uX5jfiO3S3P!uX2wft!uX3qO2S3Q!uX'k!uX'PO2S3R!uX/k!uX/kQ3RO2fr!uX,R!uX5r!uX7Q!uX3Q!uX2Q!uX4!~[en!~[8jO2S3S!~[$u!~[~!~[Qyfxfwfv!~_$qfpfo!~[&l!~[0kfj!~[%TO!~[:SO3S3U!v]$3U!~[+i!xm3rO2S3!$:r&!t?$!#YY$r!~&&m!#K?%!#Yi'!#g4&!tb&!~[4lO2f]!~[-TO!~[1jO!~[0y!~[5V!~[-!#?y%OOfXQ2NfWQ2Pft!~[3!{a1lfkO3!{^2zfw!uo3tO2S3W!uo'n!v|0mfl!v|%X!{g/n!{g/nQ3XO2fu!{g,X!{g5u!{g7W!{g3W!{g2W!{g5!uB/{fx!uB3uO2S3Y!uB'o!uB0nfm!uB%Z!uB/o!uB/oQ3ZO2fv!uB,Z!uB5v!uB7Y!uB3Y!uB2Y!uB2!~%er!~%8nO2S3[!~%$y!~%~!~%Q}f|f{fz!~,$uftfs!~%&p!wg0ofn!wg%\O!~%:[O3S3]!v]$3]!~%+m!xt3vO2S3!$9`&!t?$!#WS$v!}P&q!#Iq%!#Wc'!#cO&!tb&!~%4pO2fa!~%-\O!~%1nO!~%0}!~%5^!~%-!#?#%OOf\Q2Nf[Q2Pfx!$&|2!vY,z!uU3wO!$&R'q!v_0pfoO3O2!{E/r!{E/r!sT0qfp!w5%_O2fy!{Y,_!{Y5y!{Y6!tZ%xO2S3!$\523`!{c2`!{c3!tn+s!tn/s!tn0rfq!tn%aO2fz!tn,!$;C5z!tn<yO2S3!$5_23!$5_13!$5_0!}Qev!}Q8rO2S3c!}Q$}!}Q~!}QPp+01Bp+01Ap+01@f~!}^$yfxfw!}Z&t!w[0sfr!w[%dO!}Z:cO3S3e!}Z%e!}Z+q!{'3zO2S3f!{-'yfx!#U^%!{T&fu!#HP%!#Un'!#`z&!tb&!}Z4tO2fe!}Z-dO!}Z1r!}Z0!un$!}]5f!}]-!#>%%OOf`Q2Nf_Q2Pf|!#<`2!{'$u!{'/v!vN0uft!vN%gO2f}!{',g!{'5}!{'<|O2S3h!{'3h!{'2h!{'1!t_+w!t_0vfu!t_%iO2f~!t_,i!t_5~!t_<}O2S3j!t_3j!t_2j!t_-!|bez!|b8vO2S3kO3O9!x@$!|e~!|eTFp+01Ep+01Dp+01C!|o'}f|f{!|k&x!wb0wfv!wb%lO!|k:kO3S3m!|k%m!|k+u!|k3~O2S3!$47'}f|!#SN%~!|:&y!#F`%!#S^'!#^>&!tb&!|k4xO2fi!|k-lO!|k1v!|k4F!|k5n!|k-!#<k%OOfdQ2NfcQ2Pp+01A!|n3!{$$y!vD0xfwO3O2O2!sW$!{$+!sI/yfxO3O2!{94!#5D$!{<:!su&S3o!{?3o!{?2o!{?/!tL5zfy!tL<C!tL?BO2S3p!tL3p!tL2p!tL+!|ce~!|c8zO2S3q!|c'F!|c~!|cTJp+01Ip+01Hp+01G!|m1!#:h,!|o&|!w`0{fz!|o%rO!|o:qO3S3s!|o%s!|o+y!|o2!t?$O2S3t!|r&!tK,!#Qk$!sG$!|J&}!#EZ%!#Q~'!#\>&!tn&!|{4|O2fm!|{-rO!|{1z!|{4J!|{5t!|{-!#<4%OOfhQ2Nfg!|{&E!#:k5!vK-|f{!{,<F!{,?EO2S3!$4{23!$4{13!$4{+g00dl!{/a!wF$!{28}O2S3vO3O9S3wp+01I!{5~!{5TMp+01Lp+01Kp!{D'!#6=$p!#930!{5%p!{@$!wk/~f}!{8%x!{8;vO3S3y!{8%yOMS3z!#3=1!v5'3zO6!{V&|!{V6FO2S3{!{V-!tl%!#D^$!sG$!s[%p!#6E$!#Z[%!{_+!sx+!u:&!{\3!s=$O2fp!{_-x!{_2}!{_4M!{_5{!{_-!#:~%OO!#{]+O!$x%0!$x/-!s;120O1S3|O1S3}!$x-+S3~!s,$40!s:-41O2S42fj!|g&H!|g,!wN%!%5y~!%5yNp!z15!#6E+!z+,!#6c+!#6T,!z/%!wm$f0O3OO!#h:$!sV+B!#h@'!sU$f1!#hC&!#]'/!sP$f2!#]-$n!x}&D!{9/!tE$f3!#=y+KO2!#4I1!sZ$f4!#4L'g00fHS43!{7$3!#3PdH!#3P75O2S44!#;\&O!#3M~!#3MRSp+01Rp+01Qp+01!zC$!#3a6I!#3M+F!vo3Ef5O3O2S45!#3P944O3S46!|j$46OM!#34&p!#;2+!#37/LO2S47!#37%S48!tY1!#=A,!sS$!~d,GO2S49!#GO&!#QD'!#3F-F!#3F-S4:!sc,FO2S4;fv!#3L+!uF%!#3L,5!#3L3!%&u$4<!#3O/47!#3O%S4=Q2M!#4x&OOfqQ42fp!~J&N!#<3,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5f}!#33~!#33R!#:9;!#BR+!#Bk+!#B\-!#:<%Q1X!yS$!#360!sY$A!#36/@!sP-!#3<8A!sH-!#3B,C!{-3B!sN-!#3H%J!#3H7C!sO/!#3N&g\S4>!#3N3g00i<S4?!#3SC!%:/$Q1BO2S4@!s`$2K[S4A!#45E!#4-+G!{E$E!#:<,PO1S4B!#9e&CO1S4DO8Q4@!t?+!t/'Q25O2f0g00kl!t}E!uQ$mAS4EQ1DQ24f1g02M4f0Q1SO2O4O7i262x0i271fi281rn2001126000120127128!%A:%4F!#5q$N!#5q~!#5qR!#5l1Op!#5l5p!#8B$!#5q&E!#9b3!y@/S4GO2S4H!sK'!s@&2S4IO2!s5+MO6!#5q%B!#5q5KO2S4J!#5q'!tY2!#_q&!sP$Q4;!#5_0!#i<&!t{,!#5a-!#6F,EO2S4Mfu!#5a,!u0$!$Mq&4IO2S4O!#5`/R!u@%P!#5`0J!#5`'QQ2M!#CX&OOS4RfpQ42fo!#5c%M!#5c&g00nAS4SQ1H!{244!s51!#Bf4E!sG-!#B~1!s8$4BO1S4TO1S4U!#Bb+V!#Bo-W!s3,!s$9S4Xg00ndS4YQ1HQ4XO2O3S4Zg00oWg010CQ4SQ!}@%2!sV$[Q4Y!s7&!t,$2O3!sI'S!sA-V!sA-3Q1QO1S4\!#EM5!u6%]!t`/^Q4YQ4\Q4^!t[%_O4S4!$ES$6O1S4aQ2Bg0115S4bQ1<Q!s+@g011b!%>\$4cg012OS4dQ1<fqO2Q4cO4Q!s5%xO2S4e!s8/~O2S4f!sr'c!s<%Q4O!s^&S4g!sQ'!zu$O2S4h!tN1!sZ+M!t:1|O2S4i!sL32!sL'S4jO4!t&/BO2S4k!uX7!sb&fv!sa+l!tB';O2S4m!t34J!sP+n!t1/AO2S4o!u592E!sZ+p!t>&zO2S4q!tT3s!sN+rO4!u9$2P!wd=!s\'w!s\+s!t^,!~x$t!vg4P!sR&!u1/!}u$u!t&9u!t&+v!s8&{O2S4w!sN3t!sN+x!t',Q4KO2!u0>Q4L!xF1}O2S4y!sL4Q!u'6@O2S4z!s}:N!s}1yO2S4{!u%3r!u%+|!w3%O4fpQ24!{Z%31S4}Q1;Q!#5/'1SO2S4~O3S50!s9'!%Hq7!#3w-EQ!#O[-!}W&5!s1-2O2S53!sv940O1S54!sS,5O2S56n010!s#$20000S57!#654O7g013^S58Q1=Q1IO1S59!un$IQ4ZO2S5:O2Q1MQ59g0148S5;Q10Q42O2Q5:O3dS5<Q58Q24g00maS5=O2S5>Q1M!s9$15:S5?Q4ZO1Q5=!sU$@Q!t:&Yg016:S5A!#@K$5BO1S5CQ4dQ5BQ4EQ!s?$Q4`Q4aO4O2S5D!tX&Cg016fS5E!s~&D!s~$Fg017WS5G!w]%94S5Hg01:<S5IQ2B!|+=!s+%|Q4{!xy&zQ!#3w$t!yK4m!sH&yQ!#3?2CO2S5J!sW1!|s&Q49O2Q!~c%!#3a'pQ4wQ!{i%!}sE!#6'$S5K!t>,LO2S5L!{64<!{g-!#5y'lQ4iQ4v!|}/8!|}B:!{~+!#7=4=!t2-!#4v9!#Lk,!#OU,!#GM0!t0+qQ!#4s&O4fqf0!#LW72i291ypB0129!}1%Q!}+'g01;CS5MO3g01;hS5N!s>$2g01<MS5OQ4\!s7$_O3O3S5PQ!sG'!#?|&aO2S5QO3S5R!|@-101Q57g01=8S5SQ50Q41Q52Q55Q4aQ4\Q4_!{0$BQ!}Q%T!s4'!}2$UO9O4Q50Q24!|,%f0O2S5V!|#%Q50f0O3S5W!s3$WQ!#VH6!#IsF4@!sP$!#IcPKQ!#IA$!#Gc%R!#Gc~!#GcRVp+01Up+01Tp!#Ve&!#Gm+Np!#Ve'!#Gc+I!z#3H!z#,S5XO2S5YO2S5Z!#EV$5[!#GY-S5\!~{Fv!|P$cO4Q5J!~{$S5]!}B,NO2S5^!{p>p!#<&%5_O2S5`!~+&a!|M$!#3N1FO2S5b!}R:q!s`&!t'4JO2S5dO2S5eQ!#?T0EO2S5!}z+p!~-$sO4O4S5g!#4#Dw!t?&h!sw,OO2S5i!~O9!#IH$VO1O2S5j!#<z5MO2S5k!t54!#6w$S5lQ4zQ5K!#4W,!#L74!tN$m!#L7&5n!#4w@!#K~-I!#K~+S5oO2S5p!#42'k!s_;Q5m!#KQ&5q!uH6DO2S5r!tK?5Y!#5B,yQ4l!#5@$S5sO4S5tft!#4}$f1Q53Q!#=J4ufs!#5e%Q!#[>0:1KpB112:f1!#3['g01>YS5vO3g01?9S5w!#;S$?WS5xQ5Mg01A5S5yQ13!#LB$5zQ4SQ5zQ4DQ4Y!s/%O2O3S5{O2S5|O2!u?$MQ1<f!#@Z&4!uj$}O3i2;1bpB012;S5~Q!t;$!wx-SQ5!$wN$5~Q58Q1<Q5}!#^W+!xA&Q4~O2S60!sR&g01A]S61!sd+6g01CBS62g01CjS63Q5MQ5OQ5z!vz${O3O3S64g01DVS65!sD$z!s>%6!u-%Q64Q5}Q1<eO3Q!#Y`$5\Q!w?$53!v{5Q!#PQ8!s//!#P6:!s%-4C!#CL,66O!#C_267!s958Q!#P$$68!wH$69g01F6S6:Q63!#P%,0O1S6;!#Of+!sq$!#P%8!tG$2O3Q5{O4S6<Q4a!#5C85]Q!#4o'5a!z}&5}O2S6=!#4Q&5bQ!#39&5sO4!$QD+!#Pw,!#F-,6>O2S6?!z|7S6@Q58Q!#E>'69O2S6A!#E>&Q!#E9$53O2Q6AO3dQ!#D~&Q5?Q69!#Dy&!sj$!#D^3!u\$O4O2S6B!#D^&Q5E!s^%6BO3dg01FbS6C!zl$<Q5HQ!#DOGl!}t$cO4Q5r!#DO$!#5]+!~V'5!#R5/0O2S6D!#813GO2S6E!wF1h!#7x2KO2O2S6F!#7u$!#8`+p!#5y+!#7eD!#:R$S6G!tK,PO2S6H!sJ-!#7e3!#Vh$!#5@'!y-,cQ4oQ5l!#7D?!t,$I!#7D%!#7ALJ!#7A,6J!#6-+!#Gx+!#7>36I!#7>%!ty-f!t8@!#>c0I!#>c,6KO2S6LO2S6M!#Fw-sO!#Em&uQ6?ft!{1&R!#En0<1tpB012!#3p%f0O5g01H?S6N!#3s%6@g01IXS6O!$$+&!#:/%2GQ1KQ1L!|@%!v[$QQ2=Q6Q!sA$L!v/%RO3!s^&5oQ2=Q5o!#Pq$6SO3g01JCS6T!s|$B!sM%O1Q1Bf0!#dR$!s9-Q1Bg01Jh!s9%f1f0O3S6UO1!#G}$!#e&%6VQ6QQ5og01KFS6W!t$'!s%/^!t/0!s19^!sS&58!tF%KlS6X!tT+LOS6YQ1^!tT$2O4O2i2=1m!sc$=i2>1n!s1$>S6Zp!#c+&I!sr%!s1$O2Q6!%be'g01M3S6[Q11!ts,2G!vb$!tk91!#H{%2Gf0O1O2!ur'\!wV'!t%'!sN&!z]-]O<OBS6^Q6RQ6SQ!v?82=!v?E!sJ$!v?+Q!v:'Q6YQ2=!v5,!v0%!v'%!w_%Q6^!y4'Q1SQ!umN6\Q1LQ1S!uK'!y[$_O<OBO<g01MXS6`Q!#g=$V!zW+2Q1n!#C`+!v$/aQ6T!tJ'J!tD$ng01N?S6b!si%!s\,!w4'!s6&O2!w-46]O<frO4Q6ag01NaS6c!#4<%Q1nQ1S!#4L-g01OFS6d!#3A%R!tr%!#JK$J!s3'!%}N$6e!s4'Np!#xC$RO2O2!&>V$!s+%g01P7Q1xQ1zO2S6f!$GI$Q1xO2S6g!se'z!#r0%SQ1{!sf'S6h!s/'i!sN'!s\$jg01P_S6kg01Q;!t&%f1O3pB0000i2?2Ha!wZ$?S6lQ6jQ6k!sf'{!tk-!sF$mf1Q58g01Q_g01RE!t4'O2Q6geO1S6nQ6h!wK$Xg01RfS6oO1Q1CQ6o!|%$SRS6p!~O$O2S6qg01T0S6r!~t$g01TNS6sg01U2S6t!s;'U]S6ug01V<S6vQ6vg01V\S6wg01W<S6x!}{%WgS6y!s1%XJS6z!tS$5O2S6{g01XmS6|Q!|K1}O3S6~g01YPS70g01Z7S7!yX$6~Q!sT&SO2S72O3O4g01ZZS73O7g01[:Q!tn&Q6wO2S74g01[\f0f2!#Sh$Q5v!#>/$24g01\Nf0f2O2Q5v!#>2$]:!t+%f1O3O4S75i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x!#6'$!$01$!#7r%!&6u%!uY%76Q2=Q76!#t}$3!x4$Cf0p+01PO1i2D7__arith!s|$Di2E6__sat9!s6$Ei2F!s6%8!s6$F!s<'G7!s<$10!s7$Gi2H4cstr!s4$Hi2I3HK!sA%IO4!#9[3g01]YS77Q1BQ5XO2!tw%8!tw$8Q2GQ!sA%!#s_'!#Dd$e!#9k&ZQ5[O3S79eQ79g01^9S7:!t0,JQ6LO2S7;!~A$!#Wi~!#Wi+M!#Wi0T!#Wi~!#WiRXp+01Wp!#Ws/!#xb6Nf0!#W0+!#EWEsQ4f!#AM%f!#EW$!#CO+!#A#&6F!sH%!#I,+!#D$'HO2S7!sy1!#DG&!#EM+!$9~$4nO4Q!#Ey+p!#D#+!#EJD!#GJ$S7=!tH,QO2S7>!#Bt8!#7|$X!#EJ1!#H#&5hQ4kQ5c!#EJ?!t,$?!#EJSK!}k,!#EG,r!sY;Q7?!#EG4b!t5@!#EG0J!#d,9!#IE+O4fvQ6?fu!#E>%S!$Fl-i2J1zpB012Jg02MQS7@!y~6!#^s+!z08p!$6d5Q6K!th'Q4Dp!$CU:p!$_X-!#~]%Q6M!$uJ'uf!{c%f9fpfoQ!#?/'W!#?/6W!#?//7A!#?/4Q!#?&$W!sW-!#?&-W!#?&<sO4S7BQ7AQ!#?$$X!#?$1!z&$S7CQ!#>~$K!#>f$7D!#?%+KO2Q!#>v1M!#>v5S7EQ6fQ6iQ6lQ6mQ!#<v%XQ!#<n1`:S7F!#:W%!#<d'`XS7G!#:o+uQ6v!s%$wQ6s!s=9xQ1BQ72g01a<S7H!#;t%4DO2S7IO4Q73O7!scBIg01acS7J!#<Y&rO2S7K!sc&O7Q74Q75!#;V$!#;J$!#;A$!$Mb&S!t=$Q1pQ4D!sc$O2f!#9l$D!#:F$!#:R-!#:G$!#:?$!#:8%YQ2=Q7!$+6$f0O6i2K1!sB%KO4OBi2L3sf!s_%L!{Q$:!#]p'Q5=O3g01bJS7L!#jM~!#jM4J!#9b0Q!#9b~!#9bR!~S7!~I8!#jM+H!#4G2G!$32/7MO2Q!$2w4!#:<Cx!#gT&Q4k!#Xm%k!#5t=!tX$!#5\/!#\U&!#Ts05lQ5`!#XS%!#7B'p!#dw-!#:/85c!#W`+!#9i7U!#9i1!#vJ&5K!#UQ+!#9i;NO2S7N!#9iSH!#9i6!#vB+!#9i4N!#9i4J!t5?7M!s~-!#xB&O4O4fsQ56fr!#9O%P!#gp-Q7:!#Gc$Q24Q24p-0f0Q6kg01biS7On0112;!#h^&i2M1e!}Q$Mg01cFQ5=f0O6Q7OQ7LQ7Of0O2!~/&!#Qp$:!sf&1!#vP$f0O1!sF$:i2N2b!#3C$NOBQ!$LylG!$Ly6!$;;,7P!$M#&!$>4~!$>4~=Q!$=b'!$L^07PO3S7Q!xr$7Q!}o+!$;9:O7O3!x;%!#LC$!wx%3!s+$4!s+$5Q1!&ib,!$I[~!$I[P!#@a1!vA,!$Ur+!#5R+!#@X,!$Gq/U!#^C'!$Ib0!s`$E!$Ib/!s_&f2f1!sT$!$If8E!sL&3!$V+$!$Ij-G!#6s2F!sR&4f!sP$O!$In%NO!$In6G!sS&5f4!sS%!$Ir%1cb!tR%f6f5g01dA!s5%!v$$!sZ&6f5O3S7Rf2O5O5!sR$O1g01de!ue&!z7$J!ue0I!sb&7f6!ue%S7S!#BC'1]Q1>f7O2S7Tg01f>Q6JO1S7Uf4Q58Q1@g01gPQ1?Q7Sg01gn!#5K'!$K}$!#Bz27CQ7DQ!#B&FQ!#A}1!#AaBQ7HQ6}!#AQ&!#@j;!#Cm$!#7?&!#@_N!#u,%7UO2O;Q1MQ1=!|<$?O1S7VO1S7Wg01hNS7X!w3'Q7U!#G7'4Q4dQ7V!w3$?Q7TQ1X!sb&Y!y$$3Q!#gW'!#gO%K!#TX$!wD%ZO1S7[O1S7\O1S7]Q1^Q2GQ!s>%^!#\x$7_!#gb'1^Q1^Q7^!#HG-!%a^,S7aQ!sT$!#grF6VQ7]Q7a!#b[Q7\!sZ-!s]+K!s]+Q76!sS%S7bg01iSS7cQ7[Q7`!s[<7bQ7cQ7ZQ7^!#J?%7^O2O<O<O<Q7_Q7!$0s&7_O2O<!#K^+X!#K^6X!#K^0d!#K^;X!sW-!#K^-X!#K^<tO4Q7d!{_&Y!#K[1!&`|$6c!xN&9O2S7e!sJ-Q7!&%W$!#Kz$M!#cz1M!#Kw4O!#Kw5!|p7B!|s46q!|nI6yQ!#`E%}O3Q70!s7'{!#J{&!z>$fO3S7g!}:B!#_94Q76!wO,!#_I%!sv$h!#_9+!#]O'f?O2O1!#??%!}o<i2O5cstr!~>%O!}~/!#^q'!#^I+!#Td,UQ1Bf8f7O3O3S7iO2O1!|8$!#^^&!#7S$7i!tw$!$`@%7O2!#e{$3S7jeQ7j!z7,Y!z77Y!z71k!z7<Y!sW-!z7/Y!z7=uO4Q7k!z7&Z!z72Z!z71:O2S7l!z70l!z7-N!z72N!z75P!z7fg01j7S7m!#R~VQ7HQ6{!z/&S7nQ2OQ6vO1Q7nO8!z?Fo!uD%f!wN$o!#kQ,!z00@O2O1f5!#Fk%!#8{@!z%0!vJ'!y<$8O2O2S7peQ7pQ!$`S5!#R2|Of:!#R1,V!#G/~!#G/RZ!{5$p!#dw/!#]m7!#R1+M!#Ag2L!}l&:f9O3S7!%B4$7!%%y'f9O2O2f9!$^2,J!#OL5SO2S7!&:r&S7!#Hu1!%'Y1S!#R6+NO2S7up!#_'9!to$!#_0&!#P,/M!#P,-S7v!sx,MO2S7wf}!$^W+7rO2S7x!#bI/7q!s_%y!#RG/!~@$S7z!$^_/7!&;c&S7{Q2M!$`<&OOfxQ42fw!#JI%U!$5++Z!$M`$!#U`D5lQ4o!#hT%E!#Q]27yO!$;J4RO2S7|!#R687!$Vr&Q5f!#iI'h!#Sw9!#j=$S7}!sc'uO2S7~!$@a%!$Vw'pQ5JQ5hO!#iFGz!sz%80!t~,SO2S81!tx4z!uQ,!#id'7=Q5rQ6G!#VL,7t!#V/@7!$[h&!#h,,!sB+{!t2-!sf;x!#UX'!#jY&O4O4fx!$Le/7yQ4~O3S82!$>u783!xr5O7Q5<Q5@Q5FQ5GQ!$5QL5cQ4k!ta%7!t}4!#jJ3f;f:O3S84!z]$85!uh,!w:,!si'7~!vH,!y2&!$S{0!w}'!|Y,OO!#oH'!y^,p!wl,!y$E!{C%S86!y$,TO2S87!uQ9!}<%[O!#\]/!{U+7}Q5fQ7=O!#\]>!t,$8!#\]SN!#\]6!}J5!t>+88!#\]3!$`<9!w|5!#4n$84!#oC0!|v-O4fyf0fx!yl&V!$5Z-pB!$TE37yQ5MO3Q5PQ!$S\383Q5SQ82!$SW6TQ!$SA%82Q24Q!$S7'!s|%85!{\$f0O3!t<$!sA-!zF5=f<!uD%!sZ,!#hF~!#hF3Sf>!#=:,Z!#=:~!#=:R!yu$]p+01\!{C$p!#{=9T!#=:+Q!yD3P!w,&>f=O3S89O3O2S8:!#=:'=O2O2f=!#hMH7=Q5!#{c%!$hZ4!xI/89!#3]$;!#9~5VO2S8!|f?!u>$!{D,4u!#i''^!}J95J!#32%=!sm3R!#45+!#jF+pQ6EQ80!#45G5r!t%&>!u7,W!~z,!#426^!#420!s]+UO2S8?!un4!#7Y$S8@Q7<Q86!#4P?WO2S8A!#4PSQ!#j/7h!sY;Q8A!#j/4L!t5?8:!#4;,bQ7}!#4;'|Q5uf{!#4<%Y!#dA-!$Rt1!~};<f;!~}-S8BQ5vO3Q6_!#O}&SQ60O3S8CdS8DQ8CQ5wQ1BQ60!sD$!$3m%j[S8E!$R%%!t25?f>!{}%F!zt%Gf0O2S8H!t9$!#~K$f1Q1Sf0!$Qd$24Q!st+!{I$!#@:$I!ti%!$1'$8G!tN+Q8E!%%n%S8J!sz/0Q1NQ8F!'@Q,:!#El%8Kg01k8Q8FO1S8L!tE/8K!sq&M!t=%1!#ZH$W!t:,1!u5%N!sF&MQ!#e%&S8O!#|B%8PQ6U!sX,2f1O2S8Q!sX$S8R!#P^%8R!sd&3f2O3S8S!$<x'l\!t4%f1n20!#9,&12!s-%!#\y$!$AC&!tn%8P!x^$=!s+$>!up%!wI/Af@!#eH$!'De@!s%~!s%:|!$UX2!s$sS8TO2S8U!$;:%S8V!{@&!s9$O3S8WQ!#|z~!#|z6WfB!#;Z,^!#;Z~!#;ZRbp+01ap+01`p+01_p!#;d/!#R4,!#;Z+U!#;Z2T!z3&BfAO3S8X!~[%Y!#;Z'AO2S8ZO2fA!#;]H8@Q4u!#5T%!$eJ9!#;]%XO2S8[!#8m7ZO2S8\!#6d=p!#9:&]!#6i'k!#;`&!#O>2!se'6E!#9T%^!sp3VO2S8_O2S8!#~6%!$8I+pQ4tQ8>!#;fG7<!t/&a!u@,[O2S8b!u~9!#;i$b!#;i9Y!#:r2cQ5b!t/&c!#9z,c!#?m&S8d!#;w?!tY$e!#;wSU!#Uy/8f!w7+!$$z91^Q8e!#;z3!$>64!#;z/!$h?-hQ8=!#;z&p+01AQ53p!%\\$Pp+01]!$#121BQ8[!#9X%1BQ1Nf0Q8T!#:%$!#9U,^Q8Z!#cx,8gg01m<!{b+!$eS%BQ1NQ8g!sg,!t0&1N!#eA+BO2S8!&9A,S8i!sV&!tR&!#;%$!tJ,8ig01n]Q!sN$!#en+c!#en6c!#en/8j!#en;c!sW-!#en-c!#en;!vd$O4S8kQ8j!#et%d!#et1d!tE%l!#eU%W!$9b$8m!#eX+W!#eX4Y!$9b68nQ6d!vS,EO2S8o!uQ/p!vS&!so$8p!s1,!s<,!w</G!#;Y%!#kg$8TO!#fqHBQ1UQ6og01o@S8qg01olS8rQ1Bg020US8s!s1%1!#=5$a!tm+tg021_S8!#6-$K!wr+1S8vO2O3Q!sk$Q!sF,!$^:$8w!s9'LO2S8xO3O3g022HS8yO2!#hQ&O3!$<]+234S8z!sr$!s+$!$RY$!||${f2!#yy&O4f!#z,'O4!#p?'!#i%9!#hT-!#iKU!$Rw%6O2S8|Q70Q!#p_+!s}_8|Q7Jg023RQ1BQ7fQ13Q1yO1O3!t+4G!#kP[~!$?@G6~Q!$?;'!yb$!$?8&O8O8!#k}Bi2P4__x!#VD$P!y}'o!#E6&Q1^f1!#sD$8}O3Q1pf3!%f`/SQ1^f3!{r/~O2Q1pQ8~!{?6!#m$-!s+$Pf0!#=]2]Q2>O3O2Q2FfAfBfEO5!#m>@i2Q!$TN%!#ts$Q!#mI-!#5d,8i!#5\$!#4c'd!#4c6d!#4c/90!#4c;d!sW-!#4c-d!#4c?AO4S91Q90!#4c%e!#4c1e!tE%!#s:&X!#s:1X!#4`4Z!#s:Gp-!#MP$!#s=1!}c/!}H&f1Q6q!}YQ!#{1F!}=%PO2S93!#{<'72!}Bg!|<%9!}03g0245!s]7f3O6!|$GR4__p!$7D$R!v^'!y`$!$\O$3Q7of3!{?:Rf0Q7OQ2Ff7fAO4!{$A!zo/!s+$:!s+%!#ux%!s4%K!s@/!s8'!$Hu,8BQ5=O3Q!#S59Q8H!sF$!#RW9I!sc%!#RD5J!s]/0Q8KQ!#Qp-M!s^%1!#Qe1N!$JQ%24YS94Q8OO1!#<:%95Q94Q6UO!#Uy&8Q!sR$S96!zz&96Q94Q8S!sY'g0252!#QOC!$pP%!tX&95!wL$9!s+$0Q8V!sy$WO1!%%_%5xQ8]Q5yQ!%&b'!}_'!%&g$!#DW+3S97O2S98O!%&l'=!%M>$99Q1=Q7VQ99Q!$3j'^f0!$3i01<g025SS9:Q1>Q1;g026>S9;!s1&gS9<Q1>g027ES9=f0O1O4O3S9>O2S9?Q2Pi2S2bsn101!ug%21112S00!t'+8ES9@Q1]Q1>fCO2O1S9AO2S9B!w|&;S9C!%+N1p+01UQ98O2O2Q!sD%7WQ!$5g-!su%BO2S9DQ7YO3S9EO2Q7!xP$!up-f0Q!tt$!tn69BO3i2T1o!tT$T!tQ&9@Q9DO1S9F!vm&99Q6DQ!t|,Q58Q9!%$+$<Q9FO2S9GO2Q!v^'Q!vY$Q!vT$Q9=Q9E!vP%g029X!t%$O6!wU,]Q8f!wV,f:!'D@3Q8]O2!v$'61!v7-6!%?Q%8]!%-q+97O3S9HO3S9Ig02;9!sD$z!s>$!{z%99g02<Z!tM+9I!#8Y'7VQ9>!uZ$SS9JO5S9KQ9G!$/1%99Q!s5$Q99!%/Q+!#Un~!#Un,XfC!#Un,_!#Un~!#UnRcp!#Us4!#jY1!#Us$!#Un+V!#?72U!#Un%CfBO3S9LO3O2S9MO2Q8hO2fBOMO6S9N!#Rn<!s+$8=Q4h!#QT$9OQ!%'L:!tI%9!#PA0S9PQ8!$c438!%?1%9QQ5^!#UH&!#wL1!#T-&!#U7+WO2O2S9R!#U4%!#Uw'pQ5LQ!#S=$S9S!#w-D!#X#$S9T!#TU+\O2S9U!uN9!#NN,!#Rh+!#W~'8^Q5kQ8!uc&V!#Tf;!t0$!&UQ&O2S9X!tl:!#Ti3V!#ib6!#Z4;^Q9W!#Tf0S9Y!#X[/!s]79MO2S9Z!#Tl'!#X|$S9[!uM%\!#Tr$BQ56p+01A!#Tr%^!%9rA!s%+!%9r7EQ!%`b-!#aq%9!s96^!%9V%9!%`{$9_g02>;g02>gQ5=!%95%!%9P-!sk$!sQ$`!%9v,IO1S9a!%b^,!sL&Q97O5S9b!$,{;!{%/9QQ9B!zp$S9c!zs%!z1'9\O4S9dp!%i?-!%9Y-!%X4'O2S9e!vf8O7S9fQ!%9Y-9_O2S9gO!%9Y16O2Q9g!%9Y29_!%9Y@!uZ$O4O2S9hO!%9Y,!s^$9hO3dg02?SQ10!t_'!tl%!#8[%_Q9HO3!#7z'9JQ9AQ!$'T$1Yg02A7S9iQ1AO2Q4EQ!s1$g02A`g02BI!w;$<Q9`f0!}S=!|`%>Q4t!zx&jQ!$qv:!#k1-DfCO3S9k!#4$/Q!~-,!sf'9R!s}&l!|N$!#3}%7!x[1T!#3}2X!}f%m!#3}$!#4T+p!~W/n!#3}D!#6@&o!#3}+]O2S9p!uW9!#Mh,!#3},!zF'8aQ5^Q8^!tL%q!#3};!t0$r!#3},s!tl:!#3}3W!#3}6!#8J;^Q9r!#3}2t!#fE5!x3<!#5@$9k!#:@$u!#5@,!#8&$S9v!ub%wO4O5p+01C!zV&56Q5QO3!}-%2P!sC%_!%41'0!$34%9fO2S9xf0g02C9Q9xO1O;!#?S%9NQ!}o'!}P:!%H+H!%H/7!s>2E!s%4y!#5G2!s7-S9z!sD1O1S9{!s95|!#5z&|!#5O$}Q!%HM-!%qH-!sd$!%HE,OQ3|!#Ir$!sF&z!sF,!#J+$9yO1S9~!#J=%9~!t0$:0O4S:1!$=0A!#>m>^Q9M!+2M&5!u<$:2O2S:3O2S:4!{Z0!#6i-S:5!#6l':6!#6l8!wB-!&9;$O1S:!%L$+2S:8!#6~9!#6{0}O2S:9!#6{19eO2Q:9!#6{3}!#6{@!vJ$O4O2S::!#6{/}O1Q::O3dQ!%IQL!#5o16D!}%%:;!#5N-9!%rG&!#M9'D!%01$!#:^$:<!#5T$!#4j&9w!#=|$CQ!v<%B!v<&_!$603<Q62Q63Q9Z!#J=+:0O3O3S:=Q:4g02DUS:>Q1<Q:=!#4D1Q9ZO2Q:!#3/$:4Q65!sn$z!sh$Q61Q9M!sD%6O5!}U,!xX'!x#:!}UC4!s;=EQ!+I0$S:?!|e4:@!s95A!|x&:A!{n%BQ!%RG2K!|]/!si$!|},!#?g-!t?$!|x-x!#T/&!$Tn$:CO4S:D!|p0!{b%!xM&VQ!#DsOxO!|m$E!#Dq,!#DH&!#Cn$O4S:F!|_9EQ!|M,S:GO2S:H!|PG:BO2S:I!|P2:8O2Q:I!|P3:B!|PBD!|P+J!|P/!s^$:J!|P`!#4H2u!zB$S:K!#<l,S:LQ9UQ!|F/S:M!wW-qQ!#<M1:;Q6HQ!#;O&!#:`$!|s+H!|sI8_!|s-C!|s%NQ:EQ!|n&N!|n38_O!$[J%2Q:EQ65!si$z!sc$!#U=%!x|&!|p1!xi&!xG:!|p4!#:u-!%\A?!s%9EQ!&,h,:O!|v3!s$,S:P!s95Q!};'Q!|9%Rg02E!%\86!sc$!&,;,EQ1b!si%S!sE$OO1S:TQ4YQ:SQ:T!st%UO2S:V!}/&!v6'6?!{W:S:W!{Z1RO2S:X!{Z3HO2Q:X!{Z4R!{ZBV!{Z+Y!{Z0RO1Q:Y!s^$!$M%6!zVA!#3/=W!#oX$:Z!#C{/!{%1S:[!{+&!%DN$!{'=9!#C&%:HQ5OQ:S!s2$UO3O3Q6?g02E_Q:GQ6>!wD$U!#mb%6>O2O5O4Q!%W-$9NQ:W!#`S-fC!#bn$!#[i~!#[i,Yf!%0T-`!#[i~!#[iRdp!#[n4!$GI6Z!#[i+WQ9uO!$25&CO2S:\O2S:]fC!%CR:!#5L$!ya&lQ!%aO+!#>z,!y#+!|5&!y$77!#cj%!$$F28lQ8mQ8n!#~8@Q8q!#}A&s!s+$tQ8wO3Q8xO3Q!#}&8!#r@&{!#r--S:^!#r1`!#r'$!#F2%2S:_!#|G8!skA{!$nv+:_!#z^%:2O2!#|1'!#qXB!s+$!#zR'MQ1Bf1Q7h!$@l'1Q1^f!#BE%3!#yqF\Q1l!$?V$!y0$IO2fAO3!tA$!$z1H!#y_%hQ:3!#p[':\Q!%Mq~!%Mq0ZfE!}^-a!}^~!}^Tep!}c5_p!}c6!}^,X!wg3W!#X;%EfD!%&j$S:`!wu+DO2S:aO2S:bfD!%NSF8dQ5L!#8,$!#TQ+!#8^/f0!#YC/p!#9129!&2r&!sY-E!sY%!~}&!$O@0!#XF&!sQ%p!$:z$O2S:c!#YO%!#Y~'p!#X%+!#YLD!#[p%:d!t+%!vs$O2S:e!uK8!$#P-!#[p59TQ5iQ8aO!$<0>!t,$f!$<0SX!#Br%!#<D&!#ET=:f!$<$3!$ba4!sZ/:`O2S:g!#IP'!#]-&!#ED&D!#7=%C!#7=%`!#7=3J!#{|%1^!}k$xO2S:h!#3b'!zRD!%Bh,3S:i!xG%j!{4-f0O2Q:a!#4<$!t>$!%mj1WQ2GQ8vO1S:kO2S:l!#:Q-!%,7%7!#:R%O1S:m!#Fa'mO2S:n!%,E':ZQ!s4$!%+}I:lQ:ZQ!%mD^!%lW$W!tx%!%lW'WO2Q:kQ1x!%-%Q8vQ1x!#A?%!uX$<OBQ:nQ:n!s;&:nO2O<Q!$/o29!$|;,EO2S:o!$|;-:oO!$|;+Y!$0#1Y!$0#4[!$|;L!$0#4!#<P,!$-:@gQ70Q!%dt%!%'J'!#;[&7fO3O3Q:_!$8e+!#;XQQ7h!y[%f0Q8}O2f1O!%c_'!#;M'!yn+KO2!#if$_!$|KT!%cA1W!%'V5V!#hz&!|91p!#Z0%:n!%'^,!{\'!|{$!sI$2S:q!{w/:hO2Q:\O2O3eQ9uf;!$7P':qQ:]!#<o+jQ!#<o~!#<o0[fF!#<o,b!#<o~!#<oRfp!#<t4!$S4+!#<t,f0fE!#<-GcQ5!$sa%!$w84!#7;$8o!#7g-!#:/+!sR':c!#</4F!#<//!tA1!#;%&!#</+!#Nb%n!#<[/p!#:a+!$fJDL!tQ-!v,$O!$fG?f!#;~1!#>S&9oQ6HQ9T!#;~?_O2S:r!#;~SY!#;~2|!sT;Q:r!#;~47!t0@!#:m0XQ1V!$sN1!#?o+!#<8$E!#<8%D!#<8%a!#<85!%cg$!#Cz6!$ZD1!#Ni7p!$ZN+:ifDfEp!%dR>!%dM<p+01IQ:gp!%+\/!%+G6ffCf~f}f>OYQ:bf0O6pB212KQ:K!s3-9Ag02G;fC!#O#R!%==<!$K|:!$Il87n!#MkDJQ!%aL,S:s!#NM':s!%6CGsQ1WQ7oQ1pf1!%a_%!#MS-f0fJfC!#8nG!#8h&2O6O4OB!s$%!s:$L!s+$!$@#A!%V|:!s+$NOBi2U3ZL!%>Q$Ui2V3ZL!sH%Vi2W3RD!s3%Wi2X3BR!s3%X!%WRmK!%WR77RO2S:t!%WM&!&Mv~!&Mv~!&Mv=7!+\C$:!#Y9'!%Wo1:tO3S:!'BA$:v!&}O0FQ5n!t:1!}>2OQ5!#y{$p!%nq65pQ5_fy!%6H+!tS%!#4v,7!$x&$5jQ2JQ5qQ2M!%oI&OOftQ42!&Gx8!%Y@Ai2Y2d!sD%Yi2Z2b!s2%Z!$E+$i2[1l!$@O$[!zl%2112J12[fgfEfAf5f1O5Q5I!z5hC!'+\7~O2S:w!z4'J!z4~!z4T!#7@6!#737!z4,A!z43@f~!$x>%!z08wO3S:!#Ly%xOMf0O7f0i2\2HP!wo$\i2]3ms'!s3$]O:i2^3_H!#:J$^!xi%!x9%n2011000010121!$J=,!#4A$2!sLCi2_4DPOS!s4$_!sTE`3_H!%S=$`!sS'1!tO?3!tuH4!tGEa3_H5!s3$a!sSEb3_H!{p%b!sSEc3_H!|K%c!sSEd3_H!|~%d!sSEe3_H!}/%e!vKCi2f3_H!s3%f!t$Eg2_H!s2$g!sR?2!sR$h4ROOM!sT$hi2i3FR!s3%i!s+$5i2j2H!#<=$ji2k2H!wY%ki2l2fc!s2$li2m1F!s1$mi2n2t!xp%ni2o2t!w[%oi2p2t!w:%pi2q2t!vq%qi2r3s4v!s3$ri2s2a!{+%si2t2a!so%ti2u2a!so%ui2v2a!so%vi2w2a!so%wi2x2a!wA%xi2y2a!vx%yi2z2a!v7%zi2{2t!sJ%{i2|2t!sJ%|i2}2t!sJ%}i2~2r!&:n$~i302d!|s$3!sD%;i312dp!s8$1i324file!s4$!s|%8i334rsa!uF$33i342t!sT%4i352g!s2%5i363sp!sy$36i372lo!s2$!uq%=i381s!s7$8i393m!xF%39i3:4s0st!s4$:i3;1!wF$3;i3<1k!s1$<g02HX!#6%?!#7,6!#6?~!#6?0Q1SOFei3=4GZPC!u&$=o").
Qed.

(** Case 9 from 0x16d84: gzsetparams(file, level, strategy); a negative result ends the call. *)
Lemma c9_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) lv st
    (ra t0 t1 t2 a0 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzsetparams_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= lv < 256 -> 0 <= st < 256 ->
  implM psegs (gbind gops (gzsetparams gops gfuel r lv st)
                 (fun x => match x with (f, r0) => gret gops (f, r0 <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz lv) (wz st) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) (wz dp) s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16e54) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros GZSP HW FRM ROOM HLV HST.
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzsetparams HW) as (ENV & GZF & STKB & AL).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZSP r file lv st ltac:(unfold in_int; lia) ltac:(unfold in_int; lia) (room_0 _ _ ROOM)
                         (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV
               | split; [split; [exact GZF | reflexivity] |];
                 split; [rewrite gzw_small by lia; reflexivity |];
                 split; [rewrite gzw_small by lia; reflexivity | exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  destruct RES' as [A0 _]. subst a0'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(split; apply Z.leb_le; vm_compute; reflexivity) ROOM)
    as HR'.
  pose proof (gzw_sign rr RNG') as SG.
  replace (ret_pc (wz 93788)) with (wz 93788) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. if_cases K; zify_cond K; cbn [snd] in K.
  - (* r < 0: goto exit *)
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; apply (proj2 SG); exact K).
    step. apply evt_done.
    eapply join_stop; [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM'
                      | exact HR'].
  - (* r >= 0: the join *)
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; apply (proj1 SG); exact K).
    step. apply evt_done.
    eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM'
                     | exact HR'].
Qed.

(** Case 9, gzsetparams(file, level, strategy): two operand bytes, 1 and 2 by default. *)
Lemma case9 :
  gzsetparams_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 9.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase ()) [] "#1L5p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g02O5g001SS10p,2Stp,3ptrp,2DSp,2ISp,2Clp,4gopsp,5gfuelg002jp,8stack_ofp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,5wr_okOFg004HS11!t[&2Stg004gS12g005JS13g005hS14Q!s%1g006MS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g0072S1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag007TS1BQ1<!s%%g0082S1CQ1<O1Q1=g008R!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Mg009jQ!ut$:VS1E!uk$!uc&FO1S1GQ1<O2!uG'!ug$HO1S1Ig00;;S1JfRg00;US1Kg00<4S1LO1O2g00<SS1MQ1Bg00<mS1NfEg00=MS1O!t3$E!s+'!t<&PO1S1Q!s2%RO2Q1O!sD$!w8$SO1S1TO3g00=kS1U!y~@!y_%8GZ_STACK!yju6clientfSfRfQfNfMfKfJfPfOfIfHfGg00?IS1VQ1BfFfEO3S1WOOg00?if3O1g00A<!u23fVfKO5f2Q!uR~!uRPVfUfTfQfP!uV$SfRfLfKfJQ!uM%IfHO3S1X!uM$BYS1Y!sn%fWfVfUg00C4S1Zg00CTS1[!uC%Q1BO2O1S1\fQfOfRO7Q1Y!tG'!s_$TfUfSfQQ1ZQ1[!{@%!sX%]!sR&!t1&TfSg00D4S1^!vF5!uY5fMO6g00EPS1_Q1;g00F6S1`g00FSS1aQ1;fQO2S1bg00G=S1c!~`2Q!{o%dO1S1eO1!s$%S1fO2O2S1g!uB+g00G[S1hQ!#5^;!#5:ifTfSfLfMOB!tD%I5S1i!yh4MO4!sE%JSS1j!sE=L0S1kfSfQfNO3!s9%MNS1lQ10fSfKg00NfS1m!xh&JfIO3S1nO1!sf'P?S1o!#46&!s7$`S1pg00Q<S1qf0O2S1rg00QZS1sf0Q!~]&4Q1:!vg%tO1S1u!vl%vi201xpB0120S1wQ1n!tb$!zV,WfTQ1g!te$R6S1x!tD$nO2S1yO5Q1YQ1sQ1qfKO2!s3$pQ1`fKQ1yO2fR!s:&sQ1yg00SLS1z!t\'!#42%{!#3|&!s%+!s?&|!s,%}O1S1~O2S20!t/-Q1`fR!}L-!#4k%4!s%=tO1S21O1S22!yg'!ym&23O1S24O2Q1b!t1&M!uZ$NQ1b!s}$8O1S25O2Q1qO3!tO$bQ1zQ!u23FO1S26O1S27O1S28O1O2S29O2!s$?g00SiS2:!#:=%0!}>$Dg00UAS2;O2S2<g00UaS2=g00W?S2>!sQ$O1!{S6!#>-$4h!#>5,fNg00XSS2?g00Y0S2@!#:Y&g00ZLS2AQ1TfJO2S2BO3O9fUg00[nS2C!#5l~!#5lLYfXfWfV!#8H%PfOg00]MS2DQ1`fLQ!zM&!|7$KfJO3S2EO2S2FO2!sB%g00]jS2GQ!uo,Q2BO3S2HO2O2Q2HOMg00^GS2Ig00_\S2JfIQ1_Q1;!z#$aQ1;fRO2S2KQ!#40$!tV$HfGfFfR!sO%fMO2fEfDfCfBfAf@f?f>!si+fL!y=$5O1!t?$!sW%LO2f=!sI'!t+$L!s4&!u1%!s?%x!~^$O2S2M!s;'g00a1S2NfYO1!sO,!zE/SO1S2O!{E&2S2P!uC,2KQ!#6j2!sT$Q!{s,R!ts,!|a1E!s21!s%+9!|]1!s$-2S2Sf<f;f:f9OOf8!u7,QQ1T!sG%Tf7g00bkS2UQ1<O1S2VfTg00cMS2WQ10O1O7O7f0!#:$%!x|$Q1\fSfQfT!#:n0ZfYfWfXfVfTQ!#:^0ZfWfVQ!#:YIPO6!xl3TO2S2X!xl&S2YfRfU!t-$Q!#9q~!#9q&WfVfOfPOB!t?$!#9l4PO4!s@$j!s@<kfVfTfQO3!s4$lQ10fVfNQ!#9X'MfLO3S2Z!#9X%Q!#9S%wQ2Z!#8Z1ZfWQ2YfN!}-&2ZO2S2[!#8U-N!#8U-NQ2[O2fU!#8U'2[Q!#7n3U!#7n024O2Q2X!#7012XQ!#7$/2XQ!#6XB!y2/[fZfX!y6$U!y22[!yh%!y2IQ!y25UO2S2\!y2+]fSfV!y2~!y22XfWfPfQ!y2<Q!y2<!s@'kfWfUfR!y2/WfO!y2,NfMO3S2^!y25^!y22[fXQ2]fO!y2'^O2S2_!y2/O!y2/OQ2_O2fV!y2,_!y25V!y27\!y23\!y22\!y2BQ!#<],2<Q2=Q!#<CRRQ2?!#9H/AQ1TfNO2S2`O3O9fYQ!#</~!#</N]f\!{e$W!#K#%SQ!#<&$P!#<&/OfNO3S2aO2S2bO!#<&%Q!#;}1`O3S2c!v`%cOMQ2IQ2JfM!{y3VO2S2d!#;s&UfT!#L7$fV!#;B%QO2!#Nu$fF!#;{&!#;s+P!#;s5PO2S2efAQ!#;k+bO!#;k0!wA$f!s;+2Nf]O1O2Q!#;D/dQ!#:}%2S!#=:$f=OOf<Q2Tf;Q2VfXQ!#9j1!#3D%]f\fZf[fYfW!#3D1^f[fZ!#3DJT!#3D4XO2S2g!#3D'hfVfY!#3D~!#3D0[fZfSfT!#3D;T!#3D;!s@'kfZfXfU!#3D-ZfR!#3D+QfPO3S2i!#3D4i!#3D1^f[Q2hfR!z8'iO2S2j!#3D-R!#3D-RQ2jO2fY!#3D+j!#3D4Y!#3D6g!#3D2g!#3D1g!#3DB!xl+_f\f[!xlKU!xl5YO2S2k!xl+lfWfZ!xl~!xl2\f[fTfU!xl<U!xl<!s@'k!{z$V!xl/[fS!xl,RfQO3S2m!xl5m!xl2_f\Q2lfS!xl'mO2S2n!xl/S!xl/SQ2nO2fZ!xl,n!xl5Z!xl7k!xl3k!xl2k!xl@!#90dV!#907RO2S2oO3O9f]!#90~!#90Oaf`f_!#59$!#HG%!#90$T!#90/SfRO3S2pO2S2q!#90:oO3S2r!v`%r!#90'Q!{w3ZO2S2s!#90&YfXfPfOfNfZ!#8W%UO2S2tfM!#9G%!#9;%!#93+T!#935TO2S2ufE!#93,q!#931R!}6%v!#93+a!#934s!#93,!#OO%OOf@Q2Tf?Q2Vf\Q!#Kw6af^f]!#3%JW!#3%4[O2!v,,\!~{~!~{2_f^fWfX!~{<X!~{<!s@'kf^f\fY!~{/^fV!~{,UfTO3S2w!~{5w!~{2bf_!v53\O2S2x!v8'V!z3'wO2S2!#]+/V!#3=-VQ2yO2f]!#3=+y!#3=4]!#3=6x!#3=2x!#3=1x!#3=@!w|~!w|/`f_fXfY!w|<Y!w|<!s@'kf_f]fZ!w|/_fW!w|,VfUO3S2z!w|5z!w|2cf`!w|3]O2S2{!w|'W!w|'zO2S2|!w|/W!w|/WQ2|O2f^!w|,|!w|5^!w|7{!w|3{!w|2{!w|>!#89dZ!#897VO2S2}O3O9fa!#89~!#89Oefdfcfb!~U$]f\f[!#89%X!#89/WfVO3S2~O2S30!#89:}O3S3!#7#$31!#89'U!xz3^O2S3!#52']f\fTfSfRf^!#7]%Y!#_N%OfN!#8>&!#86+X!#865XO2fI!#83+!to%!#83,VO2S33O!#J@,e!#83332!#83,!#Kg%OOfDQ2TfCQ2Vf`!#830!~3~!~3,bfafZf[!~3<\!~3<!s@'kfbf`f]!~3/bfZ!~3,YfXO3S34!~3434!~32ffc!x73`O2S35!x7'Z!y'&34O2S36!~3/Z!~3/ZQ36O2fa!~3+36!~35a!~3635!~3235!~3135!~3?!va9]!va<!s@'kfcfaf^!va/cf[!va,ZfYO3S37!va57!va2gfd!va3aO2S38!va'[!va'7O2S39!va/[!va/[Q39O2fb!va,9!va5b!va78!va38!va28!va<!#5ld^!#5l7ZO2S3:O3O9fe!#5l~!#5lOifhfgfffc!}:$`f_!#5l%\!#5l/[fZO3O2S3;!#5i93:O3S3<!v]$3<!#5i'Y!xu3bO2S3=!xu'af`!#oa%b!#58%]!#YD%!#oq'fN!#5i+\!#5i5\O2fM!#5i,;!#5i1Z!sR,Q2Nfi!#5f4=!#5f,!#HB%OOfHQ2TfGQ2Vfd!#5f2!|j5_!|j<`!|j+ffdfa!|j/ff^!|j,]f\O3S3>!|j5>!|j2jfg!vs3dO2S3?!vs'^!|j'>O2S3@!|j/^!|j/^Q3@O2fe!|j,@!|j5e!|j7?!|j3?!|j2?!|j=!vE9a!vE+gfefb!vE/gf_!vE,^f]O3S3A!vE5A!vE2kfh!vE3eO2S3B!vE'_!vE'AO2S3C!vE/_!vE/_Q3CO2ff!vE,C!vE5f!vE7B!vE3B!vE2B!vE:!#4/db!#4/7^O2S3DO3O9fi!#4/~!#4/Omflfkfjfgff!#C%$!#4/%`!#4//_f^!#4/$E!#4/:DO3S3F!v]$3F!#4/']!xs3fO2S3G!xs'efd!#ga%f!#3V%a!#TC%!#gq'!#{F&!tb&!#4/3`O2fQ!#4/,E!#4/1^O!#4//m!#4/4G!#4/,!#D;%OOfLQ2TfKQ2Vfh!#4/2!|N5c!|N+jfhfe!|N/jfb!|N,af`O3S3H!|N5H!|N2nfk!vY3hO2S3I!vY'b!|N'HO2S3J!|N/b!|N/bQ3JO2fi!|N,J!|N5i!|N7I!|N3I!|N2I!|N;!v%%kfiff!v%/kfc!v%,bfaO3S3K!v%5K!v%2ofl!v%3iO2S3L!v%'c!v%'KO2S3M!v%/c!v%/cQ3MO2fj!v%,M!v%5j!v%7L!v%3L!v%2L!v%8!#3Odf!#3O7bO2S3NO3O9fm!#3O~!#3OOqfpfofnfkfj!#@d$!#3O%d!#3O/cfb!#3O$O!#3O:NO3S3P!v]$3P!#3O'a!xq3jO2S3Q!xq'ifh!#b$%j!~v&e!#OY%!#b8'!#rz&!tb&!#3O3dO2fU!#3O,O!#3O1bO!#3O/q!#3O4Q!#3O,!#Ay%OOfPQ2TfOQ2Vfl!#3O2kfmfkfh!|2/nff!|2,efdO3S3R!|25R!|22rfo!v?3lO2S3S!v?'f!|2'RO2S3T!|2/f!|2/fQ3TO2fm!|2,T!|25m!|27S!|23S!|22S!|29!uq+ofg!uq,ffeO3S3U!uq5U!uq2sfp!uq3mO2S3V!uq'g!uq'UO2S3W!uq/g!uq/gQ3WO2fn!uq,W!uq5n!uq7V!uq3V!uq2V!uq6!~{ej!~{8fO2S3X!~{$q!~{~!~{Quftfsfrfofn!#?X$!~{&h!~{0gff!~{%Y!~{;XO3S3!#Jr$3Z!~{+e!xo3nO2S3[!xo'mfl!#\j%n!~J&i!#Lk%!#\z'!#lm&!tb&!~{4hO2fY!~{-Y!~{2fO!~{0u!~{5[!~{-!#@m%OOfTQ2TfSQ2Vfp!~{3!{z$qfi!{z,hfgO3!{w4!sB%ifhO3S3\!|'2vfs!v:3pO2S3]!v:'j!|''\O2S3^!|'/j!|'/jQ3^O2fq!|',^!|'5q!|'7]!|'3]!|'2]!|'7!uX5jfiO3S3_!uX2wft!uX3qO2S3`!uX'k!uX'_O2S3a!uX/k!uX/kQ3aO2fr!uX,a!uX5r!uX7`!uX3`!uX2`!uX4!~[en!~[8jO2S3b!~[$u!~[~!~[Qyfxfwfv!~_$qfpfo!~[&l!~[0kfj!~[%c!~[;bO3S3d!v]$3d!~[+i!xm3rO2S3e!xm'qfp!#YY%r!~&&m!#K?%!#Yi'!#g7&!tb&!~[4lO2f]!~[-c!~[2jO!~[0y!~[5e!~[-!#?y%OOfXQ2TfWQ2Vft!~[3!{a1lfkO3!{^2zfw!uo3tO2S3f!uo'n!v|0mfl!v|%g!{g/n!{g/nQ3gO2fu!{g,g!{g5u!{g7f!{g3f!{g2f!{g5!uB/{fx!uB3uO2S3h!uB'o!uB0nfm!uB%i!uB/o!uB/oQ3iO2fv!uB,i!uB5v!uB7h!uB3h!uB2h!uB2!~%er!~%8nO2S3j!~%$y!~%~!~%Q}f|f{fz!~,$uftfs!~%&p!wg0ofn!wg%k!~%;jO3S3l!v]$3l!~%+m!xt3vO2S3m!xt'uft!#WS%!$%}%fq!#Iq%!#Wc'!#cO&!tb&!~%4pO2fa!~%-k!~%2nO!~%0}!~%5m!~%-!#?#%OOf\Q2Tf[Q2Vfx!$'&2!vY,z!uU3wO!#tL'q!v_0pfoO3O2!{E/r!{E/r!sT0qfp!w5%nO2fy!{Y,!$3w5y!{Y6!tZ%xO2S3o!{c3o!{c2o!{c3!tn+s!tn/s!tn0rfq!tn%pO2fz!tn,p!tn5z!tn<yO2S3q!tn3q!tn2q!tn0!}Qev!}Q8rO2S3r!}Q$}!}Q~!}QPp+01Bp+01Ap+01@f~!}^$yfxfw!}Z&t!w[0sfr!w[%!x#$!}Z7rO3S3t!}Z%t!}Z+q!{'3zO2S3u!{-'yfx!#U^%!{T&fu!#HP%!#Un'!#`z&!tb&!}Z4tO2fe!}Z-sO!}Z1r!}Z0!un$!}]5u!}]-!#>%%OOf`Q2Tf_Q2Vf|!#<`2!{'$u!{'/v!vN0uft!vN%vO2f}!{',v!{'5}!{'<|O2S3w!{'3w!{'2w!{'1!t_+w!t_0vfu!t_%xO2f~!t_,x!t_5~!t_<}O2S3y!t_3y!t_2y!t_-!|bez!|b8vO2S3zO3O9!x@$!|e~!|eTFp+01Ep+01Dp+01C!|o'}f|f{!|k&x!wb0wfv!wb%{!|k;zO3S3|!|k%|!|k+u!|k3~O2S3}!|k'}f|!#SN%~!|:&y!#F`%!#S^'!#^>&!tb&!|k4xO2fi!|k-{!|k2v!|k4F!|k5}!|k-!#<k%OOfdQ2TfcQ2Vp+01A!|n3!{$$y!vD0xfwO3O2O2!sW$!{$+!sI/yfxO3O2!{94!#5D$!{<:!su&S3~!{?3~!{?2~!{?/!tL5zfy!tL<C!tL?BO2S40!tL240!tL140!tL+!|ce~!|c8zO2S41!|c'F!|c~!|cTJp+01Ip+01Hp+01G!|m1!#:h,!|o&|!w`0{fz!|o$42!|o:41O3S4!yt$Q43!|o+y!|o2!t?$O2S44!|r&!tK,!#Qk$!sG$!|J&}!#EZ%!#Q~'!#\>&!tn&!|{4|O2fm!|{,42!|{2z!|{4J!|{444!|{-!#<4%OOfhQ2Tfg!|{&E!#:k5!vK-|f{!{,<F!{,?EO2S45!{,3!$4{14!$4{+g00dl!{/a!wF$!{28}O2S46O3O9S47p+01I!{5~!{5TMp+01Lp+01Kp!{D'!{:$!#932!{5%p!{@$!wk/~f}!{8%8!{8;6O3S4!w0$Q49OMS4:!#3=1!v5'4:O6!{V&|!{V6FO2S4;!{V-!tl%!#D^$!sG$!s[%p!#6E$!#Z[%!{_+!sx+!u:&!{\3!s=$O2fp!{_-8!{_2}!{_4M!{_5;!{_-!#:~%OO!#{]+!$xG7E!$xJ,!s5'26O1S4<O1S4=!$xI+S4>O1S4?!s2%@!s=,AO2S4Bfj!|j&H!|j,!wQ%!%6K~!%6KNp!z45!#6H+!z/,!#6f+!#6W,!z2%!wp$f0O3OO!#h=$!sV+B!#hC'!sU$f1!#hF&!#]-/!sP$f2!#]1$p!y$&D!{</!tE$f3!#=|+KO2!#4L1!sZ$f4!#4O'g00fHS4C!{:$:!#3SdH!#3S75O2S4D!#;_&O!#3P~!#3PRSp+01Rp+01Qp+01Pp!#3d9I!#3P+F!vo3Ef5!#3S$!$0}:4DO3S4!$0}$4FOM!#37&p!#;5+!#3:/LO2S4!$1,&S4H!tY1!#=D,!sS$!~g,GO2S4I!#GR&!#QG'!#3I-F!#3I-S4J!sc,FO2S4Kfv!#3O,!$1T25!#3O3SO1O2S4L!#3R0!$1Z&S4MQ2S!#4{&OOfqQ4Bfp!~J&N!#<6,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5f}!#33~!#33R!#:<;!#BU+!#Bn+!#B_-!#:?%Q1Z!yS$!#360!sY$A!#36/@!sP-!#3<8A!sH-!#3B,C!{-3B!sN-!#3H%J!#3H7C!sO/!#3N&g\S4N!#3N3g00i<S4O!#3SC!%:E$Q!#IC$P!s`$2P\S4Q!#45E!#4-+G!{E'Q1{O9Q4P!s}+!sm'Q2<O2f0g00kl!tcE!u7$mAS4RQ1DQ2;f1g02M4f0Q1qO2O4O7i262x0i271fi281rn2001126000120127128!%AB%4S!#5W$N!#5W~!#5WR!#5R1Op!#5R5p!#8$$!#5W&E!#9H3!x~/S4TO2S4U!sK'!s@&2S4VO2!s5+MO6!#5W%B!#5W5KO2S4W!#5W'X!tY1!#_Z&!sP$Q4K!#5E0!#h}&!t{,!#5G-Y!#5G+EO2S4Zfu!#5G,!u0$[!s4'VO2S4\!#5F/R!u@%]!#5F0W!#5F'^Q2S!#CA&OOS4_fpQ4Bfo!#5I%M!#5I&g00nAS4`Q1H!tn$E!%;U64!#BR6!%;s-4!sM4!s%%PO1S4a!#B\-b!s3/cO1!s$AS4dg00ndS4eQ1HQ4dO2O3S4fg00oWS4gg010CQ4`Q!|~%27O1S4hQ4e!s7&!t0$2O3!sI'q!sA-b!sA-3Q1QO1S4i!#E60!uM$4aO1S4j!tc/kQ4eQ4iQ4k!t^%lO4S4m!sb$6O1S4nQ2Ig0115S4oQ1<Q!s+@g011b!%>`$4pg012OS4qQ1<fqO2Q4pO4Q!s5%xO2S4r!s8/~O2S4s!sr'p!s<%Q4\!s^&S4t!sQ'!zu$O2S4u!tN1!sZ+Z!t:1|O2S4v!sL32S!t$+wO4!t&/BO2S4x!uX7!sb&fv!sa+y!tB'!|j$z!t34P!sP+{!t1/AO2S4|!u592L!sZ+}!t>&zO2S4~!tT3s!sN'50O4!u9$2V!wd=!s\'w!s\+1!t^,KO2S52!vg4]!sR&!u1/IO2S53!t&9u!t&+!wB'{O2S55!sN3t!sN+6!t',Q4XO2!u0>Q4Y!xF1}O2S57!sL4^!u'6@O2S58!s}:[!s}1yO2S59!u%3r!u%+:!w3%O4fpQ2;!{Z%31S5;Q1;Q!#5/'1qO2S5<O3S5!%J^'O!#3t3!#4C1EQ4=O1S5>!}T+5?!s/'!#OD+5AO2S5B!s|4EQ!#Oi,5CO2S5Dn010!s#$20000S5E!#634O7g013^S5FQ1=Q1IO1S5G!ul$IQ4fO2S5HO2Q1MQ5Gg0148S5IQ10Q4BO2Q5HO3dS5JQ5FQ2;g00maS5!yc$LQ1M!s9$15:S5MQ4fO1Q5K!sU$NQ!t:&[g016:S5O!#@/$5PO1S5QQ4qQ5PQ4RQ!s?$Q4mQ4nO4O2S5R!tX&Qg016fS5S!s~&R!s~$Tg017WS5U!w[%94S5Vg01:<S5WQ2I!|&=!s+$5:Q59!xw%58Q4tO4Q52!yI4z!sH&7Q!#3=2!w7$X!sy1!|q&Q4IO2Q!~a%!#3_'}Q55Q!{g%!}qE!#6%$S5Y!t>,LO2S5Z!{44L!{e-!#5w'yQ4vQ54!|{/H!|{BJ!{|+!#7;4M!t2-!#4t9!#LO,!#O9,!#G10!t0+~Q!#4q&O4fqf0!#L;72i291ypB0129!}/%Q!}&'g01;CS5[O3g01;hS5\!s>$Bg01<MS5]Q4i!s7$lO3O3S5^Q!sG'!#?z&nO2S5_O3S5`!|@-101Q5Eg01=8S5aQ5=Q4AQ5AQ5CQ4nQ4iQ4l!{0$BQ!}I%b!s4'!xy$cO9O4Q5=Q2;!|,%f0O2S5d!|#%Q5=f0O3S5e!s3$eQ!#V+6!#IWF4P!sP$!#IGPK!#IG1!#Gi%R!#Gi~!#GiR!xo$Up+01Tp!#VQ&!#Gs+!#_W$!{n$!#Gi+I!z/3H!#Gi/5fO2Q!#GV2S5g!~zF4Q4v!~X&XQ!#?q0NO2S5h!{l>p!#;|&iO2S5j!{Z&|!#3G3FO2S5k!}K:~!~_&l!t$3JO2S5mO2S5nQ!#?K0EO2S5o!sj'}Q4sQ51!|s%S5p!#3xA55!t?&q!sw,OO2S5r!~H9!#I?$VO1O2S5!#@$&O4S5t!sf,MO2S5!#C;3!#6s%S5vQ58Q5Y!#4S,!#L14!tQ$w!#L1&5xO2S5y!vQ:!si0!y5&!#K{,5z!#4-'x!s\;Q5w!#KK&5{!#?>5DO2S5!#5X?5f!#5>+57Q4y!v4%}!s,%~ft!#4y$f1Q5BQ!#=F360fs!#5a%Q!#Zv0:1KpB112:f1!#3W'g01>YS61O3g01?9S62!#;O$?WS63Q5[g01A5S64Q13!#J#$65Q4`Q65Q1{Q4e!s/%O2O3S66O2S67O2!u?$MQ1<f0!v3'{O2S68O3i2;1bpB012;S69Q!t;$!wx-qQ67!uq$69Q5FQ1<Q6!#j`,!xA&Q5<O2S6:!sR&g01A]S6;!sd+6g01CBS6<g01CjS6=Q5[Q5]!tx$;Q66O3S6>O3S6?g01DVS6@Q5[Q65!sA$O6S6A!u4%Q6?Q68Q1<eO3S6BQ!#YI$5gQ!wH$5B!w+5Q!#PT8!#PN4EQ!%nh+S6CO1!s$1S6DQ!#OV$6D!vy%Eg01F6S6FQ6=!#OT+!wV%G!#O9+!sq$!#OT81:O1S6H!sD$66O4S6IQ4n!#4t+!~;55tQ!}/+5v!z_&68O2S6J!}%'5yQ!zU%!$P[+!#E1,!#EV+O2S6K!zU7Q5FQ!#Dh'6EO2S6LO2S6M!#Dk$Q!#Df$5BO2Q6LO3dQ!#DS&Q5MQ6E!#DN'6N!sp$!#D63!u\$O4O2S6O!#D6&Q5S!sa%6O!sa$Pg01FbS6Q!zK$<Q5VQ!#D&F4y!}S$!}[$|Q4tO4S6RQ!#5B+!~8'5n!#4Z$6SQ4x!#7g3GO2S6T!w?1q!#7V2KO2S6UO2S6V!#7V$!#8A+}!#5W+S6WO4S6X!#DFB!#:3$S6!#DF,PO2S6!#DF3!#7L-W!x3%[!#7L+6\Q!#:a'!#9Y&f0O2S6]Q5v!#78?!t=$^!#78&6_O2S6`!t|:!#783J!#78+S6aO2S6b!#6''X!s_;Q6^!#7;&6c!#7;+!#;1+!s]8!#>W0I!#>W+S6dO2S6e!#Ef,!#;o&S6f!{w$uQ6Kft!{X&R!#Ej0<1tpB012!#3j%f0O5!#5b%63Q5[Q64Q!#6e+!#BS%!#6j%!#:''3S6gO2S6h!#6o7!v@,iO3!#6o&j!#6o6h!#6o$j!#6o&i!#6o-6:!sG+;!sT+6Q6<Q!#6U2gO3S6kO3S6lQ!#6P+gO3O6!#6M&lQ6i!#6M$Q!#hm5!#F7|L!#F78S!#F7~!#F7RWp!#F<4!#g11!#F<$!#F7+JQ6eO2S6m!#dM$6n!#Ex/6!{@'!~n5!}o26J!}e'6`Q6fO4S6p!z~<!#;%B!#WI,2!#:n,q!#;%4r!#;%&r!{3%sQ!#:|126O1S6t!#:|,q!#:|<9!sA&6gO4S6u!#:y/!ur0!#7H,6S!#:s&iO2S6v!#7B&6TQ6W!#Se$6pO4S6w!$?F+!&,_4EQ!#Yf&!uR,xO2S6y!~\7!#;60sO2S6z!#Xx&!#;3%6KO2Q6z!#;33s!#;3&!#;09u!#;0'{!#;0/sO1Q6{O3dQ!#;$R51Q4s!#8{%|Q5o!#;'%}Q!#8y+!#65&6V!sN&~Q6]!#;'3HO2S70!wO1Y!#;'2LO2S71O2S7!#XE%!#;]+}Q4|!zc&S73!#XHC!#=,%S7!tQ-QO2S7!#b32!#;$/XO!tK$6!#;$+77!yC,5q!|7$l!#:v?!t3$!%Cs&S79O2S7:!tr9!#:v4K!#K0/7;!#:s'|!s\;Q78!#:s&7<!u,-=Q!#Oy2!#:v?J!#:v,7>O2S7?O2S7@!tO+!#?G&O4S7AO4fvQ6yfu!{C&S!#:y-!#:t&lQ6if0O5!#87%6oQ!|S$!{z7!#3X3!#cl7!s%J!$4f$7O1S7BO1S7C!}F$7D!#4,2!}c-7E!s95F!#4J%7FO2O3S7Gg02E3S7H!#4%5!sf$!#pU,EQ1d!sl%I!sE$DO1S7JQ4eQ7IQ7J!sw%KO2S7L!#4T%!#3f7E!s+4!#3r$>!tv/M!s,%N!s8,OO2S7P!#4$6S7Q!#4'/7GO2S7R!#4'2yO2Q7R!#4'27G!#4'@!uB$O4O2S7S!#4'-!s^$7S!s^$UQ!#4$@!#3^-6~Q!#76+70Q!~S'!z=%f0!z<>9!#`7%6yQ5]Q7IQ1;Q7KO3O3Q7Pg02E_S7TQ6xQ7O!wX$K!#_g%!vY%UO5O4g01H?S7V!zy&7Qg01IXS7WQ!$CS%!#<n%2NQ1KQ1L!wA%XO2S7YQ2DQ7Y!sA$L!#3W$ZO3!s^&6aQ2DQ6a!#lW$7!#bY$JCS7\!s|$B!sM%O1Q1Bf0!$$8$!s9-Q1Bg01Jh!s9%f1f0O3S7]O1!um%!$$h%7^Q7YQ6ag01KFS7_!t$'!s%/`!t/0!s19`!sS&!v;$g01KlS7`!tT+LOS7aQ1`!tT$2O4O2i2=1m!sc$=i2>1n!s1$>S7bp!#~o&J!sr%p!$-J%7!%[/'g01M3S7cQ11!ts,2N!vb$!tk91!wz&2Nf0O1!xg&0S7d!wV'!#Cx'!sN%!#G5+7eO<OBS7fQ7ZQ7[Q!v?82D!v?E2D!v?/Q!v:'Q7aQ2D!v5,!v0%!v''g!wb%Q7f!y7'Q1qQ!upN7dQ1LQ1q!uN'!y^$hO<S7iOBO<g01MXS7jQ!w8%W!z]+2Q1p!#O/+!v-/kQ7\!tM'!{8%pg01N?S7l!si%!s\,!w:'!s6&O2!w447eO<fsO4S7mQ7kg01NaS7np!#<K$Q1pQ1q!#<[0og01OFS7pp!#;G$RO2S7q!sP%p!$A,&!s]$!sA%r!s4'!#G3%1RO2O2!&Zf$!&Zl%7sg01P7S7tQ1{Q1~O2S7u!$c,$!#\v$7v!sk'~O!$5i$qQ20!sl'S7w!s/'x!sN'!s\$yg01P_S7zg01Q;S7{!t,%f1O3pB0000i2?2Ha!wo$?S7|Q7yQ7z!uk'0!tt-!sF$}f1Q5Fg01Q_g01RE!t7'O2Q7veS7~O1S80Q7w!w`$Zg01RfS81O1Q1CQ81!|D$SRS82!~j$O2S83g01T0S84Q1B!sE$TNS85g01U2S86!s;'U]S87g01V<S88Q88g01V\S89g01W<S8:!~>%WgS8;!s1%XJS8<!tS$5O2S8=g01XmS8>Q!|f08?O3S8@g01YPS8Ag01Z7S8!{6$8@Q!sT&qO2S8CO3O4g01ZZS8DO7g01[:Q!tn&Q89O2S8Eg01[\f0f2Q5FQ2;Q6!z'$!#xj%\Nf0f2O2Q61O3dg01]:!t+%f1O3O4S8Fi2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x!#6F$!$Kp$!#85%!&R~%!uY&GQ2DQ8G!$8~$3!x7$Cf0p+01QO1i2D7__arith!s|$Di2E6__sat9!s6$Ei2F!s6%8!s6$F!s<'G7!s<$10!s7$Gi2H4cstr!s4$Hi2I3HK!sA%IO4!#9v3g01]YS8HQ1BQ6dO2!tw%I!tw$IQ2NQ!sA%!$7`'O1S8JO2O3e!#:1&mQ6nO3S8KeQ8Kg01^9S8L!t3,KQ7?O2S8!sS$!#T^~!#T^,NQ!#T^7U!#T^~!#T^RYp+01Xp!#Th/!$KG6Of0!#TE+!#N0EYQ58!#L'$8NQ5k!#s=$!#K~+!#ID&7!#Hi$S8O!#A^,!$00174!#Mx2MO2S8PO!#Mu%!#NO+}Q4x!#LI%S8Q!$#?D!#Oz%8R!#Mu+RO2S8S!sJ-!#Mu3Y!#LG$!#Kk&8T!#Ct,YQ6JQ5q!#Mr?!t0$U!#Mr%O2S8V!tl:!#Mo3!&Sj/!#LC'o!sY;Q8U!#Ml%!t|-WQ!#e{1!#Mi@K!$$C9!#Q|&O4O4fwQ7Pfv!#FG%T!$bi-i2J1zpB012Jg02R:S8X!z-6!#{-1!$D,6!#{8,!te%7>!th'!|s-p!$XQ/!$__1!${]'!$ql$7@!$B|+fup+01Yf:fqfpQ!#?]'X!#?]6X!#?]/8Y!#?]4Q!#?X$X!sW-!#?X-X!#?X<tO4S8ZQ8YQ!#?S$Y!#?S1!z9$S8[Q!#?N$L!#?3$8\!#?N+LO2Q!#?C1N!#?C68]Q7uQ7xQ7|Q7}Q!#=7%ZQ!#=/1`:S8^!#:p%!#<}'`XS8_!#;0+7Q88!s%$9Q85!s=9:Q1BQ8Cg01a<S8`Q8?O4Q8DO7S8a!s[B?g01acS8b!#<j&uO2S8c!sf&O7Q8EQ8!#9z$@!#;[$!#;R$!$i]&q!ws/dQ1s!yE,uO2O2f!#:2$D!#:d$!#:p-!#:e$!#:]$!#:V$Q!wb38[Q8\Q!vjGQ!ve2Q!v`YQ8`!u~'{O2S8e!vf+f!saBeQ8bQ!vVJ7y!vF${!vADS8g!vD5OZQ2DQ8MQ4VO2f0O6i2K1!sB%KO4OBOBi2L3sf!sp%LOB!s-%pB012:!#TX&=Q5KO3g01bJS8h!$2>~!$2>4J!#=M8Q!#=M~!#=MR!#616!#6#8!#k,'H!#8&2G!$2>/8iO!$2>4!#>#E6!$/T&Q4x!$>7%u!#9W=!tX$!#:\,8!#>3'!#tp05vQ5j!#xr%!#an'}!$+t+!#=s:5l!#m&+!#=U7U!#=U/Q!$>C'5Y!#uQ+!#=R;NO2S8j!#=R'!v47!#=O6H!#=O64!#d=<8j!#=O2Q!$AS1!sZ28i!s~-!$@;&O4O4fsQ5Dfr!#=2%P!$/m-Q8L!#KY$Q2;Q2;p-0f0Q7zg01biS8kn0112;!$0[&i2M1e!}Y$Mg01cFS8lQ5Kf0O6Q8kQ8hQ8kf0O2S8m!~G&!#V/$:!sl&1!$>O$f0O1!sF$:i2N2b!#3^$NOBQ!$l\lG!$l\6!$[8,8n!$lb&!$^1~!$^1~DQ!$]_'!$lA08nO3S8o!xx$8o!}u+!$[6:O7O3!xA%!#P?$!wx%!#|R$4!s+$5Q1!'1z,!$uQ~!$uQV!vL<!$i:+!#5c+!#D?,!$aZ/VQ1Bf2f0O3!$iK0!s`$F!$iK/!s_&f3f1!sT$!$iO8F!sL&4!$um$!$iS-!#7#6!sR$5f!sP$O!$iW%OO!$iW6H!sS&6f4!sS%!%'T$!|HmL!|H9!tC$7f5O3S8pO2S8q!|O'!$#^~!$#^~!$#^+!$/>38!%Lv$8rO!$v488qO3S8s!|q%s!$v40GQ6_!t:1!#KG1PQ6!tj$!%4N2!#KY'6bQ5mfz!$f{+!tV%!#NV,8p!tI$6[Q2PQ6cQ2S!#L1&OOfuQ4B!$0w7!#[%$1!$ti$!$ta$!$tY$!$tS%0!~5~!~5T!wv2!#5V+!#O?+!#@m+!w$-!x5,C!zs&1!#@n,!~;0!sf$E!~;0!~i+!sZ0!~A9!~g+!sR0!~G-G!yo3!~s+!sX0!~M&N!~M8!~z+!sY1!$u0%1cbS8t!tg%f6!sI'g01dAS8u!s>%p!#3;-!#{`,8vf2O5O5!sa$!s[%eS8w!v:&Rp!|$%!v:-I!~c'!v:1S8!%DM'!zb$>f7O2S8yg01f>S8zQ6aO1S8{f4Q5FQ1@g01gPS8|Q1?Q8xg01gnS8}!#AP'1S8~!uX$7mQ7kQ!#k4+7oQ7qQ7s!#M{Va!#LU;8d!#LE=90!#LE4!$8e%8{O2O;Q1MQ1=!~u$?O1S91O1S92g01hNS93!vi'Q8{!#V@'4Q4qQ91!vi$?Q8y!vj$!sb$4!xy$!$8Y~!$8Y5Mf8!#LL0T!#7s~!#7sR!#[f6!#[\7!#7s+K!$+;5!zt$8!{a-9!%/;$96!#LY7!#3l$Q79!t31!#\:1QQ71p!%EA:!#7q$Q7;Q6Uf{!#7o+96O2S97!#7r/95O2O2S98Q76Q2PQ7<Q2S!#]&&OOfvQ4B!#~]4Q4f!$fR$!#NY>!$4S%!#JH098!#Jl+!$$--5X!$$-5!st/!$2\1!#e9'Q!$21'!$0w=97!$0L5O4fv!$bd/98Q5<O3S99!$Tx79:!$%^6Q5JQ5NQ5T!$&qD!s+%!#hX%!to1!#c}3f9!yH/;!wk%!$3\+!#i;+8OQ5|!#i&,!#h@6!#gD15X!#gD&!#ft'!#ehT9;!#ec?f0!#eb7!$,'&!w=3[O3Q5^Q!$f:39:Q5aQ99!$f56bQ!$ew%9!sv$!$em+!s|%<!x;$f0O3!t<$!sA-!w35;!w3/=!w3%>!sf,!#[?~!#[?3Qf<!#5k0X!#5k~!#5kR\p+01[p+01Zp!#qo&!#j]7!#5k+O!yS3N!w<&<!w</?!#5k$@!#5k5S9A!#[IEqQ5X!~B&3!{&?9?!#Wz/S9B!sK%!u6$O2S9C!{n>p!$cG%9DO2S9E!sj$S9F!|K$!}9&Z!tq7pQ4|!sS&G!sv3P!z-%H!#\V%!#Zn'}Q5oQ7!$>#$9I!#sNDx!t/&J!uF,UO2S9K!v+9!#\w$\!#\w0!s`+SO2S9L!t23!#vL&9MQ5kQ8RO!#]=>!tK$N!#]=SO!#jJ,9O!#3g+!#v_+!#]@39N!#]@34!#a5>Q9@!s~,5|Q6!$B-&9PO4S9QfzQ60fy!#4n%W!#L33!$f0,!#3W9:!#E|,2O2!#9N%RQ61O3Q!#gq~!#gq6Pf;!#3X0W!#3X~!#3XR!#3S1Xp!#w2:!#3X+N!#3X2MQ9=!#3F$SO!#gfWl!|M'!y}69>!ym,!{y5!~'2NO2S9T!yr+k!~u+!{f19MQ9E!$rK%!zh+}!zJ/!~L99GQ!#4N+!~-7[!~-1!$#''8R!#3T+!}h<TO2S9U!}hTN!#h#-S9V!ut'!#?8+!}h5!#~S3Q!%3X9!}h'S!}h-!#@N&O4O4fyQ5Bfx!}b&V!#h&55K!#h&-8kQ7z!#g}0!#gx$Q8lQ61!#gs'!#gi%S9W!#gl&!~Q&9RQ5KO3!$aX+9TQ!$a,-=!%;B$9XQ1=Q91Q9XQ!#NK'Wf0!#NJ01<g025SS9YQ1>Q1;g026>S9Z!s1&gS9[Q1>g027ES9\f0O1O4O3S9]O2S9^Q2Vi2O2bsn1011!uB$21112O00!t'+8ES9!''[$>f<O2S9`O1S9aO2S9b!$bj'9c!$bj1!xE%!$bK%!sD%92Q!#PK-!sx%;O2S9dQ9!tc$eO!sL$1MQ!us-f0Q!tw$!tq5S9fQ9bO3i2P1o!tW$P!tT&9_Q9dO1S9g!vs&9XQ6]Q!u#,Q5FQ9X!}V'gO2S9hO2Q!vd'Q!v_$Q!vZ$Q9\Q9e!vV%g029XS9i!t+$O6!w^,VQ9V!w_,f3!'2<3Q!~2$!$eS'!v=-6!$LO%9TQ6kO3S9jg02;9S9k!s9$!$eL-9Xg02<ZS9l!tE,j!$&b'91Q9]!uU$OS9mO5S9nQ9h!$8j%9XQ!s5$Q9X!$f/+9AQ9QfzQ5D!#:J4Q!%G%;!$R/'!%Ff4!s;$4jO1S9oO!$T529p!s95!$T#$HQ9qO2O3S9rg02>;S9sg02>gS9tQ5K!$TS%!$aq-!sq$!sW$u!$b?,OO1S9v!sL-oO!$a|'5S9w!#P};9B!#5k+9FQ9b!#Bj,!#Ao&9PO4!&4$+!%G;4?O1S9xO1S9y!uW+2S9z!#>D6S9{!$Tj/9rO2S9|O!$Tj05DO2Q9|O3dS9}!$Tm/9r!$v#'9~!$Tp8!ud$O4O2S:0O!$Tp,!sa$:0O3dS:1g02?SS:2Q10!tk'!tx%!zP&D!zP$!yw,mQ9aQ!#QY$1[g02A7S:3Q1AO2S:4Q4RQ!s4$g02A`S:5g02BIS:6!wT$<Q9uf0!#8_6!s+-6YQ5!#Fd$!#:s,!#R@<=!#Iu,:7!#8[/S:8Q!#F6+!so'9H!#ET$:9Q70!xR+!#Co0!#F|&!#=$+QO2O2S::!#H,%!#Hm'}!#FA+S:;!$cLD!#J{$S:<!t/%!}v$O2S:=!u`9!#<}$]!#<}/S:>!zh-GQ6TQ9M!#=$?!t0$?!$<U+:@!tl9!#='4P!#~+6!#M0;`Q:?!#=$42!t5@!#Ba0OQ:7O3O2S:!yf$B!tA+!#L2':CO4S:DO4O5f{!zb&5DQ5_O3S:EfzQ2VO5p+01X!$TY'0!#YE%9{O2S:Ff0g02C9S:GQ:FO1O;Q6AQ!%+:'!#Gt~!#Gt,Rf=!#Gt0Y!#Gt~!#GtR]p!#TS4!$@27!#Gt+PQ:A!#G\5S:H!z&6!}O/:9!#<p&!#?G&=!$Lb$!}R-:;O4S:IQ2VQ:DO4f{Q9z!xY$!xW$!#:L'6EQ!%/$1!sZ%!tI0!|K2J!|K':@Q:C!yy%Jf{!#823EQ!#7z+S:KO2S:L!tQ5O7Q!%-e19z!%-e&S:MQ6NQ6P!$qjS7!$2q$p!|\0!#5i<>!#5i-N!}D1!#3o+!sl'::!#6k%!wK1>!wK2!%@#0!#4n&!#5w+!%z<$!#5t$!#KR,!#4K'O4S:O!#5tB!#X+%:P!#5t+WO2S:Q!uk9!#5t$^!#5t1R!yr,9JQ6]Q9G!#5t?!t0$S!#5t,T!tl9!#5t4Q!$4z7!#:S:`Q:S!#5t4Z!t5@!#5t0PQ:N!#Ua$S:U!#5q'!#9v+VO4O4f|Q:Lf{!zX&Y!#de3!%,v-!#5I$:HQ!{Y$!{77Q!%d3G!$r:7!#DK4EQ!$qs$O1S:W!#D0,:XO1!s$AS:Y!#DS%:YO2O3S:ZQ4gg02S^!%;A,<O1S:[!#D&+!s~$!%#C+!%;\-!tN$!sA&!%cg/!$st$8!tG,\O1S:]Q!%cb$:]!tL%^O4S:_!#3q%!v[$!%Z`%2TPS:`!#Zp%:BQ68O3O1S:a!#3W3!t:'!$rO%:!%g&'S:cO2S:d!sX99xO1S:!+5;+:fO2S:g!#m|1:h!#4J7!#EF-:ZO2S:i!#EF1:LO2Q:iO3dS:j!#EF/:Z!#EF':k!#EF8!v0$!#EF$l!#EF-!sa$:l!sa$m!#oH8!~z5!}~3J!}~':TQ!{P'f0!{O>!#m6&:a!#>e%:LQ!%Tq':^O3O3S:n!sB-_O3S:o!#mR1:hQ5aQ:aQ:KQ:cQ:f!#mR%:^!$R$%!wt%p!s4'!wU$qO9O4Q:a!#mh/!y,,U!y,&!#mm0!sF+!~Z8R!#8'%!%yF,S:!&Q+$:sO2S:t!s{/!#aP~!#aP3VfA!#@Z0]!#@Z~!#@ZRap+0!#7U$_p+01^p!#ad9W!#@Z+T!wC3S!wC&!%}A,S:uO3S:vO2S:wO2S:x!%6q$:y!#A50z!#=uD9GQ70!#;@%{!$I%;!ta%:u!#960!#;n'YO2S:!%PP>p!#`%%:}O2S:!%U]%;0!#>62AO2O1S;!#>9&S;2!$c35!t,'5k!sm&3!t83UO2O2S;4!%1l%!#MF,4uQ:<O4O4S;5!#MFC6T!t/&6!u`,ZO2S;7!vC9!#>P$a!#>P0;8!sc,XO2S;9!u>4!#B<$S;:Q6JQ:P!s]%;!#>q;!tQ$<!#>q+;=!u59!#>q4T!#Mg7!#>q<;<!#>q0S;>O4S;?!%Jr5!s`/:w!t+-3Q9JO4S;@!uM%AO4S;!{=$@Q!%V2&:dQ!#9:3;Cf~!#6[%!'ib-3i2Q2K!$uJ$Q!#o%'!#4k@Q!|N&?!#o7,!#o9$!#;f%;D!#o;~!#o;<Uf@!#4i0\!#4i~!#4iR!#4d1]p!#4d5p!#h~$!#4i&SQ:sO!#n{V9M!|{,E!zP=!#43$r!#430!|_5!~l2SO2S;F!{%+G!#3{2@!#K30!%?11;:Q:~!#Jy%!{\+}!{>'O4S;H!#3O:;3Q:!$VZ9!#31$`O1O2S;I!#34,JQ!#K6':P!~n$<!#J^?YO2S;!+Cr&S;LO2S;M!w-7!~n7S!~n/S;N!}k+!%T#91`Q;K!%=w&;O!u,-PQ!%gc::!%{m&Q70!#A{%O4O4f~Q:df}!~A&[!#oZ/!#nn'Q!~>&;D!#nn1!%QH2q!%QC&!#fC$;QO2S;RO!%Q>/5<!#mB';S!%Q-5;!#PS$;S!$?G%5<O!%Q-0!sG&!%Q-$!s3$!%Q-6;QO3O3S;T!%Q'+!s9$!%Q'&;TQ5<!%Q'/:zQ!#5h&:g!#5L4!%LO>7B!#Kp1;U!#Kp%;U!v$%V!%L3/!&0W'4hO!%K~6!v]$Q;QO4S;W!$:zA!#>l75!$7F&S;XO4Q:|Q!#=Y&;5O4S;YQ2VQ!#8S$Z!ui%!w$&!#Lq,!#J~+O2S;[!#8V6!#Jj/;VO2S;\!#Jj2gO2Q;\!%>v2;V!%>v@!um$O4O2S;]!#Jd-!s^$;]!%K{V9JQ53!v3&^!#3K,pQ6]!s=&_O4Q!#?<+!sE';4!sE&`!#4a2B!#4a,S;a!#{l-!s+%!#@A&!#5\+V!}k%b!$}A%!#B2'}Q52!#?['c!#AJC!#DZ&;d!t/%!}t$O2S;e!xy3!#5?-b!#AJ/!#5l+;3Q6JQ;:!tL%f!#5<;!t0$g!#A%,h!tl9!#594U!#A%7!#Fd:`Q;g!#A%2i!#8b4!#:67!#?V'!$ZJ&!&Fq-3S;jO2S;kO2S;l!tV'!#Ed%S;m!#5k$p+01AQ;[!|$%!{\%]!#Y:5;TQ5<!#Y:-zQ!|]'!|>7Q4!%ltC!s;;EQ!+cY$S;n!#3p0O1S;!#v_4;p!#4,&p!#4,$q!%Y:3QO1S;r!#XZ+;o!#Xu/!#v<-!tB$!sm$s!%m8$;t!#4B/!#3T$!s2&;Q!#G-O{O2S;uO2S;!&:e&Q5uQ;>!#=}$!#F+$O4S;w!#4T8!vB-4>!u{3xO2S;y!#4fDqO2S;!%Yc2;[O2Q;!%Yc3;q!#4fAt!#4f'!%Yc/!s^$;!%YcQ!#4U$;XO4S;|Q;7Q!#3i&;cO4S;}!w=-fQ!}B2;_Q5hQ!|D'!{@2y!{@C!#<>$:}Q6>O3S;~Q;vg02DUS<0!t'$~!~{2Q:}O2!%@5&;vQ6@!sc$!%v9$!$$t%!x\%O6!|=0!xF&!wm7Q!%UVg:\!|+3!y9-<!s962!|I&<2!{Z$<3Q!%U47!sa$!|>&7IQ!#aS$!s/$!s]%4O2S<5!|6&!u]'7P!zL7S<6!zO0<3O2S<7!zO3yO2Q<7!zO3<3!zOA!tR$!zO$<8!zO/!s^$<8!%T/;!ytA!~3>U!xu&!#83,!zD1S<9!zG&!%AZ$!zF=!%T`&;!%T`,<4O!%T`$Q7TQ;!%T[&<4Q!%TP$Q!%TK$:zQ<6!#E3-fA!#E\$!#Pa~!#Pa,WfB!#Pa0^!#Pa~!#PaRbp!#^Q4!$Md6X!#Pa+UQ;kO2S<:!#]w$<!$Q]+!%@K9!#4_$!s2&`!%fz,!#4m%Q2VQ!xw+Q7P!xx;7!$6e%!%YZ1T!%YZ&!%Y]'<<O1S<=O2S<>Q2DQ<>!%Yb,<?!%Yb';uQ2DQ;u!%K<$<@O3Q!%Y]F7^Q<>Q;uQ!%Y0^!%XC$T!u7%!%XC'TO2Q<=Q1{!%UGQ<<Q1{!#hA%1{O2S<AO<OBS<BQ<?Q<@!%Wj_7g!uf&<B!%W9/iOBO<!%=i+a!%=i6a!%=i/<C!%=i;a!sW-!%=i-!+Gp$!%=i7}O4S<DQ<C!$j0%b!%=i1b!tB%E!%=i%U!%=i$<F!%=i+U!%=i4W!%=i6<G!$k$6BQ!$k'33!$j~+!%9%?;!s+$=Q8eO3S<HQ8AQ!%Rg$<HQ!%R\$Q8D!%9@<!wb$!%Q<3!xf$I!{W$I!%Q75[!%,7%!%<~G!%PV1T!%P6+:v!%PQ%<J!t9$JQ!%P<0:xQ:yO3S<KeQ<KQ!%P7$<!um$!#6p~!#6p,XfC!#6p0_!#6p~!#6pRcp!#6u4!$0-6Y!%O|P:<Q4u!#<U$6ZQ;XO4Q!#Og+!#=9&;b!#LT%!#=A+fC!#=6$!#78$!$PX1!#Pa&!#Qj+WO2O2S<L!#Qj$!#RA+}Q5Z!#PD%!$:SD!#T%%<M!#Qg+\O2S<N!sJ,!#Qg4c!#Qg0!#9H+6Q6JQ;3O!#_z>!t,$O!$PRSV!#@O2!&E;91`Q<O!$'R3!%TA4!#QY=U!#QY%C!#j12!tJ+!#Uj&!#I3&B!#;q%A!#;q%^!#;q3JQ!%Oz$!#={6!#gh+!#>,7p!$7H0Q;j!tf'fB!%Ot%!%PZ;!%6V2p!$s0'Q;!}W$!'C51!$s',p+01cf@f{fzf;!#9Q+b!#9Q6b!#9Q0P!#9Q;b!sW-!#9Q-b!#9Q<~O4Q<P!#9N%c!#9N1!zH$!#9K%VQ!,@H$!#9H&V!#9H4X!#9H5Q!%IT9<;f0O6!$U;$Q;1g02G;S<QfAQ!#;/2<EQ<FQ!#:7Tg01j7S<R!#:<8!%MP\=!%ME&<S!sVB=!%ME1S<TQ2UQ88O1Q<TO8!#;;@S<U!uW$v!%Q<'f!xm$VQ1sf!%Q0&!%je,CS<Wf0fHfAO2!#;EM2O6!%Mg$!%MZ/Q!%BR9Q!s+$N!sT,!%N80!%C0:!s\'i2R3RD!s;%Ri2S3BR!s3%S!%9zmK!%9z78vO2S<X!%9n&!&Y_~!&Y_~!&Y_=8!'OT$<!'zU:<XO3S<!'zU$<Z!%9n0FQ5x!t:1!#4i1OQ5mp!%9i8fzQ5zQ5ify!%$z+<!'z91!wE$O2Q5sQ2PQ5{Q2S!%^t&OOftQ4B!&Sm8!%E2N!%9u~!%9uP!%SZ;!%E6+!#9E+!%Hf-!x<+!%7`,!s-$1!%E4%!%9y/!sj$I!%6e/!%7R,!s-$2!%E>%!%9}:!%7=,!s-$3!%EH&!%:%-!%/}>!s-$4!%ER%!%:,'RO!%:,6K!sU&9!uS'!%E\%!%E^'!%:+':!u='f5O3S<[Q!%:--L!sC&:Q<[O3S<\!%:%+:O1!sk,7f6!s^+f;!u_'f6O3S<]!sx0M!sC&;Q<]O3f3O5!sw'7O1Q!%:u'Wp!$uv$!w6-!$|:,!v0%f7!w6'S<^!#<Y'9`Q8zQ9OO1S<_f5Q5FQ1@Q!%:e$<^Q!%:S&!#>D&\!#>D6\!#>D0`!#>D;\!sW-!#>D-\!#>D<xO4Q<`!#<c%]!#>D1]!#>D,P!#>D1P!#>D4R!#>D6!%;S=<_!%;S&92!$kq,Q<_!%;>99`Q!%;6'!wb+X!tl&!wb-O!wZ&=!z5'f8!wb,aQ1!$Qa$>f9O2S<bQ8z!$ZY+{O2O1S<cf6!wq1aQ8}Q1{!$yN$!wv,]!wv7]!wv1d!wv<]!sW-!wv/]!wv=yO4Q<d!wv&^!wv2^!wv-Q!wv2Q!wv5S!wv7!%A]Uf!%A];7y!%j?O!y,&c!y,7XQ<c!y,:<b!y,,!#^w'!#^o+K!#U+$!x\%eO1S<fO1S<gO1S<hO1S<iQ1`Q2NQ!sC%j!#kJ&!%E,$<kO2S<l!#_7'1`!s%&!sO&!xS&m!s3/n!s3/oQ!sd$!#_\JiQ<o!#^XRh!sZ-!s]+K!s]+Q8G!sS%S<pg01iSS<qQ<gQ<n!s[<<pQ<qQ<fQ<m!sJCeQ<!&XC$BQ<jO2O<!s$%Q<lQ<!&wJ&<lO2!#_--^!|E7^!|E1r!|E<^!sW-!|E/^!|E=zO4Q<r!|E&_!|E2_!|E%n!y>&;O2S<s!sJ-Q<s!|g-S!|g2S!|g5U!|gJ!#_Dc!s+%@Q8?O3S<t!s-$Q8A!#_c,>!wE$!{&$uO3S<v!#_]SQ1`Q8G!w`/w!s3,!#_}$!t-%x!#_r+!#_1'!$GB$!#_|Bi2T5cstr!#32$T!~r/!#`3'!&1;+!#84&P!#8+%>!#>T&f9!#84$S<yO2O1!}-$!#`A&!#?w$<y!u%$!s4%f9O2!u1$O3S<zeQ<z!z_,_!z_7_!z_1{!z_<_!sW-!z_/_!z_={O4Q<{!z_&`!z_2`!z_1<O2S<|!z_0|!z_-T!z_2T!z_5V!z_g!#Sg9<S!#RI+S!#RIB!t1$rQ<V!#R,-!yV/BO2O1f5!#R7G!yO0!uf'!xX$:O2O2S<}eQ<}!$ns~!$ns4Uf@f<!$GS~!$GS~!$GS7!$Y[<!#G6$f;!}:%~O3O2S=0O!#QJ%f;O2O2f;!%S4,PQ;L!t81!#RU1YQ:}p!%o2:p!%k_1;NQ;!'VN$!#QD+=0O2S=1!#QG/<~!x|$=2Q;IQ2PQ;OQ2Sp!#`85OOf~Q4B!$Cv4!%SLG!$J17=!$Iy6;GQ5!$I?-!$Hj6!$H11!$Uh'Q!$G^'!$FL==1!$FL:!%O5-=!%@|%=3!%SL7=4!$Fw6!%SLS!$ZMC!y]%!'gI%f=f<!ye$=!%X=$=6!$<~60Q5Z!%W+'!$C;$!v^48!w6-:!#h8+!$6~+!$UwC!{_2SQ=5!#i51!$Mt&!#i5&@f0!$Uf7!%SS6=2!%SS<=4Q5aQ=3!%SS?=3Q!%SS4=6!%SSM!%ip&?f>!#U%&!%SQ~!%SQ=YfDf@!#64,`!#64~!#64Rdp!#u94!#n%7!#64+W!yS3V!w1&!%mO&@f?!{M%!%'Q$=!'w''f?O2O2f?!$W8H:PQ5!~H'5!{+?=7!|]%9!|],!#tI+!s]'<L!#rq+!#v:%!%Si0!#u4&!#v:+X!{t%{!#vf/}Q5u!#tl%!%RkD!#x/$S=:!#v7+]O2S=;!uE9!#AW$dO!#v70!#xd&;dQ5hQ;!'Q`-!#v74!t,$<!#v7SW!#D:+!~a,6!$W&<=<!#v<3!$Lm1!sZ2=8!#3a,!#yp+!#3a$CQ60p!+$:$Vp!#EI$!#dj+!%RJI!s-'>f=!~N0S==!$b9$7!&dS%Q1qQ6:O3S=>dS=?Q=>Q62Q1BQ6!&V1$M!&VP$j[S=@!$@p%!t<5!%uN&Af@!t<%S=A!zC%Bf0O2S=C!tC$!#w|$f1Q1qf0!$V~$2;Q!s~+!zp$1qO2S=!$d-&L!{7$!#Sb&!sS$!'h\%S=E!sz/0Q1NQ=A!-#>%6HO2S=FO2S=Gg01k8Q=AO1S=H!tC/=!$V]$S=I!t;%1!t5%Y!t8,1!u3%J!sF&MQ!#eR&S=K!$0%%=LQ7]!sX,2f1O2S=M!sX$S=N!#HM%=N!sd&3f2O3S=O!s>%g01l\!t4%f1n20!#8h&!%Ha$!%Ls&!&dI&=P!tq&=L!xs$=!s+$>S=Q!ut%!wW/!#h8&CfB!#ea%1O!$DVJ!s%~!s%-23O1!s$~1O1S=RO2S=S!&^5%S=T!{X&!s9$O3S=U!$k#~!$k#7]fHfD!#;C,d!#;C~!#;CRhp+01gp+01fp+01ep!$&Z:!#;C+[!#;C2Z!z7&!#nq&DfCO3S=VO3S=W!~x%X!#;F'CO2O2fC!#;FH;dQ5!'hh%!%dl:!#;F%WO2S=Y!#73-!#9e'`O2S=!$Y1>p!$Zz%=!'b\'9L!#;h&!$lF2!se'5!#:v&\!sp3\O2S=]O2S=^!#<#$!%6y+}Q75Q=!$38Ih!t/&_!u@,aO2S=`!u~9!#<#$h!#<#0!s`+_O2S=a!t24Z!t2&b!#:Y,p!#?Y&S=c!#<V?!t\$d!#<VS[!#<V-S=e!w:+!%_591`Q=d!#<Y3!%<s4!#<Y/X!#=Y/<M!#<Y-GQ5!zu$F!#<Y%c!#<Y-!#9u&Y!#9u%1BQ1Nf0Q=R!#:F$!#9r,!,9H&=V!#6i%!#\6$=fg01m<S=g!{z%=V!$k>'BQ1NQ=f!ss,!t<&!#<E/fDO3S=hO2!tP/Q8G!tQ>fDO2S=i!tS/jQ!tN%!su$!tM/1`Q=!#i`,!tZ5N!#j1&!t$$EO2S=k!#aW-!t2,l!sc&!tu&!#=;$!tl,=lg01n]Q!sN$!#_q+j!#_q6j!#_q/=m!#_q;j!sW-!#_q-j!#_q;!xa$O4Q=m!#_t%k!#_t1k!#_R,^!#_R1^!#_R4`!#_R7p!vT0H!vG/!uO/n!vQ&!sv$=n!s1,!s<,!wG+2M!sj7!sQ$!#`xG!yh$81g01o@S=og01olS=pQ1Bg020US=q!s1%1!&[H$c!ts+rg021_S=sQ1BQ<<O2O3S=tQ!sa$Q!s<%!x1+S=u!s9'LO2S=vO3O3g022HS=wO2!#bN&O3!#bP&g0234S=!|H%!s+$!&wR$!~k$yf2!#t=&O4f!#tI'O4!#c'NR!$7wU!&wp$6O2S=zQ8AQ!#jv+!s}_=zQ8bg023RS={!t6$eQ13Q1}O1O3S=|!t23!$:&\<t!#lv'!sS?<tQ!&d%'!y^$!$:/&O8O8!#fZBi2U4__x!#X;$U!yy'r!#GJ&Q1`f1!#mQ$=}O3Q1sf3!+OI/q!{>%f3!|%9!'#\%=~!{H6!#gt-!s+$Uf0!#?l2d!#6?%RQ2^!#KW%>!sK&fMO2S>1fBfCfHO5!#hI@i2V!&yq%!#oL$V!#hT-!#6J,=l!#65$!#5/'k!#5/6k!#5//>2!#5/;k!sW-!#5/-k!#5/?HO4Q>2!#5/%l!#5/1l!#5/,_!#5/1_!#5/4a!#m[Gp-0!u4$!#m^1!~%&!}f%f!s6583O4O4S>!#n,C!#u}L!}j%|O2S>4!#v$%!#v,&C!}tg!|h%>4!$Cl&>5!su'g024!s`8f3O6O8S>6!|ZEW4__p!$:m$W!vr'!yn$<w!yn%<Vf3!#Q#%>7!{g4W!%v@$>1f7fBO4!{9A!{$/!s+$:!s+/!#qB%!s4%K!sF4K!tr$!%vs&=!&ji$Q!#V49Q=C!sF$!#UL9!%/h%!#U95E!s]/0Q=GQ!#Tg-I!s^%1!#T\1J!&lE%24YS>8Q=KO1!vP'9Q>8Q7]O!#Y&&=M!sR$S>:!{?&>:Q>8Q=O!sY'g0252!#TFC!'>M&>;!t[&>9!wU$!s+%0S><Q=T!t#$UO1!%2H+=[!%z8-!%z07d!%z0/!%wP9!#Fc%!%&`'IO2O1S>=O2S>>!%2w'>?!%y;5[!%v3&!sD%!%y;7HO2S>@!%y;$>A!%y;-9fQ!t/+!%xk,>@O1S>B!uN,6]!sN,!%xk0>BO2S>C!%xk=>A!%xk$Q9i!t#$!%xf-cQ=e!v=,f;!%xf4=[!%xf2[!%xf0=[!%xf$>DQ9k!s4$!%xa0Q!%x\'cQ>D!#6p'9mO5S>EQ>C!%xP+!s5$!%xP/!#VI~!#VI,^fIfE!#VI,e!#VI~!#VIRip!#VN4!$a06_!#VI+\!#=[2[!#=[%IQ=hO3S>F!#=^$GO2Q=iO2fDOMO6!#S=<!s+$<MQ6!#R7$Q!%rr:!tD%>F!#Pb/S>HQ=!'jM1pQ=^!#Rk$>IQ9C!#Ul&!%P41!#TR&!#U[+]O2O2S>J!#UX$!#VC+}Q8SQ!#S^$S>K!#U[D!+32%>L!#Ty+bO2S>M!uN9!#>6$iO!#U[/!#XJ'=\Q9LQ=b!#U+?!t,$!&>'T!,pZ/!#U%'!#ZR:`Q>!&>$4!#Xv+!sZ7>G!s~,!#Y<,S>O!#U+$HQ5Dp!&qh$Vp!#_L$!#}s%9rQ!&$B=!xc/>IQ>>!xR-!wh'!t2,9z!t28O7S>PQ9}Q9~Q:1Q!%~H3d!#42&]!%~H3>=Q!#|U$!%~8,Q:5Q!%~-N=:Q7!&{|%!%lV:!#Va-JQ1WO3S>Q!{e2RQ>!%HC1pQ>J!z@&S!x<$!#^S%!%={0!z\'!{e,^!{e%T!#^?%!&|`,!z?+S>U!%WaD!#]6%>V!{e,cO2S>W!u[9!#Ua,!uM-X!xO,=_Q9CQ=\!{h@!t0$Y!%==+>!&J#:!{k4]!{k7!#42;`Q>Y!{k4!%On?!#6+2\Q>Q!#5w$[O2S>!+Mv&!#3j-]O4S>^O4!%}g$IQ:E!{/%!%}y&e!%}y3>PO2S>_f0Q:GQ>_!%}t~!%}t>_fJfF!#;1,f!#;1~!#;1Rjp!#;64!$#,6`!#;1+]Q>[O2Q=kO2fEOMO6S>!'}16!};/>!'pW&!#Cv'J!%U;0;7Q>UO4S>aQ2VQ>^!#4T$I!#4T%H!#4T%e!#5`'!%}s4!s`%!tO0!|=16J!|='>ZQ>]!yk%!uW$IQ:L!t58O7Q!%}=[=cQ8S!{'%;9!{jDf!$\6&GfFO3O3S>c!|\1!#3/+!sp'>!%Z?$!vw3K!vw2!$y=0!#4-&!#57+_!t4%{!#5c/}!#3c+O4S>d!%KKB!+=,%>e!#54+dO2S>f!uo9!#Uf,!#54,g!yF-LQ6]Q=_!#54?!t0$h!#54,i!tl9!#544^!#547!#9f:`Q>h!#=y4!+K$N]Q>c!$$T$S>j!#?9'!#96+kO!#l?%J!zH&I!zH&f!$6Y3!%}G4>`Q!{,BQ:ZQ!%z>'!sR'!%ue%!%f$&>\!%eT&>l!%g#7>m!|1<jQ:kQ!%wr:!yS5!xW3J!xW'>iQ!v%-!%-v$!v$=!$9[&>lQ:nQ!%wQ3>mQ5a!sC$!%wQ3:pQ!%w;%>lQ!%w;7>j!%w;U_!}y&MQ1X!$-4'!%w,~!%w,>cfNfJ!#9k,j!#9k~!#9kRnp+01!yf$!#ag$p!#}U9d!#9k+a!w43`!w4&NQ1nO3S>!,W~$>oO!#}5&IO2O2fI!#}5H=_Q9K!#7T%e!~2?>n!~f1!#5F'fO2S>p!~s>!u<$!#3u+!#7]1N!#7]0!s}+^O2S>q!u-7pQ9!$:d$S>r!t63b!#7{+!$9U+}Q:QQ>VO!#}JF9C!t%&s!tY,gO2S>t!v;9!#7x$nO!#}J8eO2S>!&d+3!#;e&6JQ>e!#88?!tH$v!#O0Sa!#856!%x{:1`Q>v!#853!$>y4!sZ/>oO2S>!+i2&Q:=Q>LO!#}6,MQ;Cp!${&$Vp+01i!#}6-i2X2K!'3<$X!%v8I^!{Z&!$s4&HfGO3!#3q1S>x!$7W$<!+K+$BQ1{!#\G%68O2S>yO3S>zdS>{Q>z!#c~%>yQ!#cG':`Q!$;2<!vu&!tL$OQ2E!#n]&|!#:{$}f0!#`V$~!$;81{!#dj,!t//!v[$!$nY%?0!$;=->}!ta2!%@s%O1S?1!$;B0>|g02Tn!s-%VTQ>|!#o1+o!#o16o!#o1/?!#o1<o!sW-!#o1-o!#o1?LO4Q?!#o1%20!#o1020!#o1,c!#o11c!#o14e!#o17t!$=}&Q!'tZ'!s4$!'tZ$=F!sV'S?!#k?%!'sr%!'tB$6H!'tB+!vc$?!'t9/!se,!z[$?!#pH4f4Q7~O1Q?!#i?'VQ81Q=o!#|H2<<O1S?4O2!s?'tQ!#|F$Q!#|A8!#q3A2Q=y!}M$!#q0A!#oF+!#p=X=!$h8+>4Q<uO3S?5!#q?g=Q8bQ!#{uK!%6LH!#}#+;!%JZ'!#{NH!s+$!#{F&<V!#36$f1Q1`f!$gf&Q1sf!,Kf0qf3!z$$f3!y@$!#z}JfT!#=0&!#3P+k!#3P%YQ2w!#3P$fIfJfO!#zw/!#zT$!#rj:Vi2Y!#{'%!#r[$Y!s+$!%7p+2S?6!#4%1>|!#3P'7Q!+]/$2WnS?8!#4O0!tz1b!tz&!$kb&LfK!#6z&!%N;$?9O1S?:!$GT'!$IR%!sl1c!sd&QQ2Z!sc0;!#s<%!}c$!sd%?9!#rG$?<!tf,?;O1S?!$L3$!#rL'XIQ?9O1f0O4Q?<Q>;Q><f0Q>0Q1{f1O3S?>Q>8!#8\%!s<$O3S??!#r5-!#>x'fO2S?@Q!+_L,!#rB7o!#rBVP!w:%AO2S?B!#rB'?C!#rB5f!+`6&!sD%!#rB7OO2S?D!#rB$?E!#rB1!t/+!#rB,?DO1S?F!uN,6]!sN,!#rB0?FO2S?G!#rB=?E!#rB+?D!#rB0n!uB2!%j-%!#rT+E!#rT4?@O2!+b{';!uz-!#rT&?@!%kK$?HQ9k!s4$!+b/&Q!#rT1nQ?H!#rT0?IQ?G!#rT+!s5$!#rT~!#rT:ifTfP!#K\+20!#K\~!#K\Q24p+023p+022p+021p!#Kp9j!#K\+g!~>3f!~>&!%yj&PfOO3O3S?JO3O2S?K!#Ke'!z|$LO2fOOMO6S?M!#H]<!s+$>sQ;e!#Hc$?NQ!$Fz:!t]%?JO!#Kk8lO2S?O!#FQ=p!#H<%?PO2S?Q!#Kq7T!}}%R!#Kt%S?SO4Q!#[1+!t&1:!&Y|%?T!t53h!#7C$U!#Km$!#]v+}!#Ky,pQ:=!sf&VO4O4S?WO4S?!+b_B;!+N]%?!+b_,mO2S?!$]Z9!#Bx$4!#\~0?[!sc,kO2S?\!t54!+s&%?]Q6J!u%-!vU%S?^!#LC?!t_$_!#]U+?!+b~Kg!#LF6=!$`-<?_!&%z1?aO4!#p05!s]/?KO2S?!+c~'!%Z<-!#S/%S?cO4S?dO4S?e!#L`&SQ:dp!%Ji$Vp!#Gg$!$s_&!&xK@!s%%!&[;3!&$u5?f!s95g!%wR%?gO2O3S?hQ9sQ!&x9/!&ZL,!sg$!sM$iQ!&$X$5S?j!#gs/!yx5?[Q!xo+?]Q?BQ!xM%S?kQ?`Q?eO4S?lO4S?m!u~%!wD&!&5^-!,B7+2S?n!vE8O7S?oQ!%xS-?hO2S?pO!&5d1dO2Q?p!%xS2?h!%xS@!u]$O4O2S?qO!%xS,!s^$?qO3d!#x@4o!#9v&PQ6>!#x@0?AQ!#x@@?i!#x@C?c!ys$!yg$rQ!#~M:!#jI-UQ2iO3S?s!#5;0?!$X#3?U!s~&t!#4q2U!&6n-?uO4Q!#WE1?!+\'3i!}[%v!#4]%!#5E'}Q>q!xz+w!#YOC!#7j'x!#3d+nO2S?y!uo9!#4I$5!#4I1zQ!#7l'?TQ6JQ?]!#3r?!t0${!#3r,|!tl9!#3r4h!#3r7!#9t:`Q?{!#3r2}!#n|7!xK:!#55$?s!#;t$~!tA-;Q?VO4S@0O4S@!,+_$5p!%v>$!&_Z$dQ5_O3!}3%!#xb%20!#xb3?oO2S@2!#xb$@2O1O;!#A9%?MQ!}r'!}S:!&6vB!&,q1!#5/7!s/2!s%+}!#5%1@!$gG,S@4!sD1O1S@5!s956!#5\%@6O2O3S@7!&DZ81OQ!sd$!&7K+!&i]-!t:$!sA&!+rm$@3O1S@8!&Ha%@8!t'%9O4S@:!%+XA!#@8>`Q?!/g7$!%E#'@;O2S@<O2S@=!~6-OQ!#?H&?WO4S@>Q2VQ?lO4S@?!#6j84Q!+]H+O2S@@!#6j9!#6g/@7O2S@A!#6g1?nO2Q@A!#6g2@7!#6g@!v8$O4O2S@B!#6g-!s^$@B!&7eP!#5n$;_!#5;$!#4]&!#3s6!~w2!#5L1Q!#5L%!#33$S@CQ?|Q!|Z%!|X%!vG%S!vG%20!#t'6<Q6=Q?b!&M6+@9O3O3S@DQ@=Q!&7|$@D!#411Q?bO2Q@;!~,$@=Q6@Q?b!yc$9O3Q6;Q?K!sD%!&7z+?MQ!xL'!x,:!&A<`!s2%|!|K,!+e{4@F!s95G!|q'G!{l%H!|q0!&A>-!sd$!&A>8@E!|q0<k!|i&!%BP%@IO4S@J!|i0!{[%!xG&kQ!#DZN!s|$2S@K!#DX,!#D/&?dO!#h{'S!%sX%!#?z6@L!|91HO2S@M!|92@@O2Q@M!|94H!|9BJ!|9+N!|90HO1Q@N!|9W!v-:Q?~!y}$S@O!#<<-@P!|e=!|2%!t0/;_Q=`Q!#:t&@0!v_,T!v_&!|NFP!|N-I!|N%QQ@K!|N'!/QQ2Q?P!%H_&2Q@K!|N$P!|N$I!&AL'!xW&6O5!&:Y%?MQ@L!#XK%2uQ!&:R~!&:R0jfUfQ!#U;%S@Rp+021!#U>~!#U>R5!#UC41op!#UC5!#U>+hQ?~!#Th'PO2S@SO2S@TfPOMS@U!zP9!yn%!zV&t!&:X,!y|F!~0>h!$b8$@V!#Bn/!zO/S@W!zRG!&;X&!y9&e!y95!x''!uXJ!tz%2tO2!u`<!sR&!#F>1]!#F>&?|Q!u2Q!#rF&24!#rF524!#rF/@X!#rF:24!sW-!#rF,!#Ui$!#rF;QO4S@YQ@X!#rI%5!#rI1!tE&Z!#rL%hQ1RO2S@[!#rO+h!#rO4j!#rO5S@\!$o@@!#q1,q!s+$rQ=uO3Q=v!#pyB=y!$ms-S@]!$bt`!$bh$4!w9+^!$mY8!#q5K@^!$kj%@;O2!#oD+!#o>N!#o;&<x!%44'!#oH%!sz%!#nq<!#KY+!-q^&[Q2~!#k}%33fLO3!#nf,!%fAB!#kE$?LQ@<!#{''@SQ!&:x~!&:x0kfVfR!#eS,2!#7;~!#7;R6!#7@5!#n$$p!#7@0!#7;+i!wl3h!wl&VQ2m!$$#%@_!#7]'QO2S@`O2S@afQ!&;[F?VQ=;!#6_$!$M}9f0!#W#/!,Ta1pQ?!,YT%!sY/!#7]%!#5v%!$2O0!#Uk&!#Vt+j!#CB$!&fd%!#WK+}Q=a!#63%!#VqC!#YU&@c!t+%!vt$O2S@d!uK8!#4k%6!#Vq/!#86,!#Xh/!/i4$Q?TO!#V}>!t<$e!$16Si!#A%%!#;,&!#C`=@e!$113!#h`2!sZ1@_O2S@f!t%+!#Zb&!#9s&U!#9s%T!#9s%1!#9s3J!$/b%1`Q@S!#=&%g!#3w'!zbE!s-%R!&=H/3S@!#j5$@i!{N-f0O2Q@`!#4[$!tH$!&Q{1hQ2NQ?4O1S@jO2S@!#@H/!%qx$!%aj$!#w$$@l!#Dz'lO2S@m!%qy'@VQ!s4$!%qII@kQ@V!&R#eh!tx%5!&R#&hO2Q@jQ<k!%rMQ?4Q<k!%pg&kO2O<OBQ@mQ@m!s;&@m!%p|/25!#>t65!#>t0n!#>t;5!sW-!#>t-5!#>t?RO4Q@n!#>q%6!#>q1!}+$!%iF+RO2S@o!sJ-Q@!$3A$!#?8$j!$2^1j!#?54l!%iFL!$zi4!#>L,!%&'@v!&Q:+!%po+!#=W&<uO3O3Q@^!&QPI!#=T4Q<x!{8%f0Q=}O2f1O!&QU'!#=I'!{K+XO2O1p+0!,%I$!%j:P!&Qp1h!%pk5g!#hU'!$'Q&!}x2p!#Y]%@m!%ps,!}C'!~l$!sI$2S@q!}^/@gO2Q@SO2O3eQ?~fF!%&>'@qQ@T!#>r+iQ!#>r~!#>r0lfWfS!#>r,3!#>r~!#>rR7p!#>w4!xg%p!#>w0f0fR!#>0G^Q>q!#8_%!$Vy32v!#9R+!#<%+!sJ'@!&R{5W!#>%/t!sY0!#<{&!#>%+!#78$!#=~$!#>U'}Q=Z!#<L%!#=~C!#@;&!#={&!+W,$!#;C6!#3r$7!#=x1!#@M&!#?l0f!'zD$?!,o$?20O2S@r!#=xSj!#=x2!$iE91`Q@r!#=x4!+/7?!#<g1i!}e&WQ2p!#DK$!tE,!#B&,!#><$V!#><%U!#><%2!#><58Xp!#F692!zG<p!$+w0!tf%@hfQfVfRp!$Qr0p!$ds/!&S}<Q@!s[$!&T$7p!&Ao%27f!uF$!&G#$fKfJOZQ@a!&P=,@O!s3-?AQ<QfPQ!#R;2@ZQ@[Q!#QC7<UQ<Wf0fWfOO!&MAQQ?RQ<QfT!t=W[fPO!&NXa212X!s+$K!s2-X!s>1012X!#cX%>x!%0P$!$Lm:>~!%1m1!$L%-?0!%1m-!$Ki-?1!%1m0>|Q!$?^,?7!s^%!$?I'?:!%1~%!s4%;!$=g,!s:'9!%_+$@s!s7'=!$>a,g02Xj!$>4+@sQ=PQ=QQ?>Q??!%Zv~!%Zv7hfSfO!$\[,o!#9\~!#9\R!~17!~#9!#=c'f!#4'2e!#4'%SQ2aO3S@!/#W$@uO2Q2fO2fN!$\TH>r!$4I&!$1e<!#?G$t!#6$0!$4&4!sZ%?!,Y9'!s6%!#s1'S!$\=0!#}V1?]Q?Q!#:I%!#NR'}Q<NQ?c!#:I>?T!#a-+!#:173O!$[G8j!#9I'?^Q6JQ!$7t$!#:+:1lO2S@!$[6Tf!$$z7a!sY;Q@!$[64!%/\4!sZ/@u!s~,;eQ>s!#9j-RQ:gp!&TZ$Vp+01n!$[3-!#D&&!&Mw$MQ!%Uz${O!%Wh/2f!#Q=%wfD!#Dk+w!sN$!#6[M!%En9!%EGa?5Q8AQ!,/?'!#aA'!%ChD!s+$!%C`1x!uK%!%CU<33f7fK!%CUSX!#9D%!#8`G!&`$9!sJ%!&`^7!%DKD!&`|DZ3ZL!&=e$Zi2[3ZL!sH%[i2\3RD!u5%\!s+$Ri2]3BR!s9%]!s+$!&aJnO!&aJ7<\O2S@x!&aJ&V!$mN~!$mNR!&7$6!,@,7!#7q+M!#7q2LQ<\!#7d$yO!&aJ8@xO3S@!-~@$@z!&aJ0J!#4\5SO2S@!$6[&!tW1!&751SQ9!t}$!/3}6!tk$!&a{&!#5,/!%^;,O2Q8Pf}!&7l+!u;%!#90,<\!sL$!#7;,1ZO1!-wg1@!$7K&Q2S!-^M&OOfxQ4Bfw!#4m%U!#4m-!&bQAi2^2d!s>%^i2_2b!s2%_!%Jc$i2`1l!$Ut$`!|#%2112J12`!sL$`i2a2b!t&%a!sX%!sS8fgfEfAf5f1O5Q5W!{ihC!-t17~O2S@|!{h'J!{h~!{hT!x?$!-yR;!+w\-!{h+A!{h3@f~!$mH%!{d8|O3S@!-~E$@}OMf0O7f0i2b2HP!wj$bi2c3ms'!s3$cO:i2d3_H!#Ml$d!y>%!x4&2011000010121!%PI,!#6%$2!sLCi2e4DPOS!s4$e!sTEf3_H6!s3$f!sS'1!tO?3!tuH4!tGEg3_H5!s3$g!sSEh3_H!|E%h!sSEi3_H!|x%i!sSEj3_H!}/%j!sSEk3_H!}&%k!vKCi2l3_H!s3%l!t$Em2_H!s2$m!sR?2!sR$n4ROOM!sT$ni2o3FR!s3%!+MR$5i2p2H!#?+$pi2q2H!wY%qi2r2fc!s2$ri2s1F!s1$si2t2t!xp%ti2u2t!w[%ui2v2t!w:%vi2w2t!vq%wi2x3s4v!s3$xi2y2a!{+%yi2z2a!so%zi2{2a!so%{i2|2a!so%|i2}2a!so%}i2~2a!wA%~i302a!vx$30i312a!v7$31i322t!sJ$32i332t!sJ%3i342t!sJ%4i352ra!s2$5i362d!|s$3!tX%;i372dp!s8$7i384file!s4$!-s:$8i394rsa!uF$39i3:2t!sT%:i3;2g!s2%;i3<3sp!t?%<i3=2l!w3$3!&06$=i3>1s!s7$>i3?3m!xF%3?i3@4s0st!s4$@i3A1!wF$3Ai3B1k!s1$Bg02HX!#6%?!#7,6!#6?~!#6?0Q1TOFei3C4GZSP!u&$Co").
Qed.

(** The bytes after a cell string's NUL, to the cell's end, reach the aligned word holding the NUL (musl's strlen
    reads it whole): the cell is 16 bytes, 16-aligned. *)
Lemma cell_str_slack : forall m A (cb : list byte) (str suf : list Z) (k : nat),
  bytes_at psegs m A cb -> length cb = 16%nat -> A mod 16 = 0 -> firstn k cb = gz_bytes (str ++ 0 :: suf) ->
  exists sl, bytes_at psegs m (A + zlen str + 1) sl /\ (- (A + zlen str + 1)) mod 8 <= Z.of_nat (length sl).
Proof.
  intros m A cb str suf k H L AL E.
  assert (LS : (S (length str) <= 16)%nat).
  { pose proof (f_equal (@length byte) E) as LE. unfold gz_bytes in LE.
    rewrite length_map, length_app, length_firstn in LE. cbn [length] in LE. lia. }
  rewrite <- (firstn_skipn (S (length str)) cb) in H. apply bytes_at_app in H as [_ H].
  rewrite length_firstn in H.
  exists (skipn (S (length str)) cb). split.
  - replace (A + zlen str + 1) with (A + Z.of_nat (Nat.min (S (length str)) (length cb))) by (unfold zlen; lia).
    exact H.
  - rewrite length_skipn. unfold zlen. Z.div_mod_to_equations. lia.
Qed.

(** Case 1 from 0x16cec (sz in s3): the cell of [sz] bytes (16 on the stack), zeroed (harness patch 03), the copy
    of the input at [S], the NUL, gzputs, the cell's end; a negative result ends the call. *)
Lemma c1_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre d1 : list Z) dp'
    (sz S : Z) (ra t0 t1 t2 a0v a1 a2 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzputs_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ d1) -> frm0 fc ->
  croom k r -> (k <= 1)%nat ->
  1 <= sz <= 16 -> Z.land (sz + 15) 48 = 16 -> S = dp + zlen pre -> dp' = dp + zlen pre ->
  implM psegs
    (gbind gops (h_vla_open hops (VZero (vla_peek sz d1)))
       (fun s => gbind gops (gzputs gops gfuel r (upto_nul s))
                   (fun x => let (f, r) := x in gbind gops (h_vla_close hops) (fun _ => gret gops (f, r <? 0)))))
    s (at_join k c s0st m00 lo sp0 gp tp rsav dp' d1)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0v a1 a2 a3 a4 a5 a6 a7 (wz S)
             (wz sz) s4v (wz 26) s11v (wz (zlen d1)) (wz (Z.of_nat k)) (wz 79) (wz (bv_unsigned sp0 + -144))
             (wz 67464) t3 t4 t5 t6)
        F (wz 0x16d60) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZPUTS HW FRM ROOM HK SZ A16 HS HD.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzputs) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  rewrite unsigned_lit in ST by lia.
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -160)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen d1) by (unfold zlen; lia).
  assert (ZA : zlen (pre ++ d1) = zlen pre + zlen d1) by (unfold zlen; rewrite length_app; lia).
  pose proof DATA as SRC0. rewrite gz_bytes_app in SRC0. apply bytes_at_app in SRC0 as [_ SRC0].
  unfold gz_bytes at 1 in SRC0. rewrite length_map in SRC0. change (Z.of_nat (length pre)) with (zlen pre) in SRC0.
  rewrite <- HS in SRC0.
  assert (LD1 : Z.of_nat (length (gz_bytes d1)) = zlen d1) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  assert (SB : 0 < S /\ S + zlen d1 <= lo) by lia.
  clear DATA.
  eapply implM_evt; [| intros ms' HP; exact HP].
  carve_frame 4096%nat ST.
  do 6 step.
  rewrite (unsigned_lit (sz + 15)) by lia. rewrite A16.
  repeat match goal with |- context [bv_unsigned (Z_to_bv 64 (bv_unsigned ?x + ?k))] =>
    rewrite (unsigned_lit (bv_unsigned x + k)) by lia end.
  rewrite (unsigned_lit 16) by lia.
  replace (bv_unsigned sp0 + -160 - 4096) with (bv_unsigned sp0 + -4256) by lia.
  replace (bv_unsigned sp0 + -160 - 16) with (bv_unsigned sp0 + -176) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  (* the copy length: min(dataLen, sz - 1) *)
  set (nz := if zlen d1 <? sz then zlen d1 else sz - 1).
  assert (NZ : 0 <= nz <= zlen d1 /\ nz <= sz - 1).
  { subst nz. destruct (Z.ltb_spec (zlen d1) sz); lia. }
  set (nn := Z.to_nat nz).
  assert (NN : Z.of_nat nn = nz) by (subst nn; lia).
  (* the probe piece, the cell's [sz] bytes (zeroed by memset: harness patch 03) and the rest of the 16 *)
  set (szn := Z.to_nat sz).
  assert (SZN : (nn <= szn - 1 /\ 1 <= szn <= 16)%nat) by (subst szn; lia).
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB psegs mm A [C8 z] 4088 j [] [4072%nat; szn; (16 - szn)%nat] FR
                  ltac:(cbn [sum_nat]; lia)) as FRS
  end.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [MZ R2];
    clear FRS FRC
  end.
  cbn [cells_size csize Nat.add] in MZ, R2. nat_lits MZ. nat_lits R2.
  replace (bv_unsigned sp0 + -4256 + 4080) with (bv_unsigned sp0 + -176) in MZ, R2 by lia.
  pose proof (bytes_at_firstn _ _ _ nn SRC0) as SRC.
  assert (LSRC : length (gz_bytes (firstn nn d1)) = nn).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in NZ. lia. }
  do 5 step.
  lazymatch type of MZ with rw_cells _ _ _ [CB _ ?j0] => call (memset_z (bv_unsigned sp0 + -176) szn j0) end.
  all: try exact MZ.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try reflexivity.
  all: try (rewrite unsigned_lit by lia; subst szn; lia).
  all: try assumption.
  lazymatch goal with H : rw_cells _ _ _ [CB _ (repeat _ _)] |- _ => rename H into MZ0 end.
  lazymatch type of MZ0 with rw_cells _ ?mm ?A [CB _ ?zs] =>
    pose proof (rw_cells_split_CB psegs mm A [] szn zs [] [nn; (szn - nn)%nat] MZ0 ltac:(cbn [sum_nat]; lia))
      as MZS
  end.
  clear MZ0. cbn [app mk_CB_cells] in MZS.
  lazymatch type of MZS with rw_cells _ ?mm _ (?c0 :: ?c1 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0] [c1] MZS) as [DST Z1]; clear MZS
  end.
  cbn [cells_size csize Nat.add] in DST, Z1. nat_lits DST. nat_lits Z1.
  step. step. step. if_cases K3; zify_cond K3; [| step].
  all: do 3 step.
  all: lazymatch type of DST with rw_cells _ _ _ [CB _ ?jk] =>
         call (memcpy_z (bv_unsigned sp0 + -176) S nn (gz_bytes (firstn nn d1)) jk) end.
  all: try exact DST.
  all: try exact SRC.
  all: try exact LSRC.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try (left; unfold zlen in *; lia).
  all: try assumption.
  all: try (rewrite ?Z.mod_small in K3 by lia; rewrite NN; rewrite unsigned_lit by lia; subst nz;
            destruct (Z.ltb_spec (zlen d1) sz); lia).
  (* the cell as one byte array, then the harness's NUL at [sz - 1] *)
  all: lazymatch goal with H : rw_cells _ _ _ [CB _ (gz_bytes (firstn _ _))] |- _ => rename H into CPY end.
  (* the zeroed rest of the cell and the 16 bytes' tail, as one cell *)
  all: lazymatch type of Z1 with rw_cells _ ?mm ?A1 [?z1c] => lazymatch type of R2 with rw_cells _ _ ?A2 [?r2c] =>
         replace A2 with (A1 + Z.of_nat (cells_size [z1c])) in R2 by (cbn [cells_size csize Nat.add]; lia);
         pose proof (rw_cells_merge psegs mm A1 [] [z1c; r2c] []
                       (rw_cells_app_intro psegs mm A1 [z1c] [r2c] Z1 R2)) as REST
       end end.
  all: cbn [cells_bytes cbytes app cells_size csize Nat.add] in REST.
  all: clear Z1 R2.
  all: lazymatch type of REST with rw_cells _ _ _ [CB ?kk _] => replace kk with (16 - nn)%nat in REST by lia end.
  all: pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  all: lazymatch type of CPY with rw_cells _ ?mm ?A [?c1] => lazymatch type of REST with rw_cells _ _ _ [?c2] =>
         pose proof (u8arr_of_rw_cells psegs mm A _ _
                       (rw_cells_merge psegs mm A [] [c1; c2] [] (rw_cells_app_intro psegs mm A [c1] [c2] CPY REST))) as U
       end end.
  all: cbn [cells_bytes cbytes app] in U. all: rewrite app_nil_r in U.
  all: clear CPY REST.
  all: step.
  all: lazymatch type of U with u8arr _ ?mm ?A ?bs =>
         pose proof (u8arr_store_ok psegs mm A bs (sz + -1) _ U
                       ltac:(rewrite length_app, LSRC, LREST; lia) eq_refl) as SOK end.
  all: step.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm (Z_to_bv 64 ?E) (le1 ?v)) _) =>
         change (write_to_mem mm (Z_to_bv 64 E) (le1 v)) with (write_to_mem mm (wa E) [Z_to_bv 8 (bv_unsigned v)]);
         lazymatch type of U with u8arr _ _ ?A ?bs =>
           pose proof (u8arr_write psegs mm A bs (sz + -1) (Z_to_bv 8 (bv_unsigned v)) U
                         ltac:(rewrite length_app, LSRC, LREST; lia)) as U'
         end
       end.
  all: clear U.
  all: store_done.
  all: do 3 step.
  all: apply evt_done.
  (* the model learns the cell, then gzputs(file, cell) *)
  all: lazymatch goal with U' : u8arr _ ?mm ?A (upd (gz_bytes (firstn _ _) ++ ?jr) _ ?x) |- _ =>
         replace x with (Z_to_bv 8 0) in U' by (f_equal; apply unsigned_lit; lia);
         replace (Z.to_nat (sz + -1)) with (Z.to_nat (sz - 1)) in U' by lia;
         destruct (cell_vla_bytes d1 sz nn jr ltac:(lia) ltac:(rewrite NN; reflexivity) LREST) as [VB1 VB2];
         destruct U' as [UB UW];
         pose proof (bytes_at_firstn_b _ _ _ (Z.to_nat sz) UB) as UB2;
         rewrite VB1 in UB2;
         set (J := map bv_unsigned (firstn (Z.to_nat (sz - 1) - nn) jr)) in *
       end.
  all: assert (D1R : Forall (fun x => 0 <= x < 256) (firstn nn d1))
         by (apply Forall_app in DRNG as [_ D1]; rewrite <- (firstn_skipn nn d1) in D1;
             apply Forall_app in D1 as [F1 _]; exact F1).
  all: eapply (VLA_OPEN _ _ _ _ _ _ (bv_unsigned sp0 + -176));
         [ exact UB2
         | split; [cbv beta iota; subst J; rewrite zero_junk by (subst szn; lia); apply vla_bytes_zeros|];
           rewrite VB2;
           apply Forall_app; split;
           [ exact D1R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]
         | ].
  all: cbv beta.
  all: set (bs := vla_bytes (vla_peek sz d1) J) in *.
  all: assert (BV : exists suf, bs = upto_nul bs ++ 0 :: suf)
         by (apply upto_nul_prefix; rewrite VB2; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
  all: destruct BV as [suf BV].
  all: assert (BSR : Forall (fun c => 0 <= c < 256) bs)
         by (rewrite VB2; apply Forall_app; split;
             [ exact D1R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]).
  all: lazymatch type of UB2 with bytes_at _ ?mm ?A _ =>
         assert (CSTR : bytes_at psegs mm A (gz_bytes (upto_nul bs ++ [0])));
         [ rewrite BV in UB2; change (upto_nul bs ++ 0 :: suf) with (upto_nul bs ++ [0] ++ suf) in UB2;
           rewrite app_assoc, gz_bytes_app in UB2; apply bytes_at_app in UB2 as [UB3 _]; exact UB3 | ]
       end.
  all: assert (LBS : (length bs <= 16)%nat) by (rewrite VB2, !length_app, length_firstn; cbn [length]; subst J;
                                                rewrite length_map, length_firstn; lia).
  all: assert (LUB : 0 <= zlen (upto_nul bs) <= 16) by (unfold zlen; pose proof (upto_nul_length bs); lia).
  (* the string's slack to the aligned word, in the cell *)
  all: pose proof (cell_str_slack _ _ _ (upto_nul bs) suf (Z.to_nat sz) UB
                     ltac:(rewrite upd_length, length_app, LSRC, LREST; lia) ltac:(Z.div_mod_to_equations; lia)
                     (eq_trans VB1 (f_equal gz_bytes BV))) as SLK.
  (* the handle is untouched by the cell's writes *)
  all: lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mc _) =>
         pose proof (gzf_local c s m mc file r sp0 tp lo ZRDK ZRIK ENV GZF API MU WM ltac:(lia)) as GZF1 end.
  all: assert (ROOMS : gz_room r (zlen (upto_nul bs))).
  all: [> eapply gz_room_mono; [| exact (proj1 ROOM)];
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac
       | eapply gz_room_mono; [| exact (proj1 ROOM)];
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac ].
  all: eapply igb; [eapply (GZPUTS r file (bv_unsigned sp0 + -176) (upto_nul bs) ltac:(lia) ROOMS API) | ].
  all: try solve [eapply L_push; [exact ENV | rewrite !unsigned_lit by lia; lia
                  | rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -160)]);
                    [intros ? [Hx _]; split; [exact Hx | exact I] | assumption]
                  | assumption | assumption]].
  all: try solve [split; [split; [exact GZF1 | reflexivity] |];
                  split; [split; [exact CSTR | apply upto_nul_range; exact BSR] |];
                  split; [reflexivity |];
                  split; [rewrite unsigned_lit by lia; lia | split; [exact (env_wr_okf _ _ _ _ _ _ _ _ ENV) |]];
                  split; [exact SLK | split; lia]].
  all: try solve [rewrite unsigned_lit by lia; lia].
  all: try solve [rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia].
  all: try solve [assumption].
  (* gzputs's return: the handle after it, the cell intact, the frame and env since the case's start *)
  all: intros [r' rr] s' ms' POST.
  all: destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F'
                         & fc' & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  all: subst ms'. all: cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  all: pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF1 RES' STEP') as GZF'. all: cbn [fst] in GZF'.
  all: destruct RES' as [A0 _]. all: subst a0'.
  all: pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  all: pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP'
                     ltac:(split; [lia | assert (2 ^ 32 = 4294967296) by reflexivity; lia]) ROOM) as HR'.
  all: pose proof (gzw_sign rr RNG') as SG.
  all: pose proof (rw_cells_of_u8arr psegs _ _ _ (conj UB UW)) as CELL.
  all: rewrite upd_length, length_app, LSRC, LREST in CELL.
  all: replace (nn + (16 - nn))%nat with 16%nat in CELL by lia.
  all: apply (frame_carry0 _ _ _ _ _ _ _ _ FRAME') in CELL; [| rewrite unsigned_lit by lia; lia].
  all: lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
         pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -160)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU) WM ltac:(do 3 eexists; split; [eassumption| lia]))
           as FA end.
  all: pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -160)) _ _ _ FRAME'
                     ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))) as FRAMEC.
  all: assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo).
  all: [> eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize Nat.add] in K1; nat_lits K1;
          replace (bv_unsigned sp0 + -176 + 16) with (bv_unsigned sp0 + -160) in K1 by lia; exact K1 | idtac
       | eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize Nat.add] in K1; nat_lits K1;
          replace (bv_unsigned sp0 + -176 + 16) with (bv_unsigned sp0 + -160) in K1 by lia; exact K1 | idtac ].
  (* the cell's end, then the join or (r < 0) the exit *)
  all: replace (ret_pc (wz 93636)) with (wz 93636) by (apply bv_eq; vm_compute; reflexivity).
  all: cbv beta iota. all: apply VLA_CLOSE. all: cbv beta. all: rewrite GRET. all: apply implM_ret.
  all: subst S dp'.
  all: step. all: step. all: if_cases K; zify_cond K; cbn [snd] in K.
  all: first
         [ replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; apply (proj2 SG); exact K);
           step; apply evt_done;
           eapply join_stop; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                             | exact HR']
         | replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; apply (proj1 SG); exact K);
           do 3 step; apply evt_done;
           eapply join_gen; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                            | exact HR'] ].
Qed.

(** Case 1, gzputs(file, input): a 16-byte cell with a copied prefix of the input and a NUL at [sz - 1]. *)
Lemma case1 :
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzputs_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 1.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase ()) [] "#-2;p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g02YLg001SS10p,3ptrp,2DSp,4addrp,3zrdp,7dblocksO6g02ZoQ!sR-I!sR0ip,7i!sR-\R!sR$2St!t'0!s\$2Clp,4gopsp,5gfuelg002jp,8stack_of!tT2!t-%5d_tinp,6d_toutp,5i!s7&i!s7&!t|'!tZ,p,3envp,5framep,5wr_okOFg004HS11!t[&2Stg004gS12g005JS13g005hS14Q!s%1g006MS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g0072S1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag007TS1BQ1<!s%%g0082S1CQ1<O1Q1=g008R!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Mg009jQ!ut$:VS1E!uk$!uc&FO1S1GQ1<O2!uG'!ug$HO1S1Ig00;;S1JfRg00;US1Kg00<4S1LO1O2g00<SS1MQ1Bg00<mS1NfEg00=MS1O!t3$E!s+'!t<&PO1S1Q!s2%RO2Q1O!sA%3g00=kS1S!ys@!yT%8GZ_STACK!y_u6clientfSfRfQfNfMfKfJfPfOfIfHfGg00?IS1TQ1BfFfEO3S1UOOg00?if3O1g00A<!u23fVfKO5f2Q!uR~!uRPVfUfTfQfP!uV$SfRfLfKfJQ!uM%IfHO3!uJ$BYS1V!sk%fWfVfUg00C4S1Wg00CTS1X!u@%Q1BO2O1S1YfQfOfRO7Q1V!tD'!s_$TfUfSfQQ1WQ1X!{2%!sX%Z!sR&!t1&TfSg00D4S1[!vC5!uV5fMO6g00EPS1\Q1;g00F6S1]g00FSS1^Q1;fQO2S1_g00G=S1`!~R2Q!{a%aO1S1bO1!s$%S1cO2O2S1d!uB+g00G[S1e!#5P<!#5+ifTfSfLfMOB!tD%I5S1f!ye4MO4!sE%JSS1g!sE=L0S1hfSfQfNO3!s9%MNS1iQ10fSfKg00NfS1j!xe&JfIO3S1kO1!sf'P?S1l!#4$&!s7$`S1mg00Q<S1nf0O2S1og00QZS1pf0Q!~O&4Q1:!vg%qO1S1r!vl%si201xpB0120S1tQ1k!tb$!zS,WfTQ1d!te$R6S1u!tD$kO2S1vO5Q1VQ1pQ1nfKO2!s3$mQ1]fKQ1vO2fR!s:&pQ1vg00SLS1w!t\'!#3|%x!s6$E!s%-5!x]'yO1S1zO1S1{O2S1|!t/-Q1]fR!}I-!#4]%4!s%=q!s|'}!yf'!s5%~O1S20O2Q1_!t-&M!uW$NQ1_!sz$8O1S21O2Q1nO3!tL$_Q1wQ!u/3FO1S22O1S23!t%$2S24O2!s$?g00SiS25!#:%%0!}8$Dg00UAS26O2S27g00UaS28g00W?S29!sQ$O1!{M6!#=r$4h!#=y,fNg00XSS2:g00Y0S2;!#:E&g00ZLS2<!#81&fJO2S2=O3O9fUg00[nS2>!#5h~!#5hLYfXfWfV!#8D%PfOg00]MS2?Q1]fLQ!zL&!|6$KfJO3S2@O2S2AO2!sB%g00]jS2BQ!ut,Q2=O3S2CO2O2Q2COMg00^GS2Dg00_\S2EfIQ1\Q1;!y~$^Q1;fRO2S2FQ!#4/$!tV$HfGfFfR!sO%fMO2fEfDfCfBfAf@f?f>!si+fL!#<8'2O2!sW&LO2f=!sI'!t+$G!s4&!u1%!s?%u!~]$O2S2H!s;'g00a1S2IfYO1!sO,!|P26O1S2JO1S2K!{O&2S2L!uK,2FQ!#6q1!sT%M!{}+2N!t{,!|h1E!s21!s%+9!|e/!s$02S2Of<f;f:f9OOf8!u?,Q!v8+!sL$Pf7g00bkS2QQ1<O1S2RfTg00cMS2SQ10O1O7O7f0!#:4%!y1$Q1YfSfQfT!#:z0ZfYfWfXfVfTQ!#:j0ZfWfVQ!#:eIPO6!xy3TO2S2T!xy&S2UfRfU!t-$Q!#9}~!#9}&WfVfOfPOB!t?$!#9x4PO4!s@$g!s@<hfVfTfQO3!s4$iQ10fVfNQ!#9d'MfLO3S2V!#9d%Q!#9_%tQ2V!#8f1ZfWQ2UfN!};&2VO2S2W!#8a-N!#8a-NQ2WO2fU!#8a'2WQ!#7z3U!#7z020O2Q2T!#7?12TQ!#77/2TQ!#6jB!y2/[fZfX!y6$U!y22[!yh%!y2IQ!y25UO2S2X!y2+YfSfV!y2~!y22XfWfPfQ!y2<Q!y2<!s@'hfWfUfR!y2/WfO!y2,NfMO3S2Z!y25Z!y22[fXQ2YfO!y2'ZO2S2[!y2/O!y2/OQ2[O2fV!y2,[!y25V!y27X!y23X!y22X!y2BQ!#<o,27Q28Q!#<URRQ2:!#9U/!#<F+NO2S2\O3O9fYQ!#<A~!#<AN]f\!{j$W!#K5%SQ!#<<$P!#<</OfNO3O2S2]O!#<9%Q!#<41\O3S2^!vb%^OMQ2DQ2EfM!{{3!~u$_!#<&&UfT!#LB$fV!#;Q%QO2!#O$$fF!#<2&!#<&+P!#<&5PO2fAQ!#;w+]O!#;w0!#:Y-2If]O1O2Q!#;E/_Q!#:~%2O!#=C$f=OOf<Q2Pf;Q2RfXQ!#9f1!#3@%]f\fZf[fYfW!#3@1^f[fZ!#3@JT!#3@4XO2S2`!#3@'afVfY!#3@~!#3@0[fZfSfT!#3@;T!#3@;!s@'hfZfXfU!#3@-ZfR!#3@+QfPO3S2b!#3@4b!#3@1^f[Q2afR!z2'bO2S2c!#3@-R!#3@-RQ2cO2fY!#3@+c!#3@4Y!#3@6`!#3@2`!#3@1`!#3@B!xl+_f\f[!xlKU!xl5YO2S2d!xl+efWfZ!xl~!xl2\f[fTfU!xl<U!xl<!s@'h!{z$V!xl/[fS!xl,RfQO3S2f!xl5f!xl2_f\Q2efS!xl'fO2S2g!xl/S!xl/SQ2gO2fZ!xl,g!xl5Z!xl7d!xl3d!xl2d!xl@!#9+dV!#9+<RO2S2hO3O9f]!#9+~!#9+Oaf`f_!#5>$!#HH%!#9+$T!#9+/SfR!#9+$i!#9+:hO3S2j!vb%j!#9+'Q!{y3ZO2S2k!#9+&YfXfPfOfNfZ!#8S%UO2fM!#9@%!#94%!#9++T!#9+5TO2fE!#9+,i!#9+1RO!#9+/a!#9+4k!#9+,!#OQ%OOf@Q2Pf?Q2Rf\Q!#Kl6af^f]!~zKW!~z5[O2!u|,\!~t~!~t2_f^fWfX!~t<X!~t<!s@'hf^f\fY!~t/^fV!~t,UfTO3S2l!~t5l!~t2bf_!v53\O2S2m!v8'V!z&'lO2S2n!#36-V!#36-VQ2nO2f]!#36+n!#364]!#366m!#362m!#361m!#36@!w|~!w|/`f_fXfY!w|<Y!w|<!s@'hf_f]fZ!w|/_fW!w|,VfUO3S2o!w|5o!w|2cf`!w|3]O2S2p!w|'W!w|'oO2S2q!w|/W!w|/WQ2qO2f^!w|,q!w|5^!w|7p!w|3p!w|2p!w|>!#82dZ!#82<VO2S2rO3O9fa!#82~!#82Oefdfcfb!~Z$]f\f[!#82%X!#82/WfV!#82$s!#82:rO3S2t!vb%t!#82'U!x|3^O2S2u!x|']f\fTfSfRf^!#7Y%Y!#_R%OfN!#8:&!#82+X!#825XO2fI!#82,s!#821VO!#82/e!#824u!#82,!#KY%OOfDQ2PfCQ2Rf`!#820!~2~!~2,bfafZf[!~2<\!~2<!s@'hfbf`f]!~2/bfZ!~2,YfXO3S2v!~25v!~22ffc!x43`O2S2w!x4'Z!y$'vO2S2x!~2/Z!~2/ZQ2xO2fa!~2,x!~25a!~27w!~23w!~22w!~2?!va9]!va<!s@'hfcfaf^!va/cf[!va,ZfYO3S2y!va5y!va2gfd!va3aO2S2z!va'[!va'yO2S2{!va/[!va/[Q2{O2fb!va,{!va5b!va7z!va3z!va2z!va<!#5kd^!#5k<ZO2S2|O3O9fe!#5k~!#5kOifhfgfffc!}?$`f_!#5k%\!#5k/[fZ!#5k$}!#5k:|O3S2~!vb%~!#5k'Y!xz3bO2S30!xz'af`!#og%b!#5:%]!#Y;%!#ow'fN!#5k+\!#5k5\O2fM!#5k,}!#5k1ZO!#5k/i!#5k330!#5k,!#H@%OOfHQ2PfGQ2Rfd!#5k2!|o5_!|o<`!|o+ffdfa!|o/ff^!|o,]f\O3S31!|o431!|o2jfg!vs3dO2S3!#Gn'^!wg&31O2S33!|o/^!|o/^Q33O2fe!|o+33!|o5e!|o632!|o232!|o132!|o=!vE9a!vE+gfefb!vE/gf_!vE,^f]O3S34!vE54!vE2kfh!vE3eO2S35!vE'_!vE'4O2S36!vE/_!vE/_Q36O2ff!vE,6!vE5f!vE75!vE35!vE25!vE:!#44db!#44<^O2S37O3O9fi!#44~!#44Omflfkfjfgff!#C,$!#44%`!#44/_f^O3O2S38!#44937O3S39!vb$39!#44']!xx3fO2S3:!xx'efd!#gZ%f!#3[%a!#TC%!#gj'!#{Q&!tb&!#443`O2fQ!#44+!to%!#44,^O!#44/m!#444:!#44,!#DB%OOfLQ2PfKQ2Rfh!#442!|S5c!|S+jfhfe!|S/jfb!|S,af`O3S3;!|S5;!|S2nfk!vY3hO2S3<!vY'b!|S';O2S3=!|S/b!|S/bQ3=O2fi!|S,=!|S5i!|S7<!|S3<!|S2<!|S;!v%%kfiff!v%/kfc!v%,bfaO3S3>!v%5>!v%2ofl!v%3iO2S3?!v%'c!v%'>O2S3@!v%/c!v%/cQ3@O2fj!v%,@!v%5j!v%7?!v%3?!v%2?!v%8!#3Tdf!#3T<bO2S3AO3O9fm!#3T~!#3TOqfpfofnfkfj!#@n$!#3T%d!#3T/cfb!#3T$B!#3T:AO3S3!$/o$3C!#3T'a!xv3jO2S3D!xv'ifh!#b&%j!~{&e!#Oe%!#b:'!#r{&!tb&!#3T3dO2fU!#3T,B!#3T1bO!#3T/q!#3T4D!#3T,!#B'%OOfPQ2PfOQ2Rfl!#3T2hfmfkfh!|7/nff!|7,efdO3S3E!|75E!|72rfo!v?3lO2S3!$2~'f!|7'EO2S3G!|7/f!|7/fQ3GO2fm!|7,G!|75m!|77F!|73F!|72F!|79!uq+ofg!uq,ffeO3S3H!uq5H!uq2sfp!uq3mO2S3I!uq'g!uq'HO2S3J!uq/g!uq/gQ3JO2fn!uq,J!uq5n!uq7I!uq3I!uq2I!uq6!#3$dj!#3$<fO2S3KO3O9fq!#3$~!#3$Ouftfsfrfofn!#?b$!#3$%h!#3$/gff!#3$$L!#3$:KO3S3M!vb$3M!#3$'e!xt3nO2S3N!xt'mfl!#\x%n!~O&i!#Lz%!#]0'!#lw&!tb&!#3$3hO2fY!#3$,L!#3$1fO!#3$/u!#3$4N!#3$,!#@w%OOfTQ2PfSQ2Rfp!#3$2!|#$qfi!|#,hfgO3!{|4!sB%ifhO3S3O!|02vfs!v:3pO2S3P!v:'j!|0'OO2S3Q!|0/j!|0/jQ3QO2fq!|0,Q!|05q!|07P!|03P!|02P!|07!uX5jfiO3S3R!uX2wft!uX3qO2S3S!uX'k!uX'RO2S3T!uX/k!uX/kQ3TO2fr!uX,T!uX5r!uX7S!uX3S!uX2S!uX4!~`en!~`=jO2S3U!~`$u!~`~!~`Qyfxfwfv!~d$qfpfo!~`&l!~`0kfj!~`%V!~`;UO3S3W!vb$3W!~`+i!xr3rO2S3!$;B&!t?$!#Ym$r!~/&m!#KN%!#Y}'!#gM&!tb&!~`4lO2f]!~`-V!~`2jO!~`0y!~`5X!~`-!#@'%OOfXQ2PfWQ2Rft!~`3!{f1lfkO3!{c2zfw!uo3tO2S3Y!uo'n!v|0mfl!v|%Z!{l/n!{l/nQ3ZO2fu!{l,Z!{l5u!{l7Y!{l3Y!{l2Y!{l5!uB/{fx!uB3uO2S3[!uB'o!uB0nfm!uB%\!uB/o!uB/oQ3\O2fv!uB,\!uB5v!uB7[!uB3[!uB2[!uB2!~-er!~-=nO2S3]!~-$y!~-~!~-Q}f|f{fz!~2$uftfs!~-&p!wl0ofn!wl%^!~-;]O3S3_!vb$3_!~-+m!xy3vO2S3!$:0&!t?$!#Wg$v!}U&q!#J$%!#Ww'!#ch&!tb&!~-4pO2fa!~--^!~-2nO!~-0}!~-5`!~--!#?1%OOf\Q2Pf[Q2Rfx!$'G2!vY,z!uU3wO!#b,'q!v_0pfoO3O2!{J/r!{J/r!sT0qfp!w5%aO2fy!{^,a!{^5y!{^6!tZ%xO2S3b!{h3b!{h2b!{h3!tn+s!tn/s!tn0rfq!tn%cO2fz!tn,!$;k5z!tn<yO2S3!$6/23!$6/13!$6/0!}Vev!}V=rO2S3e!}V$}!}V~!}VPp+01Bp+01Ap+01@f~!}c$yfxfw!}_&t!w`0sfr!w`%fO!}_:eO3S3g!}_%g!}_+q!{03zO2S3h!{3'yfx!#Ur%!{Y&fu!#H_%!#V&'!#a;&!tb&!}_4tO2fe!}_-fO!}_1r!}_0!un$!}b5h!}b-!#>3%OOf`Q2Pf_Q2Rf|!#<j2!{0$u!{0/v!vN0uft!vN%iO2f}!{0,i!{05}!{0<|O2S3j!{03j!{02j!{01!t_+w!t_0vfu!t_%kO2f~!t_,k!t_5~!t_<}O2S3l!t_3l!t_2l!t_-!|gez!|g=vO2S3mO3O9!xE$!|j~!|jTFp+01Ep+01Dp+01C!|t'}f|f{!|p&x!wg0wfv!wg%n!|p;mO3S3o!|p%o!|p+u!|p3~O2S3!$4d'}f|!#Sb%~!|?&y!#Fo%!#Sr'!#^W&!tb&!|p4xO2fi!|p-n!|p2v!|p4F!|p5p!|p-!#<u%OOfdQ2PfcQ2Rp+01A!|s3!{,$y!vD0xfwO3O2O2!sW$!{,+!sI/yfxO3O2!{>4!#5I$!{A:!su&S3q!{D3q!{D2q!{D/!tL5zfy!tL<C!tL?BO2S3r!tL3r!tL2r!tL+!|he~!|h=zO2S3s!|h'F!|h~!|hTJp+01!y|$Hp+01G!|r1!#:r,!|t&|!we0{fz!|t%t!|t;sO3S3u!|t%u!|t+y!|t2!t?$O2S3v!|w&!tK,!#R#$!sG$!|O&}!#Ei%!#R:'!#\W&!tn&!}$4|O2fm!}$-t!}$2z!}$4J!}$5v!}$-!#<>%OOfhQ2Pfg!}$&E!#:u5!vK-|f{!{2<F!{2?EO2S3!$5P23!$5P13!$5P+g00dl!{4a!wF$!{7=}O2S3xO3O9S3yp+01I!{:~!{:TMp+01Lp+01Kp!{I'!{?$!#9=2!{:%p!{E$!wp/~f}!{=%z!{=;xO3S3{!{=%{OMS3|!#3G1!v5'3|O6!{[&|!{[6FO2S3}!{[-!tl%!#Dm$!sG$!s[%p!#6O$!#Zt%!{d+!sx+!u:&!{a3!s=$O2fp!{d-z!{d2}!{d4M!{d5}!{d-!#;0%OO!#|,+O!$xc3!$xo1!$y2&22O1S3~O1S40!$xt+S4!$y,1S42O2S43fj!|i&H!|i,!wK%!%6t~!%6tNp!z-5!#6G+!z%,!#6e+!#6V,!z+%!wj$f0O3OO!#hU$!sV+B!#h['!sU$f1!#h^&!#]A/!sP$f2!#]D$m!xz&D!{6/!tE$f3!#>$+KO2!#4K1!sZ$f4!#4N'g00fHS44!{4$5!#3RdH!#3R<5O2S45!#;c&O!#3O~!#3ORSp+01!z>$Qp+01Pp!#3c9I!#3O+F!vt3Ef5O3O2S46!#3R945O3S47!|l$47OM!#36&p!#;9+!#39/LO2S48!#39%S49!tY1!#=H,!sS$!~f,GO2S4:!#G[&!#QU'!#3H-F!#3H-S4;!sc,FO2S4<fv!#3N+!uF%!#3N,5!#3N3SO1O2S4=!#3Q/48!#3Q%S4>Q2O!#4z&OOfqQ43fp!~O&N!#<:,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5f}!#38~!#38R!#:;;!#BY+!#Br+!#Bc-!#:>%Q1W!yS$!#3;0!sY$A!#3;/@!sP-!#3A8A!sH-!#3G,C!{-3B!sN-!#3M%J!#3M7C!sO/!#3S&g\S4?!#3S3g00i<S4@!#3XC!#3>+7g02^4S4A!sZ/4hopsg02_VS4Bg02a8S4C!{2$7O1S4D!t`+2O1O3S4E!}3,!tJGXQ1DQ1BO2S4F!tP%bWS4G!#5^E!#5W,g02d0S4Hf0O1O8Q4F!s~+!sn'Q27O2f0!tbGg01V<S4I!t\%eO!v'4O2Q4Ig00kl!uVE!wN$mAS4JQ1DQ26f2g02M4f1Q1nO2O4O7pB0000O9i262x0i271fi281rn2001126000120127128!%D:%4KO9i291s!s6$9!#8'$N!#8'~!#8'R!#7~1Op!#7~5!x$$!#8'+E!#;y3!{R/S4LO2S4M!sK'!z2'S4NO2!s5+MO6!#8'%B!#8'5KO2S4O!#8''P!tY1!#b<&!sP$Q4<!#7q0!#kd&!t{,!#7s-Q!#7s+EO2S4Rfu!#7s,!u0$S!s4'NO2S4T!#7r/R!u@%U!#7r0O!#7r'VQ2O!#El&OOS4WfpQ43fo!#7u%M!#7u&g00nAS4XQ1H!tn$E!%>S64!s%:!#D}3!s%3PO1S4Y!#Dp$Z!#Dy&[!#E--\!#E?0!s$5S4]g00ndS4^Q1HQ4]O2O3S4_g00oWg010CQ4XQ1GQ1OQ23O1S4`Q4^!s7&!t,$2O3!sI'n!sA-[O1S4a!sD+3Q1QO1S4bQ4aQ4^Q!s/$!t:%cO4S4!$;@$6O1S4eQ2Dg0115S4fQ1<Q!s+@g011b!%A8$4gg012OS4hQ1<fqO2Q4gO4Q!s5%xO2S4i!s8/~O2S4j!sr'g!s<%Q4T!s^&S4k!sQ'!zT$O2S4l!tN1!sZ+R!t:1|O2S4m!sL32O!t$+nO4!t&/BO2S4o!uX7!sb&fv!sa+p!tB'<O2S4q!t34L!sP+r!t1/AO2S4s!u592G!sZ+t!t>&zO2S4u!tT3s!sN+vO4!u9$2R!wd=!s\'w!s\+w!t^,!~W$x!vg4U!sR&!u1/IO2S4y!t&9u!t&+z!s8&{O2S4{!sN3t!sN+|!t',Q4PO2!u0>Q4Q!xF1}O2S4}!sL4V!u'6@O2S4~!s}:S!s}1yO2S50!u%3r!u%'51!w3%O4fpQ26!{Z%31S52Q1;Q!#4f'1nO2S53O3S54!s9'O!#3P<!s+'!#QN$S5!%Jw$1S56!~~257O2S58!sy4!#4T,4!sN$9O1S5:O1S5;!sc,<O2S5=n010!s#$20000S5>!#6#4O7g013^S5?Q1=Q1IO1S5@!v%$IQ4_O2S5AO2Q1MQ5@g0148S5BQ10Q43O2Q5AO3dS5CQ5?Q26g00maS5DO2S5EQ1M!s9$15:S5FQ4_O1Q5D!sU$GQ!t:&Xg016:S5H!#A'$5!tJ$JQ4hQ5IQ4JQ!s?$Q4dQ4eO4O2S5K!tX&Jg016fS5L!s~&K!s~$Mg017WS5N!wp%94S5Og01:<S5PQ2D!|?=!s+$51Q50!y4&~Q!#42$x!y^4q!sH&}Q!#3R2CO2S5Q!sW1!}-&Q4:O2Q!~v%!#3t'tQ4{Q!{|%!~-E!#6>$S5R!t>,LO2S5S!{I4=!{z-!#64'pQ4mQ4z!}8/9!}8B;!|9+!#7P4>!t2-!#519!#No,!#QY,!#IQ0!t0+uQ!#5-&O4fqf0!#N[72i2:1ypB012:!}D%Q!}?'g01;CS5TO3g01;hS5U!s>$3g01<MS5VQ4b!s7$cO!}\$WQ!sG'!#?n&eO2S5XO3S5Y!|@-101Q5>g01=8S5ZQ54Q42Q57Q5<Q4eQ4bQ4c!{0$BQ!}a%[!s4'!}2$\O9O4Q54Q26!|,%f0O2S5]!|#%Q54f0O3S5^!s3$^Q!#XQ6!#KwPQ!#K5Q4F!s[$!#J}PLQ!#Jx+KO9!#HC-R!#HC~!#HCRVp+01Up+01Tp!#YW&!#HM+Np!#YW'!#HC+I!zm3H!zm,S5_O2S5`O2S5a!#F6$5b!#H9-S5c!#3iD4z!}>$gO4Q5QQ4kO4S5d!~0,!s|$e!|^>p!#='%5fO2S5g!|L&s!#493FO2S5h!~=:u!#3Q%i!t$3JO2S5j!#4W'!ss'EO2S5k!sg't!~n$wO4O4S5l!#4gD{!t<&m!sw,OO2S5n!#378!#Iz$VO1O2S5o!#=u5MO2S5p!t53!#7_%S5qQ4~Q5R!#5?,!#Li4!tN$r!#Li&5s!#5_@!#LX-I!#LX+S5tO2S5!#A=&!#7~,!s_3Q5r!#L'&5v!uH6DO2S5w!tK?!z5%x!t9+}Q4p!#6'$S5yO4S5zft!#5h$f1Q58Q!#>54{fs!#6P%Q!#^,0;1KpB112;f1!#4F'g01>YS5|O3g01?9S5}!#<>$?WS5~Q5Tg01A5S60Q13Q4YO1S61Q4XQ61Q4DQ4^!s/%O2O3S62O2S63O2!uB$MQ1<f0!#6q&DO2S64O3i2<1bpB012<S65Q!t;$!w{-nQ63O2O2Q65Q5?Q1<Q64!#aF+!xD&Q53O2S66!sR&g01A]S67!sd+6g01CBS68g01CjS69Q5TQ5VQ61Q1;Q62O3O3S6:g01DVS6;Q5TQ61!s>%6!u-%Q6:Q64Q1<eO3Q!#\O$5cQ!w?$58!v{5Q!#Q-8E!#DD0!s2+!%rK,S6<!#D50O1S6=Q!#P2$6=!vu%>g01F6S6?Q69!#P3,KO1S6@!#Op+!sq$!#P36r!s<$62O4S6AQ4e!#4h85dQ!#4<:!wJ$!#4+15hQ!~o'5yO4!$T-+!#F76!#Fk36BO2S6C!zf7S6DQ5?Q!#Ek'6>O2S6E!#Ek&Q!#Ef$58O2Q6EO3dQ!#ES&Q5FQ6>!#EN&!sj$!#E33!uv$O4O2S6F!#E3&Q5L!s^%6FO3dg01FbS6G!zV$<Q5OQ!#D|F4p!}^$gO4Q5w!#D|$!#5J+!vk0f0O2S6H!#4o$6IQ4o!#7v3GO2S6J!wc1m!#7e2K!#B/$r!wQ%!sR&t!#5f+!#7RD!#:9$S6K!tH,PO2S6L!xm3!#7R-W!#xU%!#5,%!yH+5iQ4sQ5q!#71?!t,$M!#71%!#7-LJ!#7-,6N!#Dw+!#HM+!#7'36M!#7'%!ty-k!t8@!#>J0I!#F99!#;S&O4O4fuQ6Cft!{$&R!#F:0=1tpB012=!#3Q$f0O5g01H?S6O!#3T%6Dg02g2S6Pp!#@O9!#b$6!#@Y,p!#s215_!u''Q5bQ4DQ5!$:B;!#li,!#qo-Q5x!#~H-p+01Yp+01Xp+01Wf8fofnfrg01MXS6QQ!tG%VQ1KQ!&7E$Q1m!#=i+!w{/Rg01JCS6SQ11!w-$JQ2IQ1mg01N?S6!ui$V!sa-!#H#$!#>\,!t2'!s{'!sH&!t1-UO<frO4S6VQ!t=$NaS6W!u-$O1Q1mQ1n!{$/S6Xg01OFS6!uW$J!%{6$6Z!sP%p!#nC&!s]$!sA%[!s4'!wH$L!s<$O2!&<i$!&<o%6\g01P7Q1xQ1{O2S6]!$Dp$Q1xO2S6^!sh'{!#oF%!%OM$!sc'_!s/'`!sN'!s\$ag01P_S6bg01Q;!t&%f1O3!#jZ$i2>2Ha!z$$>S6cQ6aQ6b!sf'|!tn-!sF$df1Q5?g01Q_g01RE!t4'O2Q6^eO1S6eQ6_Q1Wg01RfS6fO1Q1CQ6fO1g01`:S6g!yv$g01T0S6h!s3'`XS6ig01U2S6j!s;'U]S6kQ4IQ4Ig01V\S6lg01TNS6mQ!sL&Q!sG'Q!sB$W<S6nQ1Bg01XmS6o!xP2pg01a<S6qQ!sA%!#?:$rO4g01ZZS6sO7Q!t&9Q!s}$Q6rQ!sc+21O2O4Q6sO7O7g01[:!s_,lO2S6tg01[\f0f2!#O5$Q5|!#9#$26g01\Nf0f2O2Q5|!#9&$]:!t|$nf1O3O4S6ui2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$A!$6w&!{E&4D!z=%4D!tx%2f0i2B7__arith!sY$Bi2C6__sat9!s6$Ci2D!s6%8!s6$D!s<'E7!s<$10!s7$Ei2F4cstr!s4$Fi2G3HK!sA%G!}-'1O2!#R:&aO2g01IXS6v!$82%!#MW,2I!~Z+1S6wO2S6x!s;$!~l$S6yQ6xO3!s^,5t!#^|$6zQ5tO3Q6S!vS$B!sH%O1Q1Bf0!#rG$!s9-!y$%Jh!s9%f1f0O3S6{O1!#Us$!#rw%6|Q6yQ6zg01KFS6}!t$'!s%-2?!t/0!s18!sJ$!up$?!tF%KlS6~!tT+LOS70Q2?!tT$2O4O2i2H1m!sc$Hi2I1n!s1$IQ6xQ5tQ!tU81]!tUE!sJ$!tU+Q!tP'Q70Q1]!tK,!tF%!tA%S71p!#r/&I!s^%!s1$O2Q6w!yo'g01M3S72!#7-&!v6%!x8%!tW9!#73+f0O1!tA&0S73!#7936UO<OBS74!xq'Q1nQ!t9N73Q1LQ1n!#8&&nO2S75O<OB!vl&74O<Q6VQ6RQ!#8%+6XQ6ZQ6\Q6]Q6`Q6cQ6dQ!#4v%BQ1WQ!#4t1SRS76!y^$O2S77Q!#4t%!#3@?g01Z7S78!s1%WgS79!#4U%JS7!~W%5O2S7;Q6pO3S7<!#3k%!u9%=O3g01YPS7>Q7<!#3{%Q6tQ6u!~{%!~o%!~f%i2J4__x!{B%J!sk$!}+,!&A+%!#5f$7?!t-$Q7?O3pB112Jf0p+01PO1!~~%!~^%!~j/!~_%!~W%!~P%O4!~47g01]YS7@Q1BQ5_O2!t>%AQ2IQ!s;%!$%--2Q7AO3e!sn&5bQ5aO3eObO4OBi2K3sf!t@%K!uI$;!#Q-'Q5D!v7$bJS7B!#^N~!#^NnK!#^N<Q!#^N~!#^NR!#Dx6!#Dn7!xg,H!#G&2G!$#k/7CO2Q!$#X4!#M/C|!#[[&Q4o!#M/%p!#HW=!tX$!#H?,~!#P~'!#I505qQ5g!#Lm%!#YD't!#X{-!#Lm85i!#RD,!#LO6U!#LO1!#k9&5R!#It+!#LO;NO2S7D!#LOSH!~5,!uq-s!sY;Q7D!#LL4Q!t5?7C!s~-!#m1&O4O4fsQ5=fr!#L2%P!#[t-g01^9S7E!#A2$Q26Q26p-0f0Q6bg01biS7Fn0112<!#\g&i2L1e!{y$Lg01cFQ5Df0O6Q7FQ7BQ7Ff0O2i2M1H!~n$M!#9B%;!sk&1!#kI$f0!#4n%;i2N2b!#@$$NO!#3$8!$C{XG!$C{;!$0',7G!$D%&!$2|~!$2|~?Q!$2R'!$C`07GO3S7!|t%7H!}~+!$0%:O7O3!xE%!#:4$!w}%3!s+$4!s+$5Q1!&ad,S!vK~!vKQ!#S=1!vA,!$Ly+!#5a+!#S-,!$>s/T!#EK'!$@d0!s`$E!$@d/!s_&f2f1!sT$!$@h8E!sL&3!$M3$!$@l-G!#7&2F!sR&4f!sP$O!$@p%N!$@p7G!sS&5f4!sS%!$@t%1cb!tR%f6f5g01dA!s5%!v$$!sZ&6f5O3S7If2O5O5!sR$O1g01de!ue&!y&$J!ue0I!sb&7f6!ue%S7!#ZI'Q1\Q1>f7O2S7Kg01f>Q6NO1S7Lf4Q5?Q1@g01gPQ1?Q7Jg01gn!#5Z'!$C#$!#V^'W!#V^6W!#V^/7MQ!#VY3Q!#VT$W!sW-!#VT-W!#VT76UO<fsO4Q7M!#E9%X!#V<1X!s^$!#V4$KQ!&gy$!#V1&KO2Q!#U~1M!#U~5!#F$6!#E}0Q!#Sn%!#EsGQ7=Q6qQ6p!#E0A!tf'!vT'f0!#DUL!#kR%7LO2O;Q1MQ1=!~N$?O1S7!xE$Og01hNS7P!yE'Q7L!x#+4Q4hQ7N!yE$?Q7KQ1W!sb&Q!{:$3Q!#Pl+!#Pa$K!#E?$!yV%RO1S7SO1S7TO1S7UQ1]Q2IQ!s>%V!#Xv$7W!#Pw'1]Q1]Q7V!y7/!%w?,S7YQ!sT$!#Q4F6|Q7UQ7Y!#L6Q7T!sZ-!s]+K!s]+Q7?!#M^&Zg01iSS7[Q7SQ7X!s[<7ZQ7[Q7RQ7V!{/&7VO2O<O<O<Q7WQ7W!s='WO2O<!|N,X!|N7X!|N1\!|N<X!sW-!|N/X!|N=tO4Q7\!|N&Y!|N2!&[$$6W!xN&9O2S7]!sJ-Q7]!|p-M!|p2M!|p5O!|pJ!#Or3Q!#OcIQ79!s+$<Q6pO3Q7>!s7';!#OL&!z>$^O3S7_!}:B!#O<21]Q7?!wO,!#OI%!sv$`!#O<+!#N6'f?O2O1!#OFBi2O5cstr!~>%O!}~/!#OU+!#O0'!#7s&!&qF&8f7O3O3S7aO2O1!|8$!#OB&!#9e$7a!tw$!$YT%7O2!#ay$3S7beQ7b!z7,Y!z77Y!z71c!z7<Y!sW-!z7/Y!z7=uO4Q7c!z7&Z!z72Z!z71:O2S7d!z70d!z7-N!z72N!z75P!z7fg01j7S7e!z<9!#8CD7;!z/&S7fQ2QQ4IO1Q7fO8!z?Fo!uD%!#XV$g!#gO,!z00@O2!$d:$!z2A!z%5!vJ'!y<$8O2O2S7heQ7hQ!$Yg5!#UAS!$Y]4Q4BQ4CQ1]g02hVS7if:!y4$yO1S7jO!&~8+2f9!$Yf$!#V+~!#V+$P!#V+<V!#Js~!#JsRZp!#rH0p!#t5:!#V++M!#ES2L!#3F%:f9O3S7k!#V3$lO!$h'%!w;$2f9!$Vf,J!#SG5SO2S7!&A8&S7n!tN1!#LH$p!#I2&S!#V1+NO2S7op!#uEF!#T$/M!#T$-S7p!sx,MO2S7qf}!$W3+7lO2S7r!#y#/7k!s_%s!#VB/Z!#53$t!$W;/7m!$26&7uQ2O!#vr&OOfxQ43fw!#N5%U!$,'+_!$FJ$!$EbEqQ4s!#U4$!#~v+!#UX&7s!$3L5RO2S7v!#V187!$T@'5k!$$&'l!#Wr9j!$#'$7!$F9&7oO2S7x!$8c%!$Ot'tQ5QQ5mO!$$#G~!sz&y!t~,!y-$z!tx4t!uQ6QO2S7{!s{4!$&|$S7|Q5wQ6K!#Ze,7n!#ZH@7p!v-+h!sB4u!tP6HO2S7}!ss:!$P=&Q4oQ5i!#Y~'x!$Ez/7sQ53O3S7~!$7G780!yE5O7Q5CQ5GQ5MQ5NQ!$-9L5iQ4o!ta%7!$S:3!$%S3f;f:O3S8!|?%8!#\p,!we,!si'7x!vU,!y]&!$M80!xP'!}+,OO!$-T'!z1,t!wy,!ySE!{n%S83!wV,TO2S84!uQ9!}g%[O!#a'/!|$+7wQ5kQ7!$W2-!#4b4!t,$5!#a'SN!#4%-!y''!}u5!t>+85!#a'3!$Yd9!w|5!#5A$8!$-L1!}I-O4fyf0fx!yl&V!$-K-pB!$MZ37sQ5TO3Q5WQ!$Lq380Q5ZQ7~!$Ll6[Q!$LV%7~Q26Q!$LL+!s|$82!{\$f0O3!t<$!sA-!zF5=f<!uD%!sZ,!#mZf!#??=Q7if>Q!#?21=!#?2~!#?2-T!#?2<Z!#?2~!#?2R^p+0!{G%\!|h$p!#?</!$4U,!#?2+Q!zi3P!xR&>f=O3S86O3O2S87!#?2'=O2!wA$!#n@G7|Q5k!#6q%x!|8?86!#5&$8!#7y5VO2S89!||>!u>$!|i,4y!#nv'e!~o95Q!#4W%:!sm3R!#5Z+!#p9+tQ6JQ7y!#5ZG5w!t%&;!u7,WO2S8!#3/9!#5Z$^!#5Z0!s`+UO2S8=!uq4!#9%$S8>Q7}Q83!#5x?!tK$?!#5xSQ!#5x6!#8e+!#5x4?!#o}4S!t5?87!#5c,hQ7!$=1+|Q5{f{!#5d%Y!#j$-!$Ln2!#4M9<f;!#4M,S8@Q5|O3Q75!#SR&nQ66O3S8AdS8BQ8AQ5}Q1BQ66!sD$!$3,%j[S8C!$K{%!t25?f>!|$%D!zw%Ef0O2S8F!t9$i2P1zpB012Pf1Q1nf0O!#6Q&!sy+!{Q$1nO2S8G!tn&E!{p$E!tS+Q8Cf0!sJ&H!sJ$!sz&0Q1NQ8D!'>4,:!#Gl%8Ig01k8Q8DO1S8J!tE/8I!sq&K!t=%1!#]z$V!t:,1!u:%L!sF&MQ!#jm&S8M!$;#%8NQ6{!sX,2f1O2S8O!sX$S8P!#T8%8P!sd&3f2O3S8Q!s>%g01l\!t4%f1n20!#:Z&12!s-%!#`S$!$/y%!tn&8!%1W$H!s+$I!up%!wN/Af@!#k4$!'BK@!s%~!s%:~!$P&2!s$sS8RO2S8S!$:W%S8T!{E&!s9$O3S8UQ!$'ci!#=/AB!#=/2A!#=/~!#=/-X!#=/<^!#=/~!#=/Rbp+01ap+01`p+01_p!#=9/!#UY,!#=/+U!#=/2T!{X&BfAO3S8!&da$8W!#=/'AO2S8X!wD$!#=2G8>Q4y!#6~%!$`q9!#=2%VO2S8Y!#:?7ZO2S8Z!#86=p!#:d&[!#8;'p!#=5&!#Rc2!se'6J!#:~%\!sp3!tX$]O2S8^!#=;$!#P{+tQ4xQ8;!#=;G7!#QG%8_!u@,[O2S8`!u~9!#=;$b!#=;9Y!#<D2gQ5h!t/&a!#;L,g!#AB&S8b!#=I?!tY$c!#=ISU!#YF/8d!w7+!$0B91]Q8c!#=L3!$VA+!sZ78W!#>L/8:!#=L&p+01AQ58p!%Zv$Rp+01]!#=R-!#:}&Y!#:}%1BQ1Nf0Q8R!#;N$!#:z,]Q8!#s:-8eg01m<!{b+!$`w%BQ1NQ8e!sg,!t0&1N!#j@+BO2S8f!sr/g!sV&!tR&!#<N$!tJ,8gg01n]Q!sN$!#jm+c!#jm6c!#jm/8h!#jm;c!sW-!#jm-cO!#jm:!vd$O4Q8h!#jp%d!#jp1!#jN-W!#jN1W!#jN4Y!#jN7Y!vG,EO2S8i!uE/j!vG&!sl$8j!s1,!s<,!w0/G!#8O-!sK$!#kdGBQ1TQ6fg01o@S8kg01olS8lQ1Bg020US8m!s1%1>!sR$`!tm+ng021_S8!#rd$K!$L:,8pO2O3Q!sk$Q!sF,!$LE$8q!s9'LO2S8rO3O3g022HS8sO2!#mD&!#:Y$!$EK$234S8t!sr$!s+$!$EW$!|p$uf2!#~l&O4f!#~x'O4!#u2'!#mt9!#mG-!#n>V!$F5$6O2S8vQ7>Q!#uR+!s}_8vg01acS8wg023R!t8$^Q13Q1zO1O3!t136i!#pH[!$Go+!sS@<Q8w!#x6%!yg$!$UI&O8O8!#puBi2Q4__x!#Y7$Q!z&'o!#FT&Q1]f1!#x<$8xO3Q1pf!&ea0nQ1]f3!{w/yO2Q1pQ8y!{D6!#qx-!s+$Qf0!#=V2]Q2@!#=J$zQ2HfAfBfEO5!#r9@i2R!$UW%!#yn$R!#rD-!#5`,8g!#5X$!#4_'d!#4_6d!#4_0{!#4_;d!sW-!#4_-d!#4_?AO4S8|Q8{!#4b%e!#4b1e!tE%}!#4e%X!$`'$8~!#4h+X!#4h4Z!$`;69!#3U5p-0!u@$!#x>1!}q/!}V&f1Q77!}gQ!$$2F!}K%PO2S91!$$=+=!}Pg!|E%91!sr2g0245!s]7f3O6!|1GS4__p!$>W$S!v^'!yf$!$QV$3Q7gf3!{H:Sf0Q7FQ2Hf7fAO4!{-A!zu/!s+$;!s+%!#zy%!s4%M!s@/!s8'!$Q,,8@Q5DO3Q!#Ta9Q8F!sF$!#S~9G!sc%!#Sk5H!s]/0Q8IQ!#S?-K!s^%1!#S41L!$Ra%24YS92Q8MO1!z['3Q92Q6{O!#WM&8O!sR$S94!#;Q%94Q92Q8Q!sY'g0252!#RvC!$^k%!tX&9!#X[$:!s+$0Q8T!sy$UO1!$},%5~Q8[Q60Q!$~0'!}e'!$~5$!#DY+3S95O2S96O!$~:'=!%Ib$97Q1=Q7NQ97Q!$8k'^f0!$8j01<g025SS98Q1>Q1;g026>S99!s1&gS9:Q1>g027ES9;f0O1O4O3S9<O2S9=Q2Ri2T2bsn101!ug%21112T00!t'+8ES9!'i5$>fCO2O1S9?O2S9@!w|&<S9A!%#t1p+01UQ96O2O2Q!sD%7OQ!$:h-!su%BO2S9BQ7QO3S9CO2Q7OQ1MQ!up-f0Q!tt$!tn69@O3i2U1o!tT$U!tQ&9>Q9BO1S9D!vm&97Q6HQ!t|,Q5?Q97!#G}%9DO2S9EO2Q!v^'Q!vY$Q!vT$Q9;Q9C!vP%g029X!t%$O6!wU,]Q8!#8:+4f:!'C63Q8[O2!v$'67!v7-6!%;b%8[!%&?+95O3S9FO3S9Gg02;9!y\$1!s>$!{z%97g02<Z!tM+9G!#8_'7NQ9<!uZ$TS9HO5S9IQ9E!$42%97Q!s5$Q97!%&w+!#W=~fC!#W=2B!#W=~!#W=-Y!#W=<_!#W=~!#W=Rcp!#WB4!#mU1!#WB$!#W=+V!#@e2U!#W=%CfBO3S9JO3O2S9KO2Q8f!w:$MO6S9L!#T=<!s+$8:Q4l!#R{$9MQ!%$U:!tI%9J!#Qh0!#Td+!sZ'8^!#RX+nO4S9N!#{j4!#UR&!#V[+WO2O2S9O!#VX%!#WC'tQ5SQ!#Ta$S9PO4S9Q!#{OB!#YN$S9!%I:,\O2S9S!uN9!#Ou,!uM-!#YM&8\Q5pQ8a!tO%T!#V5;!t0$U!#V5'S9V!tl:!#V83!$H=,!tP+S9W!#[^<]Q9U!#V80S9X!#Z,/!s]79KO2S9Y!#V>'!#ZN$S9Z!#VA+BQ5=p+01A!#VA%^!%6eA!s%/!%`R4!%T@&!%`M%9[!#dr39!%`J3S9]!%7%%9!%`5$9^g02>;g02>gQ5D!%7'+1aO1S9_!%7'+9!%`8%S9`!sL&!%7I-!tL$2O3Q95O5S9a!$2|/!yi/9TQ!x%29WQ9@Q!w$'!vN%S9bO4S9!}y$!%ft'!%W2,!%Uw+O2S9d!vs8O7S9eQ!%6o-9^O2S9fO!%6o1=O2Q9f!%6o29^!%6o@!uZ$O4O2S9gO!%6o,!s^$9gO3dg02?SQ10!t_'!tl%!#:5%]Q9FO!$tY+9HQ9?Q!$0&$1Xg02A7S9hQ1AO2Q4JQ!s1$g02A`g02BI!w;$<Q9`f0!}`=!|m%;Q4!$/S$S9i!{$-!#4%6!#5A$DfCO3S9j!#4509!#uE39O!#45%n!#45%kO4Q!$/3+!xI%R!#452X!}s%l!#45%!#4d't!~d/m!$0[D!#6M&n!#42+]O2S9!%F<9!#OH,!#6Y58_Q5eQ8\!tL%p!#42;!t0$q!#42,r!tl:!#423W!#427s!#8Z<]Q9q!#422t!#g|5!x6<!#5P$9!&h=$9u!sm+!#8=&S9!%WP&5p+01C!zV&5=Q5XO3!}-%2R!sC%_!$}h'0!$7b%9eO2S9wf0g02C9Q9wO1O;!#A,%9LQ!}o'!}P:!%E+H!%nt7!%bb4!s%2z!#5G2x!s3/y!sD1O1S9z!s95{!#5z&{!#5G$|Q!%Ex-!%n}-!sd$!%Ep,OQ3~!#KL$!sF&y!sF,!#K^$9xO1S9}!#Ko%9}!t0%~O4S:0!$B1A!#>z>]Q9K!+3+&5!u<$:!#jH$:!{W1!#>k&9PO4S:3Q2RQ9bO4S:4!#6i8!#6l$:O1S:5!vA+2S:6!#6q9!#6n0|O2S:7!#6n19dO2Q:7!#6n3|!#6n@!v=$O4O2S:8!#6n/|O1Q:8O3dQ!%FZL!#5b$6I!#50$!#4i&!#4#09pQ!~?29s!w;&!#No'DO2O1S:9O2S::Q!}X'!|i'!|g%!vJ%B!vJ&_!$:_3=Q68Q69Q9Y!#Kp,~O3O3S:;Q:2g02DUS:!uO$:;!#4E1Q9YO2Q!xZ%Q:2Q6;Q9Y!yp$~O3Q67Q9K!sD%6O5!}V,!x\'!x5:!}VC4!s;=EQ!+Ix$S:=!|f4:>!s95?!|y&:?!{o$:@Q!%Os2M!|^/!si$!|~,!#?h-!t?$!|y-x!#Ub&!$[J$:AO4S:B!|q0!{f%!xJ&!#?~3!|w:!#6W$!%?C$S:C!#6U&!#@Q3O!|`:EQ!|X1D!|XG:@O2S:!%P92:6O2Q:!%P93:@!|XBB!|X+!%P9/!s^$:F!|XW!vJ:Q9u!z<$S:G!#<g,S:H!}+3S:I!}/?6IQ!|m=D!|mI8]!|m,:A!|m%JQ:CQ!|h&!$UK2Q8]O!$ax%2Q:CQ6;Q8]Q61!sc$!#Vj%!xv&6O!%[6%g02i4Q9?!#]1/7j!zH&7j!zH%!%R?$1!%\827i!tG&!#3U$L!sV$S:MO2S:N!#YU-!w#+!sX+9?O2!t,%2S:OO2Q68g02jRS:PQ9?!un-KO3S:QO3S:Rg02k>!tz$1!s>$!%[h':RQ:O!%[h/!#Wo~fD!#Wo2C!#Wo~!#Wo-Z!#Wo<`!#Wo~!#WoRdp!#Wt4!$FK6Z!#Wo+WQ9uO!$/b&CO2S:S!vx$MO6S:T!#5U&!}&@!#5U=W!{}&!#Ep&:U!}UT!#9YK!#Cn1!s>2!#CV,S:V!#9U4W!s95X!#9h&X!}D%YQ6?Q:P!#9H%!#RP-!sd$!#9c+!sA0V!sA&:KO4S:Z!#9M0!vv@:U!vp&:NO2!vS2S:[O4S:!xA$C!#Bj6!#Bm$9!u@%]!uM+2S:^!w,8!#9=2YO2S:_!#9=2DO2Q:_!#9=3Y!#9=AZ!#9='`!#9=/YO1Q:`!#9=P!s+%8bQ5S!#<>$!#LW+!#9K3!#LT1W!#Qo%EfD!%,3$S:a!#9l%b!#9l/cQ9!&591gQ9!#PW$Q6L!$6v&!$Jp1!#Pp&!tM%p!$5$$O!$Lt%!#RM+t!#PP,:d!#QvD!#TB%:e!t+%!~1$O2S:f!ul9!#yZ,!#TB59RQ5nQ8_!tL%!vN5!#Qv&!t0$h!#Qv+:i!tl:!~P4X!~P3jQ6H!wg<:h!#Qq1:kO!$_m6!s]/:a!sU+!#Ua&S:l!#3P+DQ!{I%C!{I&`!#>#8:PQ:9Q:QO3Q:Nf0!#Fs':TQ!|e'!|9:Q!%oQP!}I11aO1S:mO1S:n!#3y4o!s95p!#44&p!#44$q!#Fv/!#FV/o!#44<n!#_[+4S:r!#PN;!#BO$!xT@Q:!$n00:!$kc&!#[#&!#M90!#4W$t!#4W8EQ!#4J+S:uO2S:v!#4MGqO2S:w!#4M2^O2Q:w!#4M3q!#4MAr!#4M'x!#4M/qO1Q:x!#4MJ!#3<-6I!#3-0!~G1:gQ!|_2:j!w'0!#C5+!#PM&E!%Pv&jO2S:y!#EA$!|:&!{c%S:z!{f+v!{fF69Q:NQ9FO3S:{Q:s!#F\&{!#F\2:N!#BS-O2Q:sQ6;Q:N!#ug&Q67!y&16!|[0!xi&!xG:!|[4!#=T-!|L2!s%@55O1S:|!|O3!|Y/}!s95~!|l'~!|l$;0g02E!&JB6!sc$!&J?+!}x$;1!s@$|O1S;2Q4^Q;1Q;2!so%3O2S;4!|v&!uz'6C!{C:S;5!{F0;0O2S;6!{F3vO2Q;6!{F3;0!{FA!tU$!{F$;7!{F/!s^$;!#YU$N!{CN!~v<yQ!#cB4!{n9!zj+!%ZN$!zi=:!#bL%:vQ5VQ;1Q1;Q;!%D`$6Cg02E_Q:uQ6B!wA$3!$6d%6BO2O5O4Q!%so$:TQ;!#N5$Bf!&Zs$!#Kl~E!#Kl1S;8!#[C$!#Ko~!#Ko&[!#Ko<a!#Ko~!#KoRep!#Kt4_p!#Kt5!#Ko+XQ:a!#Ko'DO2S;9O2fD!'$F$!zoY7if0!#6P$;:!zyL!#7iI;:!#7J5!#7G&!~f%!{\77!wy$PQ!$>?28}Q8~Q9!$IvAQ8k!$I#&m!s+$nQ8qO3Q8rO3Q!$Hh8!$=p&u!$=^-S;;!$=a`!$=[$4!{i+<!$H,8!skA;!%?O+;!%gu&:1O2!$Gj'!$=0B!s+$!$F3'MQ1Bf1Q7`!$ek'1Q1]f!#dB%3!$ER7!$E:$BO3!s}$!%JFH!$>9$:SQ:G!$;o';9!#3~~!{0$F!{0&=!#4%-!#>w&!#4%~!#4%%\!#4%<b!#4%~!#4%Rfp!#4-4!$b++!#4-,!#4%+Y!#PW2XQ1UO3O2S;?O2Q8iO2fE!#47:!s+/8aQ5p!#Ql%z!#4E7f0!#Nv-!#OK+!#4p6;>!#4Y+7{!#4Y'!$x10!#PF&!#QL+!+8f$!#QL$!#Qx't!#O~+!$wBD!#T#$S;!#@<$<!v[$O2S;A!tv9!#QI$f!#QI1!#7C&9nQ6LQ9!&EW@!t,$B!$`YSY!#QC0!v\1=!sp/!#8j3;B!$`a3!$$A1!wT3?!t6,!#U8'!#8A&E!#8A%D!#8A%a!#8A4g02l^fEf>O!$SC$!&%B/;8O2Q1mQ;8!&%B%!#3l%7i!tz$8!#?Z'4ZO1S;CO2Q2!&x3%!sq4>!sq&>!sq8!%+L%!si+!#4c~ifG!#4c%D!#4c-EfF!#4c~!#4c-]!#4c<c!#4c~!#4cRgp!#4h4!$on1!#4h$!#4c+Z!#4c2Y!#^<%GfF!#^<%;F!#B/'FO2S;GO2fF!#4vG\Q5e!{Q%!%9K:;!#q~-Q!~y,!sR8E!#4w,v!#4w'!tB1!#3t&!#4w+[!#4w,!#5K't!#3T+!#4wDp!~u-!vl$!~o;!#4q$g!#4q0!#7D':eQ7{Q9n!#4q?`O2S;H!#4qSZ!#4q>D!#4q@H!#4q4=!wN@F!#4q,!#8]+!#4q$F!#4q%E!#4q%b!#4q-f0!#3l1!~=%H!#Lz3I!#4'%I!#4'6!s[%I!s[2!#4?2!&Cs$jp+01ip+01hp!|/:!$He6!|9/!|$+\!|$&J!%~+,3S;Jf!'8K,!#gs3\Q1!%OG$;K!|T+IO2S;LO2!u@&J!#54%!#Xj,!st,xO2S;!$`&$p!%Q10!wT'M!%oO$!&FPF!sY'K!sY%!&F[7p!%PG&mp+01lp+01kf!s7$!%P4+Gf1f0!#SL%!un1;JO2O2S;OO2!$[z%1]Q;L!u>&P!#H0'!vP,^f0O2Q!,@0$!s7%!$fI4!w>%K!w>/!zo$!$\5%Q!&;x4!y<$!%Z9'IO2O1S;Q!#|l&;QO2S;R!sR+2IQ8pO1S;SO2S;T!#Ip&Q;RQ;N!%ivL;RQ;R!v5&;RO2Q;TQ;N!&:9_!&9`$!tu&!&9`']O2Q;SQ1x!%k3Q8pQ1x!w~'xO2O<OB!%iw-j!$i>6j!$i>/;U!$i>;j!sW-!$i>-jO!$i>>GO4Q;U!#Qz%k!$i;1kO!%bi/KO2S;V!%bi-;!&Kz$!$iZ$_!$wA1_!$iW4a!%biL!$iT4!#RM,!#QI@8Q!$hw+;!#QR+7^O3O3Q;<!$h|%!%izH!#QU4!&:A'8xO2f1O2Q!%iz+!#QJ'!{c+QO2!$Ia$e!%by&i2V!$oN%!&F>$Vi2W!s7&7!s7$W!s='X!s=&!&Fv$X!s+$!%jE8!|\1!%jP$!~k$1O2!%j6+!}V-;PO2Q;LO2Q;OO3eQ;KfAO6Obi2Y3A16!ul$Yi2Z2SZ!s2$Z!$f1$!$f/'1012!$f8%i2[1a!t^$[Q:bf0O6!s3$MQ:Lg02n=fD!#XwR!%of<!#X6:!$wE87f!#WcC!$vs'1r!$vs,S;W!#XM';W!%htGsQ1VQ7gQ1pf1!ss%!&QJ-Jf0fKfD!%hlG!xJ'2O6O4OBOBO!sV%K!s2/!s+$!$maA!&3v:!s+$NOBi2\3ZL!%q4$\i2]3ZL!sH%]i2^3RD!s3%^i2_3BR!s3%_!&4LmK!&4L<7IO2S;X!&4G&!&w$~!&w$~!&w$=7I!#?}$YO!'QK8;XO3S;!#U\$;Z!'QK0FQ5s!t:1!%gm1OQ5jp+!&^<9Q5uQ5ffy!%gV+!tS%!#Eg$!tY$7I!tF$5oQ2LQ5vQ2O!&^l&OOftQ43!&q,8!&6:Ai2`2d!sD%`i2a2b!s2%a!#3`$i2b1l!$n6$b!zq%2112P12bfgfEfAf5f1O5Q5P!z:hC!'X]<~O2S;[!z9'J!z9~!z9T!&dB6!%m|+!&7~-!z9+A!z93@f~!%OV%!z58[O3S;\!z5%\OMf0O7f0i2c2HP!wt$ci2d3ms'!s3$dO:i2e3_H!#Xl$!xn&!#8x'1!#8x2!sF$!#4K$2!sLCi2f4DPOS!s4$f!sTEg3_H!#:U$g!sS'1!tO?3!tuH4!tGEh3_H5!s3$h!sSEi3_H!{u%i!sSEj3_H!|P%j!sSEk3_H!}'%k!sSEl3_H!}4%l!vKCi2m3_H!s3%m!t$En2_!%QJ$n!sR?2!sR$o4ROO!w-%oi2p3FR!s3%p!s+$5i2q2HB!s2$qi2r2H!&S_$ri2s2fc!s2$si2t1F!s1$ti2u2t!xp%ui2v2t!w[%vi2w2t!w:%wi2x2t!vq%xi2y3s4v!s3$yi2z2a!{+%zi2{2a!so%{i2|2a!so%|i2}2a!so%}i2~2a!so%~i302a!wA$30i312a!vx$31i322a!v7$32i332t!sJ%3i342t!sJ%4i352t!sJ%5i362ra!s2$6i372d!|s$3!td%<i382d!v8$38i394fil!|~$3!#^N$8i3:4rsa!uF$3:i3;2t!sT%;i3<2g!s2%<i3=3sp!t?%=i3>2lo!s2$>!sk$!x$%9i3?3m!xA%3?i3@4s0st!s4$@i3A1!wA$3Ai3B1k!s1$Bg02HX!#5|?!#7,6!#6:~!#6:0!#MW'Fei3C6GZPUTS!u1$Ci3D4ZRI!yq$3Di3E4ZRD!s4%Eo").
Qed.

(** Case 2 from 0x16e00, after s10's spill to the frame's probe word (the patched harness): a cell of [sz * ni]
    bytes (rounded up to 16 on the stack), zeroed (harness patch 03), the copy of the input at [S], the NUL,
    gzfwrite(cell, sz, ni, file), the cell's end, s10's reload; a zero result ends the call.  s9 saves the stack
    pointer and is reset to 79 after it. *)
Lemma c2_body : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre d2 : list Z) dp'
    (sz ni S : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (z : word) (j1 : list byte),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzfwrite_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ d2) -> frm0 fc ->
  croom k r -> (k <= 1)%nat ->
  1 <= sz <= 16 -> 1 <= ni <= 16 -> S = dp + zlen pre -> dp' = dp + zlen pre ->
  rw_cells psegs m (bv_unsigned sp0 + -144) [C8 z; CB 16 j1] -> z = wz (bv_unsigned sp0 + -144) ->
  implM psegs
    (gbind gops (h_vla_open hops (VZero (vla_peek (sz * ni) d2)))
       (fun s => gbind gops (gzfwrite gops gfuel s sz ni r)
                   (fun x => let (f, r) := x in gbind gops (h_vla_close hops) (fun _ => gret gops (f, r =? 0)))))
    s (at_join k c s0st m00 lo sp0 gp tp rsav dp' d2)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7 (wz S)
             (wz dp) (wz ni) (wz sz) s11v (wz (zlen d2)) (wz (Z.of_nat k)) (wz 79) (wz (bv_unsigned sp0 + -144))
             (wz 67464) t3 t4 t5 t6)
        F (wz 0x16e7c) fc None m (seg_rom psegs)).
Proof.
  intros until j1. intros ZRDK ZRIK GZFW HW FRM ROOM HK HSZ HNI HS HD FRS ->.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzfwrite) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  rewrite unsigned_lit in ST by lia.
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -160)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen d2) by (unfold zlen; lia).
  assert (ZA : zlen (pre ++ d2) = zlen pre + zlen d2) by (unfold zlen; rewrite length_app; lia).
  pose proof DATA as SRC0. rewrite gz_bytes_app in SRC0. apply bytes_at_app in SRC0 as [_ SRC0].
  unfold gz_bytes at 1 in SRC0. rewrite length_map in SRC0. change (Z.of_nat (length pre)) with (zlen pre) in SRC0.
  rewrite <- HS in SRC0.
  assert (LD2 : Z.of_nat (length (gz_bytes d2)) = zlen d2) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  assert (SB : 0 < S /\ S + zlen d2 <= lo) by lia.
  clear DATA.
  set (n := sz * ni).
  assert (HN : 1 <= n <= 256) by (subst n; nia).
  destruct (al_facts n HN) as (HAL & AL16).
  set (al := Z.land (n + 15) 2032) in *.
  eapply implM_evt; [| intros ms' HP; exact HP].
  carve_frame 4096%nat ST.
  do 7 step.
  rewrite (unsigned_lit ni) by lia. rewrite (unsigned_lit sz) by lia.
  replace (ni * sz) with n by (unfold n; lia).
  rewrite (unsigned_lit (n + 15)) by lia.
  fold al. rewrite (unsigned_lit al) by lia.
  repeat match goal with |- context [bv_unsigned (Z_to_bv 64 (bv_unsigned ?x + ?k))] =>
    rewrite (unsigned_lit (bv_unsigned x + k)) by lia end.
  replace (bv_unsigned sp0 + -160 - 4096) with (bv_unsigned sp0 + -4256) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  (* the copy length: min(dataLen, n - 1) *)
  set (nz := if zlen d2 <? n then zlen d2 else n - 1).
  assert (NZ : 0 <= nz <= zlen d2 /\ nz <= n - 1).
  { subst nz. destruct (Z.ltb_spec (zlen d2) n); lia. }
  set (nn := Z.to_nat nz).
  assert (NN : Z.of_nat nn = nz) by (subst nn; lia).
  set (aln := Z.to_nat al).
  assert (ALN : Z.of_nat aln = al) by (subst aln; lia).
  (* the probe piece, the cell's [n] bytes (zeroed by memset: harness patch 03) and the rest of the [al] *)
  set (nnn := Z.to_nat n).
  assert (NNN : Z.of_nat nnn = n /\ (nn <= nnn - 1)%nat /\ (nnn <= aln)%nat) by (subst nnn; lia).
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB psegs mm A [C8 z] 4088 j [] [(4088 - aln)%nat; nnn; (aln - nnn)%nat] FR
                  ltac:(cbn [sum_nat]; lia)) as FRS4
  end.
  clear FR. cbn [app mk_CB_cells] in FRS4.
  lazymatch type of FRS4 with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS4) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [MZ R2];
    clear FRS4 FRC
  end.
  cbn [cells_size csize Nat.add] in MZ, R2.
  lazymatch type of MZ with rw_cells _ _ ?A _ =>
    replace A with (bv_unsigned sp0 + -160 - al) in MZ by lia end.
  lazymatch type of R2 with rw_cells _ _ ?A _ =>
    replace A with (bv_unsigned sp0 + -160 - al + Z.of_nat (nnn + 0)) in R2 by lia end.
  pose proof (bytes_at_firstn _ _ _ nn SRC0) as SRC.
  assert (LSRC : length (gz_bytes (firstn nn d2)) = nn).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in NZ. lia. }
  do 5 step.
  lazymatch type of MZ with rw_cells _ _ _ [CB _ ?j0] => call (memset_z (bv_unsigned sp0 + -160 - al) nnn j0) end.
  all: try exact MZ.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try reflexivity.
  all: try (rewrite unsigned_lit by lia; lia).
  all: try assumption.
  lazymatch goal with H : rw_cells _ _ _ [CB _ (repeat _ _)] |- _ => rename H into MZ0 end.
  lazymatch type of MZ0 with rw_cells _ ?mm ?A [CB _ ?zs] =>
    pose proof (rw_cells_split_CB psegs mm A [] nnn zs [] [nn; (nnn - nn)%nat] MZ0 ltac:(cbn [sum_nat]; lia))
      as MZS
  end.
  clear MZ0. cbn [app mk_CB_cells] in MZS.
  lazymatch type of MZS with rw_cells _ ?mm _ (?c0 :: ?c1 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0] [c1] MZS) as [DST Z1]; clear MZS
  end.
  cbn [cells_size csize Nat.add] in DST, Z1.
  step. step. step. if_cases K3; zify_cond K3; [| step].
  all: do 3 step.
  all: lazymatch type of DST with rw_cells _ _ _ [CB _ ?jk] =>
         call (memcpy_z (bv_unsigned sp0 + -160 - al) S nn (gz_bytes (firstn nn d2)) jk) end.
  all: try exact DST.
  all: try exact SRC.
  all: try exact LSRC.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try (left; unfold zlen in *; lia).
  all: try assumption.
  all: try (rewrite ?Z.mod_small in K3 by lia; rewrite NN; rewrite unsigned_lit by lia; subst nz;
            destruct (Z.ltb_spec (zlen d2) n); lia).
  (* the cell as one byte array, then the harness's NUL at [n - 1] *)
  all: lazymatch goal with H : rw_cells _ _ _ [CB _ (gz_bytes (firstn _ _))] |- _ => rename H into CPY end.
  (* the zeroed rest of the cell and the [al] bytes' tail, as one cell *)
  all: lazymatch type of Z1 with rw_cells _ ?mm ?A1 [?z1c] => lazymatch type of R2 with rw_cells _ _ ?A2 [?r2c] =>
         replace A2 with (A1 + Z.of_nat (cells_size [z1c])) in R2 by (cbn [cells_size csize Nat.add]; lia);
         pose proof (rw_cells_merge psegs mm A1 [] [z1c; r2c] []
                       (rw_cells_app_intro psegs mm A1 [z1c] [r2c] Z1 R2)) as REST
       end end.
  all: cbn [cells_bytes cbytes app cells_size csize Nat.add] in REST.
  all: clear Z1 R2.
  all: lazymatch type of REST with rw_cells _ _ _ [CB ?kk _] => replace kk with (aln - nn)%nat in REST by lia end.
  all: pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  all: lazymatch type of CPY with rw_cells _ ?mm ?A [?c1] => lazymatch type of REST with rw_cells _ _ _ [?c2] =>
         pose proof (u8arr_of_rw_cells psegs mm A _ _
                       (rw_cells_merge psegs mm A [] [c1; c2] [] (rw_cells_app_intro psegs mm A [c1] [c2] CPY REST))) as U
       end end.
  all: cbn [cells_bytes cbytes app] in U. all: rewrite app_nil_r in U.
  all: clear CPY REST.
  all: step.
  all: lazymatch type of U with u8arr _ ?mm ?A ?bs =>
         pose proof (u8arr_store_ok psegs mm A bs (n + -1) _ U
                       ltac:(rewrite length_app, LSRC, LREST; lia) eq_refl) as SOK end.
  all: step.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm (Z_to_bv 64 ?E) (le1 ?v)) _) =>
         change (write_to_mem mm (Z_to_bv 64 E) (le1 v)) with (write_to_mem mm (wa E) [Z_to_bv 8 (bv_unsigned v)]);
         lazymatch type of U with u8arr _ _ ?A ?bs =>
           pose proof (u8arr_write psegs mm A bs (n + -1) (Z_to_bv 8 (bv_unsigned v)) U
                         ltac:(rewrite length_app, LSRC, LREST; lia)) as U'
         end
       end.
  all: clear U.
  all: store_done.
  all: do 5 step.
  all: apply evt_done.
  (* the model learns the cell, then gzfwrite(cell, sz, ni, file) *)
  all: lazymatch goal with U' : u8arr _ ?mm ?A (upd (gz_bytes (firstn _ _) ++ ?jr) _ ?x) |- _ =>
         replace x with (Z_to_bv 8 0) in U' by (f_equal; apply unsigned_lit; lia);
         replace (Z.to_nat (n + -1)) with (Z.to_nat (n - 1)) in U' by lia;
         destruct (cell_vla_bytes_gen d2 n al nn jr ltac:(lia) ltac:(rewrite NN; reflexivity) LREST) as [VB1 VB2];
         destruct U' as [UB UW];
         pose proof (bytes_at_firstn_b _ _ _ (Z.to_nat n) UB) as UB2;
         rewrite VB1 in UB2;
         set (J := map bv_unsigned (firstn (Z.to_nat (n - 1) - nn) jr)) in *
       end.
  all: assert (D2R : Forall (fun x => 0 <= x < 256) (firstn nn d2))
         by (apply Forall_app in DRNG as [_ D2]; rewrite <- (firstn_skipn nn d2) in D2;
             apply Forall_app in D2 as [F2 _]; exact F2).
  all: eapply (VLA_OPEN _ _ _ _ _ _ (bv_unsigned sp0 + -160 - al));
         [ exact UB2
         | split; [cbv beta iota; subst J; rewrite zero_junk by (subst nnn; lia); apply vla_bytes_zeros|];
           rewrite VB2;
           apply Forall_app; split;
           [ exact D2R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]
         | ].
  all: cbv beta.
  all: set (bs := vla_bytes (vla_peek n d2) J) in *.
  all: assert (BSR : Forall (fun c => 0 <= c < 256) bs)
         by (rewrite VB2; apply Forall_app; split;
             [ exact D2R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]).
  all: assert (ZBS : zlen bs = sz * ni)
         by (rewrite VB2; unfold zlen; rewrite !length_app, length_firstn; cbn [length]; subst J;
             rewrite length_map, length_firstn; unfold zlen in NZ; fold n; lia).
  all: lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mc _) =>
         pose proof (gzf_local c s m mc file r sp0 tp lo ZRDK ZRIK ENV GZF API MU WM ltac:(lia)) as GZF1 end.
  all: assert (ROOMS : gz_room r (sz * ni)).
  all: [> eapply gz_room_mono; [| exact (proj1 ROOM)]; fold n;
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac
       | eapply gz_room_mono; [| exact (proj1 ROOM)]; fold n;
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac ].
  all: eapply igb; [eapply (GZFW r file (bv_unsigned sp0 + -160 - al) sz ni bs ltac:(lia) ltac:(lia)
                              ltac:(fold n; lia) ZBS ROOMS API) | ].
  all: try solve [eapply L_push; [exact ENV | rewrite !unsigned_lit by lia; lia
                  | rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -160)]);
                    [intros ? [Hx _]; split; [exact Hx | exact I] | assumption]
                  | assumption | assumption]].
  all: try solve [split; [exact UB2 | split; [exact BSR | split; [reflexivity | split; [reflexivity
                         | split; [reflexivity | split; [split; [exact GZF1 | reflexivity]
                                                         | split; [exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)
                                                                  | split; [rewrite unsigned_lit by lia; lia
                                                                           | split; lia]]]]]]]]].
  all: try solve [rewrite unsigned_lit by lia; lia].
  all: try solve [rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia].
  all: try solve [assumption].
  (* gzfwrite's return: the handle after it, the cell intact, the frame and env since the case's start *)
  all: intros [r' rr] s' ms' POST.
  all: destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F'
                         & fc' & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  all: subst ms'. all: cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  all: pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF1 RES' STEP') as GZF'. all: cbn [fst] in GZF'.
  all: destruct RES' as [A0 _]. all: subst a0'.
  all: pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  all: pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP'
                     ltac:(fold n; split; [lia | assert (2 ^ 32 = 4294967296) by reflexivity; lia]) ROOM) as HR'.
  all: pose proof (gzw_zero rr RNG') as ZG.
  all: pose proof (rw_cells_of_u8arr psegs _ _ _ (conj UB UW)) as CELL.
  all: rewrite upd_length, length_app, LSRC, LREST in CELL.
  all: replace (nn + (aln - nn))%nat with aln in CELL by lia.
  all: apply (frame_carry0 _ _ _ _ _ _ _ _ FRAME') in CELL; [| rewrite unsigned_lit by lia; lia].
  (* s10's spilled copy, for its reload *)
  all: apply (frame_carry0 _ _ _ _ _ _ _ _ FRAME') in FRS; [| rewrite unsigned_lit by lia; lia].
  all: lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
         pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -160)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU) WM ltac:(do 3 eexists; split; [eassumption| lia]))
           as FA end.
  all: pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -160)) _ _ _ FRAME'
                     ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))) as FRAMEC.
  all: assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo).
  all: [> eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize] in K1;
          replace (bv_unsigned sp0 + -160 - al + Z.of_nat (aln + 0)) with (bv_unsigned sp0 + -160) in K1 by lia;
          exact K1 | idtac
       | eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize] in K1;
          replace (bv_unsigned sp0 + -160 - al + Z.of_nat (aln + 0)) with (bv_unsigned sp0 + -160) in K1 by lia;
          exact K1 | idtac ].
  (* the cell's end, then the join or (no item written) the exit *)
  all: replace (ret_pc (wz 93932)) with (wz 93932) by (apply bv_eq; vm_compute; reflexivity).
  all: cbv beta iota. all: apply VLA_CLOSE. all: cbv beta. all: rewrite GRET. all: apply implM_ret.
  all: subst S dp'.
  all: step. all: step. all: if_cases K; zify_cond K; cbn [snd] in K.
  all: first
         [ replace (rr =? 0) with true by (symmetry; apply Z.eqb_eq; apply (proj1 ZG); exact K);
           do 3 step; apply evt_done;
           eapply join_stop; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                             | exact HR']
         | replace (rr =? 0) with false by (symmetry; apply Z.eqb_neq; intros E0; apply K; apply (proj2 ZG); exact E0);
           do 4 step; apply evt_done;
           eapply join_gen; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                            | exact HR'] ].
Qed.

(** Case 2 from 0x16dfc: s10 (the mode cell's stack pointer) spilled to the frame's probe word, then
    [c2_body]. *)
Lemma c2_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre d2 : list Z) dp'
    (sz ni S : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzfwrite_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ d2) -> frm0 fc ->
  croom k r -> (k <= 1)%nat ->
  1 <= sz <= 16 -> 1 <= ni <= 16 -> S = dp + zlen pre -> dp' = dp + zlen pre ->
  implM psegs
    (gbind gops (h_vla_open hops (VZero (vla_peek (sz * ni) d2)))
       (fun s => gbind gops (gzfwrite gops gfuel s sz ni r)
                   (fun x => let (f, r) := x in gbind gops (h_vla_close hops) (fun _ => gret gops (f, r =? 0)))))
    s (at_join k c s0st m00 lo sp0 gp tp rsav dp' d2)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7 (wz S)
             (wz dp) (wz ni) (wz sz) s11v (wz (zlen d2)) (wz (Z.of_nat k)) (wz 79) (wz (bv_unsigned sp0 + -144))
             (wz 67464) t3 t4 t5 t6)
        F (wz 0x16e78) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZFW HW FRM ROOM HK HSZ HNI HS HD.
  pose proof HW as (_ & _ & ENVa & _ & _ & _ & CELLSa & _).
  destruct CELLSa as ((z0 & j1 & FR0) & _).
  pose proof LAWS as (L_mia & _).
  pose proof (L_mia _ _ _ _ _ _ _ ENVa) as MI.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LO & _).
  pose proof (stk_lo_nonneg _ _ _ _ (proj1 (proj2 LAWS) _ _ _ _ _ _ _ ENVa)) as LO0.
  pose proof (STK FGzfwrite) as STK0.
  pose proof (munch_refl [(bv_unsigned sp0 + -144, bv_unsigned sp0 + -120)] m) as MUS.
  pose proof (wmono_refl psegs m) as WMS.
  clear ENVa.
  eapply implM_evt; [| intros ms' HP; exact HP].
  lstep.
  apply evt_done.
  lazymatch goal with FR' : rw_cells psegs ?m1 (bv_unsigned sp0 + -144) [C8 ?zz; CB 16 j1] |- _ =>
    eapply (c2_body k c s0st m00 s m1 lo sp0 gp tp rsav r file dp pre d2 dp' sz ni S)
  end.
  all: first [ exact ZRDK | exact ZRIK | exact GZFW | exact FRM | exact ROOM | exact HK | exact HSZ | exact HNI
             | exact HS | exact HD
             | solve [eapply hw_spill; eassumption]
             | eassumption | reflexivity ].
Qed.

(** Case 2, gzfwrite(input, sz, nitems, file): two size bytes ((b & 15) + 1, 8 by default), a cell of
    sz * nitems bytes. *)
Lemma case2 :
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzfwrite_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 2.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase ()) [] "#38Rp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3g02YLg001SS10p,3ptrp,2DSp,4addrp,3zrdp,7dblocksO6g02ZoQ!sR-I!sR0ip,7i!sR-o\!sR$2St!t'0!s\$2Clp,4gopsp,5gfuelg002jp,8stack_of!tT2!t-%5d_tinp,6d_toutp,5i!s7&i!s7&!t|'!tZ,p,3envp,5framep,5wr_okOFg004HS11!t[&2Stg004gS12g005JS13g005hS14Q!s%1g006MS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g0072S1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag007TS1BQ1<!s%%g0082S1CQ1<O1Q1=g008R!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Mg009jQ!ut$:VS1E!uk$!uc&FO1S1GQ1<O2!uG'!ug$HO1S1Ig00;;S1JfRg00;US1Kg00<4S1LO1O2g00<SS1MQ1Bg00<mS1NfEg00=MS1O!t3$E!s+'!t<&PO1S1Q!s2%RO2Q!sM&!sD&SO3g00=kS1T!y{@!y\%8GZ_STACK!ygu6clientfSfRfQfNfMfKfJfPfOfIfHfGg00?IS1UQ1BfFfEO3S1VOOg00?if3O1g00A<!u23fVfKO5f2Q!uR~!uRPVfUfTfQfP!uV$SfRfLfKfJQ!uM%IfHO3S1W!uM$BYS1X!sn%fWfVfUg00C4S1Yg00CTS1Z!uC%Q1BO2O1S1[fQfOfRO7Q1X!tG'!s_$TfUfSfQQ1YQ1Z!{=%!sX%\!sR&!t1&TfSg00D4S1]!vF5!uY5fMO6g00EPS1^Q1;g00F6S1_g00FSS1`Q1;fQO2S1ag00G=S1b!~]2Q!{l%cO1S1dO1!s$%S1eO2O2S1f!uB+g00G[S1g!#5[<!#57ifTfSfLfMOB!tD%I5S1h!yh4MO4!sE%JSS1i!sE=L0S1jfSfQfNO3!s9%MNS1kQ10fSfKg00NfS1l!xh&JfIO3S1mO1!sf'P?S1n!#43&!s7$`S1og00Q<S1pf0O2S1qg00QZS1rf0!~3'4Q1:!vg%sO1S1t!vl%ui201xpB0120S1vQ1m!tb$!zV,WfTQ1f!te$R6S1w!tD$mO2S1xO5Q1XQ1rQ1pfKO2!s3$oQ1_fKQ1xO2fR!s:&rQ1xg00SLS1yQ1S!t_$E!s%-!#3u%zO1S1{O1S1|O1S1}O2S1~!s}-Q1_fR!}B-!#4^+!s%;s!t#$20O1S2!y]&!yc&22O1S23O2Q1a!t1&M!uP$NQ1a!s}$8O1S24O2Q1pO3!tO$aQ!u56FO1S25O1S26!t%$2S27O2!s$?g00SiS28!#:,%0!}1$Dg00UAS29O2S2:g00UaS2;g00W?S2<!sQ$O1!{F6!#=v$4h!#=},fNg00XSS2=g00Y0S2>!#:I&g00ZLS2?Q1SfJO2S2@O3O9fUg00[nS2A!#5_~!#5_LYfXfWfV!#8;%PfOg00]MS2BQ1_fLQ!z@&!|&$KfJO3S2CO2S2DO2!sB%g00]jS2EQ!uo,Q2@O3S2FO2O2Q2FOMg00^GS2Gg00_\S2HfIQ1^Q1;!y|$`Q1;fRO2S2IQ!#3{$!tV$HfGfFfR!sO%fMO2fEfDfCfBfAf@f?f>!si+fL!y:$5O1!t?$!sW%LO2f=!sI'!t+$J!s4&!u1%!s?%w!~Q$!s],g00a1S2KfYO1!sL,!|N26O1S2LO1S2M!{G&2S2N!uH,2IQ!#6b1!sT%O!{u,P!tA,!|c1E!s21!s%+9!|]/!s$02S2Qf<f;f:f9OOf8!u?,QQ1S!sG%Rf7g00bkS2SQ1<O1S2TfTg00cMS2UQ10O1O7O7f0!#9x%!y%$Q1[fSfQfT!#:f0ZfYfWfXfVfTQ!#:V0ZfWfVQ!#:QIPO6!xq3TO2S2V!xq&S2WfRfU!t-$Q!#9i~!#9i&WfVfOfPOB!t?$!#9d4PO4!s@$i!s@<jfVfTfQO3!s4$kQ10fVfNQ!#9P'MfLO3S2X!#9P%Q!#9K%vQ2X!#8R1ZfWQ2WfN!}3&2XO2S2Y!#8M-N!#8M-NQ2YO2fU!#8M'2YQ!#7p3U!#7p023O2Q2V!#7212VQ!#7&/2VQ!#6]B!y2/[fZfX!y6$U!y22[!yh%!y2IQ!y25UO2S2Z!y2+[fSfV!y2~!y22XfWfPfQ!y2<Q!y2<!s@'jfWfUfR!y2/WfO!y2,NfMO3S2\!y25\!y22[fXQ2[fO!y2'\O2S2]!y2/O!y2/OQ2]O2fV!y2,]!y25V!y27Z!y23Z!y22Z!y2BQ!#<b,2:Q2;Q!#<HRRQ2=!#9M/?Q1SfNO2S2^O3O9fYQ!#<4~!#<4N]f\!{e$W!#Jw%SQ!#</$P!#<//OfNO3S2_O2S2`O!#</%Q!#<&1^O3S2a!v`%aOMQ2GQ2HfM!{y3VO2S2b!#;x&UfT!#L/$fV!#;G%QO2!#Nm$fF!#<$&!#;x+P!#;x5PO2fAQ!#;m+`O!#;m0!w>$c!s;+2Kf]O1O2Q!#;A/bQ!#:z%2Q!#=<$f=OOf<Q2Rf;Q2TfXQ!#9g1!#3A%]f\fZf[fYfW!#3A1^f[fZ!#3AJT!#3A4XO2S2d!#3A'efVfY!#3A~!#3A0[fZfSfT!#3A;T!#3A;!s@'jfZfXfU!#3A-ZfR!#3A+QfPO3S2f!#3A4f!#3A1^f[Q2efR!z5'fO2S2g!#3A-R!#3A-RQ2gO2fY!#3A+g!#3A4Y!#3A6d!#3A2d!#3A1d!#3AB!xl+_f\f[!xlKU!xl5YO2S2h!xl+ifWfZ!xl~!xl2\f[fTfU!xl<U!xl<!s@'j!{z$V!xl/[fS!xl,RfQO3S2j!xl5j!xl2_f\Q2ifS!xl'jO2S2k!xl/S!xl/SQ2kO2fZ!xl,k!xl5Z!xl7h!xl3h!xl2h!xl@!#9,dV!#9,7RO2S2lO3O9f]!#9,~!#9,Oaf`f_!#59$!#HD%!#9,$T!#9,/SfRO3S2mO2S2n!#9,:lO3S2o!v`%o!#9,'Q!{w3ZO2S2p!#9,&YfXfPfOfNfZ!#8T%UO2fM!#9A%!#95%!#9,+T!#9,5TO2fE!#9,,n!#9,1!w>$q!#9,-a!#9,4p!#9,,!#OK%OOf@Q2Rf?Q2Tf\Q!#Kn6af^f]!~{KW!~{5[O2!v#,\!~u~!~u2_f^fWfX!~u<X!~u<!s@'jf^f\fY!~u/^fV!~u,UfTO3S2r!~u5r!~u2bf_!v53\O2S2s!v8'V!z,'rO2S2t!#37-V!#37-VQ2tO2f]!#37+t!#374]!#376s!#372s!#371s!#37@!w|~!w|/`f_fXfY!w|<Y!w|<!s@'jf_f]fZ!w|/_fW!w|,VfUO3S2u!w|5u!w|2cf`!w|3]O2S2v!w|'W!w|'uO2S2w!w|/W!w|/WQ2wO2f^!w|,w!w|5^!w|7v!w|3v!w|2v!w|>!#83dZ!#837VO2S2xO3O9fa!#83~!#83Oefdfcfb!~U$]f\f[!#83%X!#83/WfVO3S2yO2S2z!#83:xO3S2{!v`%{!#83'U!xz3^O2S2|!xz']f\fTfSfRf^!#7Z%Y!#_J%OfN!#8;&!#83+X!#835XO2fI!#83,z!#831!w>$}!#83-e!#834|!#83,!#K^%OOfDQ2RfCQ2Tf`!#830!~3~!~3,bfafZf[!~3<\!~3<!s@'jfbf`f]!~3/bfZ!~3,YfXO3S2~!~35~!~32ffc!x73`O2S30!x7'Z!y''~O2S31!~3/Z!~3/ZQ31O2f!#k0&rQ31!~35a!~3630!~3230!~3130!~3?!va9]!va<!s@'jfcfaf^!va/cf[!va,ZfYO3S32!va432!va2gfd!va3aO2S33!va'[!va&32O2S34!va/[!va/[Q34O2fb!va,4!va5b!va73!va33!va23!va<!#5ld^!#5l7ZO2S35O3O9fe!#5l~!#5lOifhfgfffc!}:$`f_!#5l%\!#5l/[fZO3S36O2S37!#5l935O3S38!v`$38!#5l'Y!xx3bO2S39!xx'af`!#o`%b!#5;%]!#Y>%!#op'f!#4l+f\!#5l5\O2fM!#5l+!to%!#5l,!w>$:O2S3;!#5o+i!#5o339!#5o,!#HH%OOfHQ2RfGQ2Tfd!#5o2!|s5_!|s<`!|s+ffdfa!|s/ff^!|s,]f\O3S3<!|s5<!|s2jfg!vy3dO2S3=!vy'^!|s'<O2S3>!|s/^!|s/^Q3>O2fe!|s,>!|s5e!|s7=!|s3=!|s2=!|s=!vE9a!vE+gfefb!vE/gf_!vE,^f]O3S3?!vE5?!vE2kfh!vE3eO2S3@!vE'_!vE'?O2S3A!vE/_!vE/_Q3AO2ff!vE,A!vE5f!vE7@!vE3@!vE2@!vE:!#48db!#487^O2S3BO3O9fi!#48~!#48Omflfkfjfgff!#C2$!#48%`!#48/_f^O3O2S3C!#45:BO3S3D!v]$3D!#45']!xs3fO2S3E!xs'efd!#ga%f!#3\%a!#TF%!#gq'!#{K&!tb&!#453`O2fQ!#45,C!#451!w;$FO!#B{,m!#424E!#42,!#DG%OOfLQ2RfKQ2Tfh!#422!|Q5c!|Q+jfhfe!|Q/jfb!|Q,af`O3S3G!|Q5G!|Q2nfk!v\3hO2S3H!v\'b!|Q'GO2S3I!|Q/b!|Q/bQ3IO2fi!|Q,I!|Q5i!|Q7H!|Q3H!|Q2H!|Q;!v%%kfiff!v%/kfc!v%,bfaO3S3J!v%5J!v%2ofl!v%3iO2S3K!v%'c!v%'JO2S3L!v%/c!v%/cQ3LO2fj!v%,L!v%5j!v%7K!v%3K!v%2K!v%8!#3Rdf!#3R7bO2S3MO3O9fm!#3R~!#3ROqfpfofnfkfj!#@p$!#3R%d!#3R/cfb!#3R$N!#3R:MO3S3O!v]$3O!#3R'a!xq3jO2S3P!xq'ifh!#b-%j!~y&e!#Oe%!#b>'!#r}&!tb&!#3R3dO2fU!#3R,N!#3R1b!sR,Q2Kfq!#3O4P!#3O,!#B&%OOfPQ2RfOQ2Tfl!#3O2jfmfkfh!|2/nff!|2,efdO3S3Q!|25Q!|22rfo!v?3lO2S3R!v?'f!|2'QO2S3S!|2/f!|2/fQ3SO2fm!|2,S!|25m!|27R!|23R!|22R!|29!uq+ofg!uq,ffeO3S3T!uq5T!uq2sfp!uq3mO2S3U!uq'g!uq'TO2S3V!uq/g!uq/gQ3VO2fn!uq,V!uq5n!uq7U!uq3U!uq2U!uq6!~{ej!~{8fO2S3W!~{$q!~{~!~{Quftfsfrfofn!#?[$!~{&h!~{0gff!~{%X!~{;WO3S3Y!v]$3Y!~{+e!xo3nO2S3!$/[&!t?$!#\v$n!~J&i!#Lt%!#]-'!#ls&!tb&!~{4hO2fY!~{-X!~{2fO!~{0u!~{5Z!~{-!#@p%OOfTQ2RfSQ2Tfp!~{3!{z$qfi!{z,hfgO3!{w4!sB%ifhO3S3[!|'2vfs!v:3pO2S3\!v:'j!|''[O2S3!$/t/j!|'/jQ3]O2fq!|',!$/t5q!|'7\!|'3\!|'2\!|'7!uX5jfiO3S3^!uX2wft!uX3qO2S3_!uX'k!uX'^O2S3`!uX/k!uX/kQ3`O2fr!uX,`!uX5r!uX7_!uX3_!uX2_!uX4!~[en!~[8jO2S3a!~[$u!~[~!~[Qyfxfwfv!~_$qfpfo!~[&l!~[0kfj!~[%b!~[;aO3S3c!v]$3c!~[+i!xm3rO2S3!$-u&!t?$!#Ye$r!~&&m!#KB%!#Yu'!#gC&!tb&!~[4lO2f]!~[-b!~[2jO!~[0y!~[5d!~[-!#?y%OOfXQ2RfWQ2Tft!~[3!{a1lfkO3!{^2zfw!uo3tO2S3e!uo'n!v|0mfl!v|%f!{g/n!{g/nQ3fO2fu!{g,f!{g5u!{g7e!{g3e!{g2e!{g5!uB/{fx!uB3uO2S3g!uB'o!uB0nfm!uB%h!uB/o!uB/oQ3hO2fv!uB,h!uB5v!uB7g!uB3g!uB2g!uB2!~%er!~%8nO2S3i!~%$y!~%~!~%Q}f|f{fz!~,$uftfs!~%&p!wg0ofn!wg%j!~%;iO3S3k!v]$3k!~%+m!xt3vO2S3l!xt'uft!#WV%v!}P&q!#Iq%!#Wf'!#cX&!tb&!~%4pO2fa!~%-j!~%2nO!~%0}!~%5l!~%-!#?#%OOf\Q2Rf[Q2Tfx!$'62!vY,z!uU3wO!$&d'q!v_0pfoO3O2!{E/r!{E/r!sT0qfp!w5%mO2fy!{Y,m!{Y5y!{Y6!tZ%xO2S3n!{c3n!{c2n!{c3!tn+s!tn/s!tn0rfq!tn%oO2fz!tn,o!tn5z!tn<yO2S3p!tn3p!tn2p!tn0!}Qev!}Q8rO2S3q!}Q$}!}Q~!}QPp+01Bp+01Ap+01@f~!}^$yfxfw!}Z&t!w[0sfr!w[%!yo$!}Z7qO3S3s!}Z%s!}Z+q!{'3zO2S3t!{-'yfx!#U^%!{T&fu!#HP%!#Un'!#`}&!tb&!}Z4tO2fe!}Z-rO!}Z1r!}Z0!un$!}]5t!}]-!#>%%OOf`Q2Rf_Q2Tf|!#<`2!{'$u!{'/v!vN0uft!vN%uO2f}!{',u!{'5}!{'<|O2S3!$+m23!$+m13!$+m0!t_,w!t_0vfu!t_%wO2f~!t_,!$-D5~!t_<}O2S3x!t_3x!t_2x!t_-!|bez!|b8vO2S3yO3O9!x@$!|e~!|eTFp+01Ep+01Dp+01C!|o'}f|f{!|k&x!wb0wfv!wb%!$-M:3yO3S3!$-M$3!$-M+u!|k3~O2S3!$-M'}f|!#SN%~!|:&y!#F`%!#S^'!#^>&!tb&!|k4xO2fi!|k-!$-M2v!|k4F!|k5!$-M-!#<k%OOfdQ2RfcQ2Tp+01A!|n3!{$$y!vD0xfwO3O2O2!sW$!{$+!sI/yfxO!zl$!{92!#5D$!{<:!su&S3}!{?3}!{?2}!{?/!tL5zfy!tL<C!tL?BO2S3~!tL3~!tL2~!tL+!|ce~!|c8zO2S40!|c'F!|c~!|cTJp+01Ip+01Hp+01G!|m1!#:h,!|o&|!w`0{fz!|o$41!|o:40O3S4!v{%42!|o+y!|o2!t?$O2S4!$/M&!tK,!#Qk$!sG$!|J&}!#EZ%!#Q~'!#\>&!tn&!|{4|O2fm!|{,41!|{2z!|{4J!|{443!|{-!#<4%OOfhQ2Rfg!|{&E!#:k5!vK-|f{!{,<F!{,?EO2S44!{,244!{,144!{,+g00dl!{/a!wF$!{28}O2S45O3O9S46p+01I!{5~!{5TMp+01Lp+01!x6%p!{:'!#932!{5%p!{@$!wk/~f}!{8%!$1b:45O3S4!$1b$48OMS49!#3=1!v5'49O6!{V&|!{V6FO2S4:!{V-!tl%!#D^$!sG$!s[%p!#6E$!#Z[%!{_+!sx+!u:&!{\3!s=$O2fp!{_-!$2=2}!{_4M!{_5:!{_-!#:~%OO!#{]+!%&/:!$xG'!$xb&25O1S4;O1S4<O1O1S4=!$yC%4>O1S4?O1S4@O1S4A!$xi,4Bfj!|m&H!|m,!wT%!%6I~!%6INp!z75!#6K+!z2,!#6i+!#6Z,!z5%!ws$f0O3OO!#h@$!sV+B!#hF'!sU$f1!#hI&!#]1/!sP$f2!#]4$o!y'&D!{?/!tE$f3!#>#+KO2!#4O1!sZ$f4!#4R'g00fHS4C!{=$8!#3VdH!#3V75O2S4D!#;b&O!#3S~!#3SRSp+01Rp+01Qp+01Pp!#3g9I!#3S+F!vo3Ef5!#3V$E!#3V:DO3S4!%,@$4FOM!#3:&p!#;8+!#3=/LO2S4G!#3=%S4H!tY1!#=G,!sS$!~j,GO2S4I!#GU&!#QJ'!#3L-F!#3L-S4J!sc,FO2S4Kfv!#3R,E!#3R15!#3R3!%'A$4L!#3U0G!#3U%S4MQ2Q!#4~&OOfqQ4Bfp!~J&N!#<9,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5f}!#33~!#33R!#:?;!#BX+!#Bq+!#Bb-!#:B%Q1Y!yS$!#360!sY$A!#36/@!sP-!#3<8A!sH-!#3B,C!{-3B!sN-!#3H%J!#3H7C!sO/!#3N%31@!#3K3g00i<S4N!#3PC!#36+:g02^4S4O!sZ/4hopsg02_VS4Pg02a8S4Qg032YS4R!{7$7O1S4SQ4SO2!tj+2O1O3!}:,!tTGZQ1DQ1BO2S4T!tZ$336S4U!#5`E!#J:%0Q!tT$!xG$O:Q4T!sz+!sj'Q2:O2f0!t^Gg01V<S4V!v4%e!v15O2Q4Vg00kl!uRE!wT$mAS4WQ1DQ29f2g01j[S4Xf1Q1pO2O4O7pB0000O9i262x0i271fi281rn2001126000120127128!%Ce%4YO9i291s!s6$9S4Z!#84$N!#84~!#84R!#8/1Op!#8/5!wz$!#84+E!#;}3!{[/S4[O2S4!$Om'!z1'S4]!z@-MS4^!#8:-B!#8:5KO2S4!#|0&S4`!t_1!#b@&!sP$Q4K!#8$0!#kc&!u%,!#8&-a!#8&+EO2S4bfu!#8&,!u6$!$Zi&4]O2S4d!#8%/R!uF%e!#8%0_!#8%'fQ2Q!#F#&OOS4gfpQ4Bfo!#8+%M!#8++S4hQ2Gg0115S4iQ1<Q!s+@g011b!%=X$4jg012OS4kQ1<fqO2Q4jO4Q!s5%xO2S4l!s8/~O2S4m!sr'j!s<%Q4d!s^&S4n!sQ'!w+$O2S4o!tN1!sZ+b!t:1|O2S4p!sL32Q!t$+qO4!t&/BO2S4r!uX7!sb&fv!sa+s!tB'!xy$t!t34N!sP+u!t1/AO2S4v!u592J!sZ+w!t>&zO2S4x!tT3s!sN+yO4!u9$2T!wd=!s\'w!s\+z!t^,!u4${!vg4e!sR&!u1/IO2S4|!u19!zO&SO2S4}!t6+~!tH&{O2S50!t^3t!sN'51!t7,Q4`O2!u<>Q4a!xR1}O2S52!sL4f!u76@O2S53!s}:c!s}1yO2S54!u%3r!u%+5!w?%O4S56!$;f+!#N1'EQ!#MB+S57O2S58!|s859g034QQ1MQ1=!|M%5:g034lQ4hO1Q2TO3Q1Mg0362S5;g01:<S5<O1g037:Q10Q4hO2S5=g0194S5>Q5<Q59O2S5?O3g013^S5@Q5:Q2TO2g01?9S5AQ5;Q!sk&86!t\'g039TQ10g03;1!uH-6O1S5BO2S5Cg01F6S5Dg01CjS5Eg00nAS5FQ1G!sQ$dO1S5Gg00ndS5H!s<'!%J]-EQ!%T,+S5IO1S5JO1O2O3Q!sm&pQ!s`&tO2O3S5K!s?$3!sd$PO1S5LO1S5MQ4SQ5HQ!s/$!sO%NO4S5Og02A`S5PQ!#51-O5O3!w@$O3O2!us'Q1M!s1'f0Q!vX%2G!|V=!s+$55Q54!y?%53Q!#4I${!yi4t!sH&2Q!#3i2CO2S5Q!sW1!}E&Q4IO2Q!#35$!#43'wQ50Q!|/%O4S5R!~HC!#6X$S5S!tA,LO2S5T!{W4L!|0+S5UQ!#6Q+~Q!#613fu!{^+V!}a/HO2S5W!tX:!sI%!#5%&Q!#805M!}Z-!#5i9!#L6,!#Nx,!#Fp0!t0+xQ!#5f$S5X!s,%YfqQ58!#L%72S5ZO3i2:1mpB012:Q5A!#:d$?WS5[g01;CS5\g01A5S5]Q5MQ5NO2S5^O2S5_!tj$!yU+!yS3!wm5!w$0!vz10O2S5`!v}&aQ4pQ!w'&5WQ!u?'bfqg01;hS5cQ1;Q4BQ5CO3!uO9Q!uO%;1b!uO$;!uO%!#@R,pQ5^O2O2S5d!u=;5b!vX>!t/$!t&'@!sc,?!#Q-+!#A`%!s5'pO2S5eO2S5f!tJ+gg01A]S5h!t_'S5iO6g01CBS5jQ5EQ!wD$<MS5kQ5MQ1;Q5NO3O3S5lg01DVS5mQ5\!w_&3S5nO6Q5=g03;XQ10Q!#@h;Q5FQ1HQ1O!#^E,!%X+,5JO!%Wm1S5oQ5HQ1HQ5o!#3p$pQ5OQ5BQ5@Q1=Q1IO1S5q!x=$IQ5!uc$rO2!vw$qg0148S5s!ta$BO2Q5rO3dS5tQ5@Q29g00maS5uO2S5vQ1M!s9$15:S5wQ5pO1Q5u!sU$x!t:'Zg016:S5y!#L_$5zO1S5{Q4kQ5zQ4WQ!s?$!tm%O4O2S5|!tX&{g016fS5}!s~&|!s~$~O>O6O4g00g\S60!#\?4!#OmPQ!#Oh5Q4PQ4Q!w6$:O1S61!#OQ0S62Q!#KD+4^O6Q56fpQ!#;v6!x%:4!x84!sA/!#cx6!s%+4;O1S63!xW&64!xd-65!xw3!s$3S66!y/&66!y/$67g00oWS68g010C!#:p&OQ26O1S69!#:x&OQ!t'$!#;;6OQ!tS$!sA'3Q1QO1S6:!#?B0<O1S6;!tR%!s2$=Q5HQ6:Q6=!tW%>O4S6?Q5B!~+$6fpQ29!#55$31S6@Q1;Q4dQ5eO3S6A!#@L3!vT2EQ6<!ul/B!s1,CO2S6D!sg7EQ4@O1S6E!sS,FO2S6Gn010!s#$20000S6H!#AN6Q5@Q!|a+67O2S6I!|a'Q!|\%58O2Q6IO3dS6JQ!|L'Q5wQ67!|G+6K!sp$!|/4!v:$!|/$6L!|/'Q5}!sa%6L!sa$Mg017WS6NQ1<!#5q,Yfqf0!#5p8i2<1ypB012<!w6%Q!w1,\O3Q!#7d$58Q5kQ6:Q1;Q6>O3O3S6O!sB-CO3S6P!vE-101Q6Hg01=8S6QQ6AQ57Q6CQ6FQ5B!xd$>!~}$BQ!wV%R!s4'!w7$SO9O4Q6A!v;$@Q29f0O2S6T!vN&6Af0O3S6U!s3$UQ!#g|6!~cR62!#Z^O4T!t2$!#ZNXLO:Q4YO9!#Wn$!#3M$R!#Wk~!#WkRVp+01Up+01!yF$!u'$!#Wu+Np!#i0'!#Wk+I!#A#2H!#A#+S6VO2S6WO2S6X!#UX$6Y!#Wa+O6S6Z!#FDEVQ4p!#Ez%QQ!#Sg0NO2S6[!#Bm=p!#Or%6\O2S6]!#B[%v!#Fi%S6^!sr,!z?$_!tU7jQ4x!#A&$6`!t'3JO2S6aO2S6bQ4uO4S6c!sy,EO2S6d!sm'wQ4mQ4zO!#RdF50!t?&e!st,OO2S6f!u]8!#YG%VO1O2S6g!#P^5MO2S6h!sc'~Q53Q5SO4S6i!#GI'!#AF0!t@+j!#\$&6k!#RL@!sf'!y,&!#[o&S6lO2S6m!#Fy'r!s_;Q6j!#[B&6n!u:6DO2S6o!tK?!z&%p!t9'52Q4s!#KU%6qO4S6rft!#5D$f1Q6DQ!#804sfs!#6+%Q!#mS0=1KpB112=f1!#4<'g01>YS6tO3!#F7%!#H;'1<f0Q4}!#ER&S6u!sH'dQ6uQ5@!u3$}O2Q5gQ5iO6Q5lQ5nO6S6v!sf%Q5lQ4}Q1<eO3S6wQ!#A#$6ZQ!u:$6D!tv5!#D[A1EQ5IO1S6xO!#>Z3y!#>Z&y!#=%$zQ5DQ5E!#>S+1EQ1cO1S6{O1S6|!#>@,x!#>@&KQ5NO4S6}!#=`%!wm/6^Q!|i+6cQ!{z,~!{z'S6~!{}'!wp$70!$`Y+!#?4,!#=f,71O2S72!wv7!#=$0zO2S73!#=$16DO2Q73O3d!#<}0z!#<}&!#<z9}!#<z&74!#<z/zO1Q74O3dg01FbS75!xw$<!#TYJ4s!zk$jO4Q6o!#5;$!~I,!{P'6b!|P,!#4n$76!|+,GO2S77!w=1e!#4]2KO2S78!#Ti%S79!w],5a!~r'!#4ME!#77%S7:!tN,PO2S7;!sJ-!#4M3W!~m$7<!~9,!#7b+~!#S],j!#W]&S7=!~`,!#4N5!tA$>!#4N&7?!#4NLJ!#4N,7@O2S7A!#3;'Q!s_;Q7>!#4N&7B!u;-d!t>@!#;e0I!#Uf9!#8h+S7CO4fuQ72ft!{A&R!#C?0>1tpB012>!#3&$f0O5!~},!|G$!{}7!~}4!#K,-!#KK1!s%D!#Q8'L!}B%D!}K'E!#3c2!s$,S7F!s95G!#4$%7GO2O3S7Hg02E3S7I!#K45!sf$!#K4+6{O1S7!x8$7EO1S7KQ5HQ7JQ7K!sr%LO2S7M!#4=%!#3W74!v&4!#3l$;!tq/NO1S7O!s8/!z6$Q!#4$6S7R!#4'/7HO2S7S!#4'172O2Q7S!#4'27H!#4'@!uB$!#4'$T!#4'-!s^$7TO3dQ!#Iw1!zV/76Q!~}+!~W%6i!~I'!z1%f0!z09!#JD%!#Il$72Q5kQ7J!s2$LO3O3Q7Qg02E_S7UQ71Q7P!wJ$L!#IO%!vK%VO5O4g01H?S7W!zh'Rg03=3S7Xp!#ER9!#vS6!#E\,p!$/f16V!|k'Q6Y!#HE$Q6lp!$Ns9!$%H,!$-N+Q6p!$;%-p+01Yp+01!tq$Wf8fofnfrg01MXS7YQ!tH%VQ1KQ!&KR$Q1o!#Bj+!#3j-Zg01JCS7[Q11!~o$JQ2KQ1og01N?S7\!sn%!sa,!v[%!#C],!t2'!s{'!sH&!t1-]O<frO4S7^Q!t=$NaS7_!u-$O1Q1oQ1p!#7-0`g01OFS7ap!#5g$RO2S7b!sP%p!$&x&!s]$!sA%c!s4'!wI$L!s<$O2!&Pv$!&P|%7dg01P7S7eQ1SQ1}O2S7f!$YE$Q1SO2S7g!sk'}!$'~%pQ1~!sl'S7h!s/'i!sN'!s\$jg01P_S7kg01Q;S7l!t,%f1O3!$#7$i2?2Ha!zg$?S7mQ7jQ7k!si'~!tt-!sF$nf1Q5@g01Q_g01RE!t7'O2Q7geS7oO1S7pQ7hQ1Yg01RfS7qO1Q1CQ7qO1g01`:S7r!z$$g01T0S7s!s3'`XS7tg01U2S7u!s;'U]S7vQ4VQ4Vg01V\S7wg01TNS7xQ!sL&Q!sG'Q!sB$W<S7yQ1Bg01XmS7z!xY2{g01a<S7|Q!sA%4!vD$}!|q$ZZS7~O7Q!t&9Q!s}$Q7}Q!sc+24O2O4Q7~O7O7g01[:!s_,wO2S80g01[\f0f2!#TC$Q6t!#4,$29g01\Nf0f2O2Q6t!#A5$]:!t|$pf1O3O4S81i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$B!$K\&!{N&!$0@$oQ4S!tx%2f0i2C7__arith!sY$Ci2D6__sat9!s6$Di2E!s6%8!s6$E!s<%S82i2F7!s?$10!s:$Fi2G4cstr!s4$Gi2H3HK!sA%HS83Q83!#WF&XO2g01IXS84Q!$Lm$!#Rb,2K!~a+1S85O2S86!s;$!~s$S87Q86O3!s^,6l!#h7$88Q6lO3Q7[!vQ$B!sH%O1Q1Bf0!$-}$!s9-!x~%Jh!s9%f1f0O3S89O1!#7G$!$/U%8:Q87Q88g01KFS8;!t$'!s%-2B!t/0!s182!sS'!uv$g01KlS8<!tT+LOS8=Q2!tT%2O4!#8t%:i2I1n!s1$IS8>Q86Q6lQ!tS81_!tSE!sJ$!tS+Q!tN'Q8=Q1_!tI3!tD'?p!$-Z&I!s^%!s1$O2Q85!yk'g01M3S8@!#73&!v4%K!wy$!tW9!#78+f0O1!tA&0S8A!#7>37]O<OBS8B!xo'Q1pQ!t9N8AQ1LQ1p!#8/&!y>$CO<S8DOB!vo'BO<Q7^Q7ZQ!#81+7`Q7bQ7dQ7fQ7iQ7mQ7nQ!#4u%BQ1YQ!#4s1SRS8E!y_$O2S8FQ!#4s%!#3??g01Z7S8G!s1%WgS8H!#4T%JS8I!t6$!{d$JQ7{O3S8K!#3j%!u<%LO3g01YPS8MQ8K!#3z%Q80Q81!~z%!~n%!~e%i2J4__x!{C%J!sk$!},,!&U6%!#5e$8N!t-$Q8NO3pB112Jf0p+01PO!s}%C!~]%!~i/!~[%!~S%!~L%O!~58g01]YS8OQ1BQ6VO2!t>%PQ2KQ!s;%!#m6,S8QO2Q8PO3e!sq&6YQ6XO3eObO4OBOBi2K3sf!tQ%K!uN$=!#D+%6AQ5u!v<$bJS8R!#c`~!#c`vK!#c`5Q!#c`~!#c`R!#E/6!#D}7!xm,H!#Ny2G!$<M/8SO2Q!$<:0!$<7$!#S=;!s+$51!#`j&Q4r!#U?%h!#PN=!tX$!#P6+53!$'+&!#Q+17=Q6]!$&o$!#^a+w!#^@-!#U%86`!#T3,!#Tc6U!{C$!#RK'5TQ6~!#TA=NO2S8T!#TA%!#T>LH!~,,!#Rs,v!sY;Q8T!#T8%!th-Q!t5?8S!s~-!$$E&O4O4fsQ6Gfr!#Lf%P!#a'-g01^9S8!#n+$tQ29Q29p-0f0Q7kg01biS8Vn0112;!#av&i2L1e!{k$Lg01cFS8WQ5uf0O6Q8VQ8RQ8Vf0O2S8Xi2M1H!~g$M!#9C%=!sq&1!#pT$f0!#4l%=i2N2b!#?z$NOBO6Q!$X[lG!$X[6!$DZ,8Y!$Xa&!$GS~!$GS~BQ!$G%'!$X@08YO3S8Z!y+$8Z!}s$4hO3!x+%!#9k$!w^%!#fA$4!s+$5!~o$!sh&!$a4~!$a4W!v0<!$Tu+!#5E+!$h^,!$J`/UQ1Bf2f0O3!$U-0!s`$F!$U-/!s_&f3f1!sT$!$U28F!sL&4!$aP$!$U6-!#6a6!sR$5f!sP$O!$U:%OO!$U:6H!sS&6f4!sS%!$o:$!|+mL!|+9!tC$7f5O3S8[O2S8\!|3'S!|3~!|3TWp!#YL4!#YB7!#;9+J!#c448[!#;4$]O!$ao88\O3S8^!|U%^!$ao0GQ7?!t:1!#Y~1PQ78p!#Z-=Q7AQ6afz!$O{+!tV%!#e/,8[!#Te$<Q2NQ7BQ2Q!$Q/&OOfuQ4B!#]i7!#DU$1!$`L$!$`D$!$`<$!$`6%0!~5~!~5T!wv2!#5:+!$lM+!#@O+!w$-!x5,C!zs&!$4=+!~;2!sf$E!~;0!~i+!sZ0!~A9!~g+!sR0!~G-G!yo3!~s+!sX0!~M&N!~M8!~z+!sY1!$`k%1cbS8!#P<$vf6!sI'g01dAS8`!s>%p!#3;-!$$5,8af2O5O5!sa$!s[%eS8b!v:&Rp!|$%!v:-I!~c'!v:1S8c!#Ol'1^Q1>f7O2S8dg01f>S8eQ7@O1S8ff4Q5@Q1@g01gPS8gQ1?Q8cg01gnS8!%[w+1S8i!uX$!#bG'W!#bG6W!#bG/8jQ!#bB3Q!#b=$W!sW-!#b=-W!#b=77]O<fsO4Q8j!#Pr%X!#a}1X!s^$!#au$KQ!'/o$!#ar&KO2Q!#ag1M!#ag5!#Qa6!#Q^0Q!#_N%!#QTGQ8LQ7|Q7{!#PiA!tf'!vT'f0!#P6:S8k!#P94!v\$<Q8fO2O;Q!$R+%CQ1?O1S8lO1S8mg01hNS8n!yZ'Q8f!x&+4Q4kQ8!ye%?Q8d!y[$!sb$!%Hv$3Q6vQ!#~0'!$@1y4RQ1_g02hVS8pf9!v&${O1S8qO2!v7,!$h}b!#PcV1_Q8pf:Q!tX4p+01O!#Pw5U!#<d~!#<dR!#mD,p!#<n&!#o27!#<d+L!#5@2K!#3e%9!#4R-!%H/$8s!#Q+5S8t!#<`%I!#NP5RO2S8u!#{k&8v!tV1!#9:+F!sS$!#Q++MO2S8wp!#pGC!#O-/!&~A/S8x!su,LO2S8yf|!#=b,sO2S8z!#=e0r!s_%{!#Q:/Y!#51$|!$fg/8u!#|{&8}Q2Q!$hB&OOfwQ4Bfv!#>5%T!#{F+!$L9&!#TSDSQ53!$&l%_!#P^28{O!$3a4QO2S8~!#Q788yO!$'a,!$Xr%|!#Rx8!$+3%S90!sc'wO2S91Q!$e00HO2S9!#Sc'wQ4rQ6`O!$'@Gm!t/&3!st,RO2S9!$a62Q8|!u^,!$'^+~Q5QQ6e!ut,Q8v!#U=@8x!uu+d!sB4}!t2-7!sf:z!#Uf,!$+?$O4O4S95fwQ58!xW5O7Q5tQ5xQ5~Q!$0VR7=Q4v!t<%!t^,!$'W;f:!}X-96!zK$97!uI,!vs,!so'91!v%,!xx&!$:/0!w^'!|G,NO2S9!$1%&!yO-w!wP,O4S99!$>PB!{7%S9!$1%,SO2S9!$1%?Z!}0$9!$1%+S9=Q!{O+5aQ6oQ7:O!$0s>!t3$!$0s'9?O2S9@!tr9!si1p!#>s$!#3V,9!$0s'!}M5!tG+9!$0s'9!$0s,92!t;@!#7#0LQ96!$0n1!|o'S9CO4O4fxQ58fw!z9&U!$%d3!$0i48tQ!zp<Q67Q!$Qx'!sL$!$Mh-8{!$Qs$9D!$?Y79E!{i86JQ6KQ6M!$+A8!yE5!xF/4~!xF-9@Q!uj'f0!ui><!u'4\O3Q6OQ!$OF39EQ6QQ9D!$OA56RQ!$O'%9DQ29Q!$Ny+!s|$97!v%$f0O3!t<$!sA-!}S5<!}S/F!y$%G!sf,!#k%e!#B=AQ8pf=!#@V1S9H!#B3~!#B3@>!t[4I!#B6%S!#B65Y!#B6~!#B6R]p+01\p+01[p+01Zp!#X09S!#B6+P!~53O!y/&=!y//JO3O2S9K!#B669L!#9$E:Q6o!#3'%o!#3d>9JO!#h~/!#7+'UO2S9M!#4M=p!$@9%9NO2S9O!t;%9!$p~'!#mV2!sh+r!#8@%P!ss3Q!{s%Q!#9I$!$p>+wQ6_Q93!#9I&!$q7B5Q!t/&!$q7,VO2S9T!u~9!#9I$]O1!u}8TO2S9U!s`'~Q77Q9:!tW%V!#9S;!t=$W!#n,'S9X!v&:!#9P3P!#n05S9Y!#<O,!#9P4W!#n30S9ZO!$ui7!s]-9K!#9;+6dQ90O4S9[!w$'\f{Q6sfz!#6S%X!#]93!$P<,!#5<9;!#W&,2O2!#8y%]Q6tO3Q!#y@h!#5=E<Q!#PG~!#PGH9H!#4{%R!#4{5X!#4{~!#4{R!#4v1Yp!$@N:!#4{+O!#4{2NQ9F!#4i$^O!#z#V6e!}v'!{Y69G!#Ap,U!{F>p!$[+%9_!{K'77!#4F&5T!}B:!#H/$S9`Q9O!#FT%!|R+w!|4'O!#L:;9PQ!#6,+!#3h6\!#3h0!#F`+~!#56+!#3X;UO2S9a!#z_SO!#<D-bO2S9!%03'92!s_;Q9a!#ze34!$]7?9^!#3U,!#C%&O4O4fzQ6Dfy!#3O%W!#3O-Q!#z`$5u!#z`-8VQ7k!#z[0!#zV$Q8WQ6t!#zQ'X!#zB$S9d!#zE&!#4>%9]Q5u!$]O+[Q9_Q!$~z%FQ5!#I-'!%-6%!#6j+3S9eO2S9fO2!uM$MQ5:Q1=Q8lQ5:Q!#^p'Xf0!#^o01<g025SS9gQ1>Q1;g026>S9h!s1&gS9iQ1>g027ES9jf0O1O4O3S9kO2S9lQ2Ti2O2bsn1011!ue$21112O00!t'+8ES9!&+c$>f=O2O1S9nO2S9o!$_l'9p!%#G1!xh%9!&BO$!sD%8mQ!#`m-!su%<O2S9qQ8oO3S9rO2S9sQ8m!us2f0Q!tw$!tq5S9tQ9oO3i2P1o!tZ$P!tW&9mQ9qO1S9u!vk,5`Q!u&,Q!%5#$!~5&uO2S9vO2Q!vd'Q!v_$Q!vZ$Q9jQ9r!vV%g029XS9w!t+$O6!w^,WQ9c!w_,f4!'1D3Q!~i$!v1&5h!v@-6!$Oh%9_Q!%$u'9eO3S9xO3S9yg02;9S9z!sG$M!sA$O6!uJ%g02<ZS9{!tS,y!#i#'8lQ9k!uc$OS9|O5S9}Q9v!$6C%5:Q!s5$Q5:eO3!#NI%9LQ!#<h$G!#<h4!$|e<!$Wb1!$}$4E!$Wt&9~O!$WN2:0!s951!$Wa%:!{}%:2g02>;S:3g02>gS:4Q5u!$dp,cO1S:5!$Wt+!sy$!s_$6!$|k,MO1S:7!sL,!tZ$2O3Q9eO5S:8!#^>/!#Ch-9VQ!#As19YQ9oQ!#@r&!#@C&f!#`%&1!$e,-!$ZU+2S:9!#@_6S::!$X$/:2O2S:;O!$e,1GO2Q:;O3dS:<!$X'/:2!${/':=!$X-8!uT$O4O2S:>O!$X-,!sa$:>!sa$?g02?SS:!%Ty$!tk%!tx%!z[&NQ9xO3!yt+9|Q9nQ!#SG$1Zg02A7S:AQ1AO2S:BQ4WQ!s4$Q5Pg02BIS:C!w?$<Q:6f0!#936!w#/0Q6d!#<q%{!#8r9!#Cp,>!#K},:D!#9+09!#;o1jQ9!#=s,!#JF%!$u?0!#I+&!#=_+RO!wZ$E!$8U%!#Ju'w!#HZ+O4S:F!#J5A!#L}%S:G!t/%!}h$O2S:H!uZ9!#=K$^!#=K1!#=x'~Q92Q9!#Ys$:I!#=N;!t0$J!#J$+:K!tl9!#=Q4Q!#J$6:L!#O5<_Q:J!#J$1:M!#A#5!x9<p+01PQ:DO3O2S:N!#=i,!#@,$S:O!#=n%5f|!zW&6G!%%d$:Pf{Q2TO5p+01Y!$L+'!%Bs&::O2S:Qf0g02C9S:RQ:QO1O!%:x%g02i4S:SQ9n!#=C/8q!#=>%8q!#3Y$TO2S:U!#=9'1<f0!u=&8p!#86&!#;r&>O2O1S:VO2!se%2S:W!#9u-!ux+!sa,n!sR-XO2Q5jg02jRS:Y!th$!#8l&:TO3S:ZO3S:[g02k>S:\!sG$M!sA$!#8l$1<Q:[Q:X!$uA$!#v4~QQ4RQ9I!#Z^~!#Z^@?!#Z^2:]!#La%T!#La5Z!#La~!#LaR^p!#Zc4!#u}1!#Lk$!#La+QQ:N!#LI6!|l%!#45-:IQ!~M2:L!}2&!zU$!}T'!|e'f|Q:9!|U$!|S$!#>:AE!#>:9!$oi1!s++{!#={-^!#>64_!s95`!#>I&`!}5%aQ5DQ:Y!#=n%!#>4/_!#=f%!sA6!#6A$3Q:TO4S:b!#>%/!vMKW!vM9!#>12!v+'4?O1S:cO1S:!+,I'O2S:e!v|5!$|E1:aO2S:fO2S:g!#>A/:9O2Q:fO3dS:h!#>A0a!#>A+i!#>A9b!#>A'j!#>A/aO1Q:j!sa$k!#rtS93Q6_!#7H$5T!#8+Cf?!#=?-l!#=?/S:mQ!#;N+!so':E!#9<%nQ4!#xq'!$}V1!#<<&!#=E+S!#6>$o!$|z$:p!#=w,w!#;z-qO4S:r!#=KB!#?o$S:s!#=K+XO2S:t!uf9!#=K$_!#=K1!t1+~Q4|Q9P!tO%u!#=K;!t0$v!#=K,w!tl9!#=K4R!#=K7xQ5`!s\;Q:v!#=K2y!$SDB!#=K2QQ:!&]P$:zO2S:{!#XC,9:O4S:|!|@&}Q:ef|!{i&Z!#r}6jQ:YQ:VQ:ZO3Q:Wf0O5!#SR+5\!#SR0!%Z]&!xb$3S:}O2S:~!#=561SO2S;0!#Qi';1!%R25:~!u{$;!$7n$<Q;0O!%QE,5f!sG'!%Q#$!s3$6Q!%Pw&!#=5,}O3S;2O3S;3Q!%Pp':}O3O6S;!$^N$<Q;3Q;0!%3N%;5!#=6~QQ4RQ:]!#=6~!#=6@@!$3{8U!#=35[!#=3~!#=3R!|`$!#=81!$476U!#=3+RQ:z!#=35S;!#=6'!#3x,:uQ!~82:x!|u0!#E'4?!$dZ$!vo$S;7O2S;8O2Q!}i'!|w%S;9!|z<!%:+D!#=K'2!#TK'S;:!#=33;;!#=3%;;!}3$;<!%:;225O1S;=!#<x+!sl$!%Qh56!#=6%}O4S;>!$3Q;!#8r-:n!vG&;0O2S;?!%6x&;@Q6fQ:q!#dS$;9O4S;A!$6K+!#TJ,!#=//;B!#4D6!#=//;<O2S;C!#TG1:eO2Q;CO3dS;D!#=+/;<!#=+';E!#=+8!ub$O4O2S;F!#=+-!sa$;F!sa$G!#=+T:Q77!#MN%h!#7eCf!&+t,S;H!#=+0;IQ!#;/+!so':!#Q~%;JQ5`!#=+&!$4x+!we%s!#=+2TO2S;KO2S;L!#=/$;M!#=a,w!#;^+!$6iC!#?Y%S;N!#=%+YO2S;O!uc9!#=%$`!#=%0!#?S+~Q4oQ9SO!#is>!t,$P!#isSS!#<{5!~>B@!~>0Q!t</!#=O3;P!#jD3!%N3?!#=L2RQ;H!#ut$S;R!tm'!#AW'O4S;SO4f~Q;Bf}!|'&[!#=I5;3Q;0!$1H,;6Q!}%$!|b7!#4+E!s+2!s%'6{O1S;T!#432UO1S;V!#4K4W!#4K&W!#4K$X!#4K/!%GP-!sd$!#JX8!t=$!se$YQ9eO4S;Z!#4K5!#3y$!{^&p!wIC_Q;7!y,/S;[!wA6!#4k+\!#4k5!#4n$cO1S;]!ui,^O2S;_!#4vDXO2S;`!#4v1;BO2Q;`O3dS;a!#4v0X!#4v+b!#4v9Z!#4v'c!#4v/XO1Q;c!sa$d!#4vG!#3w-;JQ!#7~,e!#3i+!#3@-5a!#3@2!zs'_!zs@!#C<$;8Q9xO3S;fQ;[g02DUS;g!t1$f!~d2Q;8!#@P-O2Q;[Q5mQ;8!#kZ&Q5h!xI16!{x0\f}Q!wd7!#jw<E!#=+8!sG6!#Sx063O1S;h!y,'i!{}/j!|83!s$3S;k!|H'k!{a%lQ68g02S^!#=o+4;O1S;m!|7-j!|R0!#>2/i!sA,!%hQ1!tr'O1S;nQ!%hK$;n!tD%oO4S;p!||&!v[$!%hK%2TPS;q!$'}%:{Q;0O!uf$r!#=y5!s/%7NO1S;s!uZ/tO2S;u!sX6!|^/vO2S;w!$>T1;x!|oElO2S;y!|o3_O2Q;y!{r$z!|o1l!|o,{!|o:p!|o+|!|o0lO1Q;|!sa$}!%E;>!|M;!#4R;!#f{6!|x9f0!|w>!$@K&;r!#f,%;_!%i/+;oO3O3S;~!sB-CO3S<0!$@g1;xQ6QQ;rQ;^Q;tQ;v!$@g%;o!$_W%!x?$<!$_e&!x$$<2O9O4Q;r!$@}/!yP+;R!yP&!$A&0!sF+!#;w7T!#Ai%!&Fm,S<3O3O2S<4O2S<5!s{/!$3$~!$3$+C!#d&2<6!#OO~!#OO@D!t[47!#OR%Y!#OR5_!#OR~!#ORRcp+01bp+01ap+01`p!$AS9Y!#OR+V!y63U!y6&!&LT,S<8!y6%9!#O|6<:!#IEESQ4!#H@%<;Q!%Zh:!tX%<8!#D=0!#GF'[O2S<!#F0>p!$>3%<=O2S<>!~N%!#<m%S<?!$2M/!sk19!#[|%<@!sv3WO2O2S<A!#v6$!$Tc4!#3z1!#G34C!%8#%<B!#G6$<C!#4D65TQ:sO4O4S<D!$ZFD|!t|&E!v;,\O2S<F!tf9!#J[$c!#J[0!s`+ZO2S<!x/+~Q6hQ;N!tY%H!uU3!#Jk'!t=$I!#`k+<J!ty:!#Jn3VQ!#JnA<C!sx%K!w'<<I!#`{1<LO4Q!$_I:!s|&9!t<-{Q:GO4S<M!u]%NO4S<Op!&m#$!%l/%;uQ!#;~3<Pp+01A!#8w%^!$6F-i2Q2K!%Oj$Q!$Bu'!#7/@!$~l&!&WF/!ts$!#>M%<Q!$C/~!$C/5B!#5P3R!#7,~!#7,:<6!#6n%X!#6n5^!#6n~!#6nR!#6i1!{F$!$CF6X!#6n+UQ<4O!$BrV9P!~V,SQ!%wR:!#6A%3!#6A0<G!|%>p!$@g%<TO2S<U!t1&V!#K~+!#5L3!sk'!#Z@%S<WQ<>!#X_$<X!}>B!#5z7B!#V/-<Y!#3$7!}j%O!#YQ;<@Q<!tB:!#5V$b!#5V/S<ZQ!#Yc+~!#7#-[!#5L;[O2S<\!#5L,]!v79!#5L4U!uJ6S<^!#4Q0!'[u$!vU;<\!#5L2_!#]J4!s]+<5!vX+!#[`&O4O4p+01AQ;up!'%#$Tp+01]!#4w-Q!$CS'Q!#4t%<Q!$CS1!#o#2p!#o#&pO2O3S<`O2S<aO!#o#/5e!#nt'<b!#nt5<!+^K$<b!#nt%5eO!#nt0!sG&!#nt$!s3$!#nt6<`O3O3S<c!#nq+!s9$!$+{&<cQ5e!$+{/<:Q!#8I&;wp!#8,6!#[5A!+zC%!#Q5-<d!#Q5%<d!v0%e!#ZW0!&:^&69!#go6!ve%Q<`O4S<f!$tBA!#B+75!&Vt&S<gO4Q<<Q!#A3&<DO4S<hQ2TQ!#;<$ip!&`#-!&{04EQ4>!uL'!#S~+2S<k!vJ8!#PT1<eO2S<l!#PT2wO2Q<l!%n`2<eO!%n`?!v&$O4O2S<m!#PN-!s^$<mO3d!#h4S:GQ4{!vH&nQ8~Q5aO4Q!#A}+!vu'<A!|Y%!#Dz'o!$RZ4!#Bk&!#6S+X!#3&$p!#5p%q!#ET3!#5pED!#5p/r!#5p6!#C6,s!#DiD!#HT&t!tJ%!~^$O2S<u!tc9!#69$d!#Di0!#6f+~Q6[Q<W!tL%v!#66;!t0$w!#66,x!tl:!#663W!#D\C!$~S$<y!vs<<w!#662z!#I@D!#C10V!#C1%D!#C10S<{!tc,!#97%S<|!#6h+CQ!|6%B!|6&_!#`S5<cQ5e!#hH,<:Q!}L'!|s:Q!$49J!#_Q7d!~'%}!#4d4!$K`4=0!#4w%=0O2O3S=1!#uu3OO1S=2!#^i+<!$Jr&!#hX%!$K5,!tB$!sm$!#u}%=4!#54/!#4F$!s2&HQ!#JqO!$/V$=!#;;'<KQ!#J3&!#I\$O4S=6!#5C8EQ!#51+S=7O2S=8!#54F=1O2S=9!#541<kO2Q=9!#542=1!#54@!v&$O4O2S=:!#54-!s^$=:!#54P!#4{$!#8K$FQ<oO4S=;Q9UQ<sO4S=<!w--vQ!}C25aQ<yQ!|2'!{41!v6%!{4?!#=%$<=Q;!xW$=Q=5Q!#h\$==!~w2Q<=O2!%uq&=5Q5mQ<=!$,;&!$Ut%!xH&6!|+/!x5'!wk:!|+4!#h014!s%N!'6~$S=>!|$3!|2/?!s95@!|E'@!{V%AQ!&,J7!sa$!|:&!&,B$=>O1S=BQ!&,B$=B!se%CO2S=D!|:&!uu'7Q!zb:S=E!ze1AO2S=F!ze2=8O2Q=F!ze4A!zeBD!ze+G!ze0AO1Q=G!&+U;!z2A!~:>W!y8&!#7c&=H!z]<!%k_$!z\=!&,<&=8!&,<+=CO!&,<$Q7UQ=7!&,7%=CQ!&,+$Q!&,#$<:Q=EQ5A!#^V%B!#T8}<7!#d$~!#d$@E!#?M$=!&GG-=J!#T;%Z!#T;5`!#T;~!#T;Rdp!#d04!$Jx6Z!#T;+WQ<{!#T;3!#6W2!#68$!zy&!#CKGf0!vg&K!#O\6=L!#C9+!#C6-!{}5=!#_f0=K!#;'$M!#7D9!~p%!{f77i2R1z!x$$Rg02l^S=NfCf<O!'MG$!&%I/<6O2Q1oQ<6!&%I%Q!%sv$8pQ1_Q<6!#[j'7DO1S=OO2Q2!'AH%!sq47!sq&7!sq87!sq%!si+!|d~!{+$!|d~!|d?F!#_<2=P!|a&[!|a6a!|a~!|aTe!|f6!$>N6[!|a,X!#Gb2W!#Gb%E!#Gb1=Q!}0D!s+5:sQ5T!|U&R!{h$gO4Q!#L'+!}I'<!&Iz%=S!#]]-!%/n0!#Lq&!#No+!#Yv%uO4S=T!$zz@Q=J!#Iq+!#Lr'!#N=D!#P|%=UQ!#N='^O2S=V!t49!#N=$e!#N=1!#QV'~Q6fQ<@!#F\$WQ!#N=:!t0$X!#N=+=Y!tl:!#<l3X!#<l0!ux1I!s>%!sd9Q=X!#N51=Z!#q75!vs2QO!#R54!#57&D!#57%C!#57%!+ma3!#4&/=P!#4&$=P!#4&6!}P%G!}P4[!#4A2!&D-$hp+01gp+01fp!{}:!#g+1!|/4!{v+Z!{v&!&bj,O3S=\!s5'!|Y,!+i>&=\O2S=]O2S=^!&c0$=!u8'H!#9_%!+V1,S=aQ4S!si,SO2S=!tq$!$I#3!w;&`O2Q;!%bm+!%l68!sR&]!'Ry%p+!'dG8Fp+01kp+01jp+01if!s7$!%U++Ef1!%bQ+h!%bQ6h!%bQ/=c!%bQ;h!sW-!%bQ-hO!%bQ:!tO$O4S=dQ=c!%bW%i!%bW1i!tE%e!%bZ%\!&E6$=f!%b]+\!%b]4^!&EF6=gQ82!%`o9BQ=^O2Q!&=E4[!&=E&!&=H'=hO1S=iO2S=j!&=M,=kQ=j!&=M-=b!&4w$=lQ=b!&=MI8:Q=kQ=!&;K92BQ!&<xF8>Q=jQ=b!&<8_!&;_$[!uy%!&;_'[O2Q=iQ1S!&:BQ=hQ1S!w/&!{g%mO<OBS=n!&;>/DOB!u1&=nO<Q!y,3=eQ=fQ=g!&:RGQ!&:CIQ8G!s+$H!s+$J!&9y&!ts$oO3S=pQ8LO3Q8MQ=p!%h9A!ug$!&9t6!st$q!&9o$=q!&9o0b!&9o`[!&9U+=\!$$i%=rQ8QO2Q=r!&9U+=_Q=^O3eObi2S2_H!tz$Si2T2SZ!s2$T!&AY$n20!#|S$1012!#|\%i2U1a!tO$UQ<Bg02n=S=sfC!#3@+c!#3@6c!#3@0t!#3@;c!sW-!#3@-c!#3@?@O4Q=t!y6&d!#3=1dO!%nn+W!%nn1W!#374Y!%nnI!y}?g01j7S=u!z&9t!s=9!%oGD8J!z4&S=v!sVBJg01acS=w!{+'t!&Nk,S=xQ2SQ4VO1Q=xO8!{'AS=!sy$1u!#=]&pf!x3$zQ1rf1!t$%!&S/-JS={f0fJfCO2!{5N2O6!&@|$OB!s8$!&@w$Q!&549Q!s+$N!sV/!s-3!sf$!&5t;!sf,!sT%i2V3RD!sC%Vi2W3BR!s3%W!&,0mK!&,078aO2S=|!&+|&!&}q~!&}q~!&}q=8a!#Jv$}O!&+|8=|O3S=!$i3$=~!&+|0FQ6k!t:1!%nV1OQ6!~:$!%n^1!&`#&mQ6\fy!%n=+=!,5>+!tY%8!#z]$6gQ2NQ6nQ2Q!&`Y&OOftQ4B!&x%8!&8@N!&,'~!&,'P!x4,!&FJ1!&8D+!#E;+!&;X-!x<+!&&n,!s-$1!&8B%!&,//!sj$I!&%s/!&&`,!s-$2!&8L%!&,3:!&&K,!s-$3!&8V&!&,7-K!z&3!-+0&8!s-&4!&8`%!&,;'RO!&,;6!%vy,!uS%!&8j%!&8l'!&,:':!u='f5O3S>0Q!&,<-L!sC&:Q>0O3S>1!&,7+:O1!sk,7f6!s^+f;!u_'f6O3S>2!sx0M!sC&;Q>2O3f3O5!sw'7O1Q!&-''Wp!%KR$!w6-N!s`&<!v0'f7!w6'S>3!#<1'9qQ8eQ9bO1S>4f5Q5@Q1@Q!&,s$>3Q!&,a2\!#=t6\!#=t/>5!#=t;\!sW-!#=t-\!#=t;fxO4Q>5!#=q%]!#=q1]!#=q,P!#=q1P!#=q4R!#=q6!&'p=>4!&'p&8m!%G1->4!%Kj,9sO3!wO,X!tY&!wO-!%b],!yz%f8!wO,6Q1SQ1^Q1>f9O2S>7Q8e!{B&P!#U7$1S>8f6!w^16Q8h!,xl$!wc0]!wc7]!wc19!wc<]!sW-!wc/]!wc=yO4Q>9!wc&^!wc2^!wc-Q!wc2Q!wc5S!&2F~!&2F/=o!&2FB7j!&29<!yD=8!yD7XQ>8!&1y9>7Q!&1q'!#P}+!#Pr'!#IB%!y-%:O1S>;O1S><O1S>=O1S>>Q1_Q2KQ!sC%?!wa$!-2>'>@O2S>A!#Q='!#YP$1_Q!sO&!x}&!&m5->!$L,,S>DQ!sd$!#QbI>>Q>D!#OqQ>=!sZ-!s]+K!s]+Q8N!sS%S>Eg01iSS>FQ><Q>C!s[<>EQ>FQ>;Q>B!sJC:Q>?!{N&>?O2O<!s$%Q>AQ>A!s?'AO2O<!|o,^!|o7^!|o1G!|o<^!sW-!|o/^!|o=zO4Q>G!|o&_!|o2_!|o%_!y>&;O2S>H!sJ-Q>H!}9-S!}92S!}95U!#Lie!}7BH!s+-K!&fk$>I!s-$Q8M!#T%2!{&%JO3S>K!#SvQ!#b#%N!w`/!&3k,!#T;$!t-%M!#T3+!#SG'fAO2O1!#T=Bi2X5cstr!#32$X!~r/!#TL+!&fp'!#8^&P!#8V%>!#>k&f9!#8^$S>NO2O1!}-$!#TZ&!#@6$>N!u%$!s4%f9O2!u1$O3S>OeQ>O!z_,_!z_7_!z_1P!z_<_!sW-!z_/_!z_={O4Q>P!z_&`!z_2`!z_1<O2S>Q!z_0Q!z_-T!z_2T!z_5V!z_g!#TE9=v!#Rr+v!#RrB!t1$qQ=z!#RV-!yV/BO2O1f5!#R`G!yO0!uf'!xX$:O2O2S>ReQ>R!&Cd~!&Cd/Q8pfA!#kE2>SQ9HO2f<!$V#~!$V#-RQ9Ip+01W!#w/5]!#S$~!#S$R!#mt6!$Uz2!u?$!#S$+T!$[v=!#DY$f<!~o%TO3O2S>UO!#S>%!wF$2f<OMO6S>V!#S%%Q!#s_5ZO2S>!%{h&S>X!t[1!#Tq1ZQ<Tp!'56:p!#m\0!#t3/!,sX/S>YQ;!s_$!,sW,>UO2S>Z!#Sx/>T!sU%[!#vI/a!z#%\!&C4/>!%|j&S>]Q2Qp!&E$5O!u>$@Q4Bf~!#TW%!,sv'!&CCM9`!$gQ&!&o@5>[!#x2+!$VY+!sJ';L!$DV'!#zn%!$Xw1;NQ<U!$h5$!$O9+w!$Tm-!$XG9W!$Z~,!tZ+\!tZ,!%4l+~!$Y=+!sN'XO!%2$?>Y!#wv,!sB3]!t2,!$w3:>Z!#yq'!$vv+O4S>!{i$@Q58!wV5!&BBX!$^SC!|D%!s-'>f=!|L%_!yO%`!#}6,!$Eg'V!ul$!$^C1!$]y/w!$]/-S>a!wi3!$\T-5a!$\T+Q!$\%1<^Q6[Q!$Zp?!uB4!|j%>_O!&?40!yF'S>bO!$[8'58p!$[89!&?::>VQ!wk?!&?=/!sO'!&=;->[!&,E$>c!&?@7>d!xg8!&?@@!v~/<[Q<]Q!uZ-!#p,$!uY=<!tm4!&?&:>dQ6QQ>c!&?&?>cQ!&?&4>`!&?&M!&d4&@f?!#\k&!&?$~!&?$0=JQ>SO2!%<Z%!#=B~!#=B$=PQ<Rp!$5K~!$5K~!$5K]!#=J$f@!#3t$e!#=B$f!#=B'@O2!wL$!$lrA!$5D$!~p>>!#=Z%!'e6,!$5m'=SQ7;!$5\3!$59/w!$4s8=WQ!$33O!#=~+!#4=&8~Q!$2WE>fO!$2W>6sp!$2W9!&:hJ!&nd&?f>!|z0S>h!$vc%C!#Mc&pQ5fO3S>idS>jQ>i!$In$Q5f!sD$!t4$4X!$Qy%!t75!&n;&BfA!t7%S>k!w`%lf0O2S>m!t>$!{d$Rf1Q1pf0!$hm$!s~/!x5$1pO2S>n!tn&U!xT$l!tS/f0!sJ&o!sz/0Q1NQ>k!-dH%61O2S>!sL$qg01k8Q>kO1S>r!tC/>!$#R$S>s!t;%1!#X[$X!t8,1!u3%t!sF&MQ!#kc&S>u!$/V%>vQ89!sX,2f!tH$w!sX$S>x!#NG%>x!sd&3f2O3S>y!s>%g01l\!t4%f1!$#:'00!&-j$!&3G&!'A}&>!#zM$BQ>v!xn$:!s+$IS>{!ut%!wW/!#mi&DfC!#kr&O!$U\P!s%~!s%$22O1!s$~1O1S>|O2S>}!'Lg%S>~!{S&!s9$O3S?0!%#L~!%#L0I!#PE2?1Q=JO2!$ib%!$He~!$He-J!tU42Q=Pp+01_!#:@5e!#:@~!#:@Rip!$?z4!$?p7!#:@+\!#:@2!$?x%f!#v@&EfDO3S?3O3S?4O3O2S?5!#:C'DO2!wf$!%$7G<EQ7;!#7q$!&Nk:!tZ%?4O2S?6O!$FY,!sK$!u;$O2S?7!#9%=!uK$O2S?8!#9-&9U!#;%&!#N;2!se'6[!sP$S?9!sp3]O2S?:O2S?;!#N@$!#MJ+wQ94Q=UO!$IUF6f!t/&<!u@,bO2S?=!u~9!#R2$!%J;$!uz5`O2S?>!s`'~!#<1,j!$Lt'??!sZ,!#Ro+!#U7'!tK$@!%ZRS!-%?/S?!&dH'!&GA:1_Q?@!%Y~3!%tz4!sZ/?5!#>c/<t!#>1-HQ6Dp!'>B$Tp+01!-%T-!#;R&?6!#;R%1BQ1Nf0Q>|!#;{$!#;O,!,|m&?3!~I1Bg01m<S?C!{i%?3!$~b'BQ1NQ?B!ss,!t<&!|M&VO2!tD/Q8N!tE>fEO2S?D!tG/EQ!tB%FfE!tA11_Q?!+\p,!tN5N!#qT&!t$$FO2S?!+nL,!t2/G!sc&!tu&!#>d$!tl,?Gg01n]Q!sN$!#g<+k!#g<6k!#g</?H!#g<;k!sW-!#g<-kO!#g<:!xU$O4Q?H!#g?%l!#g?1lO!#fu+_!#fu1_!#fu4a!#fu7a!vT0I!vG/!uO/I!vQ&!sv$?I!s1+!s<-!wG2KO2S?J!st7!s[$!#hMGBQ1UQ7qg01o@S?Kg01olS?LQ1Bg020US?M!s1%1>!sR$b!t}+Ng021_S?!$Be$hO2O3S?PQ!sa$Q!s<%!x;+S?Q!s9'LO2S?RO3O3g022HS?!$^Q%7q!#<f&!'Yt$234S?T!sr$!s+$!'Z$$!~i$Uf2!#|<&O4f!#|H'O4!#jXNu!$@&U!'Z^$6O2S?VQ8MQ!#rK+!s}_?VQ=wg023RS?W!vk$oQ13Q1|O1O3S?X!t23!$B5\>I!sr'!sS@>IQ!$B,'!y^$!$B,&O8O8!#n/Bi2Y4__x!#X=$Y!yy'q!#H}&Q1_f1!#t~$?YO3Q1rf3!,6%/!$Xi%f3!|39ZO2Q1rQ?Z!{H6!#oI-!s+$Yf0!#?Y2e!#?Q%SQ2_!#M2%?[Q2cfCfDfIO5!#ol@i2Z!'j<%!uv%Z!#ow-!#6J,?G!#65$!#5/'l!#5/6l!#5/0\!#5/;l!sW-!#5/-l!#5/?IO4Q?\!#5/%m!#5/1m!#5/,`!#5/1`!#5/4b!#t~Gp-0!u4$!#u%1!}w%!}\&f!s658FO4O4S?]!}vC!#}HL!}`%zO2S?^!#}K$!#}P'L!}jg!|^%?^!$Km&?_!su'g0245!s`7f3O6O8S?`!|PE[4__p!$BO$[!vr'!#MA$L!yn%=zf3!#RP%?a!{]4[!&^=$2cf7fCO4!{9A!{$/!s+$=!s+/!#xe%!s4%M!sF4M!tr$!&^p&>h!%BC$!#WX:>m!sF$!#Vu8>n!sc%!#Vb4>o!s]/0Q>qQ!#V8,>s!s^%1!#V,0>t!'gV%24YS?bQ>uO1!vP'cQ?bQ89O!#ZN&>w!sR$S?d!{?&?dQ?bQ>y!sY'g0252!#UoC!'sf&?e!t[&?c!wU$<!s+$0S?fQ>~Q?bQ?0O1!%E`+?8Q!&abBef!&ab-!&_&9!#FW%!%<d'JO2O1S?gO2S?h!%F7'?i!&`p5\!&]e&!sD%!&`p7IO2S?j!&`p$?kO2!&`m+9tQ!t/+!&`E,?jO1S?l!uN,5`!sN,!&`E0?lO2S?m!&`E=?k!&`E$Q9w!t#$!&`@-dQ?!'sk'O4f<!&`@4?8!&`@2\!&`@0?!%t,%?nQ9zQ?!%sQ'!&`,&Q!&`$'dQ?n!#6p'9|O5S?oQ?m!&_t+!s5$!&_t/!#Wr|?2Q=PO2fE!#W[~!#W[3K!#W[3pQ=[!#9/$!#W[4f!#W[~!#W[R!$l~$p!#W`/!$pR7!#W[+]!#?$2\!#?$%JQ1VO3S?!,k4$?rO2Q?D!wS$!&O&+!s+;<tQ8~!#Q,$!&[{:!#PB%q!#R,0!#Ts+!sZ'?;!#Ru+!#Vx$!%Xw1!#U^&!#Vg+!+k;$?s!#Vd$!#WO+wQ9;Q!#T{$O4S?t!#VgA!#YW%S?u!#V,+cO2S?!'nT9!#?_$!%z?$!uG,!#YV'~!#lx,jQ6h!t'&w!t[%x!#V];!tA$y!$yO+?z!t}9!#V`4]!{&,!ta+S?{!#[x<_Q?y!$yG1?|!#ZG/!s]7?r!sU+!#Ze&S?}!#Vf+IQ6Gp!'kS$Tp!#`u$!#z}%:2Q!&iG1!w[/?xQ!ub2?{Q?hQ!ta'!t21:9!t28O7S?~Q:<Q:=Q:?Q!&g]3e!#5x&:!&g]3?gQ!#{d$!&gM0Q!&gHN=UQ9!+|0%!&NG:!#jf-!$Wd&GfFO3O3S@0!|,2!+y03?s!w?&!$-p'!%q41?u!|,3!$&k$@!'Jq%!|\,wQ9UQ!zN%O4S@2!|,B!~?&S@!'Jg,dO2S@!#vA9!#WR,!~N7~Q9MQ?9!tJ%5!{t<!t0$6!{t,@7!tl9!{t5^!{t7@8!#4O<_Q@6!{t2@9!$3=7!x=:!}:%@0O3O2S@:!|4-!#45$S@;!w3%!&g2$JQ:P!{2%!&gD&f!&gD3?~O2S@<f0Q:RQ@<!&g?+Q:SQ?gQ!&fqJKO2O1S@=!&fE+@>!&fq@?g!sR-?O2!&R_%?gQ:ZO3S@@Q:\Q?g!&fY3@@Q@?!&fY~!&fY,?pQ=[O2fF!#>n~!#>n3L!#>n2@AQ=ap+01a!#>n5g!#>n~!#>nR!%+s,p!#>s&!%0G7!#>n+^Q@:O2Q?F!w-$!#>I+!#36-@5Q!}N2@8!|3&!z1$!|U'!{f'!{d&9!{d'!{b$!#8t+aQ!&d:1!t:K>!t:=e!t:8O7Q:hQ:iQ!&bBU??Q9!#@:%!&IW:!#89-!$h0&HfG!#89$B!#89/S@CQ@!%^=3@!'V<$S@DQ:H!#8?'!%d90@!'V?3`!}k%!&xe$S@F!#8q,w!#6t-GO4S@H!#8EA!#:m%S@I!#8E+eO2S@J!uj9!#Zh,!#:f6~Q9TQ?<!tO%K!#8E;!t0$L!#8E,M!tl9!#8E4_!#8E7N!&bF>@L!#8E2O!%wFB!#8E2^Q@B!#8E$PO2S@!,Gk&!#<P&S@R!zL,K!zL&J!zL&g!$>76jQ:YQ@=!&bL$@>f0O5Q;4Q!&_v~!&_v%@AQ=aO2fG!#6S~!#6S3M!#6S3SQ?1p+01b!#6S5h!#6S~!#6SRlp!#6X4!%?y7!#6S+_Q@PO!#~G&GO2!w5$MO6S@!#5='!}N-@KQ!{f2@N!zK0!#>-4L!%na-@UO2S@VO2Q!{?'!zM%S@W!zPBQ;<Q!&^6=!#4b-@D!&M',@XQ<FQ@G!#}s$@WO4S@Y!t8%;B!t88O7Q;DQ;EQ!&\FU?wQ9!&%Y$!$N35!#704MQ1WO3S@Z!#7#1[Q@!%iT1jQ@!&rG%@\!&\A,!%LI1@I!#7#2!%#~$!#6|$]!#7V,w!#5S+!$%,C!#9R%S@!,#X,fO2S@!'d79!#i},!#6v+!#9H+~Q:HQ?uO!$$g>!t,$`!$$gS`!#6p5!z]BM!z]0a!t</!#7D4`!$%;3!&>o?!#7A2_Q@Z!$?C$S@!,XQ'!#;L'O4S@c!{l%L!zZ&K!zZ&h!#7>5!&\A2@TQ!{?BQ;XQ!&Z<7!|2%!s2&F!uJC_Q@!&-,/S@d!uB6!||,e!tc&_!||<aQ;bQ!&XLI!|&/@\!~G/f!{t,!{Q/5a!{Q3!w+-_!w+C!%no$@V!#cK$@gQ@d!%no%@!//$2Q@V!#9,-O2Q@dQ5mQ@V!&XM-!vZ06!x+0!vGAQ;lQ!&UD'!sR'!&PH%!&>G&@Q!&=s&@h!&?I7@i!wK<zQ;{Q!&S$@!w%;!y><a!}F7!wT;!$TO$!wS=!$TO&@hQ;~Q!&R_3@iQ6Q!sC$!&R_3<1Q!&RI%@hQ!&RI7@b!&RIUa!#7l%OQ2C!$JT'!&R;~!&R;7P!#@=1Q@AO2!#Sl$!#Ai~!#Ai/Q!#Ai3jQ@Sp+01f!#Ai5l!#Ai~!#AiQ2!z3$op+01np+01mp!#iB9f!#Ai+c!xw3b!xw&!$w<&LfK!#Mo$k!#HW$lO2Q?J!w\$!$AYG?uQ:H!#?+%!&0G9!tP%@k!#:+0!#=5'hO2S@m!}U>!u>$!}J,!%d4+!$?8+!sb19M!#>C%n!sm3dO!#?I&!tN,_O2S@o!~}B!#<{4P!#<{/p!#3D6;OQ@I!#@EH!$A:%@q!tf,iO2S@!,<s92K!x~$O!$BL8gO2S@s!s`'~Q<GQ@^!#@R?!t:$t!#@RSc!#@RB@pO!#@3?t!#@33!%ge+!sZ7@lO2S@!,aq&Q:tQ@!'q=%!#7?$OQ!&QO$N!#7@%k!$BK-i2\2K!+KM$\!&QOI`!|4&NQ1m!#651S@v!$V@$=mQ!$A1%S!y:&;0O2S@wO3S@xdS@yQ@x!$%>%@!t,%!tH'!$Ys<!v|&!tK$QQ2X!$3k%@zO2O2S@{f0!#by$|!$Yy1S!$&&,!t//!vR$!%;f%@}!$Y~-@{!ta2!%Yl%O1S@~!$Z'0@zg02Tn!s-%VTQ@z!$4I'21!$4I521!$4I/A0!$4I:21!sW-!$4I,21O!$4I>NO4QA0!$4I$22!$4I02!}T%!$4I$e!$4I1e!$4I4g!$4I7e!$\f&Q!,&0'!s4$!,&0$>p!sV'SA!$+R%!,%H%!,%p$61!,%p+!vc$?!,%g/!se,!zR$?!$5`4f4Q7oO1QA!%7;'UQ7qQ?K!$AV2=hO1SA2O2!s?'PQ!$AT$Q!$AO8!$6KA2Q?U!}D$!$6HA!$4^+!$5UXJ!%4s+?^Q>JO3SA3!$6WgJQ=wQ!$A'K!%[eD!su$!$B5';O3!$@\O!s+$!$@T&=z!#36$f1Q1_f!%4I&Q1rf!-OT0pf3!z$$f3!y@$!$@3E2}!#3I2m!#3I%[Q2y!#3I$fKfLfQ!$@0/!$?e$!$7{:Zi2]!$@<%!$7l$]!s+$!%\u+2SA4!#3z1@z!#3I&A5Q6tO3g02WnSA!#4H1!tz1d!tz&RQ2\!$ce&SO2SA7O1SA8!$f,'!$ff$?!%rn%A9!$7}%!}4$!sE%A7!$70$A:!t>,A9O1SA;!#5#%!$75%XIQA7O1f0O4QA:Q?eQ?f!$Cs4f!tg&!&s5&PfO!tn$3O2SA<Q1Sf1O3SA=Q?b!#8X%!s<$O3SA>!$7I-!#?l'hO2SA?Q!'Ep,!$7V621!$7VVR!w=%@O2SAA!$7V'AB!$7V5h!'F>&!sD%!$7V7QO2SAC!$7V$AD!$7V1!t/+!$7V,ACO1SAE!uN,5`!sN,!$7V0AEO2SAF!$7V=AD!$7V+AC!$7V/20!uB2!&At%!$7h+G!$7h4A?O2!'I'+!uz-!$7h&A?!&C4$AGQ9zQA?!'Hw+Q!$7h020QAG!$7h0AHQAF!$7h+!s5$!$7h~!$7h,!#LH$V!#Eb$A!&:R-AJ!sC&R!#Le2AKO2fQ!#N9~!#N93W!tR4L!s@&S!s@4Mp+01l!#NP422!#NP~!#NPR6p+025p+024p+023p!#Nd9l!#NP+i!#3e2h!#3]%VQ2jO3SAN!#3_$OO!#i`&QO2!wq$MO6SAP!#Je<!s+$@qQ<u!#Jk$AQQ!$6C:!tQ%ANO!#NQ8nO2SAR!#HW=p!#JR%ASO2SAT!#NW/SAUO4Q@!,ey9<<!tk&V!sv3j!#9B$W!#N]$!#g{4!#NPCV!#NP-A!$}Y7!#ON+jQ:!-/x$SAYO4O4SAZO4SA[!#NgA<F!s[&\!vL,oO2SA]!tw9!#Eb$6!#Ng9mO2SA^!s`'~!#R/,jQ;!+?g$SA_!tm%`!#N{;!tN$!+0Y+SAb!u29!#N~4i!vB6SAc!sP0AXO!#O%>A!+0i1SAd!#j`/!s]7AOO2SA!&ep&!#OY,j!#VJ&SAfO4SAg!#O@+U!&kp%T!#O@$21!#bJ'5!+#pW!&[<5Ah!s95i!&Qu%AiO2O3SAjQ:3Q!+#Y-!'DN-!sg$!sM$kQ!&Zw$5SAl!#i;/!yw/A`Q!wq2AcQAAQ!v`'!uu%SAmO4SAnp!&4V,1!'D%0;sO1SAo!u-+2SAp!vJ8O7SAqQ!&Rp-AjO2SA!-,1'!&he&uO2QAr!&Rp2Aj!&Rp@!ub$O4O2SAsO!&Rp,!s^$AsO3d!$>X321!#<h&SQ;2!$>X0A!&oe$!$>X<Ak!$>XCAf!yu$!yi$tQ@!%3>?!#7,$WQ2mO3SAu!#5r0A!&u61jQAW!#5M1vO4Q!#Ym+!tM%\!#5<2!%/h$Aw!#5<%!#5|1!#5<EW!#5<$SAx!#5?%y!#5?6?>Q!#3?&z!#\lC!#9#'{!#4I'20O2SA!+Hr9!#5'$7!#5'/SA}Q!#9%+~!$H`,jQ<G!t-&~!sP$B0!#4y:!tD$B1!#4y+B!#\yKj!#4y6B!$1[/QAy!#4y?B1!#4y1B4!#:#D!#=b0iQA!/1W$B!$xa,@oQAYO4SB6O!$?n,V!'@t&uQ5C!-D9$U!$?y&22!$?y3AqO2SB7!$?y$B7O1O;!#E,%APQ!~|'!~U:Q5!'`rF!#5|44Q!&ah5E!s%1|!#601B8!s3/!0kN3SB!'ap4B!'ap&B!'ap$B<!&xr81OQB!'ah0!'K:-!t:$!sA&!+A@$B8O1SB=!&}%%B!-45$B>O4SB?!%RAA!#Aq>_QAOQ1b!ut$5!u7%@!zk%A!#35,RQ!#A=&AZO4SBBQ2TQAmO4SBC!#7q8EQ!#7i/BD!#7i9!#7f/B<O2SBE!#7f1ApO2QBE!#7f2B<!#7f@B!-40'B!'b^/!s^$BF!&k?P!#6m$5a!#6:$!#5s&!#4<0B0Q!~@2!}h+!#5F'!#VF$BGO2SBHQ!}I'!|Z'!|X%!vJ%U!vJ&2!#{b;Ae!'%V+B!-5=$BIQBA!#{m%B!+w~2QAeO2Q!xM%QBAQ5m!si$M!sc$Q5hQAO!sD%!#{c+APQ!xO'!x0:!&tb`!s2%z!|K,!-DJ4BK!s95L!|q'L!{l%M!|q0!&td-!sd$!&td8BJ!|q0>@!|i&!%j{%BNO4SB!%\+0!{^%!y$&!#@~3!|o:!#6H$>!|d&P!#6F&!#AQ3!#DH&!#AK54Q7OO1SBQ!u{+2SBR!|`HMO2SB!,ri2BDO2QB!,ri3BM!|`B!-Fs'B!,ri/!s^$BT!|`W!vR:QB5!zI$SBU!#@E1!}1/SBV!}4?5aQ!|r=R!|rJS!|r-!-M4$BWQBP!|r'W!|r4S!%qV&2QBP!|r$S!|r$N!&uR'!x{&6!'~:':SQA@!$T5B!#3:$X!#A]$BYO2SBZ!$T+@A@!$T++B[!$T+'A@!$T+$B\Q:\QA@!$T+3B\QB[!$T+~!$T+,ALQAM!14,$!#ZY~!#ZY1X!#Z?2B]!s@&T!s@4^p+01m!#ZY53!#ZY~!#ZYR7p!#Z^41p!#Z^5!#ZY+jQB5O2Q2q!wE$MO6SB!#I6&!|fA!#5>=j!{a&!#EJ'`!}9T!$Ti5!t]AB!#VJ&BZO2!t:0SBa!#Hq$b!t@%!#@24!#6P0c!~r:Q!+9c1BR!+9c&!$UMYAYQ@!+r]%!$Ra:!%:-&!#H\+j!#O9%X!#l/&fS!#l#'Bd!#6,%e!#6,/!-mb3Aw!#OL/O4SBfQ!$-,1!#MN&!tW%p+01l!#3I$g!$Ed$Bh!#O~2!#OOFX!#]e,!#OI77Q!#Mg$O4SBi!#OIA!#Rc&B!tG&!{T$O2SBk!t`9!#OI$8!#OI0Bl!#Re,~Q?=QA!-eR-!#7~0!t0+m!#O5,n!tl9!{}5k!{}3o!$VI>Bm!#Nx2p!#ScCBdO!#S42SBq!|},WQ!{D%V!{D&3!#;88:YQBG!$V-$BZ!$Ey,B_Q!|S'!|4:!#D6D;UO1SBr!#CT4s!#CT&s!#BW$t!#CT/5G!#C9,r!#C9%!'zQ&Bu!#3/;!s+%!#Tv/!w6;!'Pf/SBv!zR4QB2Q!#3R$!uz%!&nn$!#305SBw!#B]0tO2SBx!#B]2cO2QBx!#B]3t!#B]Au!#B]'y!#B]/tO1QBy!#B]>!|`5!{d/5a!{d-!{<2Bo!vM0!~75T!#hv-B!/Ov$!zo'BqO4SB{!zC,!vW%!zCB5EQBZ!$I,$B|QBv!#BJ&!/J$2!#8?$!x%-QBvQ5mQBZ!$I,-!xL06O5!'1p%B_QBw!'1p%WQ1!'1p~B]QB^O2!#Ob$!#@r~!#@r/Y!#@X3}!s@&U!wr&~!sC-C0p+01n!#@u1SC1p+024!#@x~!#@xR8p!#@}42p!#@}5!#@x+kQBd!#t-'SO2SC2!wU$MSC3!#=C2!#;V-!#;0-=L!#:A-!|\?!#3m;z!#;>7!}//!|9I7!$9y$!z{&S!z{5!w|'!uTM!u&8B]!#=57!ur?=L!#3P?=M!~y0!ucO!$<I'7!$<I67!$<I/C4!$<I;7!sW-!$<I-7O!$<I>TO4SC5QC4!$<L%8!$<L18!tE%6!$<O%kQ1RO2SC7!$<R+k!$<R4m!$<R5SC8!%VQ@!$;4,!%M'$NQ?QO3Q?R!$:|B?U!%U+-SC9!%J7`!%J'$4!w9+:!%Tj8!$;8KC:!%R{%B@O2!$9G+!$9AN!$9>&>MO!%tx&!$9K%!sz%!$8t7!#H3020!#H'%^Q32!$6u&wQ1BfYO2fOO3!$8w,!&U-B!$5S$2qQBU!$E5'C2Q!#9a~QB}QC0O2!#='%!#9a~!#9a-Z!#9a2C;QAJp+01o!#S>55!#9D~!#9DR!t`$!#9I13p!#9I5!#9D+l!#NW2k!yJ&YQ2r!#NN%C<!yO+TO2!wW$!':cEA_Q?!+$'%!$kh9f0!#L0,Q!#L]+!sQ'Bg!#OF1Q@!/Ad0Bj!#OC2mO2O2SC=!#wi%!$Vy>QB}!#:W5!#w7C!#RI%SC>!#Nl+!tB$?!t49!#6R$9!#Nl/!#R&5!sY/C!v6,Q?vQA\O!#O/>!tK$!%pKTl!#O+0!v81~!sp/!#>:3C!%pS4!#<j@C<!#<j7!#;v$X!#;v%W!#;v%4!#;v5=NfXfMO!'HK5B]!#<$$B]!';G6B]!~'%!'I6?B}!si&!/z+$O2SCA!sl1}!sl2SC!#5M~C;QAJ!1]\$!#5M~!#5M1!'>R$SC!&d#-CDQALp+020!#5P56!#5P~!#5PR:!#5U54!#5U6!#5P+m!#5P2!0TE&ZQ2u!#5P&!/f''fUO2SCF!w]$!#5SF!$&D$j!|%0!{{2F!|O/!#3E+!sR'C=!#5T2!#3v&1j!~E2!#4:&!#5^+!0A-$!#5[$r!}Q@;!#3r5!#5[C!#8#%SC!,-^+23!#38:!#5X$:!#5X0!#8<4!sY/A!'K=,@4QA{!#5X?!wp$H!#5XSm!#5X=A!'Il@CH!#5X4!#9b?CE!w,-!#9b+!#5X$Y!#5X%X!#5X%5!#5X-f!'Ii2CD!#4]$CD!'Ii<\!#@R3I!#4q1Q=NfYfQ!#5f$CAQCB!#5q6C;!t:&;!t:7C;!s{3!$Lu~Q8pf_!uN4J!v-$fZ!#6&~!#6&3`!tU2QCI!w~$!#5|5;!#5|~!#5|R?p+02>p+02=p+02!}m$!#Db65!#5|'22!#Jr21!#5|%_Q36!#5|&KO2Q3:!wM$!#5rEC>Q@_!}%-p!#k[$SCL!|J33;!|n,!#3n'7!~@3!#D322!~2-!#6;+A!+439@4!~\4p!#3Z$!#6?&!#eI@C!#4Y-!/Q',!#8M%!#6MG@J!v,128!#6J@?!#6J0!s]+6!v9@!|8$!ty+!$t+,?=!ty+!#6b;8O2SCM!#6bR22!#6b=CC!#6b@M!#6b3!$Mf+!uU8!,a^,@sQCG!#6b-^!#6b%]!#6b%:!#6b@!&0&%CI!#6b<]!~c3!#5b17Xp+02!|B$Ap+02@p!}8:!v~$!#@O6!}B&!}1+4!}1&!$}~&^!'bJ/3SCNf]!}p,5!}p3!se,3!&Z$%SC!$W0+]O2SCPO2!uT&b!uT3!s=%^!#DT%Q!s@0!t=%>@O2SCRp!#P~6!wh&Q!'Yz'!%Ci6!%$t$!sR'O!'9[$!'\t?2Ep+02Dp+02Cf!'5m$p!&n2&_f6f!-wI'!v00CNO2O2SCSO2!$wb%1_QCP!u7&TQ1!'Px/!wP$f0O2Q!13@$!s7%!v{3!'=Y&!$x#&_!wb1!{-$!$vl%!'X^425Q!'-=$!&v/$]O2O1SCU!$0H&CUO2SCV!sR+2KQA!sH$WO2SCX!#[f&QCVQCR!',~LCVQCV!v?&CVO2QCXQCR!'X-d!#i<$!';E$!v:%O2QCWQ>@!'/;QA2Q>@!to&!v%$<OB!',Y,2B!#dk6B!#dk0Y!#dk;B!sW-!#dk-B!#dk?_O4QCY!#dh%C!#dh1C!sa$!&}{'_O2SCZ!sJ-QCZO!$zX'27!$zX027!#e+329!&}{L!&/{4!#dC,!'ZIN!#cH'>JO3O3QC:!&/=$!',NI!#cK4!{M%f0Q?YO2f1O2Q!',>+!$u6+!{c'eO2!$V<$!&,0&!&~oM!',@'!|;1!',K$!~T$1O2!',#+!}5-CTO2QCPO2QCSO3eQCOfSO6O!/cZ$Si2^3SZ!#w{$^!'Zo<!tS$U!sY'_3SZ!&0p$_!sYCQBef0O6!s3$MQBXQ=sfSQ!#kj2C6QC7Q!#jr7=yQ={f0fZfRO!'V#QQAxQ=sfW!t=W^fSO!'W>W!s6$K!'WH0212\!s+$M!s2-\!s>1012\Q!$#I$@v!&1L$!%0Q:@|!&2i1!%/e-@}!&2i-!%/M-@~!&2i0@zQ!${I,A5!s^%!${4'A8!&2z%!s4%9!$yz,!s:'7!&aQ$C[!s7';!$zt,g02Xj!$zG+C[Q>zQ>{QA=QA>!&]C~!&]C&C0Q@jO2!%:Q%!#MW~!#MW$AJQAKp+01k!#MC51!#MC~!#MCR!$rY12p!$rY5!u?$!#\A+h!#\A2g!#>L%UQ2fO3SC\!#BT$!-`X'fPO2SC^!wF$!%B1G@n!$ne&Q!&Yd:!#@r%\!#GaHA?!#MA4!$^U1A~QAT!#\:%!+lGTU!$/x-C!%gr6Q=VQAf!#M?>AV!#NC,!#M#65!#M#0!#PX+~!$`0&!#LI<1nO2SC!%ZCTh!uA7!#KV/_O!#LN?!%Y|4?!/z5?C!$$P,<uQ@q!#LN-T!+Z6%S!#LN%0!#LN,!#wV']!#=&'!%=_$!#5=+1_QC^!#G#%afF!&K,'Ca!sN$!#BR+6!#BR66!#BR0b!#BR;6!sW-!#BR-6!#BR?SO4QCb!#:9%7!#BR17!#B0+1j!%=b1j!$$64l!&K,_!&J^`A!'uF$o!$#=2!&I#D!s+$!&Hw1M!w`%!&Hl<!#3h$XO2f7fM!&HsS\!#=p%!#=&G!'m09!sJ%!'mpA!&IsD!'n6L`3ZL!#B2$`i2a3ZL!sP%ai2b3RD!uG%b!s+$Vi2c3BR!s9%c!s+$!'n\nO!'n\7>!|,$c!'n\&V!%q&~!%q&R!'BA2p+!/O,9!#;5+M!#;52LQ>1!#;$$!$9X'!'n\1CcO3SC!$NV$Ce!'n\0JQ9?!t:1!'Af1SQ98p!/OqFQ9AQ8wf}!'Aq+!t_%!#;f,>!#9#$9<Q2NQ9BQ2Q!0Fr&OOfxQ4B!-M}7!'nhBi2d2d!s>%di2e2b!s2%e!#Iw$i2f1l!%==$f!{4%2112R12f!sL$fi2g2b!t&%g!#JQ%!sS7fgfEfAf5f1O5Q5<!znhC!0_97~O2SCf!zm'J!zm~!zmT!'v,,p+!0dZ3!-w%-!zm+A!zm3@f~!#Z8$!zi9fO3SCg!zi%gOMf0O7f0i2h2HP!wj$hi2i3ms'!s3$iO:i2j3_H!$$A$j!y>%!#O_'1!#O_40!#56&2!sLCi2k4DPOS!s4$k!sTEl3_H6!s3$l!sS'1!tO?3!tuH4!tGEm3_H5!s3$m!sSEn3_H!|E%n!sSEo3_H!|x%o!sSEp3_H!}/%p!sSEq3_H!}&%q!vKCi2r3_H!s3%r!vRHS!sL?2!sy$s4ROO!sT%si2t3FR!s3%!/gF$5i2u2H!#>D$ui2v2H!+&j$vi2w2fc!s2$wi2x1F!s1$xi2y2t!xj%yi2z2t!wU%zi2{2t!w4%{i2|2t!vk%|i2}3s4v!s3$}i2~2a!z~%~i302a!so$30i312a!so$31i322a!so$32i332a!so$33i342a!w;$34i352a!vr$35i362a!v1$36i372t!sJ%7i382t!sJ%8i392t!sJ%9i3:2ra!s2$:i3;2d!|m$3;!td$;i3<2dp!s8$<i3=4file!s4$=!sF$8i3>4rsa!uF$3>i3?2t!sT%?i3@2g!s2%@i3A3sp!t?%Ai3B2lo!s2$!w,%!'6<$9i3C3m!x;%3Ci3D4s0s!wZ$3Di3E1!wA$3Ei3F1k!s1$Fg02HX!#5v?!#6z6!#64~!#640Q1SOFei3G4GZFW!u&$Gi3H4ZRI!yj$3Hi3I4ZRD!s4%Io").
Qed.

End Case.
