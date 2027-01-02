(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness MuslSeal HarnessPro HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import HarnessKit.
Import ITree.Exc.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_HarnessCase () := KReplay.lz_vm "#$eAC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2Gz;GzContracts<gzflush_stmt!t6o3Lib5Image5psegs!u:~7!si$pcI47Corelib4Init9Datatypes3nat00I45stdpp9bitvector;definitions2bv00K!sh+7Numbers7BinNums1N02!sD=8positive!sKI3!tx<6option00I!tX=Z!sD/!sf24list00I!w3q6GzDefs4gzst00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!v+G1!uD25Peano2le!wV/!x@72!sEA!s~4Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!xv>Z02!|5pGzH;HarnessDefs6hworldK!xOA2!}`s2FP4frm0!uQ~s5croom!w[83and!x\>!uk%1!{\=prod00!#3i}5ownedC!#3H?7Z_to_bv!ys<3ad!siB;bv_unsigned!zB@3!ub~3gzf!#7T~mode_ok!t1~6api!t0r!}^5cells!}>s3Mem8bytes_at!v@r5GzRel8gz_!t/$!|\,5Lists7ListDef6Forall!#5{=2le!z[@1!s`>!uKs!#:9&zlen!}/=pow!tFo4Spec5Monad5implM!#4H<bool0!#6UrM9M!zI&P8run_op_p!uVz1MC!#<S;fstI!|qr:GzioDecode3gop!vXt!t//;dec_op_body!#31~7at_joi!z]>sub!w+=snd!#3lr6MState2MS!t$s5Frame3mkR!#BA<of_n!#53p!w832jt!#?2;!#H0&!#Ayo6Common8PropExec7seg_rom!}Kz9implM_ev!#Nps4Exec3!t#v8StepFast;sf_evt_step!#;#tOps5gbi!|Aq2Gz7GzWrite7!#S5%!u0x4gre!zw=!#Fc$1K!#9a@2K!#RDC1!#EZ@D!#FE%_obligation_1K!#OZ?5Instr5instr05!sRG;branch_con!uJ$!#P`F4tree02!sSO1!~eD1!#R+H6bv_eqbK!#P`:!sm<?!s<2>!s}$!sE+:fetch_word!shZ8is_ecallI!wiM!#TqB!#;f$C:d!s-$_any!~m|8sf_cong!xr<!uuB>machine_result01I!snY=!sn'state!v@C3Sem2w0!|WA6bv_add!ywI4sex!#6s|<sf_!}$&pc!#3HA1C!{K78eq_ind_r!#;}~6!vO$i!vuA9bv_!#S$$!#;CsStepD!#T-&_!#5^&!x2D3Sem5alu64!#5}Galuop01!vg~c8alu!vi$!#7^M8!~B~!~B%T!#@<w8evt_doneC4!#EH%9micromega;ZifyClasses;rew_iff_rev!sQB5mkrel!{n9!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB7!uv&!#Hg24Znat5Nat2Z6inj_le!sH>9is_nonneg!t<69SatDivModCZ_mod!sP&!sW'!#J/:>pow_po!t#'!#aW74True!#W9=:pow!sf9!#55+:comparison!sp>7!sL%eI!uV5:ZM!vw,!s\$!{&$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#WO<uni!t\?4ki!#C0$!tXK!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!t^G4K!v<A1!v{<8B!um&C!yL@CZ!sT$Checker_sound!sXA=!sX0C!y`<4find!#VB;6length!#5#76!#=o$C:!#T=xCase4Case8c10_tail!|;@1!{uF5!x_I3!sMI5!v489False_!|@5!sE%5!sE$!#np3!#4Z-!yC,!#e5$4List:!#e2$_inv!sE7?!sE,!vI$!#;vr3Arr9u8ro_rea!#Aus3Mem2wa!uO79nth_error!#[]<to_nat!#LtY=ov!uJ$!#iQ$!#:_=8inj_succ!z#F8!#`@<eqb!v]s!#_{%A!#EV'lit_wrap!vQ=eqb_eq!tWpGzH:!}q&Kit:zlen_cons!#lB<9mod_smal!~87!#;y:2!}SD5Psatz06!sOK4!#8-=3Pol!#8vE!sp&2!u>N1!#4|?!#;#E7!zFF3!#4Q73not!#@T<eqb_neq!#Q3Izext!#N4@:bv_extract!#rZ=N!#XWL6BvBase@le!}j%_to!#XU$!#4Du3zxb!s~wAzext!v5'!u=$!#O;~9b_add!#U~~t<sf_load_goal!#PJM6!sRHmsize!#RWp!u40?sf_install!u<$I!#TdC4core00K!sOJ!#acI9bvmap_se!wo}7s!#Q<&!#ZJ9trans!x0N3!ty~f_btgt!#:E}6zxb_wz!t0s!#sY-9case!$@ss!$-61;gzputc!t5w!#o#&6!t1%!#@h<ltb!#J&~4Case7c0!#F^s!vi2@gzsetparams!vn~e;!t6-!vV~!vV'9!#MY%!~6E!#pp/2!#P%;4neg!#;bs7ZBridgeBinr64_!#FP-!t9{6zr!t,$!#Nl7proj!#NN+4Bool!s'$=negb_true_iff!sG6>!sG$f!#Or$f!$:t~<zrd_keep_law!t6~<zri!t6~!t6+=gzfwrite!$P#w!#fw+!$#,r!}-$Gzio!}2&:h_vla_openK!t5~8vla_init!$J<t!$4`,!t4$peek!#8M<mul!#6$y8!y$'!wu~s;!wu%close!#Z;73and!#}D[>ms_svc_pending!#yaY!#zQ20!t\Z4!{bt!#W++;lift!to&!t1z:interp_eff!#v]D4exec!tWz8step_gen!#=V~!#=V%2!#A-$!}5;4la!$4%p!#|P6n!#xeI!#zF$:!t]~!#zF%ndi!#5Ks!#J;+8sz_facts!t2{Pro8zxb_byte".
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
  ltac2:(KReplay.run1z (kr_t_HarnessCase ()) [] "#,Z+p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000g001XS10p,2Stp,3ptrp,2DSp,2ISp,2Clp,4gopsp,5gfuelg0034p,8stack_ofp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,5wr_okOFg004WS11!t[&2Stg0056S12g005YS13g0067S14Q!s%1g006\S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g007AS1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag007cS1BQ1<!s%%g008AS1CQ1<O1Q1=g008a!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Mg00:>Q!ut$:jS1E!uk$!uc&FO1S1GQ1<O2!uG'!ug$HO1S1Ig00;OS1JfRg00;iS1Kg00<HS1LO1O2g00<gS1MQ1Bg00=AS1NfEg00=aS1O!t3$E!s+'!t<&PO1S1Q!s2%RO2Q!sM&!tS$SO1S1TO3g00>?S1U!y~@!y_%8GZ_STACK!yju6clientfSfRfQfNfMfKfJfPfOfIfHfGg00?bS1VQ1BfFfEO3S1WOOg00@Bf3O1g00AZ!u23fVfKO5f2Q!uR~!uRPVfUfTfQfP!uV$SfRfLfKfJQ!uM%IfHO3!uJ$C<S1X!sk%fWfVfUg00CWS1Yg00D7S1!u`&Q1BO2O1S1[fQfOfRO7Q1X!tD'!s_$TfUfSfQQ1YQ1Z!{=%!sX%\!sR&!t1&TfSg00DWS1]!vC5!uV5fMO6g00F8S1^Q1;g00F^S1_g00G;S1`Q1;fQO2S1ag00GeS1b!~]1!z7$cO1!s$%S1dO2O2S1e!u:+g00HCS1fQ!#5S;!#5/ifTfSfLfMOB!tD%IbS1g!y]4MO4!sE%KES1h!sE=LgS1ifSfQfNO3!s9%NJS1jQ10fSfKg00OgS1k!x]&JfIO3S1lO1!sf'QES1m!#4'&!s7$fS1ng00RBS1of0O2S1pg00R`S1qf0!~''4Q1:!vg%rO1S1s!vl%ti201xpB0120S1uQ1l!tb$!zK,WfTQ1e!te$S<S1v!tD$lO2S1wO5Q1XQ1qQ1ofKO2!s3$nQ1_fKQ1wO2fR!s:&qQ1wg00TWS1x!t\'!#4#%y!s6$E!s%-5!x_,zO1S1{O2S1|!t+-Q1_fR!}>-!#4]+!s%;r!sy'!s$,S1}O1S1~O2Q1a!t'&M!uQ$NQ1a!sw$8O1S20O2Q1oO3!tI$aQ1xQ!u%3FO1S21O1S22O1S23O1O2S24O2!s$?g00U4S25!#:%%0!},$Dg00VQS26O2S27g00W1S28g00XTS29!sQ$O1!{J6!#=r$4h!#=y,fNg00YmS2:g00ZJS2;!#:E&g00[kS2<Q1TfJO2S2=O3O9fUg00]RS2>!#5X~!#5XLYfXfWfV!#84%PfOg00_6S2?Q1_fLQ!zD&!|-$KfJO3S2@O2S2AO2!sB%g00_SS2BQ!uo,Q2=O3S2CO2O2Q2COMg00`0S2Dg00aJS2EfIQ1^Q1;!yy$`Q1;fRO2S2FQ!#4#$!tV$HfGfFfR!sO%fMO2fEfDfCfBfAf@f?f>!si+fL!y=$5O1!t?$!sW%LO2f=!sI'!t+$G!s4&!u1%!s?%v!~U$O2S2H!s;'g00bdS2IfYO1!sO,!|H26O1S2JO1S2K!{M&2S2L!uK,2FQ!#6a1!sT%M!{{+2N!t{,!|c1E!s21!s%+9!|i5!tJ,Of<f;f:f9OOf8!u?+cDQ1T!sG%Pf7g00dcS2QQ1<O1S2RfTg00eES2SQ10O1O7O7f0!#9w%!y+$Q1[fSfQfT!#:e0ZfYfWfXfVfTQ!#:U0ZfWfVQ!#:PIPO6!xt3TO2S2T!xt&S2UfRfU!t-$Q!#9p~!#9p&WfVfOfPOB!t?$!#9k4PO4!s@$h!s@<ifVfTfQO3!s4$jQ10fVfNQ!#9W'MfLO3S2V!#9W%Q!#9R%uQ2V!#8Y1ZfWQ2UfN!}6&2VO2S2W!#8T-N!#8T-NQ2WO2fU!#8T'2WQ!#7p3U!#7p1~O2Q2T!#7812TQ!#70/2TQ!#6`B!y2/[fZfX!y6$U!y22[!yh%!y2IQ!y25UO2S2X!y2+YfSfV!y2~!y22XfWfPfQ!y2<Q!y2<!s@'ifWfUfR!y2/WfO!y2,NfMO3S2Z!y25Z!y22[fXQ2YfO!y2'ZO2S2[!y2/O!y2/OQ2[O2fV!y2,[!y25V!y27X!y23X!y22X!y2BQ!#<e,27Q28Q!#<KRRQ2:!#9P/<Q1TfNO2S2\O3O9fYQ!#<7~!#<7N]f\!{e$W!#Js%SQ!#<2$P!#<2/OfNO3O2S2]O!#</%Q!#<&1\O3S2^!v]%^OMQ2DQ2EfM!{v3!~p$_!#;x&UfT!#L$$fV!#;G%QO2!#Nf$fF!#<$&!#;x+P!#;x5PO2fAQ!#;m+]O!#;m0!#:O-2If]O1O2Q!#;;/_Q!#:t%2O!#=9$f=OOf<Q2Pf;Q2RfXQ!#9a1!#3;%]f\fZf[fYfW!#3;1^f[fZ!#3;JT!#3;4XO2S2`!#3;'afVfY!#3;~!#3;0[fZfSfT!#3;;T!#3;;!s@'ifZfXfU!#3;-ZfR!#3;+QfPO3S2b!#3;4b!#3;1^f[Q2afR!z2'bO2S2c!#3;-R!#3;-RQ2cO2fY!#3;+c!#3;4Y!#3;6`!#3;2`!#3;1`!#3;B!xl+_f\f[!xlKU!xl5YO2S2d!xl+efWfZ!xl~!xl2\f[fTfU!xl<U!xl<!s@'i!{z$V!xl/[fS!xl,RfQO3S2f!xl5f!xl2_f\Q2efS!xl'fO2S2g!xl/S!xl/SQ2gO2fZ!xl,g!xl5Z!xl7d!xl3d!xl2d!xl@!#9#dV!#9#7RO2S2hO3O9f]!#9#~!#9#Oaf`f_!#59$!#H>%!#9#$T!#9#/SfR!#9#$iO!#9#9hO3S2j!v]%j!#9#'Q!{t3ZO2S2k!#9#&YfXfPfOfNfZ!#8N%UO2fM!#9;%!#9/%!#9#+T!#9#5TO2fE!#9#,iO!#9#0RO!#9#/a!#9#4k!#9#,!#OB%OOf@Q2Pf?Q2Rf\Q!#Kb6af^f]!~uKW!~u5[O2!u|,\!~o~!~o2_f^fWfX!~o<X!~o<!s@'if^f\fY!~o/^fV!~o,UfTO3S2l!~o5!#\Y2bf_!v53\O2S2m!v8'V!z&'lO2S2n!#31-V!#31-VQ2nO2f]!#31+n!#314]!#316m!#312m!#311m!#31@!w|~!w|/`f_fXfY!w|<Y!w|<!s@'if_f]fZ!w|/_fW!w|,VfUO3S2o!w|5o!w|2cf`!w|3]O2S2p!w|'W!w|'oO2S2q!w|/W!w|/WQ2qO2f^!w|,q!w|5^!w|7p!w|3p!w|2p!w|>!#8,dZ!#8,7VO2S2rO3O9fa!#8,~!#8,Oefdfcfb!~U$]f\f[!#8,%X!#8,/WfV!#8,$sO!#8,9rO3S2t!v]%t!#8,'U!xw3^O2S2u!xw']f\fTfSfRf^!#7T%Y!#_>%OfN!#85&!#8,+X!#8,5XO2fI!#8,,sO!#8,0VO!#8,/e!#8,4u!#8,,!#KO%OOfDQ2PfCQ2Rf`!#8,0!~,~!~,,bfafZf[!~,<\!~,<!s@'ifbf`f]!~,/bfZ!~,,YfXO3S2v!~,5v!~,2ffc!x43`O2S2w!x4'Z!y$'vO2S2x!~,/Z!~,/ZQ2xO2fa!~,,x!~,5a!~,7w!~,3w!~,2w!~,?!va9]!va<!s@'ifcfaf^!va/cf[!va,ZfYO3S2y!va5y!va2gfd!va3aO2S2z!va'[!va'yO2S2{!va/[!va/[Q2{O2fb!va,{!va5b!va7z!va3z!va2z!va<!#5fd^!#5f7ZO2S2|O3O9fe!#5f~!#5fOifhfgfffc!}:$`f_!#5f%\!#5f/[fZ!#5f$}O!#5f9|O3S2~!v]%~!#5f'Y!xu3bO2S30!xu'af`!#oN%b!#55%]!#Y+%!#o^'fN!#5f+\!#5f5\O2fM!#5f,}O!#5f0ZO!#5f/i!#5f330!#5f,!#H6%OOfHQ2PfGQ2Rfd!#5f2!|j5_!|j<`!|j+ffdfa!|j/ff^!|j,]f\O3S31!|j431!|j2jfg!vs3dO2S3!#Gd'^!wg&31O2S33!|j/^!|j/^Q33O2fe!|j+33!|j5e!|j632!|j232!|j132!|j=!vE9a!vE+gfefb!vE/gf_!vE,^f]O3S34!vE54!vE2kfh!vE3eO2S35!vE'_!vE'4O2S36!vE/_!vE/_Q36O2ff!vE,6!vE5f!vE75!vE35!vE25!vE:!#4/db!#4/7^O2S37O3O9fi!#4/~!#4/Omflfkfjfgff!#B{$!#4/%`!#4//_f^O3O2S38O!#4/837O3S39!v]$39!#4/']!xs3fO2S3:!xs'efd!#gF%f!#3V%a!#T4%!#gV'!#{3&!tb&!#4/3`O2fQ!#4/+!to%!#4/,^O!#4//m!#4/4:!#4/,!#D8%OOfLQ2PfKQ2Rfh!#4/2!|N5c!|N+jfhfe!|N/jfb!|N,af`O3S3;!|N5;!|N2nfk!vY3hO2S3<!vY'b!|N';O2S3=!|N/b!|N/bQ3=O2fi!|N,=!|N5i!|N7<!|N3<!|N2<!|N;!v%%kfiff!v%/kfc!v%,bfaO3S3>!v%5>!v%2ofl!v%3iO2S3?!v%'c!v%'>O2S3@!v%/c!v%/cQ3@O2fj!v%,@!v%5j!v%7?!v%3?!v%2?!v%8!#3Odf!#3O7bO2S3AO3O9fm!#3O~!#3OOqfpfofnfkfj!#@d$!#3O%d!#3O/cfb!#3O$BO!#3O9AO3S3!$/L$3C!#3O'a!xq3jO2S3D!xq'ifh!#an%j!~v&e!#OV%!#a~'!#rb&!tb&!#3O3dO2fU!#3O,BO!#3O0bO!#3O/q!#3O4D!#3O,!#Ay%OOfPQ2PfOQ2Rfl!#3O2ifmfkfh!|2/nff!|2,efdO3S3E!|25E!|22rfo!v?3lO2S3!$2['f!|2'EO2S3G!|2/f!|2/fQ3GO2fm!|2,G!|25m!|27F!|23F!|22F!|29!uq+ofg!uq,ffeO3S3H!uq5H!uq2sfp!uq3mO2S3I!uq'g!uq'HO2S3J!uq/g!uq/gQ3JO2fn!uq,J!uq5n!uq7I!uq3I!uq2I!uq6!~{ej!~{8fO2S3K!~{$q!~{~!~{Quftfsfrfofn!#?X$!~{&h!~{0gff!~{%LO!~{:KO3S3M!v]$3M!~{+e!xo3nO2S3N!xo'mfl!#\d%n!~J&i!#Lk%!#\t'!#l^&!tb&!~{4hO2fY!~{-LO!~{1fO!~{0u!~{5N!~{-!#@m%OOfTQ2PfSQ2Rfp!~{3!{z$qfi!{z,hfgO3!{w4!sB%ifhO3S3O!|'2vfs!v:3pO2S3P!v:'j!|''OO2S3Q!|'/j!|'/jQ3QO2fq!|',Q!|'5q!|'7P!|'3P!|'2P!|'7!uX5jfiO3S3R!uX2wft!uX3qO2S3S!uX'k!uX'RO2S3T!uX/k!uX/kQ3TO2fr!uX,T!uX5r!uX7S!uX3S!uX2S!uX4!~[en!~[8jO2S3U!~[$u!~[~!~[Qyfxfwfv!~_$qfpfo!~[&l!~[0kfj!~[%VO!~[:UO3S3W!v]$3W!~[+i!xm3rO2S3!$:r&!t?$!#YY$r!~&&m!#K?%!#Yi'!#g4&!tb&!~[4lO2f]!~[-VO!~[1jO!~[0y!~[5X!~[-!#?y%OOfXQ2PfWQ2Rft!~[3!{a1lfkO3!{^2zfw!uo3tO2S3Y!uo'n!v|0mfl!v|%Z!{g/n!{g/nQ3ZO2fu!{g,Z!{g5u!{g7Y!{g3Y!{g2Y!{g5!uB/{fx!uB3uO2S3[!uB'o!uB0nfm!uB%\!uB/o!uB/oQ3\O2fv!uB,\!uB5v!uB7[!uB3[!uB2[!uB2!~%er!~%8nO2S3]!~%$y!~%~!~%Q}f|f{fz!~,$uftfs!~%&p!wg0ofn!wg%^O!~%:]O3S3_!v]$3_!~%+m!xt3vO2S3!$9`&!t?$!#WS$v!}P&q!#Iq%!#Wc'!#cO&!tb&!~%4pO2fa!~%-^O!~%1nO!~%0}!~%5`!~%-!#?#%OOf\Q2Pf[Q2Rfx!$&|2!vY,z!uU3wO!#al'q!v_0pfoO3O2!{E/r!{E/r!sT0qfp!w5%aO2fy!{Y,a!{Y5y!{Y6!tZ%xO2S3b!{c3b!{c2b!{c3!tn+s!tn/s!tn0rfq!tn%cO2fz!tn,!$;C5z!tn<yO2S3!$5_23!$5_13!$5_0!}Qev!}Q8rO2S3e!}Q$}!}Q~!}QPp+01Bp+01Ap+01@f~!}^$yfxfw!}Z&t!w[0sfr!w[%fO!}Z:eO3S3g!}Z%g!}Z+q!{'3zO2S3h!{-'yfx!#U^%!{T&fu!#HP%!#Un'!#`z&!tb&!}Z4tO2fe!}Z-fO!}Z1r!}Z0!un$!}]5h!}]-!#>%%OOf`Q2Pf_Q2Rf|!#<`2!{'$u!{'/v!vN0uft!vN%iO2f}!{',i!{'5}!{'<|O2S3j!{'3j!{'2j!{'1!t_+w!t_0vfu!t_%kO2f~!t_,k!t_5~!t_<}O2S3l!t_3l!t_2l!t_-!|bez!|b8vO2S3mO3O9!x@$!|e~!|eTFp+01Ep+01Dp+01C!|o'}f|f{!|k&x!wb0wfv!wb%nO!|k:mO3S3o!|k%o!|k+u!|k3~O2S3!$47'}f|!#SN%~!|:&y!#F`%!#S^'!#^>&!tb&!|k4xO2fi!|k-nO!|k1v!|k4F!|k5p!|k-!#<k%OOfdQ2PfcQ2Rp+01A!|n3!{$$y!vD0xfwO3O2O2!sW$!{$+!sI/yfxO3O2!{94!#5D$!{<:!su&S3q!{?3q!{?2q!{?/!tL5zfy!tL<C!tL?BO2S3r!tL3r!tL2r!tL+!|ce~!|c8zO2S3s!|c'F!|c~!|cTJp+01!yw$Hp+01G!|m1!#:h,!|o&|!w`0{fz!|o%tO!|o:sO3S3u!|o%u!|o+y!|o2!t?$O2S3v!|r&!tK,!#Qk$!sG$!|J&}!#EZ%!#Q~'!#\>&!tn&!|{4|O2fm!|{-tO!|{1z!|{4J!|{5v!|{-!#<4%OOfhQ2Pfg!|{&E!#:k5!vK-|f{!{,<F!{,?EO2S3!$4{23!$4{13!$4{+g00fi!{/a!wF$!{28}O2S3xO3O9S3yp+01I!{5~!{5TMp+01Lp+01Kp!{D'!{:$!#932!{5%p!{@$!wk/~f}!{8%z!{8;xO3S3{!{8%{OMS3|!#3=1!v5'3|O6!{V&|!{V6FO2S3}!{V-!tl%!#D^$!sG$!s[%p!#6E$!#Z[%!{_+!sx+!u:&!{\3!s=$O2fp!{_-z!{_2}!{_4M!{_5}!{_-!#:~%OO!#{]+O!$x%0E!$x594Q21O1S3~!$xq%40!s/'!s,&2!$xB+S43O2S44fj!|g&H!|g,!wN%!%5y~!%5yNp!z15!#6E+!z+,!#6c+!#6T,!z/%!wm$f0O3OO!#h:$!sV+B!#h@'!sU$f1!#hC&!#]'/!sP$f2!#]-$n!x}&D!{9/!tE$f3!#=y+KO2!#4I1!sZ$f4!#4L'g00hJS45!{7$5!#3PdH!#3P75O2S46!#;\&O!#3M~!#3MRSp+01!z9$Qp+01Pp!#3a9I!#3M+F!vo3Ef5O!{-$7!#3P946O3S48!|j$48OM!#34&p!#;2+!#37/LO2S49!#37%S4:!tY1!#=A,!sS$!~d,GO2S4;!#GO&!#QD'!#3F-F!#3F-S4<!sc,FO2S4=fv!#3L+!uF%!#3L,5!#3L3SO1O2S4>!#3O/49!#3O%S4?Q2O!#4x&OOfqQ44fp!~J&N!#<3,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5f}!#33~!#33R!#:9;!#BR+!#Bk+!#B\-!#:<%Q1Y!yS$!#360!sY$A!#36/@!sP-!#3<8A!sH-!#3B,C!{-3B!sN-!#3H%J!#3H7C!sO/!#3N&icS4@!#3N3g00kHS4A!#3SC!%:/$Q1BO2S4B!s`%lcS4C!#45E!#4-+GQ1oO8Q4B!su+!se'Q27O2f0g00nB!t[E!tM$o\S4DQ1DQ26f1g010<S4EO4O7i262x0i271fi281zn2001126000120127128!%@o%4F!#5K$N!#5K~!#5KR!#5F1Op!#5F5p!#7t$!#5K&E!#9<3!xr/S4GO2S4H!sK'!s@&2S4IO2!s5+MO6!#5K%B!#5K5KO2S4J!#5K'!tY2!#_K&!sP$Q4=!#590!#hn&!t{,!#5;-!#5x,EO2S4Mfu!#5;,!u0$!$MK&4IO2S4O!#5:/R!u@%P!#5:0J!#5:'QQ2O!#C2&OOS4RfpQ44fo!#5=%M!#5=&g010\S4SQ1H!tn$E!#At8!%;7/4!s87!s>/4Q3~O1S4T!#B/&U!#B<-VO1!s$AS4Wg011?S4XQ1HQ4WO2O3S4Yg0122g012^Q4SQ1GQ1OQ22O1S4ZQ4X!s7&!t,$2O3!sI'o!sA-U!sA-3Q1QO1S4[!#Dr/23!tS,\Q4XQ4[Q4\!tN%]O4S4^!sU$6O1S4_Q2Dg013PS4`Q1<Q!s+@g014=!%=t$4ag014jS4bQ1<fqO2Q4aO4Q!s5%xO2S4c!s8/~O2S4d!sr'a!s<%Q4O!s^&S4e!sQ'!z[$O2S4f!tN1!sZ+M!t:1|O2S4g!sL32!t$,hO4!t&/BO2S4i!uX7!sb&fv!sa+j!tB'=O2S4k!t34L!sP+l!t1/AO2S4m!u592G!sZ+n!t>&zO2S4o!tT3s!sN+pO4!u9$2R!wd=!s\'w!s\+q!t^,!~^$r!vg4P!sR&!u1/!}[$s!t&9u!t&+t!s8&{O2S4u!sN3t!sN+v!t',Q4KO2!u0>Q4L!xF1}O2S4w!sL4Q!u'6@O2S4x!s}:N!s}1yO2S4y!u%3r!u%+z!w3%O4fpQ26!{Z%5LS4{Q1;Q!#4m'1oO2S4|O3S4}!s9'!%Qn1E!#3c/!#Ni&!}M'~!s1+50O2S51!sl7EQ42O1S5!#O='S53O2S54n010!s#$20000S55!#5i4O7g0169S56Q1=Q1IO1S57!ud$IQ4YO2S58O2Q1MQ5!sO$SS59Q10Q44O2Q58O3dS5:Q56Q26Q4EO2S5;Q1MQ26g017US5<Q4YO1Q4E!sP$=Q!t5&Zg018US5>!#?T$5?O1S5@Q4bQ5?Q4DQ!s?$Q4^Q4_O4O2S5A!tS&@g019AS5B!s~%5A!s~$Cg01:2S5D!wN%;TS5Eg01<\S5FQ2D!{u=!s+%zQ4y!xj&xQ!#3h$r!y<4k!sH&wQ!#302CO2S5G!sW1!|d&Q4;O2Q!~T%!#3R'nQ4uQ!{Z%!}dE!#5t$S5H!t>,LO2S5I!{#4>!{X-!#5j'jQ4gQ4t!|n/:!|nB<!{o+!#7-4?!t2-!#4g9!#Kt,!#N^,!#FV0!t0+oQ!#4d&O4fqf0!#K`72i291ypB0129!|z%Q!|u'g01=cS5JO3g01>HS5K!s>$4g01>mS5LQ4[!s7$]O3O3S5MQ!sG'!#?S&_O2S5NO3S5O!|;-101Q55g01?XS5PQ4}Q43Q50Q53Q4_Q4[Q4]!{0$BQ!}L%Q!s4'!},$RO9O4Q4}Q26!|$%f!sK$S!|#%Q4}f0O3S5T!sF$TQ!#UQ6!#H|F4B!sP$!#HlPK!#Hl%!#G:%R!#G:~!#G:RVp+01Up+01Tp!#Un&!#GD+Np!#Un'!#G:+I!z#3H!z#,S5UO2S5VO2S5W!#E,$5X!#G0-S5Y!~{Ft!|P$aO4Q5G!~{$S5Z!}B,NO2S5[!{p>p!#;s%5\O2S5]!~+&^!|M$!#3N1FO2S5_!}R:o!s`&`!t'3JO2S5aO2S5bQ!#?E0EO2S5c!sj'n!~-$qO4O4S5d!#4#Du!t?&e!sw,OO2S5f!~O9!#Hw$VO1O2S5g!#<k5MO2S5h!t54!#6w$S5iQ4xQ5H!#4W,!#Kf4!tN$j!#Kf&5k!#4w@!#KU-I!#KU+S5lO2S5m!#42'i!s_;Q5j!#K$&5n!uH6DO2S5o!tK?5V!#5B,wQ4j!#5@$S5pO4S5qft!#4}$f1Q51Q!#=E4rfs!#5e%Q!#ZG0:1KpB112:f1!#3['g01A>S5sO3g01A^S5t!#;S$B<S5uQ5Jg01C_S5vQ13Q14Q1PO1S5wO1S5xQ4SQ5x!#J\%!s/$O2O3S5yO2S5zO2!uG$MQ1<f0Q4|O3i2;1bpB012;S5{Q!t8$!wu-oQ5!#rD$5{Q5!#7U$|!#]]+!x>&!s:$S5|!sR&g01DGS5}!sd+6g01F1S5~g01FYS60Q5JQ5L!tm$;Q5yO3O3S61g01GES62!sD$x!s>%6!t{%Q61Q4|Q1<eO3Q!#Xf$5YQ!w<$51!vx5Q!#O}8EQ!#O?&!#B9%63Q!#Nh$63!vD$64g01HjS65Q60!#Ni,!sR$6!#NN%66!#Nd7!w-$Q5yO4S67Q4_!#4=85ZQ!#3i'5^!#<y&|O2S68!#3K&5_Q!~3'5pO4!$OG+!#OU,!#D{,69O2S6:!yv7S6;Q56Q!#D3'64O2S6<!#D3&Q!#D-$51O2Q6<O3dQ!#Cx&Q5<Q64!#Cs&!sj$!#CX3!u\$O!sx$=!#CX&Q5B!s^%6=O3dg01IVS6>!yi$<Q5EQ!#CIGj!|n$aO4Q5o!#CI$5!#O~35b!}@&b!{1$O2S6?!#7'3GO2S6@!wF1e!#6r2K!~s$6A!#6o$!#7Z+n!#4s+!#6_D!#9L$S6B!tK,PO2S6C!sJ-!#6_3W!#s}%!#4:%!y-,`Q4mQ5i!#6>?!t,$!$f~&!#6;LJ!#6;,6E!#5$+!#Fr+!#6836!$fV&!ty-c!t8@!#=]0I!#=],6FO2S6!w^$H!#Eq-qO!#Dg&uQ6:ft!{1&R!#Dh0<1tpB012!~m&f0O5g01K8S6I!~p&6;g01LVS6J!#~/&!#9%%2IQ1KQ1L!|@%KO2S6LQ2?Q6L!sA$L!v/%MO3!s^&5lQ2?Q5l!#O\$6NO3g01MAS6O!s|$B!sM%O1Q1Bf0!#b{$!s9-Q1Bg01Mf!s9%f1f0O3S6PO1!#Fw$!#cS%6QQ6LQ5lg01NDS6R!t$'!s%/_!t/0!s19_!sS&56!tF%NjS6S!tT+OMS6TQ1_!tT$2O4O2i2=1m!sc$=i2>1n!s1$>S6Up!#aU&I!sr%!s1$O2Q6K!yL'g01P1S6VQ11!ts,2!v}%!tk91!#Gu%2If0O1O2!ur'W!wV'!t%'!sN&!z]-XO<OBS6YQ6MQ6NQ!v?82?!v?E!sJ$!v?+Q!v:'Q6TQ2?!v5,!v0%!v'%!w_%Q6Y!y4'Q1oQ!umN6WQ1LQ1o!uK'!y[$ZO<OBO<g01PVS6[Q!#ef$V!zW+2Q1n!#BZ+!v$/\Q6O!tJ'J!tD$ng01Q=S6]!si%!s\,!w4'!s6&O2!w-46XO<frO4Q6\g01Q_S6^!#4<%Q1nQ1o!#4L-g01RDS6!#3A&R!tr%1op!#o3&!sW$1RO2S6`!s4'Np!#vF$RO2O2!&<d$!s+%g01S5Q1yQ1{O2S6a!$EL$Q1yO2S6b!se'{!#p3%oQ1|!sf'S6c!s/'d!sN'!s\$eg01S]S6fg01T9!t&%f1O3pB0000i2?2Ha!wZ$?S6gQ6eQ6f!sf'|!tk-!sF$hf1Q56g01T]g01UC!t4'O2Q6beO1S6iQ6c!wK$Yg01UdS6jO1Q1CQ6j!|%$VPS6k!~O$O2S6lg01VnS6m!~t$g01WLS6ng01X0S6o!s;'X[S6pg01Y:S6qQ6qg01YZS6rg01Z:S6s!}{%ZeS6t!s1%[HS6u!tS$5O2S6vg01[kS6wQ!|K1xO3S6yg01\NS6zg01]5S6{!{]$yQ!sT&!zT$|O3O4g01]XS6}O7g01^8Q!tn&Q6rO2S6~g01^Zf0f2!#[d%5s!#>/$26g01_Lf0f2O2Q5s!#>2$`8!t+%f1O3O4S70i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x!#6'$!$-4$!#7r%!&4{%!uY%71Q2?Q71!#BY%!x4$Cf0p+01PO1i2D7__arith!s|$Di2E6__sat9!s6$Ei2F!s6%8!s6$F!s<'G7!s<$10!s7$Gi2H4cstr!s4$Hi2I3HK!sA%IO4!#9[3g01`WS72Q1BQ5UO2!tw%3!tw$3Q2IQ!sA%!#r0'!#lE$e!#9k&WQ5XO3S74eQ74g01a7S75!t0,JQ6GO2S7!~A%!#Vc~!#Vc+M!#Vc0T!#Vc~!#VcRXp+01Wp!#Vm/!#w36Nf0!#V&+!#EWEqQ4d!#AM%c!#EW$!#CO+!#A#&6A!sH%!#I,+!#D$'HO2S77!sW0!#DG&!#EM+L!#B-$lO4Q!#Ey+n!#D#+!#EJD!#GJ$S78!tH,QO2S79!#Bt8!#7|$X!#EJ1!#H#&5eQ4iQ5`!#EJ?!t,$:!#EJS!#>|'!#Ds,Q5o!sY;Q7:!#EG4_!t5@!#EG0J!#c#9!#IE+O4fvQ6:fu!#E>%S!$Do-pB0128g01aSS7;!yy6!#]h+!z'8p!$4b5Q6F!tc'!#<+%!$AS7p!$]V-!#}%%Q6H!$sH'uf!{^%f9fpfoQ!#?&'W!#?&6W!#?&/7<!#?&4Q!#>}$W!sW-!#>}-W!#>}<sO4S7=Q7<Q!#>{$X!#>{1!y}$S7>Q6!xp'RO2S7?!#>|+KO2Q!#>q1M!#>q5S7@Q6aQ6dQ6gQ6hQ!#<q%YQ!#<i1c=S7A!#:R%!#<_'c[S7B!#:j+pQ6q!s%$rQ6n!s=9sQ1BQ6|g01d?S7CQ6|O4Q6}O7!sXGfS7D!#<I&sO2S7E!sc&O7Q6~Q7!#9,$@!#;:$!#;1$!$KU&oQ1o!#A,+sO2O2f!sU%D!#:6$!#:B-!#:7$!#:/$!#:$%YQ2?Q76Q4IO2f0O6i2J1!sB%JO4OBi2K3sf!s_%K!{F$:!#\Z'Q4EO3g01eMS7F!#i7~!#i74J!#9R0Q!#9R~!#9RR!~H7!~>8!#i7+H!#472G!$1K/7GO2Q!$184!#:+Cv!#f>&Q4i!#X]%h!#5d=!tX$!#5L/!#\E&!#Tc05iQ5]!#XC%!#72'n!#ca-!#9w85`!#WP+!#9Y7U!#9Y1!#u4&5H!#UA+!#9Y;NO2S7H!#9YSH!#9Y6!#u++!#9Y4H!#9Y4G!t5?7G!s~-!#w+&O4O4fsQ54fr!#9?%P!#fZ-Q75!#GS$Q26Q26p-0f0Q6fg01elS7In0112;!#gH&i2L1e!}Q$Lg01fIQ4Ef0O6Q7IQ7FQ7If0O2!~/&!#Q`$:!sf&1!#u:$f0O1!sF$:i2M2b!#3C$MOBQ!$JllG!$Jl6!$9T,7J!$Jr&!$<M~!$<M~?Q!$;{'!$JQ07JO3S7K!xr$7K!}o+!$9R:O7O3!x;%!#L3$!wx%3!s+$4!s+$!#IL$!t+&!$GN~!$GNQ!#@V1!vA,!$Se+!#5R+!#@M,!$Ed/V!#^3'!$GU0!s`$E!$GU/!s_&f2f1!sT$!$GY8E!sL&3!$Sw$!$G]-G!#6s2F!sR&4f!sP$O!$Ga%NO!$Ga6G!sS&5f4!sS%!$Ge%1fe!tR%f6f5g01g!&l^$u!v$$!sZ&6f5O3S7Lf2O5O5!sR$O1g01gh!ue&!y&$J!ue0I!sb&7f6!ue%S7M!#B8'1^Q1>f7O2S7Ng01iFQ6EO1S7Of4Q56Q1@g01j]Q1?Q7Mg01k;!#5K'!$Ip$!#Bo27>Q7?Q!#AwFQ!#Ar1!#@|BQ7CQ6x!#AQ'!#@j:!#@g$!#7?&!#@_N!#sr%7OO2O;Q1MQ1=!|<$?O1S7PO1S7Qg01k[S7R!w3'Q7O!#G+'4Q4bQ7P!w3$?Q7NQ1Y!sb&S!y$$3Q!#gG'!#g?%K!#TH$!wD%TO1S7UO1S7VO1S7WQ1_Q2IQ!s>%X!#\h$7Y!#gR'1_Q1_Q7!%{5,S7Z!s3/[Q!sT$!#gbF6QQ7WQ7[!#bKQ7V!sZ-!s]+K!s]+Q7!#47$0S7\g01l`S7]Q7UQ7Z!s[<7\Q7]Q7TQ7X!#J4%7XO2O<O<O<Q7YQ7Y!s='YO2O<!#KS+X!#KS6X!#KS0^!#KS;X!sW-!#KS-X!#KS<tO4Q7^!{_&Y!#KP1!&^o$6^!xN&9O2S7_!sJ-Q7_!sH%_p!#KI'!#Kl+M!#Kl4O!#Kl5!|p7B!|s46l!|nJtQ!#`5%xO3Q6z!s7'v!#J{&!z>$`O3S7a!}:B!#_%4Q7!wO-!#_9%!sv$b!#_%+!#]?'f?O2O1!#??%!}o<i2N5cstr!tN%N!}~/!#^a'!#^9+!#TT,VQ1Bf8f7O3O3S7cO2O1!|8$!#^N&!#7S$7c!tw$!$^3%7O2!#ek$3S7deQ7d!z7,Y!z77Y!z71e!z7<Y!sW-!z7/Y!z7=uO4Q7e!z7&Z!z72Z!z71:O2S7f!z70f!z7-N!z72N!z75P!z7fg01mDS7g!#RsVQ7CQ6v!z/&S7hQ2QQ6qO1Q7hO8!z?Fp!uD%f!wN$i!#kA,!z00@O2O1f5!#Fk%!#8{@!z%0!vJ'!y<$8O2O2S7jeQ7jQ!$^F5!#R2|Of:!#R1,V!#G/~!#G/RZ!{5$p!#dg/!#]b7!#R1+M!#Ag2L!}l&:f9O3S7k!#R8$lO!$k0%f9O2O2f9!$\K,J!#OL5SO2S7!&C\&S7n!tN1!#H\$p!#EF&S!#R6+NO2S7!|-$!#^x6!to$!#^}&!#P,/M!#P,-S7p!sx,MO2S7qf}!$\p+7lO2S7r!#b9/7k!s_%s!#RG/!~@$S7t!$\x/7m!$8v&7uQ2O!$^U&OOfxQ44fw!#JI%U!$3q+Y!$LJ$!#U`D5iQ4m!#hD%@!#Q]27sO!$:44RO2S7v!#R687!$Yv'5c!#i9'f!#Sw9!#j,$S7w!sc'oO2S7x!$?K%!$UR'nQ5GQ5eO!#i6Gx!sz&y!t~,!y-$z!tx4t!uQ,!#iT'78Q5oQ6B!#VL,7n!#V/@7p!uh+_!sB4u!t2-7!sf:!$UH&!#jI+O4O4fx!$KO/7sQ4|O3S7{!$=_77|!xr5O7Q5:Q5=Q5CQ5DQ!$5AL5`Q4i!ta%!u',!#j:;f;f:O3S7}!z]%~!uh-z!uh37x!vH,!y2&!$Re0!w}'!|Y,OO!#o8'!y^,n!wl,!y$E!{C%S80!y$,TO2S81!uQ9!}<%[O!#\]/!{U+7wQ5cQ78O!#\]>!t,$2!#\]SN!#\]6!}J5!t>+82!#\]3!$^o9!w|5!#4n$7}!#o30!|v-O4fyf0fx!yl&V!$5J-pB!$S/37sQ5JO3Q5MQ!$RF37|Q5PQ7{!$RA6QQ!$R'%7{Q26Q!$Qy+!s|%~!{\$f0O3!t<$!sA-!zF5=f<!uD%!sZ,!#hF~!#hF3Sf>!#=:,Z!#=:~!#=:R^p+01]p+01\!{C$p!#{,9T!#=:+Q!yD3!#RV$Bf>f=O3S83O3O2S84!#=:'=O2O2f=!#hMH78Q5!$k\&r!zk?8!x@$S85!#9~5VO2S86!{W>!u>$!{D,4s!#i''[!}J95G!#32%7!sm3R!#45+!#jF+nQ6@Q7y!#45G5!$Se%8!#|G,W!~z,!#426^!#420!s]+UO2S89!un4!#7Y$S8:Q77Q80!#4P?WO2S8;!#4PSQ!#j/7!$T^91_Q8;!#j/4I!t5?84!#4;,_Q7w!#4;'|Q5rf{!#4<%Y!#dA-!$Q^2!~}:<f;!~}-S8<Q5sO3Q6Z!#O}&oQ5!s?$=dS8>Q8=Q5tQ1BQ5|!sD$!$3]%mhS8?!$Pn%!t25?f>!{}%@!zt%Af0O2S8B!t9$!#~@$f1Q1of0O!#4|&!st+!{I$1oO2S8C!ti%!$0s$8A!tN+Q8?f0!sJ&D!sz/0Q1NQ8@!'>G,:!#El%8Eg01nEQ8@O1S8F!tE/8E!sq&G!t=%1!#ZH$X!t:,1!u5%H!sF&MQ!#e%&S8I!#|7%8JQ6P!sX,2f1O2S8K!sX$S8L!#P^%8L!sd&3f2O3S8M!$<h'on!t4%f1n20!#9,&12!s-%!#\y$!$A3&!tn%8J!x^$=!s+$>!up%!wI/Af@!#eH$!'B[@!s%~!s%:}!$U:-!s$wS8NO2S8O!$;&%S8P!{@&!s9$O3S8QQ!#|z~!#|z6WfB!#;Z,^!#;Z~!#;ZRbp+01ap+01`p+0!#56$!#;d+!#R4,!#;Z+U!#;Z2T!z3&BfAO3S8!&tl$8S!#;Z'AO2S8TO2fA!#;]H8:Q4s!#5T%!#6T:!#;]$RO2S8U!#8m7ZO2S8V!#6d=p!#9:&W!#6i'h!#;`&!#O>2!se'6@!#9T%X!sp3VO2S8YO2S8Z!#;f$!$89+nQ4rQ88!#;fG77!t/&[!u@,[O2S8\!u~9!#;i$b!#;i9Y!#:r2aQ5_!t/&]!#9z,a!#?m&S8^!#;w?!tY$_!#;wSU!#Uy/8`!w7+!$$z91_Q8_!#;z3!$=~4!#;z/S!#<z/87!#;z&p+01AQ51p!%ZO$Rp+01]!$#121BQ8U!#9X%1BQ1Nf0Q8N!#:%$!#9U,_Q8!&{^,S8ag020N!{b+!$d@%BQ1NQ8a!sg,!t0&1N!#eA+BO2S8b!sr/c!sV&!tR&!#;%$!tJ,8cg0224Q!sN$!#en+c!#en6c!#en/8d!#en;c!sW-!#en-c!#en;!vd$O4S8eQ8d!#et%d!#et1d!tE%fQ6_!ug,DO2S8g!te/h!ug&!s`$8h!s1,!s<,!vP/F!#:m%!#j{$8!y3$!#f,0!z&$X!$:m$8i!#fn+X!#fn4Z!$:m68j!#fq9BQ1VQ6jg022WS8kg023CS8lQ1Bg023lS8m!s1%4!yY%b!uY+ng0256S8o!s>$K!wr+1S8pO2O3Q!sk$Q!sF,!$^&$8q!s9'LO2S8rO3O3g025_S8sO2!#hQ&O3!$<R+26KS8t!sr$!#o6$kQ1Bf!||$uf2!#yy&O4f!#z,'O4!#p?'!#i%9!#hT-!#iKV!$Rg$6O2S8vQ6zQ!#p_+!s}_8vQ7Dg026iQ1BQ7`Q13Q1zO1O3!t+4B!#kP[y!$?@HyQ!$?;'!zN$!$?8&O8O8!#k}Bi2O4__x!#VD$!#z['p!#E6&Q1_f1!#sD$8wO3Q1qf!&dq0oQ1_f3!|^/xO2Q1qQ8x!|'6!#m$-!s+$Of0!#=]2]Q2!#Dc$2HfAfBfEO5!#m>@i2P!$T>%!#ts$P!#mI-!#5d,8c!#5\$!#4c'd!#4c6d!#4c0y!#4c;d!sW-!#4c-d!#4c?AO4S8zQ8y!#4c%e!#4c1e!tE%{Q8iQ!~g7p-0!tZ$!#r]1!}'/!|h&f1Q6l!|yQ!#zQF!|]%PO2S8|!#z\+|!|bg!{\%8!sr3g027L!s]7f3O6!{HGQ4__p!$%S$Q!v^'!y$$!$[_$3Q7if3!z_:Qf0Q7IQ2Hf7fAO4!zHA!z7/!s+$:!s+%!#u@%!s4%J!s@/!s8'!$H=,8<Q4EO3Q!#RU9Q8B!sF$!#Qw9C!sc%!#Qd5D!s]/0Q8EQ!#Q8-G!s^%1!#Q,1H!$Iq%280S8}Q8IO1!#:D&~Q8}Q6PO!#UA&8K!sR$S9!#;O&90Q8}Q8M!sY'g028I!#PoC!$o`%!tX&8~!wL$9!s+$0Q8P!sy$QO1!%#l%5uQ8WQ5vQ!%$d+!}#&!%$i%!#Cw'3S91O2S92O!%$n'!%K9%93Q1=Q7PQ93Q!$32'^f0!$3101<g028jS94Q1>Q1;g029US95!s1%:>S96Q1>g02:\S97f0O1O4O3S98O2S99Q2Ri2R2bsn101!ug%21112R00!t'+;\S9:Q1^Q1>fCO2O1S9;O2S9<!w|&;S9=!%&[1p+01UQ9!#Ev$!sD%7QQ!$5/-!su%BO2S9>Q7SO3S9?O2Q7QQ1MQ!up-f0Q!tt$!tn69<O3i2S1o!tT$S!tQ&9:Q9>O1S9@!vm&93Q6?Q!t|,Q56Q93!#GC%9@O2S9AO2Q!v^'Q!vY$Q!vT$Q97Q9?!vP%g02=4!t%$O6!wU,]Q8`!wV,f:!'AS3Q8WO2!v$'5}!v7-6!%=[%8W!%+~+91O3S9BO3S9Cg02>Z!sD$x!s>$!{z%93g02@@!tM+9C!#7y'7PQ9!%[s$RS9DO5S9EQ9A!$-Q%93Q!s5$Q93!%,^+!#U6~!#U6,XfC!#U6,_!#U6~!#U6Rcp!#U;4!#iy1!#U;$!#U6+V!#>W2U!#U6%Cf!x#$FO3O2S9GO2Q8bO2fBOMO6S9H!#R6<!s+$87Q4f!#Pt$9IQ!%&\:!tI%9F!#Oa/S9JQ!#R`+!s]'8Z!st&KQ5[!#Th'!#vl0!#SN&!#TW+WO2O2S9L!#TT%!#U?'nQ5IQ!#R]$S9M!#vND!#WG$S9N!#Su+\O2S9O!uN9!#Mn,!#R0+!#WF'8XQ5hQ8]!tL%P!#T-;!t0$Q!#T-'S9R!tl:!#T13V!#i&6!#YT;_Q9Q!#T-0S9S!#W{/!s]79GO2S9T!#T4'!#XD$S9U!uM%V!#T:$BQ5!#TB%!#T:$^!%8#A!s%+!%`c7!%T>&5wO1O1S9W!#aF39X!s95Y!%8i%9Y!#:?$Zg02Afg02BRQ4E!%8M%!%8c'1OQ!sk$!sQ$[!%91,KO1S9\!sL-!%2T$3Q91O5S9]!$,P;!{6/9KQ9<!z}$S9^!{$%!z>'9VO4S9!x-$!%g,'!%8v,!%VF+O2S9`!vs8O7S9aQ!%8v-9ZO2S9bO!%8v14O2Q9b!%8v29Z!%8v@!uZ$O4O2S9cO!%8v,!s^$9cO3dg02C>Q10!t_'!tl%!#8h%YQ9BO3!#8/'9DQ9;Q!$'%$1Zg02DgS9dQ1AO2Q4DQ!s1$g02EPg02F9!w;$<Q9[f0!}`=!|m%8Q4r!{,&eQ!$q;:!#j^-DfCO3S9f!#45/Q!~;,!sf'9L!s}&g!|[$!#42$!$&2+!xO%N!#422X!}s%h!#42%!#4a'n!~d/i!#42D!#6M&j!#42+]O2S9k!uW9!#M=,!#42,!zF'8[Q5[Q8X!tL%l!#42;!t0$m!#42,n!tl:!#423W!#426!#8W;_Q9m!#422o!#er5!x3<!#5M$9!&q,$9p!#5M,!#87$S9!%M{$9rO4O5p+01C!zV&54Q5NO3!}-%2R!sC%_!%3N'0!$2a%9aO2S9sf0g02FiQ9sO1O;!#?`%9HQ!}o'!}P:!%FF;!#501!#5H2!#5`4E!s%4z!#5G2t!s3/u!sD1O1S9v!s95w!#5z&w!#5O$xQ!%G`-!%oC-!sd$!%G],OQ3~!#J#$!sF&u!sF,!#J9$9tO1S9y!#JJ%9!$JQ$9zO4S9{!$<]A!#>z>_Q9G!+/m&5!u<%|O2S9}O2S9~!{Z0!#6i-S:0!#6l':1!#6l8!wB-4!vA':!#6~-:3!#6~9!#6{0xO2S:4!#6{19`O2Q:4!#6{3x!#6{A{!#6{&:5!#6{/xO1Q:5O3dQ!%HnL!#5o16?!}%%:6!#5N-9g!w7&!#MF'D!%/N$!#:^$:7!#5T$!#4j&9r!#>1$CQ:!|[+!|Y$!$5]3<Q5~Q60Q9T!#JJ,zO3O3S:8Q9~g02HJS:9Q1<Q:8!#4D1Q9TO2Q9|!~@$9~Q62!sn$x!sh$Q5}Q9G!sD%6O5!}U,!xX'!x#:!}UC4!s;=EQ!+FX$S::!|e4:;!s95<!|x&:<!{n$:=Q!%QZ2M!|]/!si$!|},!#?g-!t?$!|x-!|p'!$TC%:>O4S:?!|p0!{b%!xM&PQ!#E$OyO2O2S:@!#D~,!#DU&!#C{$O4S:A!|_9EQ!|M,S:BO2S:C!|PG:=O2S:D!|P2:3O2Q:D!|P3:=!|PA!v&$!|P%E!|P/!s^$:E!|P`!#4H2p!zB$S:F!#<l,S:GQ9OQ!|F/S:H!wW-lQ!#<M1:6Q6CQ!#;O&!#:`$!|s+C!|sI8Y!|s,:>!|s%IQ:@Q!|n&!+Ab2Q8YO!$Zw%2Q:@Q62!si$x!sc$!#UJ%!x|&!|p1!xi&!xG:!|p4!#:u-!#Iu4!s%F2!yh-J!|v3!s$,S:K!s95L!};'L!|9%Mg02Hh!%[P3OQ!sc$!&'6,EQ1S!si%N!sE$JO1S:OQ4XQ:NQ:O!st%PO2S:Q!}/&!v6'6:!{W:S:R!{Z1MO2S:S!{Z3CO2Q:S!{Z4M!{ZBQ!{Z+T!{Z0MO1Q:T!s^$!$LV6!zVA!#3/=W!#o,$:U!#C{/!{%1S:!#P+%!%Ck%!{'=9!#C&%:CQ5LQ:N!s2$PO3O3Q6:g02ITQ:BQ69!wD$P!#m7%69O2O5O4Q!%VK$9HQ:R!#``-fC!#b{$!#[v~!#[v,YfD!#[v,`!#[v~!#[vRdp!#[{4!$Fv6Z!#[v+WQ9pO!$1b&CO2S:WO2S:XfC!%Bo:!#5L$!ya&gQ!%`l+!#>z,!y#+!|5&!y$7!%=e$;Q!$#s28f!#~K%W!#~K$:Y!#~K+W!#~K4Y!#~K6:Z!#~K@Q8k!#}T&m!s+$nQ8qO3Q8rO3Q!#}=8!#s3&u!#ry-S:[!#r|`!#rv$!#Fp%2S:\!#|Z8!skAv!$o1+:\!#zq%9|O2!#|D'!#rKB!s+$!$vB/f1Q7b!$A#'1Q1_f!#C'%3!#z+F\Q1l!$?i$!yn$IO2fAO3!tA$!$zDH!#yr%bQ9}!#qN':WQ!%Mt~!%Mt0ZfE!~D-a!~D~!~DTep!~I5!|?$!~I3!~D,X!wg3W!#Xy%EfD!%&}$S:]O2Q8gO2S:^fD!%NLF8^Q5I!#8a$!#U,+!#9:/f0!#Yw/k!#9e29h!#bK%!sY-!%iq%!#3Y%!#c90!#Xz&!sQ%!~\$!#FC$_!#Z'$!#ZZ+n!#X]+!#Z$D!#\L%:!%~4%!vi$O2S:a!uK8!$#Y-!#\L59NQ5fQ8[O!$<9>!t,$b!$<9S!%%X$!#<x+!#F0=:b!$<13!$bj4!sZ/:]O2S:c!#J+'!#]b&!#Ex&D!#7q%C!#7q%`!#7q38!#|e%1_!}a$yO2S:d!#3X'!zHD!%Bq,3S:e!xG%f!{&-f0!z`&!#|~&Q!%mc1WQ2IQ8pO1S:!{-$h!#;,-!%,@%2!#;-%O1S:i!#G='iO2S:j!%,N':UQ!s4$!%,-I:hQ:UQ!%m=^!%lP$W!tx%!%lP'WO2Q:gQ1y!%-2Q8pQ1y!#As%!uX$<OBQ:jQ:j!s;&:jO2O<Q!$/x28{!$|D+EO2S:k!$|D-:kO!$|D+Y!$|D1Y!#=/4[!$|DL!$0h4!#<F,!#;B?7aQ6zQ!%dm%!%'S'!#;Q&7`O3O3Q:\!$8n+!#;NQQ7b!y[%f0Q8wO2f1O!%cX'!#;C'!yn+KO2!#jB$_!$|TT!%c:1W!%'_5V!#iV&!|91l!#Zd%:j!%'g,!{\'!|{$!sI$2S:m!{w/:dO2Q:WO2O3eQ9pf;!$7Y':mQ:X!#<e+fQ!#<e~!#<e0[fF!#<e,b!#<e~!#<eRfp!#<j4!$S=+!#<j,f0fE!#<-G]Q5!#;G%!$wA4!#7o%v!}B&!#7n-!#:6+!sY':_!#<64F!#<6/!$gI0:!&:>3!+$\$!#<3$!$Qr,!#:h'!$fZDI!tQ-!v4$O!$fW?f!#<,1!#>Z&9jQ6CQ9N!#<,?_O2S:n!#<,SY!#<,2v!sT;Q:n!#<,3!#rw1!#ny@XQ1W!$s^1!#?v+!#<?$E!#<?%D!#<?%a!#<?5!%cl$!#Cw6!$ZT1!#OL7p!$Z^+:efDfEp!%dW>!%dR<p+01IQ:!tK$!%+l+!%+W6ffCf~f}f>OYQ:^f0O6pB212JQ:F!s3-9;g02K5fC!#Ob6:YQ!#N|;!%=M<!$L4:!$I|87h!#MhC7DQ!%a\,S:o!#NJ':o!%6SGtQ1XQ7iQ1qf1!%ao%!#MP-f0fJfC!#8uG!#8o&2O6O4OB!s$%!s:$K!s+$!$@oA!%W4:!s+$MOBi2T3ZL!uC%Ti2U3ZL!sH%Ui2V3RD!s3%Vi2W3BR!s3%W!%WbmK!%Wb77LO2S:p!%W]&!&Lp~!&Lp~!&Lp=7L!#N5$qO!&{R8:pO3S:!'J1$:r!&{R0FQ5k!t:1!}>2OQ5ap!%6w2!%nv'5mQ5\fy!%6X+!tS%!#4v,7!%u[$5gQ2LQ5nQ2O!%oN&OOftQ44!&Fr8!%YPAi2X2d!sD%Xi2Y2b!s2%Y!$Et$i2Z1l!$A?$Z!zl%2112812ZfgfEfAf5f1O5Q5F!z5hC!'&_7~O2S:!'?='J!z4~!z4T!#7@6!#737!z4,A!z43@f~!$xN%!z08sO3S:!+PI$:tOMf0O7f0i2[2HP!wo$[i2\3ms'!s3$\O:i2]3_H!#:J$]!xi%!x9%n2011000010121!$K,,!#4A$2!sLCi2^4DPOS!s4$^!sTE_3_H6!s3$!&;S%n21!tO?3!tuH4!tGE`3_H5!s3$`!sSEa3_H!{p%a!sSEb3_H!|K%b!sSEc3_H!|~%c!sSEd3_H!}/%d!vKCi2e3_H!s3%e!t$Ef2_H!s2$f!sR?2!sR$g4ROOM!sT$gi2h3FR!s3%h!s+$5i2i2H!#<=$ii2j2H!%us$ji2k2fc!s2$ki2l1F!s1$li2m2t!xp%mi2n2t!w[%ni2o2t!w:%oi2p2t!vq%pi2q3s4v!s3$qi2r2a!{+%ri2s2a!so%si2t2a!so%ti2u2a!so%ui2v2a!so%vi2w2a!wA%wi2x2a!vx%xi2y2a!v7%yi2z2t!sJ%zi2{2t!sJ%{i2|2t!sJ%|i2}2r!&:n$}i2~2d!|s%~!s+$;i302dppB0130i314file!s4$1i321r!s1$2i334rsa!uK$33i342t!sY%4i352g!s2%5i363sp!tD$36i372lo!s2$!uv%=i381s!s7$8i393m!xK%39i3:4s0st!s4$:i3;1!wK$3;i3<1k!s1$<g02LW!#6-?!#726!#6D~!#6D0Q1TOFei3=4GZFL!u&$=o").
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
  ltac2:(KReplay.run1z (kr_t_HarnessCase ()) [] "#,[tp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g02N=g001XS10p,2Stp,3ptrp,2DSp,2ISp,2Clp,4gopsp,5gfuelg0034p,8stack_ofp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,5wr_okOFg004WS11!t[&2Stg0056S12g005YS13g0067S14Q!s%1g006\S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g007AS1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag007cS1BQ1<!s%%g008AS1CQ1<O1Q1=g008a!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Mg00:>Q!ut$:jS1E!uk$!uc&FO1S1GQ1<O2!uG'!ug$HO1S1Ig00;OS1JfRg00;iS1Kg00<HS1LO1O2g00<gS1MQ1Bg00=AS1NfEg00=aS1O!t3$E!s+'!t<&PO1S1Q!s2%R!sg$RBS1SO3g00>?S1T!ys@!yT%8GZ_STACK!y_u6clientfSfRfQfNfMfKfJfPfOfIfHfGg00?bS1UQ1BfFfEO3S1VOOg00@Bf3O1g00AZ!u23fVfKO5f2Q!uR~!uRPVfUfTfQfP!uV$SfRfLfKfJQ!uM%IfHO3!uJ$C<S1W!sk%fWfVfUg00CWS1Xg00D7S1Y!u@%Q1BO2O1S1ZfQfOfRO7Q1W!tD'!s_$TfUfSfQQ1XQ1Y!{2%!sX%[!sR&!t1&TfSg00DWS1\!vC5!uV5fMO6g00F8S1]Q1;g00F^S1^g00G;S1_Q1;fQO2S1`g00GeS1a!~R2Q!{a%bO1S1cO1!s$%S1dO2O2S1e!uB+g00HCS1fQ!#5P;!#5+ifTfSfLfMOB!tD%IbS1g!ye4MO4!sE%KES1h!sE=LgS1ifSfQfNO3!s9%NJS1jQ10fSfKg00OgS1k!xe&JfIO3S1lO1!sf'QES1m!#4$&!s7$fS1nQ1Sf0O2S1og00R`S1pf0Q!~J&4Q1:!vb%qO1S1r!vg%si201xpB0120S1tQ1l!t]$!zN,WfTQ1e!t`$S<S1u!t?$lO2S1vO5Q1WQ1pQ1SfKO2!s3$nQ1^fKQ1vO2fR!s:&pQ1vg00TWS1w!t\'!#3w%x!s6$E!s%-5!xZ,yO1S1zO2S1{!t+-Q1^fR!}A-O2!uX-!s%8q!sy'!s$,S1|O1S1}O2Q1`!t'&M!uQ$NQ1`!sw$8O1S1~O2Q1SO3!tI$`Q1wQ!u%3FO1S20O1S2!t%%2S22O!s$@g00U4S23!#9v%0!},$Dg00VQS24O2S25g00W1S26g00XTS27!sQ$O1!{B6!#=g$4h!#=n,fNg00YmS28g00ZJS29!#::&g00[kS2:Q1SfJO2S2;O3O9fUg00]RS2<!#5X~!#5XLYfXfWfV!#84%PfOg00_6S2=Q1^fLQ!zA&!{~$KfJO3S2>O2S2?O2!sB%g00_SS2@Q!uo,Q2;O3S2AO2O2Q2AOMg00`0S2Bg00aJS2CfIQ1]Q1;!yv$_Q1;fRO2S2DQ!#3w$!tV$HfGfFfR!sO%fMO2fEfDfCfBfAf@f?f>!si+fL!y:$5O1!t?$!sW%LO2f=!sI'!t+$E!s4&!u1%!s?%u!~M$O2S2F!s;'g00bdS2GfYO1!sO,!|E26O1S2HO1S2IO!zG+J!uK,2DQ!#6a1!sT%K!{x+2L!t{,!|`1E!s21!s%+9!|f5!tJ,Mf<f;f:f9OOf8!u?+cDQ1S!sG%Nf7g00dcS2OQ1<O1S2PfTg00eES2QQ10O1O7O7f0!#9w%!y+$Q1ZfSfQfT!#:e0ZfYfWfXfVfTQ!#:U0ZfWfVQ!#:PIPO6!xt3TO2S2R!xt&S2SfRfU!t-$Q!#9h~!#9h&WfVfOfPOB!t?$!#9c4PO4!s@$h!s@<ifVfTfQO3!s4$jQ10fVfNQ!#9O'MfLO3S2T!#9O%Q!#9J%tQ2T!#8V1ZfWQ2SfN!}6&2!v8$U!#8Q-N!#8Q-NQ2UO2fU!#8Q'2UQ!#7m3U!#7m1}O2Q2R!#7512RQ!#7,/2RQ!#6`B!y2/[fZfX!y6$U!y22[!yh%!y2IQ!y25UO2S2V!y2+WfSfV!y2~!y22XfWfPfQ!y2<Q!y2<!s@'ifWfUfR!y2/WfO!y2,NfMO3S2X!y25X!y22[fXQ2!sb$!y2%XO2S2Y!y2/O!y2/OQ2YO2fV!y2,Y!y25V!y27V!y23V!y22V!y2BQ!#<e,25Q26Q!#<KRRQ28!#9P/:!{b&S2ZO3O9fYQ!#<7~!#<7N]f\!{e$W!#Js%SQ!#<2$P!#<2/OfNO3O2S2[O!#</%Q!#<&1ZO3S2\!v]%\OMQ2BQ2CfM!{v3VO2S2]!#;x&UfT!#L$$fV!#;G%QO2!#Nf$fF!#<$&!#;x+P!#;x5PO2fAQ!#;m+[O!#;m0N!sR,Q2Gf]O1O2Q!#;;/]Q!#:t%2M!#=9$f=OOf<Q2Nf;Q2PfXQ!#9a1!#3;%]f\fZf[fYfW!#3;1^f[fZ!#3;JT!#3;4!|%$^!#3;'_fVfY!#3;~!#3;0[fZfSfT!#3;;T!#3;;!s@'ifZfXfU!#3;-ZfR!#3;+QfPO3S2`!#3;4`!#3;1^f[Q2_fR!z2'`O2S2a!#3;-R!#3;-RQ2aO2fY!#3;+a!#3;4Y!#3;6^!#3;2^!#3;1^!#3;B!xl+_f\f[!xlKU!xl5YO2S2b!xl+cfWfZ!xl~!xl2\f[fTfU!xl<U!xl<!s@'i!{z$V!xl/[fS!xl,RfQO3S2d!xl5d!xl2_f\Q2cfS!xl'dO2S2e!xl/S!xl/SQ2eO2fZ!xl,e!xl5Z!xl7b!xl3b!xl2b!xl@!#9#dV!#9#7RO2S2fO3O9f]!#9#~!#9#Oaf`f_!#59$!#H>%!#9#$T!#9#/SfR!#9#$gO!#9#9fO3S2h!v]%h!#9#'Q!{t3ZO2S2i!#9#&YfXfPfOfNfZ!#8N%UO2fM!#9;%!#9/%!#9#+T!#9#5TO2fE!#9#,gO!#9#0RO!#9#/a!#9#4i!#9#,!#OB%OOf@Q2Nf?Q2Pf\Q!#Kb6af^f]!~uKW!~u5[O2!u|,\!~o~!~o2_f^fWfX!~o<X!~o<!s@'if^f\fY!~o/^fV!~o,UfTO3S2j!~o5j!~o2bf_!v53\O2S2k!v8'V!z&'jO2S2l!#31-V!#31-VQ2lO2f]!#31+l!#314]!#316k!#312k!#311k!#31@!w|~!w|/`f_fXfY!w|<Y!w|<!s@'if_f]fZ!w|/_fW!w|,VfUO3S2m!w|5m!w|2cf`!w|3]O2S2n!w|'W!w|'mO2S2o!w|/W!w|/WQ2oO2f^!w|,o!w|5^!w|7n!w|3n!w|2n!w|>!#8,dZ!#8,7VO2S2pO3O9fa!#8,~!#8,Oefdfcfb!~U$]f\f[!#8,%X!#8,/WfV!#8,$qO!#8,9pO3S2r!v]%r!#8,'U!xw3^O2S2s!xw']f\fTfSfRf^!#7T%Y!#_>%OfN!#85&!#8,+X!#8,5XO2fI!#8,,qO!#8,0VO!#8,/e!#8,4s!#8,,!#KO%OOfDQ2NfCQ2Pf`!#8,0!~,~!~,,bfafZf[!~,<\!~,<!s@'ifbf`f]!~,/bfZ!~,,YfXO3S2t!~,5t!~,2ffc!x43`O2S2u!x4'Z!y$'tO2S2!#lp/Z!~,/ZQ2vO2fa!~,,v!~,5a!~,7u!~,3u!~,2u!~,?!va9]!va<!s@'ifcfaf^!va/cf[!va,ZfYO3S2w!va5w!va2gfd!va3aO2S2x!va'[!va'wO2S2y!va/[!va/[Q2yO2fb!va,y!va5b!va7x!va3x!va2x!va<!#5fd^!#5f7ZO2S2zO3O9fe!#5f~!#5fOifhfgfffc!}:$`f_!#5f%\!#5f/[fZ!#5f$!wB$!#5f6zO3S2|!v]%|!#5f'Y!xu3bO2S2}!xu'af`!#oN%b!#55%]!#Y+%!#o^'fN!#5f+\!#5f5\O2fM!#5f,{O!#5f0ZO!#5f/i!#5f4}!#5f,!#H6%OOfHQ2NfGQ2Pfd!#5f2!|j5_!|j<`!|j+ffdfa!|j/ff^!|j,]f\O3S2~!|j5~!|j2jfg!vs3dO2S30!vs'^!wg'~O2S31!|j/^!|j/^Q31O2fe!|j+31!|j5e!|j630!|j230!|j130!|j=!vE9a!vE+gfefb!vE/gf_!vE,^f]O3S32!vE432!vE2kfh!vE3eO2S33!vE'_!vE&32O2S34!vE/_!vE/_Q34O2ff!vE,4!vE5f!vE73!vE33!vE23!vE:!#4/db!#4/7^O2S35O3O9fi!#4/~!#4/Omflfkfjfgff!#B{$!#4/%`!#4//_f^O3O2S36O!#4/835O3S37!v]$37!#4/']!xs3fO2S38!xs'efd!#gF%f!#3V%a!#T4%!#gV'!#{3&!tb&!#4/3`O2fQ!#4/+!to%!#4/,^O!#4//m!#4/338!#4/,!#D8%OOfLQ2NfKQ2Pfh!#4/2!|N5c!|N+jfhfe!|N/jfb!|N,af`O3S39!|N59!|N2nfk!vY3hO2S3:!vY'b!|N'9O2S3;!|N/b!|N/bQ3;O2fi!|N,;!|N5i!|N7:!|N3:!|N2:!|N;!v%%kfiff!v%/kfc!v%,bfaO3S3<!v%5<!v%2ofl!v%3iO2S3=!v%'c!v%'<O2S3>!v%/c!v%/cQ3>O2fj!v%,>!v%5j!v%7=!v%3=!v%2=!v%8!#3Odf!#3O7bO2S3?O3O9fm!#3O~!#3OOqfpfofnfkfj!#@d$!#3O%d!#3O/cfb!#3O$@O!#3O9?O3S3!$/L$3A!#3O'a!xq3jO2S3B!xq'ifh!#an%j!~v&e!#OV%!#a~'!#rb&!tb&!#3O3dO2fU!#3O,@O!#3O0bO!#3O/q!#3O4B!#3O,!#Ay%OOfPQ2NfOQ2Pfl!#3O2ifmfkfh!|2/nff!|2,efdO3S3C!|25C!|22rfo!v?3lO2S3!$2['f!|2'CO2S3E!|2/f!|2/fQ3EO2fm!|2,E!|25m!|27D!|23D!|22D!|29!uq+ofg!uq,ffeO3S3F!uq5F!uq2sfp!uq3mO2S3G!uq'g!uq'FO2S3H!uq/g!uq/gQ3HO2fn!uq,H!uq5n!uq7G!uq3G!uq2G!uq6!~{ej!~{8fO2S3I!~{$q!~{~!~{Quftfsfrfofn!#?X$!~{&h!~{0gff!~{%JO!~{:IO3S3K!v]$3K!~{+e!xo3nO2S3L!xo'mfl!#\d%n!~J&i!#Lk%!#\t'!#l^&!tb&!~{4hO2fY!~{-JO!~{1fO!~{0u!~{5L!~{-!#@m%OOfTQ2NfSQ2Pfp!~{3!{z$qfi!{z,hfgO3!{w4!sB%ifhO3S3M!|'2vfs!v:3pO2S3N!v:'j!|''MO2S3O!|'/j!|'/jQ3OO2fq!|',O!|'5q!|'7N!|'3N!|'2N!|'7!uX5jfiO3S3P!uX2wft!uX3qO2S3Q!uX'k!uX'PO2S3R!uX/k!uX/kQ3RO2fr!uX,R!uX5r!uX7Q!uX3Q!uX2Q!uX4!~[en!~[8jO2S3S!~[$u!~[~!~[Qyfxfwfv!~_$qfpfo!~[&l!~[0kfj!~[%TO!~[:SO3S3U!v]$3U!~[+i!xm3rO2S3!$:r&!t?$!#YY$r!~&&m!#K?%!#Yi'!#g4&!tb&!~[4lO2f]!~[-TO!~[1jO!~[0y!~[5V!~[-!#?y%OOfXQ2NfWQ2Pft!~[3!{a1lfkO3!{^2zfw!uo3tO2S3W!uo'n!v|0mfl!v|%X!{g/n!{g/nQ3XO2fu!{g,X!{g5u!{g7W!{g3W!{g2W!{g5!uB/{fx!uB3uO2S3Y!uB'o!uB0nfm!uB%Z!uB/o!uB/oQ3ZO2fv!uB,Z!uB5v!uB7Y!uB3Y!uB2Y!uB2!~%er!~%8nO2S3[!~%$y!~%~!~%Q}f|f{fz!~,$uftfs!~%&p!wg0ofn!wg%\O!~%:[O3S3]!v]$3]!~%+m!xt3vO2S3!$9`&!t?$!#WS$v!}P&q!#Iq%!#Wc'!#cO&!tb&!~%4pO2fa!~%-\O!~%1nO!~%0}!~%5^!~%-!#?#%OOf\Q2Nf[Q2Pfx!$&|2!vY,z!uU3wO!$&R'q!v_0pfoO3O2!{E/r!{E/r!sT0qfp!w5%_O2fy!{Y,_!{Y5y!{Y6!tZ%xO2S3!$\523`!{c2`!{c3!tn+s!tn/s!tn0rfq!tn%aO2fz!tn,!$;C5z!tn<yO2S3!$5_23!$5_13!$5_0!}Qev!}Q8rO2S3c!}Q$}!}Q~!}QPp+01Bp+01Ap+01@f~!}^$yfxfw!}Z&t!w[0sfr!w[%dO!}Z:cO3S3e!}Z%e!}Z+q!{'3zO2S3f!{-'yfx!#U^%!{T&fu!#HP%!#Un'!#`z&!tb&!}Z4tO2fe!}Z-dO!}Z1r!}Z0!un$!}]5f!}]-!#>%%OOf`Q2Nf_Q2Pf|!#<`2!{'$u!{'/v!vN0uft!vN%gO2f}!{',g!{'5}!{'<|O2S3h!{'3h!{'2h!{'1!t_+w!t_0vfu!t_%iO2f~!t_,i!t_5~!t_<}O2S3j!t_3j!t_2j!t_-!|bez!|b8vO2S3kO3O9!x@$!|e~!|eTFp+01Ep+01Dp+01C!|o'}f|f{!|k&x!wb0wfv!wb%lO!|k:kO3S3m!|k%m!|k+u!|k3~O2S3!$47'}f|!#SN%~!|:&y!#F`%!#S^'!#^>&!tb&!|k4xO2fi!|k-lO!|k1v!|k4F!|k5n!|k-!#<k%OOfdQ2NfcQ2Pp+01A!|n3!{$$y!vD0xfwO3O2O2!sW$!{$+!sI/yfxO3O2!{94!#5D$!{<:!su&S3o!{?3o!{?2o!{?/!tL5zfy!tL<C!tL?BO2S3p!tL3p!tL2p!tL+!|ce~!|c8zO2S3q!|c'F!|c~!|cTJp+01Ip+01Hp+01G!|m1!#:h,!|o&|!w`0{fz!|o%rO!|o:qO3S3s!|o%s!|o+y!|o2!t?$O2S3t!|r&!tK,!#Qk$!sG$!|J&}!#EZ%!#Q~'!#\>&!tn&!|{4|O2fm!|{-rO!|{1z!|{4J!|{5t!|{-!#<4%OOfhQ2Nfg!|{&E!#:k5!vK-|f{!{,<F!{,?EO2S3!$4{23!$4{13!$4{+g00fi!{/a!wF$!{28}O2S3vO3O9S3wp+01I!{5~!{5TMp+01Lp+01Kp!{D'!#6=$p!#930!{5%p!{@$!wk/~f}!{8%x!{8;vO3S3y!{8%yOMS3z!#3=1!v5'3zO6!{V&|!{V6FO2S3{!{V-!tl%!#D^$!sG$!s[%p!#6E$!#Z[%!{_+!sx+!u:&!{\3!s=$O2fp!{_-x!{_2}!{_4M!{_5{!{_-!#:~%OO!#{]+O!$x%0!$x/-!s;120O1S3|O1S3}!$x-+S3~!s,$40!s:-41O2S42fj!|g&H!|g,!wN%!%5y~!%5yNp!z15!#6E+!z+,!#6c+!#6T,!z/%!wm$f0O3OO!#h:$!sV+B!#h@'!sU$f1!#hC&!#]'/!sP$f2!#]-$n!x}&D!{9/!tE$f3!#=y+KO2!#4I1!sZ$f4!#4L'g00hJS43!{7$3!#3PdH!#3P75O2S44!#;\&O!#3M~!#3MRSp+01Rp+01Qp+01!zC$!#3a6I!#3M+F!vo3Ef5O3O2S45!#3P944O3S46!|j$46OM!#34&p!#;2+!#37/LO2S47!#37%S48!tY1!#=A,!sS$!~d,GO2S49!#GO&!#QD'!#3F-F!#3F-S4:!sc,FO2S4;fv!#3L+!uF%!#3L,5!#3L3!%&u$4<!#3O/47!#3O%S4=Q2M!#4x&OOfqQ42fp!~J&N!#<3,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5f}!#33~!#33R!#:9;!#BR+!#Bk+!#B\-!#:<%Q1X!yS$!#360!sY$A!#36/@!sP-!#3<8A!sH-!#3B,C!{-3B!sN-!#3H%J!#3H7C!sO/!#3N&icS4>!#3N3g00kHS4?!#3SC!%:/$Q1BO2S4@!s`$2OdS4A!#45E!#4-+G!{E$E!#:<,PO1S4B!#9e&CO1S4DO8Q4@!t?+!t/'Q25O2f0g00nB!t}E!uQ$o\S4EQ1DQ24f1g02QBf0Q1SO2O4O7i262x0i271fi281rn2001126000120127128!%A:%4F!#5q$N!#5q~!#5qR!#5l1Op!#5l5p!#8B$!#5q&E!#9b3!y@/S4GO2S4H!sK'!s@&2S4IO2!s5+MO6!#5q%B!#5q5KO2S4J!#5q'!tY2!#_q&!sP$Q4;!#5_0!#i<&!t{,!#5a-!#6F,EO2S4Mfu!#5a,!u0$!$Mq&4IO2S4O!#5`/R!u@%P!#5`0J!#5`'QQ2M!#CX&OOS4RfpQ42fo!#5c%M!#5c&g010\S4SQ1H!{244!s51!#Bf4E!sG-!#B~1!s8$4BO1S4TO1S4U!#Bb+V!#Bo-W!s3,!s$9S4Xg011?S4YQ1HQ4XO2O3S4Zg0122g012^Q4SQ!}@%2!sV$[Q4Y!s7&!t,$2O3!sI'S!sA-V!sA-3Q1QO1S4\!#EM5!u6%]!t`/^Q4YQ4\Q4^!t[%_O4S4!$ES$6O1S4aQ2Bg013PS4bQ1<Q!s+@g014=!%>\$4cg014jS4dQ1<fqO2Q4cO4Q!s5%xO2S4e!s8/~O2S4f!sr'c!s<%Q4O!s^&S4g!sQ'!zu$O2S4h!tN1!sZ+M!t:1|O2S4i!sL32!sL'S4jO4!t&/BO2S4k!uX7!sb&fv!sa+l!tB';O2S4m!t34J!sP+n!t1/AO2S4o!u592E!sZ+p!t>&zO2S4q!tT3s!sN+rO4!u9$2P!wd=!s\'w!s\+s!t^,!~x$t!vg4P!sR&!u1/!}u$u!t&9u!t&+v!s8&{O2S4w!sN3t!sN+x!t',Q4KO2!u0>Q4L!xF1}O2S4y!sL4Q!u'6@O2S4z!s}:N!s}1yO2S4{!u%3r!u%+|!w3%O4fpQ24!{Z%5LS4}Q1;Q!#5/'1SO2S4~O3S50!s9'!%Hq7!#3w-EQ!#O[-!}W&5!s1-2O2S53!sv940O1S54!sS,5O2S56n010!s#$20000S57!#654O7g0169S58Q1=Q1IO1S59!un$IQ4ZO2S5:O2Q1MQ59g016SS5;Q10Q42O2Q5:O3dS5<Q58Q24g010<S5=O2S5>Q1M!s9%7US5?Q4ZO1Q5=!sU$@Q!t:&Yg018US5A!#@K$5BO1S5CQ4dQ5BQ4EQ!s?$Q4`Q4aO4O2S5D!tX&Cg019AS5E!s~&D!s~$Fg01:2S5G!w]%;TS5Hg01<\S5IQ2B!|+=!s+%|Q4{!xy&zQ!#3w$t!yK4m!sH&yQ!#3?2CO2S5J!sW1!|s&Q49O2Q!~c%!#3a'pQ4wQ!{i%!}sE!#6'$S5K!t>,LO2S5L!{64<!{g-!#5y'lQ4iQ4v!|}/8!|}B:!{~+!#7=4=!t2-!#4v9!#Lk,!#OU,!#GM0!t0+qQ!#4s&O4fqf0!#LW72i291ypB0129!}1%Q!}+'g01=cS5MO3g01>HS5N!s>$2g01>mS5OQ4\!s7$_O3O3S5PQ!sG'!#?|&aO2S5QO3S5R!|@-101Q57g01?XS5SQ50Q41Q52Q55Q4aQ4\Q4_!{0$BQ!}Q%T!s4'!}2$UO9O4Q50Q24!|,%f0O2S5V!|#%Q50f0O3S5W!s3$WQ!#VH6!#IsF4@!sP$!#IcPKQ!#IA$!#Gc%R!#Gc~!#GcRVp+01Up+01Tp!#Ve&!#Gm+Np!#Ve'!#Gc+I!z#3H!z#,S5XO2S5YO2S5Z!#EV$5[!#GY-S5\!~{Fv!|P$cO4Q5J!~{$S5]!}B,NO2S5^!{p>p!#<&%5_O2S5`!~+&a!|M$!#3N1FO2S5b!}R:q!s`&!t'4JO2S5dO2S5eQ!#?T0EO2S5!}z+p!~-$sO4O4S5g!#4#Dw!t?&h!sw,OO2S5i!~O9!#IH$VO1O2S5j!#<z5MO2S5k!t54!#6w$S5lQ4zQ5K!#4W,!#L74!tN$m!#L7&5n!#4w@!#K~-I!#K~+S5oO2S5p!#42'k!s_;Q5m!#KQ&5q!uH6DO2S5r!tK?5Y!#5B,yQ4l!#5@$S5sO4S5tft!#4}$f1Q53Q!#=J4ufs!#5e%Q!#[>0:1KpB112:f1!#3['g01A>S5vO3g01A^S5w!#;S$B<S5xQ5Mg01C_S5yQ13!#LB$5zQ4SQ5zQ4DQ4Y!s/%O2O3S5{O2S5|O2!u?$MQ1<f!#@Z&4!uj$}O3i2;1bpB012;S5~Q!t;$!wx-SQ5!$wN$5~Q58Q1<Q5}!#^W+!xA&Q4~O2S60!sR&g01DGS61!sd+6g01F1S62g01FYS63Q5MQ5OQ5z!vz${O3O3S64g01GES65!sD$z!s>%6!u-%Q64Q5}Q1<eO3Q!#Y`$5\Q!w?$53!v{5Q!#PQ8!s//!#P6:!s%-4C!#CL,66O!#C_267!s958Q!#P$$68!wH$69g01HjS6:Q63!#P%,0O1S6;!#Of+!sq$!#P%8!tG$2O3Q5{O4S6<Q4a!#5C85]Q!#4o'5a!z}&5}O2S6=!#4Q&5bQ!#39&5sO4!$QD+!#Pw,!#F-,6>O2S6?!z|7S6@Q58Q!#E>'69O2S6A!#E>&Q!#E9$53O2Q6AO3dQ!#D~&Q5?Q69!#Dy&!sj$!#D^3!u\$O4O2S6B!#D^&Q5E!s^%6BO3dg01IVS6C!zl$<Q5HQ!#DOGl!}t$cO4Q5r!#DO$!#5]+!~V'5!#R5/0O2S6D!#813GO2S6E!wF1h!#7x2KO2O2S6F!#7u$!#8`+p!#5y+!#7eD!#:R$S6G!tK,PO2S6H!sJ-!#7e3!#Vh$!#5@'!y-,cQ4oQ5l!#7D?!t,$I!#7D%!#7ALJ!#7A,6J!#6-+!#Gx+!#7>36I!#7>%!ty-f!t8@!#>c0I!#>c,6KO2S6LO2S6M!#Fw-sO!#Em&uQ6?ft!{1&R!#En0<1tpB012!#3p%f0O5g01K8S6N!#3s%6@g01LVS6O!$$+&!#:/%2GQ1KQ1L!|@%!v[$QQ2=Q6Q!sA$L!v/%RO3!s^&5oQ2=Q5o!#Pq$6SO3g01MAS6T!s|$B!sM%O1Q1Bf0!#dR$!s9-Q1Bg01Mf!s9%f1f0O3S6UO1!#G}$!#e&%6VQ6QQ5og01NDS6W!t$'!s%/^!t/0!s19^!sS&58!tF%NjS6X!tT+OMS6YQ1^!tT$2O4O2i2=1m!sc$=i2>1n!s1$>S6Zp!#c+&I!sr%!s1$O2Q6!%be'g01P1S6[Q11!ts,2G!vb$!tk91!#H{%2Gf0O1O2!ur'\!wV'!t%'!sN&!z]-]O<OBS6^Q6RQ6SQ!v?82=!v?E!sJ$!v?+Q!v:'Q6YQ2=!v5,!v0%!v'%!w_%Q6^!y4'Q1SQ!umN6\Q1LQ1S!uK'!y[$_O<OBO<g01PVS6`Q!#g=$V!zW+2Q1n!#C`+!v$/aQ6T!tJ'J!tD$ng01Q=S6b!si%!s\,!w4'!s6&O2!w-46]O<frO4Q6ag01Q_S6c!#4<%Q1nQ1S!#4L-g01RDS6d!#3A%R!tr%!#JK$J!s3'!%}N$6e!s4'Np!#xC$RO2O2!&>V$!s+%g01S5Q1xQ1zO2S6f!$GI$Q1xO2S6g!se'z!#r0%SQ1{!sf'S6h!s/'i!sN'!s\$jg01S]S6kg01T9!t&%f1O3pB0000i2?2Ha!wZ$?S6lQ6jQ6k!sf'{!tk-!sF$mf1Q58g01T]g01UC!t4'O2Q6geO1S6nQ6h!wK$Xg01UdS6oO1Q1CQ6o!|%$VPS6p!~O$O2S6qg01VnS6r!~t$g01WLS6sg01X0S6t!s;'X[S6ug01Y:S6vQ6vg01YZS6wg01Z:S6x!}{%ZeS6y!s1%[HS6z!tS$5O2S6{g01[kS6|Q!|K1}O3S6~g01\NS70g01]5S7!yX$6~Q!sT&SO2S72O3O4g01]XS73O7g01^8Q!tn&Q6wO2S74g01^Zf0f2!#Sh$Q5v!#>/$24g01_Lf0f2O2Q5v!#>2$`!{Z&f1O3O4S75i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x!#6'$!$01$!#7r%!&6u%!uY%76Q2=Q76!#t}$3!x4$Cf0p+01PO1i2D7__arith!s|$Di2E6__sat9!s6$Ei2F!s6%8!s6$F!s<'G7!s<$10!s7$Gi2H4cstr!s4$Hi2I3HK!sA%IO4!#9[3g01`WS77Q1BQ5XO2!tw%8!tw$8Q2GQ!sA%!#s_'!#Dd$e!#9k&ZQ5[O3S79eQ79g01a7S7:!t0,JQ6LO2S7;!~A$!#Wi~!#Wi+M!#Wi0T!#Wi~!#WiRXp+01Wp!#Ws/!#xb6Nf0!#W0+!#EWEsQ4f!#AM%f!#EW$!#CO+!#A#&6F!sH%!#I,+!#D$'HO2S7!sy1!#DG&!#EM+!$9~$4nO4Q!#Ey+p!#D#+!#EJD!#GJ$S7=!tH,QO2S7>!#Bt8!#7|$X!#EJ1!#H#&5hQ4kQ5c!#EJ?!t,$?!#EJSK!}k,!#EG,r!sY;Q7?!#EG4b!t5@!#EG0J!#d,9!#IE+O4fvQ6?fu!#E>%S!$Fl-i2J1zpB012Jg02Q_S7@!y~6!#^s+!z08p!$6d5Q6K!th'Q4Dp!$CU:p!$_X-!#~]%Q6M!$uJ'uf!{c%f9fpfoQ!#?/'W!#?/6W!#?//7A!#?/4Q!#?&$W!sW-!#?&-W!#?&<sO4S7BQ7AQ!#?$$X!#?$1!z&$S7CQ!#>~$K!#>f$7D!#?%+KO2Q!#>v1M!#>v5S7EQ6fQ6iQ6lQ6mQ!#<v%XQ!#<n1c=S7F!#:W%!#<d'c[S7G!#:o+uQ6v!s%$wQ6s!s=9xQ1BQ72g01d?S7H!#;t%4DO2S7IO4Q73O7!scBIg01dfS7J!#<Y&rO2S7K!sc&O7Q74Q75!#;V$!#;J$!#;A$!$Mb&S!t=$Q1pQ4D!sc$O2f!#9l$D!#:F$!#:R-!#:G$!#:?$!#:8%YQ2=Q7!$+6$f0O6i2K1!sB%KO4OBi2L3sf!s_%L!{Q$:!#]p'Q5=O3g01eMS7L!#jM~!#jM4J!#9b0Q!#9b~!#9bR!~S7!~I8!#jM+H!#4G2G!$32/7MO2Q!$2w4!#:<Cx!#gT&Q4k!#Xm%k!#5t=!tX$!#5\/!#\U&!#Ts05lQ5`!#XS%!#7B'p!#dw-!#:/85c!#W`+!#9i7U!#9i1!#vJ&5K!#UQ+!#9i;NO2S7N!#9iSH!#9i6!#vB+!#9i4N!#9i4J!t5?7M!s~-!#xB&O4O4fsQ56fr!#9O%P!#gp-Q7:!#Gc$Q24Q24p-0f0Q6kg01elS7On0112;!#h^&i2M1e!}Q$Mg01fIQ5=f0O6Q7OQ7LQ7Of0O2!~/&!#Qp$:!sf&1!#vP$f0O1!sF$:i2N2b!#3C$NOBQ!$LylG!$Ly6!$;;,7P!$M#&!$>4~!$>4~=Q!$=b'!$L^07PO3S7Q!xr$7Q!}o+!$;9:O7O3!x;%!#LC$!wx%3!s+$4!s+$5Q1!&ib,!$I[~!$I[P!#@a1!vA,!$Ur+!#5R+!#@X,!$Gq/U!#^C'!$Ib0!s`$E!$Ib/!s_&f2f1!sT$!$If8E!sL&3!$V+$!$Ij-G!#6s2F!sR&4f!sP$O!$In%NO!$In6G!sS&5f4!sS%!$Ir%1fe!tR%f6f5g01g!&n`$!vA$H!sZ&6f5O3S7Rf2O5O5!sR$O1g01gh!ue&!z7$J!ue0I!sb&7f6!ue%S7S!#BC'1]Q1>f7O2S7Tg01iFQ6JO1S7Uf4Q58Q1@g01j]Q1?Q7Sg01k;!#5K'!$K}$!#Bz27CQ7DQ!#B&FQ!#A}1!#AaBQ7HQ6}!#AQ&!#@j;!#Cm$!#7?&!#@_N!#u,%7UO2O;Q1MQ1=!|<$?O1S7VO1S7Wg01k[S7X!w3'Q7U!#G7'4Q4dQ7V!w3$?Q7TQ1X!sb&Y!y$$3Q!#gW'!#gO%K!#TX$!wD%ZO1S7[O1S7\O1S7]Q1^Q2GQ!s>%^!#\x$7_!#gb'1^Q1^Q7^!#HG-!%a^,S7aQ!sT$!#grF6VQ7]Q7a!#b[Q7\!sZ-!s]+K!s]+Q76!sS%S7bg01l`S7cQ7[Q7`!s[<7bQ7cQ7ZQ7^!#J?%7^O2O<O<O<Q7_Q7!$0s&7_O2O<!#K^+X!#K^6X!#K^0d!#K^;X!sW-!#K^-X!#K^<tO4Q7d!{_&Y!#K[1!&`|$6c!xN&9O2S7e!sJ-Q7!&%W$!#Kz$M!#cz1M!#Kw4O!#Kw5!|p7B!|s46q!|nI6yQ!#`E%}O3Q70!s7'{!#J{&!z>$fO3S7g!}:B!#_94Q76!wO,!#_I%!sv$h!#_9+!#]O'f?O2O1!#??%!}o<i2O5cstr!~>%O!}~/!#^q'!#^I+!#Td,UQ1Bf8f7O3O3S7iO2O1!|8$!#^^&!#7S$7i!tw$!$`@%7O2!#e{$3S7jeQ7j!z7,Y!z77Y!z71k!z7<Y!sW-!z7/Y!z7=uO4Q7k!z7&Z!z72Z!z71:O2S7l!z70l!z7-N!z72N!z75P!z7fg01mDS7m!#R~VQ7HQ6{!z/&S7nQ2OQ6vO1Q7nO8!z?Fo!uD%f!wN$o!#kQ,!z00@O2O1f5!#Fk%!#8{@!z%0!vJ'!y<$8O2O2S7peQ7pQ!$`S5!#R2|Of:!#R1,V!#G/~!#G/RZ!{5$p!#dw/!#]m7!#R1+M!#Ag2L!}l&:f9O3S7!%B4$7!%%y'f9O2O2f9!$^2,J!#OL5SO2S7!&:r&S7!#Hu1!%'Y1S!#R6+NO2S7up!#_'9!to$!#_0&!#P,/M!#P,-S7v!sx,MO2S7wf}!$^W+7rO2S7x!#bI/7q!s_%y!#RG/!~@$S7z!$^_/7!&;c&S7{Q2M!$`<&OOfxQ42fw!#JI%U!$5++Z!$M`$!#U`D5lQ4o!#hT%E!#Q]27yO!$;J4RO2S7|!#R687!$Vr&Q5f!#iI'h!#Sw9!#j=$S7}!sc'uO2S7~!$@a%!$Vw'pQ5JQ5hO!#iFGz!sz%80!t~,SO2S81!tx4z!uQ,!#id'7=Q5rQ6G!#VL,7t!#V/@7!$[h&!#h,,!sB+{!t2-!sf;x!#UX'!#jY&O4O4fx!$Le/7yQ4~O3S82!$>u783!xr5O7Q5<Q5@Q5FQ5GQ!$5QL5cQ4k!ta%7!t}4!#jJ3f;f:O3S84!z]$85!uh,!w:,!si'7~!vH,!y2&!$S{0!w}'!|Y,OO!#oH'!y^,p!wl,!y$E!{C%S86!y$,TO2S87!uQ9!}<%[O!#\]/!{U+7}Q5fQ7=O!#\]>!t,$8!#\]SN!#\]6!}J5!t>+88!#\]3!$`<9!w|5!#4n$84!#oC0!|v-O4fyf0fx!yl&V!$5Z-pB!$TE37yQ5MO3Q5PQ!$S\383Q5SQ82!$SW6TQ!$SA%82Q24Q!$S7'!s|%85!{\$f0O3!t<$!sA-!zF5=f<!uD%!sZ,!#hF~!#hF3Sf>!#=:,Z!#=:~!#=:R!yu$]p+01\!{C$p!#{=9T!#=:+Q!yD3P!w,&>f=O3S89O3O2S8:!#=:'=O2O2f=!#hMH7=Q5!#{c%!$hZ4!xI/89!#3]$;!#9~5VO2S8!|f?!u>$!{D,4u!#i''^!}J95J!#32%=!sm3R!#45+!#jF+pQ6EQ80!#45G5r!t%&>!u7,W!~z,!#426^!#420!s]+UO2S8?!un4!#7Y$S8@Q7<Q86!#4P?WO2S8A!#4PSQ!#j/7h!sY;Q8A!#j/4L!t5?8:!#4;,bQ7}!#4;'|Q5uf{!#4<%Y!#dA-!$Rt1!~};<f;!~}-S8BQ5vO3Q6_!#O}&SQ60O3S8CdS8DQ8CQ5wQ1BQ60!sD$!$3m%mhS8E!$R%%!t25?f>!{}%F!zt%Gf0O2S8H!t9$!#~K$f1Q1Sf0!$Qd$24Q!st+!{I$!#@:$I!ti%!$1'$8G!tN+Q8E!%%n%S8J!sz/0Q1NQ8F!'@Q,:!#El%8Kg01nEQ8FO1S8L!tE/8K!sq&M!t=%1!#ZH$W!t:,1!u5%N!sF&MQ!#e%&S8O!#|B%8PQ6U!sX,2f1O2S8Q!sX$S8R!#P^%8R!sd&3f2O3S8S!$<x'on!t4%f1n20!#9,&12!s-%!#\y$!$AC&!tn%8P!x^$=!s+$>!up%!wI/Af@!#eH$!'De@!s%~!s%:|!$UX2!s$sS8TO2S8U!$;:%S8V!{@&!s9$O3S8WQ!#|z~!#|z6WfB!#;Z,^!#;Z~!#;ZRbp+01ap+01`p+01_p!#;d/!#R4,!#;Z+U!#;Z2T!z3&BfAO3S8X!~[%Y!#;Z'AO2S8ZO2fA!#;]H8@Q4u!#5T%!$eJ9!#;]%XO2S8[!#8m7ZO2S8\!#6d=p!#9:&]!#6i'k!#;`&!#O>2!se'6E!#9T%^!sp3VO2S8_O2S8!#~6%!$8I+pQ4tQ8>!#;fG7<!t/&a!u@,[O2S8b!u~9!#;i$b!#;i9Y!#:r2cQ5b!t/&c!#9z,c!#?m&S8d!#;w?!tY$e!#;wSU!#Uy/8f!w7+!$$z91^Q8e!#;z3!$>64!#;z/!$h?-hQ8=!#;z&p+01AQ53p!%\\$Pp+01]!$#121BQ8[!#9X%1BQ1Nf0Q8T!#:%$!#9U,^Q8Z!#cx,8gg020N!{b+!$eS%BQ1NQ8g!sg,!t0&1N!#eA+BO2S8!&9A,S8i!sV&!tR&!#;%$!tJ,8ig0224Q!sN$!#en+c!#en6c!#en/8j!#en;c!sW-!#en-c!#en;!vd$O4S8kQ8j!#et%d!#et1d!tE%lQ6d!ug,DO2S8m!te/n!ug&!s`$8n!s1,!s<,!vP/F!#:m%!#j{$8TO!#f,3dp!#p0$RO2S8o!#fn+X!#fn4Z!$:x68p!#fq9BQ1UQ6og022WS8qg023CS8rQ1Bg023lS8s!s1%4U!sR$a!uY+tg0256S8!#6-$K!wr+1S8vO2O3Q!sk$Q!sF,!$^:$8w!s9'LO2S8xO3O3g025_S8yO2!#hQ&O3!$<]+26KS8z!sr$!s+$!$RY$!||${f2!#yy&O4f!#z,'O4!#p?'!#i%9!#hT-!#iKU!$Rw%6O2S8|Q70Q!#p_+!s}_8|Q7Jg026iQ1BQ7fQ13Q1yO1O3!t+4G!#kP[~!$?@G6~Q!$?;'!zN$!$?8&O8O8!#k}Bi2P4__x!#VD$P!y}'o!#E6&Q1^f1!#sD$8}O3Q1pf3!%f`/SQ1^f3!|^/~O2Q1pQ8~!|'6!#m$-!s+$Pf0!#=]2]Q2>O3O2Q2FfAfBfEO5!#m>@i2Q!$TN%!#ts$Q!#mI-!#5d,8i!#5\$!#4c'd!#4c6d!#4c/90!#4c;d!sW-!#4c-d!#4c?AO4S91Q90!#4c%e!#4c1e!tE%2Q8oQ!~g7p-!#Lp$!#r]1!}'/!|h&f1Q6q!|yQ!#zQF!|]%PO2S93!#z\'72!|bg!{\%9!|P3g027L!s]7f3O6!{HGR4__p!$6d$R!v^'!y$$!$[o$3Q7of3!z_:Rf0Q7OQ2Ff7fAO4!zHA!z7/!s+$:!s+%!#u@%!s4%K!s@/!s8'!$H=,8BQ5=O3Q!#RU9Q8H!sF$!#Qw9I!sc%!#Qd5J!s]/0Q8KQ!#Q8-M!s^%1!#Q,1N!$Iq%280S94Q8OO1!#:D%95Q94Q6UO!#UA&8Q!sR$S96!#;O%96Q94Q8S!sY'g028I!#PoC!$op%!tX&95!wL$9!s+$0Q8V!sy$WO1!%%#%5xQ8]Q5yQ!%&&'!}#'!%&/$!#Cw+3S97O2S98O!%&4'!%L^%99Q1=Q7VQ99Q!$32'^f0!$3101<g028jS9:Q1>Q1;g029US9;!s1%:>S9<Q1>g02:\S9=f0O1O4O3S9>O2S9?Q2Pi2S2bsn101!ug%21112S00!t'+;\S9@Q1]Q1>fCO2O1S9AO2S9B!w|&;S9C!%'n1p+01UQ98O2O2Q!sD%7WQ!$5/-!su%BO2S9DQ7YO3S9EO2Q7!xP$!up-f0Q!tt$!tn69BO3i2T1o!tT$T!tQ&9@Q9DO1S9F!vm&99Q6DQ!t|,Q58Q9!%#L$<Q9FO2S9GO2Q!v^'Q!vY$Q!vT$Q9=Q9E!vP%g02=4!t%$O6!wU,]Q8f!wV,f:!'C`3Q8]O2!v$'61!v7-6!%>q%8]!%-9+97O3S9HO3S9Ig02>Z!sD$z!s>$!{z%99g02@@!tM+9I!#7y'7VQ9>!uZ$SS9JO5S9KQ9G!$-Q%99Q!s5$Q99!%-q+!#U6~!#U6,XfC!#U6,_!#U6~!#U6Rcp!#U;4!#iy1!#U;$!#U6+V!#>W2U!#U6%CfBO3S9LO3O2S9MO2Q8hO2fBOMO6S9N!#R6<!s+$8=Q4h!#Pt$9OQ!%&l:!tI%9!#Oa0S9PQ8!$bT38!%>Q%9QQ5^!#Th&!#vl1!#SN&!#TW+WO2O2S9R!#TT%!#U?'pQ5LQ!#R]$S9S!#vND!#WG$S9T!#Su+\O2S9U!uN9!#Mn,!#R0+!#WF'8^Q5kQ8!uc&V!#T-;!t0$!&Tq&O2S9X!tl:!#T13V!#i&6!#YT;^Q9W!#T-0S9Y!#W{/!s]79MO2S9Z!#T4'!#XD$S9[!uM%\!#T:$BQ56p+01A!#T:%^!%9:A!s%+!%9:7EQ!%`&-!#a9%9!s96^!%8v%9!%`C$9_g02Afg02BRQ5=!%8U%!%8p-!sk$!sQ$`!%9>,IO1S9a!%a~,!sL&Q97O5S9b!$,C;!{%/9QQ9B!zp$S9c!zs%!z1'9\O4S9dp!%h_-!%8y-!%WT'O2S9e!vf8O7S9fQ!%8y-9_O2S9gO!%8y16O2Q9g!%8y29_!%8y@!uZ$O4O2S9hO!%8y,!s^$9hO3dg02C!#6}$!t_%!tl%!#8[%_Q9HO3!#7z'9JQ9AQ!$&t$1Yg02DgS9iQ1AO2Q4EQ!s1$g02EPg02F9!w;$<Q9`f0!}S=!|`%>Q4t!zx&jQ!$q>:!#jQ-DfCO3S9k!#4$/Q!~-,!sf'9R!s}&l!|N$!#3}%7!x[1T!#3}2X!}f%m!#3}$!#4T+p!~W/n!#3}D!#6@&o!#3}+]O2S9p!uW9!#M0,!#3},!zF'8aQ5^Q8^!tL%q!#3};!t0$r!#3},s!tl:!#3}3W!#3}6!#8J;^Q9r!#3}2t!#ee5!x3<!#5@$9k!#:@$u!#5@,!#8&$S9v!ub%wO4O5p+01C!zV&56Q5QO3!}-%2P!sC%_!%3Q'0!$2T%9fO2S9xf0g02FiQ9xO1O;!#?S%9NQ!}o'!}P:!%GLH!%GO7!s>2E!s%4y!#5G2!s7-S9z!sD1O1S9{!s95|!#5z&|!#5O$}Q!%Gm-!%ph-!sd$!%Ge,OQ3|!#Ir$!sF&z!sF,!#J+$9yO1S9~!#J=%9~!t0$:0O4S:1!$<PA!#>m>^Q9M!+1m&5!u<$:2O2S:3O2S:4!{Z0!#6i-S:5!#6l':6!#6l8!wB-!&8[$O1S:!%KH+2S:8!#6~9!#6{0}O2S:9!#6{19eO2Q:9!#6{3}!#6{@!vJ$O4O2S::!#6{/}O1Q::O3dQ!%HqL!#5o16D!}%%:;!#5N-9!%qg&!#M9'D!%/Q$!#:^$:<!#5T$!#4j&9w!#=|$CQ!v<%B!v<&_!$5P3<Q62Q63Q9Z!#J=+:0O3O3S:=Q:4g02HJS:>Q1<Q:=!#4D1Q9ZO2Q:!#3/$:4Q65!sn$z!sh$Q61Q9M!sD%6O5!}U,!xX'!x#:!}UC4!s;=EQ!+HP$S:?!|e4:@!s95A!|x&:A!{n%BQ!%Qg2K!|]/!si$!|},!#?g-!t?$!|x-x!#T/&!$T6$:CO4S:D!|p0!{b%!xM&VQ!#DsOxO!|m$E!#Dq,!#DH&!#Cn$O4S:F!|_9EQ!|M,S:GO2S:H!|PG:BO2S:I!|P2:8O2Q:I!|P3:B!|PBD!|P+J!|P/!s^$:J!|P`!#4H2u!zB$S:K!#<l,S:LQ9UQ!|F/S:M!wW-qQ!#<M1:;Q6HQ!#;O&!#:`$!|s+H!|sI8_!|s-C!|s%NQ:EQ!|n&N!|n38_O!$Zj%2Q:EQ65!si$z!sc$!#U=%!x|&!|p1!xi&!xG:!|p4!#:u-!%[a?!s%9EQ!&,0,:O!|v3!s$,S:P!s95Q!};'Q!|9%Rg02Hh!%[X5!sc$!&+[,EQ1b!si%S!sE$OO1S:TQ4YQ:SQ:T!st%UO2S:V!}/&!v6'6?!{W:S:W!{Z1RO2S:X!{Z3HO2Q:X!{Z4R!{ZBV!{Z+Y!{Z0RO1Q:Y!s^$!$LI6!zVA!#3/=W!#nx$:Z!#C{/!{%1S:[!{+&!%Cn$!{'=9!#C&%:HQ5OQ:S!s2$UO3O3Q6?g02ITQ:GQ6>!wD$U!#m&%6>O2O5O4Q!%VN$9NQ:W!#`S-fC!#bn$!#[i~!#[i,Yf!%/t-`!#[i~!#[iRdp!#[n4!$Fi6Z!#[i+WQ9uO!$1U&CO2S:\O2S:]fC!%Br:!#5L$!ya&lQ!%`o+!#>z,!y#+!|5&!y$77!#cj%!$#f28l!#~>%W!#~>$:^!#~>+W!#~>4Y!#~>6:_!#~>@Q8q!#}G&s!s+$tQ8wO3Q8xO3Q!#}08!#r~&{!#rl-S:`!#ro`!#ri$!#Fp%2S:a!#|M8!skA{!$n|+:a!#zd%:2O2!#|7'!#r>B!s+$!#zX'MQ1Bf1Q7h!$@r'1Q1^f!#C'%3!#ywF\Q1l!$?\$!yn$IO2fAO3!tA$!$z7H!#ye%hQ:3!#qA':\Q!%Mw~!%Mw0ZfE!~D-a!~D~!~DTep!~I5_p!~I6!~D,X!wg3W!#Xy%EfD!%&p$S:bO2Q8mO2S:cfD!%NOF8dQ5L!#8a$!#U,+!#9:/f0!#Yw/p!#9e29!&2n&!sY-E!sY%!#3Y%!$O<0!#Xz&!sQ%!~\$!#FC$d!#Z'%!#ZZ'p!#X]+!#Z$D!#\L%:e!t+%!vi$O2S:f!uK8!$#L-!#\L59TQ5iQ8aO!$<+>!t,$g!$<+SX!#CN%!#<x&!#F0=:g!$;|3!$b]4!sZ/:bO2S:h!#J+'!#]b&!#Ex&D!#7q%C!#7q%`!#7q3J!#|X%1^!}a$xO2S:i!#3X'!zHD!%Bd,3S:j!xG%k!{&-f0!z`&!#|q&Q!%mf1WQ2GQ8vO1S:lO2S:m!#;,-!%,3%7!#;-%O1S:n!#G='nO2S:o!%,A':ZQ!s4$!%+yI:mQ:ZQ!%m@^!%lS$W!tx%!%lS'WO2Q:lQ1x!%,}Q8vQ1x!#As%!uX$<OBQ:oQ:o!s;&:oO2O<Q!$/k29!$|7,EO2S:p!$|7-:pO!$|7+Y!$|71Y!#=/4[!$|7L!$0[4!#<F,!$-n@gQ70Q!%dp%!%'F'!#;Q&7fO3O3Q:a!$8a+!#;NQQ7h!y[%f0Q8}O2f1O!%c['!#;C'!yn+KO2!#jB$_!$|GT!%c=1W!%'R5V!#iV&!|91q!#Zd%:o!%'Z,!{\'!|{$!sI$2S:r!{w/:iO2Q:\O2O3eQ9uf;!$7L':rQ:]!#<e+kQ!#<e~!#<e0[fF!#<e,b!#<e~!#<eRfp!#<j4!$S0+!#<j,f0fE!#<-GcQ5!$s]%!$w44!#7o%u!}B&!#7n-:!%}}3:d!#<64F!#<6/!tH1!#;0&!#<6+!#OE%n!#<b/p!#:h+!$fMDL!tQ-!v4$O!$fJ?f!#<,1!#>Z&9oQ6HQ9T!#<,?_O2S:s!#<,SY!#<,2|!sT;Q:s!#<,47!t0@!#:t0XQ1V!$sQ1!#?v+!#<?$E!#<?%D!#<?%a!#<?5!%cj$!#Cw6!$ZG1!#OL7p!$ZQ+:jfDfEp!%dU>!%dP<p+01IQ:hp!%+_/!%+J6ffCf~f}f>OYQ:cf0O6pB212KQ:K!s3-9Ag02K5fC!#Ob6:^Q!#N|;!%=@<!$L#:!$Io87n!#MhDJQ!%aO,S:t!#NJ':t!%6FGsQ1WQ7oQ1pf1!%ab%!#MP-f0fJfC!#8uG!#8o&2O6O4OB!s$%!s:$L!s+$!$@bA!%W#:!s+$NOBi2U3ZL!%>T$Ui2V3ZL!sH%Vi2W3RD!s3%Wi2X3BR!s3%X!%WUmK!%WU77RO2S:u!%WP&!&My~!&My~!&My=7!+\F$:vO!&}R8:uO3S:wO2O2Q:w!&}R0FQ5n!t:1!}>2OQ5!#z^$p!%nt65pQ5_fy!%6K+!tS%!#4v,7!$x,$5jQ2JQ5qQ2M!%oL&OOftQ42!&G{8!%YCAi2Y2d!sD%Yi2Z2b!s2%Z!$Eg$i2[1l!$A2$[!zl%2112J12[fgfEfAf5f1O5Q5I!z5hC!'+_7~O2S:x!z4'J!z4~!z4T!#7@6!#737!z4,A!z43@f~!$xA%!z08xO3S:!'9-$:yOMf0O7f0i2\2HP!wo$\i2]3ms'!s3$]O:i2^3_H!#:J$^!xi%!x9%n2011000010121!$Jx,!#4A$2!sLCi2_4DPOS!s4$_!sTE`3_H!%S@$`!sS'1!tO?3!tuH4!tGEa3_H5!s3$a!sSEb3_H!{p%b!sSEc3_H!|K%c!sSEd3_H!|~%d!sSEe3_H!}/%e!vKCi2f3_H!s3%f!t$Eg2_H!s2$g!sR?2!sR$h4ROOM!sT$hi2i3FR!s3%i!s+$5i2j2H!#<=$ji2k2H!wY%ki2l2fc!s2$li2m1F!s1$mi2n2t!xp%ni2o2t!w[%oi2p2t!w:%pi2q2t!vq%qi2r3s4v!s3$ri2s2a!{+%si2t2a!so%ti2u2a!so%ui2v2a!so%vi2w2a!so%wi2x2a!wA%xi2y2a!vx%yi2z2a!v7%zi2{2t!sJ%{i2|2t!sJ%|i2}2t!sJ%}i2~2r!&:q$~i302d!|s$3!sD%;i312dp!s8$1i324file!s4$!s|%8i334rsa!uF$33i342t!sT%4i352g!s2%5i363sp!sy$36i372lo!s2$!uq%=i381s!s7$8i393m!xF%39i3:4s0st!s4$:i3;1!wF$3;i3<1k!s1$<g02LW!#6%?!#7,6!#6?~!#6?0Q1SOFei3=4GZPC!u&$=o").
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
  ltac2:(KReplay.run1z (kr_t_HarnessCase ()) [] "#1K^p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g02SHg001XS10p,2Stp,3ptrp,2DSp,2ISp,2Clp,4gopsp,5gfuelg0034p,8stack_ofp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,5wr_okOFg004WS11!t[&2Stg0056S12g005YS13g0067S14Q!s%1g006\S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g007AS1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag007cS1BQ1<!s%%g008AS1CQ1<O1Q1=g008a!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Mg00:>Q!ut$:jS1E!uk$!uc&FO1S1GQ1<O2!uG'!ug$HO1S1Ig00;OS1JfRg00;iS1Kg00<HS1LO1O2g00<gS1MQ1Bg00=AS1NfEg00=aS1O!t3$E!s+'!t<&PO1S1Q!s2%RO2Q1O!sD$!w8$SO1S1TO3g00>?S1U!y~@!y_%8GZ_STACK!yju6clientfSfRfQfNfMfKfJfPfOfIfHfGg00?bS1VQ1BfFfEO3S1WOOg00@Bf3O1g00AZ!u23fVfKO5f2Q!uR~!uRPVfUfTfQfP!uV$SfRfLfKfJQ!uM%IfHO3S1X!uM$C<S1Y!sn%fWfVfUg00CWS1Zg00D7S1[!uC%Q1BO2O1S1\fQfOfRO7Q1Y!tG'!s_$TfUfSfQQ1ZQ1[!{@%!sX%]!sR&!t1&TfSg00DWS1^!vF5!uY5fMO6g00F8S1_Q1;g00F^S1`g00G;S1aQ1;fQO2S1bg00GeS1c!~`2Q!{o%dO1S1eO1!s$%S1fO2O2S1g!uB+g00HCS1hQ!#5^;!#5:ifTfSfLfMOB!tD%IbS1i!yh4MO4!sE%KES1j!sE=LgS1kfSfQfNO3!s9%NJS1lQ10fSfKg00OgS1m!xh&JfIO3S1nO1!sf'QES1o!#46&!s7$fS1pg00RBS1qf0O2S1rg00R`S1sf0Q!~]&4Q1:!vg%tO1S1u!vl%vi201xpB0120S1wQ1n!tb$!zV,WfTQ1g!te$S<S1x!tD$nO2S1yO5Q1YQ1sQ1qfKO2!s3$pQ1`fKQ1yO2fR!s:&sQ1yg00TWS1z!t\'!#42%{!#3|&!s%+!s?&|!s,%}O1S1~O2S20!t/-Q1`fR!}L-!#4k%4!s%=tO1S21O1S22!yg'!ym&23O1S24O2Q1b!t1&M!uZ$NQ1b!s}$8O1S25O2Q1qO3!tO$bQ1zQ!u23FO1S26O1S27O1S28O1O2S29O2!s$?g00U4S2:!#:=%0!}>$Dg00VQS2;O2S2<g00W1S2=g00XTS2>!sQ$O1!{S6!#>-$4h!#>5,fNg00YmS2?g00ZJS2@!#:Y&g00[kS2AQ1TfJO2S2BO3O9fUg00]RS2C!#5l~!#5lLYfXfWfV!#8H%PfOg00_6S2DQ1`fLQ!zM&!|7$KfJO3S2EO2S2FO2!sB%g00_SS2GQ!uo,Q2BO3S2HO2O2Q2HOMg00`0S2Ig00aJS2JfIQ1_Q1;!z#$aQ1;fRO2S2KQ!#40$!tV$HfGfFfR!sO%fMO2fEfDfCfBfAf@f?f>!si+fL!y=$5O1!t?$!sW%LO2f=!sI'!t+$L!s4&!u1%!s?%x!~^$!s],g00bdS2MfYO1!sL,!zB/SO1S2N!{B&2S2O!u@,2KQ!#6g2!sT$P!{p,Q!t9,!|^1E!s21!s%+9!|Z1!s$-2S2Rf<f;f:f9OOf8!u7+cDQ1T!sG%Sf7g00dcS2TQ1<O1S2UfTg00eES2VQ10O1O7O7f0!#9}%!xy$Q1\fSfQfT!#:k0ZfYfWfXfVfTQ!#:[0ZfWfVQ!#:VIPO6!xi3TO2S2W!xi&S2XfRfU!t-$Q!#9n~!#9n&WfVfOfPOB!t?$!#9i4PO4!s@$j!s@<kfVfTfQO3!s4$lQ10fVfNQ!#9U'MfLO3S2Y!#9U%Q!#9P%wQ2Y!#8W1ZfWQ2XfN!}'&2YO2S2Z!#8R-N!#8R-NQ2ZO2fU!#8R'2ZQ!#7k3U!#7k024O2Q2W!#7,12WQ!#6}/2WQ!#6UB!y2/[fZfX!y6$U!y22[!yh%!y2IQ!y25UO2S2[!y2+\fSfV!y2~!y22XfWfPfQ!y2<Q!y2<!s@'kfWfUfR!y2/WfO!y2,NfMO3S2]!y25]!y22[fXQ2\fO!y2']O2S2^!y2/O!y2/OQ2^O2fV!y2,^!y25V!y27[!y23[!y22[!y2BQ!#<Z,2<Q2=Q!#<@RRQ2?!#9E/AQ1TfNO2S2_O3O9fYQ!#<+~!#<+N]f\!{e$W!#J|%SQ!#<#$P!#<#/OfNO3S2`O2S2aO!#<#%Q!#;z1_O3S2b!v`%bOMQ2IQ2JfM!{y3VO2S2c!#;p&UfT!#L4$fV!#;?%QO2!#Nr$fF!#;x&!#;p+P!#;p5PO2S2dfAQ!#;h+aO!#;h0!wA$e!s;+2Mf]O1O2Q!#;D/cQ!#:}%2R!#=7$f=OOf<Q2Sf;Q2UfXQ!#9j1!#3D%]f\fZf[fYfW!#3D1^f[fZ!#3DJT!#3D4XO2S2f!#3D'gfVfY!#3D~!#3D0[fZfSfT!#3D;T!#3D;!s@'kfZfXfU!#3D-ZfR!#3D+QfPO3S2h!#3D4h!#3D1^f[Q2gfR!z8'hO2S2i!#3D-R!#3D-RQ2iO2fY!#3D+i!#3D4Y!#3D6f!#3D2f!#3D1f!#3DB!xl+_f\f[!xlKU!xl5YO2S2j!xl+kfWfZ!xl~!xl2\f[fTfU!xl<U!xl<!s@'k!{z$V!xl/[fS!xl,RfQO3S2l!xl5l!xl2_f\Q2kfS!xl'lO2S2m!xl/S!xl/SQ2mO2fZ!xl,m!xl5Z!xl7j!xl3j!xl2j!xl@!#90dV!#907RO2S2nO3O9f]!#90~!#90Oaf`f_!#59$!#HG%!#90$T!#90/SfRO3S2oO2S2p!#90:nO3S2q!v`%q!#90'Q!{w3ZO2S2r!#90&YfXfPfOfNfZ!#8W%UO2S2sfM!#9G%!#9;%!#93+T!#935TO2S2tfE!#93,p!#931R!}6%u!#93+a!#934r!#93,!#OL%OOf@Q2Sf?Q2Uf\Q!#Kw6af^f]!#3%JW!#3%4[O2!v,,\!~{~!~{2_f^fWfX!~{<X!~{<!s@'kf^f\fY!~{/^fV!~{,UfTO3S2v!~{5v!~{2bf_!v53\O2S2w!v8'V!z3'vO2S2x!#3=-V!#3=-VQ2xO2f]!#3=+x!#3=4]!#3=6w!#3=2w!#3=1w!#3=@!w|~!w|/`f_fXfY!w|<Y!w|<!s@'kf_f]fZ!w|/_fW!w|,VfUO3S2y!w|5y!w|2cf`!w|3]O2S2z!w|'W!w|'yO2S2{!w|/W!w|/WQ2{O2f^!w|,{!w|5^!w|7z!w|3z!w|2z!w|>!#89dZ!#897VO2S2|O3O9fa!#89~!#89Oefdfcfb!~U$]f\f[!#89%X!#89/WfVO3S2}O2S2~!#89:|O3S30!v`$30!#89'U!xz3^O2S31!xz']f\fTfSfRf^!#7]%Y!#_K%OfN!#8>&!#86+X!#865XO2fI!#83,~!#831VO2S3!#]r+2Mfe!#83331!#83,!#Kg%OOfDQ2SfCQ2Uf`!#830!~3~!~3,bfafZf[!~3<\!~3<!s@'kfbf`f]!~3/bfZ!~3,YfXO3S33!~3433!~32ffc!x73`O2S34!x7'Z!y'&33O2S35!~3/Z!~3/ZQ35O2fa!~3+35!~35a!~3634!~3234!~3134!~3?!va9]!va<!s@'kfcfaf^!va/cf[!va,ZfYO3S36!va56!va2gfd!va3aO2S37!va'[!va'6O2S38!va/[!va/[Q38O2fb!va,8!va5b!va77!va37!va27!va<!#5ld^!#5l7ZO2S39O3O9fe!#5l~!#5lOifhfgfffc!}:$`f_!#5l%\!#5l/[fZO!{T$:!#5i939O3S3;!v]$3;!#5i'Y!xu3bO2S3<!xu'af`!#o^%b!#58%]!#YD%!#on'fN!#5i+\!#5i5\O2fM!#5i+!to%!#5i,ZO!#5f/i!#5f4<!#5f,!#HB%OOfHQ2SfGQ2Ufd!#5f2!|j5_!|j<`!|j+ffdfa!|j/ff^!|j,]f\O3S3=!|j5=!|j2jfg!vs3dO2S3>!vs'^!|j'=O2S3?!|j/^!|j/^Q3?O2fe!|j,?!|j5e!|j7>!|j3>!|j2>!|j=!vE9a!vE+gfefb!vE/gf_!vE,^f]O3S3@!vE5@!vE2kfh!vE3eO2S3A!vE'_!vE'@O2S3B!vE/_!vE/_Q3BO2ff!vE,B!vE5f!vE7A!vE3A!vE2A!vE:!#4/db!#4/7^O2S3CO3O9fi!#4/~!#4/Omflfkfjfgff!#C%$!#4/%`!#4//_f^!#4/$D!#4/:CO3S3E!v]$3E!#4/']!xs3fO2S3F!xs'efd!#ga%f!#3V%a!#TC%!#gq'!#{C&!tb&!#4/3`O2fQ!#4/,D!#4/1^O!#4//m!#4/4F!#4/,!#D;%OOfLQ2SfKQ2Ufh!#4/2!|N5c!|N+jfhfe!|N/jfb!|N,af`O3S3G!|N5G!|N2nfk!vY3hO2S3H!vY'b!|N'GO2S3I!|N/b!|N/bQ3IO2fi!|N,I!|N5i!|N7H!|N3H!|N2H!|N;!v%%kfiff!v%/kfc!v%,bfaO3S3J!v%5J!v%2ofl!v%3iO2S3!$%_'c!v%'JO2S3L!v%/c!v%/cQ3LO2fj!v%,L!v%5j!v%7K!v%3K!v%2K!v%8!#3Odf!#3O7bO2S3MO3O9fm!#3O~!#3OOqfpfofnfkfj!#@d$!#3O%d!#3O/cfb!#3O$N!#3O:MO3S3O!v]$3O!#3O'a!xq3jO2S3P!xq'ifh!#b$%j!~v&e!#OY%!#b8'!#rz&!tb&!#3O3dO2fU!#3O,N!#3O1bO!#3O/q!#3O4P!#3O,!#Ay%OOfPQ2SfOQ2Ufl!#3O2kfmfkfh!|2/nff!|2,efdO3S3Q!|25Q!|22rfo!v?3lO2S3R!v?'f!|2'QO2S3S!|2/f!|2/fQ3SO2fm!|2,S!|25m!|27R!|23R!|22R!|29!uq+ofg!uq,ffeO3S3T!uq5T!uq2sfp!uq3mO2S3U!uq'g!uq'TO2S3V!uq/g!uq/gQ3VO2fn!uq,V!uq5n!uq7U!uq3U!uq2U!uq6!~{ej!~{8fO2S3W!~{$q!~{~!~{Quftfsfrfofn!#?X$!~{&h!~{0gff!~{%X!~{;WO3S3Y!v]$3Y!~{+e!xo3nO2S3Z!xo'mfl!#\j%n!~J&i!#Lk%!#\z'!#lm&!tb&!~{4hO2fY!~{-X!~{2fO!~{0u!~{5Z!~{-!#@m%OOfTQ2SfSQ2Ufp!~{3!{z$qfi!{z,hfgO!#Y74!sB%ifhO3S3[!|'2vfs!v:3pO2S3\!v:'j!|''[O2S3]!|'/j!|'/jQ3]O2fq!|',]!|'5q!|'7\!|'3\!|'2\!|'7!uX5jfiO3S3^!uX2wft!uX3qO2S3_!uX'k!uX'^O2S3`!uX/k!uX/kQ3`O2fr!uX,`!uX5r!uX7_!uX3_!uX2_!uX4!~[en!~[8jO2S3a!~[$u!~[~!~[Qyfxfwfv!~_$qfpfo!~[&l!~[0kfj!~[%b!~[;aO3S3c!v]$3c!~[+i!xm3rO2S3d!xm'qfp!#YY%r!~&&m!#K?%!#Yi'!#g7&!tb&!~[4lO2f]!~[-b!~[2jO!~[0y!~[5d!~[-!#?y%OOfXQ2SfWQ2Uft!~[3!{a1lfkO!#dU2zfw!uo3tO2S3e!uo'n!v|0mfl!v|%f!{g/n!{g/nQ3fO2fu!{g,f!{g5u!{g7e!{g3e!{g2e!{g5!uB/{fx!uB3uO2S3g!uB'o!uB0nfm!uB%h!uB/o!uB/oQ3hO2fv!uB,h!uB5v!uB7g!uB3g!uB2g!uB2!~%er!~%8nO2S3i!~%$y!~%~!~%Q}f|f{fz!~,$uftfs!~%&p!wg0ofn!wg%j!~%;iO3S3k!v]$3k!~%+m!xt3vO2S3l!xt'uft!#WS%v!}P&q!#Iq%!#Wc'!#cO&!tb&!~%4pO2fa!~%-j!~%2nO!~%0}!~%5l!~%-!#?#%OOf\Q2Sf[Q2Ufx!$'&2!vY,z!uU3wO!$&X'q!v_0pfoO3O2!{E/r!{E/r!sT0qfp!w5%mO2fy!{Y,!$3w5y!{Y6!tZ%xO2S3n!{c3n!{c2n!{c3!tn+s!tn/s!tn0rfq!tn%oO2fz!tn,o!tn5z!tn<yO2S3p!tn3p!tn2p!tn0!}Qev!}Q8rO2S3q!}Q$}!}Q~!}QPp+01Bp+01Ap+01@f~!}^$yfxfw!}Z&t!w[0sfr!w[%!yo$!}Z7qO3S3s!}Z%s!}Z+q!{'3zO2S3t!{-'yfx!#U^%!{T&fu!#HP%!#Un'!#`z&!tb&!}Z4tO2fe!}Z-rO!}Z1r!}Z0!un$!}]5t!}]-!#>%%OOf`Q2Sf_Q2Uf|!#<`2!{'$u!{'/v!vN0uft!vN%uO2f}!{',u!{'5}!{'<|O2S3v!{'3v!{'2v!{'1!t_+w!t_0vfu!t_%wO2f~!t_,w!t_5~!t_<}O2S3x!t_3x!t_2x!t_-!|bez!|b8vO2S3yO3O9!x@$!|e~!|eTFp+01Ep+01Dp+01C!|o'}f|f{!|k&x!wb0wfv!wb%z!|k;yO3S3{!|k%{!|k+u!|k3~O2S3|!|k'}f|!#SN%~!|:&y!#F`%!#S^'!#^>&!tb&!|k4xO2fi!|k-z!|k2v!|k4F!|k5|!|k-!#<k%OOfdQ2SfcQ2Up+01A!|n3!{$$y!vD0xfwO3O2O2!sW$!{$+!sI/yfxO3O2!{94!#5D$!{<:!su&S3}!{?3}!{?2}!{?/!tL5zfy!tL<C!tL?BO2S3~!tL3~!tL2~!tL+!|ce~!|c8zO2S40!|c'F!|c~!|cTJp+01Ip+01Hp+01G!|m1!#:h,!|o&|!w`0{fz!|o$41!|o:40O3S4!v{%42!|o+y!|o2!t?$O2S43!|r&!tK,!#Qk$!sG$!|J&}!#EZ%!#Q~'!#\>&!tn&!|{4|O2fm!|{,41!|{2z!|{4J!|{443!|{-!#<4%OOfhQ2Sfg!|{&E!#:k5!vK-|f{!{,<F!{,?EO2S44!{,24!$4{14!$4{+g00fi!{/a!wF$!{28}O2S45O3O9S46p+01I!{5~!{5T!x+$Lp+01Kp!{D'!{:$!#932!{5%p!{@$!wk/~f}!{8%7!{8;5O3S48!{8%8OMS49!#3=1!v5'49O6!{V&|!{V6FO2S4:!{V-!tl%!#D^$!sG$!s[%p!#6E$!#Z[%!{_+!sx+!u:&!{\3!s=$O2fp!{_-7!{_2}!{_4M!{_5:!{_-!#:~%OO!#{]+!$xG7E!$xJ,!s5'26O1S4;O1S4<!$xI+S4=O1S4>!s2%?!s=,@O2S4Afj!|j&H!|j,!wQ%!%6H~!%6HNp!z45!#6H+!z/,!#6f+!#6W,!z2%!wp$f0O3OO!#h=$!sV+B!#hC'!sU$f1!#hF&!#]-/!sP$f2!#]1$p!y$&D!{</!tE$f3!#=|+KO2!#4L1!sZ$f4!#4O'g00hJS4B!{:$:!#3SdH!#3S75O2S4C!#;_&O!#3P~!#3PRSp+01Rp+01Qp+01Pp!#3d9I!#3P+F!vo3Ef5!#3S$!$0}:4CO3S4!$0}$4EOM!#37&p!#;5+!#3:/LO2S4!$1,&S4G!tY1!#=D,!sS$!~g,GO2S4H!#GR&!#QG'!#3I-F!#3I-S4I!sc,FO2S4Jfv!#3O,!$1T25!#3O3SO1O2S4K!#3R0!$1Z&S4LQ2R!#4{&OOfqQ4Afp!~J&N!#<6,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5f}!#33~!#33R!#:<;!#BU+!#Bn+!#B_-!#:?%Q1Z!yS$!#360!sY$A!#36/@!sP-!#3<8A!sH-!#3B,C!{-3B!sN-!#3H%J!#3H7C!sO/!#3N&icS4M!#3N3g00kHS4N!#3SC!%:B$Q1BO2S4O!s`$2U4S4P!#45E!#4-+G!{E'Q1{O9Q4O!s}+!sm'Q2<O2f0g00nB!tcE!u7$o\S4QQ1DQ2;f1g02QBf0Q1qO2O4O7i262x0i271fi281rn2001126000120127128!%A?%4R!#5W$N!#5W~!#5WR!#5R1Op!#5R5p!#8$$!#5W&E!#9H3!x~/S4SO2S4!$m&'!s@&2S4UO2!s5+MO6!#5W%B!#5W5KO2S4V!#5W'W!tY1!#_Z&!sP$Q4J!#5E0!#h}&!t{,!#5G-X!#5G+EO2S4Yfu!#5G,!u0$!$$'&4UO2S4[!#5F/R!u@%\!#5F0V!#5F']Q2R!#CA&OOS4^fpQ4Afo!#5I%M!#5I&g010\S4_Q1H!tn$E!%;U64!#BR6!%;s-4!sM4!s%%PO1S4`!#B\-a!s3/bO1!s$AS4cg011?S4dQ1HQ4cO2O3S4eg0122S4fg012^Q4_Q!|~%27O1S4gQ4d!s7&!t0$2O3!sI'q!sA-a!sA-3Q1QO1S4h!#E60!uM$4`O1S4i!tc/jQ4dQ4hQ4j!t^%kO4S4!#y9$6O1S4mQ2Ig013PS4nQ1<Q!s+@g014=!%>`$4og014jS4pQ1<fqO2Q4oO4Q!s5%xO2S4q!s8/~O2S4r!sr'o!s<%Q4[!s^&S4s!sQ'!zu$O2S4t!tN1!sZ+Y!t:1|O2S4u!sL32R!t$+vO4!t&/BO2S4w!uX7!sb&fv!sa+x!tB'!t_$y!t34O!sP+z!t1/AO2S4{!u592L!sZ+|!t>&zO2S4}!tT3s!sN+~O4!u9$2U!wd=!s\'w!s\'50!t^,KO2S51!vg4\!sR&!u1/IO2S52!t&9u!t&+3!s8&{O2S54!sN3t!sN+5!t',Q4WO2!u0>Q4X!xF1}O2S56!sL4]!u'6@O2S57!s}:Z!s}1yO2S58!u%3r!u%+9!w3%O4fpQ2;!{Z%5LS5:Q1;Q!#5/'1qO2S5;O3S5<!s9'O!#3t3!#4C1EQ4<O1S5=!}T+5>!s/'!#OD+5!uD$A!s|4EQ!#Oi,5BO2S5Cn010!s#$20000S5D!#634O7g0169S5EQ1=Q1IO1S5F!ul$IQ4eO2S5GO2Q1MQ5Fg016SS5HQ10Q4AO2Q5GO3dS5IQ5EQ2;g010<S5JO2S5KQ1M!s9%7US5LQ4eO1Q5J!sU$MQ!t:&[g018US5N!#@/$5OO1S5PQ4pQ5OQ4QQ!s?$Q4lQ4mO4O2S5Q!tX&Pg019AS5R!s~&Q!s~$Sg01:2S5T!w[%;TS5Ug01<\S5VQ2I!|&=!s+$59Q58!xw%57Q4sO4Q!{y,!x{+y!sH&6Q!#3=2CO2S5W!sy1!|q&Q4HO2Q!~a%!#3_'|Q54Q!{g%!}qE!#6%$S5X!t>,LO2S5Y!{44K!{e-!#5w'xQ4uQ53!|{/G!|{BI!{|+!#7;4L!t2-!#4t9!#LO,!#O9,!#G10!t0+}Q!#4q&O4fqf0!#L;72i291ypB0129!}/%Q!}&'g01=cS5ZO3g01>HS5[!s>$Ag01>mS5\Q4h!s7$kO3O3S5]Q!sG'!#?z&mO2S5^O3S5_!|@-101Q5Dg01?XS5`Q5<Q4@Q5@Q5BQ4mQ4hQ4k!{0$BQ!}I%a!s4'!{3$bO9O4Q5<Q2;!|,%f0O2S5c!|#%Q5<f0O3S5d!s3$dQ!#V+6!#IWF4O!sP$!#IGPK!#IG1!#Gi%R!#Gi~!#GiRVp+01!xt$Tp!#VQ&!#Gs+Np!#VQ'!#Gi+I!z/3H!#Gi/5eO2Q!#GV2S5f!~zF3Q4u!~X&WQ!#?q0NO2S5g!{l>p!#;|&hO2S5i!{Z&{!#3G3FO2S5j!}K:}!~_&k!t$3JO2S5lO2S5mQ!#?K0EO2S5n!sj'|Q4rQ50!|s%S5o!#3xA54!t?&p!sw,OO2S5q!~H9!#I?$VO1O2S5!#;s&O4S5s!sf,MO2S5!#C;3!#6s%S5uQ57Q5X!#4S,!#L14!tQ$v!#L1&5wO2S5x!vQ:!si0!y5&!#K{,5y!#4-'w!s\;Q5v!#KK&5z!#?>5DO2S5!#5X?5e!#5>+56Q4x!v4%|!s,%}ft!#4y$f1Q5AQ!#=F4~fs!#5a%Q!#Zv0:1KpB112:f1!#3W'g01A>S60O3g01A^S61!#;O$B<S62Q5Zg01C_S63Q13!#J#$64Q4_Q64Q1{Q4d!s/%O2O3S65O2S66O2!u?$MQ1<f0!v3'{O2S6!tR$;1bpB012;S68Q!t;$!wx-qQ66!uq$68Q5EQ1<Q6!#j`,!xA&Q5;O2S69!sR&g01DGS6:!sd+6g01F1S6;g01FYS6<Q5ZQ5\!tx$;Q65O3S6=O3S6>g01GES6?Q5ZQ64!sA$O6S6@!u4%Q6>Q67Q1<eO3S6AQ!#YI$5fQ!wH$5A!w+5Q!#PT8!#PN4EQ!%ne+S6BO1!s$1S6CQ!#OV$6C!vy%Dg01HjS6EQ6<!#OT+!wV%F!#O9+!sq$!#OT81:O1S6G!sD$65O4S6HQ4m!#4t+!~;55sQ!}/+5u!z_&67O2S6I!}%'5xQ!zU%!$P[+!#E1,!#EV+O2S6J!zU7Q5EQ!#Dh'6DO2S6KO2S6L!#Dk$Q!#Df$5AO2Q6KO3dQ!#DS&Q5LQ6D!#DN'6M!sp$!#D63!u\$O4O2S6N!#D6&Q5R!sa%6N!sa$Og01IVS6P!zK$<Q5UQ!#D&F4x!}S$!}[${Q4sO4S6QQ!#5B+!~8'5m!#4Z$6RQ4w!#7g3GO2S6S!w?1p!#7V2!v1$TO2S6U!#7V$!#8A+|!#5W+S6VO4S6W!#DFB!#:3$S6!#DF,PO2S6!#DF3!#7L-W!x3%Z!#7L+6[Q!#:a'!#9Y&f0O2S6\Q5u!#78?!t=$]!#78&6^O2S6_!t|:!#783J!#78+S6`O2S6a!#6''W!s_;Q6]!#7;&6b!#7;+!#;1+!s]8!#>W0I!#>W+S6cO2S6d!#Ef,!#;o&S6e!{w$uQ6Jft!{X&R!#Ej0<1tpB012!#3j%f0O5!#5b%62Q5ZQ63Q!#6e+!#BS%!#6j%!#:''3S6fO2S6g!#6o7!v@,hO3!#6o&i!#6o6g!#6o$i!#6o&h!#6o-69!sG+:!sT+6Q6;Q!#6U2fO3S6jO3S6kQ!#6P+fO3O6!#6M&kQ6h!#6M$Q!#hm5!#F7|L!#F78S!#F7~!#F7RWp!#F<4!#g11!#F<$!#F7+JQ6dO2S6l!#dM$6m!#Ex/6!{@'!~n5!}o26I!}e'6_Q6eO4S6o!z~<!#;%B!#WI,2!#:n,p!#;%4q!#;%&q!{3%rQ!#:|126O1S6s!#:|,p!#:|<9!sA&6fO4S6t!#:y/!ur0!#7H,6R!#:s&hO2S6u!#7B&6SQ6V!#Se$6oO4S6v!$?F+!&,\4EQ!#Yf&!uR,wO2S6x!~\7!#;60rO2S6y!#Xx&!#;3%6JO2Q6y!#;33r!#;3&!#;09t!#;0'z!#;0/rO1Q6zO3dQ!#;$R50Q4r!#8{%{Q5n!#;'%|Q!#8y+!#65&6U!sN&}Q6\!#;'3HO2S6~!wO1X!#;'2LO2S70O2S71!#;'$!#;]+|Q4{!zc&S72!#XHC!#=,%S73!tQ,QO2S7!#b32!#;$/XO1O2S75!#;$+76!yC,5p!|7$k!#:v?!t3$!%Cs&S78O2S79!tr9!#:v4K!#K0/7:!#:s'{!s\;Q77!#:s&7;!u,-<Q!#Oy2!#:v?J!#:v,7=O2S7>O2S7?!tO+!#?G&O4S7@O4fvQ6xfu!{C&S!#:y-!#:t&kQ6hf0O5!#87%6nQ!|S$!{z7!#3X3!#cl7!s%J!$4f$7O1S7AO1S7B!}F$7C!#4,2!}c-7D!s95E!#4J%7EO2O3S7Fg02HhS7G!#4%5!sf$!#pU,EQ1d!sl%!uK$7CO1S7IQ4dQ7HQ7I!sw%JO2S7K!#4T%!#3f7E!s+4!#3r$=!tv/L!s,%M!s8,NO2S7O!#4$6S7P!#4'/7FO2S7Q!#4'2xO2Q7Q!#4'27F!#4'@!uB$O4O2S7R!#4'-!s^$7R!s^$TQ!#4$@!#3^-6}Q!#76,~Q!~S'!z=%f0!z<>9!#`7%6xQ5\Q7HQ1;Q7JO3O3Q7Og02ITS7SQ6wQ7N!wX$J!#_g%!vY%TO5O4g01K8S7U!zy&7Pg01LVS7VQ!$CS%!#<n%2MQ1KQ1!wL&WO2S7XQ2DQ7X!sA$L!#3W$YO3!s^&6`Q2DQ6`!#lW$7!#bY$MAS7!&H&%!sM%O1Q1Bf0!$$8$!s9-Q1Bg01Mf!s9%f1f0O3S7\O1!um%!$$h%7]Q7XQ6`g01NDS7^!t$'!s%/`!t/0!s19`!sS&!v;$g01NjS7_!tT+OMS7`Q1`!tT$2O4O2i2=1m!sc$=i2>1n!s1$>S7ap!#~o&!w/&p!$-J%7W!#5F&g01P1S7bQ11!ts,2M!vb$!tk91!wz&2Mf0O1!xg&0S7c!wV'!#Cx'!sN%!#G5+7dO<OBS7eQ7YQ7ZQ!v?82D!v?E2D!v?/Q!v:'Q7`Q2D!v5,!v0%!v''f!wb%Q7e!y7'Q1qQ!upN7cQ1LQ1q!uN'!y^$gO<S7hOBO<g01PVS7iQ!w8%W!z]+2Q1p!#O/+!v-/jQ7[!tM'!{8%pg01Q=S7k!si%!s\,!w:'!s6&O2!w447dO<fsO4S7lQ7jg01Q_S7mp!#<K$Q1pQ1q!#<[0ng01RDS7op!#;G$RO2S7p!sP%p!$A,&!s]$!sA%q!s4'!#G3%1RO2O2!&Zc$!&Zi%7rg01S5S7sQ1{Q1~O2S7t!$c,$!#\v$7u!sk'~O!$5i$qQ20!sl'S7v!s/'w!sN'!s\$xg01S]S7yg01T9S7!&IW$~f1O3pB0000i2?2Ha!wo$?S7{Q7xQ7y!uk'0!tt-!sF$|f1Q5Eg01T]g01UC!t7'O2Q7ueS7}O1S7~Q7v!w`$Zg01UdS80O1Q1CQ8!$-6$VPS81!~j$O2S82g01VnS83Q1B!sE$WLS84g01X0S85!s;'X[S86g01Y:S87Q87g01YZS88g01Z:S89!~>%ZeS8:!s1%[HS8;!tS$5O2S8<g01[kS8=Q!|f08>O3S8?g01\NS8@g01]5S8AQ1BQ8?Q!sT&qO2S8BO3O4g01]XS8CO7g01^8Q!tn&Q88O2S8Dg01^Zf0f2Q5EQ2;Q60!#9K$2;g01_Lf0f2O2Q60O3dg01`8!t+%f1O3O4S8Ei2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x!#6F$!$Kp$!#85%!&R{%!uY&FQ2DQ8F!$8~$3!x7$Cf0p+01QO1i2D7__arith!s|$Di2E6__sat9!s6$Ei2F!s6%8!s6$F!s<'G7!s<$10!s7$Gi2H4cstr!s4$Hi2I3HK!sA%IO4!#9v3g01`WS8GQ1BQ6cO2!tw%H!tw$HQ2MQ!sA%!$7`'O1S8IO2O3e!#:1&lQ6mO3S8JeQ8Jg01a7S8K!t3,KQ7>O2S8L!~Y$!#T^~!#T^+NQ!#T^7U!#T^~!#T^RYp+01Xp!#Th/!$KG6Of0!#TE+!#N0EXQ57!#L'$8MQ5j!#s=$!#K~+!#ID&71!sK&N!#A^,!$001!#Ll&!#Mx+MO2S8OO!$#<%!#NO+|Q4w!#LI%S8P!$#?D!#Oz%8Q!#Mu+RO2S8R!sJ-!#Mu3Y!#LG$!#Kk&8S!#Ct,XQ6IQ5p!#Mr?!t0$T!#Mr%O2S8U!tl:!#Mo3!&Sg/!#LC'n!sY;Q8T!#Ml%!t|-VQ!#e{1!#Mi@K!$$C9!#Q|&O4O4fwQ7Ofv!#FG%T!$bi-i2J1zpB012Jg02VWS8W!z-6!#{-1!$D,6!#{8,!te%7=!th'!|s-p!$XQ/!$__1!${]'!$ql$7?!$B|+fup+01Yf:fqfpQ!#?]'X!#?]6X!#?]/8X!#?]4Q!#?X$X!sW-!#?X-X!#?X<tO4S8YQ8XQ!#?S$Y!#?S1!z9$S8ZQ!#?N$L!#?3$8[!#?N+LO2Q!#?C1N!#?C68\Q7tQ7wQ7{Q7|Q!#=7%ZQ!#=/1c=S8]!#:p%!#<}'c[S8^!#;0+6Q87!s%$8Q84!s=99Q1BQ8Bg01d?S8_Q8>O4Q8CO7S8`!s[B>g01dfS8a!#<j&uO2S8b!sf&O7Q8DQ8E!#;g$!#;[$!#;R$!$i]&q!ws/cQ1s!yE,uO2O2f!#:2$D!#:d$!#:p-!#:e$!#:]$!#:V$Q!wb38ZQ8[Q!vjGQ!ve2Q!v`YQ8_!u~'{O2S8d!vf+e!saBdQ8aQ!vVJ7x!vF${!vADS8f!vD5OZQ2DQ8LQ4UO2f0O6i2K1!sB%KO4OBOBi2L3sf!sp%LOB!s-%pB012:!#TX&<Q5JO3g01eMS8g!$2>~!$2>4J!#=M8Q!#=M~!#=MR!#616!#6#8!#k,'H!#8&2G!$2>/8hO!$2>4!#>#E5!$/T&Q4w!$>7%t!#9W=!tX$!#:\,7!#>3'!#tp05uQ5i!#xr%!#an'|!$+t+!#=s:5k!#m&+!#=U7U!#=U/Q!$>C'5X!#uQ+!#=R;NO2S8i!#=R'!v47!#=O6H!#=O64!#d=<8i!#=O2Q!$AS1!sZ28h!s~-!$@;&O4O4fsQ5Cfr!#=2%P!$/m-Q8K!#KY$Q2;Q2;p-0f0Q7yg01elS8jn0112;!$0[&i2M1e!}Y$Mg01fIS8kQ5Jf0O6Q8jQ8gQ8jf0O2S8l!~G&!#V/$:!sl&1!$>O$f0O1!sF$:i2N2b!#3^$NOBQ!$l\lG!$l\6!$[8,8m!$lb&!$^1~!$^1~DQ!$]_'!$lA08mO3S8!%EW$8n!}u+!$[6:O7O3!xA%!#P?$!wx%!#|R$4!s+$5Q1!'1w,!$uQ~!$uQV!vL<!$i:+!#5c+!#D?,!$aZ/VQ1Bf2f0O3!$iK0!s`$F!$iK/!s_&f3f1!sT$!$iO8F!sL&4!$um$!$iS-!#7#6!sR$5f!sP$O!$iW%OO!$iW6H!sS&6f4!sS%!%'T$!|HmL!|H9!tC$7f5O3S8oO2S8p!|O'!$#^~!$#^~!$#^+!$/>38o!#;R$qO!$v488pO3S8!%Dn$8r!$v40GQ6^!t:1!#KG1PQ6!te$!%4N2!#KY'6aQ5lfz!$f{+!tV%!#NV,8o!tI$6ZQ2OQ6bQ2R!#L1&OOfuQ4A!$0w7!#[%$1!$ti$!$ta$!$tY$!$tS%0!~5~!~5T!wv2!#5V+!#O?+!#@m+!w$-!x5,C!zs&1!#@n,!~;0!sf$E!~;0!~i+!sZ0!~A9!~g+!sR0!~G-G!yo3!~s+!sX0!~M&N!~M8!~z+!sY1!$u0%1feS8s!tg%f6!sI'g01gDS8t!s>%p!#3;-!#{`,8uf2O5O5!sa$!s[%hS8v!v:&Rp!|$%!v:-I!~c'!v:1S8w!#GO+_Q1>f7O2S8xg01iFS8yQ6`O1S8zf4Q5EQ1@g01j]S8{Q1?Q8wg01k;S8!%;;+1S8}!uX$7lQ7jQ!#k4+7nQ7pQ7r!#M{V`!#LU;8c!#LE>~!#LE4!$8e%8zO2O;Q1MQ1=!~u$?O1S90O1S91g01k[S92!vi'Q8z!#V@'4Q4pQ90!vi$?Q8x!vj$!sb$!xy%!$8Y~!$8Y5Mf8!#LL0T!#7s~!#7sR!#[f6!#[\7!#7s+K!$+;5!zt$8!{a-94O3O2S95!#LY7!#3l$Q78!t31!#\:1QQ7!xL$!%EA7!#7q$Q7:Q6Tf{!#7o+95O2S96!#7r/94O2O2S97Q75Q2OQ7;Q2R!#]&&OOfvQ4A!#~]4Q4e!$fR$!#NY>!$4S%!#JH097!#Jl+!$$--5W!$$-5!st/!$2\1!#e9'Q!$21'!$0w=96!$0L5O4fv!$bd/97Q5;O3S98!$Tx799!$%^6Q5IQ5MQ5S!$&qD!s+%!#hX%!to1!#c}3f9!yH/:!wk%!$3\+!#i;+8NQ5{!#i&,!#h@6!#gD15W!#gD&!#ft'!#ehT9:!#ec?f0!#eb7!$,'&!w=3ZO3Q5]Q!$f:399Q5`Q98!$f56aQ!$ew%98Q2;Q!$em+!s|%;!x;$f0O3!t<$!sA-!w35;!w3/<!w3%=!sf,!#[?~!#[?3Qf<!#5k0X!#5k~!#5kR\p+01[p+01Zp!#qo&!#j]7!#5k+O!yS3N!w<&<!w</>!#5k$?!#5k5S9@!#[IEpQ5W!~B&2!{&?9>!#Wz/S9A!sK%!u6$O2S9B!{n>p!$cG%9CO2S9D!sj$S9E!|K$!}9&Y!tq7oQ4{!sS&F!sv3P!z-%G!#\V%!$t_'|Q5nQ73!ts%H!#sNDw!t/&I!uF,UO2S9J!v+9!#\w$\!#\w0!s`+SO2S9K!t23!#vL&9LQ5jQ8QO!#]=>!tK$M!#]=SO!#jJ,9N!#3g+!#v_+!#]@39M!#]@34!#a5>Q9?!s~,5{Q6!$B-&9OO4S9PfzQ5~fy!#4n%W!#L33!$f0,!#3W9:!#E|,2O2!#9N%QQ60O3Q!#gq~!#gq6Pf;!#3X0W!#3X~!#3XR!#3S1Xp!#w2:!#3X+N!#3X2MQ9<!#3F$RO!#gfWk!|M'!y}69=!ym,!{y5!~'2NO2S9S!yr+j!~u+!%#n09LQ9D!$rK%!zh+|!zJ/!~L99FQ!#4N+!~-7[!~-1!$#''8Q!#3T+!}h<TO2S9T!}hTN!#h#-S9U!}h+S!s\;Q9!#~S3Q!%3X9!}h'R!}h-!#@N&O4O4fyQ5Afx!}b&V!#h&55J!#h&-8jQ7y!#g}0!#gx$Q8kQ60!#gs'!#gi%S9V!#gl&!~Q&9QQ5JO3!$aX+9SQ!$a,-!%;B%9WQ1=Q90Q9WQ!#NK'Wf0!#NJ01<g028jS9XQ1>Q1;g029US9Y!s1%:>S9ZQ1>g02:\S9[f0O1O4O3S9\O2S9]Q2Ui2O2bsn1011!uB$21112O00!t'+;\S9!&8#$>f<O2S9_O1S9`O2S9a!$bj'9b!$bj1!xE%!$bK%!sD%91Q!#PK-!sx%;O2S9cQ93O3S9dO2Q91Q1MQ!us-f0Q!tw$!tq5S9eQ9aO3i2P1o!tW$P!tT&9^Q9cO1S9f!vs&9WQ6\Q!u#,Q5EQ9W!}V'fO2S9gO2Q!vd'Q!v_$Q!vZ$Q9[Q9d!vV%g02=4S9h!t+$O6!w^,VQ9U!w_,f3!'2<3Q!~2$!$eS'!v=-6!$LO%9SQ6jO3S9ig02>ZS9j!s9$!$eL-9Wg02@@S9k!tE,i!$&b'90Q9\!uU$OS9lO5S9mQ9g!$8j%9WQ!s5$Q9W!$f/+9@Q!#:J$C!#:J4Q!%G%;!$R/'!%Ff4!s;$4iO1S9nO!$T529o!s95p!$TH%9pO2O3S9qg02AfS9rg02BRS9sQ5J!$TS%!$aq-!sq$!sW$t!$b?,NO1S9u!sL-nO!$a|'5S9v!#P};9A!#5k+9EQ9a!#Bj,!#Ao&9OO4!&4$+!%G;4>O1S9wO1S9x!uW+2S9y!#>D6S9z!$Tj/9qO2S9{O!$Tj05CO2Q9{O3dS9|!$Tm/9q!$v#'9}!$Tp8!ud$O4O2S9~O!$Tp,!sa$9~O3dS:0g02C>S:1Q10!tk'!tx%!zP&C!zP$!yw,lQ9`Q!#QY$1[g02DgS:2Q1AO2S:3Q4QQ!s4$g02EPS:4g02F9S:5!wT$<Q9tf0!#8_6!s+-6XQ5!#Fd$!#:s,!#R@<=!#Iu,:6!#8[/S:7Q!#F6+!so'9G!#ET$:8Q6~!xR+!#Co0!#F|&!#=$+!$_x$:9!#H,%!#Hm'|!#FA+S::!$cLD!#J{$S:;!t/%!}v$O2S:!#:O9!#<}$]!#<}/S:=!zh-FQ6SQ9L!#=$?!t0$>!$<U+:?!tl9!#='4P!#~+6!#M0;`Q:>!#=$41!t5@!#Ba0OQ:6O3O2S:@O2S:A!tA+!#L2':BO4S:CO4O5f{!zb&5CQ5^O3S:DfzQ2UO5p+01X!$TY'0!#YE%9zO2S:Ef0g02FiS:FQ:EO1O;Q6@Q!%+:'!#Gt~!#Gt,Rf=!#Gt0Y!#Gt~!#GtR]p!#TS4!$@27!#Gt+PQ:@!#G\5S:G!z&6!}O/:8!#<p&!#?G&=!$Lb$!}R-::O4S:HQ2UQ:CO4f{Q9y!xY$!xW$!#:L'6DQ!%/$1!sZ%!tI0!|K2I!|K':?Q:B!yy%If{!#823EQ!#7z+S:JO2S:K!tQ5O7Q!%-e19y!%-e&S:LQ6MQ6O!$qjS73Q5n!{o&1!|VDf>!#5i-M!}D1:!~S4:9!#6k%!wK1>!wK2!%@#0!#4n&!#5w+!#H$%z!#6K/|!#4K+O4S:N!#5tB!#X+%:O!#5t+WO2S:P!uk9!#5t$^!#5t1Q!yr,9IQ6\Q9F!#5t?!t0$R!#5t,S!tl9!#5t4Q!$4z7!#:S:`Q:R!#5t4Y!t5@!#5t0PQ:M!#Ua$S:T!#5q'!#9v+UO4O4f|Q:Kf{!zX&Y!#de3!%,v-!#5I$:GQ!{Y$!{77Q!%d3G!$r:7!#DK4EQ!$qs$O1S:V!#D0,:WO1!s$AS:X!#DS%:XO2O3S:YQ4fg02X@!%;A,;O1S:Z!#D&+!s~$!%#C+!%;\-!tN$!sA&!%cg/!$st$8!tG,[O1S:\Q!%cb$:\!tL%]O4S:^!#3q%!v[$!%Z`%2Y2S:_!#Zp%:AQ67O3O1S:`!#3W3!t:'!$rO%:!%g&'S:bO2S:c!sX99wO1S:d!sS,eO2S:f!#m|1:g!#4J7!#EF-:YO2S:h!#EF1:KO2Q:hO3dS:i!#EF/:Y!#EF':j!#EF8!v0$O4O2S:k!#EF-!sa$:k!sa$l!#oH8!~z5!}~3I!}~':SQ!{P'f0!{O>!#m6&:`!#>e%:KQ!%Tq':]O3O3S:m!sB-^O3S:n!#mR1:gQ5`Q:`Q:JQ:bQ:e!#mR%:]!$R$%!wt%o!s4'!wU$pO9O4Q:`!#mh/!y,,T!y,&!#mm0!sF+!~Z8R!#8'%!%yF,S:!&Ua$:rO2S:s!s{/!#aP~!#aP3VfA!#@Z0]!#@Z~!#@ZRap+0!#7U$_p+01^p!#ad9W!#@Z+T!wC3S!wC&!%}A,S:tO3S:uO2S:vO2S:w!%6q$:x!#A50y!#=uD9FQ6~!#;@%z!$I%;!ta%:t!#960!#;n'!~+$!%PP>p!#`%%:|O2S:!%U]%:~!#>62AO2O1S;0!#>9%S;1!$c35!t,'5j!sm%;2!t83UO2O2S;3!$bu%!#MF,4tQ:;O4O4S;4!#MFC6S!t/&5!u`,ZO2S;6!vC9!#>P$a!#>P0;7!sc,XO2S;8!u>4!#B<$S;9Q6IQ:O!s]%:!#>q;!tQ$;!#>q+;!u5:!#>q4T!#Mg7!#>q<;;!#>q0S;=O4S;>!%Jr5!s`/:v!t+-2Q9IO4S;?!uM%@O4S;!&J,&!%V2%:cQ!#9:3;Bf~!#6[%!'ib-3i2Q2K!$uJ$Q!#o%'!#4k@Q!|N&?!#o7,!#o9$!#;f%;C!#o;~!#o;<Uf@!#4i0\!#4i~!#4iR!#4d1]p!#4d5p!#h~$!#4i&SQ:rO!#n{V9L!|{,D!zP=!#43$q!#430!|_5!~l2SO2S;E!{%+F!#3{2@!#K30!%?11;9Q:}!#Jy%!{\+|!{>'O4S;G!#3O:;2Q:!$VZ9!#31$`O1O2S;H!#34,IQ!#K6':O!~n$;!#J^?YO2S;J!%=w&;KO2S;L!w-7!~n7S!~n/S;M!}k+!%T#91`Q;J!%=w&;N!u,-OQ!%gc::!%}w&Q6~!#A{%O4O4f~Q:cf}!~A&[!#oZ/!#nn'Q!~>&;C!#nn1!%QH2q!%QC&!%I1$;PO2S;QO!%Q>/5;!#mB';R!%Q-5;!&Ki$;R!$?G%5;O!%Q-0!sG&!%Q-$!s3$!%Q-6;PO3O3S;S!%Q'+!s9$!%Q'&;SQ5;!%Q'/:yQ!#5h&:f!#5L4!%LO>7A!#Kp1;T!#Kp%;T!v$%U!%L3/!&0W'4gO!%K~6!v]$Q;PO4S;V!$:zA!#>l75!$7F&S;WO4Q:{Q!#=Y&;!y>$XQ2UQ!#8S$Y!ui%!w$&!#Lq,!#J~+O2S;Z!#8V6!#Jj/;UO2S;[!#Jj2fO2Q;[!%>v2;U!%>v@!um$O4O2S;\!#Jd-!s^$;\!%K{V9IQ5!v3']!#3K,oQ6\!s=&^O4Q!#?<+!sE';3!sE&_!#4a2B!#4a,S;`!#{l-!s+%!#@A&!#5\+V!}k%a!#4y$!#B2+|Q51!#?['b!#AJD!#DZ%;c!t/%!}t$O2S;d!xy3!#5?-b!#AJ/!#5l+;2Q6IQ;9!tL%e!#5<;!t0$f!#A%,g!tl9!#594U!#A%7!#Fd:`Q;f!#A%2h!#8b4!#:67!#?V'!$ZJ&!&Fq-3S;iO2S;jO2S;k!tV'!#Ed%S;l!#5k$p+01AQ;Z!|$%!{\%]!#Y:5;SQ5;!#Y:-yQ!|]'!|>7Q4!%ltC!s;;EQ!+cV$S;m!#3p0O1S;!#v_4;o!#4,&o!#4,$p!%Y:3PO1S;!%Kt,;n!#Xu/!#v<-!tB$!sm$r!%m8$;s!#4B/!#3T$!s2&:Q!#G-O{O2S;tO2S;!&7U&Q5tQ;=!#=}$!#F+$O4S;v!#4T8!vB-4=!u{3wO2S;x!#4fDpO2S;!%Yc2;ZO2Q;!%Yc3;p!#4fAs!#4f'!%Yc/!s^$;!%YcQ!#4U$;WO4S;{Q;6Q!#3i&;bO4S;|!w=-eQ!}B2;^Q5gQ!|D'!{@2x!{@C!#<>$:|Q6=O3S;}Q;ug02HJS;~!t'$}!~{2Q:|O2!%@5&;uQ6?!sc$!%v9$!$$t%!x\%O6!|=0!xF&!wm7Q!%UVg:[!|+3!y9-<0!s951!|I&<!{Z%<2Q!%U47!sa$!|>&7HQ!#aS$!s/$!s]%3O2S<4!|6&!u]'7O!zL7S<5!zO0<2O2S<6!zO3xO2Q<6!zO3<2!zOA!tR$!zO$<7!zO/!s^$<7!%T/;!ytA!~3>U!xu&!#83,!zD1S<8!zG&!%AZ$!zF=!%T`&;!%T`,<!$b:$7OQ7SQ;!%T[&<3Q!%TP$Q!%TK$:yQ<5!#E3-fA!#E\$!#Pa~!#Pa,WfB!#Pa0^!#Pa~!#PaRbp!#^Q4!$Md6X!#Pa+UQ;jO2S<9!#]w$<!$E++!%@K9!#4_$!s2&_!%fz,!#4m%Q2UQ!xw+Q7O!xx;7!$6e%!%YZ1T!%YZ&!%Y]'<;O1S<<O2S<=Q2DQ<=!%Yb,<>!%Yb';tQ2DQ;t!%K<$<?O3Q!%Y]F7]Q<=Q;tQ!%Y0^!%XC$T!u7%!%XC'TO2Q<<Q1{!%UGQ<;Q1{!#hA%1{O2S<@O<OBS<AQ<>Q<?!%Wj_7f!uf&<A!%W9/hOBO<!%=i+a!%=i6a!%=i/<B!%=i;a!sW-!%=i-!+Gp$!%=i7}O4S<CQ<B!$j0%b!%=i1b!tB%D!%=i%U!%=i$<E!%=i+U!%=i4W!%=i6<F!$k$6BQ!$k'32!$j~+!%9%?:!s+$<Q8dO3S<GQ8@Q!%Rg$<GQ!%R\$Q8C!%9@<!wb$!%Q<3!xf$H!{W$H!%Q75[!%,7%!%<~G!%PV1T!%P6+:u!%PQ%<I!t9$IQ!%P<0:wQ:xO3S<JeQ<JQ!%P7$<!um$!#6p~!#6p,XfC!#6p0_!#6p~!#6pRcp!#6u4!$0-6Y!%O|P:;Q4t!#Zt%YQ;WO4Q!#Og+!#=9&;a!#LT%!#=A+fC!#=6$!#78$!$PX1!#Pa&!#Qj+WO2O2S<K!#Qj$!#RA+|Q5Y!#PD%!$:SD!#O-%<L!#Qg+\O2S<M!sJ,!#Qg4c!#Qg0!#9H+5Q6IQ;2O!#_z>!t,$N!$PRSV!#@O2!&E;91`Q<N!$'R3!%TA4!#QY=U!#QY%C!#j12!tJ+!#Uj&!#I3&B!#;q%A!#;q%^!#;q3JQ!%Oz$!#={6!#gh+!#>,7p!$7H0Q;i!tf'fB!%Ot%!%PZ;!%6V2p!$s0'Q;kp+!'C53!$s',p+01cf@f{fzf;!#9Q+b!#9Q6b!#9Q0O!#9Q;b!sW-!#9Q-b!#9Q<~O4Q<O!#9N%c!#9N1!zH$!#9K%VQ!,@E$!#9H&V!#9H4X!#9H5Q!%IT9<:f0O6!$U;$Q;0g02K5S<PfAQ!#;/2<DQ<EQ!#:7Tg01mDS<Q!#:<8!%MP\<!%ME&<R!sVB<!%ME1S<SQ2TQ87O1Q<SO8!#;;@S<T!uW$v!%Q<'f!xm$UQ1sf!%Q0&!%je,CS<Vf0fHfAO2!#;EM2O6!%Mg$!%MZ/Q!%BR9Q!s+$N!sT,!%N80!%C0:!s\'i2R3RD!s;%Ri2S3BR!s3%S!%9zmK!%9z78uO2S<W!%9n&!&Y_~!&Y_~!&Y_=8!'T8$<!'zU:<WO3S<!'zU$<Y!%9n0FQ5w!t:1!#4i1OQ5!v{$!%$v3f{fzQ5yQ5hfy!%$z+<!'z91!wE$O2Q5rQ2OQ5zQ2R!%^t&OOftQ4A!&Sm8!%E2N!%9u~!%9uP!%SZ;!%E6+!#9E+!%Hf-!x<+!%7`,!s-$1!%E4%!%9y/!sj$I!%6e/!%7R,!s-$2!%E>%!%9}:!%7=,!s-$3!%EH&!%:%-!%/}>!s-$4!%ER%!%:,'RO!%:,6K!sU&9!uS'!%E\%!%E^'!%:+':!u='f5O3S<ZQ!%:--L!sC&:Q<ZO3S<[!%:%+:O1!sk,7f6!s^+f;!u_'f6O3S<\!sx0M!sC&;Q<\O3f3O5!sw'7O1Q!%:u'Wp!$uv$!w6-!$|:,!v0%f7!w6'S<]!#<Y'9_Q8yQ9NO1S<^f5Q5EQ1@Q!%:e$<]Q!%:S&!#>D&\!#>D6\!#>D0_!#>D;\!sW-!#>D-\!#>D<xO4Q<_!#<c%]!#>D1]!#>D,P!#>D1P!#>D4R!#>D7!%;S<<^!%;S&91!$kq,Q<^!%;>99_Q!%;6'!wb+X!tl&!wb-O!wZ&=!z5'f8!wb,`Q1!$Qa$>f9O2S<aQ8y!$ZY+{O2O1S<bf6!wq1`Q8|Q1{!$yN$!wv,]!wv7]!wv1c!wv<]!sW-!wv/]!wv=yO4Q<c!wv&^!wv2^!wv-Q!wv2Q!wv5S!wv7!%A]Ue!%A];7x!%j?O!y,&b!y,7XQ<b!y,:<a!y,,!#^w'!#^o+K!#U+$!x\%dO1S<eO1S<fO1S<gO1S<hQ1`Q2MQ!sC%i!#kJ&!%E,$<jO2S<k!#_7'1`!s%&!sO&!xS&!+'>,S<m!s3/nQ!sd$!#_\JhQ<n!#^XRg!sZ-!s]+K!s]+Q8F!sS%S<og01l`S<pQ<fQ<m!s[<<oQ<pQ<eQ<l!sJCdQ<!&XC$BQ<iO2O<!s$%Q<kQ<!&wJ&<kO2!#_--^!|E7^!|E1q!|E<^!sW-!|E/^!|E=zO4Q<q!|E&_!|E2_!|E%m!y>&;O2S<r!sJ-Q<r!|g-S!|g2S!|g5U!|gJ!#_Dc!s+%?Q8>O3S<s!s-$Q8@!#_c,=!wE$!{&$tO3S<u!#_]SQ1`Q8!'M;,S<v!s3,!#_}$!t-%w!#_r+!#_1'!$GB$!#_|Bi2T5cstr!#32$T!~r/!#`3'!&1;+!#84&P!#8+%>!#>T&f9!#84$S<xO2O1!}-$!#`A&!#?w$<x!u%$!s4%f9O2!u1$O3S<yeQ<y!z_,_!z_7_!z_1z!z_<_!sW-!z_/_!z_={O4Q<z!z_&`!z_2`!z_1<O2S<{!z_0{!z_-T!z_2T!z_5V!z_g!#Sg9<R!#RI+R!#RIB!t1$rQ<U!#R,-!yV/BO2O1f5!#R7G!yO0!uf'!xX$!%HU$<|eQ<|!$ns~!$ns4Uf@f<!$GS~!$GS~!$GS7!$Y[<!#G6$f;!}:%!'gu$<!,%;'f;O2O2f;!%S4,PQ;K!t81!#RU1YQ:|p!%o2:p!%k_1;MQ;!%`[%!#QD+~O2S=0!#QG/<}!x|$=1Q;HQ2OQ;NQ2Rp!#`85OOf~Q4A!$Cv4!%SLG!$J17=1!#f],!$Iy&;FQ51!$I?,!$Hj6!$H11!$Uh'Q!$G^'!$FL==0!$FL:!%O5-=1!%@|$=2!%SL7=3!$Fw6!%SLS!$ZMC!y]%!'gI%f=f<!ye$=!%X=$=5!$<~5:~Q5Y!v^'!$C;%!v^47!w6-9!#h8+!$6~+!$UwC!{_2SQ=4!#i51!$Mt&!#i5&@f0!$Uf7!%SS6=1!%SS<=3Q5`Q=2!%SS?=2Q!%SS4=5!%SSM!%ip&?f>!#U%&!%SQ~!%SQ=YfDf@!#64,`!#64~!#64Rdp!#u94!#n%7!#64+W!yS3V!w1&!%mO&@f?!{M%!%'Q$=!'w''f?O2O2f?!$W8H:OQ5!&FQ$Q!&kk:!tW%=6!|]%8!|],!#tI+!s]'<K!#rq+!#v:%!%Si0!#u4&!#v:+X!{t%z!#vf/|Q5t!#tl%!%RkD!#x/$S=9!#v7+]O2S=:!uE9!#AW$dO!#v70!#xd&;cQ5gQ;!'Q`-!#v74!t,$;!#v7S!&_^'!~a/6!$W&<=;!#v<3!$Lm1!sZ2=7!#3a,!#yp+!#3a$CQ5~p!+$:$Up!#EI$!#dj+!%RJI!s-'>f=!~N0S=<!$b9$7g!#Gd&qQ69O3S==dS=>Q==Q61Q1BQ69!sD$M!&VP$mhS=?!$@p%!t<5!%uN&Af@!t<%S=@!zC%Af0O2S=B!tC$!#w|$f1Q1qf0!$V~$2;Q!s~+!zp$1qO2S=!$d-&K!{7$A!tX+Q=?!'h\%S=D!sz/0Q1NQ=@!-#;%6GO2S=EO2S=Fg01nEQ=@O1S=G!tC/=!&WM$S=H!t;%1!#Ra$Y!t8,1!u3%I!sF&MQ!#eR&S=J!$0%%=KQ7\!sX,2f1O2S=L!sX$S=M!#HM%=M!sd&3f2O3S=N!s>%g01on!t4%f1n20!#8h&!%Ha$!%Ls&!&dI&=O!tq&=!'?I$=!s+$>S=P!ut%!wW/!#h8&CfB!#ea%1O!$DVJ!s%~!s%-23O1!s$~1O1S=QO2S=R!&^5%S=S!{X&!s9$O3S=T!$k#~!$k#7]fHfD!#;C,d!#;C~!#;CRhp+01gp+01fp+01ep!$&Z:!#;C+[!#;C2Z!z7&!#nq&DfCO3S=UO3S=V!~x%W!#;F'CO2O2fC!#;FH;cQ5!'hh%!%dl:!#;F%VO2S=X!#73-!#9e'`O2S=!$Y1>p!$Zz%=!'b\'9K!#;h&!$lF2!se'5!#:v&[!sp3\O2S=!s'$]!#<#$!%6y+|Q74Q=!$38Ig!t/&^!u@,aO2S=_!u~9!#<#$h!#<#0!s`+_O2S=`!t24Y!t2&a!#:Y,o!#?Y&S=b!#<V?!t\$c!#<VS[!#<V-S=d!w:+!%_591`Q=c!#<Y3:!t8@=W!#=Y/<L!#<Y-GQ5Ap+01F!#<Y%c!#<Y-!#9u&X!#9u%1BQ1Nf0Q=Q!#:F$!#9r,!,9H&=U!#6i%!#\6$=eg020NS=f!{z%=U!$k>'BQ1NQ=e!ss,!t<&!#<E/fDO3S=gO2!tP/Q8F!tQ>fDO2S=!+xv,S=iQ!tN%!su$!tM/1`Q=!#i`,!tZ5N!#j1&!t$$EO2S=j!#aW-!t2,k!sc&!tu&!#=;$!tl,=kg0224Q!sN$!#_q+j!#_q6j!#_q/=l!#_q;j!sW-!#_q-j!#_q;!xa$O4Q=l!#_t%k!#_t1k!#_R%!un0G!ua/!ti/m!uk&!sg$=m!s1,!s<,!va2IO2S=n!st7!s[$!#`D2o!}f$!$I/$=o!#a,+_!#a,4a!$I/6=p!#a09!yx$80g022WS=qg023CS=rQ1Bg023lS=s!s1%4U!sR$c!ui+tg0256S=uQ1BQ<;O2O3S=vQ!sa$Q!s<%!xA+S=w!s9'LO2S=xO3O3g025_S=yO2!#b^&O3!#b`&g026KS=z!sr$!s+$!&wb$!~{${f2!#tM&O4f!#tY'O4!#c;NQ!$8/U!&x$$6O2S=|Q8@Q!#k-+!s}_=|Q8ag026iS=}!t6$dQ13Q1}O1O3S=~!t23!$::\<s!#m-'!sS?<sQ!&d9'!zJ$!$:?&O8O8!#fjBi2U4__x!#XK$U!yy'r!#GZ&Q1`f1!#ma$>0O3Q1sf3!+OY/q!|4%f3!|w8>!s5$sQ>1!|46!#h+-!s+$Uf0!#?|2d!#6O%RQ2]!#Kg%>!#?k&MO2S>3fBfCfHO5!#hY@i2V!&z%%!#o\$V!#hd-!#6Z,=k!#6E$!#5?'k!#5?6k!#5?/>4!#5?;k!sW-!#5?-k!#5??HO4Q>4!#5?%l!#5?1l!#3z$oQ!#3%6p-0!tT$!#m61!}I&!}-%f!s6582O4O4S>5!}HC!#uUL!}2%|O2S>6!#uX%!#u]&B!}<g!|0%>6!$CD&>!su+g027L!s`7f3O6O8S>!{zFW4__p!$:E$W!vr'!y6$<v!y6%<Uf3!#7Q%>9!{/4W!%up$>3f7fBO4!zYA!zH/!s+$:!s+/!#pr%!s4%K!sF4K!tr$!%vK&=!&jA$Q!#Ud9Q=B!sF$!#T|9!%/@%!#Ti5D!s]/0Q=FQ!#T?-H!s^%1!#T41I!&ku%280S>:Q=JO1!vP';Q>:Q7\O!#XZ&=L!sR$S><!#<-%><Q>:Q=N!sY'g028I!#SvC!'=}&>!&ot$BQ>;!wU$9!s+$0S>>Q=S!t#$TO1!%1x+=Z!%yh-!%y`7d!%y`/!%w$9!#F;%!%&8'IO2O1S>?O2S>@!%2O'>A!%xk5[!%uc&!sD%!%xk7HO2S>B!%xk$>C!%xk-9eQ!t/+!%xC,>BO1S>D!uN,6\!sN,!%xC0>DO2S>E!%xC=>C!%xC$Q9h!t#$!%x>-cQ=d!v=,f;!%x>4=Z!%x>2[!%x>0=Z!%x>$>FQ9j!s4$!%x90Q!%x4'cQ>F!#68'9lO5S>GQ>E!%x$+!s5$!%x$/!#Uy~!#Uy,^fIfE!#Uy,e!#Uy~!#UyRip!#U~4!$``6_!#Uy+\!#<{2[!#<{%IQ=gO3S>H!#<~$IO2Q=hO2fDOMO6!#Rm<!s+$<LQ6!#Qg$Q!%rJ:!tD%>H!#P:/S>JQ=!'i}1oQ=]!#RC$>KQ9B!#UD&!%Od1!#T&&!#U3+]O2O2S>L!#U0$!#Us+|Q8RQ!#S6$S>M!#U3D!+2b%>N!#TQ+bO2S>O!uN9!#=V$iO!#U3/!#Wz'=[Q9KQ=a!#T\?!t,$P!#T\S!,p2/!#TY'!#Z&:`Q>P!#TY4P!t5?>I!s~,!#Xl,S>Q!#T\$HQ5Cp!&q@$Up!#^|$!#}K%9qQ!&#r=!xc/>KQ>@!xR-!wh'!t2,9y!t28O7S>RQ9|Q9}Q:0Q!%}x3d!#42&\!%}x3>?Q!#|,$!%}h,Q:4Q!%}^N=9Q7!&{T%!%l-:!#V9-JQ1WO3S>S!{e2TQ!yn,!sj'>L!z@&U!x<$!#^'%!}91!z\'!{e,^!{e%V!#]o%!&|8,!z?+S>W!%<mD!#\f%>!'v%,cO2S>!#p|9!#U9,!uM-Z!xO,=^Q9BQ=[!{h@!t0$[!%<m+>\!tl9!{k5]!{k7!#42;`Q>[!{k4!%OF?!#6+2\Q>S!#5w$]O2S>^!tA'!#3j,_O4S>`O4!%}?$IQ:D!{/%!%}Q&e!%}Q3>RO2S>af0Q:FQ>a!%}L~!%}L>_fJfF!#;1,f!#;1~!#;1Rjp!#;64!#~]6`!#;1+]Q>]O2Q=jO2fEOMO6S>b!yn6!};/>U!xk&!#Cv'J!%Tk0;6Q>WO4S>cQ2UQ>`!#4T$I!#4T%H!#4T%e!#5`'!%}K4!s`%!tO0!|=16I!|='>\Q>_!yk%!ua$IQ:K!t58O7Q!%|m[=bQ8R!{'%;8!{jDf!$[f&GfFO3O3S>e!|\1>!#l=3>V!t+%!vw2K!vw2!$xm0>!'p;3_!t4%z!#5c/|!#3c+O4S>f!#54A!#7Y%S>g!#54+dO2S>h!uo9!#U-,!#54,i!yF-NQ6\Q=^!#54?!t0$j!#54,k!tl9!#544^!#547!#9f:`Q>j!#=y4!+JXN]Q>e!$$+$S>l!#?9'!#96+mO!#ko%J!zH&I!zH&f!$613!%|w4>bQ!{,BQ:YQ!%yn'!sR'!%u=%!%eX&>^!%e+&>n!%fW7>o!|1<iQ:jQ!%wJ:!yS5!xW3I!xW'>kQ!v%-!%-N$!v$=!$93&>nQ:mQ!%w%3>oQ5`!sC$!%w%3:oQ!%vk%>nQ!%vk7>l!%vkU_!}y&MQ1X!$,d'!%v]~!%v]>cfNfJ!#9k,j!#9k~!#9kRnp+01!#`?$p+01kp!#},9d!#9k+a!w43`!w4&NQ1nO3S>!,SG$>qO2Q=nO2fI!#|^H=^Q9J!#7M%d!~'?>p!~_1!#5?'fO2S>r!~l>!u5$!#3n+!#7V1N!#7V0!s}+^O2S>s!u-7oQ9!$:5$S>t!t63b!#7t+!$8~+|Q:PQ>!&Z;?!t%,B!t%&u!tY,gO2S>v!v;9!#7q$nO!#|s8eO2S>!+h[1o!#;^'6IQ>g!#81?!tH$x!#O%Sa!#8-6!%xL:1`Q>x!#8-3!$>J4!sZ/>qO2S>!+NA':<Q>NO!#|_,MQ;!zc$L!#4l%i!#|_-i2X2K!'2e$X!%uaI^!{S&!$r]&HfG!$l=%!#3j+S>z!$7$$<!+JU$BQ1{!#\@%67O2S>{O3S>|dS>}Q>|!#cw%>{Q!#c@':_Q!$:[<!vu&!tL$OQ2E!#mv&~O2O2S?0f0O2O1S?1!$:a1{!#dc,!t//!v[$!$n&%?2!$:f-?0!ta2!%@D%O1S?3!$:k0>~g02YP!s-%[;Q>~!#nJ+o!#nJ6o!#nJ/?!#nJ<o!sW-!#nJ-o!#nJ?LO4Q?!#nJ%20!#nJ020!sa$!#{3$c!$]71c!#{04e!$]77s!$=N&Q!'t''!s4$!'t'$=E!sV'S?5!sY'xQ7yQ!'sk$6G!'sk+!vc$?!'sb/!se,!z[$?!#pA4f4Q7}O1Q?!%#d$!#|N%Q=q!#{a2<;O1S?6O2!s?'vQ!#{_$Q!#{Z8!#q+A2Q={!}M$!#q%A>!#p6a<!$ga+>6Q<tO3S?7!#q8g<Q8aQ!#{6K!%5uH!#|@+;!%J''!#zgH!s+$!#z_&<U!#36$f1Q1`f!$g7&Q1sf!,K70qf3!z$$f3!y@$!#z>JfTO2!#3P2k!#3P%YQ2v!#3P$fIfJfO!#z8/!#ym$!#rc:Vi2Y!#zD%!#rT$Y!s+$!%7A+2S?8!#4%1>~!#3P'9Q!+\X$2\ZS?:!#4O0!tz1b!tz&!$k3&LfK!#6z&!%Md$?!{R$<!$F}'!$H{%!sl1c!sd&QQ2Y!sc0=!#s5%!}c$!sd%?;!#r@$?>!tf,?=O1S??!#5V%!#rE%]5Q?;O1f0O4Q?>Q>=Q>>f0Q>2Q1{f1O3S?@Q>:!#8\%!s<$O3S?A!#r--!#>x'fO2S?BQ!+^u,!#r;7o!#r;VP!w:%CO2S?D!#r;'?E!#r;5f!+__&!sD%!#r;7OO2S?F!#r;$?G!#r;1!t/+!#r;,?FO1S?H!uN,6\!sN,!#r;0?HO2S?I!#r;=?G!#r;+?F!#r;0n!uB2!%iW%!#rM+E!#rM4?BO2!+bL':!uz-!#rM&?B!%jt$?JQ9j!s4$!+aX&Q!#rM1nQ?J!#rM0?KQ?I!#rM+!s5$!#rM~!#rM:ifTfP!#KU+20!#KU~!#KUQ24p+023p+022p+021p!#Ki9j!#KU+g!~>3f!~>&!%y;&PfOO!z^$LO3O2S?M!#5[&!z|%NO2fOOMO6S?O!#H]<!s+$>uQ;d!#Hc$?PQ!$FK:!t]%?LO!#Kk8lO2S?Q!#FQ=p!#H<%?RO2S?S!#Kq7T!}}%T!#Kt%S?UO4Q!#[&+!t&1:!&YM%?V!t53h!#7C$W!#Km$!#]o+|!#Ky,oQ:<!sf&!+b0$?YO4S?Z!#L+A;!+N-%?[!uq,mO2S?\!vT9!#Bx$4!#\w0?]!sc,kO2S?^!t54!+rS%?_Q6I!u%-P!s=&`!#LC?!t_$a!#]N+?b!uC9!#LF4g!#LF6=!$_W<?a!&%K1?cO4!#p%5!s]/?MO2S?!$K&'!%Ye-!#S/%S?eO4S?fO4S?g!#L`&SQ:cp!%J:$Up!#Gg$!$s0&!&wt@!s%%!&Zd3!&$F5?h!s95i!%v{%?iO2O3S?jQ9rQ!&wb/!&Yu,!sg$!sM$kQ!&$%$5S?!$ts0!yx5?]Q!xo+?_Q?DQ!xM%S?mQ?bQ?gO4S?nO4S?!%/B&!wD%!&5/-!,A`+2S?p!vE8O7S?qQ!%w|-?jO2S?rO!&551cO2Q?r!%w|2?j!%w|@?!,3L'?sO!%w|,!s^$?sO3d!#x94o!#9v&RQ6=!#x90?CQ!#x9@?k!#x9C?e!ys$!yg$tQ!#~F:!#jB-UQ2hO3S?u!#5;0?!#u+1oQ?!&uG%?v!#4q2U!&6?-?wO4Q!#WE1?!$WD3i!}[%x!#4]%!#5E'|Q>s!xz+y!#YOC!#7j'z!#3d+nO2S?!&DX>25!#4I1|Q!#7l'?VQ6IQ?_!#3r?!t0$}!#3r,~!tl9!#3r4h!#3r7!#9t:`Q?}!#3r1@0!#nu7!xK:!#55$?!%T5$@!uk,Q=:Q?XO4S@2O4S@!'vV$5p!%ug$!&_'$cQ5^O3!}3%!#x[%20!#x[3?qO2S@4!#x[$@4O1O;!#A9%?OQ!}r'!}S:!&6GB!&,B1!#5/7!s/2!s%+}!#5%1@5!s3/6!sD1O1S@7!s958!#5\%@8O2O3S@9!&D'81OQ!sd$!&6t+!&i--!t:$!sA&!+r>$@5O1S@:!&H2%@:!t'%;O4S@<!%+%A!#@8>`Q?MQ1c!ut$!uc$S@=O2S@>O2S@?!~6-QQ!#?H&?YO4S@@Q2UQ?nO4S@A!#6j84Q!+\q+O2S@B!#6j9!#6g/@9O2S@C!#6g1?pO2Q@C!#6g2@9!#6g@!v8$O4O2S@D!#6g-!s^$@D!&76P!#5n$;^!#5;$!#4]&!#3s6!~w2!#5L1Q!#5L%!#33$S@EQ?~Q!|Z%!|X%!vG%S!vG%20!#s|6;Q6<Q?d!&L_+@!%4T$@FQ@?Q!&7M$@F!#411Q?dO2Q@=!~,$@?Q6?Q?!yc%;O3Q6:Q?M!sD%!&7K+?OQ!xL'!x,:!&@e`!s2%|!|K,G!|^5H!s95I!|q'!+df$@J!|q0!&@g-!sd$!&@g8!t:$!|q,<j!|i&!%Ay%@KO4S@L!|i0!{[%!xG&mQ!#DZN!s|$2S@M!#DX,!#D/&?fO!#h{'S!%s%%!#?z6@N!|91JO2S@O!|92@BO2Q@O!|94J!|9BL!|9+P!|90JO1Q@P!|9W!v-:Q@1!y}$S@Q!#<<-@R!|e=!|2%!t0/;^Q=_Q!#:t&@2!v_,T!v_&!|NFR!|N-K!|N%SQ@M!|N'S!|N4R!%H0&2Q@M!|N$R!|N$K!&@u'!xW&6O5!&:&%?OQ@N!#XK%2tQ!&9{~!&9{0jfUfQ!#U;%S@Tp+021!#U>~!#U>R5!#UC41op!#UC5!#U>+hQ@1!#Th'PO2S@UO2S@VfPOMS@W!zP9!yn%!zV&v!&:%,!y|F!~0>h!$aQ$@X!#Bn/!zO/S@Y!zRG!&;%&!y9&d!y95!x''!uXJ!tz%2sO2!u`<!sR&!#F>1\!#F>&?~Q!u2Q!#rF&24!#rF524!#rF/@Z!#rF:24!sW-!#rF,!#Ui$!#rF;QO4S@[Q@Z!#rI%5!#rI1!tE&\!#rL%h!$nY$@]!#rO+h!#rO4j!$nY6@^!$nY@!#q1,s!s+$tQ=wO3Q=x!#pyB={!$m4-S@_!$bm`!$ba$4!w9+`!$lr8!#q5K@`!$k'%@=O2!#oD+!#o>N!#o;&<w!%3]'!#oH%!sz%!#nq<!#KY+!-q/&[Q2}!#k}%32fLO3!#nf,!$bEA!tI%Q?NQ@>!#{''@!ts$!#7>~!#7>,kfVfR!#eS,2!#7;~!#7;R6!#7@5!#n$$p!#7@0!#7;+i!wl3h!wl&VQ2l!$$#%@!/xn'fQO2S@bO2S@cfQ!&;+F?XQ=:!#6_$!$Mv9f0!#W#/!$=b3?x!se%!sY/V!sY%!#5v%!$2O0!#Uk&!#Vt+!#CB%d!#Vt%!,df,=`!#63%!#VqC!#YU&@!&e7%!vt$O2S@f!uK8!#4k%6!#Vq/!#86,!#Xh/!/h]$Q?VO!#V}>!t<$g!$16Si!#A%%!#;,&!#C`>g!$113!#h`2!sZ1@aO2S@h!t%+!#Zb&!#9s&U!#9s%T!#9s%1!#9s3J!$/b%1`Q@U!#=&%i!#3w'!zbE!s-%R!&<q/3S@!x`&!#?c,if0O2Q@b!#4[$!tH$!&QL1hQ2MQ?6O1S@lO2S@m!#@H-!%qI$!%a;$!#w$$@n!#Dz'nO2S@o!%qJ'@XQ!s4$!%prI@mQ@X!&QPeh!tx%5!&QP&hO2Q@lQ<j!%qvQ?6Q<j!%p8&jO2O<OBQ@oQ@!';$&@o!%pM/25!#>t65!#>t0p!#>t;5!sW-!#>t-5!#>t?RO4Q@p!#>q%6!#>q1!}+$!%ho+RO2S@q!sJ-Q@!/8}$!#?8$j!$2^1j!#?54l!%hoL!$zb4!#>L,!%%D@u!&Pc+!%p@+!#=W&<tO3O3Q@`!&PyI!#=T4Q<!-i1&0Q>0O2f1O!&P~'!#=I'!{K+XO2O1p+0!,$r$!%icP!&QA1h!%p<5g!#hU'!$'Q&!}x2r!#Y]%@o!%pD,!}C'!~l$!sI$2S@s!#K$/iO2Q@UO2O3eQ@1fF!%%W'@sQ@V!#>r+kQ!#>r~!#>r0lfWfS!#>r,3!#>r~!#>rR7p!#>w4!xg%p!#>w0f0fR!#>0G`Q>s!#8_%!$Vr32u!#9R+!#<%+!sJ'@d!#>%4W!#>%/v!sY0@e!#>%2!-{K$!#=~$!#>U'|Q=Y!#<L%!#=~C!#@;&!#={&!+VV$!#;C6!#3r$7!#=x1!#@M&!#?l0fS!#=x$!$gI?20O2S@t!#=xSj!#=x2!#zc<@t!#=x4w!t0@!#<g0i!}e&WQ2o!#DK$!tE,!#B&,!#><$V!#><%U!#><%2!#><58Wp!#F692!zG<p!$+w0!tf%@jfQfVfRp!$Qk0p!$dl/!&SN<Q@hp!&SQ:p!&A@%27fPp!&FP'fKfJOZQ@c!&Of,@Q!s3-?CQ<PfPQ!#R;2@\Q@]Q!#QC7<TQ<Vf0fWfOO!&LjQQ?TQ<PfT!t=W[fPO!&N%a212X!s+$K!s2-X!s>1012X!#cX%>z!%0I$!$Lm:?1!%1f1!$L%-?2!%1f-!$Ki-?3!%1f0>~Q!$?^,?9!s^%!$?I'?!%3<%!s4&=!$=g,!s:';!%^U$@u!s7'?!$>a,g02]V!$>4+@uQ=OQ=PQ?@Q?A!%ZG~!%ZG7hfSfO!$\T,o!#9\~!#9\R!~17!~#9!#=c'f!#4'2e!#4'%SQ2`O3S@!-xc$@wO2Q2eO2fN!$\TH>t!$4I&!$1e<!#?G$v!#6$0!$4&4!sZ%?B!#5Y&!s6%!#s1'S!$\=0!#}V1?_Q?S!#:I%!#NR'|Q<MQ?e!#:I>?V!#a-+!#:173O!$[G8j!#9I'?`Q6IQ?!-%W@lO2S@!$[6Tf!$$z7`!sY;Q@!$[64!%/U4!sZ/@w!s~,;dQ>u!#9j-RQ:fp!&T'$Up+01n!$[3-!#D&&w!#38%!%UK${O!%W9/2e!#Q=%yfD!#Dk+y!sN$!#6[M!%Eg9!%E@a?7Q8@Q!,-h'!#aA'>!$PtH!%CY1w!uK%!%CN<32f7fK!%CNSX!#9D%!#8`G!&_Q9!sJ%!&`/7!%DDD!&`MDZ3ZL!&=6$Zi2[3ZL!sH%[i2\3RD!u5%\!s+$Ri2]3BR!s9%]!s+$!&`snO!&`s7<[O2S@z!&`s&V!$mG~!$mGR!&6Q6!,?V7!#7q+M!#7q2LQ<[!#7d${O!&`s8@zO3S@|!~I$@|!&`s0J!#4\5SO2S@!$6[&!tW1!&6^1SQ9!tx$!/3N6!tk$!&aL&!#5,/M!#5,-Q8Of}!&7=+!u;%!#90,<[!sL$!#7;,1ZO1!-w81@!$7K&Q2R!-]v&OOfxQ4Afw!#4m%U!#4m-!&azAi2^2d!s>%^i2_2b!s2%_!%J\$i2`1l!$Ut$`!|#%2112J12`!sL$`i2a2b!t&%a!sX%!sS8fgfEfAf5f1O5Q5V!{ihC!-sZ7~O2S@~!{h'J!{h~!{hT!&i?,p+!-x{3!+w,-!{h+A!{h3@f~!$mH%!{d8~O3SA!#j7$A0OMf0O7f0i2b2HP!wj$bi2c3ms'!s3$cO:i2d3_H!#Ml$d!y>%!x4&2011000010121!%PB,!#6%$2!sLCi2e4DPOS!s4$e!sTEf3_H6!s3$f!sS'1!tO?3!tuH4!tGEg3_H5!s3$g!sSEh3_H!|E%h!sSEi3_H!|x%i!sSEj3_H!}/%j!sSEk3_H!}&%k!vKCi2l3_H!s3%l!t$Em2_H!s2$m!sR?2!sR$n4ROOM!sT$ni2o3FR!s3%!+L{$5i2p2H!#?+$pi2q2H!wY%qi2r2fc!s2$ri2s1!&Z4$si2t2t!xp%ti2u2t!w[%ui2v2t!w:%vi2w2t!vq%wi2x3s4v!s3$xi2y2a!{+%yi2z2a!so%zi2{2a!so%{i2|2a!so%|i2}2a!so%}i2~2a!wA%~i302a!vx$30i312a!v7$31i322t!sJ$32i332t!sJ%3i342t!sJ%4i352ra!s2$5i362d!|s$3!tX%;i372dp!s8$7i384file!s4$!-rc$8i394rsa!uF$39i3:2t!sT%:i3;2g!s2%;i3<3sp!t?%<i3=2l!w3$3!&/_$=i3>1s!s7$>i3?3m!xF%3?i3@4s0st!s4$@i3A1!wF$3Ai3B1k!s1$Bg02LW!#6%?!#7,6!#6?~!#6?0Q1TOFei3C4GZSP!u&$Co").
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
  intros ZRDK ZRIK GZPUTS.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 1)) with (wz 93148).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|b1 d1].
  - cbn [dec_op_body size16_or8 byte_map fst snd run_op_p run_op].
    step. br_lit. step. apply evt_done.
    eapply (c1_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] _ 8 (dp + 1)); try assumption; try lia;
      try reflexivity.
    unfold zlen; cbn [length]; lia.
  - cbn [dec_op_body size16_or8 byte_map fst snd run_op_p run_op].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as BR1. cbv beta in BR1.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: d1)) 1 (Z_to_bv 8 b1) _ DATA eq_refl ltac:(lia) eq_refl)
      as RD1.
    assert (ZL1 : zlen (b :: b1 :: d1) = zlen d1 + 2) by (unfold zlen; cbn [length]; lia).
    assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
    step. if_cases K; zify_cond K.
    { exfalso. rewrite zlen_cons1 in K. rewrite Z.mod_small in K by lia. lia. }
    do 6 step. apply evt_done.
    rewrite (zxb_byte b1) by lia.
    replace (zlen (b :: b1 :: d1) + -2) with (zlen d1) by lia.
    destruct (sz_facts b1 BR1) as (SZ & A16).
    eapply (c1_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] d1 _ (Z.land b1 15 + 1) (dp + 2));
      try assumption; try lia; try reflexivity.
    rewrite ZL1; unfold zlen; cbn [length]; lia.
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
  ltac2:(KReplay.run1z (kr_t_HarnessCase ()) [] "#37xp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3g02^8g001XS10p,3ptrp,2DSp,4addrp,3zrdp,7dblocksO6g02_`Q!sR-I!sR0ip,7i!sR-aH!sR$2St!t'0!s\$2Clp,4gopsp,5gfuelg0034p,8stack_of!tT2!t-%5d_tinp,6d_toutp,5i!s7&i!s7&!t|'!tZ,p,3envp,5framep,5wr_okOFg004WS11!t[&2Stg0056S12g005YS13g0067S14Q!s%1g006\S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g007AS1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag007cS1BQ1<!s%%g008AS1CQ1<O1Q1=g008a!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Mg00:>Q!ut$:jS1E!uk$!uc&FO1S1GQ1<O2!uG'!ug$HO1S1Ig00;OS1JfRg00;iS1Kg00<HS1LO1O2g00<gS1MQ1Bg00=AS1NfEg00=aS1O!t3$E!s+'!t<&PO1S1Q!s2%RO2Q!sM&!sD&SO3g00>?S1T!y{@!y\%8GZ_STACK!ygu6clientfSfRfQfNfMfKfJfPfOfIfHfGg00?bS1UQ1BfFfEO3S1VOOg00@Bf3O1g00AZ!u23fVfKO5f2Q!uR~!uRPVfUfTfQfP!uV$SfRfLfKfJQ!uM%IfHO3S1W!uM$C<S1X!sn%fWfVfUg00CWS1Yg00D7S1!uc&Q1BO2O1S1[fQfOfRO7Q1X!tG'!s_$TfUfSfQQ1YQ1Z!{=%!sX%\!sR&!t1&TfSg00DWS1]!vF5!uY5fMO6g00F8S1^Q1;g00F^S1_g00G;S1`Q1;fQO2S1ag00GeS1b!~]2Q!{l%cO1S1dO1!s$%S1eO2O2S1f!uB+g00HCS1g!#5[<!#57ifTfSfLfMOB!tD%IbS1h!yh4MO4!sE%KES1i!sE=LgS1jfSfQfNO3!s9%NJS1kQ10fSfKg00OgS1l!xh&JfIO3S1mO1!sf'QES1n!#43&!s7$fS1og00RBS1pf0O2S1qg00R`S1rf0!~3'4Q1:!vg%sO1S1t!vl%ui201xpB0120S1vQ1m!tb$!zV,WfTQ1f!te$S<S1w!tD$mO2S1xO5Q1XQ1rQ1pfKO2!s3$oQ1_fKQ1xO2fR!s:&rQ1xg00TWS1yQ1S!t_$E!s%-!#3u%zO1S1{O1S1|O1S1}O2S1~!s}-Q1_fR!}B-!#4^+!s%;s!t#$20O1S2!y]&!yc&22O1S23O2Q1a!t1&M!uP$NQ1a!s}$8O1S24O2Q1pO3!tO$aQ!u56FO1S25O1S26!t%$2S27O2!s$?g00U4S28!#:,%0!}1$Dg00VQS29O2S2:g00W1S2;g00XTS2<!sQ$O1!{F6!#=v$4h!#=},fNg00YmS2=g00ZJS2>!#:I&g00[kS2?Q1SfJO2S2@O3O9fUg00]RS2A!#5_~!#5_LYfXfWfV!#8;%PfOg00_6S2BQ1_fLQ!z@&!|&$KfJO3S2CO2S2DO2!sB%g00_SS2EQ!uo,Q2@O3S2FO2O2Q2FOMg00`0S2Gg00aJS2HfIQ1^Q1;!y|$`Q1;fRO2S2IQ!#3{$!tV$HfGfFfR!sO%fMO2fEfDfCfBfAf@f?f>!si+fL!y:$5O1!t?$!sW%LO2f=!sI'!t+$J!s4&!u1%!s?%w!~Q$O2S2K!s;'g00bdS2LfYO1!sO,!|Q26O1S2MO1S2N!{J&2S2O!uK,2IQ!#6e1!sT%P!{x,Q!t{,!|f1E!s21!s%+9!|`/!s$02S2Rf<f;f:f9OOf8!u?+cDQ1S!sG%Sf7g00dcS2TQ1<O1S2UfTg00eES2VQ10O1O7O7f0!#9{%!y+$Q1[fSfQfT!#:i0ZfYfWfXfVfTQ!#:Y0ZfWfVQ!#:TIPO6!xt3TO2S2W!xt&S2XfRfU!t-$Q!#9l~!#9l&WfVfOfPOB!t?$!#9g4PO4!s@$i!s@<jfVfTfQO3!s4$kQ10fVfNQ!#9S'MfLO3S2Y!#9S%Q!#9N%vQ2Y!#8U1ZfWQ2XfN!}6&2YO2S2Z!#8P-N!#8P-NQ2ZO2fU!#8P'2ZQ!#7s3U!#7s023O2Q2W!#7512WQ!#7,/2WQ!#6`B!y2/[fZfX!y6$U!y22[!yh%!y2IQ!y25UO2S2[!y2+\fSfV!y2~!y22XfWfPfQ!y2<Q!y2<!s@'jfWfUfR!y2/WfO!y2,NfMO3S2]!y25]!y22[fXQ2\fO!y2']O2S2^!y2/O!y2/OQ2^O2fV!y2,^!y25V!y27[!y23[!y22[!y2BQ!#<e,2:Q2;Q!#<KRRQ2=!#9P/?Q1SfNO2S2_O3O9fYQ!#<7~!#<7N]f\!{e$W!#Jz%SQ!#<2$P!#<2/OfNO3S2`O2S2aO!#<2%Q!#<,1_O3S2b!v`%bOMQ2GQ2HfM!{y3VO2S2c!#;{&UfT!#L2$fV!#;J%QO2!#Np$fF!#<'&!#;{+P!#;{5PO2fAQ!#;p+aO!#;p0!w>$d!s;+2Lf]O1O2Q!#;A/cQ!#:z%2R!#=?$f=OOf<Q2Sf;Q2UfXQ!#9g1!#3A%]f\fZf[fYfW!#3A1^f[fZ!#3AJT!#3A4XO2S2e!#3A'ffVfY!#3A~!#3A0[fZfSfT!#3A;T!#3A;!s@'jfZfXfU!#3A-ZfR!#3A+QfPO3S2g!#3A4g!#3A1^f[Q2ffR!z5'gO2S2h!#3A-R!#3A-RQ2hO2fY!#3A+h!#3A4Y!#3A6e!#3A2e!#3A1e!#3AB!xl+_f\f[!xlKU!xl5YO2S2i!xl+jfWfZ!xl~!xl2\f[fTfU!xl<U!xl<!s@'j!{z$V!xl/[fS!xl,RfQO3S2k!xl5k!xl2_f\Q2jfS!xl'kO2S2l!xl/S!xl/SQ2lO2fZ!xl,l!xl5Z!xl7i!xl3i!xl2i!xl@!#9,dV!#9,7RO2S2mO3O9f]!#9,~!#9,Oaf`f_!#59$!#HD%!#9,$T!#9,/SfRO3S2nO2S2o!#9,:mO3S2p!v`%p!#9,'Q!{w3ZO2S2q!#9,&YfXfPfOfNfZ!#8T%UO2fM!#9A%!#95%!#9,+T!#9,5TO2fE!#9,,o!#9,1!w>$r!#9,-a!#9,4q!#9,,!#ON%OOf@Q2Sf?Q2Uf\Q!#Kn6af^f]!~{KW!~{5[O2!v#,\!~u~!~u2_f^fWfX!~u<X!~u<!s@'jf^f\fY!~u/^fV!~u,UfTO3S2s!~u5s!~u2bf_!v53\O2S2t!v8'V!z,'sO2S2u!#37-V!#37-VQ2uO2f]!#37+u!#374]!#376t!#372t!#371t!#37@!w|~!w|/`f_fXfY!w|<Y!w|<!s@'jf_f]fZ!w|/_fW!w|,VfUO3S2v!w|5v!w|2cf`!w|3]O2S2w!w|'W!w|'vO2S2!#at/W!w|/WQ2xO2f^!w|,x!w|5^!w|7w!w|3w!w|2w!w|>!#83dZ!#837VO2S2yO3O9fa!#83~!#83Oefdfcfb!~U$]f\f[!#83%X!#83/WfVO3S2zO2S2{!#83:yO3S2|!v`%|!#83'U!xz3^O2S2}!xz']f\fTfSfRf^!#7Z%Y!#_M%OfN!#8;&!#83+X!#835XO2fI!#83,{!#831!w>$~!#83-e!#834}!#83,!#K^%OOfDQ2SfCQ2Uf`!#830!~3~!~3,bfafZf[!~3<\!~3<!s@'jfbf`f]!~3/bfZ!~3,YfXO3S30!~3430!~32ffc!x73`O2S31!x7'Z!y'&30O2S32!~3/Z!~3/ZQ32O2f!#k3&rQ32!~35a!~3631!~3231!~3131!~3?!va9]!va<!s@'jfcfaf^!va/cf[!va,ZfYO3S33!va53!va2gfd!va3aO2S34!va'[!va'3O2S35!va/[!va/[Q35O2fb!va,5!va5b!va74!va34!va24!va<!#5ld^!#5l7ZO2S36O3O9fe!#5l~!#5lOifhfgfffc!}:$`f_!#5l%\!#5l/[fZO3S37O2S38!#5l936O3S39!v`$39!#5l'Y!xx3bO2S3:!xx'af`!#oc%b!#5;%]!#Y>%!#os'fN!#5l+\!#5l5\O2fM!#5l+!to%!#5l,!w>$;O2S3<!#5o+i!#5o33:!#5o,!#HH%OOfHQ2SfGQ2Ufd!#5o2!|s5_!|s<`!|s+ffdfa!|s/ff^!|s,]f\O3S3=!|s5=!|s2jfg!vy3dO2S3>!vy'^!|s'=O2S3?!|s/^!|s/^Q3?O2fe!|s,?!|s5e!|s7>!|s3>!|s2>!|s=!vE9a!vE+gfefb!vE/gf_!vE,^f]O3S3@!vE5@!vE2kfh!vE3eO2S3A!vE'_!vE'@O2S3B!vE/_!vE/_Q3BO2ff!vE,B!vE5f!vE7A!vE3A!vE2A!vE:!#48db!#487^O2S3CO3O9fi!#48~!#48Omflfkfjfgff!#C2$!#48%`!#48/_f^O3O2S3D!#45:CO3S3E!v]$3E!#45']!xs3fO2S3F!xs'efd!#ga%f!#3\%a!#TF%!#gq'!#{N&!tb&!#453`O2fQ!#45,!#{%2!w;$GO!#B{,m!#424F!#42,!#DG%OOfLQ2SfKQ2Ufh!#422!|Q5c!|Q+jfhfe!|Q/jfb!|Q,af`O3S3H!|Q5H!|Q2nfk!v\3hO2S3!#~j'b!|Q'HO2S3J!|Q/b!|Q/bQ3JO2fi!|Q,J!|Q5i!|Q7I!|Q3I!|Q2I!|Q;!v%%kfiff!v%/kfc!v%,bfaO3S3K!v%5K!v%2ofl!v%3iO2S3L!v%'c!v%'KO2S3M!v%/c!v%/cQ3MO2fj!v%,M!v%5j!v%7L!v%3L!v%2L!v%8!#3Rdf!#3R7bO2S3NO3O9fm!#3R~!#3ROqfpfofnfkfj!#@p$!#3R%d!#3R/cfb!#3R$O!#3R:NO3S3P!v]$3P!#3R'a!xq3jO2S3Q!xq'ifh!#b-%j!~y&e!#Oe%!#b>'!#r}&!tb&!#3R3dO2fU!#3R,O!#3R1b!sR,Q2Lfq!#3O4Q!#3O,!#B&%OOfPQ2SfOQ2Ufl!#3O2jfmfkfh!|2/nff!|2,efdO3S3R!|25R!|22rfo!v?3lO2S3S!v?'f!|2'RO2S3T!|2/f!|2/fQ3TO2fm!|2,T!|25m!|27S!|23S!|22S!|29!uq+ofg!uq,ffeO3S3U!uq5U!uq2sfp!uq3mO2S3V!uq'g!uq'UO2S3W!uq/g!uq/gQ3WO2fn!uq,W!uq5n!uq7V!uq3V!uq2V!uq6!~{ej!~{8fO2S3X!~{$q!~{~!~{Quftfsfrfofn!#?[$!~{&h!~{0gff!~{%Y!~{;XO3S3Z!v]$3Z!~{+e!xo3nO2S3!$/[&!t?$!#\v$n!~J&i!#Lt%!#]-'!#ls&!tb&!~{4hO2fY!~{-Y!~{2fO!~{0u!~{5[!~{-!#@p%OOfTQ2SfSQ2Ufp!~{3!{z$qfi!{z,hfgO!#U`4!sB%ifhO3S3\!|'2vfs!v:3pO2S3]!v:'j!|''\O2S3!$/t/j!|'/jQ3^O2fq!|',!$/t5q!|'7]!|'3]!|'2]!|'7!uX5jfiO3S3_!uX2wft!uX3qO2S3`!uX'k!uX'_O2S3a!uX/k!uX/kQ3aO2fr!uX,a!uX5r!uX7`!uX3`!uX2`!uX4!~[en!~[8jO2S3b!~[$u!~[~!~[Qyfxfwfv!~_$qfpfo!~[&l!~[0kfj!~[%c!~[;bO3S3d!v]$3d!~[+i!xm3rO2S3!$-u&!t?$!#Ye$r!~&&m!#KB%!#Yu'!#gC&!tb&!~[4lO2f]!~[-c!~[2jO!~[0y!~[5e!~[-!#?y%OOfXQ2SfWQ2Uft!~[3!{a1lfkO!#`~2zfw!uo3tO2S3f!uo'n!v|0mfl!v|%g!{g/n!{g/nQ3gO2fu!{g,g!{g5u!{g7f!{g3f!{g2f!{g5!uB/{fx!uB3uO2S3h!uB'o!uB0nfm!uB%i!uB/o!uB/oQ3iO2fv!uB,i!uB5v!uB7h!uB3h!uB2h!uB2!~%er!~%8nO2S3j!~%$y!~%~!~%Q}f|f{fz!~,$uftfs!~%&p!wg0ofn!wg%k!~%;jO3S3l!v]$3l!~%+m!xt3vO2S3m!xt'uft!#WV%v!}P&q!#Iq%!#Wf'!#cX&!tb&!~%4pO2fa!~%-k!~%2nO!~%0}!~%5m!~%-!#?#%OOf\Q2Sf[Q2Ufx!$'62!vY,z!uU3wO!$&d'q!v_0pfoO3O!#oM/r!{E/r!sT0qfp!w5%nO2fy!{Y,n!{Y5y!{Y6!tZ%xO2S3o!{c3o!{c2o!{c3!tn+s!tn/s!tn0rfq!tn%pO2fz!tn,p!tn5z!tn<yO2S3q!tn3q!tn2q!tn0!}Qev!}Q8rO2S3r!}Q$}!}Q~!}QPp+01Bp+01Ap+01@f~!}^$yfxfw!}Z&t!w[0sfr!w[%!x#$!}Z7rO3S3t!}Z%t!}Z+q!{'3zO2S3u!{-'yfx!#U^%!{T&fu!#HP%!#Un'!#`}&!tb&!}Z4tO2fe!}Z-sO!}Z1r!}Z0!un$!}]5u!}]-!#>%%OOf`Q2Sf_Q2Uf|!#<`2!{'$u!{'/v!vN0uft!vN%vO2f}!{',v!{'5}!{'<|O2S3!$+m23!$+m13!$+m0!t_,w!t_0vfu!t_%xO2f~!t_,!$-D5~!t_<}O2S3y!t_3y!t_2y!t_-!|bez!|b8vO2S3zO3O9!x@$!|e~!|eTFp+01Ep+01Dp+01C!|o'}f|f{!|k&x!wb0wfv!wb%!$-M:3zO3S3!$-M$3!$-M+u!|k3~O2S3!$-M'}f|!#SN%~!|:&y!#F`%!#S^'!#^>&!tb&!|k4xO2fi!|k-!$-M2v!|k4F!|k5!$-M-!#<k%OOfdQ2SfcQ2Up+01A!|n3!{$$y!vD0xfwO3O2O2!sW$!{$+!sI/yfxO!zl$!{92!#5D$!{<:!su&S3~!{?3~!{?2~!{?/!tL5zfy!tL<C!tL?BO2S40!tL240!tL140!tL+!|ce~!|c8zO2S41!|c'F!|c~!|cTJp+01Ip+01Hp+01G!|m1!#:h,!|o&|!w`0{fz!|o$42!|o:41O3S4!yt$Q43!|o+y!|o2!t?$O2S4!$/M&!tK,!#Qk$!sG$!|J&}!#EZ%!#Q~'!#\>&!tn&!|{4|O2fm!|{,42!|{2z!|{4J!|{444!|{-!#<4%OOfhQ2Sfg!|{&E!#:k5!vK-|f{!{,<F!{,?EO2S45!{,35!{,25!{,+g00fi!{/a!wF$!{28}O2S46O3O9S47p+01I!{5~!{5TMp+01!x1$Kp!{D'!{:$!#932!{5%p!{@$!wk/~f}!{8%!$1b:46O3S4!$1b$49OMS4:!#3=1!v5'4:O6!{V&|!{V6FO2S4;!{V-!tl%!#D^$!sG$!s[%p!#6E$!#Z[%!{_+!sx+!u:&!{\3!s=$O2fp!{_-!$2=2}!{_4M!{_5;!{_-!#:~%OO!#{]+!%&2:!$xG'!$xb&25O1S4<O1S4=O1O1S4>!$yC%4?O1S4@O1S4AO1S4B!$xi,4Cfj!|m&H!|m,!wT%!%6L~!%6LNp!z75!#6K+!z2,!#6i+!#6Z,!z5%!ws$f0O3OO!#h@$!sV+B!#hF'!sU$f1!#hI&!#]1/!sP$f2!#]4$o!y'&D!{?/!tE$f3!#>#+KO2!#4O1!sZ$f4!#4R'g00hJS4D!{=$8!#3VdH!#3V75O2S4E!#;b&O!#3S~!#3SRSp+01Rp+01Qp+01Pp!#3g9I!#3S+F!vo3Ef5!#3V$F!#3V:EO3S4G!#3V$GOM!#3:&p!#;8+!#3=/LO2S4H!#3=%S4I!tY1!#=G,!sS$!~j,GO2S4J!#GU&!#QJ'!#3L-F!#3L-S4K!sc,FO2S4Lfv!#3R,F!#3R15!#3R3!%'A$4M!#3U0H!#3U%S4NQ2R!#4~&OOfqQ4Cfp!~J&N!#<9,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5f}!#33~!#33R!#:?;!#BX+!#Bq+!#Bb-!#:B%Q1Y!yS$!#360!sY$A!#36/@!sP-!#3<8A!sH-!#3B,C!{-3B!sN-!#3H%J!#3H7C!sO/!#3N%2c1!#3K3g00kHS4O!#3PC!#36+:g02dOS4P!sZ/4hopsg02f6S4Qg02g]S4Rg02iAS4!%<+$7O1S4TQ4TO2!tj+2O1O3!}:,!tTGZQ1DQ!#Jq$U!tZ%i^S4V!#5`E!#J:%0Q!tT$!xG$O:Q4U!sz+!sj'Q2:O2f0!t^Gg01Y:S4W!tX%k>!v14O2Q4Wg00nB!uRE!wT$o\S4XQ1DQ29f2g01mhS4Yf1Q1pO2O4O7pB0000O9i262x0i271fi281rn2001126000120127128!%Ch%4ZO9i291s!s6$9S4[!#84$N!#84~!#84R!#8/1Op!#8/5!wz$!#84+E!#;}3!{[/S4\O2S4]!sK'!z1'S4^!z@-MS4_!#8:-B!#8:5KO2S4!#|0&S4a!t_1!#b@&!sP$Q4L!#8$0!#kc&!u%,!#8&-b!#8&+EO2S4cfu!#8&,!u6$!$W-&4^O2S4e!#8%/R!uF%f!#8%0`!#8%'gQ2R!#F#&OOS4hfpQ4Cfo!#8+%M!#8++S4iQ2Gg013PS4jQ1<Q!s+@g014=!%=X$4kg014jS4lQ1<fqO2Q4kO4Q!s5%xO2S4m!s8/~O2S4n!sr'k!s<%Q4e!s^&S4o!sQ'!w+$O2S4p!tN1!sZ+c!t:1|O2S4q!sL32R!t$+rO4!t&/BO2S4s!uX7!sb&fv!sa+t!tB'LO2S4u!t34O!sP+v!t1/AO2S4w!u592J!sZ+x!t>&zO2S4y!tT3s!sN+zO4!u9$2U!wd=!s\'w!s\+{!t^,!{/$|!vg4f!sR&!u1/IO2S4}!u19!zO&TO2S4~!t6'50!tH&{O2S51!t^3t!sN+2!t7,Q4aO2!u<>Q4b!xR1}O2S53!sL4g!u76@O2S54!s}:d!s}1yO2S55!u%3r!u%+6!w?%O4S57!$;f+!#N1'EQ!#MB+S58O2S59!|s85:g02lfQ1MQ1!|M&5;g02mAQ4iO1Q2UO3Q1Mg02nGS5<g01<\S5=O1g02oOQ10Q4iO2S5>g01;TS5?Q5=Q5:O2S5@O3g0169S5AQ5;Q2UO2g01A^S5BQ5<Q!sk%30K!t\'g031nQ10g033P!uH-6O1S5CO2S5Dg01HjS5Eg01FYS5Fg010\S5GQ1G!sQ$dO1S5Hg011?S5I!s<'!%J]-EQ!%T0+S5JO1S5KO1O2O3Q!sm&pQ!s`&tO2O3S5L!s?$3!sd$PO1S5MO1S5NQ4TQ5IQ!s/$!sO%OO4S5Pg02EPS5QQ!#51-O5O3!w@$O3O2!us'Q1M!s1'f0Q!vX%2G!|V=!s+$56Q55!y?%54Q!#4I$|!yi4u!sH&3Q!#3i2!vf$R!sW1!}E&Q4!~^$vO4Q!#43+xQ51Q!|/%O4S5S!~HC!#6X$S5T!tA,LO2S5U!{W4M!|0+S5VQ!#6Q'50Q!#613fu!{^+W!}a/IO2S5X!tX:!sI%K!|e+!#804N!}Z-!#5i9!#L6,!#Nx,!#Fp0!t0+yQ!#5f$S5Y!s,%ZfqQ59!#L%72S5[O3i2:1mpB012:Q5B!#:d$B<S5\g01=cS5]g01C_S5^Q5NQ5OO2S5_O2S5`!tj$!yU+!yS3!wm5!w$/!vz20O2S5a!v}&bQ4qQ!w'&5XQ!u?'cfqg01>HS5dQ1;Q4CQ5DO3!uO9Q!uO%;1b!uO$;!uO%!#@R,pQ5_O2O2S5e!u=;5c!vX>!t/$!t&'A!sc,@!#Q-+!#A`%!s5'pO2S5fO2S5g!tJ+hg01DGS5i!t_'S5jO6g01F1S5kQ5FQ!wD$>mS5lQ5NQ1;Q5OO3O3S5mg01GES5nQ5]!w_&3S5oO6Q5>g0347Q10Q!#@h;Q5GQ1HQ1O!#^E,!%X+,5KO!%Wm1S5!#4A$HQ5p!#3p$qQ5PQ5CQ5AQ1=Q1IO1S5r!x=$IQ5qO2S5sO2!vw$rg016SS5t!ta$CO2Q5sO3dS5uQ5AQ29g010<S5vO2S5wQ1M!s9%7US5xQ5qO1Q5v!sU$y!t:'Zg018US5z!#L_$5{O1S5|Q4lQ5{Q4XQ!s?$!tm%O4O2S5}!tX&|g019AS5~!s~&}O3dS60O>O6O4g00icS6!#Or4Q!#OmPQ!#Oh5Q4QQ4R!w6$:O1S6!#OQ1S63Q!#KD+4_O6Q57fpQ!#;v6!x%:4!x84!sA/!#cx6!s%+4<O1S64!xW&65!xd-66!xw3!s$3S67!y/&67!y/$68g0122S69g012^!#:p&OQ26O1S6:!#:x&OQ!t'$!#;;6OQ!tS$!sA'3Q1QO1S6!#?B1=O1S6<!tR%!s2$>Q5IQ6;Q6>!tW%?O4S6@Q5C!~+$7fpQ29!#55$5LS6AQ1;Q4eQ5fO3S6B!#@L3!vT2EQ6=!ul/C!s1,DO2S6E!sg7EQ4AO1S6F!sS,GO2S6Hn010!s#$20000S6I!#AN6Q5AQ!|a+68O2S6J!|a'Q!|\%59O2Q6J!{,$KQ!|L'Q5xQ68!|G+6L!sp$!|/4!v:$!|/$6M!|/'Q5~!sa%6M!sa$Ng01:2S6OQ1<!#5q,Zfqf0!#5p8i2<1ypB012<!w6%Q!w1,]O3Q!#7d$59Q5lQ6;Q1;Q6?O3O3S6P!sB-DO3S6Q!vE-101Q6Ig01?XS6RQ6BQ58Q6DQ6GQ5C!xd$?!~}$BQ!wV%S!s4'!w7$TO9O4Q6B!v;$AQ29f0O2S6U!vN&6Bf0O3S6V!s3$VQ!#g|6!~cR6!#Z^P4U!t2$!#ZNXLO:Q4ZO9!#Wn$!#3M$R!#Wk~!#WkRVp+01!yA$!t~$Sp!#Wu/Np!#i0'!#Wk+I!#A#2H!#A#+S6WO2S6XO2S6Y!#UX$6Z!#Wa+O6S6[!#FDEWQ4q!#Ez%RQ!#Sg0NO2S6\!#Bm=p!#Or%6]O2S6^!#B[%w!#Fi%S6_!sr,FO2S6`!tU7kQ4y!#A&$6a!t'3JO2S6bO2S6cQ4vO4S6d!sy,EO2S6e!sm'xQ4nQ4{O!#RdF51!t?&f!st,OO2S6g!u]8!#YG%VO1O2S6h!#P^5MO2S6i!vq'0Q54Q5TO4S6j!#GI'!#AF0!t@+k!#\$&6l!#RL@!sf'!y,&!#[o&S6mO2S6n!#Fy's!s_;Q6k!#[B&6o!u:6DO2S6p!tK?!z&%!#Zd'53Q4t!#KU%6rO4S6sft!#5D$f1Q6EQ!#804tfs!#6+%Q!#mS0=1KpB112=f1!#4<'g01A>S6uO3!#F7%!#H;'1<f0Q4~!#ER&S6v!sH'eQ6vQ5A!u3$~O2Q5hQ5jO6Q5mQ5oO6S6w!sf%Q5mQ4~Q1<eO3S6xQ!#A#$6[Q!u:$6E!tv5!#D[A1EQ5JO1S6yO!#>Z3z!#>Z&z!#=%${Q5EQ5F!#>S+1EQ1cO1S6|O1S6}!#>@,y!#>@&LQ5OO4S6~!#=`%!wm/6_Q!|i+6dQ!{z+50!{z'S70!{}'!wp$71!$`Y+!#?4,!#=f,72O2S73!wv7!#=$0{O2S74!#=$16EO2Q74O3d!#<}0{!#<}&!#<z9~!#<z&75!#<z/{O1Q75O3dg01IVS76!xw$<!#TYJ4t!zk$kO4Q6p!#5;$!~I,!{P'6c!|P,!#4n$77!|+,GO2S78!w=1f!#4]2KO2S79!#Ti%S7:!w],5b!~r'!#4ME!#77%S7;!tN,PO2S7!}N:!#4M$W!~m$7=!~9,!#7b'50!#S],k!#W]&S7>!~`,!#4N5!tA$?!#4N&7@!#4NLJ!#4N,7AO2S7B!#3;'R!s_;Q7?!#4N&7C!u;-e!t>@!#;e0I!#Uf9!#8h+S7DO4fuQ73ft!{A&R!#C?0>1tpB012>!#3&$f0O5!~},!|G$!{}7!~}4!#K,-!#KK1!s%D!#Q8'M!}B%E!}K'F!#3c2!s$,S7G!s95H!#4$%7HO2O3S7Ig02HhS7J!#K45!sf$!#K4+6|O1S7K!s@$FO1S7LQ5IQ7KQ7L!sr%MO2S7N!#4=%!#3W74!v&4!#3l$<!tq/OO1S7P!s8/QO2S7R!#4$6S7S!#4'/7IO2S7T!#4'173O2Q7T!#4'27I!#4'@!uB$!#4'$U!#4'-!s^$7UO3dQ!#Iw1!zV/77Q!~}+!~W%6j!~I'!z1%f0!z09!#JD%!#Il$73Q5lQ7K!s2$MO3O3Q7Rg02ITS7VQ72Q7Q!wJ$M!#IO%!vK%WO5O4g01K8S7X!zh'Sg035WS7Yp!#ER9!#vS6!#E\,p!$/f16W!|k'Q6Z!#HE$Q6mp!$Ns9!$%H,!$-N+Q6q!$;%-p+01!tl$Xp+01Wf8fofnfrg01PVS7ZQ!tH%VQ1KQ!&KU$Q1o!#Bj+!#3j-[g01MAS7\Q11!~o$JQ2LQ1og01Q=S7]!sn%!sa,!v[%!#C],!t2'!s{'!sH&!t1-^O<frO4S7_Q!t=$Q_S7`!u-$O1Q1oQ1p!#7-0ag01RDS7bp!#5g$RO2S7c!sP%p!$&x&!s]$!sA%d!s4'!wI$L!s<$O2!&Py$!&Q#%7eg01S5S7fQ1SQ1}O2S7g!$YE$Q1SO2S7h!sk'}!$'~%!$a-$!sf'i!s/'j!sN'!s\$kg01S]S7lg01T9S7m!t,%f1O3!$#7$i2?2Ha!zg$?S7nQ7kQ7l!si'~!tt-!sF$of1Q5Ag01T]g01UC!t7'O2Q7heS7pO1S7qQ7iQ1Yg01UdS7rO1Q1CQ7rO1g01c=S7s!z$$g01VnS7t!s3'c[S7ug01X0S7v!s;'X[S7wQ4WQ4Wg01YZS7xg01WLS7yQ!sL&Q!sG'Q!sB$Z:S7zQ1Bg01[kS7{!xY2|g01d?S7}Q!sA%4TO2S7~!|q$]XS80O7Q!t&9Q!s}$Q7~Q!sc+24O2O4Q80O7O7g01^8!s_,xO2S81g01^Zf0f2!#TC$Q6u!#4,$29g01_Lf0f2O2Q6u!#A5$`8!t|$pf1O3O4S82i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$B!$K\&!{N&!$0@$oQ4T!tx%2f0i2C7__arith!sY$Ci2D6__sat9!s6$Di2E!s6%8!s6$E!s<%S83i2F7!s?$10!s:$Fi2G4cstr!s4$Gi2H3HK!sA%HS84Q84!#WF&YO2g01LVS85Q!$Lm$!#Rb,2L!~a+1S86O2S87!s;$!~s$S88Q87O3!s^,6m!#h7$89Q6mO3Q7\!vQ$B!sH%O1Q1Bf0!$-}$!s9-!x~%M!#w#$Bf1f0O3S8:O1!#7G$!$/U%8;Q88Q89g01NDS8<!t$'!s%-2B!t/0!s182!sS'!uv$g01NjS8=!tT+OMS8>Q2!tT%2O4!#8t%:i2I1n!s1$IS8?Q87Q6mQ!tS81_!tSE!sJ$!tS+Q!tN'Q8>Q1_!tI3!tD'@p!$-Z&I!s^%!s1$O2Q86!yk'g01P1S8A!#73&!v4%L!wy$!tW9!#78+f0O1!tA&0S8B!#7>37^O<OBS8C!xo'Q1pQ!t9N8BQ1LQ1p!#8/&!y>$DO<S8EOB!vo'CO<Q7_Q7[Q!#81+7aQ7cQ7eQ7gQ7jQ7nQ7oQ!#4u%BQ1YQ!#4s1VPS8F!y_$O2S8GQ!#4s%!#3??g01]5S8H!s1%ZeS8I!#4T%HS8J!t6$5O2S8KQ7|O3S8L!#3j%!u<%MO3g01\NS8NQ8L!#3z%Q81Q82!~z%!~n%!~e%i2J4__x!{C%!t%%!},,!&U9%!#5e$8O!t-$Q8OO3pB112Jf0p+01PO1!~}%!~]%!~i/!~[%!~S%!~L%O4!~57g01`WS8PQ1BQ6WO2!t>%QQ2LQ!s;%!#m6,S8RO2Q8QO3e!sq&6ZQ6YO3eObO4OBOBi2K3sf!tQ%K!uN$=!#D+%6BQ5v!v<$eMS8S!#c`~!#c`vK!#c`5Q!#c`~!#c`R!#E/6!#D}7!xm,H!#Ny2G!$<M/8TO2Q!$<:0!$<7$!#S=;!#RG$2!#`j&Q4s!#U?%i!#PN=!tX$!#P6+54!$'+&!#Q+17>Q6^!$&o$!#^a+x!#^@-!#U%86a!#T3+!#Tc7U!{C$!#RK'5UQ70!#TA=NO2S8U!#TA%!#T>LH!~,,!#Rs,w!sY;Q8U!#T8%!th-R!t5?8T!s~-!$$E&O4O4fsQ6Hfr!#Lf%P!#a'-g01a7S8!#n+$uQ29Q29p-0f0Q7lg01elS8Wn0112;!#av&i2L1e!{k$Lg01fIS8XQ5vf0O6Q8WQ8SQ8Wf0O2S8Yi2M1H!~g$M!#9C%=!sq&1!#pT$f0!#4l%=i2N2b!#?z$NOBO6Q!$X[lG!$X[6!$DZ,8Z!$Xa&!$GS~!$GS~BQ!$G%'!$X@08ZO3S8[!y+$8[!}s$4iO3!x+%!#9k$!w^%!#fA$4!s+$5!~o$!sh&!$a4~!$a4W!v0<!$Tu+!#5E+!$h^,!$J`/UQ1Bf2f0O3!$U-0!s`$F!$U-/!s_&f3f1!sT$!$U28F!sL&4!$aP$!$U6-!#6a6!sR$5f!sP$O!$U:%OO!$U:6H!sS&6f4!sS%!$o:$!|+mL!|+9!tC$7f5O3S8\O2S8]!|3'S!|3~!|3TWp!#YL4!#YB7!#;9+J!#c448\!#;4$^O!$ao88]O3S8_!|U%_!$ao0GQ7@!t:1!#Y~1PQ7!vV$!#Z-:Q7BQ6bfz!$O{+!tV%!#e/,8\!#Te$=Q2OQ7CQ2R!$Q/&OOfuQ4C!#]i7!#DU$1!$`L$!$`D$!$`<$!$`6%0!~5~!~5T!wv2!#5:+!$lM+!#@O+!w$-!x5,C!zs&1!#@P,!~;0!sf$E!~;0!~i+!sZ0!~A9!~g+!sR0!~G-G!yo3!~s+!sX0!~M&N!~M8!~z+!sY1!$`k%1feS8`!tg%f6!sI'g01gDS8a!s>%p!#3;-!$$5,8bf2O5O5!sa$!s[%hS8c!v:&Rp!|$%!v:-I!~c'!v:1S8!%g1'!zb$>f7O2S8eg01iFS8fQ7AO1S8gf!#VS$@g01j]S8hQ1?Q8dg01k;S8i!#A@'1S8j!uX$!#bG'W!#bG6W!#bG/8kQ!#bB3Q!#b=$W!sW-!#b=-W!#b=77^O<fsO4Q8k!#Pr%X!#a}1X!s^$!#au$KQ!'/r$!#ar&KO2Q!#ag1M!#ag5!#Qa6!#Q^0Q!#_N%!#QTGQ8MQ7}Q7|!#PiA!tf'!vT'f0!#P6:S8l!#P94!v\$<Q8gO2O;Q!$R+%CQ1?O1S8mO1S8ng01k[S8o!yZ'Q8g!x&+4Q4lQ8m!yZ$?Q8e!y[$!sb$p!{j$3Q6wQ!#~0'!$@1y4SQ1_g037@S8qf9!v&${O1S8rO2!v7,!$h}b!#PcV1_Q8qf:Q!tX4p+01O!#Pw5U!#<d~!#<dR!#mD,p!#<n&!#o27!#<d+L!#5@2K!#3e%9!#4R-s!#<v$t!#Q+5S8u!#<`%I!#NP5RO2S8v!#{k&8w!tV1!#9:+F!sS$!#Q++MO2S8xp!#pGC!#O-/!&~D/S8y!su,LO2S8zf|!#=b,tO2S8{!#=e0s!s_%|!#Q:/Y!#51$}!$fg/8v!#|{&8~Q2R!$hB&OOfwQ4Cfv!#>5%T!#{F+!$L9&!#TSDTQ54!$&l%`!#P^28|O!$3a4QO2S90!#Q788z!#Q/&6p!$Xr'}!#Rx8!$+3%S91!sc'xO2S9!$Xy&!t='HO2S9!$a?'xQ4sQ6aO!$'@Gn!t/&!st-RO2S9!$a62Q8}!u^,!$'^'50Q5RQ6f!ut,Q8w!#U=@8y!uu+e!sB4~!t2-8!sf:{!#Uf,!$+?$O4O4S96fwQ59!xW5O7Q5uQ5yQ60Q!$0VR7>Q4w!t<%!t^,!$'W;f:!}X-97!zK$98!uI,!vs,!so'9!v%-!xx&!$:/09!#YQ/p!#YH%9!$1%&!yO-x!wP,O4S9:!$>PB!{7%S9!$1%,SO2S9<!u]9!}0%Z!}0$9!$1%+S9>Q!{O+5bQ6pQ7;O!$0s>!t3$!$0s'9@O2S9A!tr9!si1p!#>s$!#3V,9!$0s'!}M5!tG+9!$0s'9!$0s,!|<,!s]8!#7#0LQ97!$0n1!|o'S9DO4O4fxQ59fw!z9&U!$%d3!$0i48uQ!zp<Q68Q!$Qx'!sL$!$Mh-8|!$Qs$9E!$?Y79F!{i86KQ6LQ6N!$+A8!yE5!xF00!xF-9AQ!uj'f0!ui><!u'4]O3Q6PQ!$OF39FQ6RQ9E!$OA56SQ!$O'%9EQ29Q!$Ny+!s|$98!v%$f0O3!t<$!sA-!}S5<!}S/G!y$%H!sf,!#k%e!#B=AQ8qf=!#@V1S9I!#B3~!#B3@>!t[4J!#B6%S!#B65Y!#B6~!#B6R]p+01\p+01[p+01Zp!#X09S!#B6+P!~53O!y/&=!y//KO3O2S9L!#B669M!#9$E;Q6p!#3'%p!#3d>9KO!#h~/!#7+'UO2S9N!#4M=p!$@9%9OO2S9P!t;%9!$p~'!#mV2!sh+s!#8@%Q!ss3!#5u%R!#9I$!$p>+xQ6`Q9!#<O'!$q7B5R!t/&!$q7,VO2S9U!u~9!#9I$]O1!u}8TO2S9V!s`&50Q78Q9;!tW%W!#9S;!t=$X!#n,'S9Y!v&:!#9P3P!#n05S9Z!#<O,!#9P4X!#n30S9[O!$ui7!s]-9L!#9;+6eQ91O4S9\!w$']f{Q6tfz!#6S%X!#]93!$P<,!#5<9;!#W&,2O2!#8y%^Q6uO3Q!#y@h!#5=E<Q!#PG~!#PGH9I!#4{%R!#4{5X!#4{~!#4{R!#4v1!$@N<!#4{+O!#4{2NQ9G!#4i$_O!#z#V6f!}v'!{Y69H!#Ap,V!{F>p!$[+%9`!{K'78!#4F&5U!}B:!#H/$S9aQ9P!#FT%!|R+x!|4'O!#L:;9QQ!#6,+!#3h6\!#3h0!#F`'50!#56+!#3X;UO2S9b!#z_SO!#<D-cO2S9!%03'93!s_;Q9b!#ze34!$]7?9_!#3U,!#C%&O4O4fzQ6Efy!#3O%W!#3O-Q!#z`$5v!#z`-8WQ7l!#z[0!#zV$Q8XQ6u!#zQ'Y!#zB$S9e!#zE&!#4>%9^Q5v!$]O+\Q9`Q!$~z%GQ5N!#a~'!%-6$!#6j+3S9fO2S9gO2!uM$MQ5;Q1=Q8mQ5;Q!#^p'Xf0!#^o01<g028jS9hQ1>Q1;g029US9i!s1%:>S9jQ1>g02:\S9kf0O1O4O3S9lO2S9mQ2Ui2O2bsn1011!ue$21112O00!t'+;\S9!%eZ$>f=O2O1S9oO2S9p!$_l'9q!%#G1!xh%9g!w[$!sD%8nQ!#`m-!su%<O2S9rQ8pO3S9sO2S9tQ8n!us2f0Q!tw$!tq5S9uQ9pO3i2P1o!tZ$P!tW&9nQ9rO1S9v!vk,5aQ!u&,Q!%5#$!~5&vO2S9wO2Q!vd'Q!v_$Q!vZ$Q9kQ9s!vV%g02=4S9x!t+$O6!w^,WQ9d!w_,f4!'1D3Q!~i$!v1&5i!v@-6!$Oh%9`Q!%$u'9fO3S9yO3S9zg02>ZS9{!sG$N!sA$O6!uJ%g02@@S9|!tS,z!#i#'8mQ9l!uc$OS9}O5S9~Q9w!$6C%5;Q!s5$Q5;eO3!#NI%9MQ!#<h$H!#<h4!$|e<!$Wb1!$}$4E!$Wt&:0O!$WN2:1!s952!$Wa%:2!{}$:3g02AfS:4g02BRS:5Q5v!$dp,cO1S:6!$Wt+!sy$!s_$7!$|k,NO1S:8!sL-0!sL%Q9fO5S:9!#^>/!#Ch-9WQ!#As19ZQ9pQ!#@r&!#@C&f!#`?'!$e,-!$ZU+2S::!#@_6S:;!$X$/:3O2S:<O!$e,1HO2Q:<O3dS:=!$X'/:3!${/':>!$X-8!uT$O4O2S:?O!$X-,!sa$:?!sa$@g02C>S:AQ10!tk'!tx%!z[&OQ9yO3!yt+9}Q9oQ!#SG$1Zg02DgS:BQ1AO2S:CQ4XQ!s4$Q5Qg02F9S:D!w?$<Q:7f0!#936!w#/1Q6e!#<q%|!#8r9!#Cp,>!#K},:E!#9+09!#;o1kQ9!#=s,!#JF%!$u?0!#I+&!#=_+RO2O2S:F!$8U%!#Ju'x!#HZ+O4S:G!#J5A!#L}%S:H!t/%!}h$O2S:I!uZ9!#=K$^!#=K1!#=x&50Q93Q9!#Ys$:J!#=N;!t0$K!#J$+:L!tl9!#=Q4Q!#J$6:M!#O5<_Q:K!#J$1:N!#A#5!x9<p+01PQ:EO!{j$O!#=i,!#@,$S:P!#=n%5f|!zW&6H!%%d$:Qf{Q2UO5p+01Y!$L+'!%Bs&:;O2S:Rf0g02FiS:SQ:RO1O!%:x%g037^S:TQ9o!#=C/8r!#=>%8r!#3Y$UO2S:V!#=9'1<f0!u=&8q!#86&!#;r&>O2O1S:WO2!se%2S:X!#9u-!ux+!sa,o!sR-YO2Q5kg039AS:Z!th$!#8l&:UO3S:[O3S:\g039mS:]!sG$N!sA$!#8l$1<Q:\Q:Y!$uA$!#v4~RQ4SQ9J!#Z^~!#Z^@?!#Z^2:^!#La%T!#La5Z!#La~!#LaR^p!#Zc4!#u}1!#cI&!#La&QQ:O!#LI6!|l%!#45-:JQ!~M2:M!}2&!zU$!}T'!|e'f|Q::!|U$!|S$!#>:AE!#>:9!$oi1!s++{!#={-_!#>64`!s95a!#>I&a!}5%bQ5EQ:Z!#=n%!#>4/`!#=f%!sA6_!sA&:UO4S:c!#>%/!vMKX!vM9!#>12!v+'4@O1S:dO1S:e!uG+2S:f!v|5!$|E1:bO2S:gO2S:h!#>A/::O2Q:gO3dS:i!#>A0b!#>A+j!#>A9c!#>A'k!#>A/bO1Q:k!sa$l!#rtS9!#n/$k!#82/!#=?<?!#=?-m!#=?/S:nQ!#;N+!so':F!#9<%oQ4!#xq'!$}V1!#<<&!#=E+S!#6>$p!$|z$:q!#=w,x!#;z-rO4S:s!#=KB!#?o$S:t!#=K+XO2S:u!uf9!#=K$_!#=K1!t1'50Q4}Q9Q!tO%v!#=K;!t0$w!#=K,x!tl9!#=K4R!#=K7yQ5a!s\;Q:w!#=K2z!$SDB!#=K2QQ:!&[4$:{O2S:|!#XC,9;O4S:}!|@&}Q:ff|!{i&Z!#r}6kQ:ZQ:WQ:[O3Q:Xf0O5!#SR+5]!#SR0S!#SM&S!~~%~O2S;0!#=561SO2S;1!#Qi';2!%R25;0!u{$;2!#=5%;1O!%QE,5g!sG'!%Q#$!s3$6Q!%Pw&!#=5,~O3S;3O3S;4Q!%Pp':~O3O6S;!$i]$<Q;4Q;1!%3N%;6!#=6~RQ4SQ:^!#=6~!#=6@@!$3{8U!#=35[!#=3~!#=3R!|`$!#=81!$476U!#=3+RQ:{!#=35S;7!#4^&!#3x,:vQ!~82:y!|u0!#E'4?!$dZ$!vo$S;8O2S;9O2Q!}i'!|w%S;:!|z<!%:+D!#=K'2!#T^'S;;!#=33;<!#=3%;<!}3$;=!%:;225O1S;>!#<x+!sl$!%Qh562!#=6$~O4S;?!$3Q;!#8r-:o!vG&;1O2S;@!%6x&;AQ6gQ:r!#dS$;:O4S;B!$6K+!#TJ,!#=//;C!#4D6!#=//;=O2S;D!#TG1:fO2Q;DO3dS;E!#=+/;=!#=+';F!#=+8!ub$O4O2S;G!#=+-!sa$;G!sa$H!#=+T;Q78!#MN%i!#7eCf!&+t,S;I!#=+0;JQ!#;/+!so':!#Q~%;KQ5a!#=+&7!wq2t!#=+2TO2S;LO2S;M!#=/$;N!#=a,x!#;^+!$6iC!#?Y%S;O!#=%+YO2S;P!uc9!#=%$`!#=%0!y_+50Q4pQ9TO!#is>!t,$Q!#isSS!#<{5!~>B@!~>0R!t</!#=O3;Q!#jD3!%N3?!#=L2RQ;I!#ut$S;S!tm'!#AW'O4S;TO4f~Q;Cf}!|'&[!#=I5;4Q;1!$1H,;7Q!}%$!|b7!#4+E!s+2!s%'6|O1S;U!#432VO1S;W!#4K4X!#4K&X!#4K$Y!#4K/!%GP-!sd$!#JX8!t=$!se$ZQ9fO4S;[!#4K5!#3y$!{^&q!wIC_Q;8!y,/S;\!wA6!#4k+]!#4k5!#4n$dO1S;^!ui,_O2S;`!#4vD!{3$a!#4v1;CO2Q;aO3dS;b!#4v0Y!#4v+c!#4v9[!#4v'd!#4v/YO1Q;d!sa$e!#4vG!#3w-;KQ!#7~,f!#3i+!#3@-5b!#3@2!zs'`!zs@!#C<$;9Q9yO3S;gQ;\g02HJS;h!t1$!'UY2Q;9!#@P-O2Q;\Q5nQ;9!#kZ&Q5i!xI16!{x0]f}Q!wd7!#jw<E!#=+8!sG6!#Sx064O1S;i!y,'j!{}/k!|83!s$3S;l!|H'l!{a%mQ69g02X@!#=o+4<O1S;n!|7-k!|R0!#>2/j!sA,!%hQ1!tr'O1S;oQ!%hK$;o!tD%pO4S;q!||&!v[$!%hK%2Y2S;r!$'}%:|Q;1O3O1S;s!#=y5!s/%7OO1S;t!uZ/uO2S;v!sX6!|^/wO2S;x!$>T1;y!|oEmO2S;z!|o3`O2Q;z!{r${!|o1m!|o,|!|o:q!|o+}!|o0mO1Q;}!sa$~!%E;>!|M;!#4R;!#PV6!|x9f0!|w>!$@K&;s!#f,%;`!%i/+;pO3O3S<0!sB-DO3S<1!$@g1;yQ6RQ;sQ;_Q;uQ;w!$@g%;!%1C&!x?$<2!s4'wO2S<3O9O4Q;s!$@}/!yP+;S!yP&!$A&0!sF+!#;w7T!#Ai%!&Fm,S<4O3O2S<5O2S<6!s{/!$3$~!$3$+C!#d&2<7!#OO~!#OO@D!t[48!#OR%Y!#OR5_!#OR~!#ORRcp+01bp+01ap+01`p!$AS9Y!#OR+V!y63U!y6&!&LT,S<9!y6%:!#O|6<;!#IEETQ4!#H@%<<Q7!#Ca?<9!#D=0!#GF'[O2S<=!~S>p!$>3%<>O2S<?!~N%!#<m%S<@!$2M-!sk29!$YQ%<A!sv3WO2O2S<B!#v6$!$Tc4!#3z1!#G34C!%8#%<!{K%S<D!#4D65UQ:tO4O4S<E!$ZFD}!t|&F!v;,\O2S<G!tf9!#J[$c!#J[0!s`+ZO2S<H!s`&50Q6iQ;O!tY%I!uU3!#Jk'!t=$J!#`k+<K!ty:!#Jn3VQ!#JnA<D!sx%L!w'<<J!#`{1<MO4Q!$_I:!s|&:!t<-|Q:HO4S<N!u]%OO4S<Pp!&m#$!%l/%;vQ!#;~3<Qp+01A!#8w%^!$6F-i2Q2K!%Oj$Q!$Bu'!#7/@!$~l&!&WF/!ts$!#>M%<R!$C/~!$C/5B!#5P3S!#7,~!#7,:<7!#6n%X!#6n5^!#6n~!#6nR!#6i1!{F$!$CF6X!#6n+UQ<5O!$BrV9Q!~V,TQ!%wR:!#6A%4!#6A0!~=+!sZ7p!$@g%<!s'$V!t1&W!#K~+!#5L3!sk'!#Z@%S<XQ<?!#X_$<Y!}>B!#5z7B!#V/-<Z!#3$7!}j%O!#YQ;<AQ!#8k+!#5V6b!#5V/S<[Q!#Yc'50!#7#-\!#5L;[O2S<]!#5L,^!v79!#5L4U!uJ6S<_!#4Q0!'[u$!vU;<]!#5L2`!#]J4!s]+<6!vX+!#[`&O4O4p+01AQ;vp!'%#$Up+01]!#4w-Q!$CS'Q!#4t%<R!$CS1!#o#2p!#o#&!&=l$<aO2S<bO!#o#/5f!#nt'<c!#nt5<!'i'$<c!#nt%5fO!#nt0!sG&!#nt$!s3$!#nt6<a!#H\$d!#nq+!s9$!$+{&<dQ5f!$+{/<;Q!#8I&;xp!#8,6!#[5A2!&:}3S<e!#Q5%<e!v0%f!#ZW0!&:^&6:!#go6!ve%Q<aO4S<g!$tBA!#B+75!&Vt&S<hO4Q<=Q!#A3&<EO4S<iQ2UQ!#;<$jp!&`#-!&{04EQ4?!uL'!#S~+2S<l!vJ8!#PT1<fO2S<m!#PT2xO2Q<m!%n`2<fO!%n`?!v&$O4O2S<n!#PN-!s^$<nO3d!#h4S:HQ4|!vH&oQ90Q5bO4Q<!s]2kQ<B!|Y%!#Dz'p!$RZ4!#Bk&!#6S+X!#3&$q!#5p%r!#ET3!#5pED!#5p/s!#5p6!#C6,t!#DiD!#HT&u!tJ%!~^$O2S<v!tc9!#69$d!#Di0!#6f'50Q6\Q<X!tL%w!#66;!t0$x!#66,y!tl:!#663W!#D\C!$~S$<z!vs<<x!#662{!#I@D!#C10V!#C1%D!#C10S<|!tc,!#97%S<}!#6h+CQ<!'3-&!|6$_!#`S5<dQ5f!#hH,<;Q!}L'!|s:Q!$49J!#_Q7d!~'%~!#4d3=!$K`4=1!#4w%=1O2O3S=2!#uu3PO1S=3!#^i+=!$Jr&!#hX%!$K5,!tB$!sm$4!#u}$=5!#54/!#4F$!s2&IQ!#JqO!$/V$=!#;;'<LQ!#J3&!#I\$O4S=7!#5C8EQ!#51+S=8O2S=9!#54F=!tA$:!#541<lO2Q=:!#542=2!#54@!v&$O4O2S=;!#54-!s^$=;!#54P!#4{$!#8K$GQ<pO4S=<Q9VQ<tO4S==!w--wQ!}C25bQ<zQ!|2'!{41!v6%!{4?!#=%$<>Q;3O3S=>Q=6Q!#h\$=>!~w2Q<>O2!%uq&=6Q5nQ<>!$,;&!$Ut%!xH&6!|+/!x5'!wk:!|+4!#h014!s%N!'6~$S=?!|$3!|2/@!s95A!|E'A!{V%BQ!&,J7!sa$!|:&!&,B$=?O1S=CQ!&,B$=C!se%DO2S=E!|:&!uu'7R!zb:S=F!ze1BO2S=G!ze2=9O2Q=G!ze4B!zeBE!ze+H!ze0BO1Q=H!&+U;!z2A!~:>W!y8&!#7c&=I!z]<!%k_$!z\=!&,<&=9!&,<+=DO!&,<$Q7VQ=8!&,7%=DQ!&,+$Q!&,#$<;Q=FQ5B!#^V%B!#T8}<8!#d$~!#d$@E!#?M$=!&9w-=K!#T;%Z!#T;5`!#T;~!#T;Rdp!#d04!$Jx6Z!#T;+WQ<|!#T;3!#6W2!#68$!zy&!#CKGf0!vg&L!#O\6=M!#C9+!#C6-!{}5=!#_f0=L!#;'$N!#7D9!~p%!{f77i2R1z!x$$Rg03;RS=OfCf<O!'MG$!&%I/<7O2Q1oQ<7!&%I%Q!%sv$8qQ1_Q<7!#[j'7EO1S=PO2Q2!'AH%!sq48!sq&8!sq88!sq%!si+!|d~!{+$!|d~!|d?F!#_<2=Q!|a&[!|a6a!|a~!|aTe!|f6!$>N6[!|a,X!#Gb2W!#Gb%E!#Gb1=R!}0D!s+5:tQ5U!|U&S!{h$hO4Q!#L'+!}I'<!&Iz%=T!#]]-!%/n0!#Lq&!#No+Y!}[%vO4S=U!$zz@Q=K!#Iq+!#Lr'!#N=D!#P|%=VQ!#N='^O2S=W!t49!#N=$e!#N=1!vD'50Q6gQ<A!#F\$XQ!#N=:!t0$Y!#N=+=Z!tl:!#<l3X!#<l0!ux1J!s>%!sd9Q=Y!#N51=[!#q75!vs2RO!#R54!#57&D!#57%C!#57%!+ma3!#4&/=Q!#4&$=Q!#4&6!}P%G!}P4\!#4A2!&D-$hp+01gp+01fp!{}:!#g+1!|/4!{v+Z!{v&!&bj,O3S=]!s5'!|Y,!+i>&=]O2S=!x3$_!&c0$=`!u8&H!#9_%a!u;/bQ4T!si,SO2S=!tv$!$I#3!w;&aO2Q;1p!&FR?!sR'^!'Ry%p+!'dG8Fp+01kp+01jp+01if!s7$!%U++Ef1!%bQ+h!%bQ6h!%bQ/=d!%bQ;h!sW-!%bQ-hO!%bQ:!tO$O4S=eQ=d!%bW%i!%bW1i!tE%f!%bZ%\!&E6$=g!%b]+\!%b]4^!&EF6=hQ83!%`o9BQ=_O2Q!&=E4[!&=E&!&=H'=iO1S=jO2S=k!&=M,=lQ=k!&=M-=c!&4w$=mQ=c!&=MI8;Q=lQ=!&;K92BQ!&<xF8?Q=kQ=c!&<8_!&;_$[!uy%!&;_'[O2Q=jQ1S!&:BQ=iQ1!&qs&!{g%nO<OBS=o!&;>/EOB!u1&=oO<Q!y,3=fQ=gQ=h!&:RGQ!&:CIQ8H!s+$I!s+$K!&9y&!ts$pO3S=qQ8MO3Q8NQ=q!%h9A!ug$!&9t6!st$r!&9o$=r!&9o0b!&9o`[!&9U+=]!$$i%=sQ8RO2Q=s!&9U+=`Q=_O3eObi2S2_H!tz$Si2T2SZ!s2$T!&AY$n20!#|S$1012!#|\%i2U1a!tO$UQ<Cg03=6S=tfC!#3@+c!#3@6c!#3@0u!#3@;c!sW-!#3@-c!#3@?@O4Q=u!y6&d!#3=1dO!%nn+W!%nn1W!#374Y!%nnI!y}?g01mDS=v!z&9u!s=9!%oGD8K!z4&S=w!sVBKg01dfS=x!{+'t!&Nk,S=yQ2TQ4WO1Q=yO8!{'AS=!sy$1u!#=]&pf!x3${Q1rf1!t$%!&S/-JS=|f0fJfCO2!{5N2O6!&@|$OB!s8$!&@w$Q!&549Q!s+$N!sV/!s-3!sf$!&5t;!sf,!sT%i2V3RD!sC%Vi2W3BR!s3%W!&,0mK!&,078bO2S=}!&+|&!&}q~!&}q~!&}q=8!+eF$=~O!&+|8=}O3S>!$i3$>0!&+|0FQ6l!t:1!%nV1OQ6!~:$!%n^1!&`#&nQ6]fy!%n=+!tS%!#G1$!tY$8!#z]$6hQ2OQ6oQ2R!&`Y&OOftQ4C!&x%8!&8@N!&,'~!&,'P!&FJ;Lp!#Dj&!#E;+!&;X-!x<+!&&n,!s-$1!&8B%!&,//!sj$I!&%s/!&&`,!s-$2!&8L%!&,3:!&&K,!s-$3!&8V&!&,7-K!z&3!-+3&8!s-&4!&8`%!&,;'RO!&,;6!%vy,!uS%!&8j%!&8l'!&,:':!u='f5O3S>1Q!&,<-L!sC&:Q>1O3S>2!&,7+:O1!sk,7f6!s^+f;!u_'f6O3S>3!sx0M!sC&;Q>3O3f3O5!sw'7O1Q!&-''Wp!%KR$!w6-N!s`&<!v0'f7!w6'S>4!#<1'9rQ8fQ9cO1S>5f5Q5AQ1@Q!&,s$>4Q!&,a2\!#=t6\!#=t/>6!#=t;\!sW-!#=t-\!#=t;fxO4Q>6!#=q%]!#=q1]!#=q,P!#=q1P!#=q4R!#=q6!&'p=>5!&'p&8n!%G1->5!%Kj,9tO3!wO,X!tY&!wO-!%b],!yz%f8!wO,7Q1SQ1^Q1>f9O2S>8Q8f!{B&P!#U7$1S>9f6!w^17Q8i!,xl$!wc0]!wc7]!wc1:!wc<]!sW-!wc/]!wc=yO4Q>:!wc&^!wc2^!wc-Q!wc2Q!wc5S!&2F~!&2F/=p!&2FB7k!&29<!yD=9!yD7XQ>9!&1y9>8Q!&1q'!#P}+!#Pr'K!#IB$!y-%;O1S><O1S>=O1S>>O1S>?Q1_Q2LQ!sC%!+/l$!-2A'>AO2S>B!#Q='!#YP$1_Q>!+0=,S>C!s3/!$L,,S>EQ!sd$!#QbI>?Q>E!#OqQ>>!sZ-!s]+K!s]+Q8O!sS%S>Fg01l`S>GQ>=Q>D!s[<>FQ>GQ><Q>C!sJC;Q>@!{N&>@O2O<!s$%Q>BQ>!&g_&>BO2O<!|o,^!|o7^!|o1H!|o<^!sW-!|o/^!|o=zO4Q>H!|o&_!|o2_!|o%`!y>&;O2S>I!sJ-Q>I!}9-S!}92S!}95U!#Lie!}7BI!s+-L!&fk$>J!s-$Q8N!#T%2!{&%KO3S>L!#SvQ!#b#%!%`,->!&#;,!#T;$!t-%N!#T3+!#SG'fAO2O1!#T=Bi2X5cstr!#32$X!~r/!#TL+!&fp'!#8^&P!#8V%>!#>k&f9!#8^$S>OO2O1!}-$!#TZ&!#@6$>O!u%$!s4%f9O2!u1$O3S>PeQ>P!z_,_!z_7_!z_1Q!z_<_!sW-!z_/_!z_={O4Q>Q!z_&`!z_2`!z_1<O2S>R!z_0R!z_-T!z_2T!z_5V!z_g!#TE9=w!#Rr+w!#RrB!t1$qQ={!#RV-!yV/BO2O1f5!#R`G!yO0!uf'!xX$:O2O2S>SeQ>S!&Cd~!&Cd/Q8qfA!#kE2>TQ9IO2f<!$V#~!$V#-SQ9!&L&$!#w/5]!#S$~!#S$R!#mt6!$Uz2!u?$!#S$+T!$[v=!#DY$f<!~o%UO3O2S>VO!#S>%!wF$2f<OMO6S>W!#S%%Q!#s_5ZO2S>!%{h&S>Y!t[1!#Tq1ZQ<Up!'56:p!#m\0!#t3/!,sX/S>ZQ;!sd$!,sW,>VO2S>[!#Sx/>U!sU%\!#vI/a!z#%]!&C4/>!%|j&S>^Q2Rp!&E$5O!u>$@Q4Cf~!#TW%!,sv'!&CCM9a!$gQ&!&o@5>\!#x2+!%1>+!sJ';M!$DV'!#zn&!$Xw0;OQ<V!$h5$!$O9+x!$Tm-!$XG9X!$Z~,!tZ+]!tZ,!%#s'50!$Y=+!sN'YO!%2$?>Z!#wv,!sB3^!t2,!$w3:>[!#yq'!$vv+O4S>!y0$@Q59!wV5!&BBX!$^SC!|D%!s-'>f=!|L%`!yO%a!#}6,!vl'<W!ul$!$^C1!$]y/x!$]/-S>b!wi3!$\T/b!$\T+Q!$\%1<_Q6\Q!$Zp?!uB4!|j%>`O!&?40!yF'S>cO!$[8'59p!$[89!&?::>WQ!wk?!&?=/!sO'!&=;->\!&,E$>d!&?@7>e!xg8!&?@@!v~/<\Q<^Q!uZ-!#p,$!uY=<!tm4!&?&:>eQ6RQ>d!&?&?>dQ!&?&4>a!&?&M!&d4&@f?!#\k&!&?$~!&?$0=KQ>TO2!%<Z%!#=B~!#=B$=QQ<Sp!$5K~!$5K~!$5K]!#=J$f@!#3t$!,C}$>g!#=B'@O2!wL$!$lrA!$5D$!~p>>f!#4v$!'e6,!$5m'=TQ7<!$5\3!$59/x!$4s8=XQ!$33O!#=~+!#4=&90Q!$2WE>gO!$2W>6!w_$!$2W6!&:hJ!&nd&?f>!|z0S>i!$vc%D!#Mc&pQ5gO3S>jdS>kQ>j!$In$Q5g!sD$!t4$4Y!$Qy%!t75!&n;&BfA!t7%S>l!w`%mf0O2S>n!t>$!{d$Rf1Q1pf0!$hm$!s~/!x5$1pO2S>o!tn&V!xT$m!tS/f0!sJ&p!sz/0Q1NQ>l!-dK%6!tJ$qO2S>rg01nEQ>lO1S>s!tC/>!$#R$S>t!t;%1!#X[$X!t8,1!u3%u!sF&MQ!#kc&S>v!$/V%>wQ8:!sX,2f1O2S>x!sX$S>y!#NG%>y!sd&3f2O3S>z!s>%g01on!t4%f1!$#:'00!&-j$!&3G&!'A}&>!#zM$BQ>w!xn$:!s+$IS>|!ut%!wW/!#mi&DfC!#kr&O!$U\P!s%~!s%$22O1!s$~1O1S>}O2S>~!'Lg%S?!#_}%Q!s9$O3S?1!%#L~!%#L0I!#PE2?2Q=KO2!$ib%!$He~!$He-J!tU43Q=Qp+01_!#:@5e!#:@~!#:@Rip!$?z4!$?p7!#:@+\!#:@2!$?x%f!#v@&EfDO3S?4O3S?!+ef$?6!#:C'DO2!wf$!%$7G<FQ7<!#8K%U!#:Q>?5O2S?7O!$FY,!sK$!u;$O2S?8!#9%=!uK$O2S?9!#9`'V!#;%&!#N;2!se'6\!sP$S?:!sp3]O2S?;O2S?<!#N@$!%[8+xQ95Q=VO!$IUF6g!t/&=!u@,bO2S?>!u~9!#R2$iO1!uz8`O2S??!s`&50!#<1,k!$Lt'?@!sZ,!#Ro+!#U7'!tK$A!%ZRS!-%?/S?!&dH'!&GA:1_Q?A!%Y~3!%tz4!sZ/?6!#>c/<u!#>1-HQ6Ep!'>B$Up+01!-%T-!#;R&?7!#;R%1BQ1Nf0Q>}!#;{$!#;O,!,|m&?4!~I1Cg020NS?D!{i%?4!$~b'BQ1NQ?C!ss,!t<&!|M&VO2!tD/Q8O!tE>fEO2S?!+\F,S?FQ!tB%FfE!tA11_Q?!+mt,!tN5N!#qT&!t$$FO2S?G!#hz-!t2,H!sc&!tu&!#>d$!tl,?Hg0224Q!sN$!#g<+k!#g<6k!#g</?I!#g<;k!sW-!#g<-kO!#g<:!xU$O4Q?I!#g?%l!#g?1l!sa$7b!un0H!ua/!ti/J!uk&!sg$?!'gE+!s<-!va+2K!sj7!sQ$!#g]2b!}?$!$I{$?K!#hF+`!#hF4b!$I{6?L!#hI9BQ1UQ7rg022WS?Mg023CS?NQ1Bg023lS?O!s1%4U!sR$b!u_+Pg0256S?QQ1BQ=iO2O3S?RQ!sa$Q!s<%!x7+S?S!s9'LO2S?TO3O3g025_S?UO2!#iw&!#<b$!'Yp$26KS?!|n%!s+$!'Y|$!~e$Wf2!#|8&O4f!#|D'O4!#jTNv!$?~U!#jh$6O2S?XQ8NQ!#rG+!s}_?XQ=xg026iS?Y!vk$pQ13Q1|O1O3S?Z!t23!$B1\>J!sr'!sS@>JQ!$B%'!zJ$!$B%&O8O8!#n'Bi2Y4__x!#X9$Y!yy'q!#Hy&Q1_f1!#tz$?[O3Q1rf3!,5}/p!|&%f3!|m9\O2Q1rQ?\!|46!#oE-!s+$Yf0!#?U2e!#?M%SQ2`!#M-%?]Q2dfCfDfIO5!#oh@i2Z!'j8%!#vk$Z!#os-!#6F,?H!#61$!#5''l!#5'6l!#5'0^!#5';l!sW-!#5'-l!#5'?IO4Q?^!#5'%m!#5'1!-0d$?KQ!~w7p-0!tT$!#tE1!}?%!||&f!s658GO4O4S?_!}>C!#|dL!}$%zO2S?`!#|g$!#|l'M!}2g!{~%?`!$K1&?a!su'g027L!s`7f3O6O8S?b!{pE[4__p!$Ak$[!vr'!#L]$M!y6%={f3!#7G&c!z}4[!&]Y$2df7fCO4!zYA!zH/!s+$=!s+/!#x%%!s4%M!sF4M!tr$!&^4&>i!%A_$!#Vt:>n!sF$!#V98>o!sc%!#U~4>p!s]/0Q>rQ!#UT,>t!s^%1!#UI0>u!'fr%280S?dQ>vO1!vP'eQ?dQ8:O!#Yj&>x!sR$S?f!#;|%?fQ?dQ>z!sY'g028I!#U3C!'s&&?!ui%BQ?e!wU$<!s+$0S?hQ?0Q?dQ?1O1!%D|+?9Q!&`~Bef!&`~-!&^F9!#Es%!%<$'JO2O1S?iO2S?j!%ES'?k!&`45\!&]%&!sD%!&`47IO2S?l!&`4$?mO2!&`1+9uQ!t/+!&_a,?lO1S?n!uN,5a!sN,!&_a0?nO2S?o!&_a=?m!&_a$Q9x!t#$!&_\-dQ?!#>q+4f<!&_\4?9!&_\2\!&_\0?!%sI%?pQ9{Q?!%rm'!&_I&Q!&_D'dQ?p!#68'9}O5S?qQ?o!&_8+!s5$!&_8/!#W6|?3Q=QO2fE!#Vw~!#Vw3K!#Vw3rQ=\!#E'$!#Vw4f!#Vw~!#VwR!$lB$p!#V|/!$on7!#Vw+]!#>H2\!#>H%JQ1VO3S?!'Dj$?tO2Q?E!wS$!&NF+!s+;<uQ90!#PI$!&[?:!#O^%s!#QI0!#T7+!sZ'?<!#R9+!#V<$!%X;1!#Tz&!#V'+^!#Rt$u!#V$$!#Vk+xQ9<Q!#T?$O4S?v!#V'A!#Xs%S?w!#UI+cO2S?x!uH9!#?#$!%y@$!uG,!#Xr&50!#l<,kQ6i!t'&y!t[%z!#Uy;!tA${!$xk+?|!t}9!#U|4]!{&,!ta+S?}!#[<<_Q?{!$xc1?~!#Yc/!s]7?t!#V#,!#Z%$S@0!#V&+IQ6Hp!'jo$Up!#`9$!#zA%:3Q!&hc1!w[/?zQ!ub2?}Q?jQ!ta'!t21::!t28O7S@1Q:=Q:>Q:@Q!&fy3e!#5x&;!&fy3?i!w~$?Q!&fi0Q!&fdN=VQ9!+{L%!&Mc:!#j&-!$W$&GfFO3O3S@2!|,2!&M91kQ?!+|0%9!$-4'!%pP1?w!|,3!+s^$@3!|,%!|\,xQ9VQ!zN%O4S@!#_2B!~?&S@5!|,,dO2S@6!u^9!#Vn,!~N650Q9NQ?:!tJ%7!{t<!t0$8!{t,@9!tl9!{t5^!{t7@:!#4O<_Q@8!{t2@;!$2Y7!x=:!}:%@2O3O2S@<!|4-!#45$S@=!w3%!&fN$JQ:!$^p%!&f`&f!&f`3@1O2S@>f0Q:SQ@>!&f[+Q:TQ?iQ!&f5JKO2O1S@?!&ea+@@!&f5@?i!sR-AO2!&Q{%?iQ:[O3S@BQ:]Q?i!&eu3@BQ@A!&eu~!&eu,?rQ=\O2fF!#>n~!#>n3L!#>n2@CQ=!#<Z$!#>n5g!#>n~!#>nR!%+7,p!#>s&!%/c7!#>n+^Q@<O2Q?G!w-$!#>I+!#36-@7Q!}N2@!#l@&!z1$!|U'!{f'!{d&:!{d'!{b$!#8t+bQ!&cV1!t:K@!t:=f!t:8O7Q:iQ:jQ!&a^U?@Q9!#@:%!&Hs:!#89-!$gL&HfG!#89$D!#89/S@EQ@!#BE1kQ@!&$U%@FQ:I!#8?'!th1!#76&!#8?+!$;H$@G!%;@$@H!#8q,x!#6t-IO4S@J!#8EB!+^\%@K!#8E+eO2S@!%}e9!#Z0,!#:f550Q9UQ?!wb$S@M!#8E;!t0$N!#8E,O!tl9!#8E4_!#8E7P!&ab>@N!#8E2Q!%vbB!#8E2^Q@D!#8E$RO2S@!&K?+!#<P$S@T!zL,K!zL&J!zL&g!$=S6kQ:ZQ@?!&ah$@@f0O5Q;5Q!&_:~!&_:%@CQ=bO2fG!#6S~!#6S3M!#6S3UQ?2p+01b!#6S5h!#6S~!#6SRlp!#6X4!%?=7!#6S+_Q@RO!#}c&GO2!w5$MO6S@!#JQ&!}N/@MQ!{f2@P!zK0!#>-4L!%m}-@WO2S@XO2Q!{?'!zM%S@Y!zPBQ;=Q!&]R=!#4b-@F!&LG,@ZQ<GQ@I!#}7$@YO4S@[!t8%;C!t88O7Q;EQ;FQ!&[bU?yQ9!&$u$!$MO5!#704MQ1WO3S@\!#7#1]Q@!'+u1kQ@G!~p&^!&[],!%Ke1!#5p&!#7#+a!s~%vO4S@_!#7V,x!#5S+!$$IC!#9R%S@`!#6v+fO2S@!#4v9!#iE,!#6v+!wd+50Q:IQ?wO!$$'>!t,$!'FLT`!#6p5!z]BM!z]0c!t</!#7D4!'Fu4!&>3?!#7A2_Q@\!$>_$S@!'H5+!#;L&O4S@e!{l%L!zZ&K!zZ&h!#7>5!&[]2@VQ!{?BQ;YQ!&YX7!|2%!s2&H!uJC_Q@!%v9/S@f!uB6!||,g!tc&`!||<bQ;cQ!&WhI!|&/@^!~G/h!{t,!{Q/5b!{Q3!w+-`!w+C!%n3$@X!#cK$@iQ@f!%n3%@!-Y&2Q@X!#9,-O2Q@fQ5nQ@X!&Wi-!vZ06!x+0!vGAQ;mQ!&T`'!sR'!&Od%!&=c&@!&N4&S@j!&>e7@k!wK<{Q;|Q!&RD@!w%;!y><c!}F7!wT;!$Sk$!wS=!$Sk&@jQ<0Q!&Q{3@kQ6RQ@j!&Q{5<2Q!&Qe%@jQ!&Qe7@d!&QeUa!#7l%OQ2C!$Ip'!&QW~!&QW7P!#@=1Q@CO2!#Sl$!#Ai~!#Ai/Q!#Ai3lQ@!#LN$!#Ai5l!#Ai~!#AiQ2!z3$op+01np+01mp!#iB9f!#Ai+c!xw3b!xw&!$vX&LfK!#Mo$!'';$@n!#B?'KO2!wc$!$@|G?wQ:I!#?3%!&/j9!tW%@!'1c0!#=<+hO2S@o!}\>!uE$!}Q,!%cW+!$>['!sb29N!#>J%p!sm3!-gz$4!+'v/_O2S@q!#3+A!#=&4P!#=&/r!#3K6;PQ@K!#@LH!$@]%@s!tf,iO2S@t!t`92L!y,$O!$Ao8gO2S@!$ik,<HQ@`!#@Y?!t:$v!#@YSc!#@YB@rO!#@:?v!#@:3!%g0+!sZ7@nO2S@!,mW&Q:uQ@5!w#%!#7F$OQ!&Pr$N!#7G%k!$An-i2\2K!+Jp$\!&PrI`!|;&NQ1m!#6<1S@!$U1$Q=nQ!$@T%S!y:&;1O2S@yO3S@zdS@{Q@z!$%E%@yQ!$$f';r!$Y>=!v|&!tK$QQ2Y!$3:%@|O2O2S@}f0!#c$$~!$YD1S!$&1,!t//!vR$!%;1%A0!$YI-@}!ta2!%Y7%O1SA1!$YN0@|g02YP!s-%[;Q@|!$3p'21!$3p521!$3p/A2!$3p:21!sW-!$3p,21O!$3p>NO4QA2!$3p$22!$3p02!}T%!$@O$e!%%l1e!$@L4g!%%l7f!$\1&Q!,%S'!s4$!,%S$>q!sV'SA!$0^%!,$k%!,%;$62!,%;+!vc$?!,%2/!se,!zR$?!$5g4f4Q7pO1QA!$-^'UQ7rQ?M!$@}2=iO1SA4O2!s?'RQ!$@{$Q!$@v8!$6RA2Q?!,fy$!$6OA!$4e+!$5\XK!%4>+?`Q>KO3SA5!$6^gKQ=xQ!$@RK!%[0D!su$!$A\';O3!$@'O!s+$!$?{&={!#36$f1Q1_f!%3l&Q1rf!-Nw0pf3!z$$f3!y@$!$?ZE2~!#3I2!$1:$Bf[Q2z!#3I$fKfLfQ!$?W/!$?4$!$8&:Zi2]!$?c%!uV%]!s+$!%\@+2SA6!#3z1@|!#3I'7Q6uO3g02\ZSA8!#4H0!tz1d!tz&RQ2]!$c0&SO2SA9O1SA:!$eP'!$f1$?]!sD&;!$8+%!}4$!sE%A9!$77$A<!t>,A;O1SA=!#5#%!$7<%]5QA9O1f0O4QA<Q?gQ?h!$CB4f!tg&!&rX&PfO!tn$3O2SA>Q1Sf1O3SA?Q?d!#8X%!s<$O3SA@!$7P-!#?l'hO2SAAQ!'E;,!$7]621!$7]VR!w=%BO2SAC!$7]'AD!$7]5h!'Ea&!sD%!$7]7QO2SAE!$7]$AF!$7]1!t/+!$7],AEO1SAG!uN,5a!sN,!$7]0AGO2SAH!$7]=AF!$7]+AE!$7]/20!uB2!&A?%!$7o+G!$7o4AAO2!'HN+!uz-!$7o&AA!&BW$AIQ9{QAA!'HB+Q!$7o020QAI!$7o0AJQAH!$7o+!s5$!$7o~!$7o,!#LO$V!#Eb$A!$U4,SAL!sC&R!#Ll2AMO2fQ!#N@~!#N@3W!tR4N!s@&S!s@4Op+01l!#NW422!#NW~!#NWR6p+025p+024p+023p!#Nk9l!#NW+i!#3e2h!#3]%VQ2kO3SAP!#3_$Q!#NN'QO2!wq$MO6SAR!#Je<!s+$@sQ<v!#Jk$ASQ!$6J:!tQ%APO!#NQ8nO2SAT!#HW=p!#JR%AUO2SAV!#NW/SAWO4Q!#eN+!sk1<=!tk&X!sv3j!#9B$Y!#N]$!#h&4!#NPCV!#NP-A!&i|7!#ON+kQ:!$29$SA[O4O4SA\O4SA]!#NgA<!#iW%A^!vL,oO2SA_!tw9!#Eb$6!#Ng9mO2SA!,ZC'0!#R/,kQ;!+?2$SA!'\X$Ab!#N{;!tN$c!#xK+Ad!u29!#N~4i!vB6SAe!sP0A!&jt@Ac!#x[1Af!#jg-!s]8AQO2SA!-:x&!#OY,k!#VJ&SAhO4SAi!#O@+U!&k;%T!#O@$21!#bQ'5!+#;W!&Z_5Aj!s95k!&Q@%AkO2O3SAlQ:4Q!'~|-!'Cq-A!':E%SAmQ!&ZB$5SAn!#iB/!yw/AbQ!wq2AeQACQ!v`'!uu%SAoO4SApp!&3y,1!'CL0;tO1SAq!u-+2SAr!vJ8O7SAsQ!&R;-AlO2SAtO!&h01vO2QAt!&R;2Al!&R;@!ub$O4O2SA!,Jc%!&R;$!s^$AuO3d!$>_321!#<h&UQ;3!$>_0A!#Ao$!$>_<Am!$>_CAh!yu$!yi$vQ!$<&:!#uE-WQ2nO3SAw!#5r0!~?,!sg'AY!#5M1xO4Q@!$CQ0!#3,&!#5<+k!}Y%y!#5<%!#5|1!#5<E!,@7&Az!#5?%{!#5?6??Q!#3?&|!#\lC!#9#'}!#4I'20O2SA~!tf9!#5'$7!#5'/SB0Q!#9%'50!$Hg+4kQ<H!t-%B1!sP%2!#4y:!tD$B3!#4y+B4!u$9!#4y4j!#4y6B!$1b/QA{!#4y?B3!#4y1B6!#:#D!#=b0iQAwO3O2SB!$}m+Q@qQA[O4SB8O!$?u,V!'@?&vQ5D!-C\$U!$@$&22!$@$3AsO2SB9!$@$$B9O1O;!#E,%ARQ!~|'!~U:Q5!'`=F!#5|44Q!&a35E!s%1|!#601B:!s3/!'a$4B<!s95=!#6c%B=O2O3SB>!&x=81OQ!sd$!'JB,!'J],B!'aN,!+@c$B:O1SB?!&|L%B?!t'%@O4SBA!%QdA!#Aq>_QAQQ1b!ut$5!u7%B!zk%!+cY,ATQ!#A=&A\O4SBDQ2UQAoO4SBE!#7q8EQ!#7i/BF!#7i9!#7f/B>O2SB!&b{2ArO2QB!&b{3B>!#7f@!v5$O4O2SB!&b{/!s^$BH!&jbP!#6m$5b!#6:$!#5s&!#4<0B2Q!~@2!}h+!#5F'!#VF$BIO2SBJQ!}I'!|Z'!|X%!vJ%U!vJ&2!#{i;Ag!'$y+B!%E$$BKQBC!#{t%BK!#4A1QAgO2Q!xM%QBCQ5n!si$N!sc$Q5iQAQ!sD%!#{j+ARQ!xO'!x0:!&t,`!s2%z!|K,L!|^5M!s95N!|q'N!{l%O!|q0!&t/-!sd$!&t/8!t:$!|q,>A!|i&!%jF%BPO4SBQ!|i0!{^%!y$&!#@~3!|o:!#6H$!s|$2SB!-]|&!#AQ4!#DH&!#AK54Q7PO1SBS!u{+2SBT!|`HOO2SBU!|`2BFO2QBU!|`4O!|`BQ!|`+V!|`0OO1QBV!|`W!vR:QB7!zI$SBW!#@E1!}1/SBX!}4?5bQ!|r=T!|rJU!|r-P!|r%YQBR!|r'!09%2QAU!%py&2QBR!|r$U!|r$P!&tu'!x{&6!'}]':TQAB!$T<B!#3:$Z!#A]$B[O2SB\!$T3@AB!$T3+B]!$T3'AB!$T3$B^Q:]QAB!$T33B^QB]!$T3~!$T3,ANQAO!13S$!#ZY~!#ZY1X!#Z?2B!&[K&T!s@4!$~7%!#ZY43!#ZY~!#ZYR7p!#Z^41p!#Z^5!#ZY+jQB7O2Q2r!wE$MO6SB!#I6&!|fA!#5>=j!{a&!#EJ'!}9U!$Tp5!t]AB!#VJ&B\O2!t:0SBc!#Hq$d!t@%!#@24!#6P0e!~r:Q!+9-1BT!+9-&!$UTYA[Q@!-Co%@!'QO<!#H\1j!#O9%X!#l/&fS!#l#'Bf!#6,%g!#6,/~!wx3Ay!#OL/O4SBhQ!$-,1!#MN&!tW%p+01!%WY$Bi!$Ek$Bj!#O~2!#OOFX!#]e,!#OI78Q!#Mg$O4SBk!#OIA!#Rc&Bl!tG%!{T$O2SBm!t`9!#OI$8!#OI1n!#Re+50Q?>QAXO!$,,=!t0%o!#O5,p!tl9!{}5k!{}3q!$VP>Bo!#Nx2r!#ScCBfO!#S42SBs!|},WQ!{D%V!{D&3!#;88:ZQBI!$V5$B\!$F$,BaQ!|S'!|4:!#D6D;VO1SBt!#CT4u!#CT&u!#BW$v!#CT/5H!#C9,t!#C9%!'yt&Bw!#3/;!s8&!#Tv,!w6<[!zO/SBx!zR4QB4QB!%mr'V!&n9%!#305SBy!#B]0vO2SB!'o_2BeO2QBz!#B]3v!#B]Aw!#B]'{!#B]/vO1QB{!#B]>!|`5!{d0b!{d-!{<2Bq!vM0!~75T!#hv-B!'@Q$!zo'BsO4SB}!zC,!vW%!zCB5FQB\!$I4$B~QBx!#BJ&~!}J2!#8?$!x%-QBxQ5nQB\!$I4-!xL06O5!'1;%BaQBy!'1;%WQ1!'1;~B_QB`O2!#Ob$!#@r~!#@r/Y!#@X2C!s@'U!wr%C!$4<-C2p+01n!#@u1SC3p+024!#@x~!#@xR8p!#@}42p!#@}5!#@x+kQBf!#t-'SO2SC4!wU$MSC5!#=C2!#;V-!#;0-=M!#:A-!|\?!#3m;|!#;>7!}//!|9I7!$9y$!z{&S!z{5!w|'!uTM!u&8B_!#=57!ur?=M!#3P?=N!~y0!ucO!$<I'7!$<I67!$<I/C!&Ue;27!sW-!$<I-7O!$<I>TO4SC7QC!&Uk%28!$<L18!tE%8!$<O%k!%Ux$C9!$<R+k!$<R4m!%Ux6C:!%Ux@!$;4,O!s+$PQ?SO3Q?T!$:|B?W!%TS-SC;!%J>`!%J2$4!w9+<!%T98!$;8KC<!%RJ%BBO2!$9G+!$9AN!$9>&>NO!%tC&!$9K%!sz%!$8t7!#H3020!#H'%^Q3!#H&%!#3=%YO2fOO3!$8w,!&TQB!$5S$2rQBW!$E5'C4Q!#9a~QC0QC2O2!#='%!#9a~!#9a-Z!#9a3=QALp+01o!#S>55!#9D~!#9DR!t`$!#9I13p!#9I5!#9D+l!#NW2k!yJ&YQ2s!#NN%C>!yO+TO!wW%!':-EAaQ?!+#N%!$ko9f0!#L0,Q!#L]+!sQ'Bi!#OF1Q!$S:+!#7'$l!#OC2mO2O2SC!'q$$Q!$Vy?QC0!#:W5!#w7C!#RI%SC@!#Nl+!tB$A!t49!#6R$9!#Nl/!#R&5!tg0!#<@-xQA^O!#O/>!tK$B!$U6Sl!#O+0!tO11!sp/!#>:3CB!$U13!#<j@C>!#<j7!#;v$X!#;v%W!#;v%4!#;v5=OfXfMO!'Gn5B_!#<$$B_!':j6B_!~'%!'HY?C0!si%C!/x%$O2SCC!sl0C0!sl2SCD!#5M~=QAL!1]#$!#5M~!#5M1[!#Gn%!%r1-CFQANp+020!#5P56!#5P~!#5PR:!#5U54!#5U6!#5P+m!#5P2!1&M'Q2v!#5P&G!#5P'UO2SCH!w]$!#5SEB1Q?!+YZ%@!%F;9CH!|O/C!,`%1kQC?!#5T2!#3v&1j!~E2!#4:&!#5^+!0@Q$!#5[$t!}Q@=!#3r5!#5[C!#8#%SCI!#5[+3!#38:!#5X$:!#5X0!#8<4!sY/A!,N|,@6QA}!#5X?!wp$J!#5XSm!#5X=AK!#5X@J!#5X4!#9b@G!w,-!#9b+!#5X$Y!#5X%X!#5X%5!#5X-f!'I42CF!#4]%F!'I4<\!#@R3K!#4q1Q=OfYfQ!#5f$CCQCD!#5q7=!t:&=!t:7C=!s{3!$Lu~Q8qf_!uN4L!v-$fZ!#6&~!#6&3`!tU2QCK!w~$!#5|5;!#5|~!#5|R?p+02>p+02=p+02!}m$!#Db65!#5|'22!#Jr21!#5|%_Q37!#5|&MO2Q3;!wM$!#5rEC@Q@a!}%-p!#k[$SC!&0P33<!|n,!#3n'7!~@3k!#5S12!~2-!#6;+!#Wx2!sb'@6!~\4p!#3Z$!#6?&!#eI@C!#4Y-!~b+k!#8M&!#6MG@L!v,128!#6J@?!#6J0!s]+6!v9@!|8$!ty+!$t+,?>!ty+!#6b;8O2SCO!#6bR22!#E<>E!#6b@O!#6b3A`!uU@M!uU-uQCI!#6b-^!#6b%]!#6b%:!#6b@K!#5N%K!#6b<]!~c3!#5b17Yp+02!|B$Ap+02@p!}8:!v~$!#@O6!}B&!}1+4!}1&!$~,&^!'am/3SCPf]!}p,5!}p3!se,3@!}p'!$W0+]O2SCRO2!uT&b!uT3!s=%^!#DT%S!s@0!t=%>AO2SCTp!#P~6!wh&S!'YE'!%Cp6!%${$!sR'Q!'8~$!'\??2Ep+02Dp+02Cf\p+!'o2-_f6f!-vl'!v00CPO2O2SCUO!,'k$B!z,$R!u7&!&9I$!#X=$!s`'6f0O2Q!12c$!s7%!v{3!'<|&!$x#&_!wb1!{-$!$vl%!'X%425Q!',`$!&uR$]O2O1SCW!$0H&CWO2SCX!sR+2LQA4O1SCYO2SCZ!#[f&QCXQCT!',ILCXQCX!v?&CXO2QCZQCT!'WQd!#i<$!':h$!v:%O2QCYQ>A!'-^QA4Q>A!to&!v%$<OB!'+|,2B!#dk6B!#dk0[!#dk;B!sW-!#dk-B!#dk?_O4QC!-l+%2C!#dh1C!sa$!&}F'_O2SC\!sJ-QC!'<W$7bp!#fz$!$zX-27!#e+329!&}FL!&0&4!#dC,!'YlN!#cH'>KO3O3QC<!&/D$!'+qI!#cK4!{M%f0Q?[O2f1O2Q!'+a+!$u6+!{c'eO2!$V<$!&,7&!&~:M!'+c'!|;1!'+n$C!%1L%!'+J+!}5-CVO2QCRO2QCUO3eQCQfSO6O!/b}$Si2^3SZ!#w{$^!'Z:<!tS$U!sY'_3SZ!&0w$_!sYCQBgf0O6!s3$MQBZQ=tfSQ!#kj2C8QC9Q!#jr7=zQ=|f0fZfRO!'UJQQAzQ=tfW!t=W^fSO!'VaW!s6$K!'Vk0212\!s+$M!s2-\!s>1012\Q!$#I$@!&0h$Q!%0Q:@~!&2p1!%/e-A0!&2p-!%/M-A1!&2p0@|Q!${I,A7!s^%!${4'A:!&3%%!s4%;!$yz,!s:'9!&`t$C]!s7'=!$zt,g02]V!$zG+C]Q>{Q>|QA?QA@!&\f~!&\f&C2Q@lO2!%:Q%!#MW~!#MW$ALQAMp+01k!#MC51!#MC~!#MCR!$rY12p!$rY5!u?$!#\A+h!#\A2g!#>L%UQ2gO3SC!1Lq$C_!#BT'PO2SC`!wF$!%B1G@p!$ne&Q!&Y/:!#@r%^!#GaHAA!#MA4!$^U1B1QA!'&[%!$lj@!$;17U!$/x-C!'w3,!#H{+=WQAh!#M?>AX!#NC,!#M#65!#M#0C!,cK,!$`0%!#LI<1nO2SC!%ZJTh!uA7!#KV/aO!#LN?!%Z'4!&$24!sv0!$$P,<vQ@s!#LN-T!+YY%S!#LN%0!#LN,!#wV'_!#=&'!%=_$!#5=+1_QC`!#G#%cfF!&JT'Cc!sN$!#BR+6!#BR66!#BR0!'z6;26!sW-!#BR-6!#BR?SO4QC!'t+%!$%S$!#BR,7!#B0+1j!%=b1j!$$64l!#B0G!&K4:!&Je`A5Q8N!'R\,!$#=&!&I-D!s+$!&H~1N!w`%!&Hs<!#3h$XO2f7fM!&HzS\!#=p%!#=&G!'lS9!sJ%!'m;A!&IzD!'mYL`3ZL!#B2$`i2a3ZL!sP%ai2b3RD!uG%b!s+$Vi2c3BR!s9%c!s+$!'n#nO!'n#7>2O2SCe!'n#&V!%q1~!%q1R!'Ad2p+!/NP9!#;5+M!#;52LQ>!&1$$C!$9X'!'n#1CeO3SC!$NV$Cg!'n#0JQ9@!t:1!'A11SQ9!vV$!/O<CQ9BQ8xf}!'A<+C!+ij,!te$>!#6w$9=Q2OQ9CQ2R!0F=&OOfxQ4C!-MH7!'n3Bi2d2d!s>%di2e2b!s2%e!#Iw$i2f1l!%==$f!{4%2112R12f!sL$fi2g2b!t&%g!#JQ%!sS7fgfEfAf5f1O5Q5=!znhC!0^\7~O2SCh!zm'J!zm~!zmT!'uP,p+!0c}3!-vL-!zm+A!zm3@f~!#Z8$!zi9hO3SCi!zi%iOMf0O7f0i2h2HP!wj$hi2i3ms'!s3$iO:i2j3_H!$$A$j!y>%!#O_'1!#O_40!#56&2!sLCi2k4DPOS!s4$k!sTEl3_H6!s3$l!sS'1!tO?3!tuH4!tGEm3_H5!s3$m!sSEn3_H!|E%n!sSEo3_H!|x%o!sSEp3_H!}/%p!sSEq3_H!}&%q!vKCi2r3_H!s3%r!vRHS!sL?2!sy$s4ROO!sT%si2t3FR!s3%!/fi$5i2u2H!#>D$ui2v2H!+&5$vi2w2fc!s2$wi2x1F!s1$xi2y2t!xj%yi2z2t!wU%zi2{2t!w4%{i2|2t!vk%|i2}3s4v!s3$}i2~2a!z~%~i302a!so$30i312a!so$31i322a!so$32i332a!so$33i342a!w;$34i352a!vr$35i362a!v1$36i372t!sJ%7i382t!sJ%8i392t!sJ%9i3:2ra!s2$:i3;2d!|m$3;!td$;i3<2dp!s8$<i3=4file!s4$=!sF$8i3>4rsa!uF$3>i3?2t!sT%?i3@2g!s2%@i3A3sp!t?%Ai3B2lo!s2$!w,%!'5_$9i3C3m!x;%3Ci3D4s0s!wZ$3Di3E1!wA$3Ei3F1k!s1$Fg02LW!#5v?!#6z6!#64~!#640Q1SOFei3G4GZFW!u&$Gi3H4ZRI!yj$3Hi3I4ZRD!s4%Io").
Qed.

End Case.
